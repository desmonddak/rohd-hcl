// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_test_helpers.dart
// Shared helpers for Lean proofs that ROHD-HCL components compute their
// specifications.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:io';
import 'dart:math';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/simcompare.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A component, and the statement of what it computes as the binders and
/// proposition of a Lean theorem about the model named `top`.
typedef LeanClaim = ({
  String name,
  Module Function() build,
  String Function(String top) statement,
});

/// Builds an adder with the plain sum interface.
typedef PlainAdderGenerator = Adder Function(Logic a, Logic b,
    {Logic? carryIn});

/// The adder architectures exercised by the arithmetic proofs and pilot.
final plainAdderGenerators = <String, PlainAdderGenerator>{
  'Native': NativeAdder.new,
  'RippleCarry': RippleCarryAdder.new,
  'PrefixRipple': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: Ripple.new, carryIn: carryIn),
  'Sklansky': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: Sklansky.new, carryIn: carryIn),
  'KoggeStone': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, carryIn: carryIn),
  'BrentKung': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: BrentKung.new, carryIn: carryIn),
};

/// One concrete cell of the plain adder conformance matrix.
typedef PlainAdderCase = ({String architecture, int width, bool carryIn});

/// The concrete adder geometries covered by the arithmetic test file.
Iterable<PlainAdderCase> get plainAdderMatrix sync* {
  for (final tag in plainAdderGenerators.keys) {
    yield (architecture: tag, width: 4, carryIn: false);
    yield (architecture: tag, width: 4, carryIn: true);
  }
  for (final tag in plainAdderGenerators.keys) {
    yield (architecture: tag, width: 64, carryIn: true);
  }
  for (final tag in ['PrefixRipple', 'Sklansky', 'KoggeStone', 'BrentKung']) {
    yield (architecture: tag, width: 13, carryIn: false);
  }
}

/// The specification definitions that the integer arithmetic proofs unfold
/// before `bv_decide`.
const leanArithmeticSpecifications = [
  'addWide',
  'addWideCarry',
  'signedValue',
  'orScan',
  'lowestSet',
  'magnitudeWide',
  'isLog2Ceil',
  'isCeilDivide',
];

/// A plain adder on inputs of its own, with the law it is to meet: on every
/// known input, its sum is the full-width sum of its operands and carry in.
class PlainAdderCheck {
  /// The architecture and geometry of [adder].
  final PlainAdderCase cell;

  /// The first operand.
  final Logic a;

  /// The second operand.
  final Logic b;

  /// The carry in, if [cell] has one.
  final Logic? carry;

  /// The adder that the law is about.
  late final Adder adder =
      plainAdderGenerators[cell.architecture]!(a, b, carryIn: carry);

  late final BigInt _mask = (BigInt.one << cell.width) - BigInt.one;

  /// The adder of [cell].
  PlainAdderCheck(this.cell)
      : a = leanInput('a', cell.width),
        b = leanInput('b', cell.width),
        carry = cell.carryIn ? leanInput('c', 1) : null;

  /// How many inputs the adder has.
  BigInt get cases => BigInt.one << (2 * cell.width + (cell.carryIn ? 1 : 0));

  /// The operands and carry in of the input numbered [index].
  (BigInt, BigInt, BigInt) _operands(BigInt index) =>
      (index & _mask, (index >> cell.width) & _mask, index >> (2 * cell.width));

  /// Simulates the input numbered [index] and throws if the sum is wrong.
  void check(BigInt index) {
    final (x, y, c) = _operands(index);
    a.put(x);
    b.put(y);
    carry?.put(c);
    final expected = LogicValue.ofBigInt(x + y + c, cell.width + 1);
    if (adder.sum.value != expected) {
      throw StateError('${claim.name}: $x + $y + $c gave '
          '${adder.sum.value}, expected $expected.');
    }
  }

  /// The law as a theorem about the model named `top`.
  LeanClaim get claim => (
        name: '${cell.architecture}_W${cell.width}'
            '${cell.carryIn ? '_Cin' : ''}',
        build: () => adder,
        statement: (t) => cell.carryIn
            ? '(a b : BitVec ${cell.width}) (c : BitVec 1) :\n'
                '    ($t a b c).sum = addWideCarry a b c'
            : '(a b : BitVec ${cell.width}) :\n'
                '    ($t a b).sum = addWide a b',
      );

  /// The law, to be checked on every input or proved as [claim], whichever
  /// costs less; see [checkCompletely].
  CompleteObligation get obligation =>
      CompleteObligation('LeanArith_${claim.name}', cases: cases, check: check,
          proof: () async {
        final checks = LeanChecks();
        await addLeanClaim(checks, claim,
            prefix: 'LeanArith_', specifications: leanArithmeticSpecifications);
        return checks;
      });

  /// Every input with its sum, for a simulator of the generated hardware.
  /// Only an adder narrow enough to enumerate has so few.
  List<Vector> get vectors => [
        for (var index = BigInt.zero; index < cases; index += BigInt.one)
          () {
            final (x, y, c) = _operands(index);
            return Vector({
              'a': x,
              'b': y,
              if (cell.carryIn) 'carryIn': c,
            }, {
              'sum': x + y + c
            });
          }()
      ];
}

/// A claim about a component without state, with a check of it on one
/// input by simulation, so that it can be proved or checked on every input,
/// whichever costs less.
///
/// The two must say the same of the component: [expectCorrect] compares
/// what it gives with a reference in Dart, as the simulation tests do, and
/// the claim states it against the specification in Lean.
class EnumeratedClaim {
  /// The claim, whose component is built once, on [inputs].
  final LeanClaim claim;

  /// The signals the component was built on, in the order of its ports.
  final List<Logic> inputs;

  /// Throws if the component is wrong on what [inputs] now hold.
  final void Function(Module module) expectCorrect;

  /// How the theorem is named and proved; see [proveLeanClaims].
  final String prefix;

  /// A tactic run first to unfold the specification.
  final String unfold;

  /// Further definitions to unfold.
  final List<String> specifications;

  /// The bound on each SAT search.
  final int satSeconds;

  /// What the claim imports.
  final List<String> imports;

  /// What the claim opens.
  final List<String> opens;

  /// The component.
  late final Module module = claim.build();

  /// Whether preparing the proof compared the generated SystemVerilog.
  bool _comparedSystemVerilog = false;

  /// [claim] with [expectCorrect] for one input of the component on
  /// [inputs].
  EnumeratedClaim(this.claim,
      {required this.inputs,
      required this.expectCorrect,
      required this.prefix,
      this.unfold = '',
      this.specifications = const [],
      this.satSeconds = 10,
      this.imports = const ['Rohd.Spec.Arith'],
      this.opens = const ['Rohd.Spec']});

  /// How many inputs the component has.
  BigInt get cases =>
      BigInt.one << inputs.fold(0, (bits, input) => bits + input.width);

  /// Puts the input numbered [index] on [inputs].
  void drive(BigInt index) {
    var remaining = index;
    for (final input in inputs) {
      input.put(LogicValue.ofBigInt(
          remaining & ((BigInt.one << input.width) - BigInt.one), input.width));
      remaining >>= input.width;
    }
  }

  /// The claim, to be checked on every input or proved, whichever costs
  /// less; see [checkCompletely].
  CompleteObligation get obligation =>
      CompleteObligation('$prefix${claim.name}', cases: cases, check: (index) {
        drive(index);
        expectCorrect(module);
      }, proof: () async {
        final checks = LeanChecks();
        // The inputs that the model is compared on serve for the generated
        // SystemVerilog too, so that they are simulated once.
        _comparedSystemVerilog = true;
        await addLeanClaim(checks,
            (name: claim.name, build: () => module, statement: claim.statement),
            prefix: prefix,
            unfold: unfold,
            systemVerilog: true,
            specifications: specifications,
            satSeconds: satSeconds,
            imports: imports,
            opens: opens);
        return checks;
      });

  /// Compares the generated SystemVerilog with ROHD's simulation in Icarus
  /// Verilog, on both ends of the input domain and [samples] inputs
  /// between, unless preparing the proof has compared them already.
  /// Neither a proof nor enumeration in ROHD says anything of it.
  Future<void> expectSystemVerilogAgrees({int samples = 200}) async {
    if (_comparedSystemVerilog) {
      return;
    }
    if (!module.hasBuilt) {
      await module.build();
    }
    final ports = module.inputs.keys.toList();
    if (ports.length != inputs.length) {
      throw StateError('${claim.name}: expected a signal for each of $ports.');
    }
    final random = Random(1);
    final bits = cases.bitLength - 1;
    SimCompare.checkIverilogVector(module, [
      for (final index in [
        BigInt.zero,
        cases - BigInt.one,
        for (var sample = 0; sample < samples; sample++)
          random.nextLogicValue(width: bits).toBigInt(),
      ])
        () {
          drive(index);
          return Vector({
            for (final (at, port) in ports.indexed) port: inputs[at].value,
          }, {
            for (final output in module.outputs.entries)
              output.key: output.value.value,
          });
        }()
    ]);
  }
}

/// Runs [prove] or, only if it cannot be, [simulate].
///
/// The proof must cover the configuration and checks being replaced.
/// Use [LeanChecks] in [prove] so a failed proof or missing required Lean
/// fails instead of falling back. Where Lean is not installed, [prove]
/// still stands if every check it makes is recorded as passed, as it is
/// in the package's record until the hardware or the claim changes;
/// otherwise [simulate] runs.
Future<void> runProofOrSimulation({
  required Future<void> Function() prove,
  required Future<void> Function() simulate,
}) async {
  if (findLake() != null || Platform.environment['ROHD_REQUIRE_LEAN'] == '1') {
    await prove();
    return;
  }
  leanUnavailableThrows = true;
  try {
    await prove();
  } on LeanUnavailableException {
    await simulate();
  } finally {
    leanUnavailableThrows = false;
  }
}

/// A ready/valid stage that holds one beat, written as plainly as it can
/// be, with the ports of another: what a [ReadyValidRegister] behaves as.
///
/// It takes a beat when it is empty or is giving up the one it holds, and
/// offers what it holds from the next cycle until that is taken.
class ReferenceReadyValidStage extends Module {
  /// A stage with the ports of [like].
  ReferenceReadyValidStage(Module like)
      : super(
            name: 'reference_stage',
            definitionName: 'ReferenceReadyValidStage_'
                '${like.inputs.keys.where(_isData).single.substring(9)}') {
    final data = like.inputs.keys.where(_isData).single;
    final payload = data.substring('upstream_'.length);
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final upstream = addTypedInput(data, like.inputs[data]!.cloneTyped());
    final valid = addInput('upstream_valid', Logic());
    final ready = addInput('downstream_ready', Logic());

    final occupied = Logic(name: 'occupied');
    final held = upstream.cloneTyped(name: payload);
    final free = ~occupied | ready;
    final taken = free & valid;
    Sequential(clk, reset: reset, [
      If(taken, then: [held < upstream]),
      occupied < (taken | (occupied & ~ready)),
    ]);

    addOutput('occupied') <= occupied;
    addOutput('occupancy') <= occupied;
    addOutput('empty') <= ~occupied;
    addOutput('full') <= occupied;
    addOutput('upstream_ready') <= free;
    addTypedOutput('downstream_$payload', upstream.cloneTyped) <= held;
    addOutput('downstream_valid') <= occupied;
  }

  static bool _isData(String port) =>
      port.startsWith('upstream_') && port != 'upstream_valid';
}

/// What may be relied on of a [ReadyValidRegister]: in every cycle it
/// behaves as a [ReferenceReadyValidStage].
final readyValidStageContract = LeanContract.reference('ReadyValidStage',
    appliesTo: (module) => module is ReadyValidRegister,
    reference: ReferenceReadyValidStage.new);

/// A memory written as plainly as it can be, with the ports and the number
/// of entries of a [RegisterFile]: what one behaves as.
///
/// Each entry is a register. After a reset it holds what the port for its
/// reset value gives, or zero if it has none. A write port that is
/// enabled sets the entry it addresses, the later port if two address one,
/// and an address that is not of an entry sets nothing. A read port that is
/// enabled gives the entry it addresses as it is in that cycle, before any
/// write of the cycle; otherwise, and for an address that is not of an
/// entry, zero, which is how a two-state model has what a [RegisterFile]
/// leaves unknown.
class ReferenceMemory extends Module {
  /// A memory with the ports and entries of [like].
  ReferenceMemory(RegisterFile like)
      : super(
            name: 'reference_memory',
            definitionName: 'ReferenceMemory_E${like.numEntries}_'
                'W${like.dataWidth}_WP${_ports(like, 'wr_en_')}_'
                'RP${_ports(like, 'rd_en_')}') {
    Logic port(String name) =>
        addInput(name, Logic(width: like.inputs[name]!.width),
            width: like.inputs[name]!.width);
    final clk = port('clk');
    final reset = port('reset');
    final writes = [
      for (var index = 0; index < _ports(like, 'wr_en_'); index++)
        (
          enable: port('wr_en_$index'),
          address: port('wr_addr_$index'),
          data: port('wr_data_$index')
        )
    ];
    final cells = [
      for (var entry = 0; entry < like.numEntries; entry++)
        Logic(name: 'cell_$entry', width: like.dataWidth)
    ];
    for (final (entry, cell) in cells.indexed) {
      var next = cell;
      for (final write in writes) {
        next = mux(write.enable & write.address.eq(entry), write.data, next);
      }
      cell <=
          flop(clk, next,
              reset: reset,
              resetValue: like.inputs.containsKey('resetValue_$entry')
                  ? port('resetValue_$entry')
                  : null);
    }
    for (var index = 0; index < _ports(like, 'rd_en_'); index++) {
      final enable = port('rd_en_$index');
      final address = port('rd_addr_$index');
      Logic read = Const(0, width: like.dataWidth);
      for (final (entry, cell) in cells.indexed) {
        read = mux(address.eq(entry), cell, read);
      }
      addOutput('rd_data_$index', width: like.dataWidth) <=
          mux(enable, read, Const(0, width: like.dataWidth));
    }
  }

  /// How many ports of [like] have an input whose name begins with
  /// [enable].
  static int _ports(Module like, String enable) =>
      like.inputs.keys.where((name) => name.startsWith(enable)).length;
}

/// What may be relied on of a [RegisterFile] with plain write ports, whose
/// entries reset to zero or to what it is given at a port: in every cycle
/// it behaves as a [ReferenceMemory]. Models of it need
/// `invalidConstantsAsZero`.
final storageContract = LeanContract.reference('Storage',
    appliesTo: (module) => module is RegisterFile,
    reference: (module) => ReferenceMemory(module as RegisterFile),
    stateMap: (module) => '{ ${[
          for (var entry = 0;
              entry < (module as RegisterFile).numEntries;
              entry++)
            'cell_$entry := s.d0_$entry'
        ].join(', ')} }');

/// Reads [address] from the first read port of the Lean [definition] at
/// [state], with its read enable set and all unrelated inputs zero.
String leanMemoryRead(String definition, Map<String, Logic> ports, String state,
        String address) =>
    '($definition.cycle $state${[
      for (final port in ports.entries)
        switch (port.key) {
          'rd_en_0' => ' 1#1',
          'rd_addr_0' => ' $address',
          _ => ' 0#${port.value.width}'
        }
    ].join()}).out.rd_data_0';

/// The rendered ports of a generated transition, in its actual argument order.
({String binders, String args, String fields, String projections})
    leanCyclePorts(LeanModel model, Module module) {
  final name = identical(module, model.top)
      ? model.topName
      : model.definitionNameOf(module);
  final identifiers = model.definitions
      .singleWhere((d) => d.name == name)
      .result
      .inputIdentifiers;
  final ports = [
    for (final port in module.inputs.entries)
      (name: identifiers[port.key]!, width: port.value.width),
  ];
  return (
    binders: ports.map((p) => '(${p.name} : BitVec ${p.width})').join(' '),
    args: ports.map((p) => p.name).join(' '),
    fields: ports.map((p) => '${p.name} := ${p.name}').join(', '),
    projections: ports.map((p) => 'i.${p.name}').join(' '),
  );
}

/// Definitions used to prove selected associative outputs in either encoding.
const associativeLookupDefinitions = [
  'Priority.firstToLast',
  'selectedIndex',
  'hit',
  'List.zipIdx_cons',
  'List.zipIdx_nil',
  'List.foldr_cons',
  'List.foldr_nil',
  'List.any_cons',
  'List.any_nil',
  'id',
];

/// Certifies the generated associative [module] against the shared table.
/// Equations are stated at `cycle` and `moore` so a parent can rewrite its
/// child calls without unfolding their implementations.
String associativeCertificate(LeanModel model, Module module) {
  final top = identical(module, model.top)
      ? model.topName
      : model.definitionNameOf(module);
  final (
    entries,
    updates,
    lookups,
    keyWidth,
    addressWidth,
    collision,
    selection,
  ) = switch (module) {
    // Keep a certificate for the legacy API during migration.
    // ignore: deprecated_member_use_from_same_package
    Cam<Logic>() => (
        module.numEntries,
        module.numWrites,
        module.numLookups,
        module.input('lookup_tag_0').width,
        module.output('lookup_idx_0').width,
        '.highest',
        '.lowest',
      ),
    ParallelAssociativeMemory() => (
        module.entryCount,
        module.numUpdates,
        module.numLookups,
        module.keyWidth,
        module.indexWidth,
        module.contract.updateCollisionPolicy ==
                AssociativeUpdateCollisionPolicy.highestPortWins
            ? '.highest'
            : '.lowest',
        module.contract.matchSelection == AssociativeMatchSelection.highestIndex
            ? '.highest'
            : '.lowest',
      ),
    _ => throw ArgumentError('Expected CAM or parallel associative RTL.'),
  };
  final legacy = module is! ParallelAssociativeMemory;
  final countWidth = module.outputs['valid_count']?.width;
  final hasMask = module.outputs.containsKey('valid_mask');
  final hasSideRead = module.outputs.containsKey('side_read_key');
  final keyField = legacy ? 'd0_' : '${module.name}_storedKey_';
  final validField = legacy ? 'valid_' : '${module.name}_entryValid_';
  final write = legacy ? 'wr' : 'update';
  final address = legacy ? 'idx' : 'index';
  final key = legacy ? 'tag' : 'key';
  final validity = legacy ? 'hit' : 'entryValid';
  final view = '($top.table s)';
  final ports = leanCyclePorts(model, module);
  final binders = '(s : $top.State) ${ports.binders}';
  final cycle = '($top.cycle s ${ports.args})';
  final out = '$cycle.out';
  const specStep = 'RohdHcl.Spec.Associative.step';
  final proof = model.bvDecideTactic(
    specifications: [
      '$top.table',
      '$top.requests',
      '$top.refStep',
      specStep,
      'Entry.write',
      'matchBits',
      ...associativeLookupDefinitions,
      'mask',
      'validMask',
      'count',
      'sideRead',
      'List.map_cons',
      'List.map_nil',
      'List.reverse_cons',
      'List.reverse_nil',
      'List.append_assoc',
      'List.nil_append',
      'List.cons_append',
      'List.foldl_cons',
      'List.foldl_nil',
      'List.cons.injEq',
      'Entry.mk.injEq',
    ],
  );
  String update(int p) =>
      '{ enable := i.${write}_en_$p, address := i.${write}_${address}_$p,\n'
      '     entry := { key := i.${write}_${key}_$p, '
      'valid := i.${write}_${validity}_$p } }';
  String lookup(int p) {
    final bits =
        '(matchBits ${legacy ? '1#1' : 'lookup_en_$p'} lookup_${key}_$p $view)';
    return '''
theorem $top.lookup_$p $binders :
    $out.lookup_hit_$p = hit $bits ∧
    $out.lookup_${address}_$p = selectedIndex $selection $bits${module.outputs.containsKey('lookup_matchVector_$p') ? ' ∧\n    $out.lookup_matchVector_$p = mask $entries $bits' : ''} := by
  $proof
''';
  }

  return '''
def $top.table (s : $top.State) : List (Entry $keyWidth) :=
  [${[
    for (var e = 0; e < entries; e++)
      '{ key := s.$keyField$e, valid := s.$validField$e }'
  ].join(',\n   ')}]

def $top.requests (i : $top.In) : List (Update $addressWidth $keyWidth) :=
  [${List.generate(updates, update).join(',\n   ')}]

def $top.refStep (table : List (Entry $keyWidth)) (i : $top.In) :=
  $specStep $collision i.reset ($top.requests i) table

theorem $top.portStep $binders :
    $top.table $cycle.next = $top.refStep $view { ${ports.fields} } := by
  $proof

theorem $top.stepRefines (s : $top.State) (i : $top.In) :
    $top.table ($top.stepIn s i) = $top.refStep $view i :=
  $top.portStep s ${ports.projections}

theorem $top.traceRefines (s : $top.State) (inputs : List $top.In) :
    $top.table ($top.runState s inputs) = inputs.foldl $top.refStep $view := by
  symm
  exact List.foldl_hom $top.table (fun s i => ($top.stepRefines s i).symm)

${List.generate(lookups, lookup).join('\n')}

${countWidth == null ? '' : '''
theorem $top.tracking $binders :
    $out.valid_count = count $countWidth $view ∧
    $out.empty = BitVec.ofBool (count $countWidth $view == 0) ∧
    $out.full = BitVec.ofBool (count $countWidth $view == $entries#$countWidth)${hasMask ? ' ∧\n    $out.valid_mask = validMask $entries $view' : ''} := by
  $proof
'''}

${hasMask ? '''
theorem $top.mooreValidity (s : $top.State) :
    ($top.moore s).valid_mask = validMask $entries $view := by
  $proof
''' : ''}

${hasSideRead ? '''
theorem $top.indexedRead $binders :
    $out.side_read_key = sideRead Entry.key side_read_index $view ∧
    $out.side_read_valid = sideRead Entry.valid side_read_index $view := by
  $proof
''' : ''}
''';
}

/// Occupancy of a FIFO of [capacity] from the ring pointers and full bit.
String leanFifoCount(String state, int capacity, int countWidth) =>
    '(if $state.full = 1#1 then $capacity#$countWidth else '
    'if $state.rdPointer ≤ $state.wrPointer '
    'then ($state.wrPointer - $state.rdPointer).setWidth $countWidth '
    'else ($state.wrPointer.setWidth $countWidth + $capacity#$countWidth '
    '- $state.rdPointer.setWidth $countWidth))';

/// A free signal to drive an input of a component under proof.
Logic leanInput(String name, int width) => Logic(name: name, width: width);

/// The most input bits for which a translation is compared with ROHD's
/// simulation on every input rather than on a sample.
const leanExhaustiveInputBits = 10;

/// Adds to [checks] the translation of the component of [claim], compared
/// with ROHD's simulation of it, and the claim itself. This is what
/// [proveLeanClaims] does for each claim, and its arguments mean the same,
/// with [refuted] for a claim that Lean is to reject.
Future<void> addLeanClaim(
  LeanChecks checks,
  LeanClaim claim, {
  required String prefix,
  String unfold = '',
  List<String> specifications = const [],
  bool systemVerilog = false,
  int satSeconds = 10,
  bool refuted = false,
  List<String> imports = const ['Rohd.Spec.Arith'],
  List<String> opens = const ['Rohd.Spec'],
}) async {
  final module = claim.build();
  if (!module.hasBuilt) {
    await module.build();
  }
  final model = LeanModel(module,
      synthesizer: LeanSynthesizer(library: 'RohdHcl'),
      name: '$prefix${claim.name}');
  final inputBits =
      module.inputs.values.fold(0, (bits, input) => bits + input.width);
  final guards = refuted
      ? ''
      : inputBits <= leanExhaustiveInputBits
          ? model.exhaustiveGuards()
          : model.sampledGuards();
  if (systemVerilog) {
    expectSystemVerilogAgrees(model);
  }
  final decide = model
      .bvDecideTactic(specifications: specifications)
      .replaceAll(
          ' bv_decide', ' bv_decide (config := { timeout := $satSeconds })');
  checks.add(
      model,
      '''
$guards
theorem ${model.topName}_correct ${claim.statement(model.topName)} := by
  ${unfold.isEmpty ? '' : '$unfold\n  '}$decide
''',
      imports: imports,
      opens: opens);
}

/// Translates the component of each of [claims], checks each translation
/// against ROHD's simulation of the component, and proves each claim for
/// all inputs, in one Lean build.
///
/// The translation is compared on every input of a component with at most
/// [leanExhaustiveInputBits] bits of input, and otherwise on boundary and
/// random inputs.
///
/// Models are named [prefix] followed by the claim's name. [unfold] is a
/// tactic run first to unfold the specification, and [specifications] are
/// further definitions to unfold. With [systemVerilog] the same inputs are
/// also replayed through the generated SystemVerilog in Icarus Verilog.
/// [satSeconds] bounds each SAT search.
///
/// The claims are stated with ROHD's integer specifications in scope. Name
/// in [imports] and [opens] what else they need, such as `RohdHcl.Spec` for
/// floating point: a check is made again when a file it imports changes,
/// so claims that do not import a specification are not disturbed by it.
///
/// With [refutedBy], Lean must instead reject every claim with a message
/// containing it: a check that the claims could have failed.
Future<void> proveLeanClaims(
  List<LeanClaim> claims, {
  required String prefix,
  String unfold = '',
  List<String> specifications = const [],
  bool systemVerilog = false,
  int satSeconds = 10,
  String? refutedBy,
  List<String> imports = const ['Rohd.Spec.Arith'],
  List<String> opens = const ['Rohd.Spec'],
}) async {
  final checks = LeanChecks();
  for (final claim in claims) {
    await addLeanClaim(checks, claim,
        prefix: prefix,
        unfold: unfold,
        specifications: specifications,
        systemVerilog: systemVerilog,
        satSeconds: satSeconds,
        refuted: refutedBy != null,
        imports: imports,
        opens: opens);
  }
  if (refutedBy == null) {
    await checks.run();
  } else {
    await checks.expectRejected(refutedBy);
  }
}

/// Proves [statement] of a component built in each of the ways in
/// [builds], which differ in what they put where one of [contracts]
/// applies, and returns how many times the statement had to be proved.
///
/// The statement is proved of the component with each such submodule
/// replaced by what its contract says, which is the same model however it
/// was built, so once. That it holds of the component as built is then
/// that each submodule meets its contract, which is a check of the
/// submodule alone and is shared with every other component that holds
/// it, and that the component is the model if they do, which needs no
/// search. A parent with N children to choose from is so proved in one
/// search and not N.
///
/// The model is named [prefix] followed by [name], and compared with ROHD's
/// simulation of the component as first built. See [proveLeanClaims] for
/// the rest.
///
/// [synthesizer] creates a fresh translator for each build, allowing symbolic
/// parameters and four-state/event semantics. [proof] replaces the finite SAT
/// tactic; [kernelChecked] checks parent and child axiom footprints.
/// Child contracts are still checked separately.
/// [hardwareChecks] supplies replay checks on the unabstracted hardware model
/// instead of default sampled combinational guards. Sequential models require
/// it; event-driven models must supply event replay, not sampled-clock checks.
Future<int> proveLeanClaimsFromContracts(
  String name,
  Map<String, Module Function()> builds,
  String Function(String top) statement, {
  required List<LeanContract> contracts,
  required String prefix,
  String unfold = '',
  List<String> specifications = const [],
  int satSeconds = 10,
  List<String> imports = const ['Rohd.Spec.Arith'],
  List<String> opens = const ['Rohd.Spec'],
  LeanSynthesizer Function()? synthesizer,
  String Function(LeanModel model)? proof,
  bool kernelChecked = false,
  FutureOr<String> Function(LeanModel hardware)? hardwareChecks,
}) async {
  final checks = LeanChecks();
  final proved = <String>{};
  for (final MapEntry(key: tag, value: build) in builds.entries) {
    await Simulator.reset();
    final module = build();
    await module.build();
    final hardware = LeanModel(module,
        synthesizer: synthesizer?.call() ?? LeanSynthesizer(library: 'RohdHcl'),
        name: '$prefix${name}_$tag');
    if (hardware.synthesizer.eventDriven && hardwareChecks == null) {
      throw ArgumentError(
          'Event-driven proofs require hardwareChecks for event replay.');
    }
    if (hardware.isSequential && hardwareChecks == null) {
      throw ArgumentError(
          'Sequential proofs require hardwareChecks for trace replay.');
    }
    if (hardwareChecks != null) {
      final replay = await hardwareChecks(hardware);
      if (replay.trim().isEmpty) {
        throw ArgumentError(
            'hardwareChecks must provide nonempty Lean checks.');
      }
      checks.add(hardware, replay,
          suffix: 'Hardware', imports: imports, opens: opens);
    }
    final model = await hardware.abstracted(contracts, name: '$prefix$name');
    if (proved.add(model.topDefinition.contentHash)) {
      final tactic = proof?.call(model) ??
          model.bvDecideTactic(specifications: specifications).replaceAll(
              ' bv_decide',
              ' bv_decide (config := { timeout := $satSeconds })');
      final body = '${unfold.isEmpty ? '' : '$unfold\n'}$tactic'
          .split('\n')
          .map((line) => '  $line')
          .join('\n');
      checks.add(
          model,
          '''
${hardwareChecks == null ? model.sampledGuards() : ''}
theorem ${model.topName}_correct ${statement(model.topName)} := by
$body
${kernelChecked ? '#kernel_checked ${model.topName}_correct' : ''}
''',
          suffix: 'Claim',
          imports: imports,
          opens: opens);
    }
    checks.addContractChecks(model, kernelChecked: kernelChecked);
  }
  await checks.run();
  return proved.length;
}
