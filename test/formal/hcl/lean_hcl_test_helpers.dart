// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_test_helpers.dart
// Shared helpers for Lean proofs that ROHD-HCL components compute their
// specifications.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A component, and the statement of what it computes as the binders and
/// proposition of a Lean theorem about the model named `top`.
typedef LeanClaim = ({
  String name,
  Module Function() build,
  String Function(String top) statement,
});

/// What may be relied on of an [Adder] that only adds: its sum is that of
/// its operands and its carry in, in one bit more than they have.
///
/// Some classes that extend [Adder] have more ports and do more, such as
/// [OnesComplementAdder], which can subtract, and [CompoundAdder], which
/// gives a second sum. This says nothing of them.
final adderContract = LeanContract('Adder',
    appliesTo: (module) =>
        module is Adder &&
        module.outputs.length == 1 &&
        module.inputs.keys.every(const {'a', 'b', 'carryIn'}.contains),
    outputs: (module) => {
          'sum': module.inputs.containsKey('carryIn')
              ? 'addWideCarry a b carryIn'
              : 'addWide a b'
        },
    imports: const ['Rohd.Spec.Arith'],
    opens: const ['Rohd.Spec'],
    specifications: const ['addWide', 'addWideCarry']);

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
    final width = like.inputs[data]!.width;
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final upstream = addInput(data, Logic(width: width), width: width);
    final valid = addInput('upstream_valid', Logic());
    final ready = addInput('downstream_ready', Logic());

    final occupied = Logic(name: 'occupied');
    final held = Logic(name: payload, width: width);
    final free = ~occupied | ready;
    final taken = free & valid;
    occupied <= flop(clk, taken | (occupied & ~ready), reset: reset);
    held <= flop(clk, upstream, en: taken, reset: reset);

    addOutput('occupied') <= occupied;
    addOutput('occupancy') <= occupied;
    addOutput('empty') <= ~occupied;
    addOutput('full') <= occupied;
    addOutput('upstream_ready') <= free;
    addOutput('downstream_$payload', width: width) <= held;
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

/// A free signal to drive an input of a component under proof.
Logic leanInput(String name, int width) => Logic(name: name, width: width);

/// The most input bits for which a translation is compared with ROHD's
/// simulation on every input rather than on a sample.
const leanExhaustiveInputBits = 10;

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
    final module = claim.build();
    await module.build();
    final model = LeanModel(module,
        synthesizer: LeanSynthesizer(library: 'RohdHcl'),
        name: '$prefix${claim.name}');
    final inputBits =
        module.inputs.values.fold(0, (bits, input) => bits + input.width);
    final guards = refutedBy != null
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
}) async {
  final checks = LeanChecks();
  final proved = <String>{};
  for (final MapEntry(key: tag, value: build) in builds.entries) {
    await Simulator.reset();
    final module = build();
    await module.build();
    final model = await LeanModel(module,
            synthesizer: LeanSynthesizer(library: 'RohdHcl'),
            name: '$prefix${name}_$tag')
        .abstracted(contracts, name: '$prefix$name');
    if (proved.add(model.topDefinition.contentHash)) {
      final decide = model
          .bvDecideTactic(specifications: specifications)
          .replaceAll(' bv_decide',
              ' bv_decide (config := { timeout := $satSeconds })');
      checks.add(
          model,
          '''
${model.sampledGuards()}
theorem ${model.topName}_correct ${statement(model.topName)} := by
  ${unfold.isEmpty ? '' : '$unfold\n  '}$decide
''',
          suffix: 'Claim',
          imports: imports,
          opens: opens);
    }
    checks.addContractChecks(model);
  }
  await checks.run();
  return proved.length;
}
