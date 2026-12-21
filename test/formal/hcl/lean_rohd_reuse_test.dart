// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_rohd_reuse_test.dart
// Checked HCL compositions reusing ROHD's symbolic proof foundation.
//
// 2026 December 3
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 15))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

const _w = LeanWidthExpr.parameter('W');
const _v = LeanWidthExpr.parameter('V');
const _one = LeanWidthExpr.constant(1);

class _Arithmetic extends Module {
  late final NativeAdder adder;

  _Arithmetic(int w) : super(definitionName: 'ReuseArithmetic') {
    final a = addInput('a', Logic(width: w), width: w);
    final b = addInput('b', Logic(width: w), width: w);
    adder = NativeAdder(a, b);
    addOutput('recovered', width: w + 1) <= adder.sum - b.zeroExtend(w + 1);
  }
}

class _Fields extends LogicStructure {
  final int w;
  final int v;
  Logic get data => elements[0];
  Logic get tag => elements[1];

  _Fields(this.w, this.v, {String? name})
      : super([Logic(name: 'data', width: w), Logic(name: 'tag', width: v)],
            name: name ?? 'fields');

  @override
  _Fields clone({String? name}) => _Fields(w, v, name: name ?? this.name);
}

class _Payload extends LogicStructure {
  _Fields get fields => elements[0] as _Fields;
  Logic get flag => elements[1];

  _Payload(int w, int v, {String? name})
      : super([_Fields(w, v), Logic(name: 'flag')], name: name ?? 'payload');

  @override
  _Payload clone({String? name}) =>
      _Payload(fields.w, fields.v, name: name ?? this.name);
}

class _TypedBuffer extends Module {
  late final ReadyValidRegister<_Payload> stage;

  _TypedBuffer(int w, int v, {Logic? clock})
      : super(definitionName: 'ReuseTypedBuffer') {
    final clk = addInput('clk', clock ?? Logic());
    final reset = addInput('reset', Logic());
    final valid = addInput('valid', Logic());
    final ready = addInput('ready', Logic());
    final payload = addTypedInput('payload', _Payload(w, v));
    final source = ReadyValidInterface(payload.clone());
    final sink = ReadyValidInterface(payload.clone());
    source.data <= payload;
    source.valid <= valid;
    sink.ready <= ready;
    stage = ReadyValidRegister(
        clk: clk, reset: reset, upstream: source, downstream: sink);
    addOutput('readyIn') <= source.ready;
    addOutput('validOut') <= sink.valid;
    addOutput('occupied') <= stage.occupied;
    addTypedOutput('payloadOut', payload.clone) <= sink.data;
  }
}

class _Storage extends Module {
  late final RegisterFile<Logic> memory;

  _Storage(int w) : super(definitionName: 'ReuseStorage') {
    final clk = addInput('clk', Logic()..put(0));
    final reset = addInput('reset', Logic()..put(0));
    final data = addInput('data', Logic(width: w)..put(0), width: w);
    final write = DataPortInterface<Logic>(w, 1)
      ..en.gets(Const(1))
      ..addr.gets(Const(0));
    write.data <= data;
    final read = DataPortInterface<Logic>(w, 1)
      ..en.gets(Const(1))
      ..addr.gets(Const(0));
    memory = RegisterFile(clk, reset, [write], [read], numEntries: 1);
    addOutput('q', width: w) <= read.data;
  }
}

LeanSynthesizer _synthesizer(int w, int v, {bool eventDriven = false}) =>
    LeanSynthesizer(
        library: 'RohdHcl',
        eventDriven: eventDriven,
        fourState: eventDriven,
        parameterization: (m) {
          final values = {'W': w};
          final widths = <Logic, LeanWidthExpr>{};
          final children = <Module, Map<String, LeanWidthExpr>>{};
          if (m is _Arithmetic || m is NativeAdder) {
            widths.addAll({m.input('a'): _w, m.input('b'): _w});
            if (m is _Arithmetic) {
              children[m.adder] = {'W': _w};
            } else {
              widths[m.output('sum')] = _w + _one;
            }
          } else if (m is _Storage) {
            widths.addAll({m.input('data'): _w, m.output('q'): _w});
            children[m.memory] = {'W': _w};
          } else if (m is RegisterFile) {
            widths
                .addAll({m.input('wr_data_0'): _w, m.output('rd_data_0'): _w});
          } else if (m is _TypedBuffer || m is ReadyValidRegister) {
            values['V'] = v;
            final payload =
                m.input(m is _TypedBuffer ? 'payload' : 'upstream_payload')
                    as _Payload;
            widths.addAll({payload.fields.data: _w, payload.fields.tag: _v});
            final result = m.output(
                    m is _TypedBuffer ? 'payloadOut' : 'downstream_payload')
                as _Payload;
            widths.addAll({result.fields.data: _w, result.fields.tag: _v});
            if (m is _TypedBuffer) {
              children[m.stage] = {'W': _w, 'V': _v};
            }
          } else if (m is ReferenceReadyValidStage) {
            values['V'] = v;
            final payload = m.input('upstream_payload') as _Payload;
            widths.addAll({payload.fields.data: _w, payload.fields.tag: _v});
            final result = m.output('downstream_payload') as _Payload;
            widths.addAll({result.fields.data: _w, result.fields.tag: _v});
          } else {
            return null;
          }
          return LeanParameterization(
              values: values,
              widths: widths,
              children: children,
              widthEqualityProof: 'omega');
        });

LeanContract _adderContract({bool wrong = false}) =>
    LeanContract('SymbolicWideAdder',
        appliesTo: (m) => m is NativeAdder,
        outputs: (_) => {'sum': wrong ? '0#(W + 1)' : 'Rohd.Spec.addWide a b'},
        imports: const ['Rohd.Spec.Arith'],
        specifications: const ['Rohd.Spec.addWide'],
        proof: '''
apply BitVec.eq_of_toNat_eq
simp [BitVec.toNat_add, BitVec.toNat_append, BitVec.toNat_setWidth,
  Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_comm]
''');

const _padding = '''
have padding (x : BitVec W) :
    BitVec.cast (by omega : 1 + W = W + 1) (0#1 ++ x) = x.setWidth (W + 1) := by
  apply BitVec.eq_of_toNat_eq
  have fits : x.toNat < 2 ^ (W + 1) := by
    have := x.isLt
    simp only [Nat.pow_succ]
    omega
  simp [BitVec.toNat_append, BitVec.toNat_setWidth, Nat.mod_eq_of_lt fits]
''';

final _stageContract = LeanContract.reference('SymbolicReadyValid',
    appliesTo: (m) => m is ReadyValidRegister,
    reference: ReferenceReadyValidStage.new,
    proof: 'cases s; bv1_cases <;> simp <;> rfl');

Future<String> _sampledReplay(LeanModel hardware) async {
  final clock = hardware.top.input('clk').srcConnection!;
  final checks = await leanCosimTrace(hardware, clock, (cycle) {
    for (final port in hardware.top.inputs.entries) {
      if (port.key == 'clk') {
        continue;
      }
      final value = port.key == 'reset'
          ? (cycle < 2 ? 1 : 0)
          : cycle * (port.key.length + 1) + cycle ~/ 3;
      final bits =
          BigInt.from(value) & ((BigInt.one << port.value.width) - BigInt.one);
      hardware.driveInput(
          port.key, LogicValue.ofBigInt(bits, port.value.width));
    }
  }, cycles: 24);
  expectSystemVerilogAgrees(hardware, clk: clock);
  return checks;
}

({String clock, String value}) _storageState(LeanModel model) {
  final child = model.topDefinition.result.modelStateElements.entries
      .singleWhere((e) => e.value is RegisterFile);
  final definition = model.definitions.singleWhere(
      (d) => d.name == model.definitionNameOf(child.value as Module));
  final cell = definition.result.modelStateElements.entries
      .singleWhere((e) => e.value is Logic && !e.key.startsWith('previous_'));
  return (
    clock: '${child.key}.previous_clk',
    value: '${child.key}.${cell.key}'
  );
}

String _storageSample(String i) =>
    '⟨$i.clk, ⟨Rohd.Spec.normalize $i.data, Rohd.LV.ofBV 1#1, '
    '$i.reset, Rohd.LV.ofBV 0#W⟩⟩';

Future<String> _storageReplay(LeanModel hardware) async {
  final w = hardware.top.input('data').width;
  final zero = LogicValue.filled(w, LogicValue.zero);
  final ones = LogicValue.filled(w, LogicValue.one);
  final x = LogicValue.filled(w, LogicValue.x);
  final z = LogicValue.filled(w, LogicValue.z);
  final mixed = LogicValue.ofIterable([
    for (var i = 0; i < w; i++)
      [LogicValue.zero, LogicValue.one, LogicValue.x, LogicValue.z][i % 4]
  ]);
  final events = [
    for (final (clk, reset, data) in [
      (LogicValue.zero, LogicValue.zero, zero),
      (LogicValue.zero, LogicValue.one, z),
      (LogicValue.one, LogicValue.one, z),
      (LogicValue.zero, LogicValue.zero, z),
      (LogicValue.one, LogicValue.zero, z),
      (LogicValue.one, LogicValue.zero, ones),
      (LogicValue.zero, LogicValue.zero, ones),
      (LogicValue.one, LogicValue.zero, ones),
      (LogicValue.one, LogicValue.one, x),
      (LogicValue.zero, LogicValue.one, x),
      (LogicValue.one, LogicValue.one, x),
      (LogicValue.zero, LogicValue.zero, mixed),
      (LogicValue.one, LogicValue.zero, mixed),
      (LogicValue.zero, LogicValue.x, ones),
      (LogicValue.one, LogicValue.x, ones),
      (LogicValue.zero, LogicValue.one, zero),
      (LogicValue.one, LogicValue.one, zero),
      (LogicValue.zero, LogicValue.zero, ones),
      (LogicValue.x, LogicValue.zero, ones),
      (LogicValue.x, LogicValue.zero, zero),
      (LogicValue.one, LogicValue.zero, zero),
      (LogicValue.zero, LogicValue.one, z),
      (LogicValue.one, LogicValue.one, z),
    ])
      {'clk': clk, 'reset': reset, 'data': data}
  ];
  final rtl = systemVerilogFourState(hardware.top, events);
  if (rtl == null) {
    throw StateError(
        'Icarus Verilog is required for raw storage event replay.');
  }
  final rohd = await rohdEventTrace(hardware.top, events);
  expect([for (var i = 0; i < events.length; i++) rohd[i]['q'] != rtl[i]['q']],
      contains(true),
      reason: 'Startup/unsafe-trigger differences remain visible.');
  final rows = StringBuffer();
  const literal = LeanSynthesizer.fourStateLiteral;
  for (final (i, input) in events.indexed) {
    rows.writeln('(${literal(input['clk']!)}, ${literal(input['reset']!)}, '
        '${literal(input['data']!)}, ${literal(rtl[i]['q']!)}, '
        '${literal(rohd[i]['q']!)}),');
  }
  final t = hardware.topName;
  final regions = hardware.definitions
      .where((d) => d.result.hasExplicitParameters)
      .map((d) => '${d.name}.Valid')
      .join(', ');
  final valid = hardware.topDefinition.result.requiresValidity
      ? ' (by simp only [$regions]; omega)'
      : '';
  return '''
theorem ${t}_region {W : Nat} : $t.Valid W ↔ 0 < W := by
  simp only [$regions] <;> omega
#kernel_checked ${t}_region
def rows : List (LV 1 × LV 1 × LV $w × LV $w × LV $w) := [
$rows]
#guard (rows.foldl (fun (generated, rohd, ok) (clk, reset, data, rtl, observed) =>
  let i : $t.In $w := ⟨clk, reset, data⟩
  let next := $t.stepIn (W := $w)$valid generated i
  let reference := Spec.FourEvent.rohdNext true rohd
    ⟨clk, ⟨Spec.normalize data, LV.ofBV 1#1, reset, LV.ofBV 0#$w⟩⟩
  (next, reference, ok &&
    decide (($t.cycleIn (W := $w)$valid next i).out.q = rtl) &&
    decide (reference.value = observed)))
  ($t.init (W := $w), (⟨LV.ofBV 0#1, ⟨BitVec.allOnes $w, BitVec.allOnes $w⟩⟩ :
    Spec.FourEvent.State $w), true)).2.2
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  // The child sum contract and the parent cancellation law quantify over W.
  // Seed changes exercise binding; they do not supply the universal proof.
  test('symbolic arithmetic composes a checked HCL adder contract', () async {
    for (final w in [1, 8, 65]) {
      expect(
          await proveLeanClaimsFromContracts(
              'Arithmetic',
              {'W$w': () => _Arithmetic(w)},
              (t) => '{W : Nat} (h : $t.Valid W) (a b : BitVec W) :\n'
                  '    ($t h a b).recovered = a.setWidth (W + 1)',
              contracts: [_adderContract()],
              prefix: 'Reuse_',
              synthesizer: () => _synthesizer(w, 1),
              proof: (m) => '$_padding\n'
                  'simp [${m.definitionNames.join(', ')}, '
                  'Rohd.Spec.addWide, padding, BitVec.add_sub_cancel]',
              kernelChecked: true),
          1);
    }
  });

  // Nested payload fields stay independently sized across an actual HCL
  // interface boundary. The existing stage abstraction remains two-state.
  test('symbolic nested typed storage preserves a stalled ready-valid offer',
      () async {
    for (final (w, v) in [(1, 1), (8, 3), (65, 7)]) {
      expect(
          await proveLeanClaimsFromContracts(
              'TypedBuffer',
              {
                'W${w}V$v': () =>
                    _TypedBuffer(w, v, clock: SimpleClockGenerator(10).clk)
              },
              (t) => '{W V : Nat} (h : $t.Valid W V) (s : $t.State W V)\n'
                  '    (clk reset valid ready : BitVec 1)\n'
                  '    (payload : BitVec (1 + (V + W))) :\n'
                  '    let y := $t.out h s clk reset valid ready payload\n'
                  '    y.readyIn = (~~~y.occupied ||| ready) ∧\n'
                  '    y.validOut = y.occupied ∧\n'
                  '    (reset = 0#1 → y.validOut = 1#1 → ready = 0#1 →\n'
                  '      let next := $t.out h\n'
                  '        ($t.step h s clk reset valid ready payload)\n'
                  '        clk reset valid ready payload\n'
                  '      next.validOut = 1#1 ∧ next.payloadOut = y.payloadOut)',
              contracts: [_stageContract],
              prefix: 'Reuse_',
              synthesizer: () => _synthesizer(w, v),
              proof: (m) => 'cases s; rename_i child; cases child; '
                  'bv1_cases <;> simp [${m.unfoldNames.join(', ')}]',
              hardwareChecks: _sampledReplay,
              kernelChecked: true),
          1);
    }
  });

  // This is a one-entry, one-write/one-read port region, not a proof of
  // arbitrary RF geometry. Payload width and settled event histories vary.
  test('HCL storage reuses normalization and arbitrary four-state event runs',
      () async {
    for (final w in [1, 8, 65]) {
      late ({String clock, String value}) path;
      var validity = '';
      await proveLeanClaimsFromContracts(
          'StorageEvents',
          {'W$w': () => _Storage(w)},
          (t) => '''
{W : Nat} (h : $t.Valid W) (s : $t.State W) (events : List ($t.In W)) :
    let view : $t.State W → Spec.FourEvent.State W :=
      fun s => ⟨s.${path.clock}, s.${path.value}⟩
    view ($t.runState$validity s events) =
      events.foldl (fun state i => Spec.FourEvent.rtlNext true state
        ${_storageSample('i')}) (view s) ∧
    view ($t.init (W := W)) = ⟨LV.ofBV 0#1, LV.allX W⟩ ∧
    ∀ i, ($t.cycleIn$validity s i).out.q = (view s).value
''',
          contracts: const [],
          prefix: 'Reuse_',
          synthesizer: () => _synthesizer(w, 1, eventDriven: true),
          hardwareChecks: (hardware) {
            path = _storageState(hardware);
            validity =
                hardware.topDefinition.result.requiresValidity ? ' h' : '';
            return _storageReplay(hardware);
          },
          imports: const ['Rohd.Spec.Bitwise'],
          opens: const ['Rohd'],
          proof: (m) {
            final t = m.topName;
            final unfold = [
              ...m.unfoldNames.where((n) => !n.startsWith('Rohd.LV.')),
              '$t.stepIn',
              '$t.cycleIn',
              for (final d in m.definitions)
                if (d.isSequential) '${d.name}.init'
            ].join(', ');
            return '''
dsimp only
constructor
· unfold $t.runState
  apply Spec.runState_refines ($t.stepIn$validity)
    (fun state i => Spec.FourEvent.rtlNext true state ${_storageSample('i')})
    (fun state => (⟨state.${path.clock}, state.${path.value}⟩ : Spec.FourEvent.State W))
  intro state i
  simp [$unfold, Spec.FourEvent.rtlNext, Spec.FourRegister.rtlNext,
    Spec.FourRegister.tree, Spec.IfTree.rtl, Spec.xor_zero_normalizes,
    LV.same, LV.isTrue]
· constructor
  · simp [$unfold]
  · intro i
    simp [$unfold, LV.same, LV.isTrue]
''';
          },
          kernelChecked: true);
    }
  });

  // A correct parent identity must not mask a false child implementation law.
  test('the helper still checks child obligations with a custom parent proof',
      () async {
    await expectLater(
        proveLeanClaimsFromContracts(
            'WrongAdder',
            {'W3': () => _Arithmetic(3)},
            (t) => '{W : Nat} (h : $t.Valid W) (a b : BitVec W) :\n'
                '    ($t h a b).recovered = ($t h a b).recovered',
            contracts: [_adderContract(wrong: true)],
            prefix: 'Reuse_',
            synthesizer: () => _synthesizer(3, 1),
            proof: (_) => 'rfl',
            hardwareChecks: (m) => m.sampledGuards(),
            kernelChecked: true),
        throwsA(isA<TestFailure>().having((failure) => failure.message,
            'message', contains('unsolved goals'))));
  });

  // A kernel-only parent does not make a compiled child proof kernel-only.
  test('kernel-only reuse audits compiled child contracts too', () async {
    final contract = LeanContract('FiniteCommutedAdder',
        appliesTo: (m) => m is NativeAdder,
        outputs: (_) => {'sum': 'Rohd.Spec.addWide b a'},
        imports: const ['Rohd.Spec.Arith'],
        specifications: const ['Rohd.Spec.addWide'],
        proof: 'revert a b; native_decide');
    Future<int> check({bool kernelChecked = false}) =>
        proveLeanClaimsFromContracts(
            'FiniteAudit',
            {'W2': () => _Arithmetic(2)},
            (t) => '(a b : BitVec 2) :\n'
                '    ($t a b).recovered = ($t a b).recovered',
            contracts: [contract],
            prefix: 'Reuse_',
            proof: (_) => 'rfl',
            kernelChecked: kernelChecked);
    expect(await check(), 1);
    await expectLater(
        check(kernelChecked: true),
        throwsA(isA<TestFailure>().having(
            (failure) => failure.message,
            'message',
            allOf(contains('FiniteCommutedAdder'),
                contains('depends on axioms beyond')))));
  });

  // Event models may not silently fall back to sampled-clock replay.
  test('event-driven contract reuse requires explicit hardware event checks',
      () async {
    await expectLater(
        proveLeanClaimsFromContracts(
            'Events', {'W3V2': () => _TypedBuffer(3, 2)}, (_) => ': True',
            contracts: const [],
            prefix: 'Reuse_',
            synthesizer: () => _synthesizer(3, 2, eventDriven: true),
            proof: (_) => 'trivial'),
        throwsArgumentError);
  });
}
