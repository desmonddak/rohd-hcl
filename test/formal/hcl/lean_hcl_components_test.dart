// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_components_test.dart
// Machine-checked Lean 4 proofs about ROHD-HCL components.
//
// The synthesizer itself and ROHD's primitives are validated in
// test/formal/rohd; these tests rely on that foundation.
//
// 2026 November 24
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

/// Generated HCL models live in the `RohdHcl` Lean library.
LeanSynthesizer _synthesizer(
        {bool invalidConstantsAsZero = false, bool genericWidths = false}) =>
    LeanSynthesizer(
        library: 'RohdHcl',
        invalidConstantsAsZero: invalidConstantsAsZero,
        genericWidths: genericWidths);

/// Proves [body] about [model] with the integer specifications in scope.
Future<void> _prove(LeanModel model, String body) =>
    expectLeanProofs(model, body,
        imports: const ['Rohd.Spec.Arith'], opens: const ['Rohd.Spec']);

ReadyValidElasticPipeline<Logic> _elasticPipeline(int width) =>
    ReadyValidElasticPipeline(
        clk: Logic(name: 'clk'),
        reset: Logic(name: 'reset'),
        upstream: ReadyValidInterface(Logic(name: 'd', width: width)),
        downstream: ReadyValidInterface(Logic(name: 'd', width: width)),
        depth: 2);

Future<LeanModel> _model(Module m, {LeanSynthesizer? synthesizer}) async {
  await m.build();
  return LeanModel(m, synthesizer: synthesizer ?? _synthesizer());
}

Future<LeanModel> _rippleCarryAdder(int width) => _model(RippleCarryAdder(
    Logic(name: 'a', width: width), Logic(name: 'b', width: width),
    carryIn: Logic(name: 'cin'),
    definitionName: 'LeanTestRippleCarryAdder_W$width'));

Future<LeanModel> _prefixAdder(int width,
        ParallelPrefixGenerator<GeneratePropagate> gen, String tag) =>
    _model(ParallelPrefixAdder(
        Logic(name: 'a', width: width), Logic(name: 'b', width: width),
        ppGen: gen, definitionName: 'LeanTestPrefixAdder_${tag}_W$width'));

Future<LeanModel> _shiftRegister({Logic? enable}) =>
    _model(ShiftRegister(Logic(name: 'd', width: 8),
        clk: Logic(name: 'clk'),
        depth: 3,
        enable: enable,
        definitionName: 'LeanTestShiftRegister${enable == null ? '' : '_En'}'));

/// The shift register with its data width left symbolic.
Future<LeanModel> _anyWidthShiftRegister(int width) => _model(
    ShiftRegister(Logic(name: 'd', width: width),
        clk: Logic(name: 'clk'),
        reset: Logic(name: 'reset'),
        depth: 3,
        definitionName: 'LeanTestShiftRegister_AnyWidth'),
    synthesizer: _synthesizer(genericWidths: true));

Future<LeanModel> _pipeline() => _model(_elasticPipeline(8));

/// The pipeline with its payload width left symbolic.
Future<LeanModel> _anyWidthPipeline(int width) async {
  final pipeline = _elasticPipeline(width);
  await pipeline.build();
  return LeanModel(pipeline,
      synthesizer: _synthesizer(genericWidths: true),
      name: 'ReadyValidElasticPipeline_D2_AnyWidth');
}

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  group('HCL model generation', () {
    test('combinational hierarchy becomes one definition per module', () async {
      final model = await _rippleCarryAdder(4);
      expect(model.isSequential, isFalse);
      expect(model.topName, 'LeanTestRippleCarryAdder_W4');
      expect(model.definitionNames, hasLength(2));
      final child = model.definitions.first;
      expect(child.name, startsWith('FullAdder_W1_'));
      final top = model.topDefinition.source;
      expect(
          top,
          contains('def LeanTestRippleCarryAdder_W4 (a : BitVec 4) '
              '(b : BitVec 4) (carryIn : BitVec 1)'));
      expect(top, contains('import ${child.moduleName}'));
      expect(top, contains('${child.name} '));
      expect(model.unfoldTactic, contains(child.name));
    });

    test('sequential blocks produce state named after their receivers',
        () async {
      final model = await _shiftRegister();
      expect(model.isSequential, isTrue);
      final src = model.topDefinition.source;
      expect(src, contains('structure LeanTestShiftRegister.State where'));
      for (final stage in ['data_stage_0', 'data_stage_1', 'data_stage_2']) {
        expect(src, contains('  $stage : BitVec 8'));
      }
      expect(src, contains('data_out := s.data_stage_2'));
      expect(src, contains('def LeanTestShiftRegister.moore'));
      expect(model.unfoldTactic, contains('LeanTestShiftRegister.cycle'));
    });

    test('composed stages classify Moore and Mealy outputs', () async {
      final model = await _pipeline();
      final src = model.topDefinition.source;
      final moore = src.substring(src.indexOf('.Moore where'),
          src.indexOf('deriving', src.indexOf('.Moore where')));
      expect(moore, contains('downstream_valid'));
      expect(moore, isNot(contains('upstream_ready')));
      // Stage 1 consumes stage 0's Moore outputs without needing its inputs.
      expect(src, contains('.moore s.ready_valid_pipeline_stage_0'));
      expect(model.definitionNames, hasLength(3));
    });

    test('child definitions are content-addressed', () async {
      final a = await _prefixAdder(8, KoggeStone.new, 'KS');
      final b = await _prefixAdder(8, KoggeStone.new, 'KS');
      final c = await _prefixAdder(16, KoggeStone.new, 'KS');
      expect(a.definitions.first.name, b.definitions.first.name);
      expect(a.definitions.first.name, isNot(c.definitions.first.name));
      expect(a.definitions.first.name, startsWith('KoggeStone_'));
    });

    test("a FIFO with don't-care read data translates", () async {
      final fifo = Fifo(Logic(name: 'clk'), Logic(name: 'reset'),
          writeEnable: Logic(name: 'we'),
          writeData: Logic(name: 'wd', width: 8),
          readEnable: Logic(name: 're'),
          depth: 4);
      final model = await _model(fifo,
          synthesizer: _synthesizer(invalidConstantsAsZero: true));
      expect(model.isSequential, isTrue);
      expect(
          model.topDefinition.source, contains('structure Fifo_D4_W8.State'));
    });
  });

  group('Lean proofs', () {
    test('RippleCarryAdder W4 matches simulation and is addWideCarry',
        () async {
      final model = await _rippleCarryAdder(4);
      await _prove(model, '''
${model.exhaustiveGuards()}
theorem ${model.topName}_correct (a b : BitVec 4) (cin : BitVec 1) :
    (${model.topName} a b cin).sum = addWideCarry a b cin := by
  ${model.bvDecideTactic(specifications: ['addWideCarry'])}
''');
    });

    for (final (gen, tag) in [(KoggeStone.new, 'KS'), (BrentKung.new, 'BK')]) {
      test('ParallelPrefixAdder $tag W8 is addWide', () async {
        final model = await _prefixAdder(8, gen, tag);
        await _prove(model, '''
theorem ${model.topName}_correct (a b : BitVec 8) :
    (${model.topName} a b).sum = addWide a b := by
  ${model.bvDecideTactic(specifications: ['addWide'])}
''');
      });
    }

    test('ShiftRegister depth 3 has latency exactly 3', () async {
      final model = await _shiftRegister();
      final t = model.topName;
      await _prove(model, '''
theorem ${t}_latency (s : $t.State) (d0 d1 d2 d3 : BitVec 8)
    (c0 c1 c2 c3 : BitVec 1) :
    ($t.out ($t.step ($t.step ($t.step s d0 c0) d1 c1) d2 c2) d3 c3).data_out
      = d0 := by
  ${model.bvDecideTactic()}

theorem ${t}_not_early (s : $t.State) (d0 d1 d2 : BitVec 8)
    (c0 c1 c2 : BitVec 1) :
    ($t.out ($t.step ($t.step s d0 c0) d1 c1) d2 c2).data_out
      = s.data_stage_0 := by
  ${model.bvDecideTactic()}
''');
    });

    test('ShiftRegister with enable holds when disabled', () async {
      final model = await _shiftRegister(enable: Logic(name: 'en'));
      final t = model.topName;
      final src = model.topDefinition.source;
      // Port order follows the ROHD input order: data_in, clk, enable.
      expect(
          src,
          contains(
              '(data_in : BitVec 8) (clk : BitVec 1) (enable : BitVec 1)'));
      await _prove(model, '''
theorem ${t}_hold (s : $t.State) (d : BitVec 8) (c : BitVec 1) :
    $t.step s d c 0#1 = s := by
  ext <;> ${model.bvDecideTactic()}

theorem ${t}_shift (s : $t.State) (d : BitVec 8) (c : BitVec 1) :
    ($t.step s d c 1#1).data_stage_0 = d ∧
    ($t.step s d c 1#1).data_stage_1 = s.data_stage_0 ∧
    ($t.step s d c 1#1).data_stage_2 = s.data_stage_1 := by
  ${model.bvDecideTactic()}
''');
    });

    test('ShiftRegister latency is proved once for every data width', () async {
      final hashes = <String>{};
      for (final width in [1, 8, 64, 200]) {
        hashes.add(
            (await _anyWidthShiftRegister(width)).topDefinition.contentHash);
      }
      expect(hashes, hasLength(1));
      final model = await _anyWidthShiftRegister(8);
      expect(model.topDefinition.widthParameters, hasLength(1));
      final t = model.topName;
      await _prove(model, '''
theorem ${t}_latency {w : Nat} (s : $t.State w) (d0 d1 d2 d3 : BitVec w)
    (c0 c1 c2 c3 r3 : BitVec 1) :
    ($t.out ($t.step ($t.step ($t.step s d0 c0 0#1) d1 c1 0#1) d2 c2 0#1)
        d3 c3 r3).data_out = d0 := by
  ${model.bv1CasesTactic()}

theorem ${t}_reset {w : Nat} (s : $t.State w) (d0 d1 : BitVec w)
    (c0 c1 r1 : BitVec 1) :
    ($t.out ($t.step s d0 c0 1#1) d1 c1 r1).data_out = 0#w := by
  ${model.bv1CasesTactic()}

${model.kernelCheckedAudit('${t}_latency')}
''');
    });

    test('Counter increments by one while enabled below its maximum', () async {
      final model = await _model(Counter.simple(
          clk: Logic(name: 'clk'),
          reset: Logic(name: 'reset'),
          enable: Logic(name: 'en'),
          maxValue: 9));
      final t = model.topName;
      final src = model.topDefinition.source;
      expect(
          src,
          contains(
              '(enable_0 : BitVec 1) (clk : BitVec 1) (reset : BitVec 1)'));
      await _prove(model, '''
theorem ${t}_increment (s : $t.State) (c : BitVec 1)
    (hBelow : BitVec.ult s.count 9#4) :
    ($t.step s 1#1 c 0#1).count = s.count + 1#4 := by
  ${model.bvDecideTactic()}

theorem ${t}_hold (s : $t.State) (c : BitVec 1)
    (hInRange : BitVec.ule s.count 9#4) :
    ($t.step s 0#1 c 0#1).count = s.count := by
  ${model.bvDecideTactic()}

theorem ${t}_reset (s : $t.State) (e c : BitVec 1) :
    ($t.step s e c 1#1).count = 0#4 := by
  ${model.bvDecideTactic()}
''');
    });

    test('Counter and Sum agree on the FIFO ring successor', () async {
      final checks = LeanChecks();
      for (final (depth, prefill) in [(1, 1), (3, 2), (5, 5), (8, 7)]) {
        final width = widthFor(depth);
        final last = '${depth - 1}#$width';
        final initial = '${prefill % depth}#$width';
        final counter = await _model(Counter.simple(
            clk: Logic(),
            reset: Logic(),
            enable: Logic(),
            width: width,
            maxValue: depth - 1,
            resetValue: prefill % depth,
            name: 'write_pointer'));
        final sum = await _model(Sum(
            [SumInterface(width: width, fixedAmount: 1)],
            initialValue: Logic(width: width),
            maxValue: depth - 1,
            width: width));
        final circular = depth == 1
            ? null
            : await _model(
                CircularPointer(Logic(), Logic(), Logic(), slots: depth));
        final c = counter.topName;
        final a = sum.topName;
        const specification = ['ringSuccessor'];
        checks.add(
            counter,
            '''
theorem $c.advance (s : $c.State) (en clk : BitVec 1)
    (h : s.count ≤ $last) :
    ($c.step s en clk 0#1).count =
      if en = 1#1 then ringSuccessor $last s.count else s.count := by
  ${counter.bvDecideTactic(specifications: specification)}

theorem $c.resetPointer (s : $c.State) (en clk : BitVec 1) :
    ($c.step s en clk 1#1).count = $initial := by
  ${counter.bvDecideTactic()}

theorem $c.inRange (s : $c.State) (en clk : BitVec 1)
    (h : s.count ≤ $last) : ($c.step s en clk 0#1).count ≤ $last := by
  rw [$c.advance s en clk h]
  split
  · exact ringSuccessor_inRange (by decide) h
  · exact h

theorem $a.lookAhead (index : BitVec $width) (h : index ≤ $last) :
    ($a index).sum = ringSuccessor $last index := by
  ${sum.bvDecideTactic(specifications: specification)}

-- A separate lookahead can use the same law, but is not needed to
-- describe the enabled counter's next address.
theorem $c.lookAheadAgrees (s : $c.State) (clk : BitVec 1)
    (h : s.count ≤ $last) :
    ($a s.count).sum = ($c.step s 1#1 clk 0#1).count := by
  rw [$a.lookAhead s.count h, $c.advance s 1#1 clk h, if_pos rfl]

${circular == null ? '' : '''
theorem ${circular.topName}.advance (s : ${circular.topName}.State)
    (clk en : BitVec 1) (h : s.current ≤ $last) :
    (${circular.topName}.step s clk 0#1 en).current =
      if en = 1#1 then ringSuccessor $last s.current else s.current := by
  ${circular.bvDecideTactic(specifications: specification)}
'''}
''',
            others: [sum, if (circular != null) circular],
            suffix: 'RingPointer_D$depth',
            imports: const ['RohdHcl.Spec.Fifo'],
            opens: const ['RohdHcl.Spec']);
      }
      await checks.run();
    });

    test('two composed ready/valid stages transfer with latency 2', () async {
      final model = await _pipeline();
      final t = model.topName;
      await _prove(model, '''
/-- From empty with downstream ready, a beat accepted at cycle 0 appears
downstream exactly two cycles later. -/
theorem ${t}_latency (s : $t.State) (d0 d1 d2 : BitVec 8) (v1 v2 : BitVec 1)
    (h0 : s.ready_valid_pipeline_stage_0.occupied = 0#1)
    (h1 : s.ready_valid_pipeline_stage_1.occupied = 0#1) :
    ($t.out ($t.step ($t.step s 0#1 0#1 d0 1#1 1#1) 0#1 0#1 d1 v1 1#1)
        0#1 0#1 d2 v2 1#1).downstream_valid = 1#1 ∧
    ($t.out ($t.step ($t.step s 0#1 0#1 d0 1#1 1#1) 0#1 0#1 d1 v1 1#1)
        0#1 0#1 d2 v2 1#1).downstream_d = d0 := by
  ${model.bvDecideTactic()}

/-- Not one cycle earlier. -/
theorem ${t}_not_early (s : $t.State) (d0 d1 : BitVec 8) (v1 r1 : BitVec 1)
    (h0 : s.ready_valid_pipeline_stage_0.occupied = 0#1)
    (h1 : s.ready_valid_pipeline_stage_1.occupied = 0#1) :
    ($t.out ($t.step s 0#1 0#1 d0 1#1 1#1) 0#1 0#1 d1 v1 r1).downstream_valid
      = 0#1 := by
  ${model.bvDecideTactic()}

/-- A beat accepted while stage 0 is free is captured there. -/
theorem ${t}_accept (s : $t.State) (d : BitVec 8) (r : BitVec 1)
    (hFree : s.ready_valid_pipeline_stage_0.occupied = 0#1) :
    ($t.step s 0#1 0#1 d 1#1 r).ready_valid_pipeline_stage_0.occupied = 1#1 ∧
    ($t.step s 0#1 0#1 d 1#1 r).ready_valid_pipeline_stage_0.d = d := by
  ${model.bvDecideTactic()}

/-- Backpressure: full and stalled means not ready and no data movement. -/
theorem ${t}_stall (s : $t.State) (d : BitVec 8) (v : BitVec 1)
    (h0 : s.ready_valid_pipeline_stage_0.occupied = 1#1)
    (h1 : s.ready_valid_pipeline_stage_1.occupied = 1#1) :
    ($t.out s 0#1 0#1 d v 0#1).upstream_ready = 0#1 ∧
    ($t.step s 0#1 0#1 d v 0#1).ready_valid_pipeline_stage_0.d
      = s.ready_valid_pipeline_stage_0.d ∧
    ($t.step s 0#1 0#1 d v 0#1).ready_valid_pipeline_stage_1.d
      = s.ready_valid_pipeline_stage_1.d := by
  ${model.bvDecideTactic()}
''');
    });

    test('the ready/valid pipeline is proved once for every payload width',
        () async {
      // Instances of different widths are the same Lean definition...
      final hashes = <String>{};
      for (final width in [1, 8, 32]) {
        hashes.add((await _anyWidthPipeline(width)).topDefinition.contentHash);
      }
      expect(hashes, hasLength(1));
      final model = await _anyWidthPipeline(8);
      expect(model.topDefinition.widthParameters, ['w_upstream_d']);
      final t = model.topName;
      // ...so one theorem covers them all.
      await _prove(model, '''
theorem ${t}_latency {w : Nat} (s : $t.State w) (d0 d1 d2 : BitVec w)
    (v1 v2 : BitVec 1)
    (h0 : s.ready_valid_pipeline_stage_0.occupied = 0#1)
    (h1 : s.ready_valid_pipeline_stage_1.occupied = 0#1) :
    ($t.out ($t.step ($t.step s 0#1 0#1 d0 1#1 1#1) 0#1 0#1 d1 v1 1#1)
        0#1 0#1 d2 v2 1#1).downstream_valid = 1#1 ∧
    ($t.out ($t.step ($t.step s 0#1 0#1 d0 1#1 1#1) 0#1 0#1 d1 v1 1#1)
        0#1 0#1 d2 v2 1#1).downstream_d = d0 := by
  ${model.bv1CasesTactic(using: ['h0', 'h1'])}

${model.kernelCheckedAudit('${t}_latency')}
''');
    });
  }, timeout: const Timeout(Duration(minutes: 5)));
}
