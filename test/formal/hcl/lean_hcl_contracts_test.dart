// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_contracts_test.dart
// Lean proofs of components from the contracts of what they are given,
// which hold whichever implementation that is.
//
// 2026 November 28
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

typedef _AdderGenerator = Adder Function(Logic a, Logic b, {Logic? carryIn});

/// Every architecture of adder, by a name for its models.
final _adders = <String, _AdderGenerator>{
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

/// A component that [build] makes around an adder, with each architecture.
Map<String, Module Function()> _withEachAdder(
        Module Function(_AdderGenerator adder) build) =>
    {
      for (final MapEntry(key: tag, value: adder) in _adders.entries)
        tag: () => build(adder)
    };

Logic _in(String name, int width) => leanInput(name, width);

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  test('the declared contract matches plain adders with or without carry', () {
    for (final adder in _adders.values) {
      for (final carryIn in [null, _in('c', 1)]) {
        expect(
          Adder.leanContract.appliesTo(
            adder(_in('a', 4), _in('b', 4), carryIn: carryIn),
          ),
          isTrue,
        );
      }
    }
    // These extend Adder, and do more than add or have more to say.
    for (final other in [
      OnesComplementAdder(_in('a', 4), _in('b', 4)),
      TrivialCompoundAdder(_in('a', 4), _in('b', 4)),
      SignMagnitudeAdder(_in('sa', 1), _in('a', 4), _in('sb', 1), _in('b', 4)),
    ]) {
      expect(Adder.leanContract.appliesTo(other), isFalse,
          reason: other.definitionName);
    }
  });

  group('proved once, whichever adder it is given', () {
    test('a compression tree multiplier multiplies', () async {
      const w = 6;
      expect(
          await proveLeanClaimsFromContracts(
              'CompressionTree_W$w',
              _withEachAdder((adder) => CompressionTreeMultiplier(
                  _in('a', w), _in('b', w),
                  adderGen: adder)),
              (t) => '(a b : BitVec $w) :\n    ($t a b).product = '
                  'a.setWidth ${2 * w} * b.setWidth ${2 * w}',
              contracts: [Adder.leanContract],
              prefix: 'LeanContracts_',
              satSeconds: 60),
          1);
    });

    test('a ones complement adder subtracts', () async {
      const w = 6;
      expect(
          await proveLeanClaimsFromContracts(
              'OnesComplementSubtract_W$w',
              _withEachAdder((adder) => OnesComplementAdder(
                  _in('a', w), _in('b', w),
                  subtract: StaticOrRuntimeParameter.staticValue(value: true),
                  adderGen: adder)),
              (t) => '(a b : BitVec $w) :\n'
                  '    signedValue ($t a b).sign ($t a b).sum ${w + 2} =\n'
                  '      a.setWidth ${w + 2} - b.setWidth ${w + 2} ∧\n'
                  '    ($t a b).sign = BitVec.ofBool (a.ule b)',
              contracts: [Adder.leanContract],
              prefix: 'LeanContracts_',
              specifications: const ['signedValue']),
          1);
    });

    test(
      'single-path float addition reuses the nested adder contract',
      () async {
        FloatingPoint operand() =>
            FloatingPoint(exponentWidth: 2, mantissaWidth: 3);
        FloatingPointAdderSinglePath around(
                _AdderGenerator adder, FloatingPoint a, FloatingPoint b) =>
            FloatingPointAdderSinglePath(
              a,
              b,
              adderGen: (a, b, {carryIn, name = 'adder'}) =>
                  adder(a, b, carryIn: carryIn),
            );

        // Every pair of operands with each adder, against the value model:
        // 2^12 pairs, which cost far less to simulate than the proof below.
        const pairs = 1 << 12;
        final simulated = [
          for (final adder in _adders.values)
            () {
              final a = operand();
              final b = operand();
              return (a: a, b: b, sum: around(adder, a, b).sum);
            }()
        ];
        FloatingPointValuePopulator populator() =>
            FloatingPointValue.populator(exponentWidth: 2, mantissaWidth: 3);
        final expected = List<FloatingPointValue?>.filled(pairs, null);
        void check(BigInt index) {
          final pair = index.toInt() % pairs;
          final dut = simulated[index.toInt() ~/ pairs];
          final a = LogicValue.ofInt(pair & 63, 6);
          final b = LogicValue.ofInt(pair >> 6, 6);
          dut.a.put(a);
          dut.b.put(b);
          final want = expected[pair] ??= populator()
              .add(populator().ofLogicValue(a), populator().ofLogicValue(b));
          final sum = dut.sum.value;
          if (want.isNaN
              ? !populator().ofLogicValue(sum).isNaN
              : sum != want.value) {
            throw StateError('${_adders.keys.elementAt(index.toInt() ~/ pairs)}'
                ': $a + $b gave $sum, expected ${want.value}.');
          }
        }

        // The same of every pair at once, proved of the adder with whatever
        // meets the contract inside it, and so once for the six.
        Future<LeanChecks> proof() async {
          final variants =
              _withEachAdder((adder) => around(adder, operand(), operand()));
          final checks = LeanChecks();
          final physical = <String>{};
          List<String>? shared;
          for (final MapEntry(key: tag, value: build) in variants.entries) {
            final module = build();
            await module.build();
            final hardware = LeanModel(
              module,
              synthesizer:
                  LeanSynthesizer(library: 'RohdHcl', plainLocals: true),
              name: 'SinglePathNested_$tag',
            );
            physical.add(hardware.topDefinition.contentHash);
            final model = await hardware.abstracted(
              [Adder.leanContract],
              recursive: true,
              name: 'SinglePathNested_E2M3',
            );
            expect(
              model.opened
                  .any((cut) => !module.subModules.contains(cut.module)),
              isTrue,
              reason: 'Nested adder in $tag',
            );
            final definitions = model.definitions.map((d) => d.source).toList();
            if (shared == null) {
              shared = definitions;
              final t = model.topName;
              checks.add(
                model,
                '''
${model.sampledGuards()}
theorem ${t}_rounds (a b : BitVec 6) :
    FP.meets 2 3 ($t a b).sum (FP.add 2 3 2 3 7 .nearestEven a b) = true := by
  float_unfold
  ${model.bvDecideTactic()}
''',
                suffix: 'Claim',
                imports: const ['RohdHcl.Spec'],
                opens: const ['RohdHcl.Spec'],
              );
            } else {
              expect(definitions, shared,
                  reason: 'Nested definitions for $tag');
            }
            checks.addContractChecks(model);
          }
          expect(physical.length, greaterThan(1));
          return checks;
        }

        await expectCompleteChecks([
          CompleteObligation('LeanContracts_SinglePathNested_E2M3',
              cases: BigInt.from(simulated.length * pairs),
              check: check,
              proof: proof)
        ],
            // Both are slower than most. The proof takes one to four
            // minutes, and a first estimate of the cases is several times
            // what they take.
            budget: const Duration(minutes: 2),
            // Enough for each of the six adders to be simulated at speed.
            sampleCases: 512,
            unmeasuredProof: const Duration(minutes: 2));
      },
    );
  });

  group('a ready/valid pipeline, from the contract of its stages', () {
    const width = 8;

    // Three stages: an odd number, and a count of beats that does not
    // fill its bits.
    for (final depth in [1, 3]) {
      test('depth $depth: latency, backpressure and the count of beats',
          () async {
        final pipeline = ReadyValidElasticPipeline(
            clk: Logic(name: 'clk'),
            reset: Logic(name: 'reset'),
            upstream: ReadyValidInterface(Logic(name: 'd', width: width)),
            downstream: ReadyValidInterface(Logic(name: 'd', width: width)),
            depth: depth);
        await pipeline.build();
        // Plain names, so that the stages, which differ only in the names
        // of the signals inside them, are one definition.
        final model = await LeanModel(pipeline,
                synthesizer:
                    LeanSynthesizer(library: 'RohdHcl', plainLocals: true),
                name: 'LeanContracts_Pipeline_D$depth')
            .abstracted([readyValidStageContract],
                name: 'LeanContracts_Pipeline_D${depth}_FromStages');
        expect(model.opened, hasLength(depth));
        final t = model.topName;

        // The state of each stage, first to last, in a state `s`.
        final stages = pipeline.subModules
            .whereType<ReadyValidRegister>()
            .toList()
          ..sort((a, b) => a.name.compareTo(b.name));
        List<String> stage(String s) =>
            [for (final each in stages) '$s.${model.instanceNameOf(each)}'];
        final count = pipeline.occupancy.width;
        String held(String s) => stage(s)
            .map((each) => '$each.occupied.setWidth $count')
            .join(' + ');

        // The inputs of a cycle are the clock, the reset, a beat, whether
        // it is offered, and whether one is taken. The first beat is
        // offered, the rest may be, and every one is taken.
        String after(int cycles) =>
            [for (var cycle = 0; cycle < cycles; cycle++) cycle].fold(
                's',
                (state, cycle) => '($t.step $state 0#1 0#1 d$cycle '
                    '${cycle == 0 ? '1#1' : 'v$cycle'} 1#1)');
        final beats = [for (var i = 0; i <= depth; i++) 'd$i'].join(' ');
        final offered = [for (var i = 1; i <= depth; i++) 'v$i'].join(' ');
        final empty = [
          for (final (index, each) in stage('s').indexed)
            '(h$index : $each.occupied = 0#1)'
        ].join(' ');
        final full = [
          for (final (index, each) in stage('s').indexed)
            '(h$index : $each.occupied = 1#1)'
        ].join(' ');
        const stalled = '0#1 0#1 d v 0#1';
        const any = 'clk reset d v r';
        final proof = model.bvDecideTactic();

        final checks = LeanChecks()
          ..add(
              model,
              '''
/-- A beat taken by an empty pipeline whose output is taken comes out
$depth cycles later. -/
theorem ${t}_latency (s : $t.State) ($beats : BitVec $width)
    ($offered : BitVec 1) $empty :
    ($t.out ${after(depth)} 0#1 0#1 d$depth v$depth 1#1).downstream_valid
      = 1#1 ∧
    ($t.out ${after(depth)} 0#1 0#1 d$depth v$depth 1#1).downstream_d
      = d0 := by
  $proof

/-- And not a cycle sooner. -/
theorem ${t}_not_early (s : $t.State) ($beats : BitVec $width)
    ($offered r : BitVec 1) $empty :
    ($t.out ${after(depth - 1)} 0#1 0#1 d${depth - 1} ${depth == 1 ? '1#1' : 'v${depth - 1}'} r).downstream_valid = 0#1 := by
  $proof

/-- A full pipeline whose output is not taken takes nothing and keeps
every beat where it is. -/
theorem ${t}_stall (s : $t.State) (d : BitVec $width) (v : BitVec 1) $full :
    ($t.out s $stalled).upstream_ready = 0#1 ∧
    ${[
                for (final (index, each) in stage('s').indexed)
                  '${stage('($t.step s $stalled)')[index]}.d = $each.d'
              ].join(' ∧\n    ')} := by
  $proof

/-- The count of beats is the number of stages that hold one, after any
cycle before which it was. -/
theorem ${t}_count (s : $t.State) (clk reset v r : BitVec 1)
    (d : BitVec $width) (h : s.occupancy = ${held('s')}) :
    ($t.step s $any).occupancy = ${held('($t.step s $any)')} := by
  $proof

/-- And after a reset, when it is zero. -/
theorem ${t}_reset (s : $t.State) (clk v r : BitVec 1) (d : BitVec $width) :
    ($t.step s clk 1#1 d v r).occupancy = 0#$count ∧
    ${held('($t.step s clk 1#1 d v r)')} = 0#$count := by
  $proof
''',
              suffix: 'Claims')
          ..addContractChecks(model);
        await checks.run();
      });
    }

    test('a buffer that passes a beat in the cycle it arrives is refused',
        () async {
      final pipeline = ReadyValidElasticPipeline(
          clk: Logic(name: 'clk'),
          reset: Logic(name: 'reset'),
          upstream: ReadyValidInterface(Logic(name: 'd', width: width)),
          downstream: ReadyValidInterface(Logic(name: 'd', width: width)),
          depth: 2,
          fallThrough: true);
      await pipeline.build();
      // Its outputs depend on its inputs within the cycle, which those of
      // a stage that registers do not, so it cannot be put for one.
      final mistaken = LeanContract.reference('ReadyValidStage',
          appliesTo: (module) => module is ReadyValidFallThroughBuffer,
          reference: ReferenceReadyValidStage.new);
      await expectLater(
          LeanModel(pipeline, synthesizer: LeanSynthesizer(library: 'RohdHcl'))
              .abstracted([mistaken]),
          throwsA(isA<LeanSynthesisException>().having((e) => e.message,
              'message', contains('do not depend on its inputs'))));
    });
  });

  test('pipeline stage transition composes through the inductive model',
      () async {
    for (final depth in [1, 3]) {
      final pipeline = ReadyValidElasticPipeline(
          clk: Logic(name: 'clk'),
          reset: Logic(name: 'reset'),
          upstream: ReadyValidInterface(Logic(name: 'd', width: 8)),
          downstream: ReadyValidInterface(Logic(name: 'd', width: 8)),
          depth: depth);
      await pipeline.build();
      final model = await LeanModel(pipeline,
              synthesizer:
                  LeanSynthesizer(library: 'RohdHcl', plainLocals: true),
              name: 'ReadyValidPipeline_D${depth}_InductiveCount')
          .abstracted([readyValidStageContract],
              name: 'ReadyValidPipeline_D${depth}_InductiveCount_FromStage');
      final t = model.topName;
      final stages = pipeline.subModules
          .whereType<ReadyValidRegister>()
          .toList()
        ..sort((a, b) => a.name.compareTo(b.name));
      String occupied(String state) {
        final bits = [
          for (final each in stages)
            '($state.${model.instanceNameOf(each)}.occupied == 1#1)'
        ].join(', ');
        return '[$bits]';
      }

      final proof = model.bvDecideTactic(specifications: [
        '${t}_occupied',
        'RohdHcl.Spec.pipelineReady',
        'RohdHcl.Spec.pipelineNextOccupied',
        'RohdHcl.Spec.pipelineOutputValid',
        'List.cons.injEq',
      ]);
      final checks = LeanChecks()..add(model, '''
def ${t}_occupied (s : $t.State) : List Bool := ${occupied('s')}

theorem ${t}_stageTransition (s : $t.State) (d : BitVec 8)
    (v r : BitVec 1) :
    ${occupied('($t.step s 0#1 0#1 d v r)')} =
      pipelineNextOccupied (${t}_occupied s) (v == 1#1) (r == 1#1) := by
  $proof

theorem ${t}_stageSignals (s : $t.State) (d : BitVec 8)
    (v r : BitVec 1) :
    (($t.out s 0#1 0#1 d v r).upstream_ready == 1#1) =
        pipelineReady (${t}_occupied s) (r == 1#1) ∧
    (($t.out s 0#1 0#1 d v r).downstream_valid == 1#1) =
        pipelineOutputValid (${t}_occupied s) := by
  $proof

theorem ${t}_stageCountConserves (s : $t.State) (d : BitVec 8)
    (v r : BitVec 1) :
    pipelineCount (${occupied('($t.step s 0#1 0#1 d v r)')}) +
        (((($t.out s 0#1 0#1 d v r).downstream_valid == 1#1) &&
          (r == 1#1)).toNat) =
      pipelineCount (${t}_occupied s) +
        ((v == 1#1) &&
          (($t.out s 0#1 0#1 d v r).upstream_ready == 1#1)).toNat := by
  have ⟨outputValidMatches, inputReadyMatches⟩ := ${t}_stageSignals s d v r
  rw [${t}_stageTransition s d v r, outputValidMatches, inputReadyMatches]
  exact pipelineNext_count (${t}_occupied s) (v == 1#1) (r == 1#1)

theorem ${t}_fullStalls (s : $t.State) (d : BitVec 8) (v : BitVec 1)
    (full : ∀ bit ∈ ${t}_occupied s, bit = true) :
    (($t.out s 0#1 0#1 d v 0#1).upstream_ready == 1#1) = false ∧
      ${occupied('($t.step s 0#1 0#1 d v 0#1)')} = ${t}_occupied s := by
  have generic := pipelineFull_stalls (${t}_occupied s) full (v == 1#1)
  have ⟨inputReadyMatches, _⟩ := ${t}_stageSignals s d v 0#1
  rw [${t}_stageTransition s d v 0#1]
  exact ⟨by simpa using inputReadyMatches.trans generic.1, generic.2⟩

${model.kernelCheckedAudit('pipelineNext_count')}
${model.kernelCheckedAudit('pipelineFull_stalls')}
''', imports: const ['RohdHcl.Spec.ReadyValid'], opens: const ['RohdHcl.Spec']);
      await checks.run();
    }
  });
}
