// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_fixed_latency_test.dart
// Proves fixed-latency tracker and wrapper contracts.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 5))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

Future<LeanModel> _tracker() async {
  final tracker = FixedLatencyTracker(
    clk: Logic(name: 'clk'),
    reset: Logic(name: 'reset'),
    request: Logic(name: 'request'),
    retire: Logic(name: 'retire'),
    latency: 1,
    initiationInterval: 1,
    capacity: 2,
  );
  await tracker.build();
  return LeanModel(
    tracker,
    synthesizer: LeanSynthesizer(library: 'RohdHcl', plainLocals: true),
    name: 'FixedLatencyTracker_L1_I1_C2',
  );
}

Future<LeanModel> _wrapper(int width) async {
  final upstream = ReadyValidInterface(Logic(name: 'd', width: width));
  final downstream = ReadyValidInterface(Logic(name: 'd', width: width));
  final reset = Logic(name: 'reset');
  final wrapper = ReadyValidFixedLatency<Logic, Logic, Logic>(
    clk: Logic(name: 'clk'),
    reset: reset,
    upstream: upstream,
    downstream: downstream,
    requestId: Logic(name: 'id', width: width),
    latency: 1,
    initiationInterval: 1,
    capacity: 2,
    coreIdentity: 'IdentityLatency1',
    coreGenerator: ({
      required clk,
      required reset,
      required start,
      required data,
    }) =>
        flop(clk, data, reset: reset),
  );
  await wrapper.build();
  return LeanModel(
    wrapper,
    synthesizer: LeanSynthesizer(
      library: 'RohdHcl',
      invalidConstantsAsZero: true,
    ),
    name: 'ReadyValidFixedLatency_L1_I1_C2_W${width}_Id$width',
  );
}

class _TimedCorePath extends Module {
  static const operandWidth = 3;
  static const resultWidth = operandWidth + 1;
  static const tagWidth = 3;
  late final int latency;

  _TimedCorePath(int tagSkew) : super(definitionName: 'TimedCorePath') {
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final valid = addInput('valid', Logic());
    final a = addInput('a', Logic(width: operandWidth), width: operandWidth);
    final b = addInput('b', Logic(width: operandWidth), width: operandWidth);
    final tag = addInput('tag', Logic(width: tagWidth), width: tagWidth);
    final first = ShiftRegister(NativeAdder(a, b).sum,
        clk: clk, reset: reset, depth: 1, name: 'delay_sum');
    final second = ShiftRegister(~first.dataOut,
        clk: clk, reset: reset, depth: 1, name: 'delay_inverted_sum');
    latency = first.depth + second.depth;
    final delayedValid = ShiftRegister(valid,
        clk: clk, reset: reset, depth: latency, name: 'delay_valid');
    final delayedTag = ShiftRegister(tag,
        clk: clk, reset: reset, depth: latency + tagSkew, name: 'delay_tag');
    addOutput('result', width: resultWidth) <= second.dataOut;
    addOutput('result_valid') <= delayedValid.dataOut;
    addOutput('result_tag', width: tagWidth) <= delayedTag.dataOut;
  }
}

Future<LeanChecks> _alignmentChecks(int tagSkew) async {
  final dut = _TimedCorePath(tagSkew);
  await dut.build();
  final model = LeanModel(dut,
      synthesizer: LeanSynthesizer(library: 'RohdHcl', plainLocals: true));
  final t = model.topName;
  final latency = dut.latency;
  const width = _TimedCorePath.resultWidth;
  final inputs = [for (var edge = 0; edge < latency; edge++) 'i$edge'];
  final window = inputs.map((i) => '$t.active $i').join(', ');
  final samples = [
    for (final (edge, _) in inputs.indexed) '$t.active (inputs (time + $edge))'
  ].join(', ');
  final decide = model.bvDecideTactic(specifications: [
    '$t.active',
    '$t.expected',
    '$t.runState',
    '$t.cycleIn',
    '$t.stepIn',
    'List.foldl_cons',
    'List.foldl_nil',
  ]);
  return LeanChecks()
    ..add(model, '''
def $t.active (i : $t.In) : $t.In := { i with reset := 0#1 }

def $t.expected (i : $t.In) : BitVec 1 × BitVec $width :=
  (i.valid, ~~~(i.a.setWidth $width + i.b.setWidth $width))

theorem $t.resultWindow (s : $t.State) (${inputs.join(' ')} sample : $t.In) :
    let result := ($t.cycleIn ($t.runState s [$window]) ($t.active sample)).out
    (result.result_valid, result.result) = $t.expected ${inputs.first} := by
  dsimp only
  apply Prod.ext <;> $decide

theorem $t.tagWindow (s : $t.State) (${inputs.join(' ')} sample : $t.In) :
    ($t.cycleIn ($t.runState s [$window]) ($t.active sample)).out.result_tag =
      ${inputs.first}.tag := by
  $decide

def $t.outputAt (s : $t.State) (inputs : Nat → $t.In) (time : Nat) : $t.Out :=
  let state := $t.runState s ((List.range time).map (fun n => $t.active (inputs n)))
  ($t.cycleIn state ($t.active (inputs time))).out

theorem $t.windowAt (s : $t.State) (inputs : Nat → $t.In) (time : Nat) :
    $t.outputAt s inputs (time + $latency) =
      ($t.cycleIn ($t.runState
        ($t.runState s ((List.range time).map (fun n => $t.active (inputs n))))
        [$samples])
        ($t.active (inputs (time + $latency)))).out := by
  unfold $t.outputAt
  rw [List.range_add, List.map_append, List.map_map]
  simp only [$t.runState, List.foldl_append] <;> rfl

theorem $t.resultArrives (s : $t.State) (inputs : Nat → $t.In) :
    ArrivesAfter $latency inputs
      (fun t => let out := $t.outputAt s inputs t; (out.result_valid, out.result)) $t.expected := by
  intro time
  simp only [$t.windowAt]
  exact $t.resultWindow _ ${List.filled(latency + 1, '_').join(' ')}

theorem $t.tagArrives (s : $t.State) (inputs : Nat → $t.In) :
    ArrivesAfter $latency inputs (fun time => ($t.outputAt s inputs time).result_tag) $t.In.tag := by
  intro time
  simp only [$t.windowAt]
  exact $t.tagWindow _ ${List.filled(latency + 1, '_').join(' ')}

theorem $t.aligned (s : $t.State) (inputs : Nat → $t.In) :
    ArrivesAfter $latency inputs
      (fun time => let out := $t.outputAt s inputs time
        ((out.result_valid, out.result), out.result_tag))
      (fun i => ($t.expected i, i.tag)) :=
  ($t.resultArrives s inputs).zip ($t.tagArrives s inputs)

${model.kernelCheckedAudit('$t.windowAt')}
#kernel_checked ArrivesAfter.serial
#kernel_checked ArrivesAfter.zip
''',
        imports: const ['RohdHcl.Spec.PipelineTiming'],
        opens: const ['RohdHcl.Spec', 'RohdHcl.Gen']);
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  test('scheduled result and tag refer to the same input cycle', () async {
    await (await _alignmentChecks(0)).run();
  });

  for (final (skew, direction) in [(-1, 'early'), (1, 'late')]) {
    test('scheduled alignment rejects a tag path that is too $direction',
        () async {
      await (await _alignmentChecks(skew)).expectRejected('counterexample');
    });
  }

  test('fixed-latency tracker transition', () async {
    final model = await _tracker();
    final t = model.topName;
    final checks = LeanChecks()..add(model, '''
def ${t}_sound (s : $t.State) : Prop :=
  s.outstanding ≤ 2#2 ∧
  s.completed_pending ≤ s.outstanding ∧
  ((s.flipflop = 0#1 ∧ s.outstanding = s.completed_pending) ∨
    (s.flipflop = 1#1 ∧
      s.outstanding = s.completed_pending + 1#2))

theorem ${t}_soundInit : ${t}_sound $t.init := by
  simp [${t}_sound, $t.init]

theorem ${t}_soundStep (s : $t.State) (clk reset request retire : BitVec 1)
    (sound : ${t}_sound s) :
    ${t}_sound ($t.step s clk reset request retire) := by
  simp only [${t}_sound] at *
  ${model.bvDecideTactic()}

theorem ${t}_reset (s : $t.State) (clk request retire : BitVec 1) :
    let next := $t.step s clk 1#1 request retire
    next.outstanding = 0#2 ∧ next.completed_pending = 0#2 ∧
      next.flipflop = 0#1 := by
  ${model.bvDecideTactic()}

theorem ${t}_completionFollowsAcceptance (s : $t.State)
    (clk request retire nextRequest nextRetire : BitVec 1) :
    ($t.out ($t.step s clk 0#1 request retire)
      clk 0#1 nextRequest nextRetire).completed =
    ($t.out s clk 0#1 request retire).accepted := by
  ${model.bvDecideTactic()}

${model.kernelCheckedAudit('${t}_soundInit')}
${model.kernelCheckedAudit('${t}_reset')}
${model.kernelCheckedAudit('${t}_completionFollowsAcceptance')}
theorem ${t}_reachable (inputs : List $t.In) :
    ${t}_sound ($t.runState $t.init inputs) := by
  change ${t}_sound (inputs.foldl $t.stepIn $t.init)
  exact Rohd.runState_invariant $t.stepIn ${t}_sound
    (by
      intro s i sound
      exact ${t}_soundStep s i.clk i.reset i.request i.retire sound)
    inputs $t.init (by simp [${t}_sound, $t.init])
''', imports: const ['Rohd.Prelude'], opens: const ['RohdHcl.Gen']);
    await checks.run();
  });

  test(
      'wrapper reserves capacity and preserves ordered results through a stall',
      () async {
    final model = await _wrapper(4);
    final t = model.topName;
    final claim = '${t}_threeRequestsMaintainOrder';
    final checks = LeanChecks()..add(model, '''
def ${t}_fullState (d0 d1 d2 id0 id1 id2 : BitVec 4) : $t.State :=
  let afterReset := $t.step $t.init 0#1 1#1 0#4 0#1 0#1 0#4
  let afterFirstAccept := $t.step afterReset 0#1 0#1 d0 1#1 0#1 id0
  let afterSecondAccept := $t.step afterFirstAccept 0#1 0#1 d1 1#1 0#1 id1
  $t.step afterSecondAccept 0#1 0#1 d2 1#1 0#1 id2

def ${t}_stallStep (s : $t.State) (d2 id2 : BitVec 4) : $t.State :=
  $t.step s 0#1 0#1 d2 1#1 0#1 id2

def ${t}_stallRun (d0 d1 d2 id0 id1 id2 : BitVec 4) : Nat → $t.State
  | 0 => ${t}_fullState d0 d1 d2 id0 id1 id2
  | n + 1 => ${t}_stallStep
      (${t}_stallRun d0 d1 d2 id0 id1 id2 n) d2 id2

theorem ${t}_fullStateStalls (d0 d1 d2 id0 id1 id2 : BitVec 4) :
    ${t}_stallStep (${t}_fullState d0 d1 d2 id0 id1 id2) d2 id2 =
      ${t}_fullState d0 d1 d2 id0 id1 id2 := by
  ${model.bv1CasesTactic(using: ['${t}_fullState', '${t}_stallStep'])}

theorem ${t}_arbitraryStalls (d0 d1 d2 id0 id1 id2 : BitVec 4) (n : Nat) :
    ${t}_stallRun d0 d1 d2 id0 id1 id2 n =
      ${t}_fullState d0 d1 d2 id0 id1 id2 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [${t}_stallRun, ih, ${t}_fullStateStalls]

theorem ${t}_arbitraryStallsHoldHead (d0 d1 d2 id0 id1 id2 : BitVec 4)
    (n : Nat) :
    let result := $t.out
      (${t}_stallRun d0 d1 d2 id0 id1 id2 n)
      0#1 0#1 d2 1#1 0#1 id2
    result.upstream_ready = 0#1 ∧
      result.downstream_valid = 1#1 ∧
      result.downstream_d = d0 ∧ result.result_id = id0 := by
  rw [${t}_arbitraryStalls]
  simp only [${t}_fullState]
  ${model.bvDecideTactic()}

${model.kernelCheckedAudit('${t}_fullStateStalls')}
${model.kernelCheckedAudit('${t}_arbitraryStalls')}

theorem $claim (d0 d1 d2 id0 id1 id2 : BitVec 4) :
    let afterReset := $t.step $t.init 0#1 1#1 0#4 0#1 0#1 0#4
    let afterFirstAccept := $t.step afterReset 0#1 0#1 d0 1#1 0#1 id0
    let afterSecondAccept := $t.step afterFirstAccept 0#1 0#1 d1 1#1 0#1 id1
    let afterFullAttempt :=
      $t.step afterSecondAccept 0#1 0#1 d2 1#1 0#1 id2
    let afterReplacement :=
      $t.step afterFullAttempt 0#1 0#1 d2 1#1 1#1 id2
    let afterThirdCompletes :=
      $t.step afterReplacement 0#1 0#1 0#4 0#1 0#1 0#4
    let afterSecondRetires :=
      $t.step afterThirdCompletes 0#1 0#1 0#4 0#1 1#1 0#4
    let firstAcceptance :=
      $t.out afterReset 0#1 0#1 d0 1#1 0#1 id0
    let secondAcceptance :=
      $t.out afterFirstAccept 0#1 0#1 d1 1#1 0#1 id1
    let fullBlocked :=
      $t.out afterSecondAccept 0#1 0#1 d2 1#1 0#1 id2
    let fullReplacement :=
      $t.out afterFullAttempt 0#1 0#1 d2 1#1 1#1 id2
    let secondResult :=
      $t.out afterThirdCompletes 0#1 0#1 0#4 0#1 0#1 0#4
    let thirdResult :=
      $t.out afterSecondRetires 0#1 0#1 0#4 0#1 0#1 0#4
    firstAcceptance.upstream_ready = 1#1 ∧
      firstAcceptance.error = 0#1 ∧
      secondAcceptance.upstream_ready = 1#1 ∧
      secondAcceptance.downstream_valid = 0#1 ∧
      secondAcceptance.error = 0#1 ∧
      fullBlocked.upstream_ready = 0#1 ∧
      fullBlocked.downstream_valid = 1#1 ∧
      fullBlocked.downstream_d = d0 ∧ fullBlocked.result_id = id0 ∧
      fullBlocked.error = 0#1 ∧
      fullReplacement.upstream_ready = 1#1 ∧
      fullReplacement.downstream_valid = 1#1 ∧
      fullReplacement.downstream_d = d0 ∧ fullReplacement.result_id = id0 ∧
      fullReplacement.error = 0#1 ∧
      secondResult.downstream_valid = 1#1 ∧
      secondResult.downstream_d = d1 ∧ secondResult.result_id = id1 ∧
      secondResult.error = 0#1 ∧
      thirdResult.downstream_valid = 1#1 ∧
      thirdResult.downstream_d = d2 ∧ thirdResult.result_id = id2 ∧
      thirdResult.error = 0#1 := by
  ${model.bvDecideTactic()}
''', opens: const ['RohdHcl.Gen']);
    await checks.run();
  });
}
