// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_fifo_contract_test.dart
// Checks the action-driven FIFO contract and uses it to prove ready/valid
// adapters and their ordered streams without unfolding the FIFO.
//
// 2026 November 28
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Prove the legacy adapter's behavior as well as that of its replacement.
// ignore_for_file: deprecated_member_use_from_same_package

@Timeout(Duration(minutes: 5))
library;

import 'dart:io';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import '../../flow_control/ready_valid/queues/ring_queue_proof_fixture.dart';
import 'lean_hcl_test_helpers.dart';

const _width = 4;
const _imports = ['RohdHcl.Spec.ReadyValid'];
const _opens = ['RohdHcl.Spec'];

/// Lean witnesses of the ordered-content view of the FIFO actually built
/// inside [model]. Its state remains private to this certificate.
String _fifoCertificate(LeanModel model, Fifo<Logic> fifo) {
  final core = model.definitionNameOf(fifo);
  final memory = fifo.subModules.whereType<RegisterFile<Logic>>().single;
  final storage = model.definitionNameOf(memory);
  final field = model.synthesizer
      .stateElements(fifo)
      .entries
      .singleWhere((entry) => identical(entry.value, memory))
      .key;
  final addrWidth = memory.inputs['rd_addr_0']!.width;
  final countWidth = fifo.depth.bitLength;
  final sumWidth = countWidth + 1;
  final capacity = '${fifo.depth}#$countWidth';
  final state = '$core.State';
  final data = 'BitVec ${fifo.dataWidth}';
  final cycle = '($core.cycle s clk reset we d re)';
  final inBounds = fifo.depth == 1 << addrWidth
      ? ''
      : 's.rdPointer < ${fifo.depth}#$addrWidth ∧\n'
          '    s.wrPointer < ${fifo.depth}#$addrWidth ∧\n    ';
  final headValid = fifo.generateBypass
      ? '$cycle.out.outputValid'
      : '($core.moore s).outputValid';
  final vars = '$core.view, $core.ports, FifoView.Advances, '
      'actionAllowed, usedAfter, $core.cycle, $core.moore, $storage.cycle';
  final contents =
      leanMemoryRead(storage, memory.inputs, 's.$field', 'address');
  return '''
def $core.view : FifoView $state ($data) $countWidth where
  sound s := $inBounds(s.full = 1#1 → s.rdPointer = s.wrPointer)
  used s := ${leanFifoCount('s', fifo.depth, countWidth)}
  item s i :=
    let sum := s.rdPointer.setWidth $sumWidth + i.setWidth $sumWidth
    let wrapped := if sum < ${fifo.depth}#$sumWidth then sum
      else sum - ${fifo.depth}#$sumWidth
    let address := wrapped.setWidth $addrWidth
    $contents

def $core.ports : FifoPorts $state ($data) where
  empty s := ($core.moore s).empty
  full s := ($core.moore s).full
  canEnqueue s clk reset we d re := $cycle.out.canEnqueue
  outputValid s clk reset we d re := $headValid
  readData s clk reset we d re := $cycle.out.readData
  step s clk reset we d re := $cycle.next

theorem $core.meets : FifoContract $core.view $capacity
    ${fifo.generateBypass} $core.ports := by
  constructor
  case cleared =>
    intro s clk we d re
    simp only [$vars]
    bv_decide
  case advance =>
    intro s clk we d re hs legal
    have push := legal.1
    have pop := legal.2
    clear legal
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals (try intro i hi)
    all_goals (simp only [$vars] at * <;> bv_decide)
  all_goals (intros; simp only [$vars] at * <;> bv_decide)
''';
}

/// Proves the wrapper using its generated wiring and hypotheses from
/// [Fifo]. None of these proofs unfold the child FIFO or its memory.
String _fromFifoContract(LeanModel model, Fifo<Logic> fifo) {
  final top = model.topName;
  final core = model.definitionNameOf(fifo);
  final field = model.instanceNameOf(fifo);
  final view = '$core.view';
  final ports = '$core.ports';
  final countWidth = fifo.depth.bitLength;
  final width = fifo.dataWidth;
  final cap = '${fifo.depth}#$countWidth';
  final bypass = fifo.generateBypass;
  final (queue, replace) = switch (model.top) {
    final ReadyValidFifo<Logic> legacy => (
        null,
        legacy.allowSameCycleReplacement
      ),
    final ReadyValidQueue<Logic> queue
        when queue.storage == ReadyValidQueueStorage.ring =>
      (queue, true),
    _ => throw ArgumentError('Expected a FIFO-backed ready/valid wrapper.'),
  };
  final ring = queue != null;
  final s = 's.$field';
  final used = '($view.used $s)';
  final controls = ['clk', 'reset', if (ring) 'flush'];
  final qualifiers = controls.join(' ');
  final args = '$qualifiers d v r';
  final input = '($qualifiers v r : BitVec 1) (d : BitVec $width)';
  final clear = ring ? '(reset ||| flush)' : 'reset';
  final out = '($top.out s $args)';
  final next = '($top.step s $args)';
  final nextCore = '$next.$field';
  final offer = '($top.offer s v)';
  final pop = '($offer &&& r)';
  final ready = '($top.ready s $pop)';
  final push = '(v &&& $ready)';
  final coreArgs = '$s clk $clear $push d $pop';
  final count = '$view.used $nextCore';
  final sound = '$top.sound';
  final contract = 'FifoContract $view $cap $bypass $ports';
  final parent = '$top.out, $top.step, $top.cycle';
  final laws = [
    if (ring) 'hocc',
    if (ring) 'he' else 'hv',
    if (!ring && replace) 'hr',
    if (!ring && !replace) 'hf',
  ].join(', ');
  final occupancy = ring
      ? ' ∧\n    $next.occupancy = if $clear = 1#1 then 0 else '
          'usedAfter $used $push $pop'
      : '';
  final stalled = '($top.step s $qualifiers d v 0#1)';
  final currentOut = '($top.out s $qualifiers d v 0#1)';
  final nextQualifiers = controls.map((p) => "$p'").join(' ');
  final followingOut = "($top.out $stalled $nextQualifiers d' v' r')";
  final portsOfInput = controls.map((p) => 'i.$p').join(' ');
  final clearInput = ring ? 'i.reset ||| i.flush' : 'i.reset';
  final edgeArgs = '$portsOfInput i.upstream_valid i.downstream_ready '
      'i.upstream_d';
  final edgePorts = '$portsOfInput i.upstream_d i.upstream_valid '
      'i.downstream_ready';
  final status = queue == null
      ? ''
      : '''
/-- The public occupancy and thresholds refer to the number of retained
items, not offers waiting upstream or passing through an empty queue. -/
theorem $top.status (s : $top.State) $input (hs : $sound s) :
    $out.occupancy = $used ∧
    $out.empty = BitVec.ofBool ($used == 0) ∧
    $out.full = BitVec.ofBool ($used == $cap) ∧
    $out.almostFull =
      ~~~(BitVec.ofBool (BitVec.ult $used ${queue.almostFullThreshold}#$countWidth)) ∧
    $out.almostEmpty =
      BitVec.ofBool (BitVec.ule $used ${queue.almostEmptyThreshold}#$countWidth) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [$top.out, $top.cycle, hs.2] <;> rfl)
''';
  return '''
section
attribute [local irreducible] $view $core.cycle $core.moore

def $sound (s : $top.State) : Prop :=
  $view.sound $s${ring ? ' ∧ s.occupancy = $used' : ''}

def $top.offer (s : $top.State) (v : BitVec 1) : BitVec 1 :=
  ~~~(BitVec.ofBool ($used == 0))${bypass ? ' ||| v' : ''}

def $top.ready (s : $top.State) (dequeue : BitVec 1) : BitVec 1 :=
  ~~~(BitVec.ofBool ($used == $cap))${replace ? ' ||| dequeue' : ''}

/-- The wrapper drives the actions associated with the two handshakes.
The core remains opaque throughout the proof. -/
theorem $top.wiring (h : $contract) (s : $top.State) $input
    (hs : $sound s) :
    $out.downstream_valid = $offer ∧
    $out.upstream_ready = $ready ∧
    $nextCore = $ports.step $coreArgs ∧
    $out.downstream_d = $ports.readData $coreArgs$occupancy := by
  ${ring ? 'obtain ⟨hs, hocc⟩ := hs' : 'change $view.sound $s at hs'}
${ring ? '''
  have he := h.empty $s hs
  simp only [$ports] at he
''' : '''
  have hv : ($core.moore $s).outputValid = $offer := by
    have spec := h.outputValid $s 0#1 0#1 0#1 (0#$width) 0#1 hs
    exact spec.trans BitVec.or_zero
${replace ? '''
  have hr :
      ($core.cycle $s 0#1 0#1 0#1 (0#$width) $pop).out.canEnqueue = $ready := by
    have spec := h.canEnqueue $s 0#1 0#1 0#1 (0#$width) $pop hs
    apply spec.trans
    simp only [$top.offer, $top.ready]
    bv_decide
''' : '''
  have hf := h.full $s hs
  simp only [$ports] at hf
'''}'''}
  ${ring ? 'refine ⟨?_, ?_, ?_, ?_, ?_⟩' : 'refine ⟨?_, ?_, ?_, ?_⟩'} <;>
    simp only [$parent, $ports, $laws] <;>
    simp only [$top.offer, $top.ready, BitVec.zero_or, BitVec.or_zero, BitVec.and_comm]
${ring ? '  all_goals (simp only [usedAfter]; bv_decide)' : ''}
$status

/-- Reset (or flush) establishes the invariant from any starting state,
even if inputs request transfers on that edge. -/
theorem $top.cleared (h : $contract) (s : $top.State) $input
    (hr : $clear = 1#1) :
    $sound $next ∧ $count = 0 := by
${ring ? '''
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [$parent, hr]
    exact (h.cleared ..).1
  · simp only [$parent, hr, if_pos rfl]
    exact (h.cleared ..).2.symm
  · simp only [$parent, hr]
    exact (h.cleared ..).2
''' : '''
  simp only [$sound, $parent, hr]
  exact h.cleared ..
'''}

theorem $top.legal (h : $contract) (s : $top.State) $input
    (hs : $sound s) : actionAllowed $cap $used $bypass $push $pop := by
  have bound := h.bounded $s ${ring ? 'hs.1' : 'hs'}
  simp only [actionAllowed, $top.ready, $top.offer]
  bv_decide

/-- With no reset, transfers obey the FIFO contract, including all
retained items, and preserve the wrapper invariant. -/
theorem $top.advance (h : $contract) (s : $top.State) $input
    (hs : $sound s) (hr : $clear = 0#1) :
    $sound $next ∧ $view.Advances $s $nextCore $push $pop d := by
  have ⟨_, _, hstep, ${ring ? '_, hocc' : '_'}⟩ :=
    $top.wiring h s $qualifiers v r d hs
  have good : $view.sound $s := ${ring ? 'hs.1' : 'hs'}
  have allowed := $top.legal h s $qualifiers v r d hs
  have moved : $view.Advances $s $nextCore $push $pop d := by
    rw [hstep, hr]
    exact h.advance $s clk $push d $pop good allowed
${ring ? '''
  refine ⟨⟨moved.1, ?_⟩, moved⟩
  rw [hr, if_neg (by decide : (0#1) ≠ 1#1)] at hocc
  exact hocc.trans moved.2.1.symm
''' : '  exact ⟨moved.1, moved⟩'}

/-- A valid output is the old head, or the upstream payload on empty
fall-through. The contract says nothing about invalid payloads. -/
theorem $top.delivers (h : $contract) (s : $top.State) $input
    (hs : $sound s) (valid : $out.downstream_valid = 1#1) :
    $out.downstream_d = (if $used = 0 then d else $view.item $s 0) := by
  have ⟨hvalid, _, _, hdata${ring ? ', _' : ''}⟩ :=
    $top.wiring h s $qualifiers v r d hs
  have good : $view.sound $s := ${ring ? 'hs.1' : 'hs'}
  rw [hvalid] at valid
  rw [hdata]
  by_cases he : $used = 0
  · rw [if_pos he]
${bypass ? '''
    have push : $push = 1#1 := by
      have bound := h.bounded $s good
      simp only [$top.offer, $top.ready] at valid ⊢
      bv_decide
    rw [push]
    exact h.passThrough rfl $s clk $clear d $pop good he
''' : '''
    simp only [$top.offer] at valid
    bv_decide
'''}
  · rw [if_neg he]
    exact h.head $coreArgs good he

/-- A retained offer stays valid and unchanged through a stall, even if
an enqueue occurs during the stall. -/
theorem $top.stall (h : $contract) (s : $top.State)
    ($qualifiers v : BitVec 1) (d : BitVec $width)
    ($nextQualifiers v' r' : BitVec 1) (d' : BitVec $width)
    (hs : $sound s) (hr : $clear = 0#1) (hne : $used ≠ 0) :
    $followingOut.downstream_valid = 1#1 ∧
    $followingOut.downstream_d = $currentOut.downstream_d := by
  have ⟨good, moves⟩ := $top.advance h s $qualifiers v 0#1 d hs hr
  simp only [BitVec.and_zero] at moves
  have head := moves.holdsHead (by bv_decide)
  have length := moves.2.1
  have nextNonempty : $view.used $stalled.$field ≠ 0 := by
    have bound := h.bounded $s ${ring ? 'hs.1' : 'hs'}
    simp only [usedAfter, $top.ready, BitVec.or_zero] at length
    bv_decide
  have currentValid : $currentOut.downstream_valid = 1#1 := by
    rw [($top.wiring h s $qualifiers v 0#1 d hs).1]
    simp only [$top.offer]
    bv_decide
  have nextValid : $followingOut.downstream_valid = 1#1 := by
    rw [($top.wiring h $stalled $nextQualifiers v' r' d' good).1]
    simp only [$top.offer]
    bv_decide
  refine ⟨nextValid, ?_⟩
  rw [$top.delivers h $stalled $nextQualifiers v' r' d' good nextValid,
    $top.delivers h s $qualifiers v 0#1 d hs currentValid,
    if_neg nextNonempty, if_neg hne, head]

/-- The invariant holds after an arbitrary input sequence starting from
a sound state. The reset theorem supplies such a state. -/
theorem $top.reachable (h : $contract) (s : $top.State)
    (inputs : List $top.In) (hs : $sound s) :
    $sound ($top.runState s inputs) := by
  apply Rohd.runState_invariant _ _ _ inputs s hs
  intro q i good
  by_cases clear : ${ring ? 'i.reset ||| i.flush' : 'i.reset'} = 1#1
  · exact ($top.cleared h q $portsOfInput
      i.upstream_valid i.downstream_ready i.upstream_d clear).1
  · have active : ${ring ? 'i.reset ||| i.flush' : 'i.reset'} = 0#1 := by bv_decide
    exact ($top.advance h q $portsOfInput
      i.upstream_valid i.downstream_ready i.upstream_d good active).1

def $top.stream : ReadyValidStream $top.State $top.In (BitVec $width) where
  sound := $sound
  contents := fun s => $view.contents s.$field
  clear := fun i => $clearInput
  step := $top.stepIn
  accept s i :=
    transferred (i.upstream_valid &&& ($top.cycleIn s i).out.upstream_ready) i.upstream_d
  deliver s i :=
    let o := ($top.cycleIn s i).out
    transferred (o.downstream_valid &&& i.downstream_ready) o.downstream_d

theorem $top.streamContract (h : $contract) : StreamContract $top.stream := by
  constructor
  case clears =>
    intro s i clearing
    have ⟨sound, empty⟩ := $top.cleared h s $edgeArgs clearing
    exact ⟨sound, ($view.contents_eq_nil _).mpr empty⟩
  case conserves =>
    intro s i sound active
    have wires := $top.wiring h s $edgeArgs sound
    have ⟨good, moved⟩ := $top.advance h s $edgeArgs sound active
    have legal := $top.legal h s $edgeArgs sound
    refine ⟨good, ?_⟩
    let o := $top.out s $edgePorts
    change transferred (o.downstream_valid &&& i.downstream_ready) o.downstream_d ++
      $view.contents ($top.step s $edgePorts).$field =
        $view.contents $s ++ transferred (i.upstream_valid &&& o.upstream_ready) i.upstream_d
    dsimp only [o]
    rw [wires.1, wires.2.1]
    apply moved.conserves (by decide : 0 < $countWidth) legal
    intro fire
    apply $top.delivers h s $edgeArgs sound
    rw [wires.1]
    bv_decide

theorem $top.drains (h : $contract) (s : $top.State) (i : $top.In)
    (sound : $sound s) (active : $top.stream.clear i = 0#1)
    (idle : i.upstream_valid = 0#1) (ready : i.downstream_ready = 1#1) :
    $top.stream.contents ($top.runState s (List.replicate ${fifo.depth} i)) = [] := by
  have size : ($top.stream.contents s).length ≤ ${fifo.depth} := by
    change ($view.contents $s).length ≤ ${fifo.depth}
    rw [FifoView.length_contents]
    exact BitVec.le_def.mp (h.bounded $s ${ring ? 'sound.1' : 'sound'})
  have noAccept (s : $top.State) : $top.stream.accept s i = [] := by
    simp only [$top.stream, idle, BitVec.zero_and, transferred] <;> rfl
  have takesOne (s : $top.State) (sound : $sound s)
      (nonempty : $top.stream.contents s ≠ []) : ($top.stream.deliver s i).length = 1 := by
    have present : $used ≠ 0 := by
      intro empty
      exact nonempty (($view.contents_eq_nil _).mpr empty)
    have wires := $top.wiring h s $edgeArgs sound
    let o := $top.out s $edgePorts
    have fire : o.downstream_valid &&& i.downstream_ready = 1#1 := by
      dsimp only [o]
      rw [wires.1, ready]
      simp only [$top.offer, idle]
      bv_decide
    change (transferred (o.downstream_valid &&& i.downstream_ready) o.downstream_d).length = 1
    rw [length_transferred, fire] <;> rfl
  apply List.length_eq_zero_iff.mp
  change ($top.stream.contents ($top.stream.run s (List.replicate ${fifo.depth} i))).length = 0
  rw [($top.streamContract h).drainLength s i _ sound active noAccept takesOne]
  exact Nat.sub_eq_zero_of_le size

abbrev $top.checkedWiring := $top.wiring $core.meets
abbrev $top.checkedClear := $top.cleared $core.meets
abbrev $top.checkedAdvance := $top.advance $core.meets
abbrev $top.checkedDelivery := $top.delivers $core.meets
abbrev $top.checkedStall := $top.stall $core.meets
abbrev $top.checkedReachability := $top.reachable $core.meets
abbrev $top.checkedStream := $top.streamContract $core.meets
abbrev $top.checkedDrain := $top.drains $core.meets
end
''';
}

/// Same accepted beats after independent clear and drain, without matching
/// the times of the input or output handshakes.
String _compareStreams(LeanModel left, LeanModel right) {
  final l = left.topName;
  final r = right.topName;
  return '''
theorem sameDeliveredStream (l : $l.State) (r : $r.State)
    (lc : $l.In) (rc : $r.In) (li : List $l.In) (ri : List $r.In)
    (lclear : $l.stream.clear lc = 1#1) (rclear : $r.stream.clear rc = 1#1)
    (lactive : ∀ i ∈ li, $l.stream.clear i = 0#1)
    (ractive : ∀ i ∈ ri, $r.stream.clear i = 0#1) :
    let ls := $l.stepIn l lc
    let rs := $r.stepIn r rc
    let lt := $l.stream.trace ls li
    let rt := $r.stream.trace rs ri
    $l.stream.contents ($l.runState ls li) = [] →
    $r.stream.contents ($r.runState rs ri) = [] →
    lt.accepted = rt.accepted → lt.delivered = rt.delivered := by
  dsimp only
  intro lempty rempty same
  have hl := $l.checkedStream.deliveredWhenDrained l lc li lclear lactive lempty
  have hr := $r.checkedStream.deliveredWhenDrained r rc ri rclear ractive rempty
  exact hl.trans (same.trans hr.symm)
''';
}

/// A reset-to-transfer trace distinguishing immediate and registered delivery.
String _emptyLatencyWitness(LeanModel model, {required bool bypass}) {
  final top = model.topName;
  final width = model.top.input('upstream_d').width;
  return '''
def $top.offerBeat : $top.In :=
  { clk := 1, reset := 0, flush := 0, upstream_d := 9, upstream_valid := 1, downstream_ready := 1 }
def $top.start := $top.stepIn $top.init { $top.offerBeat with reset := 1 }
def $top.first := $top.stream.trace $top.start [$top.offerBeat]
#guard $top.first.accepted == [9#$width]
#guard $top.first.delivered == ${bypass ? '[9#$width]' : '[]'}
#guard ($top.stream.trace $top.start
  [$top.offerBeat, { $top.offerBeat with upstream_valid := 0 }]).delivered == [9#$width]
''';
}

Future<LeanModel> _model(Module wrapper, String name) async {
  await wrapper.build();
  return LeanModel(wrapper,
      synthesizer: LeanSynthesizer(
          library: 'RohdHcl', plainLocals: true, invalidConstantsAsZero: true),
      name: name);
}

ReadyValidInterface<Logic> _endpoint() =>
    ReadyValidInterface(Logic(name: 'd', width: _width));

ReadyValidFifo<Logic> _legacy({required bool replace}) => ReadyValidFifo(
    clk: Logic(),
    reset: Logic(),
    upstream: _endpoint(),
    downstream: _endpoint(),
    depth: 3,
    allowSameCycleReplacement: replace);

ReadyValidQueue<Logic> _ring(int depth, ReadyValidQueuePolicy policy) =>
    ReadyValidQueue(
        clk: Logic(),
        reset: Logic(),
        flush: Logic(),
        upstream: _endpoint(),
        downstream: _endpoint(),
        depth: depth,
        policy: policy,
        storage: ReadyValidQueueStorage.ring,
        almostFullThreshold: depth - 1,
        almostEmptyThreshold: 1);

Future<void> _proveRingPair(
  ReadyValidQueue<Logic> Function(ReadyValidQueuePolicy) build, {
  String suffix = '',
}) async {
  final registered = await _model(
    build(ReadyValidQueuePolicy.registered),
    'RingReg3$suffix',
  );
  final fallThrough = await _model(
    build(ReadyValidQueuePolicy.fallThrough),
    'RingFall3$suffix',
  );
  final regCore = registered.top.subModules.whereType<Fifo<Logic>>().single;
  final fallCore = fallThrough.top.subModules.whereType<Fifo<Logic>>().single;
  await (LeanChecks()
        ..add(
          registered,
          '''
${_fifoCertificate(registered, regCore)}
${_fifoCertificate(fallThrough, fallCore)}
${_fromFifoContract(registered, regCore)}
${_fromFifoContract(fallThrough, fallCore)}
${_compareStreams(registered, fallThrough)}
${_emptyLatencyWitness(registered, bypass: false)}
${_emptyLatencyWitness(fallThrough, bypass: true)}
''',
          others: [fallThrough],
          imports: _imports,
          opens: _opens,
        ))
      .run();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  test('legacy admission policies use the same FIFO certificate', () async {
    final conservative = await _model(_legacy(replace: false), 'LegacyFifo');
    final replacing = await _model(_legacy(replace: true), 'ReplacingFifo');
    final first = conservative.top.subModules.whereType<Fifo<Logic>>().single;
    final second = replacing.top.subModules.whereType<Fifo<Logic>>().single;
    expect(
      conservative.definitionNameOf(first),
      replacing.definitionNameOf(second),
    );
    await (LeanChecks()
          ..add(
            conservative,
            '''
${_fifoCertificate(conservative, first)}
${_fromFifoContract(conservative, first)}
${_fromFifoContract(replacing, second)}
${_compareStreams(conservative, replacing)}
''',
            others: [replacing],
            imports: _imports,
            opens: _opens,
          ))
        .run();
  });

  test('one-entry registered ring queue refines the FIFO contract', () async {
    final model = await _model(
      _ring(1, ReadyValidQueuePolicy.registered),
      'RingReg1',
    );
    final fifo = model.top.subModules.whereType<Fifo<Logic>>().single;
    await (LeanChecks()
          ..add(
            model,
            '''
${_fifoCertificate(model, fifo)}
${_fromFifoContract(model, fifo)}
''',
            imports: _imports,
            opens: _opens,
          ))
        .run();
  });

  test(
    'registered and fall-through rings deliver the same stream after drain',
    () => _proveRingPair((policy) => _ring(3, policy)),
  );

  test(
    'eight-bit ring fixtures preserve transfers',
    () async {
      if (findLake() == null &&
          Platform.environment['ROHD_REQUIRE_LEAN'] != '1') {
        for (final policy in ringQueueProofPolicies) {
          await Simulator.reset();
          await expectQueueTransfers(
            storage: ReadyValidQueueStorage.ring,
            policy: policy,
            depth: ringQueueProofDepth,
            payloadWidth: ringQueueProofWidth,
          );
        }
      } else {
        await _proveRingPair(
          ringQueueProofFixture,
          suffix: '_W$ringQueueProofWidth',
        );
      }
    },
  );
}
