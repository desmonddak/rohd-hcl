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

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import '../../flow_control/ready_valid/queues/ring_queue_proof_fixture.dart';
import 'component_parameter_spaces.dart' show leanReadyValidRegisterRefinement;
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

String _fifoSlotRelease(LeanModel model, Fifo<Logic> fifo) {
  final core = model.definitionNameOf(fifo);
  return '''
theorem $core.creditRelease (s : $core.State) (clk reset write read : BitVec 1)
    (data : BitVec ${fifo.dataWidth}) (sound : $core.view.sound s) :
    ($core.cycle s clk reset write data read).out.slotReleased =
      read &&& ~~~(BitVec.ofBool ($core.view.used s == 0#${fifo.depth.bitLength})) := by
  have empty : ($core.moore s).empty = BitVec.ofBool ($core.view.used s == 0#${fifo.depth.bitLength}) :=
    $core.meets.empty s sound
  change read &&& ~~~($core.moore s).empty = _
  rw [empty]
''';
}

/// Proves the wrapper using its generated wiring and hypotheses from
/// [Fifo]. None of these proofs unfold the child FIFO or its memory.
String _fromFifoContract(LeanModel model, Fifo<Logic> fifo, {Module? wrapper}) {
  final wrapped = wrapper ?? model.top;
  final top = wrapper == null ? model.topName : model.definitionNameOf(wrapper);
  final core = model.definitionNameOf(fifo);
  final field = model.synthesizer
      .stateElements(wrapped)
      .entries
      .singleWhere((entry) => identical(entry.value, fifo))
      .key;
  final view = '$core.view';
  final ports = '$core.ports';
  final countWidth = fifo.depth.bitLength;
  final width = fifo.dataWidth;
  final cap = '${fifo.depth}#$countWidth';
  final bypass = fifo.generateBypass;
  final (queue, replace) = switch (wrapped) {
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

class _RegisteredCreditLoop extends Module {
  static const capacity = 2;
  static final countWidth = capacity.bitLength;
  late final Fifo<Logic> receiver;

  _RegisteredCreditLoop(Logic clk, {bool duplicateReturn = false})
      : super(
            definitionName: duplicateReturn
                ? 'RegisteredCreditLoopDuplicateReturn'
                : 'RegisteredCreditLoop') {
    final clock = addInput('clk', clk);
    final reset = addInput('reset', Logic());
    final valid = addInput('request_valid', Logic());
    final data = addInput('request_data', Logic(width: _width), width: _width);
    final take = addInput('take', Logic());
    final available = Logic(name: 'available_count', width: countWidth);
    final sent = mux<Logic>(reset, Const(0), valid & ~available.eq(0));
    final forwardValid = flop(clock, sent, reset: reset, name: 'forward_valid');
    final forwardData = flop(clock, data, reset: reset, name: 'forward_data');
    final arrived = mux<Logic>(reset, Const(0), forwardValid);
    final dequeue = Logic(name: 'dequeue');
    final fifo = FifoCoreFunctor<Logic>(depth: capacity).construct(
      FifoCoreRequest(
        clk: clock,
        reset: reset,
        enqueue: arrived,
        payload: forwardData,
        dequeue: dequeue,
      ),
      name: 'receiver',
    );
    receiver = fifo.module;
    dequeue <= mux<Logic>(reset, Const(0), take & fifo.outputValid);
    final returned =
        flop(clock, fifo.slotReleased, reset: reset, name: 'return_register');
    final credit = duplicateReturn
        ? returned | flop(clock, returned, reset: reset, name: 'repeat_return')
        : returned;
    available <=
        flop(
          clock,
          available -
              sent.zeroExtend(countWidth) +
              credit.zeroExtend(countWidth),
          reset: reset,
          resetValue: capacity,
          name: 'credit_count',
        );

    addOutput('available', width: countWidth) <= available;
    addOutput('forward_valid') <= forwardValid;
    addOutput('forward_data', width: _width) <= forwardData;
    addOutput('return_credit') <= credit;
    addOutput('sent') <= sent;
    addOutput('arrived') <= arrived;
    addOutput('dequeued') <= dequeue;
    addOutput('released') <= fifo.slotReleased;
    addOutput('can_receive') <= fifo.canEnqueue;
    addOutput('result_valid') <= fifo.outputValid;
    addOutput('result', width: _width) <= fifo.output;
  }
}

String _creditLoopView(LeanModel model, Fifo<Logic> fifo) {
  final t = model.topName;
  final core = model.definitionNameOf(fifo);
  final receiver = model.instanceNameOf(fifo);
  return '''
def $t.budget (s : $t.State) : Credit.State :=
  let pins := $t.moore s
  ⟨pins.available.toNat, pins.forward_valid.toNat, ($core.view.used s.$receiver).toNat,
    pins.return_credit.toNat⟩

theorem $t.singleReleaseBudget :
    let idle : $t.In := { clk := 0, reset := 0, request_valid := 0, request_data := 0, take := 0 }
    let s := $t.runState $t.init
      [{idle with reset := 1}, {idle with request_valid := 1, request_data := 5},
        idle, {idle with take := 1}, idle]
    ($t.budget s).total = ${fifo.depth} := by
  decide +kernel
''';
}

String _creditLoopProof(LeanModel model, Fifo<Logic> fifo) {
  final t = model.topName;
  final core = model.definitionNameOf(fifo);
  final receiver = model.instanceNameOf(fifo);
  final capacity = fifo.depth;
  final k = capacity.bitLength;
  final cap = '$capacity#$k';
  final used = '($core.view.used s.$receiver)';
  final args = 's.$receiver i.clk i.reset o.arrived o.forward_data o.dequeued';
  final next = '($t.stepIn s i)';
  return '''
def $t.sound (s : $t.State) : Prop :=
  $core.view.sound s.$receiver ∧ ($t.budget s).total = $capacity

def $t.actions (s : $t.State) (i : $t.In) : Credit.Actions :=
  let o := ($t.cycleIn s i).out
  ⟨o.sent.toNat, o.arrived.toNat, o.released.toNat, o.return_credit.toNat⟩

theorem $t.fifoWires (s : $t.State) (i : $t.In) :
    let o := ($t.cycleIn s i).out
    $next.$receiver = $core.ports.step $args ∧
      o.can_receive = $core.ports.canEnqueue $args ∧
      o.result_valid = $core.ports.outputValid $args ∧
      o.released = ($core.cycle $args).out.slotReleased :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem $t.linkStep (s : $t.State) (i : $t.In) (active : i.reset = 0#1) :
    let o := ($t.cycleIn s i).out
    let next := $t.moore $next
    o.sent = (i.request_valid &&& ~~~(BitVec.ofBool (o.available == 0#$k))) ∧
      o.arrived = o.forward_valid ∧ o.dequeued = (i.take &&& o.result_valid) ∧
      next.available = o.available - o.sent.setWidth $k + o.return_credit.setWidth $k ∧
      next.forward_valid = o.sent ∧ next.forward_data = i.request_data ∧
      next.return_credit = o.released := by
  rcases i with ⟨clk, reset, valid, data, take⟩
  change reset = 0#1 at active
  subst reset
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  simp only [BitVec.setWidth_eq_append (by decide : 1 ≤ $k)] <;> rfl

theorem $t.cleared (s : $t.State) (i : $t.In) (clear : i.reset = 1#1) :
    $core.view.sound $next.$receiver ∧ $t.budget $next = Credit.State.init $capacity := by
  let o := ($t.cycleIn s i).out
  have wiring := ($t.fifoWires s i).1
  rw [clear] at wiring
  have empty := $core.meets.cleared s.$receiver i.clk o.arrived o.forward_data o.dequeued
  have regs :
      let pins := $t.moore $next
      pins.available = $cap ∧ pins.forward_valid = 0#1 ∧ pins.return_credit = 0#1 := by
    rcases i with ⟨clk, reset, valid, data, take⟩
    change reset = 1#1 at clear
    subst reset
    exact ⟨rfl, rfl, rfl⟩
  obtain ⟨available, forward, returned⟩ := regs
  refine ⟨?_, ?_⟩
  · rw [wiring]
    exact empty.1
  · have count : $core.view.used $next.$receiver = 0#$k := by
      rw [wiring]
      exact empty.2
    simp only [$t.budget, available, forward, returned, count]
    rfl

/-- Every arrival already owns a free receiver slot. The receiver datapath
is used only through its checked count, readiness and release laws. -/
theorem $t.edge (s : $t.State) (i : $t.In) (sound : $t.sound s) (active : i.reset = 0#1) :
    let o := ($t.cycleIn s i).out
    ($t.actions s i).Legal ($t.budget s) ∧
      (o.arrived = 1#1 → o.can_receive = 1#1) ∧
      o.released = o.dequeued ∧ $core.view.sound $next.$receiver ∧
      $t.budget $next = ($t.budget s).step ($t.actions s i) := by
  let o := ($t.cycleIn s i).out
  obtain ⟨sent, arrived, dequeued, credits, forward, _, returned⟩ := $t.linkStep s i active
  obtain ⟨stepWire, readyWire, validWire, releaseWire⟩ := $t.fifoWires s i
  have inBounds := ($t.budget s).reserved_le_capacity sound.2
  change o.forward_valid.toNat + $used.toNat ≤ $capacity at inBounds
  have room (arrival : o.arrived = 1#1) : $used < $cap := by
    have flight : o.forward_valid.toNat = 1 := by rw [← arrived, arrival]; rfl
    apply BitVec.lt_def.mpr
    change $used.toNat < $capacity
    omega
  have offer : o.result_valid = ~~~(BitVec.ofBool ($used == 0#$k)) := by
    rw [validWire]
    exact ($core.meets.outputValid $args sound.1).trans BitVec.or_zero
  have retained (pop : o.dequeued = 1#1) : $used ≠ 0#$k := by
    intro empty
    rw [dequeued, offer, empty] at pop
    simp at pop
  have release : o.released = o.dequeued := by
    rw [releaseWire, $core.creditRelease s.$receiver i.clk i.reset o.arrived
      o.dequeued o.forward_data sound.1]
    by_cases empty : $used = 0#$k
    · have off := o.dequeued.eq_zero_or_eq_one.resolve_right (fun pop => retained pop empty)
      simp [empty, off]
    · rw [beq_eq_false_iff_ne.mpr empty]
      exact BitVec.and_allOnes
  have canSend : o.sent.toNat ≤ o.available.toNat := by
    rcases o.sent.eq_zero_or_eq_one with zero | one
    · rw [zero]; exact Nat.zero_le _
    · have positive : o.available ≠ 0#$k := by
        intro zero
        rw [sent, zero] at one
        simp at one
      rw [one]
      exact BitVec.toNat_pos_of_ne_zero positive
  have canRelease : o.released.toNat ≤ $used.toNat := by
    rw [release]
    rcases o.dequeued.eq_zero_or_eq_one with zero | one
    · rw [zero]; exact Nat.zero_le _
    · rw [one]
      exact BitVec.toNat_pos_of_ne_zero (retained one)
  have actions : ($t.actions s i).Legal ($t.budget s) := by
    refine ⟨canSend, ?_, canRelease, Nat.le_refl _⟩
    change o.arrived.toNat ≤ o.forward_valid.toNat
    rw [arrived] <;> exact Nat.le_refl _
  have allowed : actionAllowed $cap $used false o.arrived o.dequeued :=
    ⟨fun pushed => Or.inl (room pushed), fun popped => Or.inl (retained popped)⟩
  have fifoStep : $core.view.Advances s.$receiver $next.$receiver o.arrived o.dequeued o.forward_data := by
    rw [stepWire, active]
    exact $core.meets.advance s.$receiver i.clk o.arrived o.forward_data o.dequeued sound.1 allowed
  refine ⟨actions, ?_, release, fifoStep.1, ?_⟩
  · intro arrival
    have notFull : $used ≠ $cap := fun full =>
      Nat.ne_of_lt (BitVec.lt_def.mp (room arrival)) (congrArg BitVec.toNat full)
    rw [readyWire, $core.meets.canEnqueue $args sound.1, beq_eq_false_iff_ne.mpr notFull]
    exact BitVec.allOnes_or
  · have balance := usedAfter_balance (by decide : 0 < $k) allowed
    rw [← fifoStep.2.1, ← release] at balance
    have count :
        ($core.view.used $next.$receiver).toNat =
          $used.toNat - o.released.toNat + o.arrived.toNat := by omega
    have debit : o.sent.setWidth $k ≤ o.available := BitVec.le_def.mpr (by
      simpa only [BitVec.toNat_setWidth_of_le (by decide : 1 ≤ $k)] using canSend)
    have budget := sound.2
    change o.available.toNat + o.forward_valid.toNat + $used.toNat + o.return_credit.toNat =
      $capacity at budget
    have fits : o.available.toNat - o.sent.toNat + o.return_credit.toNat < 2 ^ $k := by omega
    have countSender :
        (o.available - o.sent.setWidth $k + o.return_credit.setWidth $k).toNat =
          o.available.toNat - o.sent.toNat + o.return_credit.toNat := by
      simp only [BitVec.toNat_add, BitVec.toNat_sub_of_le debit,
        BitVec.toNat_setWidth_of_le (by decide : 1 ≤ $k), Nat.mod_eq_of_lt fits]
    simp only [Credit.State.step, $t.actions, $t.budget]
    change Credit.State.mk (($t.moore $next).available.toNat)
        (($t.moore $next).forward_valid.toNat) ($core.view.used $next.$receiver).toNat
        (($t.moore $next).return_credit.toNat) =
      ⟨o.available.toNat - o.sent.toNat + o.return_credit.toNat,
        o.forward_valid.toNat - o.arrived.toNat + o.sent.toNat,
        $used.toNat - o.released.toNat + o.arrived.toNat,
        o.return_credit.toNat - o.return_credit.toNat + o.released.toNat⟩
    rw [credits, forward, returned, count, countSender, arrived, Nat.sub_self, Nat.zero_add,
      Nat.sub_self, Nat.zero_add]

theorem $t.soundAfterReset (s : $t.State) (start : $t.In) (inputs : List $t.In)
    (clear : start.reset = 1#1) :
    $t.sound ($t.runState ($t.stepIn s start) inputs) := by
  have resetSound (s : $t.State) (i : $t.In) (clear : i.reset = 1#1) :
      $t.sound ($t.stepIn s i) := by
    obtain ⟨valid, budget⟩ := $t.cleared s i clear
    exact ⟨valid, by rw [budget]; rfl⟩
  apply Rohd.runState_invariant _ _ _ inputs _ (resetSound s start clear)
  intro q i sound
  rcases i.reset.eq_zero_or_eq_one with active | clear
  · obtain ⟨legal, _, _, valid, step⟩ := $t.edge q i sound active
    refine ⟨valid, ?_⟩
    rw [step, Credit.State.step_total _ _ legal]
    exact sound.2
  · exact resetSound q i clear

#kernel_checked $t.fifoWires
#kernel_checked $t.linkStep
#kernel_checked usedAfter_balance
''';
}

ReadyValidInterface<Logic> _endpoint() =>
    ReadyValidInterface(Logic(name: 'd', width: _width));

class _RingRegisterCascade extends Module {
  late final ReadyValidQueue<Logic> queue;
  late final ReadyValidRegister<Logic> stage;

  _RingRegisterCascade() : super(definitionName: 'RingRegisterCascade') {
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final flush = addInput('flush', Logic());
    final upstream = addPairInterfacePorts(_endpoint(), PairRole.consumer,
        uniquify: (name) => 'upstream_$name');
    final downstream = addPairInterfacePorts(_endpoint(), PairRole.provider,
        uniquify: (name) => 'downstream_$name');
    final middle = _endpoint();
    queue = ReadyValidQueue(
      clk: clk,
      reset: reset,
      flush: flush,
      upstream: upstream,
      downstream: middle,
      depth: 3,
      storage: ReadyValidQueueStorage.ring,
      name: 'queue',
    );
    stage = ReadyValidRegister(
      clk: clk,
      reset: reset | flush,
      upstream: middle,
      downstream: downstream,
      name: 'stage',
    );
    addOutput('link_valid') <= middle.valid;
    addOutput('link_ready') <= middle.ready;
    addOutput('link_d', width: _width) <= middle.data;
  }
}

String _cascadeProof(LeanModel model, _RingRegisterCascade cascade) {
  final t = model.topName;
  final q = model.definitionNameOf(cascade.queue);
  final g = model.definitionNameOf(cascade.stage);
  final upstream = model.instanceNameOf(cascade.queue);
  final downstream = model.instanceNameOf(cascade.stage);
  return '''
def $t.queueInput (s : $t.State) (i : $t.In) : $q.In :=
  let out := ($t.cycleIn s i).out
  { clk := i.clk, reset := i.reset, flush := i.flush, upstream_d := i.upstream_d,
    upstream_valid := i.upstream_valid, downstream_ready := out.link_ready }

def $t.stageInput (s : $t.State) (i : $t.In) : $g.In :=
  let out := ($t.cycleIn s i).out
  { clk := i.clk, reset := i.reset ||| i.flush, upstream_d := out.link_d,
    upstream_valid := out.link_valid, downstream_ready := i.downstream_ready }

def $t.link (s : $t.State) (i : $t.In) : ReadyValidLink (BitVec $_width) :=
  let qi := $t.queueInput s i
  let gi := $t.stageInput s i
  let qo := ($q.cycleIn s.$upstream qi).out
  let go := ($g.cycleIn s.$downstream gi).out
  { source := ⟨qo.downstream_valid, qi.downstream_ready, qo.downstream_d⟩
    sink := ⟨gi.upstream_valid, go.upstream_ready, gi.upstream_d⟩
    validConnected := rfl
    readyConnected := rfl
    payloadConnected := rfl }

def $t.stream : ReadyValidStream $t.State $t.In (BitVec $_width) where
  sound s := $q.stream.sound s.$upstream
  contents s := ${g}_view.stream.contents s.$downstream ++ $q.stream.contents s.$upstream
  clear i := i.reset ||| i.flush
  step := $t.stepIn
  accept s i :=
    transferred (i.upstream_valid &&& ($t.cycleIn s i).out.upstream_ready) i.upstream_d
  deliver s i :=
    let out := ($t.cycleIn s i).out
    transferred (out.downstream_valid &&& i.downstream_ready) out.downstream_d

theorem $t.childSteps (s : $t.State) (i : $t.In) :
    ($t.stepIn s i).$upstream = $q.stream.step s.$upstream ($t.queueInput s i) ∧
      ($t.stepIn s i).$downstream = ${g}_view.stream.step s.$downstream ($t.stageInput s i) :=
  ⟨rfl, rfl⟩

theorem $t.boundaries (s : $t.State) (i : $t.In) :
    $t.stream.accept s i = $q.stream.accept s.$upstream ($t.queueInput s i) ∧
    $t.stream.deliver s i = ${g}_view.stream.deliver s.$downstream ($t.stageInput s i) :=
  ⟨rfl, rfl⟩

theorem $t.streamContract : StreamContract $t.stream := by
  constructor
  case clears =>
    intro s i clear
    have ⟨sound, emptyQ⟩ := $q.checkedStream.clears s.$upstream ($t.queueInput s i) clear
    have ⟨_, emptyG⟩ :=
      ${g}_refines.streamContract.clears s.$downstream ($t.stageInput s i) clear
    have ⟨stepQ, stepG⟩ := $t.childSteps s i
    refine ⟨?_, ?_⟩
    · change $q.stream.sound ($t.stepIn s i).$upstream
      rw [stepQ]
      exact sound
    · change ${g}_view.stream.contents ($t.stepIn s i).$downstream ++
        $q.stream.contents ($t.stepIn s i).$upstream = []
      rw [stepG, stepQ, emptyG, emptyQ]
      rfl
  case conserves =>
    intro s i sound active
    have ⟨nextSound, upstreamLaw⟩ :=
      $q.checkedStream.conserves s.$upstream ($t.queueInput s i) sound active
    have ⟨_, downstreamLaw⟩ :=
      ${g}_refines.streamContract.conserves s.$downstream ($t.stageInput s i) trivial active
    have ⟨stepQ, stepG⟩ := $t.childSteps s i
    have ⟨accept, deliver⟩ := $t.boundaries s i
    refine ⟨?_, ?_⟩
    · change $q.stream.sound ($t.stepIn s i).$upstream
      rw [stepQ]
      exact nextSound
    · change $t.stream.deliver s i ++
          (${g}_view.stream.contents ($t.stepIn s i).$downstream ++
            $q.stream.contents ($t.stepIn s i).$upstream) =
          (${g}_view.stream.contents s.$downstream ++ $q.stream.contents s.$upstream) ++
            $t.stream.accept s i
      rw [accept, deliver, stepQ, stepG]
      exact StreamContract.cascadeEdge upstreamLaw downstreamLaw ($t.link s i).transfers_eq.symm

theorem $t.afterClear (s : $t.State) (start : $t.In) (inputs : List $t.In)
    (clear : $t.stream.clear start = 1#1) (active : ∀ i ∈ inputs, $t.stream.clear i = 0#1) :
    let first := $t.stepIn s start
    ($t.stream.trace first inputs).delivered ++ $t.stream.contents ($t.runState first inputs) =
      ($t.stream.trace first inputs).accepted :=
  $t.streamContract.afterClear s start inputs clear active

theorem $t.stall (s : $t.State) (i next : $t.In) (active : $t.stream.clear i = 0#1)
    (blocked : i.downstream_ready = 0#1) (valid : ($t.cycleIn s i).out.downstream_valid = 1#1) :
    let out := ($t.cycleIn ($t.stepIn s i) next).out
    offer out.downstream_valid out.downstream_d = some ($t.cycleIn s i).out.downstream_d := by
  have held := ${g}_refines.holdsOffer s.$downstream ($t.stageInput s i)
    ($t.stageInput ($t.stepIn s i) next) active blocked valid
  have step : ($t.stepIn s i).$downstream =
      ${g}_view.step s.$downstream ($t.stageInput s i) := ($t.childSteps s i).2
  rw [← step] at held
  exact held

${model.kernelCheckedAudit('$t.childSteps')}
${model.kernelCheckedAudit('$t.boundaries')}
${model.kernelCheckedAudit('$t.stall')}
#kernel_checked StreamContract.cascadeEdge
''';
}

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

  test('registered credit loop refines the budget under arbitrary stalls',
      () async {
    final clk = SimpleClockGenerator(10).clk;
    final loop = _RegisteredCreditLoop(clk);
    final model = await _model(loop, 'RegisteredCreditLoop');
    final replay = await leanCosimTrace(model, clk, (cycle) {
      model
        ..driveInput('reset', cycle < 2 ? LogicValue.one : LogicValue.zero)
        ..driveInput('request_valid', LogicValue.one)
        ..driveInput(
            'request_data', LogicValue.ofInt(cycle % (1 << _width), _width))
        ..driveInput('take',
            cycle == 8 || cycle >= 12 ? LogicValue.one : LogicValue.zero);
    }, cycles: 20);
    expectSystemVerilogAgrees(model, clk: clk);
    await (LeanChecks()
          ..add(
            model,
            '''
${_fifoCertificate(model, loop.receiver)}
${_fifoSlotRelease(model, loop.receiver)}
${_creditLoopView(model, loop.receiver)}
${_creditLoopProof(model, loop.receiver)}
$replay
''',
            imports: const ['RohdHcl.Spec.Fifo', 'RohdHcl.Spec.Credit'],
            opens: _opens,
          ))
        .run();
  });

  test('registered credit loop rejects a duplicated return after reset',
      () async {
    final loop = _RegisteredCreditLoop(Logic(), duplicateReturn: true);
    final model = await _model(loop, 'RegisteredCreditLoopDuplicateReturn');
    await (LeanChecks()
          ..add(
            model,
            '''
${_fifoCertificate(model, loop.receiver)}
${_creditLoopView(model, loop.receiver)}
''',
            imports: const ['RohdHcl.Spec.Fifo', 'RohdHcl.Spec.Credit'],
            opens: _opens,
          ))
        .expectRejected('is false');
  });

  test('a generated ring and register conserve the composed stream', () async {
    final cascade = _RingRegisterCascade();
    final model = await _model(cascade, 'RingRegisterCascade');
    final fifo = cascade.queue.subModules.whereType<Fifo<Logic>>().single;
    final stage = model.definitionNameOf(cascade.stage);
    await (LeanChecks()
          ..add(
            model,
            '''
${_fifoCertificate(model, fifo)}
${_fromFifoContract(model, fifo, wrapper: cascade.queue)}
${leanReadyValidRegisterRefinement(stage, width: _width)}
${_cascadeProof(model, cascade)}
''',
            imports: const ['RohdHcl.Spec.ElasticPipeline'],
            opens: _opens,
          ))
        .run();
  });

  test('credit conservation counts only releases of retained FIFO slots',
      () async {
    final ring =
        await _model(_ring(1, ReadyValidQueuePolicy.fallThrough), 'CreditRing');
    final fifo = ring.top.subModules.whereType<Fifo<Logic>>().single;
    final core = ring.definitionNameOf(fifo);
    final checks = LeanChecks()
      ..add(
          ring,
          '''
${_fifoCertificate(ring, fifo)}
${_fifoSlotRelease(ring, fifo)}

theorem $core.emptyBypassDoesNotReturnCredit (s : $core.State) (clk : BitVec 1)
    (data : BitVec $_width) (sound : $core.view.sound s) (empty : $core.view.used s = 0#1) :
    ($core.cycle s clk 0#1 1#1 data 1#1).out.slotReleased = 0#1 := by
  rw [$core.creditRelease s clk 0#1 1#1 1#1 data sound, empty]
  rfl

theorem $core.fullReplacementReleasesOneCredit (s : $core.State) (clk : BitVec 1)
    (data : BitVec $_width) (sound : $core.view.sound s) (full : $core.view.used s = 1#1) :
    ($core.cycle s clk 0#1 1#1 data 1#1).out.slotReleased = 1#1 := by
  rw [$core.creditRelease s clk 0#1 1#1 1#1 data sound, full]
  rfl

#kernel_checked RohdHcl.Spec.Credit.State.run_from_init
#kernel_checked RohdHcl.Spec.Credit.State.reserved_le_capacity
''',
          imports: const ['RohdHcl.Spec.Fifo', 'RohdHcl.Spec.Credit'],
          opens: _opens);
    await checks.run();
  });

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
    () => runProofOrSimulation(
      prove: () => _proveRingPair(
        ringQueueProofFixture,
        suffix: '_W$ringQueueProofWidth',
      ),
      simulate: () async {
        for (final policy in ringQueueProofPolicies) {
          await Simulator.reset();
          await expectQueueTransfers(
            storage: ReadyValidQueueStorage.ring,
            policy: policy,
            depth: ringQueueProofDepth,
            payloadWidth: ringQueueProofWidth,
          );
        }
      },
    ),
  );
}
