-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ReadyValid.lean
-- Ordered ready/valid transfers, independent of cycle latency.
--
-- 2026 November 28
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import RohdHcl.Spec.Fifo

namespace RohdHcl.Spec

/-- A completed handshake contributes one beat; an offer alone contributes none. -/
def transferred (fire : BitVec 1) (data : Data) : List Data :=
  if fire = 1#1 then [data] else []

@[simp] theorem length_transferred (fire : BitVec 1) (data : Data) :
    (transferred fire data).length = fire.toNat := by
  rcases fire.eq_zero_or_eq_one with rfl | rfl <;> rfl

/-- One cycle observed at a ready/valid boundary. -/
structure ReadyValidSample (Payload : Type) where
  valid : BitVec 1
  ready : BitVec 1
  payload : Payload

def ReadyValidSample.transfers (sample : ReadyValidSample Payload) : List Payload :=
  transferred (sample.valid &&& sample.ready) sample.payload

/-- A valid-first producer retains valid and payload across a stalled edge. -/
def ReadyValidSample.stableAfterStall
    (current next : ReadyValidSample Payload) : Prop :=
  current.valid = 1#1 → current.ready = 0#1 →
    next.valid = 1#1 ∧ next.payload = current.payload

/-- A direct ready/valid connection preserves every observable field. -/
structure ReadyValidLink (Payload : Type) where
  source : ReadyValidSample Payload
  sink : ReadyValidSample Payload
  validConnected : source.valid = sink.valid
  readyConnected : source.ready = sink.ready
  payloadConnected : source.payload = sink.payload

/-- A directly connected producer and consumer observe the same transfer. -/
theorem ReadyValidLink.transfers_eq (link : ReadyValidLink Payload) :
    link.source.transfers = link.sink.transfers := by
  simp [ReadyValidSample.transfers, link.validConnected, link.readyConnected,
    link.payloadConnected]

/-- A direct link transports a producer's stable-under-stall guarantee. -/
theorem ReadyValidLink.preservesStalledOffer
    (current next : ReadyValidLink Payload)
    (stable : current.source.stableAfterStall next.source) :
    current.sink.stableAfterStall next.sink := by
  intro valid stalled
  have sourceValid := current.validConnected.trans valid
  have sourceStalled := current.readyConnected.trans stalled
  obtain ⟨nextValid, nextPayload⟩ := stable sourceValid sourceStalled
  exact ⟨next.validConnected.symm.trans nextValid,
    next.payloadConnected.symm.trans (nextPayload.trans current.payloadConnected)⟩

/-- Compose two links whose intermediate observations are identical. -/
theorem ReadyValidLink.transfers_eq_of_chain
    (first second : ReadyValidLink Payload)
    (connected : first.sink = second.source) :
    first.source.transfers = second.sink.transfers := by
  calc
    first.source.transfers = first.sink.transfers := first.transfers_eq
    _ = second.source.transfers := by rw [connected]
    _ = second.sink.transfers := second.transfers_eq

/-- Transfer streams agree across any finite sequence of direct links. -/
def ReadyValidLink.sourceTrace (trace : List (ReadyValidLink Payload)) : List Payload :=
  trace.flatMap fun link => link.source.transfers

def ReadyValidLink.sinkTrace (trace : List (ReadyValidLink Payload)) : List Payload :=
  trace.flatMap fun link => link.sink.transfers

theorem ReadyValidLink.traceTransfers_eq (trace : List (ReadyValidLink Payload)) :
    ReadyValidLink.sourceTrace trace = ReadyValidLink.sinkTrace trace := by
  induction trace with
  | nil => rfl
  | cons link rest ih =>
    change link.source.transfers ++ ReadyValidLink.sourceTrace rest =
      link.sink.transfers ++ ReadyValidLink.sinkTrace rest
    rw [link.transfers_eq, ih]

/-- Materialize the indexed FIFO view in delivery order. -/
def FifoView.contents (view : FifoView State Data k) (s : State) : List Data :=
  List.ofFn fun i : Fin (view.used s).toNat => view.item s (BitVec.ofNat k i.val)

@[simp] theorem FifoView.length_contents (view : FifoView State Data k) (s : State) :
    (view.contents s).length = (view.used s).toNat :=
  List.length_ofFn

theorem FifoView.contents_eq_nil (view : FifoView State Data k) (s : State) :
    view.contents s = [] ↔ view.used s = 0 := by
  rw [← List.length_eq_zero_iff, FifoView.length_contents, BitVec.toNat_eq] <;> rfl

private theorem FifoView.getElem_contents (view : FifoView State Data k) (s : State)
    {i : Nat} (h : i < (view.contents s).length) :
    (view.contents s)[i] = view.item s (BitVec.ofNat k i) :=
  List.getElem_ofFn h

private theorem subOne_toNat (hw : 0 < k) (x : BitVec k) (pos : 0 < x.toNat) :
    (x - 1#k).toNat = x.toNat - 1 := by
  have fits : 1#k ≤ x := BitVec.le_def.mpr (by rw [BitVec.toNat_one hw]; omega)
  rw [BitVec.toNat_sub_of_le fits, BitVec.toNat_one hw]

private theorem toNat_pos_of_nonzero {x : BitVec k} (nonzero : x ≠ 0) : 0 < x.toNat := by
  have neq := mt BitVec.eq_of_toNat_eq nonzero
  simpa using Nat.pos_of_ne_zero neq

/-- Legal actions conserve the count in natural numbers, even when the
intermediate `used + 1` during full replacement wraps. -/
private theorem usedAfter_balance (hw : 0 < k) {capacity used : BitVec k}
    {bypass : Bool} {push pop : BitVec 1}
    (legal : actionAllowed capacity used bypass push pop) :
    (usedAfter used push pop).toNat + pop.toNat = used.toNat + push.toNat := by
  rcases push.eq_zero_or_eq_one with rfl | rfl <;> rcases pop.eq_zero_or_eq_one with rfl | rfl
  · simp [usedAfter]
  · have nonzero := (legal.2 rfl).resolve_right (by simp)
    have pos := toNat_pos_of_nonzero nonzero
    have one : (1#1).setWidth k = 1#k := (BitVec.ofNat_toNat k 1#1).symm
    rw [usedAfter, BitVec.setWidth_zero, BitVec.add_zero, one]
    change (used - 1#k).toNat + 1 = used.toNat + 0
    rw [subOne_toNat hw used pos]
    omega
  · have room := BitVec.lt_def.mp ((legal.1 rfl).resolve_right (by decide))
    have fits : used.toNat + 1 < 2 ^ k := by have := capacity.isLt; omega
    simp [usedAfter, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
  · rw [usedAfter, BitVec.add_sub_cancel]

/-- Convert the indexed storage laws into an equation on whole lists.
In particular, an empty fall-through transfer emits the new beat without
putting a copy in storage. -/
theorem FifoView.Advances.conserves {view : FifoView State Data k}
    {s next : State} {capacity : BitVec k} {bypass : Bool} {push pop : BitVec 1}
    {input output : Data} (h : view.Advances s next push pop input)
    (hw : 0 < k) (legal : actionAllowed capacity (view.used s) bypass push pop)
    (delivers : pop = 1#1 →
      output = if view.used s = 0 then input else view.item s 0) :
    transferred pop output ++ view.contents next =
      view.contents s ++ transferred push input := by
  obtain ⟨_, count, retained, written⟩ := h
  have balance := usedAfter_balance hw legal
  rw [← count] at balance
  apply List.ext_getElem
  · simp only [List.length_append, length_transferred, FifoView.length_contents]
    omega
  · intro j hl hr
    simp only [List.length_append, length_transferred, FifoView.length_contents] at hl hr
    by_cases delivered : j < pop.toNat
    · have hp : pop = 1#1 := pop.eq_zero_or_eq_one.resolve_left (by
        intro hz
        simp [hz] at delivered)
      have hz : j = 0 := by simp [hp] at delivered; omega
      rw [List.getElem_append_left (by simpa only [length_transferred] using delivered)]
      subst j
      simp only [transferred, ite_eq_left hp, List.getElem_cons_zero, delivers hp]
      by_cases empty : view.used s = 0
      · have he := ((legal.2 hp).resolve_left (by simpa using empty)).2
        have nil := (view.contents_eq_nil s).mpr empty
        simp [empty, nil, he]
      · have pos : 0 < (view.contents s).length := by
          simpa using toNat_pos_of_nonzero empty
        rw [ite_eq_right empty, List.getElem_append_left pos, view.getElem_contents]
        rfl
    · have offset : (transferred pop output).length ≤ j := by
        simpa only [length_transferred] using Nat.le_of_not_gt delivered
      rw [List.getElem_append_right offset, view.getElem_contents]
      by_cases old : j < (view.used s).toNat
      · rw [List.getElem_append_left (by simpa only [FifoView.length_contents] using old),
          view.getElem_contents]
        have wide : (pop.setWidth k).toNat = pop.toNat := by
          rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
          rcases pop.eq_zero_or_eq_one with rfl | rfl
          · exact Nat.two_pow_pos k
          · exact Nat.one_lt_two_pow (by omega)
        have nonempty : view.used s ≠ 0 := by
          intro hz
          simp [hz] at old
        have fits : j - pop.toNat < 2 ^ k := by have := (view.used s).isLt; omega
        have le : pop.setWidth k ≤ view.used s := BitVec.le_def.mpr (by rw [wide]; omega)
        have index : BitVec.ofNat k (j - pop.toNat) <
            (if view.used s = 0 then 0 else view.used s - pop.setWidth k) := by
          rw [ite_eq_right nonempty, BitVec.lt_def, BitVec.toNat_sub_of_le le, wide,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
          omega
        simp only [length_transferred]
        rw [retained _ index, ← BitVec.ofNat_toNat k pop, ← BitVec.ofNat_add]
        rw [Nat.sub_add_cancel (Nat.le_of_not_gt delivered)]
      · have he : push = 1#1 := push.eq_zero_or_eq_one.resolve_left (by
          intro hz
          simp [hz] at hr
          omega)
        have pos : 0 < (view.used next).toNat := by omega
        have nonzero : view.used next ≠ 0 := by intro hz; simp [hz] at pos
        have fits : j - pop.toNat < 2 ^ k := by have := (view.used next).isLt; omega
        have last : BitVec.ofNat k (j - pop.toNat) = view.used next - 1#k := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, subOne_toNat hw _ pos]
          simp [he] at balance
          omega
        have addr : j - (view.contents s).length = 0 := by simp; omega
        rw [List.getElem_append_right (by simp; omega)]
        rw [length_transferred, last]
        change view.item next (view.used next - 1) = _
        rw [written he nonzero]
        simp only [transferred, ite_eq_left he, addr, List.getElem_cons_zero]

/-- A queue boundary described only by sampled events and its retained
payloads, not by whether empty or full storage permits a transfer. -/
structure ReadyValidStream (State Input Data : Type) where
  sound : State → Prop
  contents : State → List Data
  clear : Input → BitVec 1
  step : State → Input → State
  accept : State → Input → List Data
  deliver : State → Input → List Data

structure StreamTrace (Data : Type) where
  accepted : List Data
  delivered : List Data

def ReadyValidStream.trace (q : ReadyValidStream State Input Data) (s : State) :
    List Input → StreamTrace Data
  | [] => ⟨[], []⟩
  | i :: rest =>
    let tail := q.trace (q.step s i) rest
    ⟨q.accept s i ++ tail.accepted, q.deliver s i ++ tail.delivered⟩

def ReadyValidStream.run (q : ReadyValidStream State Input Data)
    (s : State) (inputs : List Input) : State :=
  inputs.foldl q.step s

/-- A clear ends the current stream epoch. On each other edge, delivered
beats followed by retained beats are exactly the old contents followed by
the accepted beats. Invalid data does not contribute to either stream. -/
structure StreamContract (q : ReadyValidStream State Input Data) : Prop where
  clears : ∀ s i, q.clear i = 1#1 → q.sound (q.step s i) ∧ q.contents (q.step s i) = []
  conserves : ∀ s i, q.sound s → q.clear i = 0#1 →
    q.sound (q.step s i) ∧
      q.deliver s i ++ q.contents (q.step s i) = q.contents s ++ q.accept s i

/-- Cancel the internal transfer on one edge. The downstream's retained
items will be delivered before the upstream's retained items. -/
theorem StreamContract.cascadeEdge
    {Data : Type}
    {sourceAccepted middleDelivered middleAccepted sinkDelivered : List Data}
    {upstreamBefore upstreamAfter downstreamBefore downstreamAfter : List Data}
    (upstream : middleDelivered ++ upstreamAfter = upstreamBefore ++ sourceAccepted)
    (downstream : sinkDelivered ++ downstreamAfter = downstreamBefore ++ middleAccepted)
    (connected : middleAccepted = middleDelivered) :
    sinkDelivered ++ (downstreamAfter ++ upstreamAfter) =
      (downstreamBefore ++ upstreamBefore) ++ sourceAccepted := by
  calc
    sinkDelivered ++ (downstreamAfter ++ upstreamAfter) =
        (sinkDelivered ++ downstreamAfter) ++ upstreamAfter := by rw [List.append_assoc]
    _ = downstreamBefore ++ (middleDelivered ++ upstreamAfter) := by
      rw [downstream, connected, List.append_assoc]
    _ = (downstreamBefore ++ upstreamBefore) ++ sourceAccepted := by
      rw [upstream, List.append_assoc]

/-- Combine stream conservation equations when the intermediate streams agree. -/
theorem StreamContract.cascadeConservation
    {Data : Type}
    {sourceAccepted middleDelivered middleAccepted sinkDelivered : List Data}
    {upstreamRetained downstreamRetained : List Data}
    (upstream : middleDelivered ++ upstreamRetained = sourceAccepted)
    (downstream : sinkDelivered ++ downstreamRetained = middleAccepted)
    (connected : middleAccepted = middleDelivered) :
    sinkDelivered ++ downstreamRetained ++ upstreamRetained = sourceAccepted := by
  simpa only [List.append_assoc, List.nil_append] using
    StreamContract.cascadeEdge (upstreamBefore := []) (downstreamBefore := [])
      upstream downstream connected

/-- Compose stream laws across a directly connected ready/valid path. The
link's cycle-by-cycle payload, valid, and ready equalities establish that the
downstream accepted exactly the stream delivered by the upstream. -/
theorem StreamContract.cascadeAcrossLinks
    {Data : Type}
    (links : List (ReadyValidLink Data))
    {sourceAccepted sinkDelivered : List Data}
    {upstreamRetained downstreamRetained : List Data}
    (upstream : ReadyValidLink.sourceTrace links ++ upstreamRetained =
      sourceAccepted)
    (downstream : sinkDelivered ++ downstreamRetained =
      ReadyValidLink.sinkTrace links) :
    sinkDelivered ++ downstreamRetained ++ upstreamRetained = sourceAccepted :=
  StreamContract.cascadeConservation upstream downstream
    (ReadyValidLink.traceTransfers_eq links).symm

theorem StreamContract.conservesTrace {q : ReadyValidStream State Input Data}
    (h : StreamContract q) (s : State) (inputs : List Input)
    (sound : q.sound s) (active : ∀ i ∈ inputs, q.clear i = 0#1) :
    q.sound (q.run s inputs) ∧
      (q.trace s inputs).delivered ++ q.contents (q.run s inputs) =
        q.contents s ++ (q.trace s inputs).accepted := by
  induction inputs generalizing s with
  | nil => exact ⟨sound, by simp [ReadyValidStream.trace, ReadyValidStream.run]⟩
  | cons i rest ih =>
    have ⟨nextSound, edge⟩ := h.conserves s i sound (active i List.mem_cons_self)
    have ⟨finalSound, tail⟩ := ih (q.step s i) nextSound
      (fun j hj => active j (List.mem_cons_of_mem _ hj))
    refine ⟨finalSound, ?_⟩
    change (q.deliver s i ++ (q.trace (q.step s i) rest).delivered) ++
      q.contents (q.run (q.step s i) rest) =
        q.contents s ++ (q.accept s i ++ (q.trace (q.step s i) rest).accepted)
    rw [List.append_assoc, tail, ← List.append_assoc, edge, List.append_assoc]

/-- On every finite prefix of an epoch, outstanding beats are the suffix of
accepted beats that has not yet been delivered. -/
theorem StreamContract.afterClear {q : ReadyValidStream State Input Data}
    (h : StreamContract q) (s : State) (start : Input) (inputs : List Input)
    (clear : q.clear start = 1#1) (active : ∀ i ∈ inputs, q.clear i = 0#1) :
    let first := q.step s start
    (q.trace first inputs).delivered ++ q.contents (q.run first inputs) =
      (q.trace first inputs).accepted := by
  have ⟨sound, empty⟩ := h.clears s start clear
  simpa only [empty, List.nil_append] using (h.conservesTrace _ inputs sound active).2

theorem StreamContract.deliveredPrefix {q : ReadyValidStream State Input Data}
    (h : StreamContract q) (s : State) (start : Input) (inputs : List Input)
    (clear : q.clear start = 1#1) (active : ∀ i ∈ inputs, q.clear i = 0#1) :
    let trace := q.trace (q.step s start) inputs
    trace.delivered <+: trace.accepted :=
  ⟨_, (h.afterClear s start inputs clear active)⟩

theorem StreamContract.deliveredWhenDrained {q : ReadyValidStream State Input Data}
    (h : StreamContract q) (s : State) (start : Input) (inputs : List Input)
    (clear : q.clear start = 1#1) (active : ∀ i ∈ inputs, q.clear i = 0#1)
    (drained : q.contents (q.run (q.step s start) inputs) = []) :
    (q.trace (q.step s start) inputs).delivered = (q.trace (q.step s start) inputs).accepted := by
  simpa only [drained, List.append_nil] using h.afterClear s start inputs clear active

/-- If an idle input accepts nothing and the ready consumer takes one beat
whenever the queue is nonempty, `n` such edges remove up to `n` beats.
This progress condition is separate from the stream safety contract. -/
theorem StreamContract.drainLength {q : ReadyValidStream State Input Data}
    (h : StreamContract q) (s : State) (i : Input) (n : Nat)
    (sound : q.sound s) (active : q.clear i = 0#1)
    (noAccept : ∀ s, q.accept s i = [])
    (takesOne : ∀ s, q.sound s → q.contents s ≠ [] → (q.deliver s i).length = 1) :
    (q.contents (q.run s (List.replicate n i))).length = (q.contents s).length - n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have ⟨nextSound, edge⟩ := h.conserves s i sound active
    rw [noAccept s, List.append_nil] at edge
    have size := congrArg List.length edge
    rw [List.length_append] at size
    have nextSize : (q.contents (q.step s i)).length = (q.contents s).length - 1 := by
      by_cases empty : q.contents s = []
      · simp only [empty, List.length_nil] at size ⊢
        omega
      · rw [takesOne s sound empty] at size
        omega
    rw [List.replicate_succ]
    change (q.contents (q.run (q.step s i) (List.replicate n i))).length = _
    rw [ih _ nextSound, nextSize]
    omega

/-- Whether the first stage in a ready/valid pipeline can accept a beat. -/
def pipelineReady : List Bool → Bool → Bool
  | [], downstreamReady => downstreamReady
  | occupied :: rest, downstreamReady =>
    !occupied || pipelineReady rest downstreamReady

/-- The valid bits after one edge of a chain of registered ready/valid
stages. Each stage either retains its value under backpressure or takes the
valid bit of its predecessor. -/
def pipelineNextOccupied : List Bool → Bool → Bool → List Bool
  | [], _, _ => []
  | occupied :: rest, inputValid, downstreamReady =>
    let ready := !occupied || pipelineReady rest downstreamReady
    (if ready then inputValid else occupied) ::
      pipelineNextOccupied rest occupied downstreamReady

/-- The valid bit at the output end of a pipeline. -/
def pipelineOutputValid : List Bool → Bool
  | [] => false
  | [occupied] => occupied
  | _ :: rest => pipelineOutputValid rest

/-- The number of occupied stages in a pipeline. -/
def pipelineCount (occupied : List Bool) : Nat :=
  (occupied.map Bool.toNat).sum

/-- Whether a beat is accepted by a nonempty pipeline. -/
def pipelineAccepts (occupied : List Bool) (inputValid downstreamReady : Bool) : Bool :=
  match occupied with
  | [] => false
  | _ :: _ => inputValid && pipelineReady occupied downstreamReady

/-- A chain of registered stages conserves its count: the next count plus
the beat delivered is the current count plus the beat accepted. This holds
for every pipeline depth and every ready/valid combination. -/
theorem pipelineNext_count (occupied : List Bool) (inputValid downstreamReady : Bool) :
    pipelineCount (pipelineNextOccupied occupied inputValid downstreamReady) +
        (pipelineOutputValid occupied && downstreamReady).toNat =
      pipelineCount occupied +
        (pipelineAccepts occupied inputValid downstreamReady).toNat := by
  induction occupied generalizing inputValid with
  | nil =>
    simp [pipelineNextOccupied, pipelineCount, pipelineOutputValid, pipelineAccepts]
  | cons current rest ih =>
    cases rest with
    | nil =>
      cases current <;> cases inputValid <;> cases downstreamReady <;>
        decide
    | cons next tail =>
      have tailCount := ih current
      cases current <;> cases next <;> cases inputValid <;>
        cases hReady : pipelineReady tail downstreamReady <;>
        simp [pipelineNextOccupied, pipelineCount, pipelineOutputValid,
          pipelineReady, pipelineAccepts, hReady] at tailCount ⊢ <;>
        omega

/-- A full pipeline with no downstream readiness refuses input and holds
every stage, independently of its depth. -/
theorem pipelineFull_stalls (occupied : List Bool)
    (full : ∀ bit ∈ occupied, bit = true) (inputValid : Bool) :
    pipelineReady occupied false = false ∧
      pipelineNextOccupied occupied inputValid false = occupied := by
  induction occupied generalizing inputValid with
  | nil => simp [pipelineReady, pipelineNextOccupied]
  | cons current rest ih =>
    have currentFull := full current List.mem_cons_self
    have restFull : ∀ bit ∈ rest, bit = true := fun bit present =>
      full bit (List.mem_cons_of_mem _ present)
    subst current
    have restStalls := ih restFull true
    simp [pipelineReady, pipelineNextOccupied, restStalls.1, restStalls.2]

end RohdHcl.Spec
