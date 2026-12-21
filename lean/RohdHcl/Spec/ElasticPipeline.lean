-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ElasticPipeline.lean
-- A chain of registered ready/valid stages of any depth and payload.
--
-- 2026 November 30
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import RohdHcl.Spec.ReadyValid
import Rohd.Spec.ReadyValid
import Rohd.Spec.Gates

namespace RohdHcl.Spec

/-- What a ready/valid boundary presents: a beat when valid, else nothing. -/
def offer (valid : BitVec 1) (data : α) : Option α :=
  if valid = 1#1 then some data else none

theorem transferred_and (valid ready : BitVec 1) (data : α) :
    transferred (valid &&& ready) data =
      if ready = 1#1 then (offer valid data).toList else [] := by
  rcases valid.eq_zero_or_eq_one with rfl | rfl <;>
    rcases ready.eq_zero_or_eq_one with rfl | rfl <;> simp [transferred, offer]

/-! The stages are listed from the input end. A stage holds at most one
beat: `none` when it is empty. -/

/-- Whether the first stage takes a beat: it is empty, or a later stage
makes room in this cycle, which in the end needs the consumer ready. -/
def slotsReady (slots : List (Option α)) (ready : BitVec 1) : BitVec 1 :=
  BitVec.ofBool (Rohd.Spec.rvReady slots (ready == 1#1))

theorem slotsReady_nil (ready : BitVec 1) :
    slotsReady ([] : List (Option α)) ready = ready := by
  rcases ready.eq_zero_or_eq_one with rfl | rfl <;> rfl

theorem slotsReady_cons (slot : Option α) (rest : List (Option α)) (ready : BitVec 1) :
    slotsReady (slot :: rest) ready = BitVec.ofBool slot.isNone ||| slotsReady rest ready := by
  simp only [slotsReady, Rohd.Spec.rvReady, BitVec.ofBool_or_ofBool]

/-- One clock edge. A stage that can take a beat takes what the stage
before it offers, which is nothing if that stage is empty; one that cannot
keeps its beat. -/
def slotsStep (slots : List (Option α)) (input : Option α) (ready : BitVec 1) :
    List (Option α) :=
  Rohd.Spec.rvStep slots input (ready == 1#1)

theorem slotsStep_nil (input : Option α) (ready : BitVec 1) :
    slotsStep [] input ready = [] := rfl

theorem slotsStep_cons (slot : Option α) (rest : List (Option α))
    (input : Option α) (ready : BitVec 1) :
    slotsStep (slot :: rest) input ready =
      (if slotsReady (slot :: rest) ready = 1#1 then input else slot) ::
        slotsStep rest slot ready := by
  simp only [slotsStep, slotsReady, Rohd.Spec.rvStep, Rohd.Spec.ofBool_eq_one]

/-- One clock edge with a synchronous reset, which empties every stage. -/
def slotsEdge (slots : List (Option α)) (reset : BitVec 1) (input : Option α)
    (ready : BitVec 1) : List (Option α) :=
  Rohd.Spec.rvNext slots input (ready == 1#1) (reset == 1#1)

theorem slotsEdge_reset (slots : List (Option α)) (input : Option α) (ready : BitVec 1) :
    slotsEdge slots 1#1 input ready = List.replicate slots.length none := by
  simp [slotsEdge, Rohd.Spec.rvNext, List.map_const']

theorem slotsEdge_active (slots : List (Option α)) (input : Option α) (ready : BitVec 1) :
    slotsEdge slots 0#1 input ready = slotsStep slots input ready := rfl

/-- The last stored offer; there is no stored offer for an empty topology. -/
def slotsOut (slots : List (Option α)) : Option α :=
  Rohd.Spec.rvOutput slots none

/-- The beats held, in the order they will be delivered. -/
def slotsContents (slots : List (Option α)) : List α :=
  Rohd.Spec.rvContents slots

/-- Unlike HCL's empty chain, ROHD's empty topology is a wire. -/
theorem slotsOut_rohd (slot : Option α) (rest : List (Option α)) (input : Option α) :
    slotsOut (slot :: rest) = Rohd.Spec.rvOutput (slot :: rest) input := rfl

@[simp] theorem length_slotsStep (slots : List (Option α)) (input : Option α)
    (ready : BitVec 1) : (slotsStep slots input ready).length = slots.length :=
  Rohd.Spec.rvStep_length slots input (ready == 1#1)

@[simp] theorem length_slotsEdge (slots : List (Option α)) (reset : BitVec 1)
    (input : Option α) (ready : BitVec 1) :
    (slotsEdge slots reset input ready).length = slots.length := by
  unfold slotsEdge Rohd.Spec.rvNext
  split
  · simp
  · exact Rohd.Spec.rvStep_length _ _ _

theorem slotsContents_empty (count : Nat) :
    slotsContents (List.replicate count (none : Option α)) = [] := by
  simpa [slotsContents, Rohd.Spec.rvNext, List.map_const'] using
    Rohd.Spec.rv_reset_flush (List.replicate count (none : Option α)) none false

theorem length_slotsContents_le (slots : List (Option α)) :
    (slotsContents slots).length ≤ slots.length := by
  induction slots with
  | nil => simp [slotsContents, Rohd.Spec.rvContents]
  | cons slot rest ih =>
    simp only [slotsContents] at ih
    cases slot <;> simp [slotsContents, Rohd.Spec.rvContents] <;> omega

theorem slotsOut_concat (front : List (Option α)) (slot : Option α) :
    slotsOut (front ++ [slot]) = slot := by
  induction front with
  | nil => rfl
  | cons first rest ih =>
    cases rest with
    | nil => rfl
    | cons next rest => simpa [slotsOut, Rohd.Spec.rvOutput] using ih

/-- Nothing is lost, repeated or reordered on an edge, at any depth: the
beat delivered, then the beats held afterwards, are the beats held before,
then the beat accepted. A stage that is not ready keeps its beat, and one
that is ready passes it on in the same cycle. -/
theorem slotsStep_conserves (slot : Option α) (rest : List (Option α)) (input : Option α)
    (ready : BitVec 1) :
    (if ready = 1#1 then (slotsOut (slot :: rest)).toList else []) ++
        slotsContents (slotsStep (slot :: rest) input ready) =
      slotsContents (slot :: rest) ++
        (if slotsReady (slot :: rest) ready = 1#1 then input.toList else []) := by
  simpa only [slotsOut_rohd slot rest input, slotsStep, slotsContents, slotsReady,
    Rohd.Spec.ofBool_eq_one, beq_iff_eq] using
    Rohd.Spec.rvStep_conservation (slot :: rest) input (ready == 1#1)

/-- A full chain whose consumer is not ready takes nothing and moves
nothing, at any depth. -/
theorem slotsFull_stalls (slots : List (Option α))
    (full : ∀ slot ∈ slots, slot.isSome = true) (input : Option α) :
    slotsReady slots 0#1 = 0#1 ∧ slotsStep slots input 0#1 = slots := by
  induction slots generalizing input with
  | nil => exact ⟨rfl, rfl⟩
  | cons slot rest ih =>
    have ⟨stalled, same⟩ := ih (fun each present => full each (List.mem_cons_of_mem _ present)) slot
    have held := full slot List.mem_cons_self
    cases slot with
    | none => simp at held
    | some beat => simp [slotsStep_cons, slotsReady_cons, stalled, same]

theorem slotsStep_empty (count : Nat) (input : Option α) (ready : BitVec 1) :
    slotsStep (List.replicate (count + 1) none) input ready =
      input :: List.replicate count none := by
  induction count generalizing input with
  | zero => rfl
  | succ count ih =>
    show slotsStep (none :: List.replicate (count + 1) none) input ready =
      input :: none :: List.replicate count none
    rw [slotsStep_cons, ih]
    simp [slotsReady, Rohd.Spec.rvReady]

/-- A beat with an empty stage after it moves on one stage, whatever is
behind it and whether or not the consumer is ready. -/
private theorem slotsStep_advances (front : List (Option α)) (beat : α) (count : Nat)
    (input : Option α) (ready : BitVec 1) :
    ∃ moved : List (Option α), moved.length = front.length + 1 ∧
      slotsStep (front ++ some beat :: List.replicate (count + 1) none) input ready =
        moved ++ some beat :: List.replicate count none := by
  induction front generalizing input with
  | nil =>
    refine ⟨[input], rfl, ?_⟩
    have room : slotsReady (some beat :: List.replicate (count + 1) none) ready = 1#1 := rfl
    show slotsStep (some beat :: List.replicate (count + 1) none) input ready =
      input :: some beat :: List.replicate count none
    rw [slotsStep_cons, slotsStep_empty, room]
    simp
  | cons first rest ih =>
    obtain ⟨moved, size, edge⟩ := ih first
    refine ⟨(if slotsReady (first :: (rest ++ some beat :: List.replicate (count + 1) none))
        ready = 1#1
      then input else first) :: moved, by simp [size], ?_⟩
    show slotsStep (first :: (rest ++ some beat :: List.replicate (count + 1) none)) input ready =
      _ :: (moved ++ some beat :: List.replicate count none)
    rw [slotsStep_cons, edge]

/-- An input and the consumer's readiness on one edge. -/
abbrev SlotEvent (α : Type) := Option α × BitVec 1

/-- The stages after a run of edges without a reset. -/
def slotsRun (slots : List (Option α)) (events : List (SlotEvent α)) : List (Option α) :=
  events.foldl (fun slots event => slotsStep slots event.1 event.2) slots

private theorem slotsRun_travels (front : List (Option α)) (beat : α) (count : Nat)
    (events : List (SlotEvent α)) (room : events.length ≤ count) :
    ∃ moved : List (Option α), moved.length = front.length + events.length ∧
      slotsRun (front ++ some beat :: List.replicate count none) events =
        moved ++ some beat :: List.replicate (count - events.length) none := by
  induction events generalizing front count with
  | nil => exact ⟨front, rfl, rfl⟩
  | cons event rest ih =>
    obtain ⟨count, rfl⟩ : ∃ fewer, count = fewer + 1 := ⟨count - 1, by simp at room; omega⟩
    obtain ⟨moved, size, edge⟩ := slotsStep_advances front beat count event.1 event.2
    obtain ⟨after, total, run⟩ := ih moved count (by simpa using room)
    refine ⟨after, by simp [total, size]; omega, ?_⟩
    simpa [slotsRun, edge] using run

/-- The latency of an empty chain is exactly its depth, at any depth and
for any payload: a beat taken by an empty chain is offered to the consumer
after `depth` edges, whatever the consumer and the producer do meanwhile. -/
theorem slots_latency (beat : α) (ready : BitVec 1) (events : List (SlotEvent α)) :
    slotsOut (slotsRun (slotsStep (List.replicate (events.length + 1) none) (some beat) ready)
      events) = some beat := by
  rw [slotsStep_empty]
  obtain ⟨moved, _, run⟩ := slotsRun_travels [] beat events.length events (Nat.le_refl _)
  simp only [List.nil_append] at run
  rw [run, Nat.sub_self]
  exact slotsOut_concat moved (some beat)

/-- It is not offered any earlier. -/
theorem slots_notEarly (beat : α) (ready : BitVec 1) (depth : Nat)
    (events : List (SlotEvent α)) (early : events.length + 1 < depth) :
    slotsOut (slotsRun (slotsStep (List.replicate depth none) (some beat) ready) events) =
      none := by
  obtain ⟨count, rfl⟩ : ∃ fewer, depth = fewer + 1 := ⟨depth - 1, by omega⟩
  rw [slotsStep_empty]
  obtain ⟨moved, _, run⟩ := slotsRun_travels [] beat count events (by omega)
  simp only [List.nil_append] at run
  obtain ⟨left, gap⟩ : ∃ left, count - events.length = left + 1 :=
    ⟨count - events.length - 1, by omega⟩
  rw [run, gap, List.replicate_succ']
  have regroup : moved ++ some beat :: (List.replicate left none ++ [none]) =
      (moved ++ some beat :: List.replicate left none) ++ [none] := by simp
  rw [regroup]
  exact slotsOut_concat _ none

/-- How a machine is read as a chain of registered ready/valid stages. -/
structure ElasticPipelineView (State Input Data : Type) where
  slots : State → List (Option Data)
  step : State → Input → State
  reset : Input → BitVec 1
  valid : Input → BitVec 1
  data : Input → Data
  ready : Input → BitVec 1
  upstreamReady : State → Input → BitVec 1
  downstreamValid : State → Input → BitVec 1
  downstreamData : State → Input → Data

/-- The machine is a chain of `depth` stages. This is the only fact needed
of an instance: every law below follows from it, for any depth and data. -/
structure ElasticPipelineView.Refines (view : ElasticPipelineView State Input Data)
    (depth : Nat) : Prop where
  positive : 0 < depth
  depth : ∀ s, (view.slots s).length = depth
  edge : ∀ s i, view.slots (view.step s i) =
    slotsEdge (view.slots s) (view.reset i) (offer (view.valid i) (view.data i)) (view.ready i)
  accepts : ∀ s i, view.upstreamReady s i = slotsReady (view.slots s) (view.ready i)
  offers : ∀ s i, offer (view.downstreamValid s i) (view.downstreamData s i) =
    slotsOut (view.slots s)

/-- The transfers at the two boundaries, and the beats held between. -/
def ElasticPipelineView.stream (view : ElasticPipelineView State Input Data) :
    ReadyValidStream State Input Data where
  sound := fun _ => True
  contents := fun s => slotsContents (view.slots s)
  clear := view.reset
  step := view.step
  accept s i := transferred (view.valid i &&& view.upstreamReady s i) (view.data i)
  deliver s i := transferred (view.downstreamValid s i &&& view.ready i) (view.downstreamData s i)

/-- What an input of the machine is to the chain. -/
def ElasticPipelineView.event (view : ElasticPipelineView State Input Data) (i : Input) :
    SlotEvent Data :=
  (offer (view.valid i) (view.data i), view.ready i)

namespace ElasticPipelineView.Refines

variable {view : ElasticPipelineView State Input Data} {depth : Nat}

/-- A reset edge empties every stage. -/
theorem resets (h : view.Refines depth) (s : State) (i : Input) (reset : view.reset i = 1#1) :
    view.slots (view.step s i) = List.replicate depth none := by
  rw [h.edge, reset, slotsEdge_reset, h.depth]

/-- It never holds more beats than it has stages. -/
theorem bounded (h : view.Refines depth) (s : State) :
    (slotsContents (view.slots s)).length ≤ depth := by
  simpa [h.depth] using length_slotsContents_le (view.slots s)

/-- Beats leave in the order they entered, none lost and none repeated,
on every finite run between resets and under any backpressure. -/
theorem streamContract (h : view.Refines depth) : StreamContract view.stream := by
  constructor
  case clears =>
    intro s i clearing
    refine ⟨trivial, ?_⟩
    change slotsContents (view.slots (view.step s i)) = []
    rw [h.resets s i clearing, slotsContents_empty]
  case conserves =>
    intro s i _ active
    refine ⟨trivial, ?_⟩
    change transferred (view.downstreamValid s i &&& view.ready i) (view.downstreamData s i) ++
      slotsContents (view.slots (view.step s i)) =
        slotsContents (view.slots s) ++
          transferred (view.valid i &&& view.upstreamReady s i) (view.data i)
    have present : view.slots s ≠ [] := by
      intro empty
      have size := h.depth s
      have positive := h.positive
      simp [empty] at size
      omega
    obtain ⟨slot, rest, shape⟩ := List.exists_cons_of_ne_nil present
    have running : view.reset i = 0#1 := active
    rw [transferred_and, h.offers, h.edge, running, slotsEdge_active, transferred_and,
      h.accepts, shape]
    exact slotsStep_conserves slot rest _ _

/-- A stalled offer is retained even if earlier stages can still advance. -/
theorem holdsOffer (h : view.Refines depth) (s : State) (i next : Input)
    (active : view.reset i = 0#1) (blocked : view.ready i = 0#1)
    (valid : view.downstreamValid s i = 1#1) :
    offer (view.downstreamValid (view.step s i) next)
        (view.downstreamData (view.step s i) next) = some (view.downstreamData s i) := by
  have size : 0 < (view.slots s).length := by simpa only [h.depth] using h.positive
  have stored : slotsOut (view.slots s) = some (view.downstreamData s i) := by
    rw [← h.offers s i, offer, ite_eq_left valid]
  have nonempty : view.slots s ≠ [] := by
    intro empty
    simp [empty] at size
  obtain ⟨slot, rest, shape⟩ := List.exists_cons_of_ne_nil nonempty
  let input := offer (view.valid i) (view.data i)
  have offered : Rohd.Spec.rvOutput (view.slots s) input = some (view.downstreamData s i) := by
    rw [shape, ← slotsOut_rohd slot rest input, ← shape]
    exact stored
  rw [h.offers, h.edge, active, slotsEdge_active, blocked]
  exact Rohd.Spec.rv_output_stable _ input none _ size offered

/-- A full chain whose consumer is not ready refuses a beat and holds
every stage. -/
theorem stalls (h : view.Refines depth) (s : State) (i : Input)
    (full : ∀ slot ∈ view.slots s, slot.isSome = true) (active : view.reset i = 0#1)
    (blocked : view.ready i = 0#1) :
    view.upstreamReady s i = 0#1 ∧ view.slots (view.step s i) = view.slots s := by
  have ⟨stalled, same⟩ := slotsFull_stalls (view.slots s) full (offer (view.valid i) (view.data i))
  rw [h.accepts, h.edge, active, slotsEdge_active, blocked]
  exact ⟨stalled, same⟩

private theorem activeRun (h : view.Refines depth) (s : State) (inputs : List Input)
    (active : ∀ i ∈ inputs, view.reset i = 0#1) :
    view.slots (inputs.foldl view.step s) = slotsRun (view.slots s) (inputs.map view.event) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    rw [List.foldl_cons, ih _ (fun j present => active j (List.mem_cons_of_mem _ present)),
      h.edge, active i List.mem_cons_self, slotsEdge_active]
    rfl

/-- The latency of an empty pipeline is exactly its depth: a beat taken
when every stage is empty is offered to the consumer `depth` edges later,
whatever is offered behind it and whatever the consumer does meanwhile. -/
theorem latency (h : view.Refines depth) (s : State) (first : Input) (later : List Input)
    (final : Input) (empty : view.slots s = List.replicate depth none)
    (active : ∀ i ∈ first :: later, view.reset i = 0#1) (valid : view.valid first = 1#1)
    (full : later.length + 1 = depth) :
    let reached := later.foldl view.step (view.step s first)
    view.downstreamValid reached final = 1#1 ∧
      view.downstreamData reached final = view.data first := by
  intro reached
  have offered : offer (view.downstreamValid reached final) (view.downstreamData reached final) =
      some (view.data first) := by
    rw [h.offers, h.activeRun _ later (fun j present => active j (List.mem_cons_of_mem _ present)),
      h.edge, active first List.mem_cons_self, slotsEdge_active, empty]
    have size : depth = (later.map view.event).length + 1 := by simpa using full.symm
    rw [size, offer, ite_eq_left valid]
    exact slots_latency _ _ _
  unfold offer at offered
  split at offered
  · exact ⟨by assumption, by simpa using offered⟩
  · simp at offered

/-- Until then the pipeline offers the consumer nothing. -/
theorem notEarly (h : view.Refines depth) (s : State) (first : Input) (later : List Input)
    (final : Input) (empty : view.slots s = List.replicate depth none)
    (active : ∀ i ∈ first :: later, view.reset i = 0#1) (valid : view.valid first = 1#1)
    (early : later.length + 1 < depth) :
    view.downstreamValid (later.foldl view.step (view.step s first)) final = 0#1 := by
  have offered : offer (view.downstreamValid (later.foldl view.step (view.step s first)) final)
      (view.downstreamData (later.foldl view.step (view.step s first)) final) = none := by
    rw [h.offers, h.activeRun _ later (fun j present => active j (List.mem_cons_of_mem _ present)),
      h.edge, active first List.mem_cons_self, slotsEdge_active, empty, offer,
      ite_eq_left valid]
    exact slots_notEarly _ _ _ _ (by simpa using early)
  unfold offer at offered
  split at offered
  · simp at offered
  · rename_i invalid
    rcases (view.downstreamValid (later.foldl view.step (view.step s first)) final).eq_zero_or_eq_one
      with zero | one
    · exact zero
    · exact absurd one invalid

end ElasticPipelineView.Refines

/-- One clock edge of a pipeline's occupancy counter: down when a beat is
given and none taken, up when one is taken and none given. -/
def occupancyEdge (count : BitVec k) (reset accept deliver : BitVec 1) : BitVec k :=
  if reset = 1#1 then 0#k
  else if ~~~accept &&& deliver = 1#1 then count - 1#k
  else if accept &&& ~~~deliver = 1#1 then count + 1#k
  else count

/-- The machine keeps a counter in `k` bits that follows `occupancyEdge`
of the transfers at its two boundaries, and `k` bits hold its depth. -/
structure ElasticPipelineView.Counts (view : ElasticPipelineView State Input Data)
    (depth : Nat) {k : Nat} (occupancy : State → BitVec k) : Prop where
  fits : depth < 2 ^ k
  edge : ∀ s i, occupancy (view.step s i) =
    occupancyEdge (occupancy s) (view.reset i) (view.upstreamReady s i &&& view.valid i)
      (view.ready i &&& view.downstreamValid s i)

/-- The counter is the number of beats held. -/
def ElasticPipelineView.Tracks (view : ElasticPipelineView State Input Data) {k : Nat}
    (occupancy : State → BitVec k) (s : State) : Prop :=
  (occupancy s).toNat = (slotsContents (view.slots s)).length

namespace ElasticPipelineView.Counts

variable {view : ElasticPipelineView State Input Data} {depth k : Nat}
  {occupancy : State → BitVec k}

/-- A reset edge sets the counter to the number of beats held, which is
none. -/
theorem afterReset (c : view.Counts depth occupancy) (h : view.Refines depth) (s : State)
    (i : Input) (reset : view.reset i = 1#1) : view.Tracks occupancy (view.step s i) := by
  unfold ElasticPipelineView.Tracks
  rw [c.edge, reset, h.resets s i reset, slotsContents_empty]
  rfl

/-- Every other edge keeps the counter equal to the number of beats held,
at any depth: it never wraps, because that number never exceeds the depth. -/
theorem preserved (c : view.Counts depth occupancy) (h : view.Refines depth) (s : State)
    (i : Input) (active : view.reset i = 0#1) (sound : view.Tracks occupancy s) :
    view.Tracks occupancy (view.step s i) := by
  unfold ElasticPipelineView.Tracks at *
  have wide : 0 < k := by
    have positive := h.positive
    have fits := c.fits
    rcases k with _ | k
    · simp at fits
      omega
    · omega
  have conserved := congrArg List.length (h.streamContract.conserves s i trivial active).2
  simp only [ElasticPipelineView.stream, List.length_append, length_transferred] at conserved
  have after := h.bounded (view.step s i)
  have before := h.bounded s
  have fits := c.fits
  rw [BitVec.and_comm (view.valid i), BitVec.and_comm (view.downstreamValid s i)] at conserved
  rw [c.edge, active]
  generalize view.upstreamReady s i &&& view.valid i = accept at conserved ⊢
  generalize view.ready i &&& view.downstreamValid s i = deliver at conserved ⊢
  rcases accept.eq_zero_or_eq_one with rfl | rfl <;>
    rcases deliver.eq_zero_or_eq_one with rfl | rfl
  · simp [occupancyEdge] at conserved ⊢
    omega
  · simp [occupancyEdge] at conserved ⊢
    have small : 1 % 2 ^ k = 1 := Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))
    have positive := Nat.two_pow_pos k
    rw [small,
      show 2 ^ k - 1 + (occupancy s).toNat = ((occupancy s).toNat - 1) + 2 ^ k by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · simp [occupancyEdge] at conserved ⊢
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · simp [occupancyEdge] at conserved ⊢
    omega

/-- The counter is the number of beats held after any run that follows a
reset, whether or not there are further resets in it. -/
theorem reachable (c : view.Counts depth occupancy) (h : view.Refines depth) (s : State)
    (inputs : List Input) (sound : view.Tracks occupancy s) :
    view.Tracks occupancy (inputs.foldl view.step s) := by
  induction inputs generalizing s with
  | nil => exact sound
  | cons i rest ih =>
    apply ih
    rcases (view.reset i).eq_zero_or_eq_one with active | reset
    · exact c.preserved h s i active sound
    · exact c.afterReset h s i reset

/-- The counter is zero exactly when no beat is held. -/
theorem empty_iff (s : State) (sound : view.Tracks occupancy s) :
    occupancy s = 0#k ↔ slotsContents (view.slots s) = [] := by
  unfold ElasticPipelineView.Tracks at sound
  rw [← List.length_eq_zero_iff, ← sound]
  constructor
  · intro zero
    simp [zero]
  · intro zero
    exact BitVec.eq_of_toNat_eq (by simpa using zero)

/-- The counter is the depth exactly when every stage holds a beat. -/
theorem full_iff (c : view.Counts depth occupancy) (s : State)
    (sound : view.Tracks occupancy s) :
    occupancy s = BitVec.ofNat k depth ↔ (slotsContents (view.slots s)).length = depth := by
  unfold ElasticPipelineView.Tracks at sound
  have fits := c.fits
  rw [← sound]
  constructor
  · intro full
    simp [full, Nat.mod_eq_of_lt fits]
  · intro full
    exact BitVec.eq_of_toNat_eq (by simp [full, Nat.mod_eq_of_lt fits])

end ElasticPipelineView.Counts

end RohdHcl.Spec
