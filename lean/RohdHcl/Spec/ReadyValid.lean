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

end RohdHcl.Spec
