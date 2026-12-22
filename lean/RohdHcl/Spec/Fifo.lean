-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Fifo.lean
-- Laws of an action-driven FIFO, independent of its storage representation.
--
-- 2026 November 28
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Core

namespace RohdHcl.Spec

/-- Unit advance of an index in `0..last`, with wrap at `last`. -/
def ringSuccessor (last index : BitVec width) : BitVec width :=
  if index = last then 0 else index + 1#width

theorem ringSuccessor_inRange {last index : BitVec width} (hw : 0 < width)
    (h : index ≤ last) : ringSuccessor last index ≤ last := by
  by_cases he : index = last
  · simp [ringSuccessor, he, BitVec.le_def]
  · have hlt : index.toNat < last.toNat :=
      Nat.lt_of_le_of_ne (BitVec.le_def.mp h) (BitVec.toNat_ne_iff_ne.mpr he)
    have hfit : index.toNat + 1 < 2 ^ width := Nat.lt_of_le_of_lt (by omega) last.isLt
    rw [ringSuccessor, ite_eq_right he, BitVec.le_def, BitVec.toNat_add, BitVec.toNat_one hw,
      Nat.mod_eq_of_lt hfit]
    omega

/-- Logical contents of a FIFO. Index zero is the oldest retained item.
Only indices strictly below `used` describe retained items. -/
structure FifoView (State Data : Type) (countWidth : Nat) where
  sound : State → Prop
  used : State → BitVec countWidth
  item : State → BitVec countWidth → Data

/-- Clock, reset, enqueue, payload and dequeue, in port order. -/
abbrev FifoCycle (State Data Result : Type) :=
  State → BitVec 1 → BitVec 1 → BitVec 1 → Data → BitVec 1 → Result

structure FifoPorts (State Data : Type) where
  empty : State → BitVec 1
  full : State → BitVec 1
  canEnqueue : FifoCycle State Data (BitVec 1)
  outputValid : FifoCycle State Data (BitVec 1)
  readData : FifoCycle State Data Data
  step : FifoCycle State Data State

def actionAllowed (capacity used : BitVec k) (bypass : Bool)
    (enqueue dequeue : BitVec 1) : Prop :=
  (enqueue = 1#1 → used < capacity ∨ dequeue = 1#1) ∧
  (dequeue = 1#1 → used ≠ 0 ∨ (bypass = true ∧ enqueue = 1#1))

def usedAfter (used : BitVec k) (enqueue dequeue : BitVec 1) : BitVec k :=
  used + enqueue.setWidth k - dequeue.setWidth k

/-- Legal actions conserve the count in natural numbers, even when the
intermediate `used + 1` during full replacement wraps. -/
theorem usedAfter_balance (hw : 0 < k) {capacity used : BitVec k}
    {bypass : Bool} {push pop : BitVec 1}
    (legal : actionAllowed capacity used bypass push pop) :
    (usedAfter used push pop).toNat + pop.toNat = used.toNat + push.toNat := by
  rcases push.eq_zero_or_eq_one with rfl | rfl <;> rcases pop.eq_zero_or_eq_one with rfl | rfl
  · simp [usedAfter]
  · have nonzero := (legal.2 rfl).resolve_right (by simp)
    have pos := BitVec.toNat_pos_of_ne_zero nonzero
    have fits : 1#k ≤ used := BitVec.le_def.mpr (by rw [BitVec.toNat_one hw]; omega)
    have one : (1#1).setWidth k = 1#k := (BitVec.ofNat_toNat k 1#1).symm
    rw [usedAfter, BitVec.setWidth_zero, BitVec.add_zero, one]
    change (used - 1#k).toNat + 1 = used.toNat + 0
    rw [BitVec.toNat_sub_of_le fits, BitVec.toNat_one hw]
    omega
  · have room := BitVec.lt_def.mp ((legal.1 rfl).resolve_right (by decide))
    have fits : used.toNat + 1 < 2 ^ k := by have := capacity.isLt; omega
    simp [usedAfter, BitVec.toNat_add, Nat.mod_eq_of_lt fits]
  · rw [usedAfter, BitVec.add_sub_cancel]

/-- Non-reset step: drop the transferred head, preserve every other item
in order, and append the enqueued item. Empty bypass retains nothing. -/
def FifoView.Advances (view : FifoView State Data k) (s next : State)
    (enqueue dequeue : BitVec 1) (data : Data) : Prop :=
  view.sound next ∧
    view.used next = usedAfter (view.used s) enqueue dequeue ∧
    (∀ i, i < (if view.used s = 0 then 0 else view.used s - dequeue.setWidth k) →
      view.item next i = view.item s (i + dequeue.setWidth k)) ∧
    (enqueue = 1#1 → view.used next ≠ 0 →
      view.item next (view.used next - 1) = data)

/-- Observable FIFO behavior. No particular pointers, storage, state
encoding or invalid read value is required of an implementation. -/
structure FifoContract (view : FifoView State Data k) (capacity : BitVec k)
    (bypass : Bool) (ports : FifoPorts State Data) : Prop where
  bounded : ∀ s, view.sound s → view.used s ≤ capacity
  empty : ∀ s, view.sound s → ports.empty s = BitVec.ofBool (view.used s == 0)
  full : ∀ s, view.sound s → ports.full s = BitVec.ofBool (view.used s == capacity)
  canEnqueue : ∀ s clk reset enqueue data dequeue, view.sound s →
    ports.canEnqueue s clk reset enqueue data dequeue =
      (~~~(BitVec.ofBool (view.used s == capacity)) |||
        (dequeue &&& ~~~(BitVec.ofBool (view.used s == 0))))
  outputValid : ∀ s clk reset enqueue data dequeue, view.sound s →
    ports.outputValid s clk reset enqueue data dequeue =
      (~~~(BitVec.ofBool (view.used s == 0)) ||| (if bypass then enqueue else 0))
  head : ∀ s clk reset enqueue data dequeue, view.sound s → view.used s ≠ 0 →
    ports.readData s clk reset enqueue data dequeue = view.item s 0
  passThrough : bypass = true →
    ∀ s clk reset data dequeue, view.sound s → view.used s = 0 →
      ports.readData s clk reset 1#1 data dequeue = data
  cleared : ∀ s clk enqueue data dequeue,
    let next := ports.step s clk 1#1 enqueue data dequeue
    view.sound next ∧ view.used next = 0
  advance : ∀ s clk enqueue data dequeue, view.sound s →
    actionAllowed capacity (view.used s) bypass enqueue dequeue →
    view.Advances s (ports.step s clk 0#1 enqueue data dequeue) enqueue dequeue data

/-- A nonempty FIFO preserves its head through any step without dequeue,
including an enqueue while the consumer is stalled. -/
theorem FifoView.Advances.holdsHead {view : FifoView State Data k}
    {s next : State} {enqueue : BitVec 1} {data : Data}
    (h : view.Advances s next enqueue 0#1 data) (hne : 0 < view.used s) :
    view.item next 0 = view.item s 0 := by
  have nz : view.used s ≠ 0 := by
    intro hz
    simp [hz] at hne
  simpa using h.2.2.1 0 (by rw [ite_eq_right nz]; simpa using hne)

end RohdHcl.Spec
