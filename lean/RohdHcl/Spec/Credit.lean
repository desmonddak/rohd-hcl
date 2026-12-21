-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Credit.lean
-- Capacity accounting for a synchronous credit link.
--
-- 2026 December 21
-- Author: ROHD-HCL contributors

import Rohd.Core

namespace RohdHcl.Spec.Credit

/-- Every receiver slot is either available to the sender, reserved by
data in flight, occupied at the receiver, or represented by a credit in flight. -/
structure State where
  available : Nat
  forward : Nat
  retained : Nat
  returning : Nat

def State.total (s : State) : Nat :=
  s.available + s.forward + s.retained + s.returning

def State.init (capacity : Nat) : State := ⟨capacity, 0, 0, 0⟩

structure Actions where
  sent : Nat
  arrived : Nat
  released : Nat
  returned : Nat

/-- Each action spends its old pool. A credit received on this edge is
available on the next edge, not to a send on this one. -/
def Actions.Legal (a : Actions) (s : State) : Prop :=
  a.sent ≤ s.available ∧ a.arrived ≤ s.forward ∧
    a.released ≤ s.retained ∧ a.returned ≤ s.returning

def State.step (s : State) (a : Actions) : State :=
  ⟨s.available - a.sent + a.returned, s.forward - a.arrived + a.sent,
    s.retained - a.released + a.arrived, s.returning - a.returned + a.released⟩

theorem State.step_total (s : State) (a : Actions) (legal : a.Legal s) :
    (s.step a).total = s.total := by
  rcases legal with ⟨send, arrive, release, giveBack⟩
  simp only [State.total, State.step]
  omega

def State.stepsLegal (s : State) : List Actions → Prop
  | [] => True
  | a :: rest => a.Legal s ∧ (s.step a).stepsLegal rest

/-- The capacity budget is conserved across every prefix of a legal epoch. -/
theorem State.run_total (s : State) (actions : List Actions) (legal : s.stepsLegal actions) :
    (actions.foldl State.step s).total = s.total := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih =>
    exact (ih (s.step a) legal.2).trans (s.step_total a legal.1)

theorem State.run_from_init (capacity : Nat) (actions : List Actions)
    (legal : (State.init capacity).stepsLegal actions) :
    (actions.foldl State.step (State.init capacity)).total = capacity := by
  simpa [State.init, State.total] using (State.init capacity).run_total actions legal

theorem State.reserved_le_capacity (s : State) {capacity : Nat} (budget : s.total = capacity) :
    s.forward + s.retained ≤ capacity := by
  unfold State.total at budget
  omega

end RohdHcl.Spec.Credit
