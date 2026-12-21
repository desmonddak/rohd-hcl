-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ShiftChain.lean
-- A shift register of any depth holding values of any type.
--
-- 2026 November 30
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.Sequential

namespace RohdHcl.Spec

/-- One enabled edge of a shift register whose stages are listed from the
input end: each stage takes the value of the one before it. -/
def shiftStep : List α → α → List α :=
  Rohd.Spec.pipelineShift

@[simp] theorem length_shiftStep (stages : List α) (input : α) :
    (shiftStep stages input).length = stages.length :=
  Rohd.Spec.pipelineShift_length stages input

theorem shiftStep_eq_take (stages : List α) (input : α) :
    shiftStep stages input = (input :: stages).take stages.length :=
  Rohd.Spec.pipelineShift_eq_take stages input

private theorem take_append_take (front back : List α) (n : Nat) :
    (front ++ back.take n).take n = (front ++ back).take n := by
  rw [List.take_append, List.take_append, List.take_take,
    Nat.min_eq_left (Nat.sub_le _ _)]

/-- The whole state after any run: the most recent inputs, newest first,
followed by as many of the original stages as still fit. -/
theorem shiftRun_eq_take (stages inputs : List α) :
    inputs.foldl shiftStep stages =
      (inputs.reverse ++ stages).take stages.length := by
  induction inputs generalizing stages with
  | nil => simp
  | cons input rest ih =>
    rw [List.foldl_cons, ih, length_shiftStep, shiftStep_eq_take, take_append_take,
      List.reverse_cons, List.append_assoc]
    rfl

/-- A value entering a shift register is at its last stage after exactly as
many edges as there are stages, whatever follows it in. -/
theorem shift_latency (stages : List α) (input : α) (later : List α)
    (full : later.length + 1 = stages.length) :
    (later.foldl shiftStep (shiftStep stages input)).getLast? = some input := by
  rw [shiftRun_eq_take, length_shiftStep, shiftStep_eq_take, take_append_take]
  have fits : (later.reverse ++ [input]).length = stages.length := by simpa using full
  have split : later.reverse ++ input :: stages = (later.reverse ++ [input]) ++ stages := by
    simp
  rw [split, ← fits, List.take_left']
  · simp
  · rfl

/-- One clock edge of a shift register with a synchronous reset to `zero`
and an enable. A register built without either port has it tied inactive
or active. -/
def shiftEdge (zero : α) (stages : List α) (reset enable : BitVec 1) (input : α) : List α :=
  if reset = 1#1 then List.replicate stages.length zero
  else if enable = 1#1 then shiftStep stages input else stages

@[simp] theorem length_shiftEdge (zero : α) (stages : List α) (reset enable : BitVec 1)
    (input : α) : (shiftEdge zero stages reset enable input).length = stages.length := by
  unfold shiftEdge
  split
  · simp
  · split <;> simp

/-- How a machine is read as a shift register: its stages from the input
end, and what each input of an edge is. -/
structure ShiftRegisterView (State Input Data : Type) where
  stages : State → List Data
  step : State → Input → State
  reset : Input → BitVec 1
  enable : Input → BitVec 1
  data : Input → Data
  zero : Data

/-- The machine is a shift register of `depth` stages: every edge is
`shiftEdge` of its stages. This is the only fact needed of an instance. -/
structure ShiftRegisterView.Refines (view : ShiftRegisterView State Input Data)
    (depth : Nat) : Prop where
  depth : ∀ s, (view.stages s).length = depth
  edge : ∀ s i, view.stages (view.step s i) =
    shiftEdge view.zero (view.stages s) (view.reset i) (view.enable i) (view.data i)

namespace ShiftRegisterView.Refines

variable {view : ShiftRegisterView State Input Data} {depth : Nat}

/-- A reset edge sets every stage to the reset value. -/
theorem resets (h : view.Refines depth) (s : State) (i : Input) (reset : view.reset i = 1#1) :
    view.stages (view.step s i) = List.replicate depth view.zero := by
  rw [h.edge, shiftEdge, ite_eq_left reset, h.depth]

/-- An edge that is neither a reset nor enabled changes no stage. -/
theorem holds (h : view.Refines depth) (s : State) (i : Input)
    (active : view.reset i = 0#1) (disabled : view.enable i = 0#1) :
    view.stages (view.step s i) = view.stages s := by
  rw [h.edge, shiftEdge, ite_eq_right (by rw [active]; decide), ite_eq_right (by rw [disabled]; decide)]

private theorem enabledRun (h : view.Refines depth) (s : State) (inputs : List Input)
    (enabled : ∀ i ∈ inputs, view.reset i = 0#1 ∧ view.enable i = 1#1) :
    view.stages (inputs.foldl view.step s) =
      (inputs.map view.data).foldl shiftStep (view.stages s) := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have ⟨active, enable⟩ := enabled i List.mem_cons_self
    rw [List.foldl_cons, ih _ (fun j present => enabled j (List.mem_cons_of_mem _ present)),
      h.edge, shiftEdge, ite_eq_right (by rw [active]; decide), ite_eq_left enable]
    rfl

/-- The whole state after any run of enabled edges without a reset. -/
theorem run (h : view.Refines depth) (s : State) (inputs : List Input)
    (enabled : ∀ i ∈ inputs, view.reset i = 0#1 ∧ view.enable i = 1#1) :
    view.stages (inputs.foldl view.step s) =
      ((inputs.map view.data).reverse ++ view.stages s).take depth := by
  rw [h.enabledRun s inputs enabled, shiftRun_eq_take, h.depth]

/-- The latency is exactly the depth, for every depth and payload: a value
taken on an enabled edge is at the last stage after `depth` enabled edges
in all, whatever the other inputs are. -/
theorem latency (h : view.Refines depth) (s : State) (first : Input) (later : List Input)
    (enabled : ∀ i ∈ first :: later, view.reset i = 0#1 ∧ view.enable i = 1#1)
    (full : later.length + 1 = depth) :
    (view.stages (later.foldl view.step (view.step s first))).getLast? =
      some (view.data first) := by
  have ⟨active, enable⟩ := enabled first List.mem_cons_self
  rw [h.enabledRun _ later (fun j present => enabled j (List.mem_cons_of_mem _ present)),
    h.edge, shiftEdge, ite_eq_right (by rw [active]; decide), ite_eq_left enable]
  exact shift_latency _ _ _ (by simpa [h.depth] using full)

/-- Edges that are not enabled do not count toward the latency. -/
theorem disabledRun (h : view.Refines depth) (s : State) (inputs : List Input)
    (disabled : ∀ i ∈ inputs, view.reset i = 0#1 ∧ view.enable i = 0#1) :
    view.stages (inputs.foldl view.step s) = view.stages s := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    have ⟨active, off⟩ := disabled i List.mem_cons_self
    rw [List.foldl_cons, ih _ (fun j present => disabled j (List.mem_cons_of_mem _ present)),
      h.holds s i active off]

end ShiftRegisterView.Refines

end RohdHcl.Spec
