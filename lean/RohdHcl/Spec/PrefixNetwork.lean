-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- PrefixNetwork.lean
-- What a prefix network computes, from how its wires are combined.
--
-- 2026 November 29
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

namespace RohdHcl.Spec

/-- How one wire of a prefix network is made: an input, or the operation
applied to two wires, the wire of the lower inputs on the left. -/
inductive PrefixTerm where
  | input (index : Nat)
  | combine (left right : PrefixTerm)
  deriving Repr, DecidableEq

namespace PrefixTerm

/-- The value of a wire for inputs `x` and operation `op`. -/
def eval (op : α → α → α) (x : Nat → α) : PrefixTerm → α
  | input index => x index
  | combine left right => op (left.eval op x) (right.eval op x)

/-- Inputs `first` through `first + more`, combined in order. -/
def ordered (op : α → α → α) (x : Nat → α) (first : Nat) : Nat → α
  | 0 => x first
  | more + 1 => op (ordered op x first more) (x (first + more + 1))

/-- The first and last input of a wire, when every operation in it joins a
run of consecutive inputs to the run that follows it. -/
def span : PrefixTerm → Option (Nat × Nat)
  | input index => some (index, index)
  | combine left right =>
    match left.span, right.span with
    | some (first, middle), some (next, last) =>
      if middle + 1 = next then some (first, last) else none
    | _, _ => none

/-- Two consecutive runs combine to the run of both, for an associative
operation. -/
theorem ordered_append {op : α → α → α}
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (x : Nat → α)
    (first more rest : Nat) :
    op (ordered op x first more) (ordered op x (first + more + 1) rest) =
      ordered op x first (more + rest + 1) := by
  induction rest with
  | zero => rfl
  | succ rest ih =>
    have index : first + more + 1 + rest + 1 = first + (more + rest + 1) + 1 := by omega
    show op _ (op _ (x _)) = op (ordered op x first (more + rest + 1)) (x _)
    rw [← assoc, ih, index]
    rfl

/-- A wire with a span computes the ordered combination of that span. -/
theorem eval_of_span {op : α → α → α}
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (x : Nat → α) :
    ∀ (term : PrefixTerm) (first last : Nat), term.span = some (first, last) →
      first ≤ last ∧ term.eval op x = ordered op x first (last - first) := by
  intro term
  induction term with
  | input index =>
    intro first last h
    simp only [span, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [eval, ordered]
  | combine left right ihLeft ihRight =>
    intro first last h
    simp only [span] at h
    split at h
    · rename_i a middle next b hLeft hRight
      split at h
      · rename_i adjacent
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨leLeft, evalLeft⟩ := ihLeft _ _ hLeft
        obtain ⟨leRight, evalRight⟩ := ihRight _ _ hRight
        refine ⟨by omega, ?_⟩
        have start : next = a + (middle - a) + 1 := by omega
        have length : b - a = (middle - a) + (b - next) + 1 := by omega
        rw [eval, evalLeft, evalRight, length, ← ordered_append assoc, ← start]
      · simp at h
    · simp at h

end PrefixTerm

/-- Whether the outputs of a network, taken in order, span inputs `0`
through `first`, `0` through `first + 1`, and so on. -/
def prefixCertified (first : Nat) : List PrefixTerm → Bool
  | [] => true
  | term :: rest => term.span == some (0, first) && prefixCertified (first + 1) rest

theorem prefixCertified_span :
    ∀ (outputs : List PrefixTerm) (first : Nat), prefixCertified first outputs = true →
      ∀ (i : Nat) (h : i < outputs.length), outputs[i].span = some (0, first + i) := by
  intro outputs
  induction outputs with
  | nil => intro _ _ i h; simp at h
  | cons term rest ih =>
    intro first certified i h
    simp only [prefixCertified, Bool.and_eq_true, beq_iff_eq] at certified
    cases i with
    | zero => simpa using certified.1
    | succ i =>
      have := ih (first + 1) certified.2 i (by simpa using h)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- A certified network computes, at output `i`, inputs `0` through `i`
combined in order: for every associative operation, on values of any type,
and whatever the shape of the network. -/
theorem prefix_of_certified {op : α → α → α}
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (x : Nat → α)
    (outputs : List PrefixTerm) (certified : prefixCertified 0 outputs = true)
    (i : Nat) (h : i < outputs.length) :
    outputs[i].eval op x = PrefixTerm.ordered op x 0 i := by
  have span := prefixCertified_span outputs 0 certified i h
  simpa using (PrefixTerm.eval_of_span assoc x _ _ _ span).2

/-- Whether a group of adjacent bit positions generates a carry, and whether
it propagates one. -/
abbrev CarryGroup := Bool × Bool

/-- A group followed by the group of the next higher positions. -/
def carryCombine (low high : CarryGroup) : CarryGroup :=
  (high.1 || (high.2 && low.1), high.2 && low.2)

theorem carryCombine_assoc (a b c : CarryGroup) :
    carryCombine (carryCombine a b) c = carryCombine a (carryCombine b c) := by
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  obtain ⟨c1, c2⟩ := c
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> rfl

/-- The group of each bit position of `a + b + carryIn`, with the carry in
taken into position zero. -/
def carryGroups (a b : BitVec width) (carryIn : Bool) (index : Nat) : CarryGroup :=
  if index = 0 then
    (Bool.atLeastTwo (a.getLsbD 0) (b.getLsbD 0) carryIn, a.getLsbD 0 || b.getLsbD 0 || carryIn)
  else (a.getLsbD index && b.getLsbD index, a.getLsbD index || b.getLsbD index)

/-- Positions `0` through `index`, combined in order, generate the carry out
of position `index`. -/
theorem ordered_carryGroups (a b : BitVec width) (carryIn : Bool) (index : Nat) :
    (PrefixTerm.ordered carryCombine (carryGroups a b carryIn) 0 index).1 =
      BitVec.carry (index + 1) a b carryIn := by
  induction index with
  | zero => simp [PrefixTerm.ordered, carryGroups, BitVec.carry_succ]
  | succ index ih =>
    rw [BitVec.carry_succ, ← ih]
    simp only [PrefixTerm.ordered, carryCombine, carryGroups, Nat.zero_add]
    generalize (PrefixTerm.ordered carryCombine (carryGroups a b carryIn) 0 index).1 = carry
    cases a.getLsbD (index + 1) <;> cases b.getLsbD (index + 1) <;> cases carry <;>
      simp [Bool.atLeastTwo]

/-- Output `index` of a certified network over the carry groups of
`a + b + carryIn` generates the carry out of position `index`: at every
width and for every certified network. -/
theorem prefixAdder_carry (outputs : List PrefixTerm)
    (certified : prefixCertified 0 outputs = true) (a b : BitVec width) (carryIn : Bool)
    (index : Nat) (h : index < outputs.length) :
    (outputs[index].eval carryCombine (carryGroups a b carryIn)).1 =
      BitVec.carry (index + 1) a b carryIn := by
  rw [prefix_of_certified carryCombine_assoc _ outputs certified index h, ordered_carryGroups]

/-- The sum bit a prefix adder forms above position zero, from its operand
bits and the carry its network generates below, is that of
`a + b + carryIn`. -/
theorem prefixAdder_sum (outputs : List PrefixTerm)
    (certified : prefixCertified 0 outputs = true) (a b : BitVec width) (carryIn : Bool)
    (index : Nat) (h : index < outputs.length) (inWidth : index + 1 < width) :
    ((a.getLsbD (index + 1) ^^ b.getLsbD (index + 1)) ^^
        (outputs[index].eval carryCombine (carryGroups a b carryIn)).1) =
      (a + b + (BitVec.ofBool carryIn).setWidth width).getLsbD (index + 1) := by
  rw [prefixAdder_carry outputs certified a b carryIn index h,
    BitVec.getLsbD_add_add_bool inWidth, Bool.xor_assoc]

/-- The sum bit at position zero needs no network. -/
theorem prefixAdder_sum_zero (a b : BitVec width) (carryIn : Bool) (inWidth : 0 < width) :
    ((a.getLsbD 0 ^^ b.getLsbD 0) ^^ carryIn) =
      (a + b + (BitVec.ofBool carryIn).setWidth width).getLsbD 0 := by
  rw [BitVec.getLsbD_add_add_bool inWidth, Bool.xor_assoc, BitVec.carry_zero]

end RohdHcl.Spec
