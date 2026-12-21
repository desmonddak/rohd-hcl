-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Adders.lean
-- Adders of any width: what each generator builds, and that it adds.
--
-- 2026 November 30
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Spec.Arith
import RohdHcl.Spec.PrefixNetwork

namespace RohdHcl.Spec

open Rohd.Spec

/-! ### One-bit wires and the numbers they stand for -/

/-- The number that a list of one-bit wires stands for, the first of them
the least significant. -/
def bitsValue : List (BitVec 1) → Nat
  | [] => 0
  | bit :: rest => bit.toNat + 2 * bitsValue rest

/-- The wires joined into one signal as hardware joins them, the first of
them the least significant. -/
def concatLE : (bits : List (BitVec 1)) → BitVec bits.length
  | [] => 0#0
  | [bit] => bit
  | bit :: next :: rest => concatLE (next :: rest) ++ bit

theorem toNat_append_low (high : BitVec n) (low : BitVec m) :
    (high ++ low).toNat = low.toNat + 2 ^ m * high.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt low.isLt, Nat.shiftLeft_eq,
    Nat.add_comm, Nat.mul_comm]

theorem toNat_concatLE : ∀ bits : List (BitVec 1), (concatLE bits).toNat = bitsValue bits
  | [] => rfl
  | [bit] => by simp [concatLE, bitsValue]
  | bit :: next :: rest => by
    have shorter := toNat_concatLE (next :: rest)
    rw [concatLE, toNat_append_low, shorter]
    rfl

theorem bitsValue_lt (bits : List (BitVec 1)) : bitsValue bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [bitsValue]
  | cons bit rest ih =>
    have small : bit.toNat < 2 := bit.isLt
    simp only [bitsValue, List.length_cons, Nat.pow_succ]
    omega

theorem bitsValue_append (bits : List (BitVec 1)) (top : BitVec 1) :
    bitsValue (bits ++ [top]) = bitsValue bits + 2 ^ bits.length * top.toNat := by
  induction bits with
  | nil => simp [bitsValue]
  | cons bit rest ih =>
    simp only [List.cons_append, bitsValue, ih, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_right_comm]
    generalize 2 ^ rest.length * top.toNat = high
    omega

theorem toNat_bit (bit : BitVec 1) : bit.toNat = (bit.getLsbD 0).toNat := by
  rcases bit.eq_zero_or_eq_one with rfl | rfl <;> rfl

theorem toNat_bitAt (x : BitVec w) (index : Nat) :
    (BitVec.extractLsb' index 1 x).toNat = x.toNat / 2 ^ index % 2 := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

private theorem testBit_zero_toNat (n : Nat) : (n.testBit 0).toNat = n % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one n with even | odd <;> simp [*]

/-- Wires that are the bits of a number stand for it, as far as they go. -/
theorem bitsValue_of_testBit : ∀ (bits : List (BitVec 1)) (n : Nat),
    (∀ i (h : i < bits.length), bits[i].getLsbD 0 = n.testBit i) →
      bitsValue bits = n % 2 ^ bits.length
  | [], n, _ => by simp [bitsValue, Nat.mod_one]
  | bit :: rest, n, each => by
    have first := each 0 (by simp)
    have others := bitsValue_of_testBit rest (n / 2) (by
      intro i h
      have := each (i + 1) (by simpa using h)
      simpa [Nat.testBit_succ] using this)
    have double : 2 ^ (rest.length + 1) = 2 * 2 ^ rest.length := by
      rw [Nat.pow_succ, Nat.mul_comm]
    simp only [List.getElem_cons_zero] at first
    rw [bitsValue, others, toNat_bit, first, testBit_zero_toNat, List.length_cons, double,
      Nat.mod_mul]

/-- Sum bits formed from the carries of `a + b + carryIn`, with the last
carry above them, stand for that sum. This is what every adder below comes
to, at any width. -/
theorem bitsValue_carrySum (a b : BitVec w) (carryIn : Bool) (bits : List (BitVec 1))
    (top : BitVec 1) (size : bits.length = w)
    (each : ∀ i (h : i < bits.length), bits[i].getLsbD 0 =
      (a.getLsbD i ^^ (b.getLsbD i ^^ BitVec.carry i a b carryIn)))
    (last : top.getLsbD 0 = BitVec.carry w a b carryIn) :
    bitsValue (bits ++ [top]) = a.toNat + b.toNat + carryIn.toNat := by
  have low := bitsValue_of_testBit bits (a + b + (BitVec.ofBool carryIn).setWidth w).toNat (by
    intro i h
    rw [each i h, ← BitVec.getLsbD_add_add_bool (by omega)]
    rfl)
  have fitsA := a.isLt
  have fitsB := b.isLt
  have carry : carryIn.toNat ≤ 1 := by cases carryIn <;> decide
  rw [bitsValue_append, low, size, toNat_bit top, last]
  simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofBool, BitVec.carry,
    Nat.mod_mod, Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_eq_of_lt fitsA,
    Nat.mod_eq_of_lt fitsB]
  generalize 2 ^ w = modulus at *
  by_cases over : a.toNat + b.toNat + carryIn.toNat ≥ modulus
  · have wraps : (a.toNat + b.toNat + carryIn.toNat) % modulus =
        a.toNat + b.toNat + carryIn.toNat - modulus := by
      rw [Nat.mod_eq_sub_mod over, Nat.mod_eq_of_lt (by omega)]
    simp [over, wraps]
  · simp [over, Nat.mod_eq_of_lt (Nat.lt_of_not_ge over)]

/-- A signal one bit wider than the operands that stands for their sum is
the wide sum. -/
theorem eq_addWideCarry_of_toNat (a b : BitVec w) (carryIn : BitVec 1) (sum : BitVec (w + 1))
    (value : sum.toNat = a.toNat + b.toNat + carryIn.toNat) : sum = addWideCarry a b carryIn := by
  apply BitVec.eq_of_toNat_eq
  have fitsA := a.isLt
  have fitsB := b.isLt
  have fitsC : carryIn.toNat < 2 := carryIn.isLt
  have double : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  rw [value]
  simp only [addWideCarry, BitVec.toNat_add, BitVec.toNat_setWidth, Nat.add_mod_mod,
    Nat.mod_add_mod, double]
  generalize 2 ^ w = modulus at *
  rw [Nat.mod_eq_of_lt (by omega)]

theorem eq_addWide_of_toNat (a b : BitVec w) (sum : BitVec (w + 1))
    (value : sum.toNat = a.toNat + b.toNat + (0#1).toNat) : sum = addWide a b :=
  (eq_addWideCarry_of_toNat a b 0#1 sum value).trans (addWideCarry_zero a b)

/-- The low wire of two joined. -/
theorem extract_low_pair (high low : BitVec 1) : BitVec.extractLsb' 0 1 (high ++ low) = low := by
  rcases high.eq_zero_or_eq_one with rfl | rfl <;> rcases low.eq_zero_or_eq_one with rfl | rfl <;>
    rfl

/-- The high wire of two joined. -/
theorem extract_high_pair (high low : BitVec 1) :
    BitVec.extractLsb' 1 1 (high ++ low) = high := by
  rcases high.eq_zero_or_eq_one with rfl | rfl <;> rcases low.eq_zero_or_eq_one with rfl | rfl <;>
    rfl

/-! ### The native adder -/

theorem toNat_zero_append (x : BitVec n) : (0#k ++ x).toNat = x.toNat := by
  rw [toNat_append_low]
  simp

/-- Three signals of one more bit than the operands they stand for add
without loss. -/
theorem toNat_add_extended {n w : Nat} (x y z : BitVec n) (a b : BitVec w) (carryIn : BitVec 1)
    (isA : x.toNat = a.toNat) (isB : y.toNat = b.toNat) (isCarry : z.toNat = carryIn.toNat)
    (wide : n = w + 1) : (x + y + z).toNat = a.toNat + b.toNat + carryIn.toNat := by
  subst wide
  have fitsA := a.isLt
  have fitsB := b.isLt
  have fitsC : carryIn.toNat < 2 := carryIn.isLt
  have double : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ, Nat.mul_comm]
  simp only [BitVec.toNat_add, isA, isB, isCarry, Nat.mod_add_mod, double]
  generalize 2 ^ w = modulus at *
  exact Nat.mod_eq_of_lt (by omega)

theorem toNat_add_extended_pair {n w : Nat} (x y : BitVec n) (a b : BitVec w)
    (isA : x.toNat = a.toNat) (isB : y.toNat = b.toNat) (wide : n = w + 1) :
    (x + y).toNat = a.toNat + b.toNat + (0#1).toNat := by
  have sum := toNat_add_extended x y 0#n a b 0#1 isA isB (by simp) wide
  simpa using sum

/-! ### The ripple-carry adder -/

/-- What `RippleCarryAdder` builds from bit `index` on, for `count` more
bits: a cell for each bit, taking its carry from the one before, then the
last carry. A cell gives its carry above its sum bit. -/
def rippleFrom (cell : BitVec 1 → BitVec 1 → BitVec 1 → BitVec 2) (a b : BitVec w) :
    (index count : Nat) → BitVec 1 → List (BitVec 1)
  | _, 0, carry => [carry]
  | index, count + 1, carry =>
    BitVec.extractLsb' 0 1
        (cell (BitVec.extractLsb' index 1 a) (BitVec.extractLsb' index 1 b) carry) ::
      rippleFrom cell a b (index + 1) count
        (BitVec.extractLsb' 1 1
          (cell (BitVec.extractLsb' index 1 a) (BitVec.extractLsb' index 1 b) carry))

private theorem toNat_halves (out : BitVec 2) :
    (BitVec.extractLsb' 0 1 out).toNat + 2 * (BitVec.extractLsb' 1 1 out).toNat = out.toNat := by
  have small : out.toNat < 4 := out.isLt
  rw [toNat_bitAt, toNat_bitAt]
  omega

/-- With cells that add their three bits, the wires stand for the sum of
the operands from `index` on and the carry given, at any width. -/
theorem ripple_value (cell : BitVec 1 → BitVec 1 → BitVec 1 → BitVec 2)
    (adds : ∀ x y carry, (cell x y carry).toNat = x.toNat + y.toNat + carry.toNat)
    (a b : BitVec w) : ∀ (count index : Nat) (carry : BitVec 1),
      bitsValue (rippleFrom cell a b index count carry) =
        a.toNat / 2 ^ index % 2 ^ count + b.toNat / 2 ^ index % 2 ^ count + carry.toNat
  | 0, index, carry => by simp [rippleFrom, bitsValue, Nat.mod_one]
  | count + 1, index, carry => by
    have rest := ripple_value cell adds a b count (index + 1)
      (BitVec.extractLsb' 1 1
        (cell (BitVec.extractLsb' index 1 a) (BitVec.extractLsb' index 1 b) carry))
    have out := toNat_halves
      (cell (BitVec.extractLsb' index 1 a) (BitVec.extractLsb' index 1 b) carry)
    rw [adds, toNat_bitAt a index, toNat_bitAt b index] at out
    have double : 2 ^ (count + 1) = 2 * 2 ^ count := by rw [Nat.pow_succ, Nat.mul_comm]
    have next (x : Nat) : x / 2 ^ (index + 1) = x / 2 ^ index / 2 := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ]
    rw [rippleFrom, bitsValue, rest, double, Nat.mod_mul, Nat.mod_mul, next, next]
    omega

/-- A ripple-carry adder of any width stands for the sum of its operands
and its carry in. -/
theorem ripple_toNat (cell : BitVec 1 → BitVec 1 → BitVec 1 → BitVec 2)
    (adds : ∀ x y carry, (cell x y carry).toNat = x.toNat + y.toNat + carry.toNat)
    (a b : BitVec w) (carryIn : BitVec 1) :
    (concatLE (rippleFrom cell a b 0 w carryIn)).toNat =
      a.toNat + b.toNat + carryIn.toNat := by
  rw [toNat_concatLE, ripple_value cell adds a b w 0 carryIn]
  simp [Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt]

/-! ### Parallel prefix adders -/

/-- The generate and propagate wires of a group of bit positions. -/
abbrev GroupWires := BitVec 1 × BitVec 1

/-- A group followed by the group of the next higher positions, as
`ParallelPrefixAdder` combines them. -/
def groupCombine (low high : GroupWires) : GroupWires :=
  (high.1 ||| (high.2 &&& low.1), high.2 &&& low.2)

/-- The group `ParallelPrefixAdder` forms for each bit position. A carry
in, if the adder has one, is taken into position zero. -/
def adderGroup (a b : BitVec w) (carryIn : Option (BitVec 1)) (index : Nat) : GroupWires :=
  match carryIn with
  | some carry =>
    if index = 0 then
      (((BitVec.extractLsb' 0 1 a &&& BitVec.extractLsb' 0 1 b) |||
          (BitVec.extractLsb' 0 1 a &&& carry)) ||| (BitVec.extractLsb' 0 1 b &&& carry),
        (BitVec.extractLsb' 0 1 a ||| BitVec.extractLsb' 0 1 b) ||| carry)
    else
      (BitVec.extractLsb' index 1 a &&& BitVec.extractLsb' index 1 b,
        BitVec.extractLsb' index 1 a ||| BitVec.extractLsb' index 1 b)
  | none =>
    (BitVec.extractLsb' index 1 a &&& BitVec.extractLsb' index 1 b,
      BitVec.extractLsb' index 1 a ||| BitVec.extractLsb' index 1 b)

/-- The carry into position `index`: the carry in, if there is one, or
what the network's output for the positions below generates. -/
def prefixCarry (wires : List PrefixTerm) (a b : BitVec w) (carryIn : Option (BitVec 1)) :
    Nat → Option (BitVec 1)
  | 0 => carryIn
  | below + 1 =>
    some ((wires.getD below (.input 0)).eval groupCombine (adderGroup a b carryIn)).1

/-- A sum bit: the two operand bits and the carry into them, if any. -/
def sumBit (bit : BitVec 1) : Option (BitVec 1) → BitVec 1
  | some carry => bit ^^^ carry
  | none => bit

/-- The sum bits from position `index` on, for `count` positions. -/
def prefixSumBits (wires : List PrefixTerm) (a b : BitVec w) (carryIn : Option (BitVec 1)) :
    (index count : Nat) → List (BitVec 1)
  | _, 0 => []
  | index, count + 1 =>
    sumBit (BitVec.extractLsb' index 1 a ^^^ BitVec.extractLsb' index 1 b)
        (prefixCarry wires a b carryIn index) ::
      prefixSumBits wires a b carryIn (index + 1) count

/-- What `ParallelPrefixAdder` builds around the network recorded as
`wires`: the carry out above the sum bits. -/
def prefixAdderSum (wires : List PrefixTerm) (a b : BitVec w) (carryIn : Option (BitVec 1))
    (width : Nat) : BitVec (1 + (prefixSumBits wires a b carryIn 0 width).length) :=
  (prefixCarry wires a b carryIn width).getD 0#1 ++
    concatLE (prefixSumBits wires a b carryIn 0 width)

/-- The carry in as a wire: zero for an adder without one. -/
abbrev carryInWire (carryIn : Option (BitVec 1)) : BitVec 1 := carryIn.getD 0#1

/-- The wires of a group as what they mean. -/
def groupOf (group : GroupWires) : CarryGroup := (group.1.getLsbD 0, group.2.getLsbD 0)

private theorem bit_cases (P : BitVec 1 → Prop) (zero : P 0#1) (one : P 1#1) (x : BitVec 1) :
    P x := by
  rcases x.eq_zero_or_eq_one with rfl | rfl <;> assumption

theorem groupOf_combine (low high : GroupWires) :
    groupOf (groupCombine low high) = carryCombine (groupOf low) (groupOf high) := by
  obtain ⟨lowG, lowP⟩ := low
  obtain ⟨highG, highP⟩ := high
  revert lowG lowP highG highP
  refine bit_cases _ ?_ ?_ <;> refine bit_cases _ ?_ ?_ <;> refine bit_cases _ ?_ ?_ <;>
    refine bit_cases _ ?_ ?_ <;> rfl

theorem groupOf_eval (x : Nat → GroupWires) : ∀ term : PrefixTerm,
    groupOf (term.eval groupCombine x) = term.eval carryCombine (fun index => groupOf (x index))
  | .input _ => rfl
  | .combine left right => by
    rw [PrefixTerm.eval, groupOf_combine, groupOf_eval x left, groupOf_eval x right]
    rfl

theorem groupOf_adderGroup (a b : BitVec w) (carryIn : Option (BitVec 1)) (index : Nat) :
    groupOf (adderGroup a b carryIn index) =
      carryGroups a b ((carryInWire carryIn).getLsbD 0) index := by
  unfold adderGroup carryGroups groupOf
  cases carryIn with
  | none => by_cases first : index = 0 <;> simp [first, Bool.atLeastTwo]
  | some carry => by_cases first : index = 0 <;> simp [first, Bool.atLeastTwo]

/-- The carry wire into each position is the carry of the addition there,
for any certified network. -/
theorem prefixCarry_eq (wires : List PrefixTerm) (certified : prefixCertified 0 wires = true)
    (a b : BitVec w) (carryIn : Option (BitVec 1)) (index : Nat)
    (within : index ≤ wires.length) :
    ((prefixCarry wires a b carryIn index).getD 0#1).getLsbD 0 =
      BitVec.carry index a b ((carryInWire carryIn).getLsbD 0) := by
  cases index with
  | zero => simp [prefixCarry]
  | succ below =>
    have present : below < wires.length := within
    have found : wires.getD below (.input 0) = wires[below] := by simp [List.getD, present]
    have group := groupOf_eval (adderGroup a b carryIn) wires[below]
    have first : ((wires[below].eval groupCombine (adderGroup a b carryIn)).1).getLsbD 0 =
        (wires[below].eval carryCombine
          (fun index => groupOf (adderGroup a b carryIn index))).1 := congrArg Prod.fst group
    rw [prefixCarry, found, Option.getD_some, first, funext (groupOf_adderGroup a b carryIn)]
    exact prefixAdder_carry wires certified a b _ below present

theorem getLsbD_sumBit (bit : BitVec 1) (carry : Option (BitVec 1)) :
    (sumBit bit carry).getLsbD 0 = (bit.getLsbD 0 ^^ (carry.getD 0#1).getLsbD 0) := by
  cases carry <;> simp [sumBit]

private theorem length_prefixSumBits (wires : List PrefixTerm) (a b : BitVec w)
    (carryIn : Option (BitVec 1)) : ∀ count index : Nat,
      (prefixSumBits wires a b carryIn index count).length = count
  | 0, _ => rfl
  | count + 1, index => by simp [prefixSumBits, length_prefixSumBits wires a b carryIn count]

private theorem getElem_prefixSumBits (wires : List PrefixTerm) (a b : BitVec w)
    (carryIn : Option (BitVec 1)) : ∀ (count index i : Nat)
      (h : i < (prefixSumBits wires a b carryIn index count).length),
      (prefixSumBits wires a b carryIn index count)[i] =
        sumBit (BitVec.extractLsb' (index + i) 1 a ^^^ BitVec.extractLsb' (index + i) 1 b)
          (prefixCarry wires a b carryIn (index + i))
  | 0, _, _, h => by simp [prefixSumBits] at h
  | count + 1, index, 0, _ => by simp [prefixSumBits]
  | count + 1, index, i + 1, h => by
    have rest := getElem_prefixSumBits wires a b carryIn count (index + 1) i
      (by simpa [prefixSumBits] using h)
    simp only [prefixSumBits, List.getElem_cons_succ, rest]
    rw [show index + 1 + i = index + (i + 1) by omega]

/-- A parallel prefix adder around any certified network of its width
stands for the sum of its operands and its carry in, at any width. -/
theorem prefixAdder_toNat (wires : List PrefixTerm)
    (certified : prefixCertified 0 wires = true) (a b : BitVec w)
    (carryIn : Option (BitVec 1)) (size : wires.length = w) :
    (prefixAdderSum wires a b carryIn w).toNat =
      a.toNat + b.toNat + (carryInWire carryIn).toNat := by
  have count := length_prefixSumBits wires a b carryIn w 0
  rw [prefixAdderSum, toNat_append_low, toNat_concatLE, toNat_bit (carryInWire carryIn),
    ← bitsValue_carrySum a b ((carryInWire carryIn).getLsbD 0)
      (prefixSumBits wires a b carryIn 0 w) ((prefixCarry wires a b carryIn w).getD 0#1) count
      ?each (prefixCarry_eq wires certified a b carryIn w (by omega)),
    bitsValue_append]
  case each =>
    intro i h
    have within : i < w := by simpa [count] using h
    rw [getElem_prefixSumBits wires a b carryIn w 0 i h, getLsbD_sumBit]
    simp only [Nat.zero_add, BitVec.getLsbD_xor, BitVec.getLsbD_extractLsb',
      prefixCarry_eq wires certified a b carryIn i (by omega)]
    simp

/-- Gates with a constant zero, which an adder without a carry in has at
position zero, in whichever order they were built. -/
theorem zero_or_bit (x : BitVec 1) : 0#1 ||| x = x := BitVec.zero_or
theorem or_zero_bit (x : BitVec 1) : x ||| 0#1 = x := BitVec.or_zero
theorem xor_zero_bit (x : BitVec 1) : x ^^^ 0#1 = x := BitVec.xor_zero
theorem zero_xor_bit (x : BitVec 1) : 0#1 ^^^ x = x := BitVec.zero_xor

end RohdHcl.Spec
