-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Booth.lean
-- Rows of Booth digits of a multiplier add up to the product.
--
-- 2026 November 29
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

namespace RohdHcl.Spec

/-- `a` at the weight of bit `index` of `y`, if that bit is set. -/
def mulTerm (a y : BitVec w) (index : Nat) : BitVec w :=
  if y.getLsbD index then a <<< index else 0

/-- `a` times bits `first` to `first + count - 1` of `y`, each at its
weight. -/
def mulTerms (a y : BitVec w) (first : Nat) : Nat → BitVec w
  | 0 => 0
  | count + 1 => mulTerms a y first count + mulTerm a y (first + count)

/-- `a` times Booth digit `row` of `y` in radix `2 ^ (most + 1)`, at the
weight of that digit. The digit counts the bit below its `most + 1` bits
once, each of its bits but the highest at its weight, and its highest bit
as negative. -/
def boothRow (most : Nat) (a y : BitVec w) (row : Nat) : BitVec w :=
  (if row = 0 then 0
    else if y.getLsbD (row * (most + 1) - 1) then a <<< (row * (most + 1)) else 0) +
      mulTerms a y (row * (most + 1)) most - mulTerm a y (row * (most + 1) + most)

/-- The first `rows` Booth rows added up. -/
def boothRows (most : Nat) (a y : BitVec w) : Nat → BitVec w
  | 0 => 0#w
  | rows + 1 => boothRows most a y rows + boothRow most a y rows

theorem shiftLeft_succ (a : BitVec w) (k : Nat) : a <<< (k + 1) = a <<< k + a <<< k := by
  rw [BitVec.shiftLeft_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, Nat.shiftLeft_eq, Nat.pow_one]
  congr 1
  omega

theorem mulTerms_append (a y : BitVec w) (first count more : Nat) :
    mulTerms a y first (count + more) =
      mulTerms a y first count + mulTerms a y (first + count) more := by
  induction more with
  | zero => simp [mulTerms]
  | succ more ih =>
    rw [← Nat.add_assoc, mulTerms, mulTerms, ih, Nat.add_assoc first count more]
    grind

/-- A bit counted at twice its weight, less itself, is itself. -/
theorem mulTerm_double (a y : BitVec w) (index : Nat) :
    (if y.getLsbD index then a <<< (index + 1) else 0) - mulTerm a y index =
      mulTerm a y index := by
  unfold mulTerm
  split
  · rw [shiftLeft_succ]; grind
  · grind

/-- Booth rows add up to the bits below the highest of the last digit,
less that highest bit. -/
theorem boothRows_eq (most : Nat) (a y : BitVec w) (rows : Nat) :
    boothRows most a y (rows + 1) =
      mulTerms a y 0 (rows * (most + 1) + most) - mulTerm a y (rows * (most + 1) + most) := by
  induction rows with
  | zero => simp [boothRows, boothRow]
  | succ rows ih =>
    rw [boothRows, ih, boothRow]
    have next : (rows + 1) * (most + 1) = rows * (most + 1) + most + 1 := by
      rw [Nat.add_mul]; omega
    have double := mulTerm_double a y (rows * (most + 1) + most)
    have split := mulTerms_append a y 0 (rows * (most + 1) + most + 1) most
    simp only [Nat.zero_add] at split
    rw [mulTerms] at split
    simp only [Nat.zero_add] at split
    simp only [next, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false, split]
    grind

/-- The bits of `y` below `count` times `a` are `a` times `y` cut to
`count` bits. -/
theorem mulTerms_eq_mul (a y : BitVec w) (count : Nat) :
    mulTerms a y 0 count = a * (y.setWidth count).setWidth w := by
  cases count with
  | zero => simp [mulTerms, BitVec.of_length_zero (x := y.setWidth 0)]
  | succ count =>
    rw [← BitVec.mulRec_eq_mul_signExtend_setWidth]
    induction count with
    | zero => simp [mulTerms, mulTerm, BitVec.mulRec_zero_eq]
    | succ count ih =>
      rw [mulTerms, ih, BitVec.mulRec_succ_eq]
      simp [mulTerm]

/-- Bits that all equal bit `index`, from that bit up, add with one more
copy of it to the bit after them. -/
theorem mulTerms_sign (a y : BitVec w) (index : Nat) :
    ∀ count, (∀ bit, index ≤ bit → bit < index + count → y.getLsbD bit = y.getLsbD index) →
      mulTerms a y index count + mulTerm a y index =
        if y.getLsbD index then a <<< (index + count) else 0 := by
  intro count
  induction count with
  | zero => intro _; simp [mulTerms, mulTerm]
  | succ count ih =>
    intro same
    have earlier := ih fun bit low high => same bit low (by omega)
    have here := same (index + count) (by omega) (by omega)
    rw [mulTerms]
    unfold mulTerm at earlier ⊢
    rw [here]
    split
    · rename_i set
      simp only [set, ite_true] at earlier
      rw [← Nat.add_assoc, shiftLeft_succ]
      grind
    · rename_i clear
      simp only [clear] at earlier
      grind

/-- Where `y` is a signed number of `index + 1` bits, its bits below
`index` less bit `index`, each times `a`, are `a` times `y`. -/
theorem mulTerms_signed (a y : BitVec w) (index : Nat)
    (signed : y = (y.setWidth (index + 1)).signExtend w) :
    mulTerms a y 0 index - mulTerm a y index = a * y := by
  by_cases wide : w ≤ index
  · have none : mulTerm a y index = 0 := by
      simp [mulTerm, BitVec.shiftLeft_eq_zero wide]
    rw [none, mulTerms_eq_mul, BitVec.setWidth_setWidth_of_le y wide]
    simp
  · have all : a * y = mulTerms a y 0 w := by
      rw [mulTerms_eq_mul]; simp
    have parts := mulTerms_append a y 0 index (w - index)
    have whole : index + (w - index) = w := by omega
    rw [whole, Nat.zero_add] at parts
    have above := mulTerms_sign a y index (w - index) (by
      intro bit low high
      rw [signed]
      simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth, BitVec.msb_eq_getLsbD_last,
        Nat.add_sub_cancel]
      have h1 : bit < w := by omega
      have h2 : index < w := by omega
      have h3 : ¬ bit < index + 1 ∨ bit = index := by omega
      rcases h3 with h3 | h3
      · simp [h1, h2, h3]
      · simp [h3])
    rw [whole, BitVec.shiftLeft_eq_zero (Nat.le_refl w)] at above
    have zero : (if y.getLsbD index = true then 0#w else 0) = 0 := by split <;> rfl
    rw [zero] at above
    rw [all, parts]
    grind

/-- Booth rows of a signed number of as many bits as its digits hold add
up to the product: in every radix, at every width, for every number of
rows. -/
theorem boothRows_eq_mul (most : Nat) (a y : BitVec w) (rows : Nat)
    (signed : y = (y.setWidth (rows * (most + 1) + most + 1)).signExtend w) :
    boothRows most a y (rows + 1) = a * y := by
  rw [boothRows_eq, mulTerms_signed a y _ signed]

end RohdHcl.Spec
