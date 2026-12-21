-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- ProductRows.lean
-- Rows of partial products whose bits, as polynomials in the bits of the
-- operands, add up to the product.
--
-- 2026 November 30
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import RohdHcl.Spec.BitPolynomial
import RohdHcl.Spec.CompressionTree

namespace RohdHcl.Spec

/-- A number read as signed or not. -/
def readAs (signed : Bool) {n : Nat} (x : BitVec n) : Int :=
  bif signed then x.toInt else x.toNat

/-- A number widened as signed or not. -/
def widenAs (signed : Bool) (width : Nat) {n : Nat} (x : BitVec n) : BitVec width :=
  bif signed then x.signExtend width else x.setWidth width

namespace BitPoly

/-- The polynomial of the unsigned number whose bit `i` is numbered bit
`first + i`. -/
def unsignedNumber (first : Nat) : Nat → BitPoly
  | 0 => []
  | width + 1 => (2 ^ (first + width), 2 ^ width) :: unsignedNumber first width

/-- The polynomial of the number whose bit `i` is numbered bit `first + i`,
whose last bit counts as negative if it is signed. -/
def number (signed : Bool) (first : Nat) : Nat → BitPoly
  | 0 => []
  | width + 1 =>
    (2 ^ (first + width), bif signed then -2 ^ width else 2 ^ width) ::
      unsignedNumber first width

/-- The polynomial that is zero where the number of `columns` bits at
`first` is `multiple` times the number of `width` bits at zero. -/
def multipleOf (signed : Bool) (multiple first columns width : Nat) : BitPoly :=
  number signed first columns ++ scale (-(multiple : Int)) (number signed 0 width)

theorem eval_unsignedNumber (values : Nat → Bool) (count first : Nat) {n : Nat} (x : BitVec n) :
    ∀ (width : Nat), first + width ≤ count →
      (∀ i, i < width → values (first + i) = x.getLsbD i) →
        eval values count (unsignedNumber first width) = ((x.toNat % 2 ^ width : Nat) : Int) := by
  intro width
  induction width with
  | zero => intro _ _; simp [unsignedNumber, eval, Nat.mod_one]
  | succ width ih =>
    intro inside is
    have rest := ih (by omega) fun i below => is i (by omega)
    have bit := is width (by omega)
    rw [← BitVec.testBit_toNat] at bit
    have split := @Nat.mod_pow_succ x.toNat 2 width
    have asNat := Nat.toNat_testBit x.toNat width
    simp only [unsignedNumber, eval, productHolds_atom values count (first + width) (by omega),
      rest, bit]
    rw [split, ← asNat]
    cases x.toNat.testBit width <;> simp <;> omega

theorem eval_number (values : Nat → Bool) (count first : Nat) (signed : Bool) {n : Nat}
    (x : BitVec n) (inside : first + n ≤ count)
    (is : ∀ i, i < n → values (first + i) = x.getLsbD i) :
    eval values count (number signed first n) = readAs signed x := by
  cases n with
  | zero =>
    have none : x = 0#0 := Subsingleton.elim _ _
    subst none
    cases signed <;> simp [number, eval, readAs, BitVec.toInt]
  | succ width =>
    have rest := eval_unsignedNumber values count first x width (by omega)
      fun i below => is i (by omega)
    have bit := is width (by omega)
    have last : x.msb = x.getLsbD width := by
      rw [BitVec.msb_eq_getLsbD_last]; rfl
    rw [← last] at bit
    have asNat : x.toNat % 2 ^ (width + 1) = x.toNat := Nat.mod_eq_of_lt x.isLt
    have split := @Nat.mod_pow_succ x.toNat 2 width
    have top : x.toNat / 2 ^ width % 2 = x.msb.toNat := by
      rw [last, ← BitVec.testBit_toNat, Nat.toNat_testBit]
    rw [asNat, top] at split
    have signedValue := BitVec.toInt_eq_msb_cond x
    have power : (2 : Int) ^ width = ((2 ^ width : Nat) : Int) := by simp
    have double : 2 ^ (width + 1) = 2 * 2 ^ width := by rw [Nat.pow_succ]; omega
    rw [double] at signedValue
    simp only [number, eval, productHolds_atom values count (first + width) (by omega), rest,
      bit, readAs, power]
    generalize 2 ^ width = place at *
    generalize x.toNat % place = low at *
    cases signed <;> cases msb : x.msb <;> simp [msb] at split signedValue ⊢ <;> omega

end BitPoly

/-- A number widened is, modulo two to the width it is widened to, what it
reads as. -/
theorem widenAs_emod (signed : Bool) (width : Nat) {n : Nat} (x : BitVec n) (fits : n ≤ width) :
    ((widenAs signed width x).toNat : Int) % 2 ^ width = readAs signed x % 2 ^ width := by
  cases signed
  · simp only [widenAs, readAs, Bool.cond_false, BitVec.toNat_setWidth]
    have same : x.toNat % 2 ^ width = x.toNat :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) fits))
    rw [same]
  · simp only [widenAs, readAs, Bool.cond_true]
    rw [← BitVec.toInt_signExtend_of_le fits (x := x),
      BitVec.toInt_eq_toNat_bmod (BitVec.signExtend width x)]
    have := @Int.bmod_emod ((BitVec.signExtend width x).toNat : Int) (2 ^ width)
    push_cast at this
    exact this.symm

/-- Where one number widened is a multiple of another widened, the
polynomial of the first less the multiple of the second is a multiple of
two to the width they are widened to. -/
theorem BitPoly.dvd_eval_multipleOf (values : Nat → Bool) (count : Nat) (signed : Bool)
    (multiple first width : Nat) {n columns : Nat} (a : BitVec n) (m : BitVec columns)
    (insideA : n ≤ count) (insideM : first + columns ≤ count)
    (isA : ∀ i, i < n → values i = a.getLsbD i)
    (isM : ∀ i, i < columns → values (first + i) = m.getLsbD i)
    (fitsA : n ≤ width) (fitsM : columns ≤ width)
    (is : widenAs signed width m = BitVec.ofNat width multiple * widenAs signed width a) :
    (2 ^ width : Int) ∣ eval values count (multipleOf signed multiple first columns n) := by
  have valueM := eval_number values count first signed m insideM isM
  have valueA := eval_number values count 0 signed a (by omega)
    fun i below => by rw [Nat.zero_add]; exact isA i below
  simp only [multipleOf, eval_append, eval_scale, valueM, valueA]
  have left := widenAs_emod signed width m fitsM
  have right := widenAs_emod signed width a fitsA
  have both := congrArg (fun x : BitVec width => ((x.toNat : Nat) : Int) % 2 ^ width) is
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat] at both
  rw [left] at both
  apply Int.dvd_of_emod_eq_zero
  have step : (readAs signed m + -(multiple : Int) * readAs signed a) =
      readAs signed m - (multiple : Int) * readAs signed a := by
    rw [Int.neg_mul]; omega
  rw [step]
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mp
  rw [both]
  push_cast
  rw [Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.mul_emod, Int.emod_emod_of_dvd _ (Int.dvd_refl _),
    right, ← Int.mul_emod]

/-- The bits of a certified record whose total is the product of two
numbers add up to the product of what those numbers read as, wherever each
given polynomial is a multiple of two to the width: for operands of any
widths and any gates. -/
theorem BitSumRecord.rows_are_product (record : BitSumRecord)
    (certified : record.certified = true) (signedA signedB : Bool) {n w : Nat}
    (a : BitVec n) (b : BitVec w)
    (total : record.total =
      BitPoly.times (BitPoly.number signedA 0 n) (BitPoly.number signedB n w))
    (inside : n + w ≤ record.count) (values : Nat → Bool)
    (isA : ∀ i, i < n → values i = a.getLsbD i)
    (isB : ∀ i, i < w → values (n + i) = b.getLsbD i)
    (holds : ∀ pair ∈ record.given,
      (2 ^ record.width : Int) ∣ BitPoly.eval values record.count pair.2) :
    weightedBits values record.bits % 2 ^ record.width =
      (readAs signedA a * readAs signedB b) % 2 ^ record.width := by
  rw [record.adds_up_given certified values holds, total, BitPoly.eval_times,
    BitPoly.eval_number values record.count 0 signedA a (by omega)
      (fun i below => by rw [Nat.zero_add]; exact isA i below),
    BitPoly.eval_number values record.count n signedB b inside isB]

/-- A compression record's input bits, where they are the bits of a
certified polynomial record of two operands, add up to their product in
its two output rows. This composes the all-width partial-product and tree
theorems; only `inputIsRecord` connects the recorded rows to the
compressor's input bits. -/
theorem CompressionRecord.output_adds_BitSumProduct
    (tree : CompressionRecord) (treeCertified : tree.certified = true)
    (inputs : List Bool) (inputSized : inputs.length = tree.columns.length)
    (partialRecord : BitSumRecord)
    (partialCertified : partialRecord.certified = true)
    (signedA signedB : Bool) {n w : Nat} (a : BitVec n) (b : BitVec w)
    (partialTotal : partialRecord.total =
      BitPoly.times (BitPoly.number signedA 0 n) (BitPoly.number signedB n w))
    (partialSized : n + w ≤ partialRecord.count) (values : Nat → Bool)
    (isA : ∀ i, i < n → values i = a.getLsbD i)
    (isB : ∀ i, i < w → values (n + i) = b.getLsbD i)
    (partialHolds : ∀ pair ∈ partialRecord.given,
      (2 ^ partialRecord.width : Int) ∣
        BitPoly.eval values partialRecord.count pair.2)
    (width : tree.width = partialRecord.width)
    (inputIsRecord :
      ((weighted inputs (inputWires 0 tree.columns) : Nat) : Int) %
          2 ^ partialRecord.width =
        weightedBits values partialRecord.bits % 2 ^ partialRecord.width)
    (first second : List (Option Nat)) (rows : tree.rows = [first, second]) :
    ((outputRowValue (compressed inputs tree.steps) 0 first +
      outputRowValue (compressed inputs tree.steps) 0 second : Nat) : Int) %
        2 ^ partialRecord.width =
      (readAs signedA a * readAs signedB b) % 2 ^ partialRecord.width := by
  have product := partialRecord.rows_are_product partialCertified signedA signedB a b
    partialTotal partialSized values isA isB partialHolds
  have treeProduct := tree.keeps_two_rows treeCertified inputs inputSized first second rows
  have treeProductInt :
      ((outputRowValue (compressed inputs tree.steps) 0 first +
        outputRowValue (compressed inputs tree.steps) 0 second : Nat) : Int) %
          2 ^ tree.width =
        ((weighted inputs (inputWires 0 tree.columns) : Nat) : Int) % 2 ^ tree.width := by
    exact_mod_cast treeProduct
  rw [width] at treeProductInt
  exact treeProductInt.trans (inputIsRecord.trans product)

/-- Two to a power as a number of any width. -/
theorem twoPow_ofNat (w k : Nat) : BitVec.twoPow w k = BitVec.ofNat w (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow]

/-- How three times a number is made from it, at any width. -/
theorem timesThree (w : Nat) (x : BitVec w) : (x <<< 2) - x = BitVec.ofNat w 3 * x := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow, twoPow_ofNat]
  grind

/-- How five times a number is made from it, at any width. -/
theorem timesFive (w : Nat) (x : BitVec w) : (x <<< 2) + x = BitVec.ofNat w 5 * x := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow, twoPow_ofNat]
  grind

/-- How six times a number is made from it, at any width. -/
theorem timesSix (w : Nat) (x : BitVec w) :
    (x <<< 3) - (x <<< 1) = BitVec.ofNat w 6 * x := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow, twoPow_ofNat]
  grind

/-- How seven times a number is made from it, at any width. -/
theorem timesSeven (w : Nat) (x : BitVec w) : (x <<< 3) - x = BitVec.ofNat w 7 * x := by
  simp only [BitVec.shiftLeft_eq_mul_twoPow, twoPow_ofNat]
  grind

/-- A multiple of a number that fits is itself between the halves of the
modulus. -/
theorem bmod_multiple (k : Nat) (X : Int) (n c : Nat) (lo : -(2 : Int) ^ n ≤ 2 * X)
    (hi : 2 * X < 2 ^ n) (fits : k * 2 ^ n ≤ 2 ^ c) :
    ((k : Int) * X).bmod (2 ^ c) = k * X := by
  have kn : (k : Int) * 2 ^ n ≤ ((2 ^ c : Nat) : Int) := by exact_mod_cast fits
  have up : (k : Int) * (2 * X) ≤ k * (2 ^ n - 1) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have down : (k : Int) * (-2 ^ n) ≤ k * (2 * X) :=
    Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
  have positive : (0 : Int) < 2 ^ c := Int.pow_pos (by omega)
  rw [Int.mul_left_comm, Int.mul_sub, Int.mul_one] at up
  rw [Int.mul_neg, Int.mul_left_comm (k : Int) 2 X] at down
  apply Int.bmod_eq_of_le
  · omega
  · by_cases none : k = 0
    · subst none; simp; omega
    · omega

/-- Numbers alike modulo a number are alike modulo what divides it. -/
theorem emod_of_dvd (x y m k : Int) (same : x % k = y % k) (divides : m ∣ k) :
    x % m = y % m := by
  rw [← Int.emod_emod_of_dvd x divides, same, Int.emod_emod_of_dvd y divides]

/-- A multiple of a number made one bit wider than `columns`, as the
multiples of a multiplicand are, is in its low `columns` the multiple of
the number: it widens to the multiple of the number widened. So the
polynomial `BitPoly.multipleOf` is a multiple of two to the width for the
hardware's multiples, at every width, by `BitPoly.dvd_eval_multipleOf`. -/
theorem widenAs_multiple (signed : Bool) (multiple columns width : Nat) {n : Nat} (a : BitVec n)
    (positive : 0 < n) (some : 0 < multiple) (narrow : n ≤ columns)
    (fits : multiple * 2 ^ n ≤ 2 ^ columns) (wide : columns ≤ width) :
    widenAs signed width
        ((BitVec.ofNat (columns + 1) multiple * widenAs signed (columns + 1) a).setWidth columns) =
      BitVec.ofNat width multiple * widenAs signed width a := by
  have divides : (2 : Int) ^ columns ∣ 2 ^ (columns + 1) := ⟨2, by rw [Int.pow_succ]⟩
  have wider := emod_of_dvd _ _ _ _ (widenAs_emod signed (columns + 1) a (by omega)) divides
  have reduced : ((multiple : Int) % 2 ^ (columns + 1)) % 2 ^ columns = multiple % 2 ^ columns :=
    Int.emod_emod_of_dvd _ divides
  generalize low : (BitVec.ofNat (columns + 1) multiple *
      widenAs signed (columns + 1) a).setWidth columns = m
  have modulo : (m.toNat : Int) % 2 ^ columns = (multiple * readAs signed a) % 2 ^ columns := by
    rw [← low]
    simp only [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat]
    push_cast
    rw [Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.emod_emod_of_dvd _ divides, Int.mul_emod,
      reduced, wider, ← Int.mul_emod]
  -- The multiple fits the columns, so the columns read as the multiple.
  have power (k : Nat) : ((2 ^ k : Nat) : Int) = (2 : Int) ^ k := by push_cast; rfl
  have reads : readAs signed m = multiple * readAs signed a := by
    cases signed
    · simp only [readAs, Bool.cond_false] at modulo ⊢
      have below : multiple * a.toNat < 2 ^ columns :=
        Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_le_of_lt (Nat.le_refl _) a.isLt some) fits
      have belowInt : ((multiple * a.toNat : Nat) : Int) < 2 ^ columns := by
        rw [← power]; exact Int.ofNat_lt.mpr below
      have belowM : (m.toNat : Int) < 2 ^ columns := by
        rw [← power]; exact Int.ofNat_lt.mpr m.isLt
      push_cast at belowInt
      rw [Int.emod_eq_of_lt (by omega) belowM, Int.emod_eq_of_lt (by omega) belowInt] at modulo
      exact modulo
    · simp only [readAs, Bool.cond_true] at modulo ⊢
      have lower := BitVec.le_toInt a
      have upper := @BitVec.toInt_lt n a
      have double : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
        have : n = (n - 1) + 1 := by omega
        rw [this, Int.pow_succ]; simp; omega
      rw [BitVec.toInt_eq_toNat_bmod m, ← Int.emod_bmod, power, modulo, ← power, Int.emod_bmod]
      exact bmod_multiple multiple a.toInt n columns (by omega) (by omega) fits
  apply BitVec.eq_of_toNat_eq
  have left := widenAs_emod signed width m wide
  have right := widenAs_emod signed width a (by omega)
  have value : ((BitVec.ofNat width multiple * widenAs signed width a).toNat : Int) % 2 ^ width =
      (multiple * readAs signed a) % 2 ^ width := by
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
    push_cast
    rw [Int.emod_emod_of_dvd _ (Int.dvd_refl _), Int.mul_emod,
      Int.emod_emod_of_dvd _ (Int.dvd_refl _), right, ← Int.mul_emod]
  rw [reads, ← value] at left
  have belowLeft : ((widenAs signed width m).toNat : Int) < 2 ^ width := by
    rw [← power]; exact Int.ofNat_lt.mpr (widenAs signed width m).isLt
  have belowRight :
      ((BitVec.ofNat width multiple * widenAs signed width a).toNat : Int) < 2 ^ width := by
    rw [← power]; exact Int.ofNat_lt.mpr (BitVec.ofNat width multiple * widenAs signed width a).isLt
  rw [Int.emod_eq_of_lt (by omega) belowLeft, Int.emod_eq_of_lt (by omega) belowRight] at left
  exact Int.ofNat.inj left

end RohdHcl.Spec
