-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- BitPolynomial.lean
-- Weighted sums of bits, each a function of other bits through gates,
-- compared as polynomials.
--
-- 2026 November 29
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

namespace RohdHcl.Spec

/-- A bit made from numbered bits by gates. -/
inductive BitExpr where
  | atom (index : Nat)
  | const (value : Bool)
  | not (of : BitExpr)
  | and (left right : BitExpr)
  | or (left right : BitExpr)
  | xor (left right : BitExpr)
  deriving Repr, DecidableEq

namespace BitExpr

/-- The value of a bit where numbered bit `i` is `bits i`. -/
def eval (bits : Nat → Bool) : BitExpr → Bool
  | atom index => bits index
  | const value => value
  | not of => !of.eval bits
  | and left right => left.eval bits && right.eval bits
  | or left right => left.eval bits || right.eval bits
  | xor left right => left.eval bits ^^ right.eval bits

/-- Whether every numbered bit used is below `count`. -/
def within (count : Nat) : BitExpr → Bool
  | atom index => index < count
  | const _ => true
  | not of => of.within count
  | and left right => left.within count && right.within count
  | or left right => left.within count && right.within count
  | xor left right => left.within count && right.within count

end BitExpr

/-- A polynomial in numbered bits: terms, each a product of the bits set in
its first part, which is read as a set, times its second part. A bit times
itself is itself, so no bit has a power. -/
abbrev BitPoly := List (Nat × Int)

/-- Whether every bit below `count` of the set `product` is set. -/
def productHolds (bits : Nat → Bool) (count product : Nat) : Bool :=
  (List.range count).all fun index => !product.testBit index || bits index

namespace BitPoly

/-- The value of a polynomial. -/
def eval (bits : Nat → Bool) (count : Nat) : BitPoly → Int
  | [] => 0
  | (product, factor) :: rest =>
    (if productHolds bits count product then factor else 0) + eval bits count rest

/-- A polynomial times a number. -/
def scale (by_ : Int) : BitPoly → BitPoly
  | [] => []
  | (product, factor) :: rest => (product, by_ * factor) :: scale by_ rest

/-- A polynomial times one term. -/
def timesTerm (product : Nat) (factor : Int) : BitPoly → BitPoly
  | [] => []
  | (other, by_) :: rest => (product ||| other, factor * by_) :: timesTerm product factor rest

/-- The product of two polynomials. -/
def times : BitPoly → BitPoly → BitPoly
  | [], _ => []
  | (product, factor) :: rest, other => timesTerm product factor other ++ times rest other

/-- A polynomial with a term added to the term of the same product. -/
def addTerm (product : Nat) (factor : Int) : BitPoly → BitPoly
  | [] => [(product, factor)]
  | (other, by_) :: rest =>
    if product = other then (other, by_ + factor) :: rest
    else (other, by_) :: addTerm product factor rest

/-- A polynomial with one term for each product. -/
def collect : BitPoly → BitPoly
  | [] => []
  | (product, factor) :: rest => addTerm product factor (collect rest)

/-- A polynomial with one term for each product and no term of factor
zero. -/
def tidy (p : BitPoly) : BitPoly :=
  (collect p).filter fun term => term.2 != 0

/-- The polynomial of a bit: one where it is set and zero where it is not.
Tidied at each gate, so that it stays as short as the bits it is of
allow. -/
def ofBit : BitExpr → BitPoly
  | .atom index => [(2 ^ index, 1)]
  | .const value => if value then [(0, 1)] else []
  | .not of => tidy ((0, 1) :: scale (-1) (ofBit of))
  | .and left right => tidy (times (ofBit left) (ofBit right))
  | .or left right =>
    tidy (ofBit left ++ ofBit right ++ scale (-1) (times (ofBit left) (ofBit right)))
  | .xor left right =>
    tidy (ofBit left ++ ofBit right ++ scale (-2) (times (ofBit left) (ofBit right)))

theorem eval_append (bits : Nat → Bool) (count : Nat) (p q : BitPoly) :
    eval bits count (p ++ q) = eval bits count p + eval bits count q := by
  induction p with
  | nil => simp [eval]
  | cons term rest ih =>
    obtain ⟨product, factor⟩ := term
    simp only [List.cons_append, eval, ih]
    omega

theorem eval_scale (bits : Nat → Bool) (count : Nat) (by_ : Int) (p : BitPoly) :
    eval bits count (scale by_ p) = by_ * eval bits count p := by
  induction p with
  | nil => simp [eval, scale]
  | cons term rest ih =>
    obtain ⟨product, factor⟩ := term
    simp only [scale, eval, ih]
    split <;> grind

theorem productHolds_or (bits : Nat → Bool) (count a b : Nat) :
    productHolds bits count (a ||| b) =
      (productHolds bits count a && productHolds bits count b) := by
  simp only [productHolds]
  induction List.range count with
  | nil => rfl
  | cons index rest ih =>
    simp only [List.all_cons]
    rw [ih]
    simp only [Nat.testBit_or]
    generalize (rest.all fun index => !a.testBit index || bits index) = restA
    generalize (rest.all fun index => !b.testBit index || bits index) = restB
    cases a.testBit index <;> cases b.testBit index <;> cases bits index <;>
      cases restA <;> cases restB <;> rfl

theorem eval_timesTerm (bits : Nat → Bool) (count product : Nat) (factor : Int) (p : BitPoly) :
    eval bits count (timesTerm product factor p) =
      (if productHolds bits count product then factor else 0) * eval bits count p := by
  induction p with
  | nil => simp [eval, timesTerm]
  | cons term rest ih =>
    obtain ⟨other, by_⟩ := term
    simp only [timesTerm, eval, ih, productHolds_or]
    cases productHolds bits count product <;> cases productHolds bits count other <;>
      simp <;> grind

theorem eval_times (bits : Nat → Bool) (count : Nat) (p q : BitPoly) :
    eval bits count (times p q) = eval bits count p * eval bits count q := by
  induction p with
  | nil => simp [eval, times]
  | cons term rest ih =>
    obtain ⟨product, factor⟩ := term
    simp only [times, eval_append, eval_timesTerm, eval, ih]
    grind

theorem eval_addTerm (bits : Nat → Bool) (count product : Nat) (factor : Int) (p : BitPoly) :
    eval bits count (addTerm product factor p) =
      (if productHolds bits count product then factor else 0) + eval bits count p := by
  induction p with
  | nil => simp [eval, addTerm]
  | cons term rest ih =>
    obtain ⟨other, by_⟩ := term
    simp only [addTerm]
    split
    · rename_i same
      subst same
      simp only [eval]
      split <;> omega
    · simp only [eval, ih]
      omega

theorem eval_collect (bits : Nat → Bool) (count : Nat) (p : BitPoly) :
    eval bits count (collect p) = eval bits count p := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨product, factor⟩ := term
    simp only [collect, eval_addTerm, ih, eval]

theorem eval_filter_nonzero (bits : Nat → Bool) (count : Nat) (p : BitPoly) :
    eval bits count (p.filter fun term => term.2 != 0) = eval bits count p := by
  induction p with
  | nil => rfl
  | cons term rest ih =>
    obtain ⟨product, factor⟩ := term
    by_cases zero : factor = 0
    · subst zero
      simp [List.filter, eval, ih]
    · have kept : (factor != 0) = true := by simpa using zero
      simp only [List.filter, kept, eval, ih]

theorem eval_tidy (bits : Nat → Bool) (count : Nat) (p : BitPoly) :
    eval bits count (tidy p) = eval bits count p := by
  rw [tidy, eval_filter_nonzero, eval_collect]

/-- The set of one bit below `count` holds where that bit is set. -/
theorem productHolds_atom (bits : Nat → Bool) (count index : Nat) (inside : index < count) :
    productHolds bits count (2 ^ index) = bits index := by
  simp only [productHolds, Nat.testBit_two_pow]
  cases set : bits index
  · rw [List.all_eq_false]
    exact ⟨index, List.mem_range.mpr inside, by simp [set]⟩
  · rw [List.all_eq_true]
    intro other _
    by_cases same : index = other
    · subst same; simp [set]
    · simp [same]

theorem productHolds_zero (bits : Nat → Bool) (count : Nat) :
    productHolds bits count 0 = true := by
  simp [productHolds]

/-- The polynomial of a bit has the value of the bit. -/
theorem eval_ofBit (bits : Nat → Bool) (count : Nat) :
    ∀ (bit : BitExpr), bit.within count = true →
      eval bits count (ofBit bit) = (bit.eval bits).toInt := by
  intro bit
  induction bit with
  | atom index =>
    intro inside
    simp only [BitExpr.within, decide_eq_true_eq] at inside
    simp only [ofBit, eval, productHolds_atom bits count index inside, BitExpr.eval]
    cases bits index <;> rfl
  | const value =>
    intro _
    cases value <;> simp [ofBit, eval, BitExpr.eval, productHolds_zero]
  | not of ih =>
    intro inside
    simp only [BitExpr.within] at inside
    simp only [ofBit, eval_tidy, eval, eval_scale, ih inside, BitExpr.eval, productHolds_zero]
    cases of.eval bits <;> rfl
  | and left right ihLeft ihRight =>
    intro inside
    simp only [BitExpr.within, Bool.and_eq_true] at inside
    simp only [ofBit, eval_tidy, eval_times, ihLeft inside.1, ihRight inside.2, BitExpr.eval]
    cases left.eval bits <;> cases right.eval bits <;> rfl
  | or left right ihLeft ihRight =>
    intro inside
    simp only [BitExpr.within, Bool.and_eq_true] at inside
    simp only [ofBit, eval_tidy, eval_append, eval_scale, eval_times, ihLeft inside.1,
      ihRight inside.2,
      BitExpr.eval]
    cases left.eval bits <;> cases right.eval bits <;> rfl
  | xor left right ihLeft ihRight =>
    intro inside
    simp only [BitExpr.within, Bool.and_eq_true] at inside
    simp only [ofBit, eval_tidy, eval_append, eval_scale, eval_times, ihLeft inside.1,
      ihRight inside.2,
      BitExpr.eval]
    cases left.eval bits <;> cases right.eval bits <;> rfl

/-- A polynomial whose factors are all multiples of a number has a value
that is one. -/
theorem eval_dvd (bits : Nat → Bool) (count : Nat) (modulus : Int) :
    ∀ (p : BitPoly), (p.all fun term => term.2 % modulus == 0) = true →
      modulus ∣ eval bits count p := by
  intro p
  induction p with
  | nil => intro _; simp [eval]
  | cons term rest ih =>
    obtain ⟨product, factor⟩ := term
    intro all
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at all
    simp only [eval]
    apply Int.dvd_add
    · split
      · exact Int.dvd_of_emod_eq_zero all.1
      · exact Int.dvd_zero _
    · exact ih all.2

end BitPoly

/-- Bits, each with a weight, and the polynomial in `count` numbered bits
that they are to add up to, modulo two to the `width`.

`given` holds polynomials that are known of the numbered bits to be
multiples of two to the width, each after the polynomial it is taken times
to make up the difference between the bits and the total. -/
structure BitSumRecord where
  count : Nat
  width : Nat
  bits : List (Int × BitExpr)
  total : BitPoly
  given : List (BitPoly × BitPoly) := []
  deriving Repr, DecidableEq

/-- What weighted bits add up to. -/
def weightedBits (values : Nat → Bool) : List (Int × BitExpr) → Int
  | [] => 0
  | (weight, bit) :: rest => weight * (bit.eval values).toInt + weightedBits values rest

/-- The polynomial of weighted bits. -/
def weightedBitsPoly : List (Int × BitExpr) → BitPoly
  | [] => []
  | (weight, bit) :: rest => BitPoly.scale weight (BitPoly.ofBit bit) ++ weightedBitsPoly rest

/-- What is given, each polynomial times the one before it, added up. -/
def givenPoly : List (BitPoly × BitPoly) → BitPoly
  | [] => []
  | (by_, known) :: rest => BitPoly.times by_ known ++ givenPoly rest

/-- Whether the polynomial of the bits, less the total and what is given,
has for each product of numbered bits a factor that is a multiple of two to
the width: whether they agree as polynomials. -/
def BitSumRecord.certified (record : BitSumRecord) : Bool :=
  (record.bits.all fun bit => bit.2.within record.count) &&
    (BitPoly.collect (weightedBitsPoly record.bits ++
      BitPoly.scale (-1) (record.total ++ givenPoly record.given))).all
      fun term => term.2 % 2 ^ record.width == 0

/-- What is given adds up to a multiple of what each given polynomial is a
multiple of. -/
theorem dvd_eval_givenPoly (values : Nat → Bool) (count : Nat) (modulus : Int) :
    ∀ (given : List (BitPoly × BitPoly)),
      (∀ pair ∈ given, modulus ∣ BitPoly.eval values count pair.2) →
        modulus ∣ BitPoly.eval values count (givenPoly given) := by
  intro given
  induction given with
  | nil => intro _; simp [givenPoly, BitPoly.eval]
  | cons pair rest ih =>
    obtain ⟨by_, known⟩ := pair
    intro holds
    simp only [givenPoly, BitPoly.eval_append, BitPoly.eval_times]
    apply Int.dvd_add
    · exact Int.dvd_trans (holds (by_, known) (List.mem_cons_self ..)) (Int.dvd_mul_left _ _)
    · exact ih fun pair inside => holds pair (List.mem_cons_of_mem _ inside)

theorem eval_weightedBitsPoly (values : Nat → Bool) (count : Nat) :
    ∀ (bits : List (Int × BitExpr)), (bits.all fun bit => bit.2.within count) = true →
      BitPoly.eval values count (weightedBitsPoly bits) = weightedBits values bits := by
  intro bits
  induction bits with
  | nil => intro _; rfl
  | cons bit rest ih =>
    obtain ⟨weight, bit⟩ := bit
    intro inside
    simp only [List.all_cons, Bool.and_eq_true] at inside
    simp only [weightedBitsPoly, BitPoly.eval_append, BitPoly.eval_scale,
      BitPoly.eval_ofBit values count bit inside.1, ih inside.2, weightedBits]

/-- The bits of a certified record add up to its total wherever each given
polynomial is a multiple of two to the width: for any number of bits, any
gates and any width. -/
theorem BitSumRecord.adds_up_given (record : BitSumRecord) (certified : record.certified = true)
    (values : Nat → Bool)
    (holds : ∀ pair ∈ record.given,
      (2 ^ record.width : Int) ∣ BitPoly.eval values record.count pair.2) :
    weightedBits values record.bits % 2 ^ record.width =
      BitPoly.eval values record.count record.total % 2 ^ record.width := by
  simp only [BitSumRecord.certified, Bool.and_eq_true] at certified
  have multiple := BitPoly.eval_dvd values record.count (2 ^ record.width) _ certified.2
  rw [BitPoly.eval_collect, BitPoly.eval_append, BitPoly.eval_scale, BitPoly.eval_append,
    eval_weightedBitsPoly values record.count record.bits certified.1] at multiple
  have known := dvd_eval_givenPoly values record.count (2 ^ record.width) record.given holds
  apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
  apply Int.emod_eq_zero_of_dvd
  have same : weightedBits values record.bits - BitPoly.eval values record.count record.total =
      weightedBits values record.bits + -1 * (BitPoly.eval values record.count record.total +
        BitPoly.eval values record.count (givenPoly record.given)) +
        BitPoly.eval values record.count (givenPoly record.given) := by
    omega
  rw [same]
  exact Int.dvd_add multiple known

/-- That each given polynomial is a multiple of two to the `width`, one
after another. -/
def givenHold (values : Nat → Bool) (count width : Nat) : List (BitPoly × BitPoly) → Prop
  | [] => True
  | pair :: rest =>
    (2 ^ width : Int) ∣ BitPoly.eval values count pair.2 ∧ givenHold values count width rest

theorem givenHold_mem (values : Nat → Bool) (count width : Nat) :
    ∀ (given : List (BitPoly × BitPoly)), givenHold values count width given →
      ∀ pair ∈ given, (2 ^ width : Int) ∣ BitPoly.eval values count pair.2 := by
  intro given
  induction given with
  | nil => intro _ _ inside; cases inside
  | cons first rest ih =>
    intro holds pair inside
    cases inside with
    | head => exact holds.1
    | tail _ inside => exact ih holds.2 pair inside

/-- The bits of a certified record with nothing given add up to its total,
whatever the numbered bits are: for any number of bits, any gates and any
width. -/
theorem BitSumRecord.adds_up (record : BitSumRecord) (certified : record.certified = true)
    (values : Nat → Bool) (alone : record.given = [] := by rfl) :
    weightedBits values record.bits % 2 ^ record.width =
      BitPoly.eval values record.count record.total % 2 ^ record.width := by
  apply record.adds_up_given certified values
  rw [alone]
  intro _ inside
  cases inside

end RohdHcl.Spec
