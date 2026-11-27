-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Float.lean
-- A specification of binary floating-point arithmetic for ROHD-HCL: the
-- exact result of an operation, rounded once.
--
-- 2026 November 25
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Prelude

namespace RohdHcl.Spec

/-- The direction in which an inexact result is rounded. -/
inductive Rounding where
  /-- To the nearest value, a tie going to the one with an even mantissa. -/
  | nearestEven
  /-- To the nearest value, a tie going away from zero. -/
  | nearestAway
  /-- Toward zero. -/
  | towardZero
  /-- Toward positive infinity. -/
  | towardPositive
  /-- Toward negative infinity. -/
  | towardNegative
  deriving Repr, DecidableEq

/-!
An encoding is a `BitVec n` holding, from the least significant bit, `mw`
mantissa bits, `ew` exponent bits and a sign bit, as in a ROHD-HCL
`FloatingPoint`. The widths `ew` and `mw` are ordinary arguments rather than
part of the type so that an instance at a given format mentions only literal
widths, which is what `bv_decide` requires.

A finite value is represented exactly by its sign and its magnitude as an
integer number of units of the smallest subnormal. Every finite magnitude
fits in `mw + 2 ^ ew - 2` bits; `W` is the width used for these integers and
must leave room for the operation's exact result.
-/
namespace FP

variable {n : Nat}

/-- The sign: `true` for a negative value. -/
def sign (ew mw : Nat) (x : BitVec n) : Bool := x.getLsbD (ew + mw)

/-- The biased exponent field. -/
def exponent (ew mw : Nat) (x : BitVec n) : BitVec ew := x.extractLsb' mw ew

/-- The mantissa field, without the implicit leading bit. -/
def mantissa (mw : Nat) (x : BitVec n) : BitVec mw := x.extractLsb' 0 mw

/-- Neither an infinity nor a NaN. -/
def isFinite (ew mw : Nat) (x : BitVec n) : Bool :=
  exponent ew mw x != BitVec.allOnes ew

/-- An infinity of either sign. -/
def isInfinite (ew mw : Nat) (x : BitVec n) : Bool :=
  exponent ew mw x == BitVec.allOnes ew && mantissa mw x == 0#mw

/-- Not a number. -/
def isNaN (ew mw : Nat) (x : BitVec n) : Bool :=
  exponent ew mw x == BitVec.allOnes ew && mantissa mw x != 0#mw

/-- A zero of either sign. -/
def isZero (ew mw : Nat) (x : BitVec n) : Bool :=
  exponent ew mw x == 0#ew && mantissa mw x == 0#mw

/-- The encoding with the given fields. -/
def pack (ew mw : Nat) (s : Bool) (e : BitVec ew) (m : BitVec mw) : BitVec n :=
  ((BitVec.ofBool s).setWidth n <<< (ew + mw)) ||| (e.setWidth n <<< mw)
    ||| m.setWidth n

/-- The infinity with sign `s`. -/
def infinity (ew mw : Nat) (s : Bool) : BitVec n :=
  pack ew mw s (BitVec.allOnes ew) 0#mw

/-- The finite value of largest magnitude with sign `s`. -/
def largest (ew mw : Nat) (s : Bool) : BitVec n :=
  pack ew mw s (BitVec.allOnes ew - 1) (BitVec.allOnes mw)

/-- The significand of a finite `x`: its mantissa with the leading bit, which
is clear for a subnormal. -/
def significand (ew mw W : Nat) (x : BitVec n) : BitVec W :=
  let m := (mantissa mw x).setWidth W
  bif exponent ew mw x == 0#ew then m else m ||| (1#W <<< mw)

/-- The power of two by which the significand of a finite `x` is scaled, in
units of the smallest subnormal. -/
def scale (ew mw W : Nat) (x : BitVec n) : BitVec W :=
  let e := (exponent ew mw x).setWidth W
  bif e == 0#W then 0#W else e - 1

/-- The magnitude of a finite `x` in units of the smallest subnormal. -/
def magnitude (ew mw W : Nat) (x : BitVec n) : BitVec W :=
  significand ew mw W x <<< scale ew mw W x

/-- Whether a magnitude whose discarded part is `rest`, with `half` being
half a unit in the last kept place, rounds away from zero. `half` is zero
when nothing is discarded. -/
def roundsUp (mode : Rounding) (s odd : Bool) (rest half : BitVec W) : Bool :=
  match mode with
  | .nearestEven => half.ult rest || (rest == half && odd && rest != 0#W)
  | .nearestAway => half.ule rest && rest != 0#W
  | .towardZero => false
  | .towardPositive => !s && rest != 0#W
  | .towardNegative => s && rest != 0#W

/-- The result when the rounded magnitude exceeds every finite value. -/
def overflow (ew mw : Nat) (mode : Rounding) (s : Bool) : BitVec n :=
  match mode with
  | .nearestEven | .nearestAway => infinity ew mw s
  | .towardZero => largest ew mw s
  | .towardPositive => bif s then largest ew mw s else infinity ew mw s
  | .towardNegative => bif s then infinity ew mw s else largest ew mw s

/-- The encoding nearest in direction `mode` to the value with sign `s` and
magnitude `x / 2 ^ frac` units of the smallest subnormal.

The magnitude is cut at the last place the result can hold: `mw` bits below
its leading one, or at the smallest subnormal if that is higher. What is
cut off decides the rounding, which may carry into the next binade. -/
def round (ew mw W frac : Nat) (mode : Rounding) (s : Bool) (x : BitVec W) :
    BitVec n :=
  -- The position of the leading one.
  let top := BitVec.ofNat W (W - 1) - x.clz
  let drop := bif top.ule (BitVec.ofNat W (mw + frac)) then BitVec.ofNat W frac
    else top - BitVec.ofNat W mw
  let kept := (x >>> drop).setWidth (mw + 2)
  let rest := x &&& ((1#W <<< drop) - 1)
  let half := (1#W <<< drop) >>> 1
  let rounded := kept +
    (BitVec.ofBool (roundsUp mode s (kept.getLsbD 0) rest half)).setWidth
      (mw + 2)
  let carry := rounded.getLsbD (mw + 1)
  let e := drop - BitVec.ofNat W frac + 1 + (BitVec.ofBool carry).setWidth W
  bif x == 0#W || rounded.ult (1#(mw + 2) <<< mw) then
    pack ew mw s 0#ew (rounded.setWidth mw)
  else bif (BitVec.ofNat W (2 ^ ew - 1)).ule e then overflow ew mw mode s
  else pack ew mw s (e.setWidth ew)
    (bif carry then 0#mw else rounded.setWidth mw)

/-- The encoding, in the format with `ewd` exponent and `mwd` mantissa
bits, nearest in direction `mode` to the value with sign `s` and magnitude
`x / 2 ^ frac` units of the smallest subnormal of the format with `ews` and
`mws`.

The smallest subnormal of a format is `2 ^ (2 - 2 ^ (ew - 1) - mw)`, so the
two units differ by a power of two that is known from the formats. -/
def roundFrom (ews mws ewd mwd W frac : Nat) (mode : Rounding) (s : Bool)
    (x : BitVec W) : BitVec n :=
  let source := 2 ^ (ews - 1) + mws + frac
  let destination := 2 ^ (ewd - 1) + mwd
  round ewd mwd W (source - destination) mode s (x <<< (destination - source))

/-- The NaN that the specification produces: the quiet NaN with a clear
sign. Any NaN meets a specification that produces a NaN; see `meets`. -/
def nan (ew mw : Nat) : BitVec n :=
  pack ew mw false (BitVec.allOnes ew) (1#mw <<< (mw - 1))

/-- Whether `actual` is what the specification `expected` requires: any NaN
where a NaN is required, and otherwise exactly `expected`. -/
def meets (ew mw : Nat) (actual expected : BitVec n) : Bool :=
  bif isNaN ew mw expected then isNaN ew mw actual else actual == expected

/-- The sign of an exact zero sum of operands of opposite sign. -/
def cancelledSign : Rounding → Bool
  | .towardNegative => true
  | _ => false

/-- The sum of finite `a` and `b` of the format with `ews` and `mws`: their
exact sum, rounded once into the format with `ewd` and `mwd`. An exact zero
from operands of opposite sign is negative only when rounding toward
negative infinity. -/
def addFinite (ews mws ewd mwd W : Nat) (mode : Rounding) (a b : BitVec n) :
    BitVec k :=
  let sa := sign ews mws a
  let sb := sign ews mws b
  let x : BitVec W := magnitude ews mws W a
  let y : BitVec W := magnitude ews mws W b
  bif sa == sb then roundFrom ews mws ewd mwd W 0 mode sa (x + y)
  else bif x == y then pack ewd mwd (cancelledSign mode) 0#ewd 0#mwd
  else bif y.ult x then roundFrom ews mws ewd mwd W 0 mode sa (x - y)
  else roundFrom ews mws ewd mwd W 0 mode sb (y - x)

/-- The sum of any `a` and `b`. A NaN operand, or infinities of opposite
sign, give a NaN; otherwise an infinite operand gives that infinity. -/
def add (ews mws ewd mwd W : Nat) (mode : Rounding) (a b : BitVec n) :
    BitVec k :=
  bif isNaN ews mws a || isNaN ews mws b
      || (isInfinite ews mws a && isInfinite ews mws b
        && sign ews mws a != sign ews mws b) then nan ewd mwd
  else bif isInfinite ews mws a then infinity ewd mwd (sign ews mws a)
  else bif isInfinite ews mws b then infinity ewd mwd (sign ews mws b)
  else addFinite ews mws ewd mwd W mode a b

/-- The product of finite `a` and `b`: their exact product, rounded once.
The product of two significands is scaled by the sum of the operands'
scales, and is in units of the smallest subnormal squared. -/
def mulFinite (ews mws ewd mwd W : Nat) (mode : Rounding) (a b : BitVec n) :
    BitVec k :=
  roundFrom ews mws ewd mwd W (2 ^ (ews - 1) + mws - 2) mode
    (sign ews mws a != sign ews mws b)
    ((significand ews mws W a * significand ews mws W b)
      <<< (scale ews mws W a + scale ews mws W b))

/-- The product of any `a` and `b`. A NaN operand, or zero times infinity,
gives a NaN; otherwise an infinite operand gives an infinity. -/
def mul (ews mws ewd mwd W : Nat) (mode : Rounding) (a b : BitVec n) :
    BitVec k :=
  bif isNaN ews mws a || isNaN ews mws b
      || (isInfinite ews mws a && isZero ews mws b)
      || (isZero ews mws a && isInfinite ews mws b) then nan ewd mwd
  else bif isInfinite ews mws a || isInfinite ews mws b then
    infinity ewd mwd (sign ews mws a != sign ews mws b)
  else mulFinite ews mws ewd mwd W mode a b

/-- Any `x` of the format with `ews` and `mws`, rounded once into the
format with `ewd` and `mwd`. -/
def convert (ews mws ewd mwd W : Nat) (mode : Rounding) (x : BitVec n) :
    BitVec k :=
  bif isNaN ews mws x then nan ewd mwd
  else bif isInfinite ews mws x then infinity ewd mwd (sign ews mws x)
  else roundFrom ews mws ewd mwd W 0 mode (sign ews mws x)
    (magnitude ews mws W x)

/-- A finite `x` as a two's complement integer number of
`2 ^ (-fraction)`, in `W` bits, with what is finer than that rounded in
direction `mode`. -/
def toFixed (ew mw W fraction : Nat) (mode : Rounding) (x : BitVec n) :
    BitVec W :=
  let s := sign ew mw x
  let unit := 2 ^ (ew - 1) + mw - 2
  let m := magnitude ew mw W x <<< (fraction - unit)
  let kept := m >>> (unit - fraction)
  let rest := m &&& ((1#W <<< (unit - fraction)) - 1)
  let half := (1#W <<< (unit - fraction)) >>> 1
  let rounded := kept +
    (BitVec.ofBool (roundsUp mode s (kept.getLsbD 0) rest half)).setWidth W
  bif s then -rounded else rounded

/-- Whether the two's complement `x` is representable in `k` bits. -/
def fitsSigned (k : Nat) (x : BitVec W) : Bool :=
  (x.setWidth k).signExtend W == x

/-- The two's complement (or, when not `signed`, unsigned) integer `x`
number of `2 ^ (-fraction)`, rounded once into the format with `ew` and
`mw`. -/
def ofFixed (ew mw W fraction : Nat) (signed : Bool) (mode : Rounding)
    (x : BitVec n) : BitVec k :=
  let s := signed && x.msb
  let m := bif s then -x.signExtend W else x.setWidth W
  let unit := 2 ^ (ew - 1) + mw - 2
  round ew mw W (fraction - unit) mode s (m <<< (unit - fraction))

/-- Unfolds the specification, for an instance at given formats that is
then decided by `bv_decide`. -/
macro "float_unfold" : tactic => `(tactic|
  simp only [ofFixed, fitsSigned, toFixed, convert, mul, mulFinite, add,
    addFinite, cancelledSign, meets, nan, roundFrom, round, overflow,
    roundsUp, magnitude, scale, significand, largest, infinity, pack, isZero,
    isNaN, isInfinite, isFinite, mantissa, exponent, sign, Nat.reduceAdd,
    Nat.reduceSub, Nat.reducePow, Nat.reduceMul, reduceCtorEq, decide_false,
    decide_true] at *)

/-- Every finite value is the nearest encoding of its own magnitude, in
every rounding direction. -/
theorem round_magnitude (mode : Rounding) (x : BitVec 8)
    (h : isFinite 3 4 x = true) :
    round 3 4 12 0 mode (sign 3 4 x) (magnitude 3 4 12 x) = x := by
  cases mode <;> float_unfold <;> bv_decide

/-- Rounding never decreases with the magnitude: a larger value does not
round to a smaller encoding. -/
theorem round_monotone (mode : Rounding) (x y : BitVec 16)
    (h : x.ule y = true) :
    (round 3 4 16 4 mode false x : BitVec 8).ule
      (round 3 4 16 4 mode false y) = true := by
  cases mode <;> float_unfold <;> bv_decide

/-- Rounding toward zero never exceeds the value, and rounding toward
positive infinity is never below it: a magnitude with four fractional bits
lies between the two results, which are finite here. -/
theorem round_brackets (x : BitVec 16)
    (h : (round 3 4 16 4 .towardPositive false x : BitVec 8).ult 0x70#8
      = true) :
    ((magnitude 3 4 16
          (round 3 4 16 4 .towardZero false x : BitVec 8)) <<< 4).ule x
      = true ∧
    x.ule ((magnitude 3 4 16
          (round 3 4 16 4 .towardPositive false x : BitVec 8)) <<< 4)
      = true := by
  float_unfold; bv_decide

/-- A result rounded to nearest is one of the two that bracket the value. -/
theorem round_nearest_is_neighbor (x : BitVec 16) :
    let r : BitVec 8 := round 3 4 16 4 .nearestEven false x
    r = round 3 4 16 4 .towardZero false x ∨
      r = round 3 4 16 4 .towardPositive false x := by
  float_unfold; bv_decide

end FP

end RohdHcl.Spec
