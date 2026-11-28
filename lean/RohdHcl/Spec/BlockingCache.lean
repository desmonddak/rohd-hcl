-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- BlockingCache.lean
-- Contract for a two-way round-robin cache set with blocking fills.
--
-- 2026 November 28
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import RohdHcl.Spec.Associative
import RohdHcl.Spec.Fifo
import Std.Tactic.BVDecide

namespace RohdHcl.Spec.BlockingCache

open Associative

/-- Selects a way from a two-bit mask. -/
def atWay (m : BitVec 2) (way : BitVec 1) : BitVec 1 :=
  if way = 0 then m.extractLsb' 0 1 else m.extractLsb' 1 1

structure Allocation where
  granted : BitVec 1
  way : BitVec 1
  evicts : BitVec 1

/-- Two-way round robin: try the cursor first among invalid eligible ways,
or among all eligible ways if none is invalid. The offer does not consume
the way and does not depend on accesses or commit. -/
def allocate (cursor : BitVec 1) (valid eligible : BitVec 2) (request : BitVec 1) :
    Allocation :=
  let unused := eligible &&& ~~~valid
  let candidates := if unused = 0 then eligible else unused
  if request = 0 ∨ candidates = 0 then ⟨0, 0, 0⟩
  else
    let way := if atWay candidates cursor = 1 then cursor else ~~~cursor
    ⟨1, way, atWay valid way⟩

def advance (cursor reset commit : BitVec 1) (a : Allocation) : BitVec 1 :=
  if reset = 1 then 0
  else if commit = 1 ∧ a.granted = 1 then ringSuccessor 1 a.way
  else cursor

theorem evictsWhenFull (cursor : BitVec 1) (valid : BitVec 2) (request : BitVec 1) :
    (allocate cursor valid 3#2 request).evicts =
      (request &&& BitVec.ofBool (valid == BitVec.allOnes 2)) := by
  simp only [allocate, atWay]
  bv_decide

/-- The two indexed entries in `tags` and the payload at each physical way. -/
@[ext] structure State (keyWidth dataWidth : Nat) where
  tags : List (Entry keyWidth)
  data : BitVec 1 → BitVec dataWidth
  cursor : BitVec 1

structure Request (keyWidth dataWidth : Nat) where
  reset : BitVec 1
  lookupValid : BitVec 1
  lookupKey : BitVec keyWidth
  fillValid : BitVec 1
  fillKey : BitVec keyWidth
  fillData : BitVec dataWidth
  evictionReady : BitVec 1

@[ext] structure Response (keyWidth dataWidth : Nat) where
  lookupReady : BitVec 1
  lookupHit : BitVec 1
  lookupData : BitVec dataWidth
  fillReady : BitVec 1
  evictionValid : BitVec 1
  evictionKey : BitVec keyWidth
  evictionData : BitVec dataWidth

structure Fill where
  allocation : Allocation
  way : BitVec 1
  ready : BitVec 1
  accepted : BitVec 1

/-- Overwrite a hit in place, otherwise request an allocation. A fill
that replaces a valid way transfers only with the eviction. -/
def plan (s : State k d) (r : Request k d) : Fill :=
  let enabled := r.fillValid &&& ~~~r.reset
  let bits := matchBits enabled r.fillKey s.tags
  let found := hit bits
  let a := allocate s.cursor (validMask 2 s.tags) 3#2 (enabled &&& ~~~found)
  let ready := ~~~r.reset &&& (found ||| (a.granted &&& (~~~a.evicts ||| r.evictionReady)))
  { allocation := a
    way := if found = 1 then selectedIndex .lowest bits else a.way
    ready := ready
    accepted := r.fillValid &&& ready }

/-- Both lookup and eviction read pre-edge contents. Only an accepted
same-block fill in forwarding mode can bypass the lookup read. -/
def observe (forward : Bool) (s : State k d) (r : Request k d) : Response k d :=
  let fill := plan s r
  let evicts := fill.allocation.evicts
  let ready := ~~~r.reset &&& ~~~evicts
  let bits := matchBits (ready &&& r.lookupValid) r.lookupKey s.tags
  let lhit := hit bits
  let bypass := if forward then
    ready &&& r.lookupValid &&& fill.accepted &&& BitVec.ofBool (r.lookupKey == r.fillKey)
    else 0
  { lookupReady := ready
    lookupHit := bypass ||| lhit
    lookupData := if bypass = 1 then r.fillData
      else if lhit = 1 then s.data (selectedIndex .lowest bits) else 0
    fillReady := fill.ready
    evictionValid := evicts
    evictionKey := if evicts = 1 then sideRead Entry.key fill.allocation.way s.tags else 0
    evictionData := if evicts = 1 then s.data fill.allocation.way else 0 }

/-- The same committed way receives its key, validity, and data. A fill
hit does not advance the replacement cursor. -/
def step (s : State k d) (r : Request k d) : State k d :=
  let fill := plan s r
  { tags := Associative.step .highest r.reset [⟨fill.accepted, fill.way, ⟨r.fillKey, 1⟩⟩] s.tags
    data := fun way =>
      if r.reset = 1 then 0
      else if fill.accepted = 1 ∧ fill.way = way then r.fillData else s.data way
    cursor := advance s.cursor r.reset fill.accepted fill.allocation }

/-- Without reset or an eviction handshake, an offered victim is not consumed
and neither memory nor replacement order changes. -/
theorem stalled (forward : Bool) (s : State k d) (r : Request k d)
    (noReset : r.reset = 0) (blocked : r.evictionReady = 0)
    (offered : (observe forward s r).evictionValid = 1) :
    (observe forward s r).fillReady = 0 ∧ step s r = s := by
  change (plan s r).allocation.evicts = 1 at offered
  have notReady : (plan s r).ready = 0 := by
    simp only [plan, evictsWhenFull] at offered ⊢
    rw [blocked]
    bv_decide
  have notAccepted : (plan s r).accepted = 0 := by
    change r.fillValid &&& (plan s r).ready = 0
    rw [notReady]
    exact BitVec.and_zero
  refine ⟨notReady, ?_⟩
  apply State.ext
  · simp only [step, noReset, notAccepted, Associative.step_disabled]
  · funext way
    simp [step, noReset, notAccepted]
  · simp [step, advance, noReset, notAccepted]

end RohdHcl.Spec.BlockingCache
