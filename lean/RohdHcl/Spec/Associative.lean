-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- Associative.lean
-- Specification of synchronous indexed updates and exact-key lookup.
--
-- 2026 November 28
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import Rohd.Core

namespace RohdHcl.Spec.Associative

/-! The index width must address every entry without truncation. Counts and
masks use the caller's output widths. -/

/-- Priority of physical entry indices for lookup, or of numbered update
ports for a collision. Inputs to the specification are in index order. -/
inductive Priority where
  | lowest
  | highest

def Priority.firstToLast (p : Priority) (xs : List α) : List α :=
  match p with
  | .lowest => xs
  | .highest => xs.reverse

/-- Logical contents of one entry. An invalid entry never matches. -/
structure Entry (keyWidth : Nat) where
  key : BitVec keyWidth
  valid : BitVec 1

structure Update (indexWidth keyWidth : Nat) where
  enable : BitVec 1
  address : BitVec indexWidth
  entry : Entry keyWidth

def Entry.write (address : BitVec i) (update : Update i w) (old : Entry w) : Entry w :=
  let take := update.enable == 1 && update.address == address
  { key := bif take then update.entry.key else old.key
    valid := bif take then update.entry.valid else old.valid }

/-- A synchronous reset clears the table. Otherwise an indexed update
modifies just its addressed entry. The first enabled port in priority
order wins, and addresses outside the table have no effect. -/
def step (priority : Priority) (reset : BitVec 1) (updates : List (Update i w))
    (entries : List (Entry w)) : List (Entry w) :=
  entries.zipIdx.map fun (old, index) =>
    let written := (priority.firstToLast updates).foldr
      (Entry.write (BitVec.ofNat i index)) old
    { key := if reset = 1 then 0 else written.key
      valid := if reset = 1 then 0 else written.valid }

theorem step_disabled (priority : Priority) (entries : List (Entry w))
    (address : BitVec i) (entry : Entry w) :
    step priority 0 [⟨0, address, entry⟩] entries = entries := by
  cases priority <;> simp [step, Priority.firstToLast, Entry.write]

/-- Combinational lookup observes the state before the sampling edge.
Calling it on the next state exposes the newly committed updates. -/
def matchBits (enable : BitVec 1) (key : BitVec w) (entries : List (Entry w)) : List Bool :=
  entries.map fun e => enable == 1 && e.valid == 1 && e.key == key

def hit (bits : List Bool) : BitVec 1 :=
  BitVec.ofBool (bits.any id)

/-- Return zero on a miss; otherwise select by the requested priority. -/
def selectedIndex (priority : Priority) (bits : List Bool) : BitVec i :=
  (priority.firstToLast bits.zipIdx).foldr
    (fun (isMatch, index) miss => bif isMatch then BitVec.ofNat i index else miss) 0

/-- Pack entry zero into bit zero, for match and validity vectors. -/
def mask (width : Nat) (bits : List Bool) : BitVec width :=
  bits.foldr (fun b word => (word <<< (1 : Nat)) ||| (bif b then 1 else 0)) 0

def validMask (width : Nat) (entries : List (Entry w)) : BitVec width :=
  mask width (entries.map fun e => e.valid == 1)

def count (width : Nat) (entries : List (Entry w)) : BitVec width :=
  entries.foldl (fun n e => n + e.valid.setWidth width) 0

/-- The value of an optional indexed side-read field. The default is zero
when the index does not represent an entry. -/
def sideRead (field : Entry w → BitVec n) (address : BitVec i)
    (entries : List (Entry w)) : BitVec n :=
  entries.zipIdx.foldr
    (fun (e, index) miss => if address = BitVec.ofNat i index then field e else miss) 0

end RohdHcl.Spec.Associative
