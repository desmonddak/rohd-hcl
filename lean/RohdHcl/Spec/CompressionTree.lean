-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- CompressionTree.lean
-- What a tree of column compressors keeps, from where its compressors are
-- placed.
--
-- 2026 November 29
-- Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

namespace RohdHcl.Spec

/-- A compressor of up to three wires of one column. It makes two new
wires: their sum bit in the same column and their carry in the next. -/
structure Compress where
  column : Nat
  inputs : List Nat
  deriving Repr, DecidableEq

/-- How many of `wires` are set in `values`. -/
def onesOf (values : List Bool) (wires : List Nat) : Nat :=
  (wires.map fun wire => (values.getD wire false).toNat).sum

/-- The sum bit of a compressor: whether an odd number of its inputs are
set. -/
def sumBit : List Bool → Bool
  | [] => false
  | bit :: rest => bit ^^ sumBit rest

/-- The carry bit of a compressor of up to three inputs: whether two or
more are set. -/
def carryBit : List Bool → Bool
  | [a, b] => a && b
  | [a, b, c] => (a && b) || (a && c) || (b && c)
  | _ => false

/-- The sum and carry bits that a compressor makes. -/
def Compress.values (values : List Bool) (step : Compress) : List Bool :=
  let bits := step.inputs.map fun wire => values.getD wire false
  [sumBit bits, carryBit bits]

/-- The inputs of a compressor of up to three count what its sum bit and
twice its carry bit count. -/
theorem compress_parts (values : List Bool) (wires : List Nat) (few : wires.length ≤ 3) :
    onesOf values wires =
      (sumBit (wires.map fun wire => values.getD wire false)).toNat +
        2 * (carryBit (wires.map fun wire => values.getD wire false)).toNat := by
  match wires, few with
  | [], _ => rfl
  | [a], _ =>
    simp only [onesOf, List.map, sumBit, carryBit]
    cases values.getD a false <;> rfl
  | [a, b], _ =>
    simp only [onesOf, List.map, sumBit, carryBit]
    cases values.getD a false <;> cases values.getD b false <;> rfl
  | [a, b, c], _ =>
    simp only [onesOf, List.map, sumBit, carryBit]
    cases values.getD a false <;> cases values.getD b false <;> cases values.getD c false <;> rfl
  | _ :: _ :: _ :: _ :: _, few => simp at few

/-- The values of all wires after `steps`, each of which adds two. -/
def compressed (values : List Bool) : List Compress → List Bool
  | [] => values
  | step :: rest => compressed (values ++ step.values values) rest

/-- The total of wires, each a wire and its column, with a wire in column
`c` counting `2 ^ c` when set. -/
def weighted (values : List Bool) (wires : List (Nat × Nat)) : Nat :=
  (wires.map fun wire => 2 ^ wire.2 * (values.getD wire.1 false).toNat).sum

/-- `live` without the wires `inputs` of `column`, if it holds them all. -/
def takeWires (live : List (Nat × Nat)) (column : Nat) :
    List Nat → Option (List (Nat × Nat))
  | [] => some live
  | wire :: rest =>
    if (wire, column) ∈ live then takeWires (live.erase (wire, column)) column rest
    else none

/-- The wires still to be used after a compressor is placed, where `count`
wires exist before it: none if it has more than three inputs or an input
that is not an unused wire of its column. A carry out of the last column is
dropped. -/
def Compress.place (width count : Nat) (live : List (Nat × Nat)) (step : Compress) :
    Option (List (Nat × Nat)) :=
  if step.inputs.length ≤ 3 then
    (takeWires live step.column step.inputs).map fun rest =>
      (count, step.column) ::
        ((if step.column + 1 < width then [(count + 1, step.column + 1)] else []) ++ rest)
  else none

/-- The wires still to be used after all of `steps`. -/
def placeAll (width : Nat) : Nat → List (Nat × Nat) → List Compress →
    Option (List (Nat × Nat))
  | _, live, [] => some live
  | count, live, step :: rest =>
    match step.place width count live with
    | some next => placeAll width (count + 2) next rest
    | none => none

theorem weighted_cons (values : List Bool) (wire : Nat × Nat) (wires : List (Nat × Nat)) :
    weighted values (wire :: wires) =
      2 ^ wire.2 * (values.getD wire.1 false).toNat + weighted values wires := by
  simp [weighted]

theorem weighted_append (values : List Bool) (a b : List (Nat × Nat)) :
    weighted values (a ++ b) = weighted values a + weighted values b := by
  simp [weighted]

theorem weighted_erase (values : List Bool) (wire : Nat × Nat) :
    ∀ (wires : List (Nat × Nat)), wire ∈ wires →
      weighted values wires =
        2 ^ wire.2 * (values.getD wire.1 false).toNat + weighted values (wires.erase wire) := by
  intro wires
  induction wires with
  | nil => intro h; simp at h
  | cons head tail ih =>
    intro h
    by_cases same : head = wire
    · subst same
      simp [weighted_cons]
    · have inTail : wire ∈ tail := by
        cases h with
        | head => exact absurd rfl same
        | tail _ h => exact h
      rw [List.erase_cons_tail (by simpa using same), weighted_cons, weighted_cons, ih inTail]
      omega

/-- Wires taken from a column count their set bits at its weight. -/
theorem weighted_takeWires (values : List Bool) (column : Nat) :
    ∀ (inputs : List Nat) (live rest : List (Nat × Nat)),
      takeWires live column inputs = some rest →
        weighted values live = 2 ^ column * onesOf values inputs + weighted values rest := by
  intro inputs
  induction inputs with
  | nil =>
    intro live rest h
    simp only [takeWires, Option.some.injEq] at h
    simp [h, onesOf]
  | cons wire others ih =>
    intro live rest h
    simp only [takeWires] at h
    split at h
    · rename_i present
      rw [weighted_erase values (wire, column) live present, ih _ _ h]
      simp only [onesOf, List.map_cons, List.sum_cons, Nat.mul_add]
      omega
    · simp at h

theorem takeWires_subset (column : Nat) :
    ∀ (inputs : List Nat) (live rest : List (Nat × Nat)),
      takeWires live column inputs = some rest → ∀ wire ∈ rest, wire ∈ live := by
  intro inputs
  induction inputs with
  | nil =>
    intro live rest h wire inRest
    simp only [takeWires, Option.some.injEq] at h
    exact h ▸ inRest
  | cons first others ih =>
    intro live rest h wire inRest
    simp only [takeWires] at h
    split at h
    · exact List.mem_of_mem_erase (ih _ _ h wire inRest)
    · simp at h

/-- Values of existing wires are not changed by adding wires. -/
theorem weighted_append_values (values more : List Bool) :
    ∀ (wires : List (Nat × Nat)), (∀ wire ∈ wires, wire.1 < values.length) →
      weighted (values ++ more) wires = weighted values wires := by
  intro wires
  induction wires with
  | nil => intro _; rfl
  | cons head tail ih =>
    intro bound
    have inRange := bound head (by simp)
    rw [weighted_cons, weighted_cons, ih fun wire h => bound wire (by simp [h])]
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left inRange]

/-- Placing a compressor keeps the total of the wires still to be used,
up to what the width can hold. -/
theorem weighted_place (width : Nat) (values : List Bool) (live next : List (Nat × Nat))
    (step : Compress) (bound : ∀ wire ∈ live, wire.1 < values.length)
    (placed : step.place width values.length live = some next) :
    weighted (values ++ step.values values) next % 2 ^ width = weighted values live % 2 ^ width ∧
      ∀ wire ∈ next, wire.1 < (values ++ step.values values).length := by
  simp only [Compress.place] at placed
  split at placed
  · rename_i few
    simp only [Option.map_eq_some_iff] at placed
    obtain ⟨rest, taken, rfl⟩ := placed
    have restBound : ∀ wire ∈ rest, wire.1 < values.length :=
      fun wire h => bound wire (takeWires_subset _ _ _ _ taken wire h)
    have sumAt : (values ++ step.values values).getD values.length false =
        sumBit (step.inputs.map fun wire => values.getD wire false) := by
      simp [Compress.values, List.getD_eq_getElem?_getD]
    have carryAt : (values ++ step.values values).getD (values.length + 1) false =
        carryBit (step.inputs.map fun wire => values.getD wire false) := by
      simp [Compress.values, List.getD_eq_getElem?_getD]
    have parts := compress_parts values step.inputs few
    refine ⟨?_, ?_⟩
    · rw [weighted_takeWires values _ _ _ _ taken, weighted_cons, weighted_append,
        weighted_append_values values _ rest restBound, sumAt]
      generalize (sumBit (step.inputs.map fun wire => values.getD wire false)).toNat = sum
        at parts ⊢
      split
      · rw [weighted_cons, carryAt]
        generalize (carryBit (step.inputs.map fun wire => values.getD wire false)).toNat = carry
          at parts ⊢
        rw [parts]
        congr 1
        simp only [weighted, List.map_nil, List.sum_nil, Nat.pow_succ, Nat.mul_add, Nat.mul_assoc]
        omega
      · rename_i last
        have divides : 2 ^ width ∣ 2 ^ (step.column + 1) := Nat.pow_dvd_pow 2 (by omega)
        rw [Nat.pow_succ] at divides
        obtain ⟨multiple, top⟩ := divides
        generalize (carryBit (step.inputs.map fun wire => values.getD wire false)).toNat = carry
          at parts
        have dropped : 2 ^ step.column * (sum + 2 * carry) + weighted values rest =
            2 ^ step.column * sum + weighted values rest + 2 ^ width * (multiple * carry) := by
          rw [← Nat.mul_assoc (2 ^ width), ← top, Nat.mul_add, Nat.mul_assoc]
          omega
        rw [parts, dropped, Nat.add_mul_mod_self_left]
        simp [weighted]
    · intro wire h
      simp only [List.length_append, Compress.values, List.length_cons, List.length_nil]
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · simp
      · split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          subst h
          simp
        · simp at h
      · have := restBound wire h
        omega
  · simp at placed

/-- Placing every compressor keeps the total of the wires still to be used,
up to what the width can hold. -/
theorem weighted_placeAll (width : Nat) :
    ∀ (steps : List Compress) (values : List Bool) (live final : List (Nat × Nat)),
      (∀ wire ∈ live, wire.1 < values.length) →
      placeAll width values.length live steps = some final →
        weighted (compressed values steps) final % 2 ^ width = weighted values live % 2 ^ width := by
  intro steps
  induction steps with
  | nil =>
    intro values live final _ placed
    simp only [placeAll, Option.some.injEq] at placed
    simp [compressed, placed]
  | cons step rest ih =>
    intro values live final bound placed
    simp only [placeAll] at placed
    split at placed
    · rename_i next placedStep
      obtain ⟨kept, nextBound⟩ := weighted_place width values live next step bound placedStep
      have length : (values ++ step.values values).length = values.length + 2 := by
        simp [Compress.values]
      rw [compressed, ih _ _ _ nextBound (length ▸ placed), kept]
    · simp at placed

/-- The input wires, numbered from `first`, each with its column. -/
def inputWires (first : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | column :: rest => (first, column) :: inputWires (first + 1) rest

/-- The wires of an output row, each with its position, from `position`
on. A position with no wire holds zero. -/
def rowWires (position : Nat) : List (Option Nat) → List (Nat × Nat)
  | [] => []
  | none :: rest => rowWires (position + 1) rest
  | some wire :: rest => (wire, position) :: rowWires (position + 1) rest

/-- The wires of every output row. -/
def outputWires : List (List (Option Nat)) → List (Nat × Nat)
  | [] => []
  | row :: rest => rowWires 0 row ++ outputWires rest

/-- The value of one output row, with a missing wire reading as zero. -/
def outputRowValue (values : List Bool) (position : Nat) :
    List (Option Nat) → Nat
  | [] => 0
  | wire :: rest =>
    2 ^ position * (wire.map fun wire => (values.getD wire false).toNat).getD 0 +
      outputRowValue values (position + 1) rest

/-- A tree of compressors as placed: the column of each input wire, the
compressors in an order in which each follows what it uses, and the wire
at each position of each output row. Compressor `i` makes wires
`inputs + 2 * i` and the next. -/
structure CompressionRecord where
  width : Nat
  columns : List Nat
  steps : List Compress
  rows : List (List (Option Nat))
  deriving Repr, DecidableEq

/-- Whether every wire is used exactly once at its own weight: each input
and each compressor output is taken by one compressor of its column or
sits at the position of its column in one output row, and nothing else
does. -/
def CompressionRecord.certified (record : CompressionRecord) : Bool :=
  match placeAll record.width record.columns.length (inputWires 0 record.columns)
      record.steps with
  | some final => final.isPerm (outputWires record.rows)
  | none => false

theorem inputWires_bound :
    ∀ (columns : List Nat) (first : Nat), ∀ wire ∈ inputWires first columns,
      wire.1 < first + columns.length := by
  intro columns
  induction columns with
  | nil => intro _ wire h; simp [inputWires] at h
  | cons column rest ih =>
    intro first wire h
    simp only [inputWires, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih (first + 1) wire h
      simp only [List.length_cons]
      omega

theorem weighted_perm (values : List Bool) {a b : List (Nat × Nat)} (same : a.Perm b) :
    weighted values a = weighted values b :=
  (same.map _).sum_nat

/-- The output rows of a certified tree add up to the weighted total of its
inputs, as far as the width can hold: at every width, for every number and
arrangement of rows, and whatever compressors are placed where. -/
theorem CompressionRecord.keeps_sum (record : CompressionRecord)
    (certified : record.certified = true) (inputs : List Bool)
    (sized : inputs.length = record.columns.length) :
    weighted (compressed inputs record.steps) (outputWires record.rows) % 2 ^ record.width =
      weighted inputs (inputWires 0 record.columns) % 2 ^ record.width := by
  simp only [CompressionRecord.certified] at certified
  split at certified
  · rename_i final placed
    have bound : ∀ wire ∈ inputWires 0 record.columns, wire.1 < inputs.length := by
      intro wire h
      have := inputWires_bound record.columns 0 wire h
      omega
    rw [← weighted_placeAll record.width record.steps inputs _ final bound (sized ▸ placed),
      weighted_perm _ (List.isPerm_iff.mp certified)]
  · simp at certified

/-- The weighted wires of one row are its value as a number, including
zeroes where the record has no wire. -/
theorem weighted_rowWires (values : List Bool) (position : Nat) :
    ∀ (row : List (Option Nat)),
      weighted values (rowWires position row) = outputRowValue values position row := by
  intro row
  induction row generalizing position with
  | nil => simp [rowWires, outputRowValue, weighted]
  | cons wire rest ih =>
    cases wire with
    | none =>
      simp only [rowWires, outputRowValue, Option.map_none, Option.getD_none]
      exact (ih (position + 1)).trans (by simp)
    | some wire =>
      simp only [rowWires, outputRowValue, Option.map_some, Option.getD_some]
      rw [weighted_cons, ih (position + 1)]

/-- The total of the output rows is the sum of the numbers they hold. -/
theorem weighted_outputWires (values : List Bool) (rows : List (List (Option Nat))) :
    weighted values (outputWires rows) =
      (rows.map fun row => outputRowValue values 0 row).sum := by
  induction rows with
  | nil => rfl
  | cons row rest ih =>
    rw [outputWires, weighted_append, weighted_rowWires, ih]
    rfl

/-- The rows named by a compression record, read as numbers, keep the
weighted total of its input bits, at every width. -/
theorem CompressionRecord.keeps_sum_rows (record : CompressionRecord)
    (certified : record.certified = true) (inputs : List Bool)
    (sized : inputs.length = record.columns.length) :
    (record.rows.map fun row =>
      outputRowValue (compressed inputs record.steps) 0 row).sum % 2 ^ record.width =
      weighted inputs (inputWires 0 record.columns) % 2 ^ record.width := by
  rw [← weighted_outputWires]
  exact record.keeps_sum certified inputs sized

/-- A two-row compression record, read as two output numbers, preserves
the sum of its input bits modulo two to its width, at every width. -/
theorem CompressionRecord.keeps_two_rows (record : CompressionRecord)
    (certified : record.certified = true) (inputs : List Bool)
    (sized : inputs.length = record.columns.length)
    (first second : List (Option Nat))
    (rows : record.rows = [first, second]) :
    (outputRowValue (compressed inputs record.steps) 0 first +
      outputRowValue (compressed inputs record.steps) 0 second) % 2 ^ record.width =
      weighted inputs (inputWires 0 record.columns) % 2 ^ record.width := by
  rw [← record.keeps_sum_rows certified inputs sized, rows]
  simp

/-- If the inputs of a certified compression record add up to `product`,
its two output rows do too, at every width. -/
theorem CompressionRecord.keeps_product (record : CompressionRecord)
    (certified : record.certified = true) (inputs : List Bool)
    (sized : inputs.length = record.columns.length)
    (product : Nat)
    (inputIsProduct :
      weighted inputs (inputWires 0 record.columns) % 2 ^ record.width =
        product % 2 ^ record.width)
    (first second : List (Option Nat))
    (rows : record.rows = [first, second]) :
    (outputRowValue (compressed inputs record.steps) 0 first +
      outputRowValue (compressed inputs record.steps) 0 second) % 2 ^ record.width =
      product % 2 ^ record.width := by
  rw [record.keeps_two_rows certified inputs sized first second rows]
  exact inputIsProduct

/-- Add the output rows of a certified compression record to get the
product that its input bits add up to, at every width. -/
theorem CompressionRecord.output_adds_product (record : CompressionRecord)
    (certified : record.certified = true) (inputs : List Bool)
    (sized : inputs.length = record.columns.length)
    (product : Nat)
    (inputIsProduct :
      weighted inputs (inputWires 0 record.columns) % 2 ^ record.width =
        product % 2 ^ record.width)
    (first second : List (Option Nat))
    (rows : record.rows = [first, second]) :
    BitVec.ofNat record.width (outputRowValue (compressed inputs record.steps) 0 first) +
      BitVec.ofNat record.width (outputRowValue (compressed inputs record.steps) 0 second) =
      BitVec.ofNat record.width product := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [← Nat.add_mod]
  exact record.keeps_product certified inputs sized product inputIsProduct first second rows

end RohdHcl.Spec
