-- Copyright (C) 2026 Intel Corporation
-- SPDX-License-Identifier: BSD-3-Clause
--
-- PipelineTiming.lean
-- Exact sample alignment for scheduled core composition.
--
-- 2026 December 21
-- Author: ROHD-HCL contributors

import Rohd.Core

namespace RohdHcl.Spec

/-- Every sample is observed at exactly the declared offset. All times
count the same advancing edges in a reset-free schedule. -/
def ArrivesAfter (latency : Nat) (source : Nat → Input) (observed : Nat → Output)
    (compute : Input → Output) : Prop :=
  ∀ t, observed (t + latency) = compute (source t)

theorem ArrivesAfter.serial
    {source : Nat → Input} {middle : Nat → Middle} {observed : Nat → Output}
    {f : Input → Middle} {g : Middle → Output}
    (first : ArrivesAfter left source middle f) (second : ArrivesAfter right middle observed g) :
    ArrivesAfter (left + right) source observed (g ∘ f) := by
  intro t
  rw [← Nat.add_assoc, second]
  exact congrArg g (first t)

/-- Data and sidebands with equal latency refer to the same input sample. -/
theorem ArrivesAfter.zip
    {source : Nat → Input} {data : Nat → Data} {sideband : Nat → Sideband}
    {f : Input → Data} {g : Input → Sideband}
    (payload : ArrivesAfter latency source data f)
    (control : ArrivesAfter latency source sideband g) :
    ArrivesAfter latency source (fun t => (data t, sideband t))
      (fun input => (f input, g input)) := by
  intro t
  exact Prod.ext (payload t) (control t)

end RohdHcl.Spec
