# P01: Compute Primitives (Development Plan)

**Branch:** `P01_compute` (`hcl-compute-primitives` delivery family)

**Requires:** `main` (merged foundation)

This page tracks development scope, not the permanent component hierarchy.
Usage guidance from the `P01_compute` plan at `c5a80bb5f` is integrated into the
topic documents linked from [doc/README.md](../README.md).

## Delivery Scope

The tranche covers arithmetic and numeric conversion, binary/finite-field
operations, recurrence and PRBS, bit selection, encodings, and clocking
primitives. It includes both new components and existing foundation components
used by later work; its catalog size is not a count of introductions.

The [module partition](../communication/module_branch_partition.csv) and
[post-rebase checkpoint](../communication/module_branch_plan.md#p01-delivery-checkpoint-after-rebasing)
record assignments and the earlier delivery/test snapshot. Recheck test gaps
against the branch being merged rather than treating that snapshot as current
API documentation.

8b/10b remains deferred until a communication use case requires it. It is not a
prerequisite for the compute datapaths or an implemented P01 codec.

## Component Catalog

Use the permanent topic catalog and guides rather than duplicating API lists
and selection rules here:

| Topic | Canonical documentation |
| --- | --- |
| Accumulation, rounding, overflow, and conversions | [Arithmetic index](../README.md#arithmetic) and [arithmetic primitives](../components/arithmetic_primitives.md) |
| Direct and ready/valid divider composition | [Divider control interfaces](../components/divider.md#choosing-a-control-interface) |
| Multiplication and valid-only pipelines | [Integer multiplication](../components/multiplier.md) |
| Binary fields, transforms, LFSRs, PRBS, and signatures | [Binary math](../components/binary_math.md) |
| Classification, comparison, and explicit-J alignment | [Floating point](../components/floating_point.md#floating-point-classification-and-comparison) |
| First-match selection, popcount, and scatter | [Bit operations](../components/bit_operations.md) |
| Configurable prefix scans | [Prefix networks](../components/parallel_prefix_operations.md) |
| Gray, thermometer, one-hot, and priority conversion | [Encoding index](../README.md#encodings) |
| Clock enable and crossing limitations | [Clocking index](../README.md#clocking) |

## Updating This Plan

Follow [component design and ownership](../../CONTRIBUTING.md#component-design-and-ownership)
and the [integration checklist](../../CONTRIBUTING.md#adding-a-new-component).
Maintain the delivery inventory while this plan is active. Put lasting usage,
compatibility, and construction guidance in the linked topic docs before
merging or retiring the plan.
