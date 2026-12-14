# P02: Inference Foundation

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Status:** Merged into `main` in #347 and #348.

Use this family for fixed-point attention, tensor movement, scratchpads,
tiling, multicast, layout transforms, and vector reductions. Inference cores
select backing functors from the merged main foundation (P00) or expose
protocol-neutral actions. The original delivery branch started from `main`
with P00 and P01; P03 memory extensions and P04 transport shells have since
also been merged into `main`.

## Delivery notes

The delivery branch keeps the public inference guide and runnable attention
engine, not this plan or the partition CSV. The standalone validation pass
had 161 passing tests, including Icarus checks, and skipped two optional
Gemmini reference comparisons. The subsequent attention example passed its
focused simulation and Icarus compile regression.

Main now requires ROHD 0.7.6 and deprecates the superseded payload comparison
helpers. Later-family components still using those helpers should migrate to
the ROHD APIs while preserving renamed-clone and packed-bridge semantics.
Keep HCL-specific protocol policies in HCL; generated RTL labels identify
relevant hardware choices, not payload schemas.

## Choosing components

- Use attention and softmax components for fixed-point attention datapaths and row engines.
- Use tensor DMA, scratchpad, tile, layout, and multicast components to move and organize tensor data.
- Use address-generation components when managing bounded inference state and
  requests.
- Select scratchpad backing through main's memory-array factories rather than
  depending on P03 banked synchronous memory.

## Start here

- [Inference source](../../lib/src/inference/)
- [Ready/Valid guide](../components/ready_valid.md)
- [Memory guide](../components/memory.md)
- [Serialization guide](../components/serialization.md)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `arithmetic/conversion` | `DynamicNumericNarrowing` |
| `dataflow/layout` | `SystolicMatrixTranspose`, `TypedStaticPermutation` |
| `dataflow/selection` | `Extrema` |
| `dataflow/serialization` | `ReadyValidDepacketizer`, `ReadyValidPacketizer`, `ScheduledDeserializerEngine`, `ScheduledSerializerEngine` |
| `flow_control/arbitration` | `Arbiter`, `PolicyArbiter`, `PriorityArbiter`, `StatefulArbiter` |
| `flow_control/control` | `PolicyMuxCore`, `SelectiveForkCore` |
| `inference/` | `Exp2Approximation`, `FixedPointApproximation`, `FixedPointAttention`, `FixedPointAttentionRowEngine`, `GroupScaleApply`, `GroupedQueryAttentionTileDistributor`, `MixedPrecisionDotProduct`, `OnlineSoftmaxMerge`, `OnlineSoftmaxNormalize`, `OnlineSoftmaxUpdate`, `OnlineSoftmaxWeightedMerge`, `OnlineSoftmaxWeightedUpdate`, `PoolingWindowSequencer`, `ReciprocalApproximation`, `ReciprocalSqrtApproximation`, `RmsNorm`, `ScratchpadFixedPointAttention`, `TensorAccumulatingMemoryBank`, `TensorDmaEngine`, `TensorMaskedSramBank`, `TensorScratchpad`, `TensorStridedAddress`, `TensorStridedAddressGenerator`, `TensorTileIterator`, `TensorTileMulticastCore`, `TensorTileTiler`, `TensorTileTranspose`, `TensorTileUntiler`, `VectorReduce` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
