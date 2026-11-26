# P02: Inference Foundation

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Branch:** `hcl-inference`  
**Requires:** `main` (merged P00 foundation), `P01`

Use this family for fixed-point attention, tensor movement, scratchpads,
tiling, multicast, layout transforms, and vector reductions. Inference cores
select backing functors from the merged main foundation (P00) or expose
protocol-neutral actions; P03 memory extensions and P04 transport shells
remain outside this branch. P01 supplies the additional compute primitives;
P00 is no longer a separate branch prerequisite.

## Choosing components

- Use attention and softmax components for fixed-point attention datapaths and row engines.
- Use tensor DMA, scratchpad, tile, layout, and multicast components to move and organize tensor data.
- Use address-generation components when managing bounded inference state and
  requests.
- Select scratchpad backing through P00 synchronous-memory functors rather
  than depending on a P03 implementation.

## Start here

- [Inference source](../../lib/src/inference/)
- [Ready/Valid guide](../components/ready_valid.md)
- [Memory guide](../components/memory.md)
- [Serialization guide](../components/serialization.md)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `dataflow/layout` | `TypedStaticPermutation` |
| `dataflow/selection` | `Extrema` |
| `dataflow/serialization` | `ReadyValidDepacketizer`, `ReadyValidPacketizer`, `ScheduledDeserializerEngine`, `ScheduledSerializerEngine` |
| `flow_control/arbitration` | `Arbiter`, `PolicyArbiter`, `PriorityArbiter`, `StatefulArbiter` |
| `flow_control/control` | `PolicyMuxCore`, `SelectiveForkCore` |
| `inference/` | `Exp2Approximation`, `FixedPointApproximation`, `FixedPointAttention`, `FixedPointAttentionRowEngine`, `GroupScaleApply`, `GroupedQueryAttentionTileDistributor`, `MixedPrecisionDotProduct`, `OnlineSoftmaxMerge`, `OnlineSoftmaxNormalize`, `OnlineSoftmaxUpdate`, `OnlineSoftmaxWeightedMerge`, `OnlineSoftmaxWeightedUpdate`, `ReciprocalApproximation`, `ReciprocalSqrtApproximation`, `RmsNorm`, `ScratchpadFixedPointAttention`, `TensorDmaEngine`, `TensorScratchpad`, `TensorStridedAddressGenerator`, `TensorTileIterator`, `TensorTileMulticastCore`, `TensorTileTiler`, `TensorTileTranspose`, `TensorTileUntiler`, `VectorReduce` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
