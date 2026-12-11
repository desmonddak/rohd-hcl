# P06: Dataflow

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Status:** Merged into `main` with P08 from `hcl-dataflow-tagged`.

**Requires:** `main` (merged P00 through P05)

Use this family to reshape, order, select, reduce, packetize, or serialize data. P02 carries the narrow layout and serialization closure needed by inference; P06 owns the remaining general dataflow family.

## Choosing components

- Use layout, ordering, selection, and reduction components to transform a data shape without choosing a transport protocol.
- Use serializers and deserializers for framed or element streams; select direct, Ready/Valid, credit, or mixed variants at the boundary.
- Keep payload shape and codec choices explicit when working with typed arrays and packed/unpacked views.

## Start here

- [Layout and framing guide](../components/layout.md)
- [Serialization guide](../components/serialization.md)
- [Protocol composition guide](../components/protocol_composition.md)
- [Dataflow source](../../lib/src/dataflow/)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `dataflow/layout` | `BlockInterleaver`, `LaneCompactor`, `PackedLanePacker`, `PackedLaneUnpacker`, `ReadyValidBlockInterleaver`, `ReadyValidFramedLaneCompactor`, `ReadyValidLaneCompactor`, `ScheduledLaneCompactor`, `ScheduledPermutationEngine`, `SelectablePermutation`, `StaticPermutation`, `TypedSelectablePermutation` |
| `dataflow/ordering` | `BitonicSort`, `Sort` |
| `dataflow/selection` | `MinimumAndSecondMinimum` |
| `dataflow/serialization` | `CreditDeserializer`, `CreditSerializer`, `CreditToReadyValidDeserializer`, `CreditToReadyValidSerializer`, `Deserializer`, `ReadyValidCountedLaneWindow`, `ReadyValidDeserializer`, `ReadyValidFragmenter`, `ReadyValidFramePacker`, `ReadyValidFrameUnpacker`, `ReadyValidFramedOffsetCountedLaneAligner`, `ReadyValidReassembler`, `ReadyValidSerializer`, `ReadyValidToCreditDeserializer`, `ReadyValidToCreditSerializer`, `ReadyValidTypedFramePacker`, `ScheduledCountedLaneWindow`, `ScheduledDeserializerCore`, `ScheduledFragmenterEngine`, `ScheduledFrameUnpacker`, `ScheduledFramedLaneAligner`, `ScheduledReassemblerEngine`, `ScheduledSerializerCore`, `ScheduledTypedFramePacker`, `Serializer` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
