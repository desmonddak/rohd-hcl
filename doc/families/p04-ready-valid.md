# P04: Ready/Valid Transport

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Branch:** `hcl-ready-valid`  
**Requires:** `main` (merged P00 foundation), `P01`, `P02`, `P03`

Use this family when a producer and consumer share a clock and the producer
must be backpressured by the consumer. P00 provides the base Ready/Valid
transport, buffers, queues, and FIFO core; P04 owns protocol-specific
extensions and Ready/Valid shells around protocol-neutral cores.

## Choosing components

- Start with `ReadyValidQueue` for elastic buffering; choose policy and storage explicitly.
- Use adapters only when converting a real boundary, and keep the contract variant visible at the boundary.
- Use muxes, forks, switches, and queues when arbitration, ordering, or fan-out is the component behavior.
- Use [quiescing and recovery](../components/ready_valid.md#quiescing-and-recovery) when accepted work or shared state must be drained, cancelled, or restored; ordinary stalls need only backpressure.

## Model-backed FIFO composition

The imported memory-model work adds optional payload backing to the existing
`Fifo`, `AsyncFifo`, and `FifoCoreFunctor` rather than separate transport
implementations. Default construction remains RTL. Explicit model selection
reuses P03 memory support while retaining FIFO action, pointer, and
synchronizer behavior. Supported configurations expose execution snapshots and
behavioral Verilog/SystemC replay; consult the
[FIFO guide](../components/fifo.md#software-backed-storage) and
[async FIFO guide](../components/async_fifo.md) for restrictions.

These are P04 extensions of the merged FIFO foundation, not new FIFO module
introductions or P01 compute requirements.

## Start here

- [Ready/Valid guide](../components/ready_valid.md)
- [Transport architecture](../communication/protocol_wrapper_migration.md)
- [Ready/Valid source](../../lib/src/flow_control/ready_valid/)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `arithmetic/multiplication` | `ReadyValidCarrySaveMultiplier` |
| `flow_control/arbitration` | `BipartiteArbiter`, `GroupedBipartiteArbiter`, `IterativeBipartiteArbiter`, `MaskRoundRobinArbiter`, `OrderedBipartiteCapacityArbiter`, `RotateRoundRobinArbiter`, `RoundRobinArbiter` |
| `flow_control/control` | `CountedQueue`, `FramedResourceOwner`, `InFlightWindowCore`, `QueueBank`, `RamLifo`, `RecoveryBarrier`, `RecoveryParticipantBoundary`, `StorageQueue` |
| `flow_control/ready-valid/adapters` | `ReadyOnlyToReadyValidAdapter`, `ReadyValidBufferedMetadataAdapter`, `ReadyValidMetadataAdapter`, `ReadyValidToValidOnlyAdapter`, `ValidOnlyToReadyValidDropAdapter` |
| `flow_control/ready-valid/buffers` | `ReadyValidSkidBuffer` |
| `flow_control/ready-valid/cdc` | `ReadyValidAsyncFifo` |
| `flow_control/ready-valid/control` | `ReadyValidFramedResourceOwner`, `ReadyValidOrderedChannelGate`, `ReadyValidOutstandingWindow`, `ReadyValidQuiesceGate`, `ReadyValidRecoveryBarrier`, `ReadyValidResponseRetirementGate` |
| `flow_control/ready-valid/payloads` | `CompactedLaneRetentionBuffer` |
| `flow_control/ready-valid/queues` | `ReadyValidCountedQueue`, `ReadyValidFifo`, `ReadyValidFifoIdTracker`, `ReadyValidQueueBank`, `ReadyValidStorageQueue`, `ReadyValidSynchronousPrefetchedCountedQueue`, `ReadyValidThermometerPopFifo` |
| `flow_control/ready-valid/routing` | `ReadyValidBroadcastFork`, `ReadyValidCrossbar`, `ReadyValidDemux`, `ReadyValidFrameLockingRoundRobinMux`, `ReadyValidFrameSwitch`, `ReadyValidJoin`, `ReadyValidPolicyMux`, `ReadyValidPriorityMux`, `ReadyValidRoundRobinMux`, `ReadyValidSelectiveFork`, `ReadyValidSwitch` |
| `flow_control/ready-valid/stacks` | `ReadyValidLifo`, `ReadyValidRamLifo` |
| `flow_control/storage` | `Lifo` |
| `flow_control/ready-valid/transport` | `ValidOnlyDelay` |
| `memory/access` | `ReadyValidInOrderWriteCoalescingBuffer` |
| `memory/associative` | `ReadyValidAssociativeInvalidator`, `ReadyValidAssociativeMemory` |
| `inference/memory` | `ReadyValidKvCacheBlockTable` |
| `inference/routing` | `ReadyValidTensorTileMulticast`, `ReadyValidTensorTileTranspose` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
