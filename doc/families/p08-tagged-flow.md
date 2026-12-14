# P08: Tagged Flow

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Status:** Merged into `main` with P06 from `hcl-dataflow-tagged`.

**Requires:** `main` (merged P00 through P06)

Use this family for multiple in-flight operations that need identity, dependency tracking, allocation, issue, completion, retirement, replay, or recovery. Tagged components retain protocol-visible lifecycle state rather than acting as generic transport wrappers.

## Choosing components

- Use allocation and state components to create, translate, and track resource or generation-qualified tags.
- Use scheduling and memory components to control issue, dependency, load/store, and ordering behavior.
- Use completion and recovery components to retire work, detect stale responses, and restore state after speculation.

## Cores and shells

Each stateful shell attaches a protocol-neutral core that a scheduled parent
can drive directly; the
[guide](../components/tagged_flow.md#cores-and-shells) lists every pair with
its actions. `ReadyValidRecoverySequencer` attaches the existing
`ScheduledSerializerEngine` and needs no core of its own. The plain name
`SharedMultiQueue` is the functor-selected ready/valid interface, so its core
is `SharedMultiQueueCore`.

## Simulation storage choices

The memory-model migration enables optional `storageImplementation` choices
for existing index pools, completion/metadata/lifecycle/scoreboard tables,
rename and checkpoint banks, order windows, and scheduling state. Select
`registerFileModelFunctor` where that component exposes the backing seam;
the shared helper and models belong to P03, while lifecycle and arbitration
logic stay in P08.

Omitting the storage override preserves the component's normal construction.
Model-backed state is not a promise of whole-component SystemC or Verilog
behavioral export. See [behavioral models](../components/behavioral_models.md)
for the supported substitution boundaries. No experimental processor top or
OOO-specific testbench is part of this import.

## Start here

- [Tagged flow guide](../components/tagged_flow.md)
- [Flow-control source](../../lib/src/flow_control/tagged/)
- [Ready/Valid guide](../components/ready_valid.md)
- [Protocol composition guide](../components/protocol_composition.md)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `flow_control/ready-valid/control` | `ReadyValidBufferedResponseRetirement`, `ReadyValidResponseRetirementGate` |
| `flow_control/ready-valid/queues` | `ReadyValidCachedHeadSharedMultiQueue`, `ReadyValidFifoIdTracker`, `ReadyValidSharedMultiQueue`, `ReadyValidSynchronousCachedHeadSharedMultiQueue` |
| `flow_control/tagged/allocation` | `BankedIndexPool`, `CachedHeadSharedMultiQueueCore`, `MultiIndexPool`, `MultiPoolLaneAllocationPlan`, `PrefetchedIndexPool`, `ReadyValidBankedIndexPool`, `ReadyValidIndexPool`, `ReadyValidLaneTagAllocator`, `ReadyValidMultiIndexPool`, `ReadyValidMultiResourceAllocationBoundary`, `ReadyValidPrefetchedIndexPool`, `ReadyValidTagAllocator`, `ReadyValidTagTranslator`, `SharedMultiQueueCore` |
| `flow_control/tagged/completion` | `GroupedCompletionTracker`, `MultiRetirementSelector`, `MultiTaggedCompletionTable`, `PreciseCommitEffectGate`, `PreciseStoreCommitBoundary`, `ReadyValidAtomicCommitBoundary`, `ReadyValidCompletionIdentityValidator`, `ReadyValidGroupedCompletionTracker`, `ReadyValidMultiRetirementSelector`, `ReadyValidMultiTaggedCompletionTable`, `ReadyValidOrderWindowRetirementAdapter`, `ReadyValidRetirementSelector`, `ReadyValidTaggedCompletionBuffer`, `ReadyValidTaggedJoin`, `RetirementSelector`, `TaggedCompletionBuffer` |
| `flow_control/tagged/memory` | `ByteMaskedStoreForwarder`, `ConservativeLoadStoreQueue`, `ExternallyAllocatedLoadStoreState`, `LoadStoreQueuePolicy`, `MemoryAddressMatcher`, `MemoryViolationDetector`, `OlderStoreMaskTracker`, `OutOfOrderMemoryRecoveryEpochGuard`, `OutOfOrderMemoryReplayReferenceRelease`, `OutOfOrderMemoryTransportBoundary`, `ReadyValidConservativeLoadStoreQueue`, `ReadyValidExternallyAllocatedLoadStoreState`, `ReadyValidLoadStoreIssueBoundary`, `ReadyValidTaggedReplayBuffer`, `StoreForwardSelector`, `StoreSetPredictor`, `TaggedReplayBuffer` |
| `flow_control/tagged/payloads` | `AtomicDispatchCoordinator`, `ReadyValidRewindableOrderWindow`, `RewindableOrderWindow` |
| `flow_control/tagged/recovery` | `GenerationTaggedReferenceValidator`, `GenerationalTagObservationBridge`, `IndexedRecoveryEventDecorator`, `MultiTagGenerationTracker`, `PhasedRecoveryCoordinator`, `ReadyValidRecoveryContextLatch`, `ReadyValidRecoverySequencer`, `ReadyValidRenameUndoLog`, `RecoveryParticipantAcknowledgmentBoundary`, `RegisteredGenerationalTagObservationBridge`, `RenameCheckpointBank`, `RenameMap`, `RenameUndoLog`, `SpeculationTagManager`, `TagGenerationTracker` |
| `flow_control/tagged/scheduling` | `AgeMatrixSelector`, `AgeMatrixTracker`, `DependencyTracker`, `MultiAgeMatrixTracker`, `MultiIssueQueue`, `ProducerDependencyMatrix`, `ReadyValidCompressedRetirementSelector`, `ReadyValidIssueQueue`, `ReadyValidMultiIssueQueue`, `ReadyValidResourceClassifier`, `ReadyValidResourceTracker`, `ResourceClassifier`, `ResourceSelectionEncoder`, `WrappingAgeMask`, `WrappingAgeSelector` |
| `flow_control/tagged/state` | `MultiLifecycleTracker`, `MultiMetadataTable`, `MultiScoreboard`, `PhysicalRegisterState`, `ReadyValidMultiLifecycleTracker`, `ReadyValidMultiMetadataTable`, `ReadyValidMultiScoreboard`, `ReadyValidPhysicalRegisterState`, `Scoreboard`, `TaggedLifecycleTracker` |
| `memory/associative` | `ReferenceCountedAssociativeTable` |
| `memory/miss-status` | `CombinationalMissStatusTable`, `MissStatusTable`, `MissStatusTableController` |
| `memory/tagged-state` | `CombinationalTaggedStateTable`, `TaggedStateTable` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
