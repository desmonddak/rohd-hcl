# P03: Memory and Storage

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Status:** Merged into `main` with P04 and P05 in #355; the bounded-probe CAM and nonblocking cache followed in #364.

## Delivery status

The P03 memory work was merged into `main` together with P04 and P05. The
partition records the delivered components and the `HashTableCamModel`
follow-up. The new reference models bounded placement and insertion failure
rather than duplicating the generic associative lookup model. Key boundaries are:

- A memory core keeps the plain name and its shell is named for its protocol.
  `MemoryIndexAllocator`, `FreeIndexQueue`, `MemoryPortArbiter`,
  `SynchronousScanAssociativeMemory`, `AssociativeInvalidator`, and
  `KvCacheBlockTable` are protocol-neutral action cores, and P03 carries the
  `ReadyValid…` shell of each. The shells attach their boundaries with the
  ready/valid attachment policies; see the
  [combined P04/P05 delivery](../communication/module_branch_plan.md#p04-and-p05-combined-delivery)
  for the names these replaced. The action that consumes a core's result is
  a `StaticOrRuntimeParameter`, so a scheduled consumer generates a core
  without retention.
- `InFlightWindowCore`, `TagRelease`, the `IndexAllocator` contract, and
  `ProtectedPartialWritePolicy` moved into P03 because P03 modules need them;
  their former libraries on this branch re-export them.
- `BankAddressMapper` replaces the separate bank and row calculations in
  `MemoryBankAdmission` and `BankedSynchronousMemory`.
- Model-backed FIFO storage, its behavioral exports and images, its benchmark
  cases, and the benchmark report are delivered with the other memory backings.
  Ready/valid and credit FIFO wrappers are owned by P04 and P05 and were
  merged in the same delivery.
- The P02 review patterns apply: synchronous memories and their adapters keep
  a declared word schema with widths derived from ports, payloads sharing
  storage or selection are checked pairwise at construction, RTL definition
  labels identify relevant hardware choices rather than serialized schemas,
  and the memory shells wrap protocol-neutral cores.
  Their configurators are registered with an action-core or ready/valid
  `ConfiguratorBoundary`, and native SystemC harness tests are gated by
  `canRunSystemC` so the Native Backends job selects them.
- `NonblockingCache` and `CacheMissRefillTable` implement a single-client
  hit-under-miss cache and tagged refill tracking. Same-line misses merge up
  to a configured bound; responses can overtake. These experimental components
  do not implement coherence or a multi-client fabric. See the
  [nonblocking cache contract](../components/associative_memory.md#nonblocking-transactional-cache).

Use this family when a design extends the P00 memory foundation with a new
addressed-storage policy, memory access composition, specialized backing, or
software-model binding. P03 owns memory-domain extensions; P00 remains
authoritative for the base contracts, associative/CAM implementations, cache
engine, replacement policies, CSR implementation, storage state, and
behavioral memory model.

## Choosing components

- Start from P00 `Memory`, `MemoryArray`, `RegisterFile`, `InferredSram`, and
  their functors; do not recreate their contracts or implementations.
- Build cache metadata and sidecars on P00 cache transaction/scheduler and
  replacement-policy APIs.
- Build associative extensions on P00 `AssociativeMemoryContract` and
  `AssociativeMemoryFunctor`.
- Use P00 `MemoryModel` images, sparse state, and state transactions; add only
  model bindings or adapters that P00 does not already provide.

## P00 foundation

P00 already provides the base implementation and public exports for:

- associative memory, CAM, parallel matching, contracts, and software/SystemC
  models;
- cache engines, behavioral cache scheduling, serialized-cache support, and
  transaction contracts;
- behavioral storage, memory state transactions, replacement policies, CSR,
  storage arrays, register files, inferred SRAM, and the portable
  `MemoryModel`.

These are dependencies of P03, not components to reimplement or reassign.
`AssociativeMatchSelector` also exists unchanged on main; its partition row is
retained as a `Baseline` dependency reference, not a new P03 implementation.

## Imported memory-model extensions

The reusable memory-modeling changes from `ooo_experiments` at `470f9758c`
are included in the merged P03 baseline, not in `P01_compute`.
They extend the existing foundation instead of adding parallel memory engines:

- finite register-file and synchronous-memory behavioral Verilog/SystemC
  backends, portable sparse storage, and storage/execution images;
- implementation-independent `CsrBlockBinding` and `CsrBlockModel`, with
  frontdoor/backdoor behavior and portable CSR state;
- parallel associative and concurrent behavioral-cache backend/image support;
- explicit sparse backing choices for generalized multi-port, true-dual-port,
  and synchronous read-only memory; and
- shared register-file backing helpers for later-family storage consumers.

Use the [behavioral-model guide](../components/behavioral_models.md) to select a
supported backend. Behavioral Verilog is simulation-only, and SystemC support
does not automatically imply behavioral Verilog or whole-hierarchy support.
The concurrent behavioral cache is not a cycle-equivalent replacement for
every cache controller. FIFO payload backing is part of this P03 shared scope;
FIFO transport wrappers belong to P04 and P05; tagged-control consumers remain
P08 work.

## Start here

- [Memory guide](../components/memory.md)
- [Using memory models](../components/behavioral_models.md#using-memory-models)
- [Backend capabilities and supported substitutions](../components/behavioral_models.md#current-substitution-boundaries)
- [Memory backend benchmarks](../benchmarks/memory_backends.md)
- [Memory source](../../lib/src/memory/)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `memory/access` | `BankAddressMapper`, `IndexedMemoryWriteBypass`, `MemoryBankAdmission`, `MemoryReadResponseBuffer`, `MemoryPortArbiter`, `OutstandingRequestLimiter`, `ReadyValidMemoryPortArbiter`, `SingleEntryMemoryReadResponseBuffer`, `ReadResponseTracker`, `SubwordAccess` |
| `memory/allocation` | `FreeIndexQueue`, `MemoryIndexAllocator`, `ReadyValidFreeIndexQueue`, `ReadyValidMemoryIndexAllocator` |
| `memory/associative` | `AssociativeInvalidator`, `ExternalAssociativeMemory`, `ReadyValidAssociativeInvalidator`, `ReadyValidAssociativeMemory`, `ReadyValidSynchronousScanAssociativeMemory`, `SynchronousScanAssociativeMemory`, `SynchronousParallelAssociativeMemory` |
| `memory/associative` (P00 baseline) | `AssociativeMatchSelector` |
| `flow_control/control` | `InFlightWindowCore` |
| `memory/cache` | `CacheMissRefillTable`, `HeadMetadataCache`, `KvCacheBlockTable`, `NonblockingCache`, `ReadThroughCache`, `ReadyValidKvCacheBlockTable`, `SetAssociativeCacheSidecars` |
| `memory/contracts` | `SynchronousMemory`, `SynchronousRegisterFile` |
| `memory/csr` | `CsrBlockModel` (constructed through `CsrBlockBinding`) |
| `memory/sequential` | `CircularWindowPayloadMemory`, `SlidingWindow`, `TappedDelayLine` |
| `memory/storage` | `BankedSynchronousMemory`, `ExternalRegisterFile`, `MultiPortSynchronousMemory`, `SynchronousReadOnlyMemory`, `TrueDualPortSynchronousMemory` |
| `models/memory` | `HashTableCamModel` (bounded-probe Dart reference) |

`synchronousMemoryModelFunctor` is a shared backing-selection functor, not a
Module; it is recorded separately in the partition.

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
