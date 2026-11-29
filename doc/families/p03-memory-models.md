# P03: Memory and Storage

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Branch:** `hcl-memory-models`  
**Requires:** `main`, which includes P00, P01, and P02.

## Delivery status

The standalone delivery branch `hcl-memory-models` starts from `origin/main`
(`72bf5051d`) and contains every P03 module with its focused regressions,
public exports, and memory documentation. It has no dependency on a later
family. To keep that boundary:

- `SramScanAssociativeMemoryCore`, `AssociativeInvalidator`, and
  `KvCacheBlockTableCore` are protocol-neutral action cores. Their ready/valid
  shells (`SramScanAssociativeMemory`, `ReadyValidAssociativeInvalidator`,
  `KvCacheBlockTable`) belong to P04 and wrap the cores.
- `InFlightWindowCore`, `TagRelease`, the `IndexAllocator` contract, and
  `ProtectedPartialWritePolicy` moved into P03 because P03 modules need them;
  their former libraries on this branch re-export them.
- `BankAddressMapper` replaces the separate bank and row calculations in
  `MemoryBankAdmission` and `BankedSynchronousMemory`.
- Model-backed FIFO storage, its behavioral exports and images, its benchmark
  cases, and the benchmark report are delivered with the other memory backings.
  Ready/valid and credit FIFO wrappers remain with P04 and P05.
- The P02 review patterns apply: synchronous memories and their adapters keep
  a declared word schema with widths derived from ports, payloads sharing
  storage or selection are checked pairwise at construction, definition names
  use `schemaQualifiedDefinitionName`, and `MemoryPortArbiter`,
  `MemoryIndexAllocator`, and `FreeIndexQueue` wrap protocol-neutral cores.
  Their configurators are registered with an action-core or ready/valid
  `ConfiguratorBoundary`, and native SystemC harness tests are gated by
  `canRunSystemC` so the Native Backends job selects them.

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
are included in `communication-components`, not in `P01_compute`.
They extend the existing foundation instead of adding parallel memory engines:

- finite register-file and synchronous-memory behavioral Verilog/SystemC
  backends, portable sparse storage, and storage/execution images;
- implementation-independent `CsrBlockBinding` and `CsrSoftwareBlock`, with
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
FIFO transport wrappers and tagged-control consumers remain P04, P05, and P08
work.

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
| `memory/access` | `BankAddressMapper`, `IndexedMemoryWriteBypass`, `MemoryBankAdmission`, `MemoryFrontBuffer`, `MemoryPortArbiter`, `OutstandingRequestLimiter`, `ReadResponseBuffer`, `ReadResponseTracker` |
| `memory/allocation` | `FreeIndexQueue`, `MemoryIndexAllocator` |
| `memory/associative` | `AssociativeInvalidator`, `ExternalAssociativeMemory`, `SramScanAssociativeMemoryCore`, `SynchronousParallelAssociativeMemory` |
| `memory/associative` (P00 baseline) | `AssociativeMatchSelector` |
| `flow_control/control` | `InFlightWindowCore` |
| `memory/cache` | `HeadMetadataCache`, `KvCacheBlockTableCore`, `SetAssociativeCacheSidecars` |
| `memory/contracts` | `SynchronousMemory`, `SynchronousRegisterFile` |
| `memory/csr` | `CsrSoftwareBlock` (constructed through `CsrBlockBinding`) |
| `memory/sequential` | `CircularWindowPayloadMemory`, `SlidingWindow`, `TappedDelayLine` |
| `memory/storage` | `BankedSynchronousMemory`, `ExternalRegisterFile`, `MultiPortSynchronousMemory`, `SynchronousReadOnlyMemory`, `TrueDualPortSynchronousMemory` |
| `models/memory` | `HashTableCamModel`, `SynchronousMemoryModelFunctor` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
