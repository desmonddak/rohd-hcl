# ROHD-HCL Component Family Plan

This is a development delivery plan, not the public documentation hierarchy.
Use the [component guide and index](../README.md) for usage and
[CONTRIBUTING.md](../../CONTRIBUTING.md) for component contribution workflow.

ROHD-HCL is delivered as a dependency-ordered set of component families built
on the foundation already merged into `main`. See [what remains](#remaining-work)
for the remaining candidates and qualification gaps.
Each branch owns one coherent public responsibility, its direct dependencies,
focused tests, public exports, component configuration, and documentation.
This keeps a branch reviewable without separating a component from the
contracts required to use it.

The [module branch partition](./module_branch_partition.csv) is the
authoritative row-level inventory. It contains 539 assigned module rows,
19 shared-scope records, and two deferred module rows. Family assignments
include existing baseline components; they are not counts of new introductions.
The [family development plans](../families/README.md) track delivery scope and
link to permanent topic documentation.

## Current checkpoint

This comparison uses `upstream/main` at `92975190ca`. P00–P09 are delivered,
including P07 error control from
[intel/rohd-hcl#360](https://github.com/intel/rohd-hcl/pull/360) and the P04
write-coalescing core and ready/valid shell from
[intel/rohd-hcl#362](https://github.com/intel/rohd-hcl/pull/362). The P09
protocol verification delivery from
[intel/rohd-hcl#359](https://github.com/intel/rohd-hcl/pull/359) and the
APB5 parity and AXI5 follow-ups delivered with P07 are also inherited. P09
fabric and NoC components merged in #363, the P03–P05 follow-ups and
nonblocking cache merged in #364, and definition naming was updated in #365.
The [experiment memory-model migration](#experiment-memory-model-migration)
is complete in the merged P03/P08 baseline, not an outstanding branch.

| Status | Module rows | Scope |
| --- | ---: | --- |
| Merged baseline | 535 | Assigned module rows from P00–P09, including the P03–P05 follow-ups and P09 delivery |
| Planned, no implementation of the named module | 4 | Four P09 topology/configuration entries |
| Deferred, unassigned | 2 | [8b/10b encoder and decoder](#deferred-inventory) |

The first two rows total the 539 assigned module rows. Shared-scope records,
including verification and integration work, are counted separately.

## Remaining work

### P09 fabric delivery

The P09 fabric and NoC work merged in #363. It includes the ordered router and
buffered VOQ switch, their action cores, and the components below. For ordinary
destination routing or frame locking, use the existing
[ready/valid switches](../components/ready_valid.md#routing-and-joining).
The delivered components add ownership or scheduling state those switches do not
track; it does not redeliver AMBA verification or add a full AXI fabric.

| Component | Reuse evidence |
| --- | --- |
| `ReadyValidRequestResponseRouter` | Two clients share a queued target, with independently stalled response consumers. The owner stays attached through the final accepted beat; the tests also cover full-slot replacement and reset. |
| `ReadyValidVirtualOutputQueueSwitch` | Two destinations share one input. A full output register slice makes the stalled destination ineligible to win a match; the free destination continues transferring, without a direct external ready-to-valid path. |

Three historical test files were restored from
`safety/communication-components-pre-P00-rebase-20261105` (`0923fc4a1`).
The merged tests include an ordered-router Icarus test and a cycle-by-cycle VOQ
composition test. The partition records their test paths.

The ordered router has an action-driven `RequestResponseRouter` core with
directional attachments in its ready/valid shell. The delivery also
extracts `VirtualOutputQueueSwitch` and `CachedHeadSharedMultiQueueCore`:
the switch schedules explicit services and the storage contract guarantees
that a visible head can be dequeued on the same edge. The ready/valid shell
keeps its two-entry output slices and adapts existing synchronous and custom
storage functors. Direct action and synchronous-refill tests accompany the
existing nested Dart/Icarus stall and flush trace. Refactoring synchronous
storage itself to a protocol-neutral core remains a separate follow-up.

### P09 fabric qualification

| Candidate | Reuse gate |
| --- | --- |
| `ReadyValidCountedSpeedupSwitch` | A 2x2 burst with two words per input and output, banked synchronous storage, and continuously ready outputs delivers four ordered words in one active output cycle versus two cycles for `ReadyValidSwitch`. This measures burst output bandwidth, not end-to-end latency, area, sustained throughput, or a stalled workload. Wider endpoints and two memory banks are required. The test also found and fixed incorrect power-of-two invalid-destination diagnostics. |
| `ReadyValidVirtualChannelRouter` | Two same-clock routers qualify delayed and stalled slot returns and the fix for legacy cancellation epoch wrap. The opt-in `ReadyValidRecoverableVirtualChannelRouter` qualifies partial-packet recovery and VC reuse across three routers and a terminal participant. Broader network traffic, routing, and deadlock freedom remain unqualified. |
| `DimensionOrderedRouteComputer` | Typed coordinates describe a rectangular mesh with XY or YX dimension order. Focused tests cover local delivery, neighbor directions, invalid encodings, and one-position axes. |
| `MeshRouter` and `ReadyValidMeshRouter` | The action core reuses storage and arbitration. Ready/valid independently attaches ingress and egress. Tests cover two adjacent routers, a turn onto the second dimension, contention, slot conservation, and backpressure, including an Icarus replay. Wormhole ownership and broader topology are separate. |

The [counted comparison](../../test/flow_control/ready_valid/routing/counted_speedup_qualification_test.dart),
[two-router qualification](../../test/flow_control/ready_valid/routing/virtual_channel_link_qualification_test.dart),
three-hop recovery, and
[mesh core and composition tests](../../test/flow_control/ready_valid/routing/mesh_router_test.dart)
are part of the merged P09 delivery. They do not establish network-wide
deadlock freedom or qualify every traffic pattern.

#### Lightweight action fabrics

P09 also extracted `Crossbar` and `Switch` beneath the existing
ready/valid APIs. `Crossbar` applies a supplied match; `Switch` selects by
destination and advances arbitration on transfers. A nested Dart/Icarus
regression composes two switches for request-by-address and reply-by-ID
traffic, with a credit ingress that returns only freed queue slots. This
qualifies reusable fabric building blocks without adding a TileLink-specific
component or requiring a mesh. The merged `RequestResponseFabric` and its
ready/valid shell provide address-decoded, tagged, single-beat non-coherent
transactions; they are not AXI or TileLink controllers.

The same delivery includes route candidates and lookahead, table and ring
routing, mesh and ring networks, packetization, flit width conversion, and
AXI4-Stream mesh bridges. See the [interconnect guide](../components/interconnect.md#network-on-chip-building-blocks)
and the partition for their individual sources and tests.

#### VC link recovery contract and qualification

The [two-router qualification](../../test/flow_control/ready_valid/routing/virtual_channel_link_qualification_test.dart)
checks fixed return delays with all internal pipeline stages enabled and
disabled. It tracks sender capacity, occupied receiver slots, and returns in
flight per VC; exercises stalled coalescers and simultaneous returns from
both VCs; and checks coordinated reset discards pending returns before
reprovisioning. The router uses `debitThenReturn`, so a return cannot fund a
send on the same edge when the opening balance is zero. This is a same-clock
ready/valid link with a delayed credit-return path, not a fully credited
forward link or a clock-domain crossing.

The current per-input-VC cancellation releases local output-VC ownership, but
does not purge retained input beats or recover a packet already forwarded to
the next router. A focused trace confirms that a canceled VC can retain a body
and leave the downstream packet allocated while another VC completes. It does
not demonstrate independent abort recovery. A previously failing test showed
that four cancellation pulses could wrap the two-bit lane epoch while a token
was blocked behind another VC. The router now blocks the affected lane and
holds its cancellation generation until its pipeline tokens drain; the test
checks ten cancellations, stale-token suppression, and subsequent progress
across route, switch, and traversal pipeline configurations. This fix does
not make the router independently cancellation-safe.

The opt-in [recoverable router](../components/ready_valid.md#recoverable-virtual-channel-links)
implements **hop-by-hop selective abort** with one live packet per VC, a typed
in-band fence, and separately buffered request and return channels. Each hop
preserves stalled offers, purges only the affected packet, and holds its
output VC through local drain, downstream completion and request resolution,
and transfer of its upstream completion. A discarded queue head releases a
slot through the normal return path. Neither a fence nor an acknowledgement
spends a data credit.

Normal completion wins if the terminal participant completed before receiving
the abort. Late buffered requests receive a negative resolution for their
original generation. VC reuse waits for both the packet completion and the
resolution of any outstanding abort, so an alternating generation cannot
wrap while an old request remains in flight. A terminal consumer that retains
partial state explicitly acknowledges cleanup; already committed effects
cannot be undone. These rules do not change legacy `cancelInputVcs`.

The [three-hop tests](../../test/flow_control/ready_valid/routing/recoverable_virtual_channel_router_test.dart)
exercise three routers and a terminal participant with private and shared
storage and with all or none of the optional pipeline slices. They check
missing and retained tails, an abort before the first flit, output-VC
remapping, fences arriving during and after drain, stalled acknowledgements,
unrelated-VC progress, and per-VC credit conservation including an old slot
returned after recovery.
They also check normal completion passing a buffered abort, safely reusing
the VC through generation wrap, and coordinated reset with traffic and
controls pending. A representative three-hop trace is replayed in Icarus.
This qualifies the ordered same-clock recovery protocol, not arbitrary
topologies, clock crossings, or network-level deadlock freedom.

### P03–P05 follow-ups

The three follow-ups merged in #364, along with Confapp/configurator,
regression, and export updates.

| Owner | Implemented follow-up | Contract and qualification |
| --- | --- | --- |
| P03 | `HashTableCamModel` | A Dart placement reference with bounded cyclic probing, stable slot indices, and explicit insertion rejection without eviction. Unlike the historical hash-map implementation, a probe window can fail even when there are free slots elsewhere. It is not a port-compatible substitute for `AssociativeModel` or an external CAM macro. |
| P04 | `ReadyValidTensorTileMulticast` | A ready/valid shell over the `TensorTileMulticast` action core. `TensorTileMulticastCore` remains a deprecated alias of the core. The nested Icarus test exercises the shell. |
| P05 | `CreditCarrySaveMultiplier` | One request credit reserves a complete operand-pair slot and returns at dispatch. A distinct product link debits receiver slots. Connected endpoints check credit conservation, same-cycle policies, stalled output, and coordinated reset. |

The same merge delivered experimental `NonblockingCache` and
`CacheMissRefillTable`. The single-client cache supports hit-under-miss,
tagged out-of-order refills and bounded same-line merging; it is not a
coherent or multi-client cache. See the
[cache contract](../components/associative_memory.md#nonblocking-transactional-cache)
for eviction, reset, ordering, and backing-store limits.

### Remaining candidates

| Owner | Outstanding work | Prerequisite |
| --- | --- | --- |
| P09 | `ReadyValidWormholeRouter` or another packet router only if needed | Compare with the delivered VC router's packet ownership and recovery, then define any missing transport or buffering contract. |
| P09 | `ReadyValidWormholeConcentrator`, `DistributedBarrier`, `SerialConfigurationNetwork` | The candidate gates below identify potential uses; each needs a concrete contract and a demonstrated gap before implementation. |

These items and the [unassigned deferred entries](#deferred-inventory) are
not part of the merged delivery. See the [P09 family plan](../families/p09-interfaces-interconnect.md)
for ownership and the merged verification scope.

### Candidate scope and decision gates

The following are proposed boundaries, not claims that a new module is needed
or already implemented. Keep the existing inventory rows planned until each
contract and ownership decision is agreed.

| Candidate | Reuse case and boundary | Decision and verification gate |
| --- | --- | --- |
| `ReadyValidWormholeRouter` | Packet route and resource ownership across flits. The delivered VC router already provides packet ownership and a recoverable variant; the mesh router instead routes independent beats. | First demonstrate a contract not met by the delivered VC or frame-locked compositions. Specify head/tail format, buffering, recovery, and VC needs; test multihop contention and stalls and establish routing and deadlock assumptions separately. |
| `ReadyValidWormholeConcentrator` | Merge several local packet sources onto one link while preserving packet boundaries. Start with `ReadyValidFrameLockingRoundRobinMux`. | Add only if actual endpoint adaptation, demultiplexing or credit ownership is missing from existing composition. Define source/destination identity and arbitration; test multi-flit contention, backpressure and reset. |
| `DistributedBarrier` | Coordinate completion across nodes in a concrete multi-hop topology, distinct from the existing local `RecoveryBarrier`. | Define participants, tree or other topology, epoch identity, duplicate and late messages, release and recovery semantics. Reuse local barrier/transport building blocks; test repeated epochs, skew, stalls and failure/restart policy before proposing an API. |
| `SerialConfigurationNetwork` | Deliver addressed configuration words to several registered endpoints over a serialized path. Reuse `ScheduledDeserializerEngine` and existing endpoint/CSR contracts. | Define framing, addressing, ordering, response/error behavior and reset/clock assumptions. Add only when an actual configuration protocol and endpoint composition require it; test multiple endpoints, malformed frames, backpressure and recovery. |

## P00 foundation

`P00_arithmetic` has been merged into `main`. Use `main` as the shared baseline,
not a separate P00 branch. `P00` remains the historical foundation identifier
in this plan and the CSVs: a `P00` entry in `Required PRs` or a dependency table
means the merged main baseline, not an outstanding PR.

Twelve historical P00 shared-scope records track foundation and cross-family
integration concerns; some were completed by later merged deliveries. They
include:

- `ReadyValidInterface` and the `ReadyAndValid`, `ReadyThenValid`,
  `ValidThenReady`, and irrevocable contract definitions;
- typed interface clone/connection behavior using ROHD's native port APIs;
- direct core-functor seams, including `HardwareCoreFunctor` and
  `FifoCoreFunctor`;
- shared component configuration, source-view, and Confapp infrastructure;
- common memory/CSR contracts and behavioral-model seams; and
- source taxonomy, public barrels, family navigation, and validation
  infrastructure.

See the [P00 foundation guide](../families/p00-foundation.md) for protocol
definitions and component-selection rules.

## ROHD, HCL, and verification boundaries

The family plan follows a three-library ownership model:

| Library | Responsibility |
| --- | --- |
| ROHD | Fundamental signal and value operations; width, signedness, and simulation semantics; and backend generation. |
| ROHD-HCL | Reusable configurable hardware components, arithmetic policies, CDC primitives, encoders, buffers, and protocol-neutral cores with transport shells. |
| ROHD-VF | Non-synthesizable testbench agents, monitors, checkers, scoreboards, and verification utilities. |

ROHD is the upstream release dependency for both HCL and VF. ROHD must not
depend on either downstream library; HCL and VF remain independently usable on
the selected ROHD release.

The following work is planned, not an instruction to change HCL APIs now:

1. **Width and signed arithmetic:** ROHD may add explicitly named full-width
   addition and multiplication helpers, low-bit truncation, and clearer
   signed-comparison/shift conveniences after unequal-width, signed, and X/Z
   semantics are specified. The existing `+` and `*` behavior remains
   compatibility-sensitive. HCL retains `NumericNarrowing` and
   overflow-reporting components, adopting ROHD helpers only when public
   behavior is preserved.
2. **Bit operations:** ROHD should first publish a capability map for `Logic`
   and `LogicValue`, then consider general-purpose masked patterns,
   interleaved replication, and one-hot predicates with defined X/Z behavior.
   HCL continues to own topology- and policy-sensitive operations such as
   encoders, popcount, rotates, prefix scans, and muxes. Promotion from HCL
   requires a compatibility and migration plan.
3. **CDC and divided rates:** HCL first qualifies `Synchronizer` and
   `AsyncFifo`, then evaluates reset synchronization, event crossings with
   explicit loss/rate contracts, clock-enable generation, and only then a
   divided clock with technology and timing-constraint guidance. ROHD may
   investigate backend-neutral synchronizer preservation or annotation.
   Neither effort introduces a new clock/domain type system.
4. **Verification:** HCL uses existing ROHD-VF channel agents, monitors,
   checkers, and scoreboards where applicable. New VF utilities require a
   protocol-neutral, demonstrated reuse case; emitted RTL assertions and
   formal properties are separate future decisions.

No implementation begins for an upstream API gap until its API contract,
compatibility effects, reference behavior, and simulator/backend validation
are agreed. Release work flows ROHD → ROHD-HCL and ROHD-VF.

## Family delivery sequence

The table retains family ownership and historical dependency assignments
after delivery. See [what remains](#remaining-work) for active branch scope.

| Order | PR | Branch | Family | Module rows | Shared scopes | Direct requirements | Guide |
| ---: | --- | --- | --- | ---: | ---: | --- | --- |
| 00 | `P00` | `main` | Merged foundation | 0 | 12 | ROHD baseline | [P00](../families/p00-foundation.md) |
| 01 | `P01` | `main` (merged compute) | Arithmetic, binary math, bit operations, encodings, and clocking | 112 | 1 | `P00` | [Compute primitives](../families/p01-compute-primitives.md) |
| 02 | `P02` | `main` (merged inference) | Inference engines plus the storage, Ready/Valid, and dataflow closure required to use them | 43 | 0 | `P00`, `P01` | [Inference foundation](../families/p02-inference.md) |
| 03 | `P03` | `main` (merged memory) | Remaining memory, storage, associative state, CSR, and software models | 42 | 4 | `P00`, `P01`, `P02`; `P04` and `P08` for nonblocking cache | [Memory and storage](../families/p03-memory-models.md) |
| 04 | `P04` | `main` (merged ready/valid) | Remaining Ready/Valid buffers, queues, routing, adapters, arbitration, and control | 54 | 1 | `P00`, `P01`, `P02`, `P03`; `P07` for write coalescing | [Ready/Valid](../families/p04-ready-valid.md) |
| 05 | `P05` | `main` (merged credit) | Credit accounting, conversion, queues, routing, and CDC | 29 | 0 | `P00`, `P01`, `P02`, `P03`, `P04` | [Credit transport](../families/p05-credit-transport.md) |
| 06 | `P06` | `main` (merged dataflow) | Remaining layout, ordering, selection, reduction, and serialization | 40 | 0 | `P00`, `P01`, `P02`, `P03`, `P04`, `P05` | [Dataflow](../families/p06-dataflow.md) |
| 07 | `P07` | `main` (merged error control) | Protection, CRC, BCH, LDPC, Reed-Solomon, and protected memory | 72 | 0 | `P00`, `P01`, `P02`, `P03`, `P04`, `P06` | [Error control](../families/p07-error-control.md) |
| 08 | `P08` | `main` (merged tagged flow) | Tagged allocation, completion, memory, recovery, scheduling, and state | 102 | 1 | `P00`, `P01`, `P02`, `P03`, `P04`, `P06` | [Tagged flow](../families/p08-tagged-flow.md) |
| 09 | `P09` | `main` (merged verification and fabric); four planned candidates | AMBA/SPI endpoints, routers, and switches | 45 | 0 | `P00`, `P01`, `P02`, `P03`, `P04`, `P05`, `P08`; `P07` for APB5 parity | [Interfaces and interconnect](../families/p09-interfaces-interconnect.md) |
| | | | **Assigned total** | **539** | **19** | | |

## P04 and P05 combined delivery

P04 and P05 were developed together on `hcl-ready-valid-credit`, merged into
`P03_memory_model`, and delivered to Intel `main` with P03 in #355. This branch
is rebased on that merged baseline. The two families remain separate rows in
the partition; P05 still requires P04. The delivery's subject is the division
between a protocol-neutral action core and the ready/valid or credit shell
attached to it; see [protocol composition](../components/protocol_composition.md#transport-cores-and-their-shells).

| Core | Shell |
| --- | --- |
| `CountedQueue` | `ReadyValidCountedQueue` |
| `StorageQueue` | `ReadyValidStorageQueue` |
| `QueueBank` | `ReadyValidQueueBank` |
| `RamLifo` | `ReadyValidRamLifo` |
| `FramedResourceOwner` | `ReadyValidFramedResourceOwner` |
| `RecoveryBarrier` | `ReadyValidRecoveryBarrier` |
| `TokenBucket` | `ReadyValidTokenBucket` |

Every core keeps the plain component name and each shell is named for its
protocol: `ReadyValidX` over a core `X`. P03 applies this to its memory cores
and carries the ready/valid shell of each one. These names replaced earlier
ones, and this branch uses the current names:

| Former name | Current name |
| --- | --- |
| `MemoryIndexAllocatorCore`, `FreeIndexQueueCore`, `MemoryPortArbiterCore` | `MemoryIndexAllocator`, `FreeIndexQueue`, `MemoryPortArbiter` |
| `MemoryIndexAllocator`, `FreeIndexQueue`, `MemoryPortArbiter` (shells) | `ReadyValidMemoryIndexAllocator`, `ReadyValidFreeIndexQueue`, `ReadyValidMemoryPortArbiter` |
| `IndexAllocatorCore`, `IndexAllocator` | `IndexAllocator`, `ReadyValidIndexAllocator` |
| `SramScanAssociativeMemoryCore`, `SramScanAssociativeMemory` (shell) | `SynchronousScanAssociativeMemory`, `ReadyValidSynchronousScanAssociativeMemory` |
| `KvCacheBlockTableCore`, `KvCacheBlockTable` (shell, `inference/`) | `KvCacheBlockTable`, `ReadyValidKvCacheBlockTable` (`memory/cache/`) |

`ReadyValidAssociativeMemory` and `ReadyValidAssociativeInvalidator` also move
from P04 to P03. Every shell attaches its boundaries with the ready/valid
attachment policies, which take `coreGatesAccept` and `coreGatesTransfer` for
a core that qualifies its own action. P05 adds the credit attachment policies.

The action that consumes a memory core's result is a
`StaticOrRuntimeParameter`. A runtime action makes the core retain the result
for a consumer that may stall. Omitting the control generates the core for a
scheduled consumer, with no input and no retention; see
[scheduled and retained results](../components/protocol_composition.md#scheduled-and-retained-results).
The attachment policy supplies the control, so a shell for another protocol
chooses the logic its core generates.

Ownership changes made by this delivery, which this branch follows:

- `MaskedLanes` and `CompactedLanes` are defined in
  `flow_control/ready_valid/payloads/lane_payloads.dart`. P06 keeps
  `LaneCompactor`; its files that use those payloads import the payload file.
- `TransactionStartPredicate`, `TransactionCompletionPredicate`, and
  `completesTransactionOnEveryBeat` are defined in
  `flow_control/control/transaction_predicates.dart`. P08 keeps
  `TransactionKeyGenerator` and the tagged payloads.
- `ReadyValidResponseRetirementGate` and `ReadyValidFifoIdTracker` move to P08,
  whose completion components and tagged payloads they use.
- The `write_coalescing` follow-up delivered `InOrderWriteCoalescingBuffer`
  and `ReadyValidInOrderWriteCoalescingBuffer` to `main` in
  [intel/rohd-hcl#362](https://github.com/intel/rohd-hcl/pull/362). The core
  reuses P07's `ProtectedMemoryWriteMerger`, and the shell uses the shared
  ready/valid ingress and egress policies. See the
  [write coalescing contract](../components/memory.md#in-order-write-coalescing).

## P06 and P08 combined delivery

P06 and P08 were developed together on `hcl-dataflow-tagged` and merged into
Intel `main` in [intel/rohd-hcl#356](https://github.com/intel/rohd-hcl/pull/356),
with follow-up changes in [intel/rohd-hcl#357](https://github.com/intel/rohd-hcl/pull/357)
and [intel/rohd-hcl#358](https://github.com/intel/rohd-hcl/pull/358). The rebased
communication branch inherits both families; their ownership stays separate
in the partition. Neither depends on P07 or P09. The serializer
already serves scheduled, ready/valid, and credit users; the
[tagged serializer pilot](../../test/flow_control/tagged/tagged_serialization_pilot_test.dart)
uses the same core with credit ingress, ready/valid egress, and a tag retained
alongside the frame. `TaggedReplayBuffer` is the first P08 extraction:
its ready/valid shell attaches to the same enqueue and dequeue actions that a
scheduled parent can drive.

The [P06 counted-lane window and block interleaver](../components/serialization.md#typed-arrays-and-dimensions)
use the existing ready/valid attachment policies over their scheduled cores.

| Boundary | Admission unit | Capacity release | Stalled offer |
| --- | --- | --- | --- |
| Counted-lane window | A counted bundle, with room reserved for a full-width bundle before the edge | An accepted output advances the requested prefix of lanes, clamped to the offered count | A partial window blocks appends while stalled; a full window can keep accepting tail lanes if space permits |
| Block interleaver | One element while collecting a fixed-size block | The last accepted output opens collection for the next block on the following cycle | The current element and its generated frame markers stay stable |
| Tagged completion buffer | One completion beat for a named tag | Taking a beat frees one slot for that tag; cancellation purges its entire FIFO | Ready/valid holds the selected beat across stalls; cancellation waits until after it transfers. Scheduled use needs no hold logic |
| Rewindable order window | One dense enqueue bundle, admitted atomically in lane order | Retirement frees a counted prefix; rewind discards a checkpointed suffix | The head and checkpoints are live observations, not retained egress offers |

Neither boundary gets a credit shell just by wiring one return per output
transfer: lane advances do not correspond to input bundles, and the block
interleaver cannot admit a new element partway through replay.

Every stateful P08 shell now attaches to a protocol-neutral core that a
scheduled parent can drive: the index pools (`MultiIndexPool`,
`PrefetchedIndexPool`, `BankedIndexPool`), `SharedMultiQueueCore`,
`TaggedCompletionBuffer`, `GroupedCompletionTracker`, `RetirementSelector`,
`MultiRetirementSelector`, `RewindableOrderWindow`, `MultiIssueQueue`,
`TaggedReplayBuffer`, `ConservativeLoadStoreQueue`,
`ExternallyAllocatedLoadStoreState`, `RenameUndoLog`, `MultiMetadataTable`,
`MultiScoreboard`, and `PhysicalRegisterState`. The extractions were checked
against the previous shells under random four-state stimulus. The subsequent
contract fixes are described below. The plain name
`SharedMultiQueue` is the functor-selected ready/valid interface, so that
core carries a `Core` suffix. `ReadyValidRecoverySequencer` already wraps
`ScheduledSerializerEngine`, so the planned `RecoverySequencer` row is
removed. P08 also owns `ReadyValidFifoIdTracker`, which moved from P04 with the
response retirement gate, and `ReadyValidTaggedJoin`, which matches
independently arriving operands by tag. The remaining P06 shells (lane
compactors, fragmenter, reassembler, framed aligner, and frame packers) attach
their scheduled engines by policy as well.

The 81 focused tests that P06 and P08 rows named but that were missing are
restored from `safety/communication-components-pre-P00-rebase-20261105` and
adapted to the current APIs; every P06 and P08 row's source and test paths
resolve. The permanent guides are
[layout and framing](../components/layout.md) and
[tagged flow](../components/tagged_flow.md). The delivery branch carries the
sources, tests, configurators, examples, guides, and changelog, not this plan
or the partition.

The 32 configurators for these families are registered in the component
catalog. Each carries a subcategory tag that follows its source directory
(`layout`, `tagged-allocation`, `tagged-completion`, `tagged-memory`,
`tagged-recovery`, `tagged-scheduling`, `tagged-state`, `associative`, and
`miss-status`), and Confapp maps each configured module to its bundled
source.

### Contract regressions

- Grouped completion rejects unallocated updates without modifying masks.
  Prefix retirement masks inactive lanes and drives detached observations
  through the shell's ports without a floating consumer. Physical register
  state exposes its busy bitmap through its own port as well.
- The externally allocated load/store state accepts asymmetric tag widths
  and rejects mutations to a released slot without a replacement. The
  conservative queue blocks releases while a matching issue stalls and
  prevents late mutations from changing a replacement.
- Shared queues, both cached-head variants, and the atomic commit boundary
  do not accept new requests during flush. Index-pool withdrawal applies to
  retained offers, not to the capture of fresh stalled offers.
- Prefetched bank identities include release-buffer depth. Custom scalar
  and multi-issue selectors, resource classification, precise store
  predicates, physical-state callbacks, and commit effects or replay keys
  identify their policies in generated definitions.

The [tagged flow guide](../components/tagged_flow.md) describes the collision
precedence and boundary behavior. The
[composition checks](../components/protocol_composition.md#checking-recovery-and-replacement-boundaries)
apply the same regression criteria to other components.

## P07 and P09 verification delivery

P07 was developed on `hcl-error-control` and delivered as
[intel/rohd-hcl#360](https://github.com/intel/rohd-hcl/pull/360). The
baseline includes typed protection and protected memory, plus protocol-neutral
BCH and LDPC engines under their existing ready/valid shells. The
[ECC guide](../components/ecc.md#engines-and-transport) records the core
and shell pairs and their scheduled and retained result contracts.

[intel/rohd-hcl#359](https://github.com/intel/rohd-hcl/pull/359) delivered
the P09 ready/valid and AMBA verification baseline. P07 also delivered the
APB5 parity integration over grouped parity and the AXI5 endpoint, scoreboard,
and wide-packet follow-ups. The APB5 pin adapters remain owned by P09. The
coverage and limitations are in the [AMBA guide](../components/amba/README.md).

See the [P09 fabric delivery](#p09-fabric-delivery) for the merged scope and
its qualification limits.

## P01 delivery checkpoint after rebasing

Compared with `main` at `5afe0abdb`, `P01_compute` at `7f6d83c08` introduces
23 public hardware Module types. All are inherited by this branch:

| Relationship to pre-rebase communication (`0e1750744`) | Count | Modules |
| --- | ---: | --- |
| Already implemented here; now supplied by P01 | 16 | `Accumulator`, `NumericNarrowing`, `IterativeDividerEngine`, `ReadyValidIterativeDivider`, `ValidOnlyCarrySaveMultiplier`, `GfConstantMultiplier`, `GfInverse`, `GfPolynomialEvaluator`, `BinaryLinearTransform`, `BinaryLinearRecurrence`, `PrbsChecker`, `PrbsGenerator`, `ParallelLfsr`, `SerialLfsr`, `SignatureAnalyzer`, `FirstMatchPrefix` |
| Newly inherited from P01 | 7 | `FloatingPointClassifier`, `FloatingPointComparator`, `ClockDivider`, `BinaryToThermometer`, `ThermometerToBinary`, `ParallelPrefixScan`, `SparseToDense` |

These are delivery changes, not moves to later families. No P01 module was lost
or reassigned back to communication by the rebase. Existing P01 modifications,
including converter alignment, Gray-code prefix selection and counter/sum
updates, are also inherited; they are not new module introductions.

The finite-field/binary support types, valid-only interface and timing contracts
are recorded as one P01 shared scope, not P00-delivered code. `BitwisePopcount`,
`XnorPopcount`, `XorPopcount`, `AbsoluteValue`, and `AssociativeMatchSelector`
already exist on main; their former `New` labels are now `Baseline` references.
8b/10b is deferred, not an implementation migration in either branch.

This historical checkpoint covers P01 delivery and directly related inventory
corrections. P02 through P08 have since been merged as described above. The
separate NVDLA worktree is not included. P09 and the P03–P05 follow-ups have
also since merged.

## Experiment memory-model migration

**Status: completed and merged.** The reusable memory-only delta from
`ooo_experiments` at `470f9758c` was delivered to Intel `main` with P03 in
[intel/rohd-hcl#355](https://github.com/intel/rohd-hcl/pull/355); optional
tagged-state model storage was delivered with P08. It is inherited by this
branch and is not an outstanding migration or a dependency of the P09 fabric
delivery. The experiment's processor and OOO-specific testbench were not
included.

P03 owns the common memory/CSR/associative/cache model and backend enhancements,
including model-backed FIFO composition and execution replay; P08 owns optional
model storage in existing tagged components. These extend the existing P00
memory contracts rather than introducing a second memory foundation.
`CsrBlockModel` is a public Module; `synchronousMemoryModelFunctor` is a shared
functor, not a Module.

The delivery includes [replaceability miters](../../test/memory/model_replaceability_miter_test.dart)
and other focused backend and replay tests. The recorded
[memory backend benchmark](../benchmarks/memory_backends.md#current-results-with-baselines-2026-11-30)
reports 342 matching component trials across eight model families, plus
matching baselines. This supports the migration for the measured workloads,
not universal model equivalence or performance claims. The
[behavioral-model guide](../components/behavioral_models.md#current-substitution-boundaries)
documents supported substitutions and backend limits; in particular, the
concurrent behavioral cache is not cycle-equivalent to every RTL cache.

## Family ownership

A family owns the component behavior, not merely a source directory. Use these
rules to resolve boundaries:

- **Compute primitives** own numeric, representation, and clocking behavior
  that later families compose.
- **Inference foundation** owns the complete inference surface and the small,
  reusable storage, Ready/Valid, and dataflow closure needed to use it after
  P01.
- **Memory and storage**, **Ready/Valid**, and **dataflow** own their remaining
  general-purpose component surfaces. Transport shells remain in their
  transport or domain family.
- **Ready/Valid** and **credit** own protocol semantics, buffering,
  backpressure or capacity accounting, conversion, routing, and CDC behavior.
- **Error control** owns encoding, decoding, correction status, and protected
  memory behavior.
- **Tagged flow** owns lifecycle state such as allocation, dependency, issue,
  completion, retirement, replay, and recovery.
- **Interfaces and interconnect** own external-protocol termination and
  fabric-level routing/switching policy.

## Branch completion requirements

Every family branch must:

1. build on the merged main foundation and only the family dependencies listed
   above;
2. bring focused regressions over with the implementation and public barrel
   exports. Check that the partition's test paths resolve on the delivery
   branch, and split out tests that require later families. Run the applicable
   simulation and generated-HDL checks before release;
3. update its [family guide](../families/README.md) and focused component
   guides with selection and usage information;
4. add configuration, registry, and source-view entries only for components it
   owns; and
5. preserve an existing public API or document a deliberate API change at the
   affected component boundary.

## Deferred inventory

The partition retains two deferred module rows:

- `EightBTenBEncoder` and `EightBTenBDecoder`: a concrete serial link must
  establish family ownership, symbol/control mapping, bit order, running
  disparity, reset and invalid-symbol/disparity reporting. Reuse shared
  encoding primitives where appropriate. Require reference vectors and
  independent round-trip/error tests; do not infer a line-code contract merely
  from the two inventory names.

A deferred component joins a family once its responsibility and dependencies
are known. A new family requires a distinct public responsibility and dependency
boundary.

## Maintaining the partition

The partition records the component type, source location, direct module
dependencies, branch requirements, tests, and ownership note for every row.

- `Record type = Module` counts a component assignment; `Shared scope` records
  supporting contracts, value types, tooling, or integration concerns separately.
- `Plan status = Merged baseline` records an existing family assignment now
  present on main; `Family branch` remains for later or unimplemented work.
  Proposed branch names and `Change class` retain their historical delivery
  meaning, not a claim that the component is new or modified relative to the
  current main. `Baseline` records reuse, while deferred unassigned rows use
  `TBD`.
- `Module status = Existing` describes existing source or an implementation
  candidate; it does not certify a proposed core/shell extraction or its tests.
- `Test files = TBD` means focused coverage is not recorded or not present.
  Do not substitute nonexistent historical paths or unrelated tests.

When adding or moving a component:

1. update the partition row and family count;
2. update the corresponding [family catalog](../families/README.md);
3. update public exports and focused usage documentation; and
4. validate the family branch against its declared direct requirements.
