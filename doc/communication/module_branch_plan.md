# ROHD-HCL Component Family Plan

This is a development delivery plan, not the public documentation hierarchy.
Use the [component guide and index](../README.md) for usage and
[CONTRIBUTING.md](../../CONTRIBUTING.md) for component contribution workflow.

ROHD-HCL is delivered as a dependency-ordered set of component families built
on the foundation already merged into `main`.
Each branch owns one coherent public responsibility, its direct dependencies,
focused tests, public exports, component configuration, and documentation.
This keeps a branch reviewable without separating a component from the
contracts required to use it.

The [module branch partition](./module_branch_partition.csv) is the
authoritative row-level inventory. It contains 485 assigned module rows,
18 shared-scope records, and three deferred module rows. Family assignments
include existing baseline components; they are not counts of new introductions.
The [family development plans](../families/README.md) track delivery scope and
link to permanent topic documentation.

## P00 foundation

`P00_arithmetic` has been merged into `main`. Use `main` as the shared baseline,
not a separate P00 branch. `P00` remains the historical foundation identifier
in this plan and the CSVs: a `P00` entry in `Required PRs` or a dependency table
means the merged main baseline, not an outstanding PR.

Twelve shared-scope records track foundation and cross-family integration
concerns, including:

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

P00 is complete and shown for dependency context. Only the later families are
branch deliveries on top of that merged baseline.

| Order | PR | Branch | Family | Module rows | Shared scopes | Direct requirements | Guide |
| ---: | --- | --- | --- | ---: | ---: | --- | --- |
| 00 | `P00` | `main` | Merged foundation | 0 | 12 | ROHD baseline | [P00](../families/p00-foundation.md) |
| 01 | `P01` | `hcl-compute-primitives` | Arithmetic, binary math, bit operations, encodings, and clocking | 112 | 1 | `P00` | [Compute primitives](../families/p01-compute-primitives.md) |
| 02 | `P02` | `hcl-inference` | Inference engines plus the storage, Ready/Valid, and dataflow closure required to use them | 43 | 0 | `P00`, `P01` | [Inference foundation](../families/p02-inference.md) |
| 03 | `P03` | `hcl-memory-models` | Remaining memory, storage, associative state, CSR, and software models | 32 | 3 | `P00`, `P01`, `P02` | [Memory and storage](../families/p03-memory-models.md) |
| 04 | `P04` | `hcl-ready-valid` | Remaining Ready/Valid buffers, queues, routing, adapters, arbitration, and control | 54 | 1 | `P00`, `P01`, `P02`, `P03` | [Ready/Valid](../families/p04-ready-valid.md) |
| 05 | `P05` | `hcl-credit-transport` | Credit accounting, conversion, queues, routing, and CDC | 29 | 0 | `P00`, `P01`, `P02`, `P03`, `P04` | [Credit transport](../families/p05-credit-transport.md) |
| 06 | `P06` | `hcl-dataflow` | Remaining layout, ordering, selection, reduction, and serialization | 40 | 0 | `P00`, `P01`, `P02`, `P03`, `P04`, `P05` | [Dataflow](../families/p06-dataflow.md) |
| 07 | `P07` | `hcl-error-control` | Protection, CRC, BCH, LDPC, Reed-Solomon, and protected memory | 61 | 0 | `P00`, `P01`, `P02`, `P03`, `P04`, `P06` | [Error control](../families/p07-error-control.md) |
| 08 | `P08` | `hcl-tagged-flow` | Tagged allocation, completion, memory, recovery, scheduling, and state | 100 | 1 | `P00`, `P01`, `P02`, `P03`, `P04`, `P06` | [Tagged flow](../families/p08-tagged-flow.md) |
| 09 | `P09` | `hcl-interfaces-interconnect` | AMBA/SPI endpoints, routers, and switches | 14 | 0 | `P00`, `P01`, `P02`, `P03`, `P04`, `P05`, `P08` | [Interfaces and interconnect](../families/p09-interfaces-interconnect.md) |
| | | | **Assigned total** | **485** | **18** | | |

## P04 and P05 combined delivery

P04 and P05 are delivered together on `hcl-ready-valid-credit`, which is cut
from `P03_memory_model`. The two families remain separate rows in the
partition; P05 still requires P04. The release's subject is the division
between a protocol-neutral action core and the ready/valid or credit shell
attached to it; see [protocol composition](../components/protocol_composition.md#cores-and-their-shells).

| Core | Shell |
| --- | --- |
| `CountedQueue` | `ReadyValidCountedQueue` |
| `StorageQueue` | `ReadyValidStorageQueue` |
| `QueueBank` | `ReadyValidQueueBank` |
| `RamLifo` | `ReadyValidRamLifo` |
| `FramedResourceOwner` | `ReadyValidFramedResourceOwner` |
| `RecoveryBarrier` | `ReadyValidRecoveryBarrier` |
| `TokenBucket` | `ReadyValidTokenBucket` |

Differences from this branch that the later families must absorb:

- `MaskedLanes` and `CompactedLanes` are defined in
  `flow_control/ready_valid/payloads/lane_payloads.dart`. P06 keeps
  `LaneCompactor`; its files that import `lane_compactor.dart` for those
  payloads import the payload file instead.
- `TransactionStartPredicate`, `TransactionCompletionPredicate`, and
  `completesTransactionOnEveryBeat` are defined in
  `flow_control/control/transaction_predicates.dart`. P08 keeps
  `TransactionKeyGenerator` and the tagged payloads.
- `ReadyValidResponseRetirementGate` and `ReadyValidFifoIdTracker` move to P08,
  whose completion components and tagged payloads they use.
  `ReadyValidInOrderWriteCoalescingBuffer` waits for the P07 protected-memory
  write merger.
- `CreditCarrySaveMultiplier` and `ReadyValidTensorTileMulticast` are planned
  rows without an implementation.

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

This checkpoint covers P01 delivery and directly related inventory corrections.
Later-family rows remain a plan, not a claim that every proposed extraction or
test has already been implemented. The separate NVDLA worktree is not included.

## Experiment memory-model migration

The memory-only delta from `ooo_experiments` at `470f9758c` is pulled into
`communication-components`; `P01_compute` remains unchanged. The extensions
use synchronous-memory contracts owned by this branch, so moving the complete
batch to P01 would introduce later-family dependencies into compute delivery.

P03 owns the common memory/CSR/associative/cache model and backend enhancements.
P04 owns model-backed FIFO composition and execution replay; P08 owns optional
model storage in existing tagged components. Supporting APIs and backend/image
helpers are shared-scope records. `CsrSoftwareBlock` is the one newly introduced
public Module; existing memory engines are extended rather than counted again.

The import includes focused tests, component documentation, benchmark tools,
and their recorded source measurements, but no experimental processor code.
Backend limitations and default RTL behavior are documented in the
[behavioral-model guide](../components/behavioral_models.md).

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

The partition retains three deferred module rows:

- `NonBlockingCache` awaits a P03 cache-core/P08 miss-status boundary.
- `EightBTenBEncoder` and `EightBTenBDecoder` are deferred by P01 until a
  communication use case justifies the implementation and its dependencies.

A deferred component joins a family once its responsibility and dependencies
are known. A new family requires a distinct public responsibility and dependency
boundary.

## Maintaining the partition

The partition records the component type, source location, direct module
dependencies, branch requirements, tests, and ownership note for every row.

- `Record type = Module` counts a component assignment; `Shared scope` records
  supporting contracts, value types, tooling, or integration concerns separately.
- `Change class = New` identifies a planned introduction above the main baseline,
  not a change newly added by the most recent rebase. `Modified` records planned
  work on existing family components; it is not proof that every listed module
  differs from main. `Baseline` explicitly records reuse without a new
  implementation, while deferred unassigned rows use `TBD`.
- `Module status = Existing` describes existing source or an implementation
  candidate; it does not certify a proposed core/shell extraction or its tests.
  P01 delivery is explicitly recorded in assignment notes.
- `Test files = TBD` means focused coverage is not recorded or not present.
  Do not substitute nonexistent historical paths or unrelated tests.

When adding or moving a component:

1. update the partition row and family count;
2. update the corresponding [family catalog](../families/README.md);
3. update public exports and focused usage documentation; and
4. validate the family branch against its declared direct requirements.
