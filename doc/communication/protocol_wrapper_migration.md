# Transport Family Architecture

ROHD-HCL organizes transport components by the behavior they own, not by a
prefix alone. The [protocol wrapper catalog](./protocol_wrapper_catalog.csv)
records each protocol-bound module's source, boundary, storage, tests, and
family ownership. This guide defines how to choose and extend the transport
families.

## Family boundaries

P00 is the foundation already merged into `main`. The P00 label records
ownership of that baseline; it does not require another branch merge.

| Family | Owns | Does not own |
| --- | --- | --- |
| [Main foundation (P00)](../families/p00-foundation.md) | Interface definitions, contracts, typed connections, core-functor seams, and base buffers/queues | Later-family transport extensions and domain engines |
| [P04 Ready/Valid](../families/p04-ready-valid.md) | Backpressure, elasticity, arbitration, routing, ready/valid adaptation, and ready/valid CDC | Domain-specific data transformation or correction |
| [P05 credit](../families/p05-credit-transport.md) | Capacity accounting, credit return attribution, credit routing, conversion, and credit CDC | A generic ready signal hidden behind a counter |
| Domain families | Domain state, datapaths, framing, correction, tagged lifecycle, memory behavior, and inference behavior | Generic transport policy unrelated to the domain contract |

A domain engine stays with its domain family even when it exposes a
Ready/Valid or credit command/result boundary. For example, serializers are
dataflow, decoders are error control, and attention engines are inference.

## Choosing a boundary

| Boundary requirement | Use |
| --- | --- |
| A producer waits for current consumer capacity | Ready/Valid |
| A producer consumes receiver capacity provisioned ahead of time | Credit |
| The parent owns all actions synchronously | A direct core or direct component |
| A component changes payload shape, frame ownership, or domain state | The relevant domain family with the selected transport shell |
| A connection crosses clock domains | A protocol-specific CDC component |

Use the [Ready/Valid guide](../components/ready_valid.md) and
[credit guide](../components/credit.md) for wire-level semantics.

## Core and attachment ownership

Reusable cores use typed request and binding objects:

1. the parent creates action and payload signals;
2. a `HardwareCoreFunctor` constructs the child core using those signals;
3. the child registers them as inputs or typed inputs;
4. the parent receives only the declared outputs through a typed binding; and
5. a transport attachment maps the external protocol to the core actions.

This keeps hierarchy ownership unambiguous and preserves typed payloads,
generated-definition identity, source traces, and nested-module builds.

`FifoCoreFunctor`, `PolicyMuxCoreFunctor`, and `SelectiveForkCoreFunctor`
represent the common one-to-one, fan-in, and selective fan-out shapes.
Attachments provide protocol mapping and accounting; they do not add hidden
payload storage.

## Storage and timing rules

Make every storage and timing choice explicit:

- A Ready/Valid queue owns its configured elastic storage and presentation
  policy.
- A credited ingress has real advertised capacity because it cannot be
  backpressured in its send cycle.
- A credit return is attributed to the source whose stored item was released.
- A selective fork returns upstream capacity only after all selected
  destinations complete.
- A same-cycle return/debit path exists only when the selected
  `CreditSameCyclePolicy` permits it.
- A CDC boundary owns synchronization, reset, and return-path behavior.

Do not replace a named component with generic wiring when its buffering,
arbitration, retention, ownership, or timing behavior is part of the public
contract.

## Adding a transport component

Before adding a component:

1. choose the owner family using the table above;
2. declare the interface type and the strongest accurate contract;
3. state the explicit storage, latency, bypass, replacement, and retention
   behavior;
4. use an existing core/functor when the action shape matches, otherwise keep
   the domain-specific state explicit;
5. add focused simulation and generated-HDL tests for accepted transfers,
   stalls, reset, ownership, and error conditions; and
6. update the catalog, family guide, public barrel, and applicable Confapp
   source mapping.

## Catalog contract

Each catalog row identifies a concrete protocol-bound module and its public
boundary. Keep the catalog synchronized with the
[module branch partition](./module_branch_partition.csv). The
[branch plan](./module_branch_plan.md#remaining-work) tracks which wrappers
still need delivery or qualification. For usage, see the
[component guide](../README.md).
