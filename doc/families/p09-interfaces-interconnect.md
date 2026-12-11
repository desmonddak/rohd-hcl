# P09: Interfaces and Interconnect

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Verification:** `hcl-axi5-compliance` was delivered to `main` in [intel/rohd-hcl#359](https://github.com/intel/rohd-hcl/pull/359), with follow-ups in [intel/rohd-hcl#360](https://github.com/intel/rohd-hcl/pull/360).

**First fabric delivery:** `hcl-interfaces-interconnect` has commits for the ordered request/response router and buffered virtual output queue switch. Both are unmerged.

Use this family to terminate standard interfaces or move traffic between endpoints. It contains AMBA/SPI endpoint modules and ready/valid routers and switches whose arbitration and queueing semantics are part of the interconnect contract.

## Merged verification baseline

- The [ready/valid verification guide](../components/ready_valid_bfm.md)
  documents the ROHD-VF boundary, including backpressure, irrevocable offers,
  reset, and [quiesce and recovery](../components/ready_valid.md#example-drain-a-command-pipeline-before-reconfiguring).
- The [AMBA guide](../components/amba/README.md) records the delivered AXI,
  ACE, LTI, MSI, and APB coverage. AXI5 supports sampled channel and
  transaction checks in ready and credited modes, AXI5-Lite pin checks, and
  direct endpoint compatibility checks. The
  [two-sided scoreboard](../components/amba/axi.md#comparing-both-sides-of-an-axi5-path)
  compares accepted beats on transparent, same-clock paths, and packet
  capture and replay preserve wide numeric fields.
- The [APB5 parity adapters](../components/amba/apb.md#apb5-parity) reuse
  P07 grouped parity. They were delivered with P07 but are P09-owned
  because they map the APB pins and sampling rules.

The [AXI5 coverage matrix](../components/amba/axi.md#axi5-compliance-coverage)
distinguishes baseline checks from optional profiles, mapping across
nontransparent fabrics, and end-to-end memory effects.

Reuse VF's channel checkers rather than maintaining parallel stall and credit
models in HCL. A reusable VF follow-up is a credit policy that checks both
debits and returns against pre-edge availability. HCL owns the AXI pin mapping,
reset-release and `PENDING` rules, and burst/ID state.

## Remaining fabric delivery

The first delivery focuses on sharing an ordered target and keeping
destination queues independent under stalls. Both candidates have focused
composition and Icarus tests on the delivery branch. The
[fabric plan](../communication/module_branch_plan.md#next-delivery-p09-fabric)
records their qualification and remaining CI.

The counted-speedup switch, virtual-channel routers, and mesh/XY routing are
now local [follow-ups in the P09 worktree](../communication/module_branch_plan.md#fabric-follow-ups-in-the-p09-worktree),
separate from the committed first delivery.
The [lightweight fabric follow-up](../communication/module_branch_plan.md#lightweight-action-fabrics)
extracts transport-neutral crossbar and switch cores and qualifies a mixed
credit/ready-valid request/response composition.
The opt-in [recoverable VC router](../components/ready_valid.md#recoverable-virtual-channel-links)
has focused three-hop qualification for selective abort and safe VC reuse.
The [mesh router](../components/ready_valid.md#xy-mesh-routers) and typed XY
calculation also have focused qualification. A
protocol-neutral core owns routing and buffering; ready/valid is a shell.
The four remaining topology and configuration entries do not block the first
delivery.

## Choosing components

- Use APB and SPI endpoints when connecting a design to those standard peripheral protocols.
- Use request/response routers for identified transactions and virtual-channel or speedup switches for queued fabric traffic.

## Start here

- [Standard interfaces guide](../components/standard_interfaces.md)
- [AMBA guides](../components/amba/)
- [Interfaces source](../../lib/src/interfaces/)

## Component catalog

The partition distinguishes the merged endpoints and parity adapters, the two
first-delivery fabric modules, four implemented follow-up entries, and four planned
entries.

| Source subfamily | Module types |
| --- | --- |
| `interconnect/network-on-chip/adapters` | `ReadyValidWormholeConcentrator` |
| `interconnect/network-on-chip/collectives` | `DistributedBarrier` |
| `interconnect/network-on-chip/routers` | `MeshRouter` with `ReadyValidMeshRouter`, `ReadyValidVirtualChannelRouter`, planned `WormholeRouter` with transport attachments |
| `interconnect/network-on-chip/routing` | `DimensionOrderedRouteComputer` |
| `interconnect/request-response` | `ReadyValidRequestResponseRouter` |
| `interconnect/switching` | `ReadyValidCountedSpeedupSwitch`, `ReadyValidVirtualOutputQueueSwitch` |
| `interfaces/amba` | `ApbParityGenerator`, `ApbParityChecker` |
| `interfaces/amba/endpoints` | `ApbCompleter`, `ApbCsrCompleter` |
| `interfaces/spi/endpoints` | `SpiMain`, `SpiSub` |
| `interfaces/configuration` | `SerialConfigurationNetwork` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
