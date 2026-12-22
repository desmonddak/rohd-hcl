# P09: Interfaces and Interconnect

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Verification:** `hcl-axi5-compliance` was delivered to `main` in [intel/rohd-hcl#359](https://github.com/intel/rohd-hcl/pull/359), with follow-ups in [intel/rohd-hcl#360](https://github.com/intel/rohd-hcl/pull/360).

**Fabric and NoC:** `hcl-interfaces-interconnect` merged into `main` in #363.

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

## Merged fabric and NoC

The ordered request/response router and buffered virtual-output-queue switch
have focused composition and Icarus tests. The
[fabric plan](../communication/module_branch_plan.md#p09-fabric-delivery)
records their scope and qualification.

The [counted-speedup and VC qualification](../communication/module_branch_plan.md#p09-fabric-qualification)
and the mesh router are also merged.
The [lightweight action fabrics](../communication/module_branch_plan.md#lightweight-action-fabrics)
provide transport-neutral crossbar and switch cores and qualify a mixed
credit/ready-valid request/response composition.
The opt-in [recoverable VC router](../components/ready_valid.md#recoverable-virtual-channel-links)
has focused three-hop qualification for selective abort and safe VC reuse.
The [mesh router](../components/ready_valid.md#xy-mesh-routers) and typed XY
calculation also have focused qualification. A
protocol-neutral core owns routing and buffering; ready/valid is a shell.
The delivery also includes a tagged non-coherent request/response fabric,
additional route computers, mesh and ring networks, packetization, flit width
conversion, and AXI4-Stream mesh bridges. See the
[interconnect guide](../components/interconnect.md) for boundaries and examples.
The four remaining router, topology, and configuration candidates need a
specific use case and are not claims of missing functionality.

## Choosing components

- Use APB and SPI endpoints when connecting a design to those standard peripheral protocols.
- Use request/response routers for identified transactions and virtual-channel or speedup switches for queued fabric traffic.

## Start here

- [Standard interfaces guide](../components/standard_interfaces.md)
- [AMBA guides](../components/amba/)
- [Interfaces source](../../lib/src/interfaces/)

## Component catalog

The partition distinguishes 41 merged module assignments from four planned
entries. Components below are merged unless marked planned.

| Source subfamily | Module types |
| --- | --- |
| `interconnect/network-on-chip/adapters` | Planned `ReadyValidWormholeConcentrator` |
| `interconnect/network-on-chip/collectives` | Planned `DistributedBarrier` |
| `interconnect/network-on-chip/packetization` | `AxiStreamMeshIngressBridge`, `AxiStreamMeshEgressBridge`, `FlitWidthDownsizer`, `ReadyValidFlitWidthDownsizer`, `FlitWidthUpsizer`, `ReadyValidFlitWidthUpsizer`, `NocPacketizer`, `ReadyValidNocPacketizer`, `NocDepacketizer`, `ReadyValidNocDepacketizer` |
| `interconnect/network-on-chip/routers` | `MeshRouter`, `ReadyValidMeshRouter`, `VirtualChannelRouter`, `ReadyValidVirtualChannelRouter`, `ReadyValidRecoverableVirtualChannelRouter`, `VirtualChannelRecoveryEndpointCore`, `ReadyValidVirtualChannelRecoveryEndpoint`; planned `ReadyValidWormholeRouter` |
| `interconnect/network-on-chip/routing` | `DimensionOrderedRouteComputer`, `LookaheadRouteComputer`, `MeshRouteCandidateComputer`, `RingRouteComputer`, `TableRouteComputer` |
| `interconnect/network-on-chip/topologies` | `MeshNetwork`, `ReadyValidMeshNetwork`, `RingRouter`, `RingNetwork`, `ReadyValidRingNetwork` |
| `interconnect/request-response` | `RequestResponseRouter`, `ReadyValidRequestResponseRouter`, `RequestResponseFabric`, `ReadyValidRequestResponseFabric` |
| `interconnect/switching` | `VirtualOutputQueueSwitch`, `ReadyValidCountedSpeedupSwitch`, `ReadyValidVirtualOutputQueueSwitch` |
| `interfaces/amba` | `ApbParityGenerator`, `ApbParityChecker` |
| `interfaces/amba/endpoints` | `ApbAddressDecoder`, `ApbCompleter`, `ApbCsrCompleter` |
| `interfaces/spi/endpoints` | `SpiMain`, `SpiSub` |
| `interfaces/configuration` | Planned `SerialConfigurationNetwork` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
