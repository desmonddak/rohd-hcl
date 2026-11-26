# P09: Interfaces and Interconnect

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Branch:** `hcl-interfaces-interconnect`  
**Requires:** `main` (merged P00 foundation), `P01`, `P02`, `P03`, `P04`, `P05`, `P08`

Use this family to terminate standard interfaces or move traffic between endpoints. It contains AMBA/SPI endpoint modules and ready/valid routers and switches whose arbitration and queueing semantics are part of the interconnect contract.

## Choosing components

- Use APB and SPI endpoints when connecting a design to those standard peripheral protocols.
- Use request/response routers for identified transactions and virtual-channel or speedup switches for queued fabric traffic.

## Start here

- [Standard interfaces guide](../components/standard_interfaces.md)
- [AMBA guides](../components/amba/)
- [Interfaces source](../../lib/src/interfaces/)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `interconnect/network-on-chip/adapters` | `ReadyValidWormholeConcentrator` |
| `interconnect/network-on-chip/collectives` | `DistributedBarrier` |
| `interconnect/network-on-chip/routers` | `ReadyValidMeshRouter`, `ReadyValidVirtualChannelRouter`, `ReadyValidWormholeRouter` |
| `interconnect/network-on-chip/routing` | `DimensionOrderedRouteComputer` |
| `interconnect/request-response` | `ReadyValidRequestResponseRouter` |
| `interconnect/switching` | `ReadyValidCountedSpeedupSwitch`, `ReadyValidVirtualOutputQueueSwitch` |
| `interfaces/amba/endpoints` | `ApbCompleter`, `ApbCsrCompleter` |
| `interfaces/spi/endpoints` | `SpiMain`, `SpiSub` |
| `interfaces/configuration` | `SerialConfigurationNetwork` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
