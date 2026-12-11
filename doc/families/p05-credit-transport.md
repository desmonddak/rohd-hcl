# P05: Credit-Controlled Transport

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Status:** Merged into `main` with P03 and P04 in #355; `CreditCarrySaveMultiplier` is on `hcl-p03-p05-followups`.

Use this family when capacity must be provisioned ahead of a transfer or a same-cycle ready path is not appropriate. Credit components make capacity, ownership, return timing, and cross-protocol conversion explicit.

## Choosing components

- Use `CreditFifo` for a one-to-one credited path with explicit storage depth.
- Use credit muxes and selective forks when each source or destination needs independent credit ownership.
- Use credit/ReadyValid adapters only at an actual protocol boundary and select the same-cycle policy deliberately.

## Cores and attachments

`TokenBucket` is the protocol-neutral accounting core beneath
`ReadyValidTokenBucket`. `CreditIngressAttachmentPolicy` and
`CreditEgressAttachmentPolicy` attach any action core to a credited boundary;
see [cores and their shells](../components/protocol_composition.md#transport-cores-and-their-shells).
`CreditCarrySaveMultiplier` reuses the stallable multiply datapath and credit
attachments. Operand credits return on dispatch from reserved pair slots;
product credits account independently for slots at the receiver.

## Start here

- [Credit guide](../components/credit.md)
- [Transport architecture](../communication/protocol_wrapper_migration.md)
- [Credit source](../../lib/src/flow_control/credit/)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `flow_control/credit/accounting` | `CountedCreditCounter`, `CreditCounter`, `CreditReturnCoalescer`, `ModuloCreditTracker`, `TokenBucket` |
| `flow_control/credit/adapters` | `CreditCarrySaveMultiplier`, `CreditToReadyValidAdapter`, `MultiPoolCreditToReadyValidAdapter`, `ReadyValidCreditGate`, `ReadyValidMultiPoolCreditGate`, `ReadyValidToCreditAdapter`, `ReadyValidTokenBucket`, `RoundRobinSharedPoolAdapter`, `SharedPoolCreditToReadyValidAdapter` |
| `flow_control/credit/cdc` | `CreditAsyncFifoBridge`, `GrayCumulativeCreditCdc`, `MultiPoolCreditAsyncFifoBridge`, `SharedPoolCreditAsyncFifoBridge` |
| `flow_control/credit/control` | `MultiPoolCreditAdmissionController` |
| `flow_control/credit/queues` | `CreditFifo` |
| `flow_control/credit/routing` | `CreditPolicyMux`, `CreditRoundRobinMux`, `CreditSelectiveFork`, `CreditToReadyValidPolicyMux`, `CreditToReadyValidRoundRobinMux`, `CreditToReadyValidSelectiveFork`, `ReadyValidToCreditPolicyMux`, `ReadyValidToCreditRoundRobinMux`, `ReadyValidToCreditSelectiveFork` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
