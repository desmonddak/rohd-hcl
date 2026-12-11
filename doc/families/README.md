# Component Family Development Plans

These pages coordinate dependency-ordered PRs, assignments, and implementation
checkpoints. They are not the permanent user documentation and may be retired
as the corresponding work merges. P00 through P08 are on `main` apart from
the follow-ups tracked in the partition. P09 verification is also on `main`;
its fabric delivery remains open. The
[branch plan](../communication/module_branch_plan.md) and
[partition](../communication/module_branch_partition.csv) define ownership;
the public package barrel remains the application import surface.

For component selection and usage, start with the permanent
[component guide and index](../README.md). Contributor workflow is in
[CONTRIBUTING.md](../../CONTRIBUTING.md#adding-a-new-component).

| Branch | Delivery family | Module rows | Shared scopes | Plan |
| --- | --- | ---: | ---: | --- |
| `main` | Merged foundation (P00) | 0 | 12 | [P00 foundation](./p00-foundation.md) |
| `main` (P01) | Compute primitives | 112 | 1 | [P01](./p01-compute-primitives.md) |
| `main` (P02) | Inference foundation | 43 | 0 | [P02](./p02-inference.md) |
| `main` (P03) | Memory and storage | 38 | 4 | [P03](./p03-memory-models.md) |
| `main` (P04) | Ready/Valid transport | 52 | 1 | [P04](./p04-ready-valid.md) |
| `main` (P05) | Credit-controlled transport | 29 | 0 | [P05](./p05-credit-transport.md) |
| `main` (P06) | Dataflow | 40 | 0 | [P06](./p06-dataflow.md) |
| `main` (P07) | Error control | 72 | 0 | [P07](./p07-error-control.md) |
| `main` (P08) | Tagged flow | 101 | 1 | [P08](./p08-tagged-flow.md) |
| `main` (verification and baseline endpoints); `hcl-interfaces-interconnect` (unmerged fabric delivery and local follow-ups) | Interfaces and interconnect | 16 | 0 | [P09](./p09-interfaces-interconnect.md) |

P07 error control and the P09 verification baseline are summarized in the
[delivery checkpoint](../communication/module_branch_plan.md#p07-and-p09-verification-delivery).

P06 and P08 were developed together on `hcl-dataflow-tagged` and are now
part of `main`; see the
[combined delivery](../communication/module_branch_plan.md#p06-and-p08-combined-delivery).
P04 and P05 were developed together on `hcl-ready-valid-credit` and merged
with P03 into `main` in #355; see the
[combined delivery](../communication/module_branch_plan.md#p04-and-p05-combined-delivery).
The three [P03–P05 follow-ups](../communication/module_branch_plan.md#p03p05-follow-ups)
are implemented together on `hcl-p03-p05-followups`.
Module-row totals include baseline references and are not introduction counts.
The P01 delivery introduced 23 modules above its former main baseline; see the
[post-rebase delivery checkpoint](../communication/module_branch_plan.md#p01-delivery-checkpoint-after-rebasing).
Three deferred modules are excluded from these assigned-family counts.

## Updating a Development Plan

Keep only branch scope, dependencies, delivery checks, and historical context
here. Apply the [component ownership rules](../../CONTRIBUTING.md#component-design-and-ownership)
when assigning work. Before merging or retiring a plan, ensure its usage
guidance and examples are available through README-linked topic documentation;
see the [documentation lifecycle](../../CONTRIBUTING.md#documentation-and-development-plans).
