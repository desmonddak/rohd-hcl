# Component Family Development Plans

These pages coordinate dependency-ordered PRs, assignments, and implementation
checkpoints. They are not the permanent user documentation and may be retired
as the corresponding work merges. P00 is already merged into `main`. The
[branch plan](../communication/module_branch_plan.md) and
[partition](../communication/module_branch_partition.csv) define ownership;
the public package barrel remains the application import surface.

For component selection and usage, start with the permanent
[component guide and index](../README.md). Contributor workflow is in
[CONTRIBUTING.md](../../CONTRIBUTING.md#adding-a-new-component).

| Branch | Delivery family | Module rows | Shared scopes | Plan |
| --- | --- | ---: | ---: | --- |
| `main` | Merged foundation (P00) | 0 | 12 | [P00 foundation](./p00-foundation.md) |
| `hcl-compute-primitives` | Compute primitives | 112 | 1 | [P01](./p01-compute-primitives.md) |
| `hcl-inference` | Inference foundation | 43 | 0 | [P02](./p02-inference.md) |
| `hcl-memory-models` | Memory and storage | 32 | 3 | [P03](./p03-memory-models.md) |
| `hcl-ready-valid` | Ready/Valid transport | 54 | 1 | [P04](./p04-ready-valid.md) |
| `hcl-credit-transport` | Credit-controlled transport | 29 | 0 | [P05](./p05-credit-transport.md) |
| `hcl-dataflow` | Dataflow | 40 | 0 | [P06](./p06-dataflow.md) |
| `hcl-error-control` | Error control | 61 | 0 | [P07](./p07-error-control.md) |
| `hcl-tagged-flow` | Tagged flow | 100 | 1 | [P08](./p08-tagged-flow.md) |
| `hcl-interfaces-interconnect` | Interfaces and interconnect | 14 | 0 | [P09](./p09-interfaces-interconnect.md) |

P04 and P05 are delivered together on `hcl-ready-valid-credit`; see the
[combined delivery](../communication/module_branch_plan.md#p04-and-p05-combined-delivery).
Module-row totals include baseline references and are not introduction counts.
The current `P01_compute` branch supplies 23 new modules above main; see the
[post-rebase delivery checkpoint](../communication/module_branch_plan.md#p01-delivery-checkpoint-after-rebasing).
Three deferred modules are excluded from these assigned-family counts.

## Updating a Development Plan

Keep only branch scope, dependencies, delivery checks, and historical context
here. Apply the [component ownership rules](../../CONTRIBUTING.md#component-design-and-ownership)
when assigning work. Before merging or retiring a plan, ensure its usage
guidance and examples are available through README-linked topic documentation;
see the [documentation lifecycle](../../CONTRIBUTING.md#documentation-and-development-plans).
