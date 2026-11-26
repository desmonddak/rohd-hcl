# P00: Merged Foundation (Development Record)

**Baseline:** `main`

**Status:** merged (historical branch: `P00_arithmetic`)

P00 is a historical ownership label in the
[development partition](../communication/module_branch_partition.csv), not a
pending branch or a user-facing component family. The foundation is already on
main; later work extends it rather than recreating its components.

## Permanent Documentation

The foundation's usage and construction guidance lives in the documents reached
from the [component guide and index](../README.md):

| Topic | Canonical documentation |
| --- | --- |
| Choosing components and interfaces | [Component selection](../README.md#choosing-and-composing-components) |
| Ready/valid contract variants and retained offers | [Interfaces and handshaking](../components/ready_valid.md#interfaces-and-handshaking) |
| Direct, ready/valid, valid-only, and credit boundaries | [Protocol composition](../components/protocol_composition.md#choosing-a-boundary) |
| Typed core requests, functors, bindings, and attachments | [Core construction](../components/protocol_composition.md#core-request-and-binding) |
| Base FIFO and memory implementations | [FIFO](../components/fifo.md), [memory](../components/memory.md), and [behavioral models](../components/behavioral_models.md) |
| Adding components, configuration/source views, and documentation | [Contribution checklist](../../CONTRIBUTING.md#adding-a-new-component) and [component authoring](../Component.md) |

Update those documents as implementations change. This page only preserves
historical planning context and navigation; users must not need it to use the
merged foundation.
