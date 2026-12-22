# P07: Error Control

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Status:** Merged into `main` in [intel/rohd-hcl#360](https://github.com/intel/rohd-hcl/pull/360) (`d02671983`).

**Delivery branch:** `hcl-error-control`. The delivery builds on the P00–P04 and P06 baseline.

Use this family when a stored or transmitted payload needs detection, correction, erasure handling, or decode status. It contains protection codes, BCH, Reed-Solomon, LDPC, CRC, and protected-memory control.

The merged delivery separates clocked BCH and LDPC engines from
ready/valid via `ReadyValidCodecEngineShell` and the existing attachment
policies. See the [engine and shell inventory](../components/ecc.md#engines-and-transport).
APB5 parity adapters are P09-owned consumers of P07 grouped parity.
The [P04 write coalescer](./p04-ready-valid.md) uses the merged
`ProtectedMemoryWriteMerger` but was not part of the P07 delivery.

## Choosing components

- Use parity, Hamming, or Hsiao codes for compact bit-level protection.
- Use BCH or Reed-Solomon when code geometry and correction capacity are explicit design parameters.
- Use LDPC for iterative soft-decision decoding and protected memory for storage paths with integrated protection.

## Start here

- [ECC guide](../components/ecc.md)
- [Parity guide](../components/parity.md)
- [Error-control source](../../lib/src/error_control/)

## Component catalog

The partition is the authoritative ownership inventory. This table lists the current public module types by source subfamily; add new types to the same family when they share its responsibility and dependency contract.

| Source subfamily | Module types |
| --- | --- |
| `error_control/bch` | `BchBerlekampMassey`, `BchChienSearch`, `BchCorrectionStage`, `BchEncoder`, `ReadyValidBchEncoder`, `BchGeneralDecoder`, `BchGeneralPipelinedDecoder`, `ReadyValidBchGeneralPipelinedDecoder`, `BchIterativeEncoder`, `ReadyValidBchIterativeEncoder`, `BchSingleErrorPipelinedDecoder`, `ReadyValidBchSingleErrorPipelinedDecoder`, `ReadyValidBchSingleErrorDecoder`, `BchSingleErrorDecoder`, `BchSyndromeCalculator`, `BchTwoErrorDecoder`, `BchTwoErrorLocator`, `BchTwoErrorPipelinedDecoder`, `ReadyValidBchTwoErrorPipelinedDecoder` |
| `error_control/crc` | `ParallelCrc`, `SerialCrc` |
| `error_control/ldpc` | `LdpcDecoder`, `LdpcEncoder`, `LdpcMinSumCheckNode`, `LdpcMinSumDecoder`, `ReadyValidLdpcMinSumDecoder`, `ReadyValidLdpcEncoder`, `LdpcSyndromeCalculator`, `QcLdpcBankedDecoderState`, `QcLdpcLayeredMinSumDecoder`, `ReadyValidQcLdpcLayeredMinSumDecoder`, `QcLdpcMemoryLayeredMinSumDecoder`, `ReadyValidQcLdpcMemoryLayeredMinSumDecoder`, `QcLdpcTriangularEncoder`, `StorageLdpcPageDecoderAssembler`, `StorageLdpcPageEncoder`, `StorageLdpcReliabilityMonitor`, `StorageLdpcRetryController` |
| `error_control/protection` | `CodecEngine`, `ErrorCheckingReceiver`, `ErrorCheckingTransmitter`, `GroupedParityReceiver`, `GroupedParityTransmitter`, `HammingEccReceiver`, `HammingEccTransmitter`, `HsiaoEccReceiver`, `HsiaoEccTransmitter`, `LaneReliabilitySummary`, `ParityReceiver`, `ParityTransmitter`, `ReadyValidHammingEccAdapter`, `ReadyValidPackedLaneHammingAdapter`, `XorErrorInjector` |
| `error_control/reed-solomon` | `ReadyValidReedSolomonEccAdapter`, `ReedSolomonBerlekampMassey`, `ReedSolomonChienSearch`, `ReedSolomonCombinedLocator`, `ReedSolomonCorrection`, `ReedSolomonDecoder`, `ReedSolomonEncoder`, `ReedSolomonErasureDecoder`, `ReedSolomonErasureLocator`, `ReadyValidReedSolomonErasureDecoder`, `ReedSolomonForneyMagnitude`, `ReedSolomonModifiedSyndrome`, `ReadyValidReedSolomonDecoder`, `ReadyValidReedSolomonEncoder`, `ReedSolomonSyndromeCalculator` |
| `flow_control/ready-valid/adapters` | `ReadyValidCodecEngineShell` |
| `memory/protection` | `ProtectedMemoryRmwController`, `ProtectedMemoryWriteMerger`, `ProtectedSynchronousMemory` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
