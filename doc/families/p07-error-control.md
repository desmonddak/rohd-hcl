# P07: Error Control

Development plan; use the [component guide](../README.md) for lasting usage
documentation and [contribution guidance](../../CONTRIBUTING.md) for workflow.

**Branch:** `hcl-error-control`  
**Requires:** `main` (merged P00 foundation), `P01`, `P02`, `P03`, `P04`, `P06`

Use this family when a stored or transmitted payload needs detection, correction, erasure handling, or decode status. It contains protection codes, BCH, Reed-Solomon, LDPC, CRC, and protected-memory control.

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
| `error_control/bch` | `BchBerlekampMassey`, `BchChienSearch`, `BchCorrectionStage`, `BchEncoder`, `BchGeneralDecoder`, `BchGeneralPipelinedDecoder`, `BchIterativeEncoder`, `BchPipelinedDecoder`, `BchReadyValidDecoder`, `BchSingleErrorDecoder`, `BchSyndromeCalculator`, `BchTwoErrorDecoder`, `BchTwoErrorLocator`, `BchTwoErrorPipelinedDecoder` |
| `error_control/crc` | `ParallelCrc`, `SerialCrc` |
| `error_control/ldpc` | `LdpcEncoder`, `LdpcMinSumCheckNode`, `LdpcMinSumDecoder`, `LdpcReadyValidEncoder`, `LdpcSyndromeCalculator`, `QcLdpcBankedDecoderState`, `QcLdpcLayeredMinSumDecoder`, `QcLdpcMemoryLayeredMinSumDecoder`, `QcLdpcTriangularEncoder`, `StorageLdpcPageDecoderAssembler`, `StorageLdpcPageEncoder`, `StorageLdpcReliabilityMonitor`, `StorageLdpcRetryController` |
| `error_control/protection` | `ErrorCheckingReceiver`, `ErrorCheckingTransmitter`, `GroupedParityReceiver`, `GroupedParityTransmitter`, `HammingEccReceiver`, `HammingEccTransmitter`, `HsiaoEccReceiver`, `HsiaoEccTransmitter`, `LaneReliabilitySummary`, `ParityReceiver`, `ParityTransmitter`, `ReadyValidHammingEccAdapter`, `ReadyValidPackedLaneHammingAdapter`, `XorErrorInjector` |
| `error_control/reed-solomon` | `ReadyValidReedSolomonEccAdapter`, `ReedSolomonBerlekampMassey`, `ReedSolomonChienSearch`, `ReedSolomonCombinedLocator`, `ReedSolomonCorrection`, `ReedSolomonDecoder`, `ReedSolomonEncoder`, `ReedSolomonErasureDecoder`, `ReedSolomonErasureLocator`, `ReedSolomonErasureReadyValidDecoder`, `ReedSolomonForneyMagnitude`, `ReedSolomonModifiedSyndrome`, `ReedSolomonReadyValidDecoder`, `ReedSolomonReadyValidEncoder`, `ReedSolomonSyndromeCalculator` |
| `memory/protection` | `ProtectedMemoryRmwController`, `ProtectedMemoryWriteMerger`, `ProtectedSynchronousMemory` |

## Updating This Plan

Follow the [contribution checklist](../../CONTRIBUTING.md#adding-a-new-component).
While this plan is active, keep its assignments and dependency inventory current.
Maintain usage and examples in the permanent topic docs linked by
[doc/README.md](../README.md), not solely in this plan.
