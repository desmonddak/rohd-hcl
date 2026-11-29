// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// ring_queue_proof_fixture.dart
// Shared geometry for ring queue proofs and their simulator traces.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// Payload width of the ring queue fixture.
const ringQueueProofWidth = 8;

/// Depth of the ring queue fixture.
const ringQueueProofDepth = 3;

/// The two visibility policies checked at this geometry.
const ringQueueProofPolicies = [
  ReadyValidQueuePolicy.registered,
  ReadyValidQueuePolicy.fallThrough,
];

/// Builds the same plain-payload queue for the proof and both simulators.
ReadyValidQueue<Logic> ringQueueProofFixture(ReadyValidQueuePolicy policy) =>
    ReadyValidQueue(
      clk: Logic(),
      reset: Logic(),
      flush: Logic(),
      upstream:
          ReadyValidInterface(Logic(name: 'd', width: ringQueueProofWidth)),
      downstream:
          ReadyValidInterface(Logic(name: 'd', width: ringQueueProofWidth)),
      depth: ringQueueProofDepth,
      policy: policy,
      storage: ReadyValidQueueStorage.ring,
      almostFullThreshold: ringQueueProofDepth - 1,
      almostEmptyThreshold: 1,
    );
