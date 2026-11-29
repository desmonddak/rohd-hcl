// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// ring_queue_proof_fixture.dart
// Shared queue fixtures and transfer checks for proofs and simulation.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:collection';
import 'dart:math';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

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
    _queue(
      clk: Logic(),
      reset: Logic(),
      flush: Logic(),
      upstream: _endpoint(ringQueueProofWidth),
      downstream: _endpoint(ringQueueProofWidth),
      depth: ringQueueProofDepth,
      policy: policy,
      storage: ReadyValidQueueStorage.ring,
    );

ReadyValidInterface<Logic> _endpoint(int width) =>
    ReadyValidInterface(Logic(name: 'd', width: width));

ReadyValidQueue<Logic> _queue({
  required Logic clk,
  required Logic reset,
  required Logic flush,
  required ReadyValidInterface<Logic> upstream,
  required ReadyValidInterface<Logic> downstream,
  required int depth,
  required ReadyValidQueuePolicy policy,
  required ReadyValidQueueStorage storage,
}) =>
    ReadyValidQueue(
      clk: clk,
      reset: reset,
      flush: flush,
      upstream: upstream,
      downstream: downstream,
      depth: depth,
      policy: policy,
      storage: storage,
      almostFullThreshold: depth - 1,
      almostEmptyThreshold: 1,
    );

/// Checks occupancy, ordered transfers, and flush on a 300-cycle trace.
Future<void> expectQueueTransfers({
  required ReadyValidQueueStorage storage,
  required ReadyValidQueuePolicy policy,
  required int depth,
  required int payloadWidth,
}) async {
  final clk = SimpleClockGenerator(10).clk;
  final reset = Logic();
  final flush = Logic();
  final upstream = _endpoint(payloadWidth);
  final downstream = _endpoint(payloadWidth);
  final queue = _queue(
    clk: clk,
    reset: reset,
    flush: flush,
    upstream: upstream,
    downstream: downstream,
    depth: depth,
    policy: policy,
    storage: storage,
  );
  await queue.build();
  unawaited(Simulator.run());
  try {
    reset.inject(1);
    flush.inject(0);
    upstream.valid.inject(0);
    upstream.data.inject(0);
    downstream.ready.inject(0);
    await clk.nextPosedge;
    await clk.nextNegedge;
    reset.inject(0);

    final expected = ListQueue<int>();
    final random = Random(923);
    final configuration = '$storage $policy depth $depth';
    for (var cycle = 0; cycle < 300; cycle++) {
      final value = random.nextInt(1 << payloadWidth);
      upstream.valid.inject(random.nextBool() ? 1 : 0);
      upstream.data.inject(value);
      downstream.ready.inject(random.nextBool() ? 1 : 0);

      final reason = '$configuration cycle $cycle';
      expect(queue.occupancy.value.toInt(), expected.length, reason: reason);
      expect(queue.empty.value.toBool(), expected.isEmpty, reason: reason);
      expect(queue.full.value.toBool(), expected.length == depth,
          reason: reason);
      expect(queue.almostFull.value.toBool(), expected.length >= depth - 1,
          reason: reason);
      expect(queue.almostEmpty.value.toBool(), expected.length <= 1,
          reason: reason);

      await clk.nextPosedge;
      final inputAccepted = upstream.ready.previousValue!.toBool() &&
          upstream.valid.previousValue!.toBool();
      final outputValid = downstream.valid.previousValue!.toBool();
      final outputAccepted =
          outputValid && downstream.ready.previousValue!.toBool();
      if (outputValid) {
        if (expected.isEmpty) {
          expect(policy, ReadyValidQueuePolicy.fallThrough, reason: reason);
          expect(downstream.data.previousValue!.toInt(), value, reason: reason);
        } else {
          expect(downstream.data.previousValue!.toInt(), expected.first,
              reason: reason);
        }
      }
      if (outputAccepted && expected.isNotEmpty) {
        expected.removeFirst();
        if (inputAccepted) {
          expected.addLast(value);
        }
      } else if (inputAccepted && !outputAccepted) {
        expected.addLast(value);
      }

      await clk.nextNegedge;
    }

    upstream.valid.inject(0);
    downstream.ready.inject(0);
    flush.inject(1);
    await clk.nextPosedge;
    await clk.nextNegedge;
    expect(queue.occupancy.value.toInt(), 0, reason: '$configuration flush');
    expect(queue.empty.value.toBool(), isTrue, reason: '$configuration flush');
  } finally {
    await Simulator.endSimulation();
  }
}
