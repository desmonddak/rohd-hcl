// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// ready_valid_queue_test.dart
// Tests for ready/valid queue storage and visibility policies.
//
// 2026 November 5
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'ring_queue_proof_fixture.dart';

class _Packet extends LogicStructure {
  Logic get payload => elements.single;

  _Packet({String? name})
      : super([Logic(name: 'payload', width: 8)], name: name ?? 'packet');

  @override
  _Packet clone({String? name}) => _Packet(name: name ?? this.name);
}

void main() {
  tearDown(Simulator.reset);

  test('single-entry buffer checks all declared payloads across packed storage',
      () {
    for (final mode in SingleEntryBufferMode.values) {
      for (var packedIndex = 0; packedIndex < 3; packedIndex++) {
        final payloads = <Logic>[
          FixedPoint(integerWidth: 3, fractionWidth: 4),
          FixedPoint(integerWidth: 4, fractionWidth: 4, signed: false),
        ]..insert(packedIndex, Logic(width: 8));
        expect(
            () => configureSingleEntryBuffer<Logic>(
                  clk: Logic(),
                  reset: Logic(),
                  occupied: Logic(),
                  upstream: ReadyValidInterface(payloads[0]),
                  downstream: IrrevocableReadyValidInterface(payloads[1]),
                  storedData: payloads[2],
                  mode: mode,
                  name: 'buffer',
                ),
            throwsA(isA<PortTypeException>()));
      }
      expect(
          () => configureSingleEntryBuffer<Logic>(
                clk: Logic(),
                reset: Logic(),
                occupied: Logic(),
                upstream: ReadyValidInterface(
                    FixedPoint(integerWidth: 3, fractionWidth: 4)),
                downstream: IrrevocableReadyValidInterface(
                    FixedPoint(integerWidth: 3, fractionWidth: 4)),
                storedData: Logic(width: 8),
                mode: mode,
                name: 'buffer',
              ),
          returnsNormally);
    }
  });

  const payloadWidth = 8;
  for (final storage in ReadyValidQueueStorage.values) {
    for (final policy in ReadyValidQueuePolicy.values) {
      for (final depth in [1, 3]) {
        // The formal suite runs the proof or this simulation for these cases.
        if (storage == ReadyValidQueueStorage.ring &&
            depth == ringQueueProofDepth &&
            payloadWidth == ringQueueProofWidth &&
            ringQueueProofPolicies.contains(policy)) {
          continue;
        }
        test(
          '$storage $policy depth $depth preserves transfers',
          () => expectQueueTransfers(
            storage: storage,
            policy: policy,
            depth: depth,
            payloadWidth: payloadWidth,
          ),
        );
      }
    }
  }

  for (final storage in ReadyValidQueueStorage.values) {
    for (final policy in ReadyValidQueuePolicy.values) {
      test('$storage $policy replaces a full typed entry', () async {
        final clk = SimpleClockGenerator(10).clk;
        final reset = Logic();
        final upstream = ReadyValidInterface<_Packet>(_Packet());
        final downstream = ReadyValidInterface<_Packet>(_Packet());
        final queue = ReadyValidQueue<_Packet>(
          clk: clk,
          reset: reset,
          upstream: upstream,
          downstream: downstream,
          depth: 1,
          policy: policy,
          storage: storage,
        );
        await queue.build();
        expect(queue.upstream.data, isA<_Packet>());
        expect(queue.downstream.data, isA<_Packet>());
        unawaited(Simulator.run());
        try {
          reset.inject(1);
          upstream.valid.inject(0);
          downstream.ready.inject(0);
          await clk.nextPosedge;
          await clk.nextNegedge;
          reset.inject(0);
          upstream.valid.inject(1);
          upstream.data.payload.inject(17);
          await clk.nextPosedge;
          await clk.nextNegedge;
          expect(queue.full.value.toBool(), isTrue);
          expect(downstream.data.payload.value.toInt(), 17);

          upstream.data.payload.inject(34);
          downstream.ready.inject(1);
          await clk.nextPosedge;
          expect(upstream.ready.previousValue!.toBool(), isTrue);
          expect(downstream.valid.previousValue!.toBool(), isTrue);
          expect(downstream.data.payload.previousValue!.toInt(), 17);
          await clk.nextNegedge;
          expect(queue.full.value.toBool(), isTrue);
          expect(downstream.data.payload.value.toInt(), 34);

          upstream.valid.inject(0);
          downstream.ready.inject(0);
          await clk.nextPosedge;
          await clk.nextNegedge;
          expect(downstream.valid.value.toBool(), isTrue);
          expect(downstream.data.payload.value.toInt(), 34);
        } finally {
          await Simulator.endSimulation();
        }
      });
    }
  }

  test('queue rejects invalid depth and thresholds', () {
    ReadyValidQueue<Logic> makeQueue(int depth, {int? almostFullThreshold}) =>
        ReadyValidQueue<Logic>(
          clk: Logic(),
          reset: Logic(),
          upstream: ReadyValidInterface(Logic(width: 8)),
          downstream: ReadyValidInterface(Logic(width: 8)),
          depth: depth,
          almostFullThreshold: almostFullThreshold,
        );

    expect(() => makeQueue(0), throwsArgumentError);
    expect(() => makeQueue(1, almostFullThreshold: 2), throwsArgumentError);
  });

  test('ready-valid storage rejects incompatible payload domains', () async {
    final first =
        BinaryExtensionField(modulus: BinaryPolynomial(BigInt.from(11)));
    final second =
        BinaryExtensionField(modulus: BinaryPolynomial(BigInt.from(13)));
    final constructors = <Module Function(
        ReadyValidInterface<Logic>, ReadyValidInterface<Logic>)>[
      (up, down) => ReadyValidRegister<Logic>(
          clk: Logic(), reset: Logic(), upstream: up, downstream: down),
      (up, down) => ReadyValidFallThroughBuffer<Logic>(
          clk: Logic(), reset: Logic(), upstream: up, downstream: down),
      (up, down) => ReadyValidElasticPipeline<Logic>(
          clk: Logic(),
          reset: Logic(),
          upstream: up,
          downstream: down,
          depth: 2),
      for (final storage in ReadyValidQueueStorage.values)
        (up, down) => ReadyValidQueue<Logic>(
            clk: Logic(),
            reset: Logic(),
            upstream: up,
            downstream: down,
            depth: 2,
            storage: storage),
    ];
    for (final construct in constructors) {
      expect(
        () => construct(
          ReadyValidInterface<Logic>(GfLogic(first, name: 'data')),
          ReadyValidInterface<Logic>(GfLogic(second, name: 'data')),
        ),
        throwsA(isA<PortTypeException>()),
      );
      final packed = construct(
        ReadyValidInterface<Logic>(GfLogic(first, name: 'data')),
        ReadyValidInterface<Logic>(Logic(name: 'data', width: 3)),
      );
      await packed.build();
      final reversePacked = construct(
        ReadyValidInterface<Logic>(Logic(name: 'data', width: 3)),
        ReadyValidInterface<Logic>(GfLogic(first, name: 'data')),
      );
      await reversePacked.build();
      final matching = construct(
        ReadyValidInterface<Logic>(GfLogic(first, name: 'data')),
        ReadyValidInterface<Logic>(GfLogic(first, name: 'data')),
      );
      await matching.build();
    }
  });
}
