// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// ready_valid_queue_icarus_test.dart
// Generated RTL coverage for ready/valid queues.
//
// 2026 November 5
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
library;

import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/simcompare.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'ring_queue_proof_fixture.dart';

class _NamedPacket extends LogicStructure {
  final String suffix;

  _NamedPacket({required String name, this.suffix = 'payload'})
      : super([Logic(name: '${name}_$suffix', width: 8)], name: name);

  @override
  _NamedPacket clone({String? name}) =>
      _NamedPacket(name: name ?? this.name, suffix: suffix);
}

class _NamedBufferHarness extends Module {
  _NamedBufferHarness({ReadyValidQueueStorage? storage}) {
    final upstream = ReadyValidInterface(_NamedPacket(name: 'incoming'));
    final downstream = ReadyValidInterface(_NamedPacket(name: 'outgoing'));
    upstream.data <= addInput('data', Logic(width: 8), width: 8);
    upstream.valid <= addInput('valid', Logic());
    downstream.ready <= addInput('ready', Logic());
    final clk = addInput('clk', Logic());
    final reset = addInput('reset', Logic());
    final Logic full;
    if (storage == null) {
      full = ReadyValidFallThroughBuffer<_NamedPacket>(
              clk: clk,
              reset: reset,
              upstream: upstream,
              downstream: downstream)
          .full;
    } else {
      full = ReadyValidQueue<_NamedPacket>(
              clk: clk,
              reset: reset,
              upstream: upstream,
              downstream: downstream,
              depth: 1,
              policy: ReadyValidQueuePolicy.fallThrough,
              storage: storage)
          .full;
    }
    addOutput('out', width: 8) <= downstream.data;
    addOutput('outValid') <= downstream.valid;
    addOutput('inReady') <= upstream.ready;
    addOutput('full') <= full;
  }
}

class _QueueHarness extends Module {
  _QueueHarness(ReadyValidQueueStorage storage, ReadyValidQueuePolicy policy) {
    final upstream = ReadyValidInterface(Logic(name: 'input', width: 8));
    final downstream = ReadyValidInterface(Logic(name: 'output', width: 8));
    upstream.data <= addInput('data', Logic(width: 8), width: 8);
    upstream.valid <= addInput('valid', Logic());
    downstream.ready <= addInput('ready', Logic());
    final queue = ReadyValidQueue<Logic>(
      clk: addInput('clk', Logic()),
      reset: addInput('reset', Logic()),
      upstream: upstream,
      downstream: downstream,
      depth: 1,
      policy: policy,
      storage: storage,
    );
    addOutput('out', width: 8) <= downstream.data;
    addOutput('outValid') <= downstream.valid;
    addOutput('inReady') <= upstream.ready;
    addOutput('full') <= queue.full;
  }
}

List<Vector> _ringBoundaryTrace(ReadyValidQueue<Logic> queue) {
  final bypass = queue.policy == ReadyValidQueuePolicy.fallThrough;
  Map<String, int> status(int used) => {
        'occupancy': used,
        'empty': used == 0 ? 1 : 0,
        'full': used == queue.depth ? 1 : 0,
        'almostFull': used >= queue.almostFullThreshold ? 1 : 0,
        'almostEmpty': used <= queue.almostEmptyThreshold ? 1 : 0,
      };
  final vectors = [
    Vector({
      'clk': 0,
      'reset': 1,
      'flush': 0,
      'upstream_valid': 0,
      'upstream_d': 0,
      'downstream_ready': 0,
    }, {}),
    Vector({'clk': 1}, status(0)),
  ];

  void cycle({
    required int before,
    required int after,
    int? offer,
    int? head,
    bool ready = false,
    bool flush = false,
  }) {
    final visible = before != 0 ? head! : (bypass ? offer : null);
    vectors
      ..add(Vector({
        'clk': 0,
        'reset': 0,
        'flush': flush ? 1 : 0,
        'upstream_valid': offer == null ? 0 : 1,
        'upstream_d': offer ?? 0,
        'downstream_ready': ready ? 1 : 0,
      }, {
        ...status(before),
        'upstream_ready':
            before < queue.depth || (visible != null && ready) ? 1 : 0,
        'downstream_valid': visible == null ? 0 : 1,
        if (visible != null) 'downstream_d': visible,
      }))
      ..add(Vector({'clk': 1}, status(after)));
  }

  cycle(offer: 0xa5, ready: true, before: 0, after: bypass ? 0 : 1);
  cycle(ready: true, before: bypass ? 0 : 1, after: 0, head: 0xa5);

  cycle(offer: 0, before: 0, after: 1);
  cycle(offer: 0xff, before: 1, after: 2, head: 0);
  cycle(offer: 0x80, before: 2, after: 3, head: 0);
  cycle(offer: 0x55, before: 3, after: 3, head: 0);
  cycle(offer: 0xaa, ready: true, before: 3, after: 3, head: 0);
  cycle(ready: true, before: 3, after: 2, head: 0xff);
  cycle(ready: true, before: 2, after: 1, head: 0x80);
  cycle(ready: true, before: 1, after: 0, head: 0xaa);

  cycle(offer: 0x7e, before: 0, after: 1);
  cycle(flush: true, before: 1, after: 0, head: 0x7e);
  cycle(offer: 0x81, before: 0, after: 1);
  cycle(ready: true, before: 1, after: 0, head: 0x81);
  return vectors;
}

void main() {
  tearDown(Simulator.reset);

  for (final policy in ringQueueProofPolicies) {
    test('$policy proof-backed depth-three ring matches both simulators',
        () async {
      final queue = ringQueueProofFixture(policy);
      await queue.build();
      final vectors = _ringBoundaryTrace(queue);
      await SimCompare.checkFunctionalVector(queue, vectors);
      SimCompare.checkIverilogVector(queue, vectors);
    });
  }

  for (final storage in [null, ...ReadyValidQueueStorage.values]) {
    test('$storage fall-through preserves parent-renamed packets under stall',
        () async {
      final dut = _NamedBufferHarness(storage: storage);
      final vectors = [
        Vector({'clk': 0, 'reset': 1, 'data': 17, 'valid': 0, 'ready': 0}, {}),
        Vector({'clk': 1}, {'full': 0}),
        Vector({'clk': 0, 'reset': 0, 'valid': 1},
            {'inReady': 1, 'outValid': 1, 'out': 17}),
        Vector({'clk': 1}, {'full': 1, 'outValid': 1, 'out': 17}),
        Vector({'clk': 0, 'data': 34, 'valid': 0},
            {'inReady': 0, 'outValid': 1, 'out': 17}),
        Vector({'ready': 1}, {'inReady': 1, 'outValid': 1, 'out': 17}),
        Vector({'clk': 1}, {'full': 0, 'outValid': 0}),
      ];
      await dut.build();
      await SimCompare.checkFunctionalVector(dut, vectors);
      SimCompare.checkIverilogVector(dut, vectors);
    });
  }

  test('single-entry buffer checks declared packets across a packed bridge',
      () {
    for (final mode in SingleEntryBufferMode.values) {
      for (var packedIndex = 0; packedIndex < 3; packedIndex++) {
        final payloads = <Logic>[
          _NamedPacket(name: 'incoming'),
          _NamedPacket(name: 'outgoing', suffix: 'different'),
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
        final compatible = <Logic>[
          _NamedPacket(name: 'incoming'),
          _NamedPacket(name: 'outgoing'),
        ]..insert(packedIndex, Logic(width: 8));
        expect(
            () => configureSingleEntryBuffer<Logic>(
                  clk: Logic(),
                  reset: Logic(),
                  occupied: Logic(),
                  upstream: ReadyValidInterface(compatible[0]),
                  downstream: IrrevocableReadyValidInterface(compatible[1]),
                  storedData: compatible[2],
                  mode: mode,
                  name: 'buffer',
                ),
            returnsNormally);
      }
      expect(
          () => configureSingleEntryBuffer<_NamedPacket>(
                clk: Logic(),
                reset: Logic(),
                occupied: Logic(),
                upstream: ReadyValidInterface(_NamedPacket(name: 'incoming')),
                downstream: IrrevocableReadyValidInterface(
                    _NamedPacket(name: 'outgoing')),
                storedData: _NamedPacket(name: 'stored'),
                mode: mode,
                name: 'buffer',
              ),
          returnsNormally);
    }
  });

  for (final storage in ReadyValidQueueStorage.values) {
    for (final policy in ReadyValidQueuePolicy.values) {
      test('$storage $policy matches Icarus on full replacement', () async {
        final dut = _QueueHarness(storage, policy);
        final vectors = [
          Vector(
              {'clk': 0, 'reset': 1, 'data': 17, 'valid': 0, 'ready': 0}, {}),
          Vector({'clk': 1}, {'full': 0}),
          Vector({'clk': 0, 'reset': 0, 'valid': 1}, {'inReady': 1}),
          Vector({'clk': 1}, {'full': 1, 'outValid': 1, 'out': 17}),
          Vector({'clk': 0, 'data': 34, 'ready': 1}, {'inReady': 1, 'out': 17}),
          Vector({'clk': 1}, {'full': 1, 'out': 34}),
          Vector({'clk': 0, 'valid': 0}, {}),
          Vector({'clk': 1}, {'full': 0, 'outValid': 0}),
        ];
        await dut.build();
        await SimCompare.checkFunctionalVector(dut, vectors);
        SimCompare.checkIverilogVector(dut, vectors);
      });
    }
  }
}
