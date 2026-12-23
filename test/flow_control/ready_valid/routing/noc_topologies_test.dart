// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// noc_topologies_test.dart
// End-to-end tests for ReadyValidMeshNetwork and ReadyValidRingNetwork
// (unidirectional and bidirectional with bubble flow control).
//
// 2026 December 11
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:rohd_hcl/rohd_hcl_test.dart' show SimCompare, Vector;
import 'package:test/test.dart';

typedef _TrafficWord = ({int destination, int value});

Future<void> _settle() {
  final done = Completer<void>();
  Simulator.registerAction(Simulator.time + 1, done.complete);
  return done.future;
}

Future<void> _checkMixedTraffic<T extends Logic>({
  required Logic clk,
  required Logic reset,
  required List<ReadyValidInterface<T>> upstreams,
  required List<ReadyValidInterface<T>> downstreams,
  required Logic Function(T) payload,
  required void Function(T, int) driveDestination,
  required int Function(T) readDestination,
  Module? rtlReplay,
}) async {
  final nodeCount = upstreams.length;
  const repetitions = 3;
  final pending = List.generate(
    nodeCount,
    (source) => <_TrafficWord>[
      for (var sequence = 0; sequence < repetitions; sequence++)
        for (var offset = 0; offset < nodeCount; offset++)
          (
            destination: (source + offset) % nodeCount,
            value: (source << 10) |
                (((source + offset) % nodeCount) << 6) |
                sequence,
          ),
    ],
  );
  final accepted = <int>{};
  final delivered = <int>{};
  final nextSequence = List.generate(
    nodeCount,
    (_) => List<int>.filled(nodeCount, 0),
  );
  final stalledOutput = List<LogicValue?>.filled(nodeCount, null);
  var sawInputStall = false;
  var sawOutputStall = false;
  var longStallOfferCycles = 0;
  var completedCycles = 0;
  final total = nodeCount * nodeCount * repetitions;
  final vectors = <Vector>[];

  void record({required bool check}) {
    if (rtlReplay == null) {
      return;
    }
    final inputs = {
      for (final port in rtlReplay.inputs.entries) port.key: port.value.value,
    };
    final outputs = {
      if (check)
        for (final port in rtlReplay.outputs.entries)
          if (port.value.value.isValid) port.key: port.value.value,
    };
    vectors
      ..add(Vector({...inputs, 'clk': 0}, outputs))
      ..add(Vector({...inputs, 'clk': 1}, {}));
  }

  for (var node = 0; node < nodeCount; node++) {
    upstreams[node].valid.put(0);
    driveDestination(upstreams[node].data, node);
    payload(upstreams[node].data).put(0);
    downstreams[node].ready.put(0);
  }
  reset.put(1);
  unawaited(Simulator.run());
  try {
    await clk.nextNegedge;
    await _settle();
    record(check: false);
    await clk.nextNegedge;
    reset.put(0);

    for (var cycle = 0; cycle < 700; cycle++) {
      for (var node = 0; node < nodeCount; node++) {
        final source = upstreams[node];
        if (pending[node].isEmpty) {
          source.valid.put(0);
        } else {
          final word = pending[node].first;
          source.valid.put(1);
          driveDestination(source.data, word.destination);
          payload(source.data).put(word.value);
        }
        final longStall = node == 0 && cycle < 30;
        final intermittentStall = cycle < 180 && (cycle + node * 3) % 11 < 4;
        downstreams[node].ready.put(longStall || intermittentStall ? 0 : 1);
      }
      await _settle();

      for (var source = 0; source < nodeCount; source++) {
        final input = upstreams[source];
        if (input.valid.value == LogicValue.one) {
          if (input.ready.value == LogicValue.one) {
            expect(accepted.add(pending[source].removeAt(0).value), isTrue);
          } else {
            sawInputStall = true;
          }
        }
      }
      for (var destination = 0; destination < nodeCount; destination++) {
        final output = downstreams[destination];
        final held = stalledOutput[destination];
        if (held != null) {
          expect(output.valid.value, LogicValue.one,
              reason: 'output $destination withdrew its stalled offer');
          expect(output.data.value, held,
              reason: 'output $destination changed its stalled offer');
        }
        final valid = output.valid.value == LogicValue.one;
        final ready = output.ready.value == LogicValue.one;
        stalledOutput[destination] = valid && !ready ? output.data.value : null;
        if (valid && !ready) {
          sawOutputStall = true;
          if (destination == 0 && cycle < 30) {
            longStallOfferCycles++;
          }
        }
        if (valid && ready) {
          final value = payload(output.data).value.toInt();
          final source = value >> 10;
          final encodedDestination = (value >> 6) & 0xf;
          final sequence = value & 0x3f;
          expect(source, inInclusiveRange(0, nodeCount - 1));
          expect(encodedDestination, destination);
          expect(readDestination(output.data), destination);
          expect(accepted.contains(value), isTrue,
              reason: 'unaccepted or corrupted word $value');
          expect(delivered.add(value), isTrue, reason: 'duplicate word $value');
          expect(sequence, nextSequence[source][destination]++,
              reason: 'source $source to destination $destination reordered');
        }
      }

      record(check: true);
      await clk.nextNegedge;
      if (accepted.length == total && delivered.length == total) {
        if (++completedCycles == 6) {
          break;
        }
      }
    }

    expect(accepted.length, total, reason: 'not all sources made progress');
    expect(delivered.length, total, reason: 'not all accepted words arrived');
    expect(pending.every((queue) => queue.isEmpty), isTrue);
    expect(sawInputStall, isTrue);
    expect(sawOutputStall, isTrue);
    expect(longStallOfferCycles, greaterThanOrEqualTo(3));
    expect(completedCycles, 6, reason: 'network did not drain');
  } finally {
    await Simulator.endSimulation();
  }
  if (rtlReplay != null) {
    SimCompare.checkIverilogVector(rtlReplay, vectors);
  }
}

void main() {
  tearDown(Simulator.reset);

  group('ReadyValidMeshNetwork', () {
    for (final (columns, rows, order) in [
      (3, 2, DimensionOrder.xy),
      (3, 2, DimensionOrder.yx),
      (1, 3, DimensionOrder.xy),
    ]) {
      test('${columns}x$rows ${order.name} mixed traffic with long stalls',
          () async {
        final clk = SimpleClockGenerator(10).clk;
        final reset = Logic();
        final upstreams = [
          for (var y = 0; y < rows; y++)
            [
              for (var x = 0; x < columns; x++)
                ReadyAndValidInterface<MeshFlit<Logic>>(
                  MeshFlit(Logic(width: 16),
                      destination:
                          MeshCoordinate(columns: columns, rows: rows)),
                ),
            ],
        ];
        final downstreams = [
          for (var y = 0; y < rows; y++)
            [
              for (var x = 0; x < columns; x++)
                ReadyAndValidInterface<MeshFlit<Logic>>(
                  MeshFlit(Logic(width: 16),
                      destination:
                          MeshCoordinate(columns: columns, rows: rows)),
                ),
            ],
        ];
        final dut = ReadyValidMeshNetwork<Logic>(
          clk: clk,
          reset: reset,
          columns: columns,
          rows: rows,
          upstreams: upstreams,
          downstreams: downstreams,
          dimensionOrder: order,
          ingressDepth: 2,
          pruneIllegalTurns: true,
        );
        await dut.build();
        await _checkMixedTraffic<MeshFlit<Logic>>(
          clk: clk,
          reset: reset,
          upstreams: [for (final row in upstreams) ...row],
          downstreams: [for (final row in downstreams) ...row],
          payload: (flit) => flit.data,
          driveDestination: (flit, destination) {
            flit.destination.x.put(destination % columns);
            flit.destination.y.put(destination ~/ columns);
          },
          readDestination: (flit) =>
              flit.destination.y.value.toInt() * columns +
              flit.destination.x.value.toInt(),
          rtlReplay: columns == 3 && order == DimensionOrder.yx ? dut : null,
        );
      });
    }

    test('routes diagonal traffic across a 2x2 mesh with turn pruning',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final reset = Logic(name: 'reset');
      const cols = 2;
      const rows = 2;

      final upstreams = [
        for (var y = 0; y < rows; y++)
          [
            for (var x = 0; x < cols; x++)
              ReadyAndValidInterface<MeshFlit<Logic>>(
                MeshFlit(
                  Logic(width: 8),
                  destination: MeshCoordinate(columns: cols, rows: rows),
                ),
              ),
          ],
      ];
      final downstreams = [
        for (var y = 0; y < rows; y++)
          [
            for (var x = 0; x < cols; x++)
              ReadyAndValidInterface<MeshFlit<Logic>>(
                MeshFlit(
                  Logic(width: 8),
                  destination: MeshCoordinate(columns: cols, rows: rows),
                ),
              ),
          ],
      ];

      final dut = ReadyValidMeshNetwork<Logic>(
        clk: clk,
        reset: reset,
        columns: cols,
        rows: rows,
        upstreams: upstreams,
        downstreams: downstreams,
        pruneIllegalTurns: true,
      );
      await dut.build();

      for (var y = 0; y < rows; y++) {
        for (var x = 0; x < cols; x++) {
          upstreams[y][x].valid.put(0);
          upstreams[y][x].data.destination.x.put(x);
          upstreams[y][x].data.destination.y.put(y);
          upstreams[y][x].data.data.put(0);
          downstreams[y][x].ready.put(1);
        }
      }
      reset.put(1);
      unawaited(Simulator.run());
      await clk.nextNegedge;
      await clk.nextNegedge;
      reset.inject(0);

      // Inject simultaneously: (0,0)->(1,1) with 0x5A, (1,1)->(0,0) with 0xA5.
      upstreams[0][0].valid.inject(1);
      upstreams[0][0].data.destination.x.inject(1);
      upstreams[0][0].data.destination.y.inject(1);
      upstreams[0][0].data.data.inject(0x5A);

      upstreams[1][1].valid.inject(1);
      upstreams[1][1].data.destination.x.inject(0);
      upstreams[1][1].data.destination.y.inject(0);
      upstreams[1][1].data.data.inject(0xA5);

      await clk.nextNegedge;
      upstreams[0][0].valid.inject(0);
      upstreams[1][1].valid.inject(0);

      var got00 = false;
      var got11 = false;
      for (var cycle = 0; cycle < 12; cycle++) {
        if (downstreams[1][1].valid.value == LogicValue.one) {
          expect(downstreams[1][1].data.data.value.toInt(), 0x5A);
          got11 = true;
        }
        if (downstreams[0][0].valid.value == LogicValue.one) {
          expect(downstreams[0][0].data.data.value.toInt(), 0xA5);
          got00 = true;
        }
        if (got00 && got11) {
          break;
        }
        await clk.nextNegedge;
      }
      await Simulator.endSimulation();
      expect(got00, isTrue);
      expect(got11, isTrue);
    });
  });

  group('ReadyValidRingNetwork', () {
    for (final bidirectional in [false, true]) {
      test(
          '5-node ${bidirectional ? 'bi' : 'uni'} ring mixed traffic with '
          'long stalls', () async {
        final clk = SimpleClockGenerator(10).clk;
        final reset = Logic();
        const nodeCount = 5;
        final upstreams = [
          for (var node = 0; node < nodeCount; node++)
            ReadyAndValidInterface<RingFlit<Logic>>(
              RingFlit(Logic(width: 16),
                  destination: RingCoordinate(nodeCount: nodeCount)),
            ),
        ];
        final downstreams = [
          for (var node = 0; node < nodeCount; node++)
            ReadyAndValidInterface<RingFlit<Logic>>(
              RingFlit(Logic(width: 16),
                  destination: RingCoordinate(nodeCount: nodeCount)),
            ),
        ];
        final dut = ReadyValidRingNetwork<Logic>(
          clk: clk,
          reset: reset,
          nodeCount: nodeCount,
          upstreams: upstreams,
          downstreams: downstreams,
          bidirectional: bidirectional,
          ingressDepth: 2,
        );
        await dut.build();
        await _checkMixedTraffic<RingFlit<Logic>>(
          clk: clk,
          reset: reset,
          upstreams: upstreams,
          downstreams: downstreams,
          payload: (flit) => flit.data,
          driveDestination: (flit, destination) =>
              flit.destination.index.put(destination),
          readDestination: (flit) => flit.destination.index.value.toInt(),
        );
      });
    }

    test('routes shortest path on a 4-node bidirectional ring with bubble FC',
        () async {
      final clk = SimpleClockGenerator(10).clk;
      final reset = Logic(name: 'reset');
      const n = 4;

      final upstreams = [
        for (var i = 0; i < n; i++)
          ReadyAndValidInterface<RingFlit<Logic>>(
            RingFlit(Logic(width: 8),
                destination: RingCoordinate(nodeCount: n)),
          ),
      ];
      final downstreams = [
        for (var i = 0; i < n; i++)
          ReadyAndValidInterface<RingFlit<Logic>>(
            RingFlit(Logic(width: 8),
                destination: RingCoordinate(nodeCount: n)),
          ),
      ];

      final dut = ReadyValidRingNetwork<Logic>(
        clk: clk,
        reset: reset,
        nodeCount: n,
        upstreams: upstreams,
        downstreams: downstreams,
        bidirectional: true,
      );
      await dut.build();

      for (var i = 0; i < n; i++) {
        upstreams[i].valid.put(0);
        upstreams[i].data.destination.index.put(i);
        upstreams[i].data.data.put(0);
        downstreams[i].ready.put(1);
      }
      reset.put(1);
      unawaited(Simulator.run());
      await clk.nextNegedge;
      await clk.nextNegedge;
      reset.inject(0);

      // Node 0 -> Node 3 (ccw 1 hop) and Node 3 -> Node 1 (2 hops).
      upstreams[0].valid.inject(1);
      upstreams[0].data.destination.index.inject(3);
      upstreams[0].data.data.inject(0xC3);

      upstreams[3].valid.inject(1);
      upstreams[3].data.destination.index.inject(1);
      upstreams[3].data.data.inject(0x3C);

      await clk.nextNegedge;
      upstreams[0].valid.inject(0);
      upstreams[3].valid.inject(0);

      var got3 = false;
      var got1 = false;
      for (var cycle = 0; cycle < 12; cycle++) {
        if (downstreams[3].valid.value == LogicValue.one) {
          expect(downstreams[3].data.data.value.toInt(), 0xC3);
          got3 = true;
        }
        if (downstreams[1].valid.value == LogicValue.one) {
          expect(downstreams[1].data.data.value.toInt(), 0x3C);
          got1 = true;
        }
        if (got3 && got1) {
          break;
        }
        await clk.nextNegedge;
      }
      await Simulator.endSimulation();
      expect(got3, isTrue);
      expect(got1, isTrue);
    });
  });
}
