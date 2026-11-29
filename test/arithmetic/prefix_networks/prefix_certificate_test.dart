// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// prefix_certificate_test.dart
// Tests that the record of a prefix network is that of the network built,
// and that it accepts prefix networks of every size and refuses others.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'wired_prefix.dart';

void main() {
  tearDown(() async {
    await Simulator.reset();
  });

  // Each count is one check of every output, which stands for every input
  // value and every associative operation: see
  // `RohdHcl.Spec.prefix_of_certified`. Around a power of two is where the
  // networks change shape.
  final counts = [
    for (var count = 1; count <= 66; count++) count,
    100, 127, 128, 129, 255, 256, 257, //
  ];

  for (final MapEntry(key: name, value: generator)
      in prefixGenerators.entries) {
    test('$name is a prefix network at every size tried', () {
      for (final count in counts) {
        final certificate = PrefixCertificate.of(generator, count);
        expect(certificate.outputs, hasLength(count));
        expect(certificate.failure, isNull, reason: '$count inputs');
      }
    });
  }

  test('each network applies the operation as often as its shape implies', () {
    int operations(String name, int count) =>
        PrefixCertificate.of(prefixGenerators[name]!, count).operations;
    for (final log in [1, 2, 3, 4, 5, 6]) {
      final count = 1 << log;
      expect(operations('Ripple', count), count - 1);
      expect(operations('Sklansky', count), count ~/ 2 * log);
      expect(operations('KoggeStone', count), count * log - count + 1);
      expect(operations('BrentKung', count), 2 * count - 2 - log);
    }
  });

  group('the network inside a component is recorded as built', () {
    for (final MapEntry(key: name, value: generator)
        in prefixGenerators.entries) {
      test(name, () {
        final recorded = <PrefixCertificate>[];
        ParallelPrefixGenerator<T> record<T extends Logic>(
                ParallelPrefixGenerator<T> generator) =>
            PrefixCertificate.tracing(generator, recorded.add);
        final generatePropagate = switch (name) {
          'Ripple' => record<GeneratePropagate>(Ripple.new),
          'Sklansky' => record<GeneratePropagate>(Sklansky.new),
          'KoggeStone' => record<GeneratePropagate>(KoggeStone.new),
          _ => record<GeneratePropagate>(BrentKung.new),
        };

        ParallelPrefixAdder(Logic(width: 64), Logic(width: 64),
            carryIn: Logic(), ppGen: generatePropagate);
        ParallelPrefixOrScan(Logic(width: 33), ppGen: record(generator));
        ParallelPrefixPriorityFinder(Logic(width: 12),
            ppGen: record(generator));
        ParallelPrefixIncr(Logic(width: 17), ppGen: record(generator));
        ParallelPrefixDecr(Logic(width: 17), ppGen: record(generator));
        ParallelPrefixScan(Logic(width: 9),
            operation: PrefixScanOperation.xor,
            direction: PrefixScanDirection.highToLow,
            ppGen: record(generator));

        expect([for (final each in recorded) each.outputs.length],
            [64, 33, 12, 17, 17, 9]);
        for (final certificate in recorded) {
          expect(certificate.failure, isNull);
        }
        // The record does not depend on the operation or the payload.
        expect(recorded.first.outputs.join(),
            PrefixCertificate.of(generator, 64).outputs.join());
      });
    }
  });

  group('a wrong network is refused', () {
    test('with what is wrong with it', () {
      String? failure(ParallelPrefixGenerator<Logic> generator, int count) =>
          PrefixCertificate.of(generator, count).failure;
      expect(
          failure(swappedPrefix, 4),
          contains('Output 1 combines inputs '
              'that are not consecutive runs in order'));
      expect(
          failure(repeatedPrefix, 4),
          contains('Output 1 combines inputs '
              'that are not consecutive runs in order'));
      expect(failure(shortPrefix, 4),
          'Output 2 combines inputs 1 through 2, not inputs 0 through 2.');
      // With one input there is nothing to get wrong.
      for (final generator in wrongPrefixGenerators.values) {
        expect(failure(generator, 1), isNull);
      }
    });

    test('where every input of an OR scan passes', () async {
      for (final generator in [swappedPrefix, repeatedPrefix]) {
        final input = Logic(width: 6);
        final scan = ParallelPrefixOrScan(input, ppGen: generator);
        await scan.build();
        for (var value = 0; value < 64; value++) {
          input.put(value);
          var expected = 0;
          for (var bit = 0; bit < 6; bit++) {
            if (value & ((1 << (bit + 1)) - 1) != 0) {
              expected |= 1 << bit;
            }
          }
          expect(scan.out.value.toInt(), expected);
        }
        expect(PrefixCertificate.of(generator, 6).isPrefix, isFalse);
      }
    });
  });

  group('a network that cannot be followed is an error', () {
    test('when the operation returns a signal it was given', () {
      expect(
          () => PrefixCertificate.tracing<Logic>(Ripple.new, (_) {})(
              [Logic(), Logic()], (left, right) => left),
          throwsA(isA<RohdHclException>()));
    });

    test('when an output is not a connection of a wire', () {
      expect(
          () => PrefixCertificate.of(
              (inputs, operation) => WiredPrefix(inputs, operation, 'inverted',
                  (inputs, operation) => [~inputs.first]),
              1),
          throwsA(isA<RohdHclException>()));
    });
  });
}
