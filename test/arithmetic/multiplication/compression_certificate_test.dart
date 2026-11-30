// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// compression_certificate_test.dart
// Tests that the record of a compression tree is that of the tree built,
// and that it accepts trees of every size and refuses wrong ones.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:math';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'wired_compression.dart';

/// The column compressors inside [module], which must be built.
List<ColumnCompressor> _compressorsOf(Module module) => [
      for (final inner in module.subModules) ...[
        if (inner is ColumnCompressor) inner,
        ..._compressorsOf(inner)
      ]
    ];

StaticOrRuntimeParameter _static({required bool value}) =>
    StaticOrRuntimeParameter.staticValue(value: value);

/// Checks that every column compressor inside [module] keeps the sum.
Future<void> _expectTreesKeepSum(Module module, {String? reason}) async {
  await module.build();
  final compressors = _compressorsOf(module);
  expect(compressors, isNotEmpty, reason: reason);
  for (final compressor in compressors) {
    expect(CompressionCertificate.of(compressor).failure, isNull,
        reason: reason);
  }
}

void main() {
  tearDown(() async {
    await Simulator.reset();
  });

  // Each tree is one check of every wire, which stands for every value of
  // every row: see `RohdHcl.Spec.CompressionRecord.keeps_sum`.
  group('the tree of every multiplier tried keeps the sum', () {
    for (final use42 in [false, true]) {
      test(use42 ? 'with 4:2 compressors' : 'with 3:2 compressors', () async {
        for (final radix in [2, 4, 16]) {
          for (final width in [4, 8, 13, 16]) {
            for (final signed in [false, true]) {
              await _expectTreesKeepSum(
                  CompressionTreeMultiplier(
                      Logic(width: width), Logic(width: width + width % 3),
                      radix: radix,
                      use42Compressors: use42,
                      signedMultiplicand: _static(value: signed),
                      signedMultiplier: _static(value: signed)),
                  reason: 'radix $radix, $width bits, signed $signed');
            }
          }
        }
        // Sizes that are neither simulated on every input nor proved whole.
        for (final (width, radix) in use42 ? [(32, 16)] : [(32, 4), (64, 16)]) {
          await _expectTreesKeepSum(
              CompressionTreeMultiplier(
                  Logic(width: width), Logic(width: width),
                  radix: radix, use42Compressors: use42),
              reason: 'radix $radix, $width bits');
        }
      });
    }

    test('with a delay table, in a multiply-accumulate and a dot product',
        () async {
      final delays = CompressionTreeDelayConfig(
          compressor3: CompressorDelayTable(sum: [5, 2, 1], carry: [1, 3, 4]));
      for (final use42 in [false, true]) {
        for (final config in [null, delays]) {
          await _expectTreesKeepSum(CompressionTreeMultiplier(
              Logic(width: 12), Logic(width: 12),
              use42Compressors: use42, delayConfig: config));
          await _expectTreesKeepSum(CompressionTreeMultiplyAccumulate(
              Logic(width: 8), Logic(width: 8), Logic(width: 17),
              use42Compressors: use42, delayConfig: config));
          await _expectTreesKeepSum(CompressionTreeDotProduct([
            for (var i = 0; i < 3; i++) Logic(width: 5)
          ], [
            for (var i = 0; i < 3; i++) Logic(width: 5)
          ], use42Compressors: use42, delayConfig: config));
        }
      }
    });
  });

  test('rows of any widths and shifts keep the sum', () {
    final random = Random(7);
    for (final use42 in [false, true]) {
      for (var trial = 0; trial < 150; trial++) {
        final rows = 1 + random.nextInt(9);
        final widths = [for (var i = 0; i < rows; i++) 1 + random.nextInt(10)];
        final shifts = [for (var i = 0; i < rows; i++) random.nextInt(6)];
        final certificate = CompressionCertificate.of(ColumnCompressor(
            [for (final width in widths) Logic(width: width)], shifts,
            use42Compressors: use42));
        expect(certificate.failure, isNull,
            reason: 'widths $widths shifted by $shifts, 4:2 $use42');
        expect(certificate.columns, [
          for (final (row, width) in widths.indexed)
            for (var bit = 0; bit < width; bit++) shifts[row] + bit
        ]);
        expect(
            certificate.steps.every((step) => step.inputs.length <= 3), isTrue);
      }
    }
  });

  test('a 4:2 compressor is recorded as the two full adders it is made of', () {
    final certificate = CompressionCertificate.of(ColumnCompressor(
        [for (var row = 0; row < 4; row++) Logic()], List.filled(4, 0),
        use42Compressors: true));
    // The first adds three rows; the second adds its sum to the fourth row,
    // the carry in being zero.
    expect(certificate.steps, hasLength(2));
    expect(certificate.steps[0].inputs, hasLength(3));
    expect(certificate.steps[1].inputs, hasLength(2));
    expect(certificate.steps[1].inputs, contains(4));
    expect(certificate.failure, isNull);
  });

  group('a wrong tree is refused', () {
    test('where a right one of the same parts is not', () {
      expect(fullAdderTree().certificate.failure, isNull);
      for (final MapEntry(key: tree, value: failure)
          in wrongCompressions.entries) {
        expect(tree().certificate.failure, failure);
      }
    });

    test('and adds up wrongly on some input', () async {
      Future<bool> addsUp(WiredCompression tree) async {
        await tree.build();
        for (var value = 0; value < 1 << tree.rows.length; value++) {
          var expected = 0;
          for (final (row, input) in tree.rows.indexed) {
            input.put((value >> row) & 1);
            expected += (value >> row) & 1;
          }
          if (tree.sums.fold(0, (total, row) => total + row.value.toInt()) !=
              expected) {
            return false;
          }
        }
        return true;
      }

      expect(await addsUp(fullAdderTree()), isTrue);
      for (final tree in wrongCompressions.keys) {
        expect(await addsUp(tree()), isFalse);
      }
    });
  });

  group('a tree that cannot be followed is an error', () {
    test('when it is clocked', () {
      expect(
          () => CompressionCertificate.of(ColumnCompressor(
              [for (var row = 0; row < 4; row++) Logic(width: 4)], [0, 1, 2, 3],
              clk: Logic())),
          throwsA(isA<RohdHclException>()));
    });

    test('when an output row is made by something else', () {
      expect(
          () => WiredCompression(
              'inverted',
              1,
              (rows) => [
                    [~rows.first]
                  ]).certificate,
          throwsA(isA<RohdHclException>()));
    });

    test('when its rows and shifts or output widths do not match', () {
      expect(
          () => CompressionCertificate.between(
              inputs: [Logic()], shifts: [], outputs: [Logic()]),
          throwsA(isA<RohdHclException>()));
      expect(
          () => CompressionCertificate.between(
              inputs: [Logic()],
              shifts: [0],
              outputs: [Logic(), Logic(width: 2)]),
          throwsA(isA<RohdHclException>()));
    });
  });
}
