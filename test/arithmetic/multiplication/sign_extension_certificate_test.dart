// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// sign_extension_certificate_test.dart
// Tests that sign extension schemes keep what the rows of partial products
// add up to, at every size tried, and that schemes that do not are refused.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

StaticOrRuntimeParameter _static({required bool value}) =>
    StaticOrRuntimeParameter.staticValue(value: value);

PartialProductGenerator _rows(int multiplicand, int multiplier, int radix,
        {required bool signedMultiplicand, required bool signedMultiplier}) =>
    PartialProductGenerator(Logic(width: multiplicand),
        Logic(width: multiplier), RadixEncoder(radix),
        signedMultiplicand: _static(value: signedMultiplicand),
        signedMultiplier: _static(value: signedMultiplier));

/// Brute sign extension without the row that holds the last carry.
class _NoLastCarry extends BruteSignExtension {
  _NoLastCarry(super.ppg, {super.name});

  @override
  void signExtend() {
    super.signExtend();
    partialProducts.removeLast();
    rowShift.removeLast();
  }
}

void main() {
  tearDown(() async {
    await Simulator.reset();
  });

  // Each check compares polynomials, so it stands for every value of both
  // operands: see `RohdHcl.Spec.BitSumRecord.adds_up`.
  group('extended rows add up to the rows before, at every size tried', () {
    for (final scheme in [
      SignExtension.brute,
      SignExtension.stopBits,
      SignExtension.compact,
      SignExtension.compactRect,
    ]) {
      test(scheme.name, () {
        var checked = 0;
        for (final radix in [2, 4, 8, 16]) {
          for (final (multiplicand, multiplier) in [
            (5, 5),
            (5, 8),
            (8, 5),
            (7, 12),
            (12, 7),
            (9, 14),
            (16, 16),
            (13, 24),
            (32, 32),
          ]) {
            for (final signedMultiplicand in [false, true]) {
              for (final signedMultiplier in [false, true]) {
                final certificate = signExtensionCertificate(
                    _rows(multiplicand, multiplier, radix,
                        signedMultiplicand: signedMultiplicand,
                        signedMultiplier: signedMultiplier),
                    currySignExtensionFunction(scheme));
                expect(certificate.failure, isNull,
                    reason: 'radix $radix, $multiplicand by $multiplier, '
                        'signed $signedMultiplicand by $signedMultiplier');
                checked++;
              }
            }
          }
        }
        expect(checked, 144);
      });
    }

    test('at 64 by 64 bits, inside a multiplier', () {
      final recorded = <BitSumCertificate>[];
      CompressionTreeMultiplier(Logic(width: 64), Logic(width: 64),
          signedMultiplicand: _static(value: true),
          signedMultiplier: _static(value: true),
          signExtensionGen: recordingSignExtension(
              CompactRectSignExtension.new, recorded.add));
      expect(recorded.single.failure, isNull);
      expect(recorded.single.width, 128);
      expect(recorded.single.bits.length, greaterThan(2000));
    });
  });

  group('a scheme that does not keep the sum is refused', () {
    test('when rows are not extended', () {
      final certificate = signExtensionCertificate(
          _rows(4, 4, 4, signedMultiplicand: true, signedMultiplier: true),
          NoneSignExtension.new);
      expect(certificate.addsUp, isFalse);
      expect(certificate.failure, startsWith('The bits add up to '));
    });

    test('with the bit that is missing', () {
      final certificate = signExtensionCertificate(
          _rows(6, 6, 4, signedMultiplicand: false, signedMultiplier: true),
          _NoLastCarry.new);
      // The dropped row held the carry that makes a negative last row.
      expect(
          certificate.failure,
          'The bits add up to 16 times the sign of row 2 less than they '
          'are to.');
    });

    test('and the same rows extended in full are not', () {
      expect(
          signExtensionCertificate(
                  _rows(6, 6, 4,
                      signedMultiplicand: false, signedMultiplier: true),
                  BruteSignExtension.new)
              .failure,
          isNull);
    });
  });

  group('rows that cannot be recorded are an error', () {
    test('when signedness is selected at run time', () {
      final rows = PartialProductGenerator(
          Logic(width: 4), Logic(width: 4), RadixEncoder(4),
          signedMultiplicand:
              StaticOrRuntimeParameter.runtime(Logic(), name: 'signed'));
      expect(() => signExtensionCertificate(rows, BruteSignExtension.new),
          throwsA(isA<RohdHclException>()));
    });

    test('when they are already extended', () {
      final rows =
          _rows(4, 4, 4, signedMultiplicand: false, signedMultiplier: false);
      BruteSignExtension(rows).signExtend();
      expect(() => signExtensionCertificate(rows, BruteSignExtension.new),
          throwsA(isA<RohdHclException>()));
    });
  });
}
