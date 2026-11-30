// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// partial_product_certificate_test.dart
// Tests that sign-extended rows of partial products add up to the product
// of the operands, at every size tried, and that rows that do not are
// refused.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

/// Signedness that is fixed at false or true, or selected by a signal.
enum _Signed { no, yes, selected }

StaticOrRuntimeParameter _control(_Signed signed, String name) =>
    switch (signed) {
      _Signed.no => StaticOrRuntimeParameter.staticValue(value: false),
      _Signed.yes => StaticOrRuntimeParameter.staticValue(value: true),
      _Signed.selected =>
        StaticOrRuntimeParameter.runtime(Logic(name: name), name: name),
    };

PartialProductGenerator _rows(int multiplicand, int multiplier, int radix,
        {required _Signed signedMultiplicand,
        required _Signed signedMultiplier}) =>
    PartialProductGenerator(Logic(width: multiplicand),
        Logic(width: multiplier), RadixEncoder(radix),
        signedMultiplicand: _control(signedMultiplicand, 'signed_a'),
        signedMultiplier: _control(signedMultiplier, 'signed_b'));

const _fixed = [_Signed.no, _Signed.yes];

void main() {
  tearDown(() async {
    await Simulator.reset();
  });

  // Each check compares polynomials in the bits of the operands, so it
  // stands for every value of both: see
  // `RohdHcl.Spec.BitSumRecord.rows_are_product`.
  group('extended rows add up to the product, at every size tried', () {
    for (final scheme in [
      SignExtension.brute,
      SignExtension.stopBits,
      SignExtension.compact,
      SignExtension.compactRect,
    ]) {
      test('with ${scheme.name} extension', () {
        var checked = 0;
        for (final radix in [2, 4, 8, 16]) {
          for (final (multiplicand, multiplier) in [
            (5, 6),
            (6, 9),
            (9, 6),
            (11, 12),
          ]) {
            for (final signedMultiplicand in _fixed) {
              for (final signedMultiplier in _fixed) {
                final certificate = partialProductCertificate(
                    _rows(multiplicand, multiplier, radix,
                        signedMultiplicand: signedMultiplicand,
                        signedMultiplier: signedMultiplier),
                    currySignExtensionFunction(scheme));
                expect(certificate.failure, isNull,
                    reason: 'radix $radix, $multiplicand by $multiplier, '
                        '$signedMultiplicand by $signedMultiplier');
                checked++;
              }
            }
          }
        }
        expect(checked, 64);
      });

      test('with ${scheme.name} extension and signedness selected by a signal',
          () {
        var checked = 0;
        for (final radix in [2, 4, 8, 16]) {
          for (final (multiplicand, multiplier) in [(5, 6), (8, 9)]) {
            for (final (signedMultiplicand, signedMultiplier) in [
              (_Signed.selected, _Signed.no),
              (_Signed.selected, _Signed.yes),
              (_Signed.no, _Signed.selected),
              (_Signed.yes, _Signed.selected),
              (_Signed.selected, _Signed.selected),
            ]) {
              final certificate = partialProductCertificate(
                  _rows(multiplicand, multiplier, radix,
                      signedMultiplicand: signedMultiplicand,
                      signedMultiplier: signedMultiplier),
                  currySignExtensionFunction(scheme));
              expect(certificate.failure, isNull,
                  reason: 'radix $radix, $multiplicand by $multiplier, '
                      '$signedMultiplicand by $signedMultiplier');
              checked++;
            }
          }
        }
        expect(checked, 40);
      });
    }

    test('at 64 by 64 bits, inside a multiplier', () {
      final recorded = <PartialProductCertificate>[];
      CompressionTreeMultiplier(Logic(width: 64), Logic(width: 64),
          signedMultiplicand: _control(_Signed.yes, 'signed_a'),
          signedMultiplier: _control(_Signed.yes, 'signed_b'),
          signExtensionGen: recordingPartialProducts(
              CompactRectSignExtension.new, recorded.add));
      final certificate = recorded.single;
      expect(certificate.failure, isNull);
      expect(certificate.width, 128);
      expect(certificate.count, 128);
      expect(certificate.multiples, isEmpty);
      // Every pair of a bit of one operand and a bit of the other.
      expect(certificate.total.length, 64 * 64);
    });

    test('at 32 by 32 bits in radix 16, given its multiples', () {
      final certificate = partialProductCertificate(
          _rows(32, 32, 16,
              signedMultiplicand: _Signed.yes, signedMultiplier: _Signed.no),
          StopBitsSignExtension.new);
      expect(certificate.failure, isNull);
      expect(certificate.multiples, [3, 5, 6, 7]);
      expect(certificate.columns, 35);
      expect(certificate.given, hasLength(4));
      expect(certificate.firstOfMultiple(1), 64 + 36);
    });
  });

  group('rows that do not add up to the product are refused', () {
    test('when they are not extended', () {
      final certificate = partialProductCertificate(
          _rows(6, 6, 4,
              signedMultiplicand: _Signed.yes, signedMultiplier: _Signed.yes),
          NoneSignExtension.new);
      expect(certificate.addsUp, isFalse);
      expect(
          certificate.failure,
          allOf(
              startsWith('The bits add up to '), contains(' of the multipl')));
    });

    test('and the same rows extended are not', () {
      expect(
          partialProductCertificate(
                  _rows(6, 6, 4,
                      signedMultiplicand: _Signed.yes,
                      signedMultiplier: _Signed.yes),
                  BruteSignExtension.new)
              .failure,
          isNull);
    });

    test('when they are already extended', () {
      final rows = _rows(4, 4, 4,
          signedMultiplicand: _Signed.no, signedMultiplier: _Signed.no);
      BruteSignExtension(rows).signExtend();
      expect(() => partialProductCertificate(rows, BruteSignExtension.new),
          throwsA(isA<RohdHclException>()));
    });
  });

  group('what a certificate is given', () {
    // Numbered bits 0 and 1 are a number, and 2 to 4 are three times it.
    final number = bitNumber(0, 2, signed: false);
    final triple = bitNumber(2, 3, signed: false);
    final bits = [
      for (var bit = 0; bit < 3; bit++) (BigInt.one << bit, BitAtom(2 + bit))
    ];
    final names = [for (var bit = 0; bit < 5; bit++) 'bit $bit'];
    final total = number.plus(number, times: BigInt.two);

    test('makes up the difference it accounts for', () {
      final certificate = BitSumCertificate(
          width: 3,
          bits: bits,
          total: total,
          names: names,
          given: [BitRelation(2, triple.plus(total, times: -BigInt.one))]);
      expect(certificate.failure, isNull);
      expect(certificate.givenTimes.single, {BigInt.zero: BigInt.one});
      expect(certificate.toLean('record'), contains('given := ['));
    });

    test('is needed', () {
      final certificate =
          BitSumCertificate(width: 3, bits: bits, total: total, names: names);
      expect(certificate.addsUp, isFalse);
      expect(certificate.toLean('record'), isNot(contains('given')));
    });

    test('is reported when it is not known to hold', () {
      final certificate = BitSumCertificate(
          width: 3,
          bits: bits,
          total: total,
          names: names,
          given: [
            BitRelation(2, triple.plus(total, times: -BigInt.one),
                unmet: 'Three times the number is not known.')
          ]);
      expect(certificate.failure, 'Three times the number is not known.');
    });

    test('must cancel a bit that is in one term with the factor one', () {
      expect(() => BitRelation(3, triple), throwsA(isA<RohdHclException>()));
      expect(() => BitRelation(0, triple), throwsA(isA<RohdHclException>()));
      expect(
          () => BitRelation(
              2, triple.plus(triple.times(number), times: BigInt.one)),
          throwsA(isA<RohdHclException>()));
    });
  });

  group('bits are followed through', () {
    test('a multiplexer, a reduction, a replication and shifts', () {
      final a = Logic(width: 4, name: 'a');
      final select = Logic(name: 'select');
      final chosen = <Logic, List<BitExpr>>{
        a: [for (var bit = 0; bit < 4; bit++) BitAtom(bit)],
        select: [BitAtom(4)],
      };
      final tracer = BitTracer(chosen);
      BitPolynomial value(Logic word) {
        var sum = <BigInt, BigInt>{};
        for (var bit = 0; bit < word.width; bit++) {
          sum = sum.plus(tracer.bit(word, bit).polynomial,
              times: BigInt.one << bit);
        }
        return sum;
      }

      final number = bitNumber(0, 4, signed: false);
      // A left shift doubles, modulo two to the width.
      final doubled = value(a << 1).plus(number, times: -BigInt.two);
      expect(doubled, {BigInt.from(8): BigInt.from(-16)});
      // A right shift and the bit shifted out make up the number.
      expect(
          value(a >>> 1)
              .plus(value(a >>> 1))
              .plus(tracer.bit(a).polynomial)
              .plus(number, times: -BigInt.one),
          isEmpty);
      // An arithmetic right shift repeats the last bit.
      expect(tracer.bit(a >> 2, 3), same(tracer.bit(a, 3)));
      // A multiplexer selects its second word where its control is set.
      expect(value(mux(select, a, Const(0, width: 4))),
          number.times({BigInt.from(16): BigInt.one}));
      // A replication of a bit and a reduction of it are the bit.
      expect(tracer.bit(a[2].replicate(3).and()).polynomial,
          {BigInt.from(4): BigInt.one});
      expect(tracer.bit(a.or()).polynomial.length, 15);
      expect(tracer.bit(a.xor()).polynomial.length, 15);
    });

    test('but not a shift by a signal or an adder', () {
      final a = Logic(width: 4, name: 'a');
      final amount = Logic(width: 2, name: 'amount');
      final tracer = BitTracer({
        a: [for (var bit = 0; bit < 4; bit++) BitAtom(bit)]
      });
      expect(() => tracer.bit(a << amount), throwsA(isA<RohdHclException>()));
      expect(() => tracer.bit(a + a), throwsA(isA<RohdHclException>()));
    });
  });
}
