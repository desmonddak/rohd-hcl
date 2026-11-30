// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// partial_product_certificate.dart
// The certificate that sign-extended rows of partial products add up to
// the product of the operands.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// The certificate that rows of partial products add up to the product of
/// the multiplicand and the multiplier, modulo two to the sum of their
/// widths: see [partialProductCertificate].
class PartialProductCertificate extends BitSumCertificate {
  /// How wide the multiplicand is: its bits are numbered from zero.
  final int multiplicandWidth;

  /// How wide the multiplier is: its bits are numbered after the
  /// multiplicand's.
  final int multiplierWidth;

  /// Whether the multiplicand is signed, where no signal selects that.
  final bool signedMultiplicand;

  /// Whether the multiplier is signed, where no signal selects that.
  final bool signedMultiplier;

  /// How many columns of each multiple of the multiplicand the rows select
  /// from. A multiple has one more bit than that.
  final int columns;

  /// The multiples of the multiplicand that are made by adding or
  /// subtracting, in the order of [given]. The bits of each are numbered
  /// after the multiplier's, a multiple at a time.
  final List<int> multiples;

  PartialProductCertificate._(
      {required this.multiplicandWidth,
      required this.multiplierWidth,
      required this.signedMultiplicand,
      required this.signedMultiplier,
      required this.columns,
      required this.multiples,
      required super.bits,
      required super.total,
      required super.names,
      required super.given,
      required super.leanTotal})
      : super(width: multiplicandWidth + multiplierWidth);

  /// The number of bit zero of entry [index] of [multiples].
  int firstOfMultiple(int index) =>
      multiplicandWidth + multiplierWidth + index * (columns + 1);
}

/// Why [multiple], a signal as wide as [extended], is not [times] times
/// the number that [extended] is of the bits [tracer] stops at, or `null`
/// if it is made by adding or subtracting two words that come to that.
String? _notTheMultiple(
    BitTracer tracer, Logic multiple, int times, BitPolynomial extended) {
  var made = multiple;
  while (made.srcConnection != null) {
    made = made.srcConnection!;
  }
  final by = made.isOutput ? made.parentModule : null;
  final adds = by is Add && made == by.sum;
  if (!adds && by is! Subtract) {
    return '$times times the multiplicand is not a sum or a difference.';
  }
  BitPolynomial word(Logic operand) {
    var value = <BigInt, BigInt>{};
    for (var bit = 0; bit < operand.width; bit++) {
      value = value.plus(tracer.bit(operand, bit).polynomial,
          times: BigInt.one << bit);
    }
    return value;
  }

  final operands = by!.inputs.values.toList();
  final modulus = BigInt.one << multiple.width;
  final left = word(operands[0])
      .plus(word(operands[1]), times: adds ? BigInt.one : -BigInt.one)
      .plus(extended, times: BigInt.from(-times));
  return left.values.every((factor) => factor % modulus == BigInt.zero)
      ? null
      : '$times times the multiplicand is made of words that do not come '
          'to it.';
}

/// Extends the rows of [ppg] with [scheme] and returns the certificate that
/// the extended rows add up to the multiplicand times the multiplier, each
/// read as signed or not as [ppg] has it, modulo two to the sum of their
/// widths.
///
/// Each bit of the rows is followed back, through the gates of the scheme,
/// the selection of a multiple and the encoding of the multiplier, to the
/// bits of the two operands, and written as a polynomial in those. The
/// weighted sum is compared with the product as a polynomial, so the check
/// is of every value of both operands, is told nothing of how the encoding
/// or the scheme works, and does not grow with the number of values. For
/// operands of 64 bits it takes a second or two in radix 2 and 4, and
/// most of a minute in radix 16.
///
/// A multiple of the multiplicand that is made with an adder (three, five,
/// six and seven times, in radix 8 and 16) is not followed through the
/// adder: its bits are numbered, and it is given that the multiple reads as
/// that many times the multiplicand. That is checked apart, by finding that
/// the multiple is a sum or difference of two words that come to it. The
/// theorems `RohdHcl.Spec.BitSumRecord.rows_are_product` and
/// `RohdHcl.Spec.widenAs_multiple` in `lean/RohdHcl/Spec/ProductRows.lean`
/// prove, for operands of any widths, that the bits of a record that
/// passes add up to the product.
///
/// Where a signal selects whether an operand is signed, that signal is one
/// more numbered bit, after those of the multiples, and the operand's last
/// bit counts as negative where it is set: the check is then of both
/// settings at once.
///
/// [ppg] must not be extended yet.
PartialProductCertificate partialProductCertificate(
    PartialProductGeneratorBase ppg, SignExtensionFunction scheme) {
  if (ppg.isSignExtended) {
    throw RohdHclException('The rows are already sign extended.');
  }
  final a = ppg.multiplicand.width;
  final b = ppg.multiplier.width;
  final columns = ppg.selector.width;
  final signedA = ppg.signedMultiplicand;
  final signedB = ppg.signedMultiplier;
  final selectA = ppg.signedMultiplicandControl.runtimeConfig;
  final selectB = ppg.signedMultiplierControl.runtimeConfig;
  final fixed = selectA == null && selectB == null;
  final hard = [
    for (var times = 1;
        times <= ppg.selector.multiples.elements.length;
        times++)
      if (times & (times - 1) != 0) times
  ];

  // The bits that say whether an operand is signed are numbered last.
  final selects = a + b + hard.length * (columns + 1);
  final ifA = selectA == null ? null : selects;
  final ifB = selectB == null ? null : selects + (selectA == null ? 0 : 1);
  final names = [
    for (var bit = 0; bit < a; bit++) 'bit $bit of the multiplicand',
    for (var bit = 0; bit < b; bit++) 'bit $bit of the multiplier',
  ];
  final chosen = <Logic, List<BitExpr>>{
    ppg.multiplicand: [for (var bit = 0; bit < a; bit++) BitAtom(bit)],
    ppg.multiplier: [for (var bit = 0; bit < b; bit++) BitAtom(a + bit)],
    if (selectA != null) selectA: [BitAtom(ifA!)],
    if (selectB != null) selectB: [BitAtom(ifB!)],
  };
  final multiplicand = bitNumber(0, a, signed: signedA, signedIf: ifA);

  // The multiples made with an adder, checked before their bits are chosen.
  final operands = BitTracer(chosen);
  final given = <BitRelation>[];
  final made = <Logic, List<BitExpr>>{};
  for (final times in hard) {
    final multiple = ppg.selector.multiples.elements[times - 1];
    final first = names.length;
    names.addAll([
      for (var bit = 0; bit < multiple.width; bit++)
        'bit $bit of $times times the multiplicand'
    ]);
    made[multiple] = [
      for (var bit = 0; bit < multiple.width; bit++) BitAtom(first + bit)
    ];
    given.add(BitRelation(
        first,
        bitNumber(first, columns, signed: signedA, signedIf: ifA)
            .plus(multiplicand, times: BigInt.from(-times)),
        unmet: _notTheMultiple(operands, multiple, times, multiplicand),
        lean: fixed
            ? 'BitPoly.multipleOf $signedA $times $first $columns $a'
            : null));
  }
  names.addAll([
    if (selectA != null) 'whether the multiplicand is signed',
    if (selectB != null) 'whether the multiplier is signed',
  ]);

  scheme(ppg).signExtend();

  final width = a + b;
  final tracer = BitTracer({...chosen, ...made});
  return PartialProductCertificate._(
      multiplicandWidth: a,
      multiplierWidth: b,
      signedMultiplicand: signedA,
      signedMultiplier: signedB,
      columns: columns,
      multiples: hard,
      names: names,
      given: given,
      total:
          multiplicand.times(bitNumber(a, b, signed: signedB, signedIf: ifB)),
      leanTotal: fixed
          ? '(BitPoly.times (BitPoly.number $signedA 0 $a) '
              '(BitPoly.number $signedB $a $b))'
          : null,
      bits: [
        for (var row = 0; row < ppg.rows; row++)
          for (final (index, bit) in ppg.partialProducts[row].indexed)
            if (ppg.rowShift[row] + index < width)
              (BigInt.one << (ppg.rowShift[row] + index), tracer.bit(bit))
      ]);
}

/// A sign extension that extends as [scheme] does and gives [recorded] the
/// [partialProductCertificate] of the rows it leaves.
///
/// Pass the result wherever a sign extension is accepted, as to a
/// `CompressionTreeMultiplier`, to check the rows inside a component.
SignExtensionFunction recordingPartialProducts(SignExtensionFunction scheme,
        void Function(PartialProductCertificate certificate) recorded) =>
    (ppg, {name = 'recording_partial_products'}) =>
        _RecordingPartialProducts(ppg, scheme, recorded, name: name);

class _RecordingPartialProducts extends PartialProductSignExtension {
  final SignExtensionFunction _scheme;
  final void Function(PartialProductCertificate certificate) _recorded;

  _RecordingPartialProducts(super.ppg, this._scheme, this._recorded,
      {required super.name});

  @override
  void signExtend() => _recorded(partialProductCertificate(ppg, _scheme));
}
