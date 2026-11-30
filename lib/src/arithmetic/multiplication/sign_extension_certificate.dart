// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// sign_extension_certificate.dart
// The certificate that a sign extension scheme keeps what the rows of
// partial products add up to.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// Extends the rows of [ppg] with [scheme] and returns the certificate that
/// the extended rows add up to what the rows were before, read as signed
/// numbers at their places, modulo two to the width of the product.
///
/// Before extension row `r` holds, in its bits, a multiple of the
/// multiplicand with every bit inverted if the row's sign is set. As a
/// signed number that is its bits, less its top bit carried on (the sign
/// for an unsigned multiplicand, its last bit for a signed one), plus its
/// sign. The numbered bits of the certificate are the bits of each row in
/// turn, then the sign of each row. Each bit of the extended rows is
/// followed back to them through the gates the scheme added, and the
/// weighted sum of those is compared with the rows as a polynomial: see
/// [BitSumCertificate]. The check is of the scheme at this size, told
/// nothing of how the scheme works, and takes well under a second for
/// operands of 64 bits.
///
/// The last digit of an unsigned multiplier is never negative, so its row
/// has no sign: that sign is taken to be clear.
///
/// The signedness of both operands must be fixed, and [ppg] must not be
/// extended yet.
BitSumCertificate signExtensionCertificate(
    PartialProductGeneratorBase ppg, SignExtensionFunction scheme) {
  if (ppg.isSignExtended) {
    throw RohdHclException('The rows are already sign extended.');
  }
  if (ppg.signedMultiplicandControl.isRuntime ||
      ppg.signedMultiplierControl.isRuntime) {
    throw RohdHclException('Signedness selected at run time is not recorded.');
  }
  final digits = ppg.rows;
  final rowWidth = ppg.selector.width;
  final width = ppg.multiplicand.width + ppg.multiplier.width;
  final shift = ppg.shift;

  int bitOf(int row, int column) => row * rowWidth + column;
  int signOf(int row) => digits * rowWidth + row;
  final names = [
    for (var row = 0; row < digits; row++)
      for (var column = 0; column < rowWidth; column++)
        'bit $column of row $row',
    for (var row = 0; row < digits; row++) 'the sign of row $row',
  ];
  final clear = BitConst(value: false);
  final chosen = <Logic, List<BitExpr>>{
    for (var row = 0; row < digits; row++)
      for (var column = 0; column < rowWidth; column++)
        ppg.partialProducts[row][column]: [BitAtom(bitOf(row, column))],
    for (var row = 0; row < digits; row++)
      ppg.encoder.fetchEncoding(row).sign: [
        if (row == digits - 1 && !ppg.signedMultiplier)
          clear
        else
          BitAtom(signOf(row))
      ],
  };

  // The rows as signed numbers, each at its place.
  final total = <BigInt, BigInt>{};
  void add(int bit, BigInt factor) {
    final product = BigInt.one << bit;
    total[product] = (total[product] ?? BigInt.zero) + factor;
  }

  for (var row = 0; row < digits; row++) {
    final place = BigInt.one << (row * shift);
    final signed = row < digits - 1 || ppg.signedMultiplier;
    for (var column = 0; column < rowWidth; column++) {
      add(bitOf(row, column), place << column);
    }
    if (ppg.signedMultiplicand) {
      add(bitOf(row, rowWidth - 1), -(place << rowWidth));
    } else if (signed) {
      add(signOf(row), -(place << rowWidth));
    }
    if (signed) {
      add(signOf(row), place);
    }
  }

  scheme(ppg).signExtend();

  final tracer = BitTracer(chosen);
  return BitSumCertificate(width: width, names: names, total: total, bits: [
    for (var row = 0; row < ppg.rows; row++)
      for (final (index, bit) in ppg.partialProducts[row].indexed)
        if (ppg.rowShift[row] + index < width)
          (BigInt.one << (ppg.rowShift[row] + index), tracer.bit(bit))
  ]);
}

/// A sign extension that extends as [scheme] does and gives [recorded] the
/// [signExtensionCertificate] of what it did.
///
/// Pass the result wherever a sign extension is accepted, as to a
/// `CompressionTreeMultiplier`, to check the rows inside a component.
SignExtensionFunction recordingSignExtension(SignExtensionFunction scheme,
        void Function(BitSumCertificate certificate) recorded) =>
    (ppg, {name = 'recording_sign_extension'}) =>
        _RecordingSignExtension(ppg, scheme, recorded, name: name);

class _RecordingSignExtension extends PartialProductSignExtension {
  final SignExtensionFunction _scheme;
  final void Function(BitSumCertificate certificate) _recorded;

  _RecordingSignExtension(super.ppg, this._scheme, this._recorded,
      {required super.name});

  @override
  void signExtend() => _recorded(signExtensionCertificate(ppg, _scheme));
}
