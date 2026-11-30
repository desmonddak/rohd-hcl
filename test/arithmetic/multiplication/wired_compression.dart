// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// wired_compression.dart
// Small compression trees with wiring given by a function, including wrong
// ones, for tests of what a compression certificate accepts and refuses.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A tree on one-bit rows of column zero, whose output rows are whatever a
/// function makes of them.
class WiredCompression extends Module {
  /// The input rows.
  late final List<Logic> rows;

  /// The output rows.
  late final List<Logic> sums;

  /// A tree named [name] on [count] rows whose output rows, each given
  /// from its least significant bit, are what [wire] returns.
  WiredCompression(
      String name, int count, List<List<Logic>> Function(List<Logic> rows) wire)
      : super(name: name, definitionName: 'WiredCompression_$name') {
    rows = [
      for (var row = 0; row < count; row++) addInput('row_$row', Logic())
    ];
    sums = [
      for (final (row, bits) in wire(rows).indexed)
        addOutput('add$row', width: bits.length)..gets(bits.rconcat())
    ];
  }

  /// The record of this tree.
  CompressionCertificate get certificate => CompressionCertificate.between(
      inputs: rows, shifts: List.filled(rows.length, 0), outputs: sums);
}

/// A full adder with its sum in column zero and its carry in column one.
WiredCompression fullAdderTree() => WiredCompression('full_adder', 3, (rows) {
      final adder = Compressor3(rows.rconcat());
      return [
        [adder.sum, adder.carry],
        [Const(0), Const(0)]
      ];
    });

/// A full adder whose carry is put in column zero.
WiredCompression carryInItsOwnColumn() =>
    WiredCompression('carry_in_its_own_column', 3, (rows) {
      final adder = Compressor3(rows.rconcat());
      return [
        [adder.sum, Const(0)],
        [adder.carry, Const(0)]
      ];
    });

/// A half adder beside a second use of one of its inputs.
WiredCompression bitUsedTwice() =>
    WiredCompression('bit_used_twice', 2, (rows) {
      final adder = Compressor2(rows.rconcat());
      return [
        [adder.sum, adder.carry],
        [rows[0], Const(0)]
      ];
    });

/// A half adder of two rows of three, with the third row left out.
WiredCompression rowLeftOut() => WiredCompression('row_left_out', 3, (rows) {
      final adder = Compressor2(rows.take(2).toList().rconcat());
      return [
        [adder.sum, adder.carry],
        [Const(0), Const(0)]
      ];
    });

/// The wrong trees, each with what its certificate says of it.
final wrongCompressions = <WiredCompression Function(), String>{
  carryInItsOwnColumn: 'Position 0 of output row 1 holds the carry of '
      'compressor_3, which is in column 1.',
  bitUsedTwice: 'Position 0 of output row 1 holds bit 0 of row 0, which is '
      'already used.',
  rowLeftOut: 'bit 0 of row 2 in column 0 is not used.',
};
