// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// booth_rows_proof.dart
// Writes the Lean proof that the rows of a partial product matrix add up to
// the product, and that a multiplier built on them computes it.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:math';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A run of bits of one row of a partial product matrix: `count` bits from
/// bit `first` of row `row`, the lowest of them in column `column`, which
/// depend on the Booth digits of cluster `cluster`, or on none if that is
/// `-1`.
typedef RowSlice = ({int row, int first, int count, int column, int cluster});

/// How the rows of a partial product matrix divide into parts, each of
/// which is some Booth rows of the product and a constant.
///
/// A sign extension scheme moves bits between rows and folds constants in,
/// so no row of the matrix is a Booth row. But each bit depends on few
/// digits of the multiplier, and the bits that depend on the same digits,
/// taken together at their weights, are those digits times the multiplicand
/// and a constant. The constants add up to zero. Lean proves each such part
/// with `bv_decide`, which is a problem as wide as the multiplicand and a
/// few bits of the multiplier, and `RohdHcl.Spec.boothRows_eq_mul` then
/// gives the product at any width.
///
/// The parts are found by simulation and are only a plan for the proof:
/// Lean rejects the proof if they are wrong.
class BoothRowsProof {
  /// The width of the multiplicand.
  final int multiplicandWidth;

  /// The width of the multiplier.
  final int multiplierWidth;

  /// Whether the operands are signed.
  final bool signed;

  /// The width of each row of the matrix.
  final List<int> rowWidths;

  /// How far each row of the matrix is shifted left.
  final List<int> rowShifts;

  /// How many bits a Booth digit has above its lowest.
  final int most;

  /// How many Booth digits the multiplier has.
  final int digits;

  /// The parts of the rows, in row order.
  final List<RowSlice> slices;

  /// The Booth digits of each cluster.
  final Map<int, List<int>> clusterDigits;

  /// What the bits of each cluster add up to beyond its Booth rows.
  final Map<int, BigInt> constants;

  /// The width of the product.
  int get width => multiplicandWidth + multiplierWidth;

  BoothRowsProof._(
      this.multiplicandWidth,
      this.multiplierWidth,
      this.signed,
      this.rowWidths,
      this.rowShifts,
      this.most,
      this.digits,
      this.slices,
      this.clusterDigits,
      this.constants);

  /// Finds the parts of the rows of [matrix], which is built and computes
  /// its rows from the values put on [multiplicand] and [multiplier], in
  /// [radix] with operands that are both [signed] or both not. Besides
  /// corner values, [samples] random pairs of operands are tried.
  ///
  /// Throws a [RohdHclException] if no division into parts is found, as
  /// when the rows do not add up to the product.
  factory BoothRowsProof.of(
      PartialProductMatrix matrix, Logic multiplicand, Logic multiplier,
      {required int radix, required bool signed, int samples = 32}) {
    final wa = multiplicand.width;
    final wb = multiplier.width;
    final step = radix.bitLength - 1;
    final rows = matrix.rows;
    final shifts = matrix.rowShift;
    final width = wa + wb;
    final modulus = BigInt.one << width;
    final digits = ((wb + (signed ? 0 : 1)) / step).ceil();
    final random = Random(3);
    BigInt any(int bits) {
      var value = BigInt.zero;
      for (var i = 0; i < bits; i++) {
        if (random.nextBool()) {
          value |= BigInt.one << i;
        }
      }
      return value;
    }

    bool bit(BigInt value, int index) =>
        (value >> index) & BigInt.one == BigInt.one;
    List<BigInt> run(BigInt a, BigInt b) {
      multiplicand.put(a);
      multiplier.put(b);
      return [for (final row in rows) row.value.toBigInt()];
    }

    // Values at which a sign extension scheme behaves unlike it does at
    // most: a multiple of zero, whose rows are all ones when negated, and
    // digits that are all negative, all zero or alternate.
    BigInt ones(int bits) => (BigInt.one << bits) - BigInt.one;
    BigInt alternating(int bits) =>
        ones(bits) ~/ BigInt.from(3) * BigInt.two & ones(bits);
    final cornersA = [
      BigInt.zero,
      BigInt.one,
      ones(wa),
      BigInt.one << (wa - 1),
      ones(wa - 1),
    ];
    final cornersB = [
      BigInt.zero,
      ones(wb),
      BigInt.one << (wb - 1),
      ones(wb - 1),
      alternating(wb),
      alternating(wb) >> 1,
    ];

    // Which bits of the multiplier each bit of the matrix depends on.
    final depends = [
      for (final row in rows) [for (var p = 0; p < row.width; p++) <int>{}]
    ];
    final bases = [
      for (final a in [BigInt.zero, ones(wa), any(wa)])
        for (final b in [...cornersB.take(3), any(wb), any(wb)]) (a, b)
    ];
    for (final (a, b) in bases) {
      final base = run(a, b);
      for (var j = 0; j < wb; j++) {
        final flipped = run(a, b ^ (BigInt.one << j));
        for (var k = 0; k < rows.length; k++) {
          final changed = base[k] ^ flipped[k];
          for (var p = 0; p < rows[k].width; p++) {
            if (bit(changed, p)) {
              depends[k][p].add(j);
            }
          }
        }
      }
    }

    // The fewest digits whose bits hold what a bit of the matrix depends
    // on. Digit `d` reads bits `d * step - 1` to `d * step + step - 1`.
    Set<int> digitsOf(Set<int> bits) {
      final sorted = bits.toList()..sort();
      if (sorted.length == 1) {
        return {min(sorted.single ~/ step, digits - 1)};
      }
      final cover = <int>{};
      var reach = -2;
      for (final j in sorted) {
        if (j <= reach) {
          continue;
        }
        var digit = j ~/ step;
        if (j % step == step - 1 && digit + 1 < digits) {
          digit++;
        }
        digit = min(digit, digits - 1);
        cover.add(digit);
        reach = digit * step + step - 1;
      }
      return cover;
    }

    final cluster = [for (var digit = 0; digit < digits; digit++) digit];
    int find(int digit) =>
        cluster[digit] == digit ? digit : cluster[digit] = find(cluster[digit]);
    final cover = [
      for (final row in depends) [for (final bits in row) digitsOf(bits)]
    ];
    for (final row in cover) {
      for (final digitsOfBit in row) {
        for (final digit in digitsOfBit.skip(1)) {
          cluster[find(digit)] = find(digitsOfBit.first);
        }
      }
    }
    int clusterOf(int k, int p) =>
        cover[k][p].isEmpty ? -1 : find(cover[k][p].first);

    BigInt wide(BigInt value, int bits) =>
        signed ? value.toSigned(bits).toUnsigned(width) : value;

    // `boothRow` of `lean/RohdHcl/Spec/Booth.lean`.
    BigInt boothRow(BigInt a, BigInt y, int row) {
      var total = BigInt.zero;
      if (row > 0 && bit(y, row * step - 1)) {
        total += a << (row * step);
      }
      for (var i = 0; i < step - 1; i++) {
        if (bit(y, row * step + i)) {
          total += a << (row * step + i);
        }
      }
      if (bit(y, row * step + step - 1)) {
        total -= a << (row * step + step - 1);
      }
      return total % modulus;
    }

    // What each cluster holds beyond its Booth rows, on each sample.
    final operands = [
      for (final a in [...cornersA, any(wa)])
        for (final b in [
          ...cornersB,
          for (var j = 0; j < wb; j++) BigInt.one << j,
          any(wb)
        ])
          (a, b),
      for (var trial = 0; trial < samples; trial++) (any(wa), any(wb))
    ];
    Map<int, Set<BigInt>> leftOver() {
      final seen = <int, Set<BigInt>>{};
      for (final (a, b) in operands) {
        final values = run(a, b);
        final sums = <int, BigInt>{};
        for (var k = 0; k < rows.length; k++) {
          for (var p = 0; p < rows[k].width; p++) {
            final column = shifts[k] + p;
            if (column < width && bit(values[k], p)) {
              final c = clusterOf(k, p);
              sums[c] = (sums[c] ?? BigInt.zero) + (BigInt.one << column);
            }
          }
        }
        for (var digit = 0; digit < digits; digit++) {
          final c = find(digit);
          sums[c] = (sums[c] ?? BigInt.zero) -
              boothRow(wide(a, wa), wide(b, wb), digit);
        }
        for (final c in {-1, for (var d = 0; d < digits; d++) find(d)}) {
          (seen[c] ??= {}).add((sums[c] ?? BigInt.zero) % modulus);
        }
      }
      return seen;
    }

    // Clusters whose left-over varies hold bits of each other: join them.
    var constants = leftOver();
    while (true) {
      final varying = [
        for (final entry in constants.entries)
          if (entry.value.length > 1) entry.key
      ]..sort();
      if (varying.isEmpty) {
        break;
      }
      if (varying.length == 1 || varying.first == -1) {
        throw RohdHclException('The rows of ${matrix.name} do not divide '
            'into Booth rows of the product.');
      }
      cluster[find(varying[1])] = find(varying[0]);
      constants = leftOver();
    }
    final total =
        constants.values.fold(BigInt.zero, (sum, value) => sum + value.single);
    if (total % modulus != BigInt.zero) {
      throw RohdHclException(
          'The rows of ${matrix.name} do not add up to the product.');
    }

    final slices = <RowSlice>[];
    for (var k = 0; k < rows.length; k++) {
      var p = 0;
      while (p < rows[k].width && shifts[k] + p < width) {
        final c = clusterOf(k, p);
        var end = p + 1;
        while (end < rows[k].width &&
            shifts[k] + end < width &&
            clusterOf(k, end) == c) {
          end++;
        }
        slices.add((
          row: k,
          first: p,
          count: end - p,
          column: shifts[k] + p,
          cluster: c
        ));
        p = end;
      }
    }
    final clusterDigits = <int, List<int>>{};
    for (var digit = 0; digit < digits; digit++) {
      (clusterDigits[find(digit)] ??= []).add(digit);
    }
    return BoothRowsProof._(
        wa,
        wb,
        signed,
        [for (final row in rows) row.width],
        List.of(shifts),
        step - 1,
        digits,
        slices,
        clusterDigits,
        {for (final entry in constants.entries) entry.key: entry.value.single});
  }

  String get _operands => '(a : BitVec $multiplicandWidth) '
      '(b : BitVec $multiplierWidth)';

  static String _sum(Iterable<String> terms, int width) =>
      terms.isEmpty ? '0#$width' : terms.join(' + ');

  /// The rows, each named by [row], widened to [width] bits, shifted to
  /// their places and added in row order.
  String rowsTotal(int width, String Function(int row) row) => _sum([
        for (var k = 0; k < rowWidths.length; k++)
          'BitVec.setWidth $width (${row(k)}) <<< ${rowShifts[k]}'
      ], width);

  /// The Lean statements that the rows of the matrix, whose definition is
  /// named [matrix], add up to the product, ending in the theorem
  /// `rows_add_up`. [decide] gives the tactic that unfolds the model and
  /// the definitions it is given and then decides what is left.
  ///
  /// The operands widened to the width of the product are `wideA a` and
  /// `wideB b`, and row `k` at its place is `rowAt<k> a b`.
  String toLean(String matrix, String Function(List<String> unfold) decide) {
    final w = width;
    final extend = signed ? 'BitVec.signExtend' : 'BitVec.setWidth';
    final buffer = StringBuffer()
      ..writeln('def wideA (a : BitVec $multiplicandWidth) : BitVec $w := '
          '$extend $w a')
      ..writeln('def wideB (b : BitVec $multiplierWidth) : BitVec $w := '
          '$extend $w b');
    for (var k = 0; k < rowWidths.length; k++) {
      buffer.writeln('def rowAt$k $_operands : BitVec $w := '
          'BitVec.setWidth $w ($matrix a b).row_$k <<< ${rowShifts[k]}');
    }
    for (final (i, part) in slices.indexed) {
      buffer.writeln('def slice$i $_operands : BitVec $w := '
          "BitVec.setWidth $w (BitVec.extractLsb' ${part.first} "
          '${part.count} ($matrix a b).row_${part.row}) <<< ${part.column}');
    }
    final sliceNames = [for (var i = 0; i < slices.length; i++) 'slice$i'];
    List<int> slicesOfRow(int k) => [
          for (final (i, part) in slices.indexed)
            if (part.row == k) i
        ];
    List<int> slicesOf(int c) => [
          for (final (i, part) in slices.indexed)
            if (part.cluster == c) i
        ];

    // Each row is its parts.
    for (var k = 0; k < rowWidths.length; k++) {
      buffer
        ..writeln('theorem row${k}_parts $_operands : rowAt$k a b = '
            '${_sum(slicesOfRow(k).map((i) => 'slice$i a b'), w)} := by')
        ..writeln('  simp only [rowAt$k, ${sliceNames.join(', ')}]')
        ..writeln('  bv_decide');
    }

    // Each cluster is its Booth rows and a constant.
    final clusters = [
      if (slices.any((part) => part.cluster == -1)) -1,
      ...clusterDigits.keys.toList()..sort()
    ];
    String name(int c) => 'cluster${c < 0 ? 'Constant' : c}';
    String constant(int c) => '${constants[c] ?? BigInt.zero}#$w';
    String booth(int digit) => 'boothRow $most (wideA a) (wideB b) $digit';
    final unfold = [
      ...sliceNames,
      'wideA',
      'wideB',
      'boothRow',
      'mulTerms',
      'mulTerm'
    ];
    for (final c in clusters) {
      buffer
        ..writeln('theorem ${name(c)} $_operands :')
        ..writeln('    ${_sum(slicesOf(c).map((i) => 'slice$i a b'), w)} = '
            '${_sum([...?clusterDigits[c]?.map(booth), constant(c)], w)} := by')
        ..writeln('  ${decide(unfold)}');
    }

    // The same of any values: the rows regrouped by cluster are the Booth
    // rows, since the constants add up to zero.
    final rowSums = [
      for (var k = 0; k < rowWidths.length; k++)
        '(${_sum(slicesOfRow(k).map((i) => 's$i'), w)})'
    ];
    final clusterSums = [
      for (final c in clusters) _sum(slicesOf(c).map((i) => 's$i'), w)
    ];
    final boothSums = [
      for (final c in clusters)
        _sum([...?clusterDigits[c]?.map((d) => 'q$d'), constant(c)], w)
    ];
    final digitNames = [for (var d = 0; d < digits; d++) 'q$d'];
    final constantsTotal = clusters.map(constant).join(' + ');
    buffer.writeln('theorem assemble (${[
      for (var i = 0; i < slices.length; i++) 's$i',
      ...digitNames
    ].join(' ')} : BitVec $w)');
    for (var index = 0; index < clusters.length; index++) {
      buffer.writeln(
          '    (h$index : ${clusterSums[index]} = ${boothSums[index]})');
    }
    buffer
      ..writeln('    : ${rowSums.join(' + ')} = '
          '${digitNames.join(' + ')} := by')
      ..writeln('  have regroup : ${rowSums.join(' + ')} = '
          '${clusterSums.map((sum) => '($sum)').join(' + ')} := by ac_rfl')
      ..writeln('  have booth : '
          '${boothSums.map((sum) => '($sum)').join(' + ')} =')
      ..writeln('      (${digitNames.join(' + ')}) + ($constantsTotal) := by '
          'ac_rfl')
      ..writeln('  have zero : $constantsTotal = 0#$w := by decide')
      ..writeln('  rw [regroup, ${[
        for (var index = 0; index < clusters.length; index++) 'h$index'
      ].join(', ')}, booth, zero, BitVec.add_zero]')
      // The multiplier is a signed number of as many bits as its digits.
      ..writeln('theorem signedB (b : BitVec $multiplierWidth) : wideB b = '
          'BitVec.signExtend $w '
          '(BitVec.setWidth ${digits * (most + 1)} (wideB b)) := by')
      ..writeln('  simp only [wideB]')
      ..writeln('  bv_decide')
      ..writeln('theorem rows_add_up $_operands :')
      ..writeln('    ${_sum([
            for (var k = 0; k < rowWidths.length; k++) 'rowAt$k a b'
          ], w)} = wideA a * wideB b := by')
      ..writeln('  rw [← boothRows_eq_mul $most (wideA a) (wideB b) '
          '${digits - 1} (signedB b)]')
      ..writeln('  simp only [boothRows, BitVec.zero_add]')
      ..writeln('  rw [${[
        for (var k = 0; k < rowWidths.length; k++) 'row${k}_parts'
      ].join(', ')}]')
      ..writeln('  exact assemble ${[
        for (var i = 0; i < slices.length; i++) '(slice$i a b)',
        for (var d = 0; d < digits; d++) '(${booth(d)})'
      ].join(' ')}')
      ..writeln('    ${clusters.map((c) => '(${name(c)} a b)').join(' ')}');
    return buffer.toString();
  }

  /// What a compression tree named [tree] on the rows of the matrix must
  /// do for the product to follow: its two output rows, `treeWidth` wide,
  /// add up to the rows `r0`, `r1` and so on at their places.
  String treeLaw(String tree, int treeWidth) {
    final rows = [for (var k = 0; k < rowWidths.length; k++) 'r$k'].join(' ');
    return '($tree $rows).add0 + ($tree $rows).add1 = '
        '${rowsTotal(treeWidth, (k) => 'r$k')}';
  }

  /// The binders of the rows `r0`, `r1` and so on of [treeLaw].
  String get rowBinders => [
        for (final (k, width) in rowWidths.indexed) '(r$k : BitVec $width)'
      ].join(' ');

  /// The Lean theorem `product_of_tree`, which follows [toLean]: the
  /// multiplier named [multiplier], which gives the rows of [matrix] to
  /// [tree] and adds its two output rows with [adder], computes the
  /// product of its operands if the tree keeps the sum of its rows.
  ///
  /// The tree and the matrix are not unfolded: the matrix is known by
  /// `rows_add_up` and the tree by the law alone.
  String productOfTree(
      {required String multiplier,
      required String matrix,
      required String tree,
      required int treeWidth,
      required String adder}) {
    final rows = [
      for (var k = 0; k < rowWidths.length; k++) '($matrix a b).row_$k'
    ].join(' ');
    return '''
theorem product_of_tree (tree : ∀ $rowBinders, ${treeLaw(tree, treeWidth)})
    $_operands : ($multiplier a b).product = wideA a * wideB b := by
  have rows := rows_add_up a b
  simp only [${[
      for (var k = 0; k < rowWidths.length; k++) 'rowAt$k'
    ].join(', ')}] at rows
  have sums := tree $rows
  simp only [$multiplier, $adder]
  generalize wideA a * wideB b = product at rows ⊢
  generalize ($tree $rows).add0 = add0 at sums ⊢
  generalize ($tree $rows).add1 = add1 at sums ⊢
${[
      for (var k = 0; k < rowWidths.length; k++)
        '  generalize ($matrix a b).row_$k = r$k at rows sums'
    ].join('\n')}
  bv_decide
''';
  }
}
