// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// compression_certificate.dart
// A record of where the compressors of a column compressor are placed, and
// the check that makes its output rows add up to its input rows.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:collection';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A compressor of up to three wires of one column, which makes a sum wire
/// in the same column and a carry wire in the next.
typedef CompressorPlacement = ({int column, List<int> inputs});

/// Where the compressors of a compression tree, such as a
/// [ColumnCompressor], are placed, read from the hardware as built.
///
/// Wires are numbered: first each bit of each input row, in row order from
/// the least significant bit, then the sum and the carry of each compressor
/// in [steps]. A wire in column `c` counts `2^c` when set.
///
/// If [keepsSum] holds, the output rows add up to the input rows, each
/// shifted to its place, modulo two to the [width]:
/// `RohdHcl.Spec.CompressionRecord.keeps_sum` in
/// `lean/RohdHcl/Spec/CompressionTree.lean` proves that of every record, at
/// every width.
class CompressionCertificate {
  /// The number of columns, which is the width of each output row.
  final int width;

  /// The column of each input wire.
  final List<int> columns;

  /// The compressors, each after those whose wires it takes.
  final List<CompressorPlacement> steps;

  /// The wire at each position of each output row, least significant
  /// first, or `null` where the row holds zero.
  final List<List<int?>> rows;

  /// What each wire is, for [failure].
  final List<String> _names;

  CompressionCertificate._(this.width, List<int> columns,
      List<CompressorPlacement> steps, List<List<int?>> rows, this._names)
      : columns = UnmodifiableListView(columns),
        steps = UnmodifiableListView(steps),
        rows = UnmodifiableListView(rows);

  /// Records the compressors of [compressor], which must be combinational.
  ///
  /// See [CompressionCertificate.between] for what is followed.
  factory CompressionCertificate.of(ColumnCompressor compressor) =>
      CompressionCertificate.between(
          inputs: [
            for (var row = 0; compressor.inputs.containsKey('row_$row'); row++)
              compressor.input('row_$row')
          ],
          shifts: compressor.rowShift,
          outputs: [compressor.add0, compressor.add1]);

  /// Records the compressors between the rows [inputs], each shifted left
  /// by its entry of [shifts], and the rows [outputs] of one width.
  ///
  /// Each bit of the output rows and of each compressor's inputs is
  /// followed back through connections, concatenations and slices to a bit
  /// of [inputs], a [Compressor2] or [Compressor3], or a constant zero. A
  /// [Compressor4] is recorded as the two [Compressor3]s it is made of.
  /// Anything else on the way, such as a flop of a pipelined compressor,
  /// throws a [RohdHclException].
  factory CompressionCertificate.between(
      {required List<Logic> inputs,
      required List<int> shifts,
      required List<Logic> outputs}) {
    if (inputs.length != shifts.length) {
      throw RohdHclException('Each input row needs a shift.');
    }
    if (outputs.isEmpty ||
        outputs.any((row) => row.width != outputs.first.width)) {
      throw RohdHclException('Output rows must be of one width.');
    }
    return _CompressionTrace(inputs, shifts).certificate(outputs);
  }

  /// Why the output rows may not add up to the input rows, or `null` if
  /// every wire is used exactly once at its own weight.
  late final String? failure = () {
    final live = <int, int>{
      for (final (wire, column) in columns.indexed) wire: column
    };
    var count = columns.length;
    for (final step in steps) {
      if (step.inputs.length > 3) {
        return 'The compressor of ${_names[count]} has more than three '
            'inputs.';
      }
      for (final wire in step.inputs) {
        final column = live.remove(wire);
        if (column != step.column) {
          return 'The compressor of ${_names[count]} in column '
              '${step.column} takes ${_names[wire]}, which '
              '${column == null ? 'is already used' : 'is in column $column'}'
              '.';
        }
      }
      live[count] = step.column;
      if (step.column + 1 < width) {
        live[count + 1] = step.column + 1;
      }
      count += 2;
    }
    for (final (row, wires) in rows.indexed) {
      for (final (position, wire) in wires.indexed) {
        if (wire == null) {
          continue;
        }
        final column = live.remove(wire);
        if (column != position) {
          return 'Position $position of output row $row holds '
              '${_names[wire]}, which '
              '${column == null ? 'is already used' : 'is in column $column'}'
              '.';
        }
      }
    }
    if (live.isNotEmpty) {
      return '${_names[live.keys.first]} in column ${live.values.first} is '
          'not used.';
    }
    return null;
  }();

  /// Whether every wire is used exactly once at its own weight, so that
  /// the output rows add up to the input rows.
  bool get keepsSum => failure == null;

  /// A Lean definition named [name] of this record as a
  /// `RohdHcl.Spec.CompressionRecord`.
  String toLean(String name) {
    String list<T>(Iterable<T> items, String Function(T item) show) =>
        '[${items.map(show).join(', ')}]';
    return '''
def $name : CompressionRecord where
  width := $width
  columns := ${list(columns, (column) => '$column')}
  steps := ${list(steps, (step) => '⟨${step.column}, ${step.inputs}⟩')}
  rows := ${list(rows, (row) => list(row, (wire) => wire == null ? 'none' : 'some $wire'))}
''';
  }
}

/// The wires found so far while the output rows of one tree are followed.
class _CompressionTrace {
  /// The wire of each bit of each signal that is one.
  final Map<Logic, List<int>> _wires = Map.identity();

  final List<int> _columns = [];
  final List<String> _names = [];
  final List<CompressorPlacement> _steps = [];

  /// The compressors whose inputs are being followed.
  final Set<Module> _placing = Set.identity();

  _CompressionTrace(List<Logic> inputs, List<int> shifts) {
    for (final (row, input) in inputs.indexed) {
      _wires[input] = [
        for (var bit = 0; bit < input.width; bit++)
          _wire('bit $bit of row $row', shifts[row] + bit)
      ];
    }
  }

  int _wire(String name, int column) {
    _columns.add(column);
    _names.add(name);
    return _columns.length - 1;
  }

  /// The wire that drives bit [bit] of [signal], or `null` for zero.
  int? _source(Logic signal, int bit) {
    var at = signal;
    var index = bit;
    final seen = <(Logic, int)>{};
    while (true) {
      final known = _wires[at];
      if (known != null) {
        return known[index];
      }
      if (at is Const) {
        if (at.value[index] == LogicValue.zero) {
          return null;
        }
        throw RohdHclException(
            'A constant other than zero drives ${signal.name}.');
      }
      final module = at.isOutput ? at.parentModule : null;
      if (module is Compressor2 || module is Compressor3) {
        // Its outputs are wires: what is inside it is not followed.
        _place(module! as BitCompressor);
        continue;
      }
      if (!seen.add((at, index))) {
        throw RohdHclException('${signal.name} depends on itself.');
      }
      final source = at.srcConnection;
      if (source != null) {
        at = source;
      } else if (module is Concat) {
        var first = 0;
        for (final input in module.inputs.values) {
          if (index < first + input.width) {
            at = input;
            index -= first;
            break;
          }
          first += input.width;
        }
      } else if (module is BusSubset) {
        index = module.startIndex <= module.endIndex
            ? module.startIndex + index
            : module.startIndex - index;
        at = module.original;
      } else {
        final from = module == null ? '' : ', an output of ${module.name}';
        throw RohdHclException('${at.name}$from on the way to '
            '${signal.name} is not a connection, a concatenation, a slice, '
            'a compressor or an input row.');
      }
    }
  }

  /// Records [placed] and gives its outputs their wires.
  void _place(BitCompressor placed) {
    if (!_placing.add(placed)) {
      throw RohdHclException('${placed.name} depends on itself.');
    }
    final bits = placed.input('compressBits');
    if (bits.width != (placed is Compressor2 ? 2 : 3)) {
      throw RohdHclException('${placed.name} has ${bits.width} inputs.');
    }
    final inputs = [
      for (var bit = 0; bit < bits.width; bit++) _source(bits, bit)
    ].nonNulls.toList();
    if (inputs.isEmpty) {
      throw RohdHclException('${placed.name} compresses only zeros.');
    }
    final column = _columns[inputs.first];
    _steps.add((column: column, inputs: inputs));
    _wires[placed.sum] = [_wire('the sum of ${placed.name}', column)];
    _wires[placed.carry] = [_wire('the carry of ${placed.name}', column + 1)];
    _placing.remove(placed);
  }

  /// The record of the tree whose output rows are [outputs].
  CompressionCertificate certificate(List<Logic> outputs) {
    final inputs = _columns.length;
    final rows = [
      for (final row in outputs)
        [for (var bit = 0; bit < row.width; bit++) _source(row, bit)]
    ];
    return CompressionCertificate._(
        outputs.first.width, _columns.sublist(0, inputs), _steps, rows, _names);
  }
}
