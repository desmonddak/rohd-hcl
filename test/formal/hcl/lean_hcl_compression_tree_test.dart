// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_compression_tree_test.dart
// Ties the record of a compression tree to the hardware and to the theorem
// that makes a certified record keep the sum of its rows at every width.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import '../../arithmetic/multiplication/wired_compression.dart';
import 'lean_hcl_test_helpers.dart';

const _imports = ['RohdHcl.Spec.CompressionTree'];
const _opens = ['RohdHcl.Spec'];

/// What evaluating a record unfolds to, for `simp`.
const _evaluation = [
  'record',
  'compressed',
  'Compress.values',
  'sumBit',
  'carryBit',
  'List.map',
  'List.getD_cons_zero',
  'List.getD_cons_succ',
  'List.cons_append',
  'List.nil_append',
];

/// Adds to [checks] the tree [tree], whose rows `row_i` have [widths] and
/// are shifted by [shifts] and whose output rows are `add0` and `add1`,
/// with four statements about it: its record [certificate] is certified,
/// each output bit of the hardware is its wire of the record, the rows of
/// the record therefore keep the sum, and the hardware does add up.
///
/// With [onlyTraced], the only statement is that the hardware is
/// [certificate], for a record of some other tree that Lean is to refuse.
Future<void> _addTie(LeanChecks checks, String name, Module tree,
    CompressionCertificate certificate, List<int> widths, List<int> shifts,
    {bool onlyTraced = false}) async {
  if (!tree.hasBuilt) {
    await tree.build();
  }
  expect(certificate.failure, isNull);

  final model = LeanModel(tree,
      synthesizer: LeanSynthesizer(library: 'RohdHcl'),
      name: 'CompressionTie_$name');
  final top = model.topName;
  final rows = [for (var row = 0; row < widths.length; row++) 'row_$row'];
  final binders = [
    for (final (row, width) in widths.indexed) '(row_$row : BitVec $width)'
  ].join(' ');
  final outputs = '($top ${rows.join(' ')})';
  final bits = [
    for (final (row, width) in widths.indexed)
      for (var bit = 0; bit < width; bit++) 'row_$row.getLsbD $bit'
  ].join(', ');
  String wireOf(int? wire) => wire == null
      ? 'false'
      : '(compressed [$bits] record.steps).getD $wire false';
  final traced = [
    for (final (row, wires) in certificate.rows.indexed)
      for (final (position, wire) in wires.indexed)
        '$outputs.add$row.getLsbD $position = ${wireOf(wire)}'
  ].join(' ∧\n    ');
  final total = [
    for (final (row, shift) in shifts.indexed)
      '(BitVec.setWidth ${certificate.width} row_$row <<< $shift)'
  ].join(' + ');
  final inputBits = widths.fold(0, (sum, width) => sum + width);

  final isRecord = '''
${certificate.toLean('record')}
set_option linter.unusedSimpArgs false in
theorem ${top}_traced $binders :
    $traced := by
  ${model.bvDecideTactic(specifications: _evaluation)}
''';
  if (onlyTraced) {
    checks.add(model, isRecord, imports: _imports, opens: _opens);
    return;
  }

  checks.add(
      model,
      '''
${inputBits <= leanExhaustiveInputBits ? model.exhaustiveGuards() : model.sampledGuards()}
$isRecord
theorem certified : record.certified = true := by decide +kernel

theorem ${top}_keeps (bits : List Bool) (sized : bits.length = record.columns.length) :
    weighted (compressed bits record.steps) (outputWires record.rows) % 2 ^ record.width =
      weighted bits (inputWires 0 record.columns) % 2 ^ record.width :=
  record.keeps_sum certified bits sized

theorem ${top}_adds_up $binders :
    $outputs.add0 + $outputs.add1 = $total := by
  ${model.bvDecideTactic()}

${model.kernelCheckedAudit('${top}_keeps')}
''',
      imports: _imports,
      opens: _opens);
}

/// Adds the tie of a [ColumnCompressor] on rows of [widths] shifted by
/// [shifts]; see [_addTie].
Future<void> _addCompressorTie(
    LeanChecks checks, String name, List<int> widths, List<int> shifts,
    {bool use42Compressors = false,
    CompressionTreeDelayConfig? delayConfig}) async {
  final compressor = ColumnCompressor([
    for (final (row, width) in widths.indexed) leanInput('r$row', width)
  ], shifts, use42Compressors: use42Compressors, delayConfig: delayConfig);
  await _addTie(checks, name, compressor, CompressionCertificate.of(compressor),
      widths, shifts);
}

/// The widths and shifts of the rows that a signed radix-4 multiplier of
/// [width] bits gives its compressor.
Future<(List<int> widths, List<int> shifts)> _multiplierRows(int width) async {
  final multiplier = CompressionTreeMultiplier(
      Logic(width: width), Logic(width: width),
      signedMultiplicand: StaticOrRuntimeParameter.staticValue(value: true),
      signedMultiplier: StaticOrRuntimeParameter.staticValue(value: true));
  await multiplier.build();
  final compressor = multiplier.subModules.whereType<ColumnCompressor>().single;
  return (
    [
      for (var row = 0; compressor.inputs.containsKey('row_$row'); row++)
        compressor.input('row_$row').width
    ],
    compressor.rowShift
  );
}

void main() {
  tearDown(() async {
    await Simulator.reset();
  });
  tearDownAll(closeLeanSession);

  test('a recorded tree is the hardware, and so keeps the sum of its rows',
      () async {
    final checks = LeanChecks();
    final delays = CompressionTreeDelayConfig(
        compressor3: CompressorDelayTable(sum: [5, 2, 1], carry: [1, 3, 4]));
    final (widths, shifts) = await _multiplierRows(6);
    for (final use42 in [false, true]) {
      final kind = use42 ? 'C42' : 'C32';
      await _addCompressorTie(
          checks, 'Schoolbook_$kind', List.filled(4, 4), [0, 1, 2, 3],
          use42Compressors: use42);
      await _addCompressorTie(
          checks, 'Delays_$kind', List.filled(4, 4), [0, 1, 2, 3],
          use42Compressors: use42, delayConfig: delays);
      // Rows that are not arranged as partial products are.
      await _addCompressorTie(
          checks, 'Irregular_$kind', [5, 3, 7, 2, 6], [2, 0, 4, 1, 3],
          use42Compressors: use42);
      await _addCompressorTie(checks, 'Multiplier_$kind', widths, shifts,
          use42Compressors: use42);
    }
    final adder = fullAdderTree();
    await _addTie(checks, 'FullAdder', adder, adder.certificate,
        List.filled(3, 1), List.filled(3, 0));
    await checks.run();
  });

  test('hardware is not the record of a tree built otherwise', () async {
    final rows = [for (var row = 0; row < 4; row++) leanInput('r$row', 4)];
    final compressor = ColumnCompressor(rows, [0, 1, 2, 3]);
    final other = ColumnCompressor(rows, [0, 1, 2, 3], use42Compressors: true);
    final checks = LeanChecks();
    await _addTie(checks, 'Not_C42', compressor,
        CompressionCertificate.of(other), List.filled(4, 4), [0, 1, 2, 3],
        onlyTraced: true);
    await checks.expectRejected('counterexample');
  });

  test('Lean refuses the trees that the Dart check refuses', () async {
    final checks = LeanChecks();
    for (final build in wrongCompressions.keys) {
      final tree = build();
      await tree.build();
      final certificate = tree.certificate;
      expect(certificate.keepsSum, isFalse);
      checks.add(
          LeanModel(tree,
              synthesizer: LeanSynthesizer(library: 'RohdHcl'),
              name: 'CompressionWrong_${tree.name}'),
          '''
${certificate.toLean('record')}
theorem refused : record.certified = false := by decide +kernel
''',
          imports: _imports,
          opens: _opens);
    }
    await checks.run();
  });

  test('the theorem of every width rests on the kernel alone', () async {
    final tree = fullAdderTree();
    await tree.build();
    await expectLeanProofs(
        LeanModel(tree,
            synthesizer: LeanSynthesizer(library: 'RohdHcl'),
            name: 'CompressionTheoremAudit'),
        [
          for (final theorem in [
            'CompressionRecord.keeps_sum',
            'weighted_outputWires',
          ])
            '#kernel_checked $theorem\n'
        ].join(),
        imports: _imports,
        opens: _opens);
  });
}
