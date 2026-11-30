// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_sign_extension_test.dart
// Ties the record of a sign extension scheme to the hardware and to the
// theorem that makes a certified record add up at every size.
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

import 'lean_hcl_test_helpers.dart';

const _imports = ['RohdHcl.Spec.BitPolynomial'];
const _opens = ['RohdHcl.Spec'];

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

/// The rows of partial products before and after a sign extension scheme:
/// `raw_r` and the bits of `signs` before, `row_k` after.
class _ExtendedRows extends Module {
  /// The record of what the scheme did.
  late final BitSumCertificate certificate;

  /// How many rows there are before extension, and how wide each is.
  late final int digits;
  late final int rowWidth;

  /// How far each row after extension is shifted, and how wide it is.
  late final List<int> rowShifts;
  late final List<int> rowWidths;

  /// How far apart rows are before extension.
  late final int shift;

  final bool signedMultiplicand;
  final bool signedMultiplier;

  _ExtendedRows(
      int multiplicand, int multiplier, int radix, SignExtensionFunction scheme,
      {required this.signedMultiplicand, required this.signedMultiplier})
      : super(name: 'extended_rows') {
    final rows = PartialProductGenerator(
        addInput('a', leanInput('a', multiplicand), width: multiplicand),
        addInput('b', leanInput('b', multiplier), width: multiplier),
        RadixEncoder(radix),
        signedMultiplicand:
            StaticOrRuntimeParameter.staticValue(value: signedMultiplicand),
        signedMultiplier:
            StaticOrRuntimeParameter.staticValue(value: signedMultiplier));
    digits = rows.rows;
    rowWidth = rows.selector.width;
    shift = rows.shift;
    for (var row = 0; row < digits; row++) {
      addOutput('raw_$row', width: rowWidth) <=
          rows.partialProducts[row].rconcat();
    }
    addOutput('signs', width: digits) <=
        [
          for (var row = 0; row < digits; row++)
            rows.encoder.fetchEncoding(row).sign
        ].rconcat();
    certificate = signExtensionCertificate(rows, scheme);
    rowShifts = List.of(rows.rowShift);
    rowWidths = [for (final row in rows.partialProducts) row.length];
    for (final (row, bits) in rows.partialProducts.indexed) {
      addOutput('row_$row', width: bits.length) <= bits.rconcat();
    }
  }
}

/// Adds to [checks] the rows [rows] under the name [name], with four
/// statements: the record is certified, each bit of the extended rows of
/// the hardware is its bit of the record, the bits of the record
/// therefore add up to the rows before, and the hardware's rows do.
Future<void> _addTie(LeanChecks checks, String name, _ExtendedRows rows) async {
  await rows.build();
  final certificate = rows.certificate;
  expect(certificate.failure, isNull);
  final model = LeanModel(rows,
      synthesizer: LeanSynthesizer(library: 'RohdHcl'),
      name: 'SignExtensionTie_$name');
  final top = model.topName;
  final a = rows.input('a').width;
  final b = rows.input('b').width;
  final width = a + b;
  final operands = '(a : BitVec $a) (b : BitVec $b)';

  // Numbered bits are the bits of each row before in turn, then the signs.
  final atoms = [
    for (var row = 0; row < rows.digits; row++)
      for (var column = 0; column < rows.rowWidth; column++)
        '($top a b).raw_$row.getLsbD $column',
    for (var row = 0; row < rows.digits; row++) '($top a b).signs.getLsbD $row',
  ];
  final values = [
    'fun index =>',
    for (final (index, atom) in atoms.indexed)
      'if index = $index then $atom else',
    'false'
  ].join(' ');

  var recorded = 0;
  String isRecorded(int row, int position) =>
      '($top a b).row_$row.getLsbD $position = BitExpr.eval (atomsOf a b) '
      '${certificate.leanBit('record', recorded++)}';
  final traced = [
    for (final (row, rowWidth) in rows.rowWidths.indexed)
      for (var position = 0; position < rowWidth; position++)
        if (rows.rowShifts[row] + position < width) isRecorded(row, position)
  ].join(' ∧\n    ');
  final gates = [
    for (var index = 0; index < certificate.bits.length; index++)
      certificate.leanBit('record', index)
  ];
  final everyGate = RegExp(r'^def (record\.e\d+) ', multiLine: true)
      .allMatches(certificate.toLean('record'))
      .map((match) => match.group(1)!)
      .toSet();
  expect(everyGate, containsAll(gates.toSet()));

  // The rows before as signed numbers: bits, less the top bit carried on,
  // plus the sign, each at its place.
  String wide(String bits) => 'BitVec.setWidth $width ($bits)';
  String signBit(int row) => "BitVec.extractLsb' $row 1 ($top a b).signs";
  final before = <String>[];
  for (var row = 0; row < rows.digits; row++) {
    final place = row * rows.shift;
    final signed = row < rows.digits - 1 || rows.signedMultiplier;
    final carried = rows.signedMultiplicand
        ? "BitVec.extractLsb' ${rows.rowWidth - 1} 1 ($top a b).raw_$row"
        : signed
            ? signBit(row)
            : null;
    final carriedOn = carried == null
        ? ''
        : ' - ${wide(carried)} <<< ${place + rows.rowWidth}';
    final sign = signed ? ' + ${wide(signBit(row))} <<< $place' : '';
    before.add('${wide('($top a b).raw_$row')} <<< $place$carriedOn$sign');
  }
  final after = [
    for (final (row, shift) in rows.rowShifts.indexed)
      '${wide('($top a b).row_$row')} <<< $shift'
  ].join(' + ');

  checks.add(
      model,
      '''
${a + b <= leanExhaustiveInputBits ? model.exhaustiveGuards() : model.sampledGuards(random: 16, maxCorners: 32)}
${certificate.toLean('record')}
theorem certified : record.certified = true := by decide +kernel

def atomsOf $operands : Nat → Bool := $values

theorem ${top}_traced $operands :
    $traced := by
  ${model.bvDecideTactic(specifications: [
            ...everyGate,
            'BitExpr.eval',
            'atomsOf'
          ])}

theorem ${top}_keeps (values : Nat → Bool) :
    weightedBits values record.bits % 2 ^ record.width =
      BitPoly.eval values record.count record.total % 2 ^ record.width :=
  record.adds_up certified values

theorem ${top}_rows $operands :
    $after =
      ${before.join(' +\n      ')} := by
  ${model.bvDecideTactic()}

${model.kernelCheckedAudit('${top}_keeps')}
''',
      imports: _imports,
      opens: _opens);
}

void main() {
  tearDown(() async {
    await Simulator.reset();
  });
  tearDownAll(closeLeanSession);

  test('recorded rows are the hardware, and so add up to the rows before',
      () async {
    final checks = LeanChecks();
    await _addTie(
        checks,
        'CompactRect_R4_6x6_S',
        _ExtendedRows(6, 6, 4, CompactRectSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true));
    // A multiplier wide enough that the last sign lands beyond the first
    // row's extension.
    await _addTie(
        checks,
        'CompactRect_R4_4x8_S',
        _ExtendedRows(4, 8, 4, CompactRectSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true));
    await _addTie(
        checks,
        'StopBits_R4_6x6_U',
        _ExtendedRows(6, 6, 4, StopBitsSignExtension.new,
            signedMultiplicand: false, signedMultiplier: false));
    await _addTie(
        checks,
        'StopBits_R2_4x7_S',
        _ExtendedRows(4, 7, 2, StopBitsSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true));
    await _addTie(
        checks,
        'Compact_R2_5x5_S',
        _ExtendedRows(5, 5, 2, CompactSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true));
    await _addTie(
        checks,
        'Brute_R8_6x6_US',
        _ExtendedRows(6, 6, 8, BruteSignExtension.new,
            signedMultiplicand: false, signedMultiplier: true));
    await checks.run();
  });

  test('Lean refuses the schemes that the Dart check refuses', () async {
    final checks = LeanChecks();
    for (final (name, scheme) in <(String, SignExtensionFunction)>[
      ('None', NoneSignExtension.new),
      ('NoLastCarry', _NoLastCarry.new),
    ]) {
      final rows = _ExtendedRows(6, 6, 4, scheme,
          signedMultiplicand: false, signedMultiplier: true);
      await rows.build();
      expect(rows.certificate.addsUp, isFalse);
      checks.add(
          LeanModel(rows,
              synthesizer: LeanSynthesizer(library: 'RohdHcl'),
              name: 'SignExtensionWrong_$name'),
          '''
${rows.certificate.toLean('record')}
theorem refused : record.certified = false := by decide +kernel
''',
          imports: _imports,
          opens: _opens);
    }
    await checks.run();
  });

  test('the theorem of every size rests on the kernel alone', () async {
    final rows = _ExtendedRows(4, 4, 4, BruteSignExtension.new,
        signedMultiplicand: false, signedMultiplier: false);
    await rows.build();
    await expectLeanProofs(
        LeanModel(rows,
            synthesizer: LeanSynthesizer(library: 'RohdHcl'),
            name: 'BitPolynomialAudit'),
        '#kernel_checked BitSumRecord.adds_up\n',
        imports: _imports,
        opens: _opens);
  });
}
