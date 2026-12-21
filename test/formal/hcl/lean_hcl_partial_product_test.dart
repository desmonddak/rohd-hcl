// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_partial_product_test.dart
// Ties the record of rows of partial products to the hardware and to the
// theorems that make a certified record add up to the product for operands
// of any widths.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

const _imports = ['RohdHcl.Spec.ProductRows'];
const _opens = ['RohdHcl.Spec'];

/// Sign-extended rows of partial products as `row_k`, and each multiple of
/// the multiplicand that is made with an adder as `multiple_k`.
class _ProductRows extends Module {
  /// The record of the rows.
  late final PartialProductCertificate certificate;

  /// How far each row is shifted, and how wide it is.
  late final List<int> rowShifts;
  late final List<int> rowWidths;

  _ProductRows(
      int multiplicand, int multiplier, int radix, SignExtensionFunction scheme,
      {required bool signedMultiplicand, required bool signedMultiplier})
      : super(name: 'product_rows') {
    final rows = PartialProductGenerator(
        addInput('a', leanInput('a', multiplicand), width: multiplicand),
        addInput('b', leanInput('b', multiplier), width: multiplier),
        RadixEncoder(radix),
        signedMultiplicand:
            StaticOrRuntimeParameter.staticValue(value: signedMultiplicand),
        signedMultiplier:
            StaticOrRuntimeParameter.staticValue(value: signedMultiplier));
    certificate = partialProductCertificate(rows, scheme);
    for (final times in certificate.multiples) {
      final multiple = rows.selector.multiples.elements[times - 1];
      addOutput('multiple_$times', width: multiple.width) <= multiple;
    }
    rowShifts = List.of(rows.rowShift);
    rowWidths = [for (final row in rows.partialProducts) row.length];
    for (final (row, bits) in rows.partialProducts.indexed) {
      addOutput('row_$row', width: bits.length) <= bits.rconcat();
    }
  }
}

/// Sign-extended rows of partial products as `row_k`, where the inputs
/// `signed_a` and `signed_b` select whether each operand is signed.
class _SelectedRows extends Module {
  /// The record of the rows.
  late final PartialProductCertificate certificate;

  /// How far each row is shifted, and how wide it is.
  late final List<int> rowShifts;
  late final List<int> rowWidths;

  _SelectedRows(
      int multiplicand, int multiplier, int radix, SignExtensionFunction scheme)
      : super(name: 'selected_rows') {
    final rows = PartialProductGenerator(
        addInput('a', leanInput('a', multiplicand), width: multiplicand),
        addInput('b', leanInput('b', multiplier), width: multiplier),
        RadixEncoder(radix),
        signedMultiplicand: StaticOrRuntimeParameter.runtime(
            addInput('signed_a', leanInput('signed_a', 1)),
            name: 'signed_a'),
        signedMultiplier: StaticOrRuntimeParameter.runtime(
            addInput('signed_b', leanInput('signed_b', 1)),
            name: 'signed_b'));
    certificate = partialProductCertificate(rows, scheme);
    rowShifts = List.of(rows.rowShift);
    rowWidths = [for (final row in rows.partialProducts) row.length];
    for (final (row, bits) in rows.partialProducts.indexed) {
      addOutput('row_$row', width: bits.length) <= bits.rconcat();
    }
  }
}

/// Partial-product rows and their compressor in one hardware hierarchy.
class _ComposedProductRows extends Module {
  /// The partial-product proof record.
  late final PartialProductCertificate partialCertificate;

  /// The compression proof record.
  late final CompressionCertificate compressionCertificate;

  /// Width of each partial-product row.
  late final List<int> rowWidths;

  /// Shift of each partial-product row.
  late final List<int> rowShifts;

  _ComposedProductRows() : super(name: 'composed_product_rows') {
    final a = addInput('a', leanInput('a', 4), width: 4);
    final b = addInput('b', leanInput('b', 4), width: 4);
    final rows = PartialProductGenerator(a, b, RadixEncoder(4),
        signedMultiplicand: StaticOrRuntimeParameter.staticValue(value: true),
        signedMultiplier: StaticOrRuntimeParameter.staticValue(value: true));
    partialCertificate =
        partialProductCertificate(rows, CompactRectSignExtension.new);
    rowWidths = [for (final row in rows.partialProducts) row.length];
    rowShifts = List.of(rows.rowShift);
    final rowSignals = [for (final row in rows.partialProducts) row.rconcat()];
    for (final (index, row) in rowSignals.indexed) {
      addOutput('row_$index', width: row.width) <= row;
    }

    final compressor = ColumnCompressor(rowSignals, rowShifts);
    compressionCertificate = CompressionCertificate.of(compressor);
    addOutput('add0', width: compressor.add0.width) <= compressor.add0;
    addOutput('add1', width: compressor.add1.width) <= compressor.add1;
  }
}

/// Adds to [checks] the rows [rows] under the name [name], with these
/// statements: the record is certified; each bit of the hardware's rows is
/// its bit of the record; each multiple made with an adder is that many
/// times the multiplicand, so what the record is given holds by the
/// theorem of every width; the bits of the record therefore add up to the
/// product; and the hardware's rows do.
///
/// Lean's kernel evaluates the check of the record unless [compiled], which
/// has Lean's compiler evaluate it: the kernel is slow, and runs out of
/// depth on the polynomials of radix 16.
///
/// Unless [direct] is false, the hardware's rows are also shown to add up
/// to the product by `bv_decide` alone, which stops being practical at
/// about 12 bits.
Future<void> _addTie(LeanChecks checks, String name, _ProductRows rows,
    {bool compiled = false, bool direct = true}) async {
  await rows.build();
  final certificate = rows.certificate;
  expect(certificate.failure, isNull);
  final model = LeanModel(rows,
      synthesizer: LeanSynthesizer(library: 'RohdHcl'),
      name: 'PartialProductTie_$name');
  final top = model.topName;
  final a = certificate.multiplicandWidth;
  final b = certificate.multiplierWidth;
  final width = a + b;
  final columns = certificate.columns;
  final signedA = certificate.signedMultiplicand;
  final signedB = certificate.signedMultiplier;
  final operands = '(a : BitVec $a) (b : BitVec $b)';

  // Numbered bits are the multiplicand's, the multiplier's, then those of
  // each multiple made with an adder.
  String multipleBits(int index, int times) {
    final first = certificate.firstOfMultiple(index);
    return 'if index < ${first + columns + 1} then '
        '($top a b).multiple_$times.getLsbD (index - $first) else';
  }

  final values = [
    'fun index =>',
    'if index < $a then a.getLsbD index else',
    'if index < $width then b.getLsbD (index - $a) else',
    for (final (index, times) in certificate.multiples.indexed)
      multipleBits(index, times),
    'false'
  ].join('\n    ');

  var recorded = 0;
  String isRecorded(int row, int position) =>
      '($top a b).row_$row.getLsbD $position = BitExpr.eval (atomsOf a b) '
      '${certificate.leanBit('record', recorded++)}';
  // One statement for each row: one of all rows is more than `bv_decide`
  // takes at 32 bits.
  final traced = [
    for (final (row, rowWidth) in rows.rowWidths.indexed)
      [
        for (var position = 0; position < rowWidth; position++)
          if (rows.rowShifts[row] + position < width) isRecorded(row, position)
      ].join(' ∧\n    ')
  ];
  final everyGate = RegExp(r'^def (record\.e\d+) ', multiLine: true)
      .allMatches(certificate.toLean('record'))
      .map((match) => match.group(1)!)
      .toSet();

  final gatesUnfolded = model.bvDecideTactic(
      specifications: [...everyGate, 'BitExpr.eval', 'atomsOf']);
  String tracedRow(int row, String statement) => '''
theorem ${top}_traced$row $operands :
    $statement := by
  $gatesUnfolded
''';
  final tracedRows = [
    for (final (row, statement) in traced.indexed)
      if (statement.isNotEmpty) tracedRow(row, statement)
  ].join('\n');

  // Each multiple made with an adder: what the hardware makes, and so that
  // what the record is given of it holds.
  final multiples = StringBuffer();
  for (final (index, times) in certificate.multiples.indexed) {
    final first = certificate.firstOfMultiple(index);
    final skipped = List.filled(index + 2, 'if_neg (by omega)').join(', ');
    multiples.write('''
theorem ${top}_times$times $operands :
    ($top a b).multiple_$times =
      BitVec.ofNat ${columns + 1} $times * widenAs $signedA ${columns + 1} a := by
  ${model.bvDecideTactic(specifications: ['widenAs'])}

theorem ${top}_given$times $operands :
    (2 ^ record.width : Int) ∣ BitPoly.eval (atomsOf a b) record.count
      (BitPoly.multipleOf $signedA $times $first $columns $a) :=
  BitPoly.dvd_eval_multipleOf (atomsOf a b) record.count $signedA $times $first $width a
    (($top a b).multiple_$times.setWidth $columns) (by decide) (by decide)
    (${top}_isA a b)
    (by
      intro i below
      simp only [atomsOf]
      rw [$skipped, if_pos (by omega), BitVec.getLsbD_setWidth]
      simp [below])
    (by decide) (by decide)
    (by
      rw [${top}_times$times]
      exact widenAs_multiple $signedA $times $columns $width a (by decide) (by decide)
        (by decide) (by decide) (by decide))

''');
  }
  final given = [
    for (final times in certificate.multiples)
      '(And.intro (${top}_given$times a b) ',
    'True.intro',
    ')' * certificate.multiples.length,
  ].join();

  final after = [
    for (final (row, shift) in rows.rowShifts.indexed)
      '(BitVec.setWidth $width ($top a b).row_$row) <<< $shift'
  ].join(' + ');
  String wide(String operand, {required bool signed}) =>
      'BitVec.${signed ? 'signExtend' : 'setWidth'} $width $operand';

  checks.add(
      model,
      '''
${width <= leanExhaustiveInputBits ? model.exhaustiveGuards() : model.sampledGuards(random: 16, maxCorners: 32)}
${certificate.toLean('record')}
theorem certified : record.certified = true := by
  ${compiled ? 'native_decide' : 'decide +kernel'}

def atomsOf $operands : Nat → Bool :=
    $values

theorem ${top}_isA $operands : ∀ i, i < $a → atomsOf a b i = a.getLsbD i := by
  intro i below
  simp [atomsOf, below]

theorem ${top}_isB $operands : ∀ i, i < $b → atomsOf a b ($a + i) = b.getLsbD i := by
  intro i below
  simp only [atomsOf]
  rw [if_neg (by omega), if_pos (by omega)]
  simp

$tracedRows
$multiples
theorem ${top}_product $operands :
    weightedBits (atomsOf a b) record.bits % 2 ^ record.width =
      (readAs $signedA a * readAs $signedB b) % 2 ^ record.width :=
  record.rows_are_product certified $signedA $signedB a b rfl (by decide) (atomsOf a b)
    (${top}_isA a b) (${top}_isB a b)
    (givenHold_mem (atomsOf a b) record.count record.width record.given $given)

${direct ? '''
theorem ${top}_rows $operands :
    $after = ${wide('a', signed: signedA)} * ${wide('b', signed: signedB)} := by
  ${model.bvDecideTactic()}
''' : ''}
${certificate.multiples.isEmpty && !compiled ? model.kernelCheckedAudit('${top}_product') : ''}
''',
      imports: _imports,
      opens: _opens);
}

void main() {
  tearDown(() async {
    await Simulator.reset();
  });
  tearDownAll(closeLeanSession);

  test('recorded rows are the hardware, and so add up to the product',
      () async {
    final checks = LeanChecks();
    await _addTie(
        checks,
        'CompactRect_R4_6x6_S',
        _ProductRows(6, 6, 4, CompactRectSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true));
    await _addTie(
        checks,
        'StopBits_R2_4x7_S',
        _ProductRows(4, 7, 2, StopBitsSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true));
    await _addTie(
        checks,
        'Compact_R4_5x6_U',
        _ProductRows(5, 6, 4, CompactSignExtension.new,
            signedMultiplicand: false, signedMultiplier: false));
    await checks.run();
  });

  test('rows that select multiples made with an adder add up to the product',
      () async {
    final checks = LeanChecks();
    await _addTie(
        checks,
        'Brute_R8_6x6_US',
        _ProductRows(6, 6, 8, BruteSignExtension.new,
            signedMultiplicand: false, signedMultiplier: true));
    await checks.run();
  });

  test('rows in radix 16 add up to the product', () async {
    final checks = LeanChecks();
    await _addTie(
        checks,
        'CompactRect_R16_5x6_S',
        _ProductRows(5, 6, 16, CompactRectSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true),
        compiled: true);
    await checks.run();
  });

  test('partial-product and compression certificates compose on hardware',
      () async {
    final hardware = _ComposedProductRows();
    await hardware.build();
    final partial = hardware.partialCertificate;
    final compression = hardware.compressionCertificate;
    expect(partial.failure, isNull);
    expect(compression.failure, isNull);

    final model = LeanModel(hardware,
        synthesizer: LeanSynthesizer(library: 'RohdHcl'),
        name: 'ComposedProductTie_R4_4x4');
    final top = model.topName;
    const operands = '(a : BitVec 4) (b : BitVec 4)';
    final inputs = [
      for (final (row, rowWidth) in hardware.rowWidths.indexed)
        for (var bit = 0; bit < rowWidth; bit++)
          '($top a b).row_$row.getLsbD $bit'
    ].join(', ');
    final values = [
      'fun index =>',
      'if index < 4 then a.getLsbD index else',
      'if index < 8 then b.getLsbD (index - 4) else',
      'false'
    ].join('\n    ');
    var recorded = 0;
    final tracedRows = [
      for (final (row, rowWidth) in hardware.rowWidths.indexed)
        for (var bit = 0; bit < rowWidth; bit++)
          if (hardware.rowShifts[row] + bit < partial.width)
            '''
($top a b).row_$row.getLsbD $bit =
    BitExpr.eval (atomsOf a b) ${partial.leanBit('record', recorded++)}'''
    ].join(' ∧\n    ');
    String leanRow(List<int?> row) {
      final wires = row.map((wire) => wire == null ? 'none' : 'some $wire');
      return '[${wires.join(', ')}]';
    }

    final first = leanRow(compression.rows[0]);
    final second = leanRow(compression.rows[1]);
    final everyGate = RegExp(r'^def (record\.e\d+) ', multiLine: true)
        .allMatches(partial.toLean('record'))
        .map((match) => match.group(1)!);
    final traceTree = [
      for (final (row, wires) in compression.rows.indexed)
        for (final (bit, wire) in wires.indexed)
          '''
($top a b).add$row.getLsbD $bit =
    ${wire == null ? 'false' : '(compressed (inputs a b) tree.steps).getD $wire false'}'''
    ].join(' ∧\n    ');
    final treeTraceSpecs = [
      'inputs',
      'tree',
      'compressed',
      'Compress.values',
      'sumBit',
      'carryBit',
      'List.map',
      'List.getD_cons_zero',
      'List.getD_cons_succ',
      'List.getElem_cons_zero',
      'List.getElem_cons_succ',
      'List.cons_append',
      'List.nil_append',
    ];

    final checks = LeanChecks()
      ..add(
          model,
          '''
${model.sampledGuards(random: 8, maxCorners: 16)}
${partial.toLean('record')}
${compression.toLean('tree')}
theorem partialCertified : record.certified = true := by decide +kernel
theorem treeCertified : tree.certified = true := by decide +kernel

def atomsOf $operands : Nat → Bool :=
    $values

def inputs $operands : List Bool := [$inputs]

theorem tracedRows $operands :
    $tracedRows := by
  ${model.bvDecideTactic(specifications: [
                ...everyGate,
                'BitExpr.eval',
                'atomsOf'
              ])}

theorem isA $operands : ∀ i, i < 4 → atomsOf a b i = a.getLsbD i := by
  intro i below
  simp [atomsOf, below]

theorem isB $operands : ∀ i, i < 4 → atomsOf a b (4 + i) = b.getLsbD i := by
  intro i below
  simp only [atomsOf]
  rw [if_neg (by omega), if_pos (by omega)]
  simp

theorem inputIsRecord $operands :
    ((weighted (inputs a b) (inputWires 0 tree.columns) : Nat) : Int) %
        2 ^ record.width =
      weightedBits (atomsOf a b) record.bits % 2 ^ record.width := by
  have traced := tracedRows a b
  simp_all [inputs, weighted, inputWires, weightedBits, atomsOf, record, tree,
    Bool.toNat, Bool.toInt]
  push_cast
  have castIf (condition : Prop) [Decidable condition] :
      ((if condition then 1 else 0 : Nat) : Int) =
        (if condition then 1 else 0 : Int) := by
    by_cases present : condition <;> simp [present]
  simp only [castIf]

theorem outputTraced $operands :
    $traceTree := by
  ${model.bvDecideTactic(specifications: treeTraceSpecs)}

theorem composed $operands :
    ((outputRowValue (compressed (inputs a b) tree.steps) 0 $first +
      outputRowValue (compressed (inputs a b) tree.steps) 0 $second : Nat) : Int) %
        2 ^ record.width =
      (readAs true a * readAs true b) % 2 ^ record.width :=
    tree.output_adds_BitSumProduct treeCertified (inputs a b)
      (by simp [inputs, tree])
    record partialCertified true true a b rfl (by decide) (atomsOf a b)
      (isA a b) (isB a b) (by
      intro pair present
      simp [record] at present)
      (by rfl) (inputIsRecord a b) $first $second (by rfl)
''',
          imports: _imports,
          opens: _opens);
    await checks.run();
  });

  test('rows of 16 by 16 bits add up to the product', () async {
    final checks = LeanChecks();
    await _addTie(
        checks,
        'CompactRect_R4_16x16_S',
        _ProductRows(16, 16, 4, CompactRectSignExtension.new,
            signedMultiplicand: true, signedMultiplier: true),
        compiled: true,
        direct: false);
    await checks.run();
  });

  test('rows whose signedness a signal selects add up to the product',
      () async {
    final rows = _SelectedRows(5, 6, 4, CompactRectSignExtension.new);
    await rows.build();
    final certificate = rows.certificate;
    expect(certificate.failure, isNull);
    expect(certificate.given, isEmpty);
    final model = LeanModel(rows,
        synthesizer: LeanSynthesizer(library: 'RohdHcl'),
        name: 'PartialProductTie_Selected_R4_5x6');
    final top = model.topName;
    const operands = '(a : BitVec 5) (b : BitVec 6) (sa sb : BitVec 1)';
    const width = 11;

    var recorded = 0;
    String isRecorded(int row, int position) =>
        '($top a b sa sb).row_$row.getLsbD $position = '
        'BitExpr.eval (atomsOf a b sa sb) '
        '${certificate.leanBit('record', recorded++)}';
    final traced = [
      for (final (row, rowWidth) in rows.rowWidths.indexed)
        for (var position = 0; position < rowWidth; position++)
          if (rows.rowShifts[row] + position < width) isRecorded(row, position)
    ].join(' ∧\n    ');
    final everyGate = RegExp(r'^def (record\.e\d+) ', multiLine: true)
        .allMatches(certificate.toLean('record'))
        .map((match) => match.group(1)!);
    final after = [
      for (final (row, shift) in rows.rowShifts.indexed)
        '(BitVec.setWidth $width ($top a b sa sb).row_$row) <<< $shift'
    ].join(' + ');
    String wide(String operand, String signed) =>
        '(if $signed = 1#1 then BitVec.signExtend $width $operand '
        'else BitVec.setWidth $width $operand)';

    final checks = LeanChecks()
      ..add(
          model,
          '''
${model.sampledGuards(random: 16, maxCorners: 32)}
${certificate.toLean('record')}
theorem certified : record.certified = true := by decide +kernel

def atomsOf $operands : Nat → Bool :=
  fun index =>
    if index < 5 then a.getLsbD index else
    if index < 11 then b.getLsbD (index - 5) else
    if index = 11 then sa.getLsbD 0 else
    if index = 12 then sb.getLsbD 0 else false

theorem ${top}_traced $operands :
    $traced := by
  ${model.bvDecideTactic(specifications: [
                ...everyGate,
                'BitExpr.eval',
                'atomsOf'
              ])}

theorem ${top}_adds_up (values : Nat → Bool) :
    weightedBits values record.bits % 2 ^ record.width =
      BitPoly.eval values record.count record.total % 2 ^ record.width :=
  record.adds_up certified values

theorem ${top}_rows $operands :
    $after = ${wide('a', 'sa')} * ${wide('b', 'sb')} := by
  ${model.bvDecideTactic()}

${model.kernelCheckedAudit('${top}_adds_up')}
''',
          imports: _imports,
          opens: _opens);
    await checks.run();
  });

  test('Lean refuses rows that the Dart check refuses', () async {
    final rows = _ProductRows(6, 6, 4, NoneSignExtension.new,
        signedMultiplicand: false, signedMultiplier: true);
    await rows.build();
    expect(rows.certificate.addsUp, isFalse);
    await expectLeanProofs(
        LeanModel(rows,
            synthesizer: LeanSynthesizer(library: 'RohdHcl'),
            name: 'PartialProductWrong_None'),
        '''
${rows.certificate.toLean('record')}
theorem refused : record.certified = false := by decide +kernel
''',
        imports: _imports,
        opens: _opens);
  });

  test('the theorems of every width rest on the kernel alone', () async {
    final rows = _ProductRows(4, 4, 4, BruteSignExtension.new,
        signedMultiplicand: false, signedMultiplier: false);
    await rows.build();
    await expectLeanProofs(
        LeanModel(rows,
            synthesizer: LeanSynthesizer(library: 'RohdHcl'),
            name: 'ProductRowsAudit'),
        '''
#kernel_checked BitSumRecord.adds_up_given
#kernel_checked BitSumRecord.rows_are_product
#kernel_checked CompressionRecord.output_adds_BitSumProduct
#kernel_checked BitPoly.dvd_eval_multipleOf
#kernel_checked widenAs_multiple
#kernel_checked timesThree
#kernel_checked timesFive
#kernel_checked timesSix
#kernel_checked timesSeven
''',
        imports: _imports,
        opens: _opens);
  });
}
