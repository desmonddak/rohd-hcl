// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_multiplier_test.dart
// Proves multipliers from their parts: the rows of partial products add up
// to the product, the compression tree keeps their sum, and the adder adds.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 30))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'booth_rows_proof.dart';
import 'lean_hcl_test_helpers.dart';

const _imports = ['RohdHcl.Spec.Booth'];
const _opens = ['RohdHcl.Spec'];

/// The most seconds a SAT search for one part may take.
const _satSeconds = 120;

StaticOrRuntimeParameter _static({required bool value}) =>
    StaticOrRuntimeParameter.staticValue(value: value);

/// The tactic that unfolds [model] and the definitions it is given, and
/// decides what is left.
String Function(List<String> unfold) _decide(LeanModel model) =>
    (unfold) => model.bvDecideTactic(specifications: unfold).replaceAll(
        ' bv_decide', ' bv_decide (config := { timeout := $_satSeconds })');

/// The partial products of [a] and [b] in [radix], extended by [scheme].
PartialProduct _matrix(Logic a, Logic b,
    {required int radix,
    required bool signed,
    SignExtension scheme = SignExtension.compactRect}) {
  final matrix = PartialProduct(a, b, RadixEncoder(radix),
      signedMultiplicand: _static(value: signed),
      signedMultiplier: _static(value: signed));
  return matrix
    ..generateOutputs(
        beforeGenerateOutputs: (array) =>
            currySignExtensionFunction(scheme)(array).signExtend());
}

/// Adds to [checks] that the rows of the partial products of operands of
/// [multiplicand] and [multiplier] bits add up to their product.
Future<void> _addRows(LeanChecks checks, int multiplicand, int multiplier,
    {required int radix,
    required bool signed,
    SignExtension scheme = SignExtension.compactRect}) async {
  final a = leanInput('a', multiplicand);
  final b = leanInput('b', multiplier);
  final matrix = _matrix(a, b, radix: radix, signed: signed, scheme: scheme);
  await matrix.build();
  final proof = BoothRowsProof.of(matrix, a, b, radix: radix, signed: signed);
  final model = LeanModel(matrix,
      synthesizer: LeanSynthesizer(library: 'RohdHcl'),
      name: 'Rows_${scheme.name}_R${radix}_${multiplicand}x${multiplier}_'
          '${signed ? 'S' : 'U'}');
  checks.add(
      model,
      '''
${model.sampledGuards(random: 16, maxCorners: 32)}
${proof.toLean(model.topName, _decide(model))}
''',
      imports: _imports,
      opens: _opens);
}

/// Adds to [checks] that a [CompressionTreeMultiplier] of [width] bits
/// computes the product of its operands.
///
/// The rows of its partial products are proved to add up to the product,
/// and the product then follows from what its tree does to rows: the tree
/// and the rows are not unfolded together. With [proveTree] Lean proves
/// that of the tree as well, which it can for a small one. Otherwise the
/// product is proved of any tree that keeps the sum of its rows, and the
/// tree's [CompressionCertificate] is checked here to say that this one
/// does.
Future<void> _addMultiplier(LeanChecks checks, int width,
    {required bool signed, required bool proveTree, int radix = 4}) async {
  final a = leanInput('a', width);
  final b = leanInput('b', width);
  final multiplier = CompressionTreeMultiplier(a, b,
      radix: radix,
      signedMultiplicand: _static(value: signed),
      signedMultiplier: _static(value: signed));
  await multiplier.build();
  final matrix = multiplier.subModules.whereType<PartialProduct>().single;
  final tree = multiplier.subModules.whereType<ColumnCompressor>().single;
  expect(CompressionCertificate.of(tree).failure, isNull);

  // The parts are found on the same matrix by itself, which simulates
  // much faster than the multiplier. They are only a plan: Lean proves
  // them of the matrix inside the multiplier.
  final planA = Logic(width: width);
  final planB = Logic(width: width);
  final alone = _matrix(planA, planB, radix: radix, signed: signed);
  await alone.build();
  final proof =
      BoothRowsProof.of(alone, planA, planB, radix: radix, signed: signed);
  expect(proof.rowShifts, matrix.rowShift);
  expect(proof.rowWidths, [for (final row in matrix.rows) row.width]);

  final model = LeanModel(multiplier,
      synthesizer: LeanSynthesizer(library: 'RohdHcl'),
      name: 'Multiplier_R${radix}_${width}_${signed ? 'S' : 'U'}');
  String named(String kind) => model.definitions
      .map((definition) => definition.name)
      .singleWhere((name) => name.startsWith('${kind}_'));
  final treeName = named('ColumnCompressor');
  final top = model.topName;
  final operands = '(a : BitVec $width) (b : BitVec $width)';

  checks.add(
      model,
      '''
${model.sampledGuards(random: proveTree ? 16 : 4, maxCorners: proveTree ? 32 : 8)}
${proof.toLean(named('PartialProduct'), _decide(model))}
${proof.productOfTree(multiplier: top, matrix: named('PartialProduct'), tree: treeName, treeWidth: tree.add0.width, adder: named('NativeAdder'))}
${!proveTree ? '' : '''
theorem tree_adds_up ${proof.rowBinders} :
    ${proof.treeLaw(treeName, tree.add0.width)} := by
  ${_decide(model)([])}

theorem ${top}_correct $operands : ($top a b).product = wideA a * wideB b :=
  product_of_tree tree_adds_up a b
'''}
''',
      imports: _imports,
      opens: _opens);
}

void main() {
  tearDown(() async {
    await Simulator.reset();
  });
  tearDownAll(closeLeanSession);

  test('rows of partial products add up to the product', () async {
    final checks = LeanChecks();
    for (final signed in [false, true]) {
      await _addRows(checks, 8, 8, radix: 4, signed: signed);
      await _addRows(checks, 8, 8, radix: 2, signed: signed);
    }
    await _addRows(checks, 12, 12, radix: 8, signed: false);
    await _addRows(checks, 8, 8, radix: 16, signed: true);
    // A multiplier wider than the multiplicand, and the other way.
    await _addRows(checks, 9, 14, radix: 4, signed: true);
    await _addRows(checks, 14, 9, radix: 4, signed: false);
    await _addRows(checks, 16, 16, radix: 4, signed: true);
    await _addRows(checks, 12, 20,
        radix: 4, signed: true, scheme: SignExtension.brute);
    await _addRows(checks, 16, 16,
        radix: 4, signed: true, scheme: SignExtension.stopBits);
    await checks.run();
  });

  test('a multiplier computes the product, by its rows, tree and adder',
      () async {
    final checks = LeanChecks();
    await _addMultiplier(checks, 6, signed: true, proveTree: true);
    await _addMultiplier(checks, 8, signed: false, proveTree: true);
    await _addMultiplier(checks, 12, signed: true, proveTree: true);
    await checks.run();
  });

  test('a wide multiplier computes the product if its tree keeps the sum',
      () async {
    final checks = LeanChecks();
    await _addMultiplier(checks, 16, signed: false, proveTree: false);
    await _addMultiplier(checks, 32, signed: true, proveTree: false);
    await checks.run();
  });

  // `CompactSignExtension` is for operands of one width. With a signed
  // multiplier wider than the multiplicand its rows add up to something
  // else.
  test('rows that do not add up to the product are refused', () async {
    final a = leanInput('a', 4);
    final b = leanInput('b', 7);
    final matrix =
        _matrix(a, b, radix: 4, signed: true, scheme: SignExtension.compact);
    await matrix.build();
    expect(() => BoothRowsProof.of(matrix, a, b, radix: 4, signed: true),
        throwsA(isA<RohdHclException>()));

    final square = _matrix(a, leanInput('b', 4),
        radix: 4, signed: true, scheme: SignExtension.compact);
    await square.build();
    final rows = BoothRowsProof.of(square, a, square.input('multiplier'),
        radix: 4, signed: true);
    expect(rows.digits, 2);

    final model = LeanModel(matrix,
        synthesizer: LeanSynthesizer(library: 'RohdHcl'),
        name: 'Rows_compact_R4_4x7_S');
    final total = [
      for (final (row, shift) in matrix.rowShift.indexed)
        'BitVec.setWidth 11 (${model.topName} a b).row_$row <<< $shift'
    ].join(' + ');
    final checks = LeanChecks()
      ..add(
          model,
          '''
theorem rows_add_up (a : BitVec 4) (b : BitVec 7) :
    $total = BitVec.signExtend 11 a * BitVec.signExtend 11 b := by
  ${model.bvDecideTactic()}
''',
          imports: _imports,
          opens: _opens);
    await checks.expectRejected('counterexample');
  });

  test('the theorem of every radix and width rests on the kernel alone',
      () async {
    final matrix =
        _matrix(leanInput('a', 4), leanInput('b', 4), radix: 4, signed: false);
    await matrix.build();
    await expectLeanProofs(
        LeanModel(matrix,
            synthesizer: LeanSynthesizer(library: 'RohdHcl'),
            name: 'BoothTheoremAudit'),
        '#kernel_checked boothRows_eq_mul\n',
        imports: _imports,
        opens: _opens);
  });
}
