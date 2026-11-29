// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_compression_products_test.dart
// Proves the compression-tree delay matrix using the shared adder law.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 5))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/utilities/simcompare.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import '../../arithmetic/sampled_operands.dart';
import 'lean_hcl_test_helpers.dart';

const _labels = [
  'default_c32',
  'custom_c32',
  'custom_b_c32',
  'default_c42',
  'custom_c42',
  'custom_b_c42',
];

class _ConfiguredCompressionProducts extends Module {
  final Map<Module, CompressionTreeDelayConfig> configured = {};

  _ConfiguredCompressionProducts(CompressionTreeDelayConfig delays) {
    final a = addInput('a', Logic(width: 4), width: 4);
    final b = addInput('b', Logic(width: 4), width: 4);
    final c = addInput('c', Logic(width: 9), width: 9);
    for (final use42 in [false, true]) {
      for (final (kind, config) in [
        ('default', null),
        ('custom', delays),
        (
          'custom_b',
          CompressionTreeDelayConfig(
            compressor3: CompressorDelayTable(sum: [5, 2, 1], carry: [1, 3, 4]),
          )
        ),
      ]) {
        final label = '${kind}_${use42 ? "c42" : "c32"}';
        final multiplier = CompressionTreeMultiplier(a, b,
            radix: 2, use42Compressors: use42, delayConfig: config);
        final mac = CompressionTreeMultiplyAccumulate(a, b, c,
            radix: 2, use42Compressors: use42, delayConfig: config);
        final dot = CompressionTreeDotProduct([a, b], [b, a],
            productRadix: 2, use42Compressors: use42, delayConfig: config);
        if (config != null) {
          for (final module in [multiplier, mac, dot]) {
            configured[module] = config;
          }
        }
        addOutput('${label}_product', width: 8) <= multiplier.product;
        addOutput('${label}_mac', width: 9) <= mac.accumulate;
        addOutput('${label}_dot', width: dot.product.width) <= dot.product;
      }
    }
  }
}

Future<void> _proveProducts(_ConfiguredCompressionProducts dut) async {
  final hardware = LeanModel(dut,
      synthesizer: LeanSynthesizer(library: 'RohdHcl', plainLocals: true),
      name: 'CompressionProductsHardware');
  final model = await hardware.abstracted([Adder.leanContract],
      name: 'CompressionProducts', recursive: true);
  final sites =
      dut.subModules.expand((parent) => parent.subModules.whereType<Adder>());
  final childDefinitions = sites.map(hardware.definitionNameOf).toSet();
  expect(sites, hasLength(_labels.length * 3));
  expect(
      model.opened
          .map((opening) => hardware.definitionNameOf(opening.module))
          .toSet(),
      childDefinitions);
  expect(childDefinitions.length, lessThan(sites.length),
      reason: 'Identical child definitions share their adder proof.');

  final top = model.topName;
  final result = '($top a b c)';
  String dotClaim(String label) {
    final port = '${label}_dot';
    final width = dut.output(port).width;
    return '$result.$port = 2#$width * (a.setWidth $width * b.setWidth $width)';
  }

  final claims = [
    for (final label in _labels) ...[
      '$result.${label}_product = a.setWidth 8 * b.setWidth 8',
      '$result.${label}_mac = a.setWidth 9 * b.setWidth 9 + c',
      dotClaim(label),
    ],
  ];
  // Expose the wrapper's projections once, then solve each output separately.
  await (LeanChecks()
        ..add(model, '''
theorem ${top}_correct (a b : BitVec 4) (c : BitVec 9) :
    ${claims.join(' ∧\n    ')} := by
  simp only [$top]
  refine ⟨${List.filled(claims.length, '?_').join(', ')}⟩
  all_goals ${model.bvDecideTactic()}
''')
        ..addContractChecks(model))
      .run();
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  test('custom and default delay trees coexist and preserve arithmetic in RTL',
      () async {
    final config = CompressionTreeDelayConfig(
      compressor3: CompressorDelayTable(sum: [1, 4, 2], carry: [3, 1, 5]),
    );
    final dut = _ConfiguredCompressionProducts(config);
    await dut.build();
    for (final entry in dut.configured.entries) {
      expect(
          entry.key.subModules.whereType<ColumnCompressor>().single.delayConfig,
          same(entry.value));
    }
    final vectors = <Vector>[];
    for (var a = 0; a < 16; a++) {
      for (var b = 0; b < 16; b++) {
        final c = (a * 17 + b * 3) & 511;
        vectors.add(Vector({
          'a': a,
          'b': b,
          'c': c,
        }, {
          for (final label in _labels) ...{
            '${label}_product': a * b,
            '${label}_mac': (a * b + c) & 511,
            '${label}_dot': 2 * a * b,
          },
        }));
      }
    }
    await runProofOrSimulation(
      prove: () async {
        await _proveProducts(dut);
        final operands = sampledOperands(4);
        await SimCompare.checkFunctionalVector(dut, [
          for (final a in operands)
            for (final b in operands) vectors[a * 16 + b],
        ]);
      },
      simulate: () => SimCompare.checkFunctionalVector(dut, vectors),
    );
    SimCompare.checkIverilogVector(dut, vectors);
  });
}
