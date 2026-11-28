// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// exploration_test.dart
// Tests that ROHD-HCL's classes of module can be explored with nothing but
// the classes, on a few of them. `tool/validation/explore.dart` explores
// them all.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@TestOn('vm')
@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/exploration.dart';
import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:test/test.dart';

import '../../tool/validation/explore.dart';

void main() {
  tearDown(Simulator.reset);

  test("the classes of module are found, without the configurators' own", () {
    final names = hclSignatures().map((signature) => signature.name).toSet();
    expect(names.length, greaterThan(150));
    expect(names,
        containsAll(['RippleCarryAdder', 'Fifo', 'CsrTop', 'BrentKung']));
    expect(
        hclSignatures().where((signature) =>
            signature.library.path.contains('/component_config/')),
        isEmpty);
  });

  test('classes are built, divided into regions and checked', () async {
    final signatures = [
      for (final signature in hclSignatures())
        if (const {'RippleCarryAdder', 'CsrTop', 'BrentKung'}
            .contains(signature.name))
          signature
    ];
    final reports = await hclExplorer(
            lean: findLake() != null, budget: const Duration(seconds: 6))
        .explore(signatures, examples: hclExamples());
    final byName = {for (final report in reports) report.name: report};

    // Built from the signature. Operands of different widths are rejected
    // with the package's own exception, and that is what is counted.
    final adder = byName['RippleCarryAdder']!;
    expect(adder.fromSignature, isTrue);
    expect(adder.knobs.keys, containsAll(['a.width', 'b.width', 'carryIn?']));
    expect(adder.rejected, greaterThan(0));
    expect(adder.failed, 0);
    expect(adder.regions, isNotEmpty);
    expect(adder.regions.any((region) => region.linear > 0), isTrue);
    expect(adder.outcomes.keys,
        everyElement(anyOf(CheckOutcome.agrees, CheckOutcome.pending)));
    expect(adder.outcomes[CheckOutcome.agrees], greaterThan(0));
    expect(adder.findings, isEmpty);

    // Its registers are described too deeply to make up, so its
    // configurator stands in.
    final csr = byName['CsrTop']!;
    expect(csr.fromSignature, isFalse);
    expect(csr.how, 'from the example configurator "CSR Example"');
    expect(csr.obstacle, startsWith('arguments nested too deeply'));
    expect(csr.outcomes[CheckOutcome.agrees], greaterThan(0));
    expect(csr.outcomes.keys, isNot(contains(CheckOutcome.disagrees)));

    // An operator cannot be made up, and nothing builds this by default.
    final prefix = byName['BrentKung']!;
    expect(prefix.examined, isFalse);
    expect(prefix.obstacle, 'a function is needed at op');
    expect(prefix.suggestion, startsWith('An example builder'));
  });
}
