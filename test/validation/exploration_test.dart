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
@Timeout(Duration(minutes: 15))
library;

import 'dart:io';
import 'dart:isolate';

import 'package:rohd/exploration.dart';
import 'package:rohd/lean.dart';
import 'package:test/test.dart';

import '../../tool/validation/explore.dart';

void main() {
  // What the generator writes is for the ModuleSignature of the ROHD in
  // use, and a key of a test holds what that ROHD's libraries read, so the
  // copies kept here have to be that ROHD's.
  for (final tool in const [
    'tool/exploration/generate_builders.dart',
    'tool/validation/affected_tests.dart',
  ]) {
    test("$tool is the same as ROHD's", () {
      final rohd = Isolate.resolvePackageUriSync(Uri.parse('package:rohd/'));
      final theirs = File.fromUri(rohd!.resolve('../$tool'));
      if (!theirs.existsSync()) {
        markTestSkipped('The rohd package in use does not carry its tools.');
        return;
      }
      expect(File(tool).readAsStringSync(), theirs.readAsStringSync(),
          reason: 'Copy ${theirs.path} to $tool.');
    });
  }

  // The signatures are generated from the source and compiled with a
  // program of their own, so the exploration runs as it does from the
  // command line, in a process that this starts.
  test('classes are built, divided into regions and checked', () async {
    final out = Directory.systemTemp.createTempSync('rohd_hcl_exploration_');
    addTearDown(() => out.deleteSync(recursive: true));
    final reports = await explore([
      '--out',
      out.path,
      '--reuse-discovery',
      '--reuse-stimulus',
      '--jobs',
      '1',
      '--budget',
      '6',
      if (findLake() == null) '--no-lean',
      'RippleCarryAdder',
      'BrentKung',
      'CsrTop',
      'ReductionTree',
    ]);
    final byName = {for (final report in reports) report.name: report};
    expect(byName.keys,
        ['BrentKung', 'CsrTop', 'ReductionTree', 'RippleCarryAdder']);
    expect(File('${out.path}/README.md').existsSync(), isTrue);
    expect(File('${out.path}/RippleCarryAdder.md').existsSync(), isTrue);

    // Built from the signature. Operands of different widths are refused,
    // and a refusal is told from an error.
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

    // Its operator is a function from two signals to one, for which an
    // operator is made up and is one of its knobs.
    final prefix = byName['BrentKung']!;
    expect(prefix.fromSignature, isTrue);
    expect(prefix.knobs['op']!.kind, 'choice');
    expect(prefix.knobs['op']!.accepted, containsAll(['and', 'or', 'xor']));

    // Its registers are described too deeply to make up, so its
    // configurator stands in.
    final csr = byName['CsrTop']!;
    expect(csr.fromSignature, isFalse);
    expect(csr.how, 'from the example configurator "CSR Example"');
    expect(csr.obstacle, startsWith('arguments nested too deeply'));
    expect(csr.outcomes[CheckOutcome.agrees], greaterThan(0));
    expect(csr.outcomes.keys, isNot(contains(CheckOutcome.disagrees)));

    // Its operation is a function of a list, which cannot be made up, and
    // nothing builds one by default.
    final tree = byName['ReductionTree']!;
    expect(tree.fromSignature, isFalse);
    expect(tree.obstacle, 'a function is needed at operation');

    final replay = await explore([
      '--out',
      out.path,
      '--jobs',
      '1',
      '--reuse-discovery',
      '--budget',
      '0',
      '--no-lean',
      'RippleCarryAdder',
      'Serializer',
      'TypedStaticPermutation',
    ]);
    final replayByName = {for (final report in replay) report.name: report};
    final cached = replayByName['RippleCarryAdder']!;
    expect(cached.reusedDiscovery, isTrue);
    expect(cached.regions.map((r) => r.toJson()),
        adder.regions.map((r) => r.toJson()));
    expect(cached.outcomes.keys, [CheckOutcome.pending]);
    // The generator can now supply the packed codec and find a legal
    // one-element permutation, without a configurator.
    for (final name in ['Serializer', 'TypedStaticPermutation']) {
      expect(replayByName[name]!.fromSignature, isTrue, reason: name);
    }
  });
}
