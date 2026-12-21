// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_adder_parameter_space_test.dart
// Proves the plain adders at every width and binds instances to those
// proofs.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'adder_parameter_spaces.dart';

PlainAdderConfiguration _adder(String architecture, int width,
        {bool carryIn = true}) =>
    (architecture: architecture, width: width, carryIn: carryIn);

/// Certifies each of [configurations], whose bindings are `LeanChecks`,
/// expecting all to be covered. Gives the certificates, or null where
/// Lean was needed and is missing.
Future<List<ParameterCertificate>?> _certified(
    Iterable<PlainAdderConfiguration> configurations) async {
  final certificates = <ParameterCertificate>[];
  for (final configuration in configurations) {
    final certificate = await plainAdderSpace.certify(configuration);
    if (certificate == null) {
      return null;
    }
    expect(certificate.covered, isTrue,
        reason: '$configuration: ${certificate.gap}');
    certificates.add(certificate);
    await Simulator.reset();
  }
  return certificates;
}

/// A ripple-carry adder that does not pass the carry out of bit 1 on.
class _BrokenChain extends Adder {
  _BrokenChain(super.a, super.b, {super.carryIn})
      : super(definitionName: 'BrokenChain_W${a.width}') {
    var carry = carryIn ?? Const(0);
    final bits = <Logic>[];
    for (var i = 0; i < a.width; i++) {
      final cell = FullAdder(a[i], b[i], carryIn: i == 2 ? Const(0) : carry);
      carry = cell.sum[1];
      bits.add(cell.sum[0]);
    }
    sum <= [...bits, carry].rconcat();
  }
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  group('every architecture is bound to the theorems of every width', () {
    for (final architecture in plainAdderArchitectures) {
      test(architecture, () async {
        await _certified([
          for (final width in [1, 2, 3, 5, 8, 13, 16, 33])
            for (final carryIn in [false, true])
              _adder(architecture, width, carryIn: carryIn),
        ]);
      });
    }
  });

  test('64-bit adders are bound without a search', () async {
    await _certified([
      for (final architecture in plainAdderArchitectures)
        _adder(architecture, 64),
    ]);
  });

  test('a binding that has been checked is not checked again', () async {
    final first = await _certified([_adder('BrentKung', 12)]);
    if (first == null) {
      return;
    }
    final again = await _certified([_adder('BrentKung', 12)]);
    expect(again!.single.reused, isTrue);
  });

  group('an adder that is not of the family is not bound', () {
    test('a prefix adder whose network takes its operands in the wrong order',
        () async {
      final wrong = await plainAdderBinding(_adder('PrefixRipple', 6),
          network: (inputs, operation) => Ripple<GeneratePropagate>(
              inputs, (left, right) => operation(right, left)));
      await wrong.expectRejected('certified');
    });

    test('a prefix adder is not bound to the record of another network',
        () async {
      final wrong = await plainAdderBinding(_adder('KoggeStone', 6),
          recordOf: BrentKung.new);
      await wrong.expectRejected('_refines');
    });

    test('a chain of cells that drops a carry', () async {
      final wrong = await plainAdderBinding(_adder('RippleCarry', 6),
          chain: _BrokenChain.new);
      await wrong.expectRejected('_refines');
    });
  });

  test('a network of more bindings than a generated file allows is bound',
      () async {
    // The network of a Kogge-Stone adder is one definition, which at 180
    // bits has more `let` bindings than Lean elaborates at the recursion
    // depth of a generated file. The translator deepens it for that
    // definition.
    await _certified([_adder('KoggeStone', 192)]);
  });

  test('every configuration is in one region', () {
    for (final architecture in plainAdderArchitectures) {
      for (final width in [1, 2, 7, 64, 1000]) {
        for (final carryIn in [false, true]) {
          final region = plainAdderSpace
              .regionOf(_adder(architecture, width, carryIn: carryIn));
          expect(region, isNotNull);
          expect(region!.isProved, isTrue);
        }
      }
    }
    // Only the native adder can be built with operands of no bits.
    expect(plainAdderSpace.regionOf(_adder('Native', 0))!.isProved, isFalse);
    expect(plainAdderSpace.regionOf(_adder('RippleCarry', 0)), isNull);
  });
}
