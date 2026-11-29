// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// adder_matrix.dart
// Reports how each cell of a matrix of plain adders is checked completely.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:convert';
import 'dart:io';

import 'package:rohd/lean.dart';

import '../../test/formal/hcl/lean_hcl_test_helpers.dart';

/// The longest that enumerating a cell may be expected to take for it to be
/// enumerated.
const _budget = Duration(seconds: 20);

/// The longest that the method chosen for a cell is left to run.
const _limit = Duration(minutes: 1);

const _usage = 'Usage: dart run tool/validation/adder_matrix.dart '
    '[--widths=FIRST-LAST] [--calibrate]';

/// Whether both methods are run on [cell] with `--calibrate`.
bool _calibrated(PlainAdderCase cell) =>
    cell.width == 4 &&
    cell.carryIn &&
    (cell.architecture == 'Native' || cell.architecture == 'BrentKung');

/// Checks every known input of each adder of a matrix by enumeration or by
/// proof, whichever is expected to cost less, and writes what was chosen
/// and what it cost as JSON Lines.
///
/// The matrix is that of the arithmetic proofs, or with `--widths` every
/// architecture with and without a carry in at each width from FIRST to
/// LAST. With `--calibrate` the method not chosen is also run on two small
/// cells. The exit status is 1 if an adder is wrong and 2 if a cell could
/// not be checked completely.
Future<void> main(List<String> args) async {
  var calibrate = false;
  var cells = plainAdderMatrix.toList();
  for (final arg in args) {
    final widths = RegExp(r'^--widths=(\d+)-(\d+)$').firstMatch(arg);
    if (arg == '--calibrate') {
      calibrate = true;
    } else if (widths != null) {
      cells = [
        for (var width = int.parse(widths.group(1)!);
            width <= int.parse(widths.group(2)!);
            width++)
          for (final tag in plainAdderGenerators.keys)
            for (final carryIn in [false, true])
              (architecture: tag, width: width, carryIn: carryIn)
      ];
    } else {
      throw ArgumentError(_usage);
    }
  }
  stdout.writeln(jsonEncode({
    'kind': 'scope',
    'property': 'Full-width unsigned sum with optional carry, '
        'for every known-bit input of each concrete DUT.',
    'excluded': 'X/Z, timing, other parameters, and backend equivalence.',
    'leanAvailable': findLake() != null,
    'budgetUs': _budget.inMicroseconds,
    'limitUs': _limit.inMicroseconds,
  }));
  final watch = Stopwatch()..start();
  try {
    final outcomes = await checkCompletely(
        [for (final cell in cells) PlainAdderCheck(cell).obligation],
        // Given, though it is the default, so that the report states it.
        // ignore: avoid_redundant_argument_values
        budget: _budget,
        limit: _limit);
    for (final (index, outcome) in outcomes.indexed) {
      final cell = cells[index];
      stdout.writeln(jsonEncode({
        'kind': 'obligation',
        'architecture': cell.architecture,
        'width': cell.width,
        'carryIn': cell.carryIn,
        'assignments': outcome.cases.toString(),
        'method': outcome.method?.name,
        'reason': outcome.reason,
        'status': switch (outcome.passed) {
          true => 'passed',
          false => 'failed',
          null => 'pending',
        },
        'estimatedExhaustiveUs': outcome.exhaustiveEstimate.toString(),
        'estimatedProofUs': outcome.proofEstimate?.inMicroseconds,
        'methodUs': outcome.time.inMicroseconds,
        'reusedProof': outcome.reused,
        if (outcome.output.isNotEmpty) 'detail': outcome.output,
      }));
      if (calibrate && _calibrated(cell)) {
        // The other method, made to run whatever it is expected to cost.
        final other = PlainAdderCheck(cell);
        final proved = outcome.method == ValidationMethod.proof;
        final alternative = (await checkCompletely([
          if (proved)
            CompleteObligation(outcome.name,
                cases: other.cases, check: other.check)
          else
            CompleteObligation(outcome.name,
                proof: other.obligation.proof, requiresTheorem: true)
        ], limit: _limit))
            .single;
        final exhaustive = proved ? alternative : outcome;
        final proof = proved ? outcome : alternative;
        stdout.writeln(jsonEncode({
          'kind': 'calibration',
          'architecture': cell.architecture,
          'width': cell.width,
          'carryIn': cell.carryIn,
          'exhaustiveUs': exhaustive.time.inMicroseconds,
          'proofUs': proof.time.inMicroseconds,
          'proofReused': proof.reused,
          'complete': (exhaustive.passed ?? false) && (proof.passed ?? false),
          'preferred': (exhaustive.time <= proof.time
                  ? ValidationMethod.exhaustive
                  : ValidationMethod.proof)
              .name,
        }));
      }
    }
    int count(bool Function(CompleteOutcome outcome) test) =>
        outcomes.where(test).length;
    stdout.writeln(jsonEncode({
      'kind': 'summary',
      'cells': outcomes.length,
      'exhaustive': count((o) => o.method == ValidationMethod.exhaustive),
      'proof': count((o) => o.method == ValidationMethod.proof),
      'reusedProofs': count((o) => o.reused),
      'pending': count((o) => o.passed == null),
      'failed': count((o) => o.passed == false),
      'elapsedUs': watch.elapsedMicroseconds,
    }));
    if (outcomes.any((outcome) => outcome.passed == false)) {
      exitCode = 1;
    } else if (outcomes.any((outcome) => outcome.passed == null)) {
      exitCode = 2;
    }
  } finally {
    await closeLeanSession();
  }
}
