// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// adder_matrix.dart
// Pilots cost-based selection on complete known-bit adder obligations.
//
// 2026 November 28
// Author: Desmond A. Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:convert';
import 'dart:io';
import 'dart:math';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd/src/exploration/cost_selector.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

import '../../test/formal/hcl/lean_hcl_test_helpers.dart';

const _budget = Duration(seconds: 20);
const _sampleCases = 32;

class _AdderFixture extends Module {
  final Logic a;
  final Logic b;
  final Logic? carry;
  late final Adder adder;

  _AdderFixture(PlainAdderCase cell)
      : a = leanInput('a', cell.width),
        b = leanInput('b', cell.width),
        carry = cell.carryIn ? leanInput('carryIn', 1) : null {
    adder = plainAdderGenerators[cell.architecture]!(
        addInput('a', a, width: cell.width),
        addInput('b', b, width: cell.width),
        carryIn: carry == null ? null : addInput('carryIn', carry!));
    addOutput('sum', width: cell.width + 1) <= adder.sum;
  }
}

typedef _Proof = ({LeanChecks checks, bool current, Duration prepTime});

Future<_Proof> _prepareProof(_AdderFixture fixture) async {
  final watch = Stopwatch()..start();
  final model = await LeanModel(fixture,
          synthesizer: LeanSynthesizer(library: 'RohdHcl', plainLocals: true))
      .abstracted([Adder.leanContract]);
  // The obligation is about the adder itself, not the measurement harness.
  final obligation = model.contractObligations.single;
  final checks = LeanChecks()
    ..add(obligation.model, obligation.body,
        suffix: 'Meets_${obligation.contract.name}',
        imports: obligation.contract.imports,
        opens: obligation.contract.opens);
  final current = LeanChecks.hasCurrentPass(checks.standaloneText);
  return (checks: checks, current: current, prepTime: watch.elapsed);
}

typedef _Measured = ({
  bool complete,
  Duration elapsed,
  String detail,
  bool reused,
  BigInt? vectors
});

Future<_Measured> _prove(_Proof proof, String label) async {
  if (proof.current) {
    return (
      complete: true,
      elapsed: Duration.zero,
      detail: 'Current stamped proof.',
      reused: true,
      vectors: null,
    );
  }
  final watch = Stopwatch()..start();
  final outcome = (await proof.checks.each(limit: _budget)).single;
  if (outcome.passed == false) {
    throw StateError('$label: ${outcome.output}');
  }
  return (
    complete: outcome.passed ?? false,
    elapsed: watch.elapsed,
    detail: outcome.output,
    reused: outcome.reused,
    vectors: null,
  );
}

_Measured _exhaust(BigInt cases, void Function(BigInt) checkInput) {
  final watch = Stopwatch()..start();
  var checked = BigInt.zero;
  for (; checked < cases && watch.elapsed < _budget; checked += BigInt.one) {
    checkInput(checked);
  }
  return (
    complete: checked == cases,
    elapsed: watch.elapsed,
    detail: checked == cases ? '' : 'Exhaustive check exceeded its budget.',
    reused: false,
    vectors: checked,
  );
}

Future<bool> _checkCell(PlainAdderCase cell,
    {required bool lean, required bool calibrate}) async {
  final planning = Stopwatch()..start();
  final label = '${cell.architecture}, W${cell.width}, carry=${cell.carryIn}';
  final fixture = _AdderFixture(cell);
  await fixture.build();
  final adder = fixture.adder;
  if (!Adder.leanContract.appliesTo(adder) ||
      LeanSynthesizer.isSequential(adder) ||
      adder.inOuts.isNotEmpty ||
      adder.hasCarryIn != cell.carryIn) {
    throw StateError('$label is not a plain combinational adder.');
  }

  final bits = 2 * cell.width + (cell.carryIn ? 1 : 0);
  final cases = BigInt.one << bits;
  final mask = (BigInt.one << cell.width) - BigInt.one;
  void checkInput(BigInt encoding) {
    final a = encoding & mask;
    final b = (encoding >> cell.width) & mask;
    final carry = encoding >> (2 * cell.width);
    fixture.a.put(a);
    fixture.b.put(b);
    fixture.carry?.put(carry);
    final expected = LogicValue.ofBigInt(a + b + carry, cell.width + 1);
    final actual = adder.sum.value;
    if (actual != expected) {
      throw StateError('$label: $a + $b + $carry gave $actual, '
          'expected $expected.');
    }
  }

  final random = Random(923);
  final sample = [
    BigInt.zero,
    cases - BigInt.one,
    for (var index = 2; index < _sampleCases; index++)
      random.nextLogicValue(width: bits).toBigInt(),
  ];
  final sampleWatch = Stopwatch()..start();
  sample.forEach(checkInput);
  final exhaustiveCost = estimateExhaustiveMicroseconds(
    cases: cases,
    sampleCases: sample.length,
    sampleTime: sampleWatch.elapsed,
  );
  final proof = lean ? await _prepareProof(fixture) : null;
  // An unmeasured fresh proof gets a bounded attempt, not a cheap estimate.
  final proofCost =
      proof == null ? null : (proof.current ? proof.prepTime : _budget);
  final method = selectValidationMethod(
    budget: _budget,
    exhaustiveMicroseconds: exhaustiveCost,
    proofCost: proofCost,
  );
  planning.stop();
  final measured = switch (method) {
    ValidationMethod.exhaustive => _exhaust(cases, checkInput),
    ValidationMethod.proof => await _prove(proof!, label),
    null => null,
  };
  final complete = measured?.complete ?? false;
  final message = switch (method) {
    ValidationMethod.exhaustive => 'Exhaustive check fits at the lower cost.',
    ValidationMethod.proof => proof!.current
        ? 'Current proof is the cheaper complete check.'
        : 'No cheaper complete check fits; attempt a bounded proof.',
    null => 'No complete check fits the budget with the available tools.',
  };
  stdout.writeln(jsonEncode({
    'kind': 'obligation',
    'architecture': cell.architecture,
    'width': cell.width,
    'carryIn': cell.carryIn,
    'assignments': cases.toString(),
    'method': method?.name,
    'reason': message,
    'status': complete ? 'passed' : 'pending',
    'estimatedExhaustiveUs': exhaustiveCost.toString(),
    'estimatedProofUs': proofCost?.inMicroseconds,
    'planningUs': planning.elapsedMicroseconds,
    'methodUs': measured?.elapsed.inMicroseconds,
    'reusedProof': measured?.reused ?? false,
    'exhaustiveVectors': measured?.vectors?.toString(),
    if (measured != null && measured.detail.isNotEmpty)
      'detail': measured.detail,
  }));
  if (calibrate &&
      proof != null &&
      cell.width == 4 &&
      cell.carryIn &&
      (cell.architecture == 'Native' || cell.architecture == 'BrentKung')) {
    final exhaustive = method == ValidationMethod.exhaustive
        ? measured!
        : _exhaust(cases, checkInput);
    final proved = method == ValidationMethod.proof
        ? measured!
        : await _prove(proof, label);
    final actualProofCost = proof.prepTime + proved.elapsed;
    final preferred = selectValidationMethod(
      budget: _budget,
      exhaustiveMicroseconds: exhaustive.complete
          ? BigInt.from(exhaustive.elapsed.inMicroseconds)
          : null,
      proofCost: proved.complete ? actualProofCost : null,
    );
    stdout.writeln(jsonEncode({
      'kind': 'calibration',
      'architecture': cell.architecture,
      'width': cell.width,
      'carryIn': cell.carryIn,
      'exhaustiveUs': exhaustive.elapsed.inMicroseconds,
      'proofUs': actualProofCost.inMicroseconds,
      'proofReused': proved.reused,
      'complete': exhaustive.complete && proved.complete,
      'preferred': preferred?.name,
    }));
    return complete && exhaustive.complete && proved.complete;
  }
  return complete;
}

/// Runs the concrete adder matrix without changing normal regression tests.
Future<void> main(List<String> args) async {
  if (args.isNotEmpty && (args.length != 1 || args.single != '--calibrate')) {
    throw ArgumentError('Usage: dart run tool/validation/adder_matrix.dart '
        '[--calibrate]');
  }
  final lean = findLake() != null;
  if (!lean && Platform.environment['ROHD_REQUIRE_LEAN'] == '1') {
    throw StateError('Lean (lake) executable not found.');
  }
  stdout.writeln(jsonEncode({
    'kind': 'scope',
    'property': 'Full-width unsigned sum with optional carry, '
        'for every known-bit input of each concrete DUT.',
    'excluded': 'X/Z, timing, other parameters, and backend equivalence.',
    'leanAvailable': lean,
    'budgetUs': _budget.inMicroseconds,
  }));
  var complete = true;
  try {
    for (final cell in plainAdderMatrix) {
      final passed =
          await _checkCell(cell, lean: lean, calibrate: args.isNotEmpty);
      complete = complete && passed;
      await Simulator.reset();
    }
  } finally {
    await closeLeanSession();
  }
  if (!complete) {
    exitCode = 2;
  }
}
