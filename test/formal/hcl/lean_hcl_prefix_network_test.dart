// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_prefix_network_test.dart
// Ties the record of a prefix network to the hardware and to the theorem
// that makes a certified record compute ordered prefixes at every size.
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

import '../../arithmetic/prefix_networks/wired_prefix.dart';
import 'lean_hcl_test_helpers.dart';

const _imports = ['RohdHcl.Spec.PrefixNetwork'];
const _opens = ['RohdHcl.Spec'];

/// A carry group as two bits, generate above propagate, followed by the
/// group of the next higher positions.
///
/// The operation is associative and not commutative, so a record that had
/// the arguments of any use in the wrong order would not be the hardware.
Logic _carryCombine(Logic low, Logic high) =>
    [high[1] | (high[0] & low[1]), high[0] & low[0]].concat();

/// [_carryCombine] in Lean, with the proof that it is associative.
const _leanCarryCombine = '''
def carryCombineBits (low high : BitVec 2) : BitVec 2 :=
  (BitVec.extractLsb' 1 1 high |||
      (BitVec.extractLsb' 0 1 high &&& BitVec.extractLsb' 1 1 low)) ++
    (BitVec.extractLsb' 0 1 high &&& BitVec.extractLsb' 0 1 low)

theorem carryCombineBits_assoc (a b c : BitVec 2) :
    carryCombineBits (carryCombineBits a b) c =
      carryCombineBits a (carryCombineBits b c) := by
  simp only [carryCombineBits]
  bv_decide
''';

/// The names that [PrefixCertificate.toLean] gives the wires of the outputs
/// of the definition named `wires`, in output order, and every wire it
/// defines.
({List<String> outputs, Set<String> all}) _wireNames(String definition) => (
      outputs:
          RegExp(r'^def wires : List PrefixTerm := \[(.*)\]$', multiLine: true)
              .firstMatch(definition)!
              .group(1)!
              .split(', '),
      all: {
        for (final match in RegExp(r'^def (wires\.w\d+) ', multiLine: true)
            .allMatches(definition))
          match.group(1)!
      }
    );

/// Adds to [checks] the network of [generator] on [count] two-bit inputs
/// with [_carryCombine], and three statements about it: its record is
/// certified, the hardware is the record, and so each output is its inputs
/// combined in order.
///
/// With [recordOf], the only statement is that the hardware is the record
/// of that other network, which Lean is to refuse.
Future<void> _addTie(LeanChecks checks, String name,
    ParallelPrefixGenerator<Logic> generator, int count,
    {ParallelPrefixGenerator<Logic>? recordOf}) async {
  late PrefixCertificate certificate;
  final network = PrefixCertificate.tracing<Logic>(
          generator, (built) => certificate = built)(
      [for (var i = 0; i < count; i++) leanInput('x$i', 2)], _carryCombine);
  await network.build();
  expect(certificate.failure, isNull);
  if (recordOf != null) {
    certificate = PrefixCertificate.of(recordOf, count);
  }

  final model = LeanModel(network,
      synthesizer: LeanSynthesizer(library: 'RohdHcl'),
      name: 'PrefixTie_${name}_$count');
  final top = model.topName;
  final wires = certificate.toLean('wires');
  final names = _wireNames(wires);
  final inputs = [for (var i = 0; i < count; i++) 'i$i'].join(' ');
  final x = [
    'fun index =>',
    for (var i = 0; i < count - 1; i++) 'if index = $i then i$i else',
    'i${count - 1}'
  ].join(' ');
  String each(String Function(int output) statement) =>
      [for (var i = 0; i < count; i++) statement(i)].join(' ∧\n    ');
  String traced(int output) => count == 1
      ? 'traced'
      : 'traced${'.2' * output}${output < count - 1 ? '.1' : ''}';
  String ordered(int output) => '(${traced(output)}).trans '
      '(prefix_of_certified carryCombineBits_assoc _ wires certified $output '
      '(by decide))';
  final proofs = [for (var i = 0; i < count; i++) ordered(i)];
  final decide = model.bvDecideTactic(
      specifications: [...names.all, 'PrefixTerm.eval', 'carryCombineBits']);

  final isRecord = '''
$_leanCarryCombine
$wires
theorem ${top}_traced ($inputs : BitVec 2) :
    ${each((i) => '($top $inputs).o$i = '
          '${names.outputs[i]}.eval carryCombineBits ($x)')} := by
  $decide
''';
  if (recordOf != null) {
    checks.add(model, isRecord, imports: _imports, opens: _opens);
    return;
  }

  checks.add(
      model,
      '''
${count * 2 <= leanExhaustiveInputBits ? model.exhaustiveGuards() : model.sampledGuards()}
$isRecord
theorem certified : prefixCertified 0 wires = true := by decide +kernel

theorem ${top}_prefixes ($inputs : BitVec 2) :
    ${each((i) => '($top $inputs).o$i = '
          'PrefixTerm.ordered carryCombineBits ($x) 0 $i')} := by
  have traced := ${top}_traced $inputs
  exact ${count == 1 ? proofs.single : '⟨${proofs.join(',\n    ')}⟩'}

${model.kernelCheckedAudit('certified')}
''',
      imports: _imports,
      opens: _opens);
}

void main() {
  tearDown(() async {
    await Simulator.reset();
  });
  tearDownAll(closeLeanSession);

  test('a recorded network is the hardware, and so computes ordered prefixes',
      () async {
    final checks = LeanChecks();
    for (final MapEntry(key: name, value: generator)
        in prefixGenerators.entries) {
      for (final count in [1, 2, 3, 5, 8, 13]) {
        await _addTie(checks, name, generator, count);
      }
    }
    await checks.run();
  });

  test('hardware is not the record of a network wired otherwise', () async {
    final checks = LeanChecks();
    for (final wrong in ['swapped', 'short']) {
      await _addTie(checks, 'Not_$wrong', Ripple.new, 4,
          recordOf: wrongPrefixGenerators[wrong]);
    }
    await checks.expectRejected('counterexample');
    if (checks.outcomes.isNotEmpty) {
      expect([for (final outcome in checks.outcomes) outcome.passed],
          everyElement(isFalse));
    }
  });

  // Combining a carry group with itself changes nothing, so the hardware is
  // also the record of a network that repeats inputs. That record is still
  // refused below: a certificate is for every associative operation.
  test('one operation cannot tell a record that repeats inputs', () async {
    final checks = LeanChecks();
    await _addTie(checks, 'Also_repeated', Ripple.new, 4,
        recordOf: repeatedPrefix);
    await checks.run();
  });

  test('Lean refuses the networks that the Dart check refuses', () async {
    final checks = LeanChecks();
    for (final MapEntry(key: name, value: generator)
        in wrongPrefixGenerators.entries) {
      late final PrefixCertificate certificate;
      final network = PrefixCertificate.tracing<Logic>(
              generator, (built) => certificate = built)(
          [for (var i = 0; i < 4; i++) leanInput('x$i', 1)], (a, b) => a | b);
      await network.build();
      expect(certificate.isPrefix, isFalse);
      checks.add(
          LeanModel(network,
              synthesizer: LeanSynthesizer(library: 'RohdHcl'),
              name: 'PrefixWrong_$name'),
          '''
${certificate.toLean('wires')}
theorem refused : prefixCertified 0 wires = false := by decide +kernel
''',
          imports: _imports,
          opens: _opens);
    }
    await checks.run();
  });

  test('the carries of a 64-bit prefix adder follow from its record', () async {
    final a = leanInput('a', 64);
    final b = leanInput('b', 64);
    final carryIn = leanInput('c', 1);
    final checks = LeanChecks();
    for (final (name, generator)
        in <(String, ParallelPrefixGenerator<GeneratePropagate>)>[
      ('Ripple', Ripple.new),
      ('Sklansky', Sklansky.new),
      ('KoggeStone', KoggeStone.new),
      ('BrentKung', BrentKung.new),
    ]) {
      late final PrefixCertificate certificate;
      final adder = ParallelPrefixAdder(a, b,
          carryIn: carryIn,
          ppGen: PrefixCertificate.tracing(
              generator, (built) => certificate = built));
      await adder.build();
      expect(certificate.failure, isNull);
      final model = LeanModel(adder,
          synthesizer: LeanSynthesizer(library: 'RohdHcl'),
          name: 'PrefixAdderRecord_$name');
      checks.add(
          model,
          '''
${certificate.toLean('wires')}
theorem certified : prefixCertified 0 wires = true := by decide +kernel

theorem carries (a b : BitVec 64) (carryIn : Bool) (index : Nat)
    (h : index < wires.length) :
    (wires[index].eval carryCombine (carryGroups a b carryIn)).1 =
      BitVec.carry (index + 1) a b carryIn :=
  prefixAdder_carry wires certified a b carryIn index h

${model.kernelCheckedAudit('carries')}
''',
          imports: _imports,
          opens: _opens);
    }
    await checks.run();
  });

  test('the theorems of every size rest on the kernel alone', () async {
    final network = Ripple<Logic>([leanInput('x0', 1)], (a, b) => a | b);
    await network.build();
    final model = LeanModel(network,
        synthesizer: LeanSynthesizer(library: 'RohdHcl'),
        name: 'PrefixTheoremAudit');
    await expectLeanProofs(
        model,
        [
          for (final theorem in [
            'prefix_of_certified',
            'prefixAdder_carry',
            'prefixAdder_sum',
            'prefixAdder_sum_zero',
          ])
            model.kernelCheckedAudit(theorem)
        ].join(),
        imports: _imports,
        opens: _opens);
  });
}
