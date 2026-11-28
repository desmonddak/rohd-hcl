// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_contracts_test.dart
// Lean proofs of components from the contracts of what they are given,
// which hold whichever implementation that is.
//
// 2026 November 28
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

typedef _AdderGenerator = Adder Function(Logic a, Logic b, {Logic? carryIn});

/// Every architecture of adder, by a name for its models.
final _adders = <String, _AdderGenerator>{
  'Native': NativeAdder.new,
  'RippleCarry': RippleCarryAdder.new,
  'PrefixRipple': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: Ripple.new, carryIn: carryIn),
  'Sklansky': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: Sklansky.new, carryIn: carryIn),
  'KoggeStone': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, carryIn: carryIn),
  'BrentKung': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: BrentKung.new, carryIn: carryIn),
};

/// A component that [build] makes around an adder, with each architecture.
Map<String, Module Function()> _withEachAdder(
        Module Function(_AdderGenerator adder) build) =>
    {
      for (final MapEntry(key: tag, value: adder) in _adders.entries)
        tag: () => build(adder)
    };

Logic _in(String name, int width) => leanInput(name, width);

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  test('the contract of an adder is of those that only add', () {
    for (final adder in _adders.values) {
      expect(
          adderContract
              .appliesTo(adder(_in('a', 4), _in('b', 4), carryIn: _in('c', 1))),
          isTrue);
    }
    // These extend Adder, and do more than add or have more to say.
    for (final other in [
      OnesComplementAdder(_in('a', 4), _in('b', 4)),
      TrivialCompoundAdder(_in('a', 4), _in('b', 4)),
      SignMagnitudeAdder(_in('sa', 1), _in('a', 4), _in('sb', 1), _in('b', 4)),
    ]) {
      expect(adderContract.appliesTo(other), isFalse,
          reason: other.definitionName);
    }
  });

  group('proved once, whichever adder it is given', () {
    test('a compression tree multiplier multiplies', () async {
      const w = 6;
      expect(
          await proveLeanClaimsFromContracts(
              'CompressionTree_W$w',
              _withEachAdder((adder) => CompressionTreeMultiplier(
                  _in('a', w), _in('b', w),
                  adderGen: adder)),
              (t) => '(a b : BitVec $w) :\n    ($t a b).product = '
                  'a.setWidth ${2 * w} * b.setWidth ${2 * w}',
              contracts: [adderContract],
              prefix: 'LeanContracts_',
              satSeconds: 60),
          1);
    });

    test('a ones complement adder subtracts', () async {
      const w = 6;
      expect(
          await proveLeanClaimsFromContracts(
              'OnesComplementSubtract_W$w',
              _withEachAdder((adder) => OnesComplementAdder(
                  _in('a', w), _in('b', w),
                  subtract: StaticOrRuntimeParameter.staticValue(value: true),
                  adderGen: adder)),
              (t) => '(a b : BitVec $w) :\n'
                  '    signedValue ($t a b).sign ($t a b).sum ${w + 2} =\n'
                  '      a.setWidth ${w + 2} - b.setWidth ${w + 2} ∧\n'
                  '    ($t a b).sign = BitVec.ofBool (a.ule b)',
              contracts: [adderContract],
              prefix: 'LeanContracts_',
              specifications: const ['signedValue']),
          1);
    });
  });
}
