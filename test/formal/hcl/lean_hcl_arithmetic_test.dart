// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_arithmetic_test.dart
// Machine-checked Lean 4 proofs that ROHD-HCL integer arithmetic components
// compute their specifications on every input.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

Logic _in(String name, int width) => leanInput(name, width);

StaticOrRuntimeParameter _static({required bool value}) =>
    StaticOrRuntimeParameter.staticValue(value: value);

typedef _Claim = LeanClaim;

/// Proves [claims]; see [proveLeanClaims].
Future<void> _prove(List<_Claim> claims, {bool systemVerilog = false}) =>
    proveLeanClaims(claims,
        prefix: 'LeanArith_',
        specifications: _specifications,
        systemVerilog: systemVerilog);

/// The specification definitions unfolded before `bv_decide`.
const _specifications = [
  'addWide',
  'addWideCarry',
  'signedValue',
  'orScan',
  'lowestSet',
  'magnitudeWide',
  'isLog2Ceil',
  'isCeilDivide',
];

typedef _AdderGenerator = Adder Function(Logic a, Logic b, {Logic? carryIn});

/// Every adder architecture, by a name for its models.
final _adders = <String, _AdderGenerator>{
  'Native': NativeAdder.new,
  'RippleCarry': RippleCarryAdder.new,
  'PrefixRipple': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: Ripple.new, carryIn: carryIn),
  'Sklansky': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: Sklansky.new, carryIn: carryIn),
  // The default prefix tree.
  'KoggeStone': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, carryIn: carryIn),
  'BrentKung': (a, b, {carryIn}) =>
      ParallelPrefixAdder(a, b, ppGen: BrentKung.new, carryIn: carryIn),
};

/// The sum of an adder is the full-width sum of its operands and carry in.
_Claim _adder(String tag, _AdderGenerator generator, int width,
        {required bool carryIn}) =>
    (
      name: '${tag}_W$width${carryIn ? '_Cin' : ''}',
      build: () => generator(_in('a', width), _in('b', width),
          carryIn: carryIn ? _in('c', 1) : null),
      statement: (t) => carryIn
          ? '(a b : BitVec $width) (c : BitVec 1) :\n'
              '    ($t a b c).sum = addWideCarry a b c'
          : '(a b : BitVec $width) :\n    ($t a b).sum = addWide a b',
    );

/// A compound adder produces the sum and the sum plus one.
_Claim _compound(
        String tag, int width, CompoundAdder Function(Logic a, Logic b) gen) =>
    (
      name: '${tag}_W$width',
      build: () => gen(_in('a', width), _in('b', width)),
      statement: (t) => '(a b : BitVec $width) :\n'
          '    ($t a b).sum = addWide a b ∧\n'
          '    ($t a b).sumP1 = addWide a b + 1',
    );

/// A one-input component whose output [field] is [specification] of `x`.
_Claim _unary(String name, int width, Module Function(Logic x) gen,
        String field, String specification) =>
    (
      name: '${name}_W$width',
      build: () => gen(_in('x', width)),
      statement: (t) =>
          '(x : BitVec $width) :\n    ($t x).$field = $specification',
    );

/// A multiplier's product is the product of its operands, each extended to
/// the product's width according to its signedness.
_Claim _multiplier(
    String tag, int width, Multiplier Function(Logic a, Logic b) gen,
    {bool signedA = false, bool signedB = false}) {
  String extend(String operand, {required bool signed}) =>
      '$operand.${signed ? 'signExtend' : 'setWidth'} ${2 * width}';
  return (
    name: '${tag}_W$width',
    build: () => gen(_in('a', width), _in('b', width)),
    statement: (t) => '(a b : BitVec $width) :\n'
        '    ($t a b).product = ${extend('a', signed: signedA)} * '
        '${extend('b', signed: signedB)}',
  );
}

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  group('adders', () {
    test('every architecture adds at width 4', () async {
      // The width that the simulation tests exhaust.
      await _prove([
        for (final MapEntry(key: tag, value: generator) in _adders.entries)
          for (final carryIn in [false, true])
            _adder(tag, generator, 4, carryIn: carryIn),
      ], systemVerilog: true);
    });

    test('every architecture adds at width 64', () async {
      // 2^129 operand combinations each; simulation samples 30.
      await _prove([
        for (final MapEntry(key: tag, value: generator) in _adders.entries)
          _adder(tag, generator, 64, carryIn: true),
      ]);
    });

    test('prefix trees add at a width that makes them irregular', () async {
      await _prove([
        for (final tag in [
          'PrefixRipple',
          'Sklansky',
          'KoggeStone',
          'BrentKung'
        ])
          _adder(tag, _adders[tag]!, 13, carryIn: false),
      ]);
    });
  });

  group('compound adders', () {
    test('the sum and the sum plus one', () async {
      CompoundAdder carrySelect(Logic a, Logic b) => CarrySelectCompoundAdder(
          a, b,
          widthGen: CarrySelectCompoundAdder.splitSelectAdderAlgorithmNBit(4));
      await _prove([
        _compound('Trivial', 4, TrivialCompoundAdder.new),
        _compound('CarrySelect', 8, carrySelect),
        _compound('CarrySelect', 64, carrySelect),
        _compound('CarrySelectSingleBlock', 13, CarrySelectCompoundAdder.new),
        _compound(
            'CarrySelectOnesComplement',
            8,
            (a, b) => CarrySelectCompoundAdder(a, b,
                adderGen: OnesComplementAdder.new,
                widthGen:
                    CarrySelectCompoundAdder.splitSelectAdderAlgorithmNBit(4))),
      ], systemVerilog: true);
    });
  });

  group('sign and magnitude', () {
    test('ones complement adders add and subtract', () async {
      const w = 6;
      Module adder({bool? subtract, bool endAroundCarry = false}) =>
          OnesComplementAdder(_in('a', w), _in('b', w),
              generateEndAroundCarry: endAroundCarry,
              subtract: subtract == null
                  ? StaticOrRuntimeParameter.fromLogic(_in('subtract', 1),
                      fallbackName: 'subtract')
                  : _static(value: subtract));
      await _prove([
        (
          name: 'OnesComplement_Add',
          build: () => adder(subtract: false),
          statement: (t) => '(a b : BitVec $w) :\n'
              '    ($t a b).sum = addWide a b ∧ ($t a b).sign = 0#1',
        ),
        (
          name: 'OnesComplement_Subtract',
          build: () => adder(subtract: true),
          statement: (t) => '(a b : BitVec $w) :\n'
              '    signedValue ($t a b).sign ($t a b).sum ${w + 2} =\n'
              '      a.setWidth ${w + 2} - b.setWidth ${w + 2} ∧\n'
              '    ($t a b).sign = BitVec.ofBool (a.ule b)',
        ),
        (
          name: 'OnesComplement_SubtractCarry',
          build: () => adder(subtract: true, endAroundCarry: true),
          statement: (t) => '(a b : BitVec $w) :\n'
              '    signedValue ($t a b).sign\n'
              '        (($t a b).sum + ($t a b).endAroundCarry.setWidth '
              '${w + 1}) ${w + 2} =\n'
              '      a.setWidth ${w + 2} - b.setWidth ${w + 2}',
        ),
        (
          name: 'OnesComplement_Runtime',
          build: adder,
          statement: (t) => '(a b : BitVec $w) (s : BitVec 1) :\n'
              '    signedValue ($t a b s).sign ($t a b s).sum ${w + 2} =\n'
              '      a.setWidth ${w + 2} + signedValue s b ${w + 2}',
        ),
      ], systemVerilog: true);
    });

    test('sign-magnitude adders add signed values', () async {
      const w = 6;
      String sum(String t) => '(a b : BitVec $w) (sa sb : BitVec 1) :\n'
          '    signedValue ($t a b sa sb).sign ($t a b sa sb).sum ${w + 2} =\n'
          '      signedValue sa a ${w + 2} + signedValue sb b ${w + 2}';
      await _prove([
        (
          name: 'SignMagnitude',
          build: () => SignMagnitudeAdder(
              _in('aSign', 1), _in('a', w), _in('bSign', 1), _in('b', w)),
          statement: sum,
        ),
        (
          name: 'SignMagnitudeDual',
          build: () => SignMagnitudeDualAdder(
              _in('aSign', 1), _in('a', w), _in('bSign', 1), _in('b', w)),
          statement: sum,
        ),
      ], systemVerilog: true);
    });

    test('the carry-select ones complement adder subtracts', () async {
      const w = 6;
      await _prove([
        (
          name: 'CarrySelectOnesComplementSubtract',
          build: () => CarrySelectOnesComplementCompoundAdder(
              _in('a', w), _in('b', w),
              subtract: _static(value: true),
              generateCarryOut: true,
              generateCarryOutP1: true,
              widthGen:
                  CarrySelectCompoundAdder.splitSelectAdderAlgorithmNBit(4)),
          statement: (t) => '(a b : BitVec $w) :\n'
              '    signedValue ($t a b).sign\n'
              '        (($t a b).sum + ($t a b).carryOut.setWidth ${w + 1}) '
              '${w + 2} =\n'
              '      a.setWidth ${w + 2} - b.setWidth ${w + 2} ∧\n'
              '    signedValue ($t a b).signP1\n'
              '        (($t a b).sumP1 + ($t a b).carryOutP1.setWidth '
              '${w + 1}) ${w + 2} =\n'
              '      a.setWidth ${w + 2} - b.setWidth ${w + 2} + 1',
        ),
      ]);
    });
  });

  group('derived quantities', () {
    test('overflow detection', () async {
      const w = 4;
      await _prove([
        for (final sumWidth in [w, w + 1])
          (
            name: 'AddWithOverflow_S$sumWidth',
            build: () => UnsignedAddWithOverflow(_in('a', w), _in('b', w),
                sumWidth: sumWidth),
            statement: (t) => '(a b : BitVec $w) :\n'
                '    ($t a b).sum = (addWide a b).setWidth $sumWidth ∧\n'
                '    ($t a b).overflow = BitVec.ofBool\n'
                '      ((addWide a b) >>> $sumWidth != 0#${w + 1})',
          ),
        for (final productWidth in [w, 2 * w])
          (
            name: 'MulWithOverflow_P$productWidth',
            build: () => UnsignedMulWithOverflow(_in('a', w), _in('b', w),
                productWidth: productWidth),
            statement: (t) => '(a b : BitVec $w) :\n'
                '    ($t a b).product =\n'
                '      (a.setWidth ${2 * w} * b.setWidth ${2 * w}).setWidth '
                '$productWidth ∧\n'
                '    ($t a b).overflow = BitVec.ofBool\n'
                '      ((a.setWidth ${2 * w} * b.setWidth ${2 * w}) >>> '
                '$productWidth != 0#${2 * w})',
          ),
      ], systemVerilog: true);
    });

    test('magnitude, logarithm and rounded-up quotient', () async {
      await _prove([
        for (final width in [4, 16])
          _unary('AbsoluteValue', width, AbsoluteValue.new, 'result',
              'magnitudeWide x'),
        for (final width in [4, 16])
          (
            name: 'Log2Ceil_W$width',
            build: () => Log2Ceil(_in('x', width)),
            statement: (t) => '(x : BitVec $width) :\n'
                '    isLog2Ceil x ($t x).log = true',
          ),
        for (final width in [4, 8])
          (
            name: 'CeilDivide_W$width',
            build: () => CeilDivide(_in('x', width), _in('y', width)),
            statement: (t) => '(x y : BitVec $width) (h : y ≠ 0#$width) :\n'
                '    isCeilDivide x y ($t x y).quotient = true',
          ),
      ], systemVerilog: true);
    });
  });

  group('prefix operations', () {
    for (final width in [8, 64]) {
      test('scan, priority, increment and decrement at width $width', () async {
        await _prove([
          _unary('OrScan', width, ParallelPrefixOrScan.new, 'out', 'orScan x'),
          _unary('PriorityFinder', width, ParallelPrefixPriorityFinder.new,
              'out', 'lowestSet x'),
          _unary('Increment', width, ParallelPrefixIncr.new, 'out', 'x + 1'),
          _unary('Decrement', width, ParallelPrefixDecr.new, 'out', 'x - 1'),
        ], systemVerilog: width == 8);
      });
    }
  });

  group('multipliers', () {
    test('compression trees multiply', () async {
      await _prove([
        for (final radix in [2, 4])
          _multiplier('CompressionTree_R$radix', 4,
              (a, b) => CompressionTreeMultiplier(a, b, radix: radix)),
        _multiplier(
            'CompressionTree_Signed',
            4,
            (a, b) => CompressionTreeMultiplier(a, b,
                signedMultiplicand: _static(value: true),
                signedMultiplier: _static(value: true)),
            signedA: true,
            signedB: true),
        _multiplier('Native', 4, NativeMultiplier.new),
        _multiplier('CompressionTree_R4', 6, CompressionTreeMultiplier.new),
      ], systemVerilog: true);
    });
  });
}
