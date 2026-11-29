// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_floating_point_test.dart
// Machine-checked Lean 4 proofs that ROHD-HCL floating-point components
// produce the exact result of their operation, rounded once, on every input.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Lean checks take minutes when nothing has been checked before.
@Timeout(Duration(minutes: 20))
library;

import 'dart:math';

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

typedef _Mode = FloatingPointRoundingMode;

/// A floating-point format: exponent and mantissa widths.
typedef _Format = ({int e, int m});

/// The specification's name for each rounding mode.
const _rounding = {
  _Mode.truncate: '.towardZero',
  _Mode.roundNearestEven: '.nearestEven',
  _Mode.roundNearestTiesAway: '.nearestAway',
  _Mode.roundTowardsZero: '.towardZero',
  _Mode.roundTowardsInfinity: '.towardPositive',
  _Mode.roundTowardsNegativeInfinity: '.towardNegative',
};

/// What a proof against the specification takes at the smallest formats
/// when it has not been made before, which decides whether to enumerate.
const _freshProof = Duration(seconds: 10);

/// The modes that round differently from one another.
final _modes = _Mode.values.where((mode) => mode != _Mode.truncate).toList();

FloatingPoint _fp(_Format f) =>
    FloatingPoint(exponentWidth: f.e, mantissaWidth: f.m);

int _bits(_Format f) => 1 + f.e + f.m;

String _tag(_Format f) => 'E${f.e}M${f.m}';

/// The number of binary places below one of a format's smallest subnormal.
int _places(_Format f) => (1 << (f.e - 1)) + f.m - 2;

/// A width for the specification's integers that holds an exact result
/// with [fraction] places below the source's smallest subnormal, expressed
/// in the destination's.
int _exactWidth(_Format source, _Format destination, {int fraction = 0}) =>
    (fraction == 0 ? 1 : 2) * (source.m + (1 << source.e)) +
    max<int>(0, _places(destination) - _places(source) - fraction);

Future<void> _prove(List<LeanClaim> claims,
        {bool systemVerilog = false,
        int satSeconds = 10,
        String? refutedBy,
        bool specified = true}) =>
    proveLeanClaims(claims,
        prefix: 'LeanFloat_',
        unfold: specified ? 'float_unfold' : '',
        systemVerilog: systemVerilog,
        satSeconds: satSeconds,
        refutedBy: refutedBy,
        imports: const ['RohdHcl.Spec'],
        opens: const ['Rohd.Spec', 'RohdHcl.Spec']);

final _adders = <String,
    FloatingPointAdder Function(FloatingPoint a, FloatingPoint b,
        {FloatingPoint? outSum, FloatingPointRoundingMode roundingMode})>{
  'SinglePath': (a, b, {outSum, roundingMode = _Mode.roundNearestEven}) =>
      FloatingPointAdderSinglePath(a, b,
          outSum: outSum, roundingMode: roundingMode),
  'DualPath': (a, b, {outSum, roundingMode = _Mode.roundNearestEven}) =>
      FloatingPointAdderDualPath(a, b,
          outSum: outSum, roundingMode: roundingMode),
};

/// The adder's sum is the specified sum for every pair of operands,
/// including infinities and NaNs. With [specified] the claim is made
/// against that mode instead, and should be refuted.
LeanClaim _sum(String adder, _Format f, _Mode mode,
    {_Format? out, _Mode? specified}) {
  final to = out ?? f;
  return (
    name: '${adder}_${_tag(f)}${out == null ? '' : '_to_${_tag(to)}'}'
        '_${mode.name}${specified == null ? '' : '_as_${specified.name}'}',
    build: () => _adders[adder]!(_fp(f), _fp(f),
        outSum: out == null ? null : _fp(to), roundingMode: mode),
    statement: (t) => '(a b : BitVec ${_bits(f)}) :\n'
        '    FP.meets ${to.e} ${to.m} ($t a b).sum\n'
        '      (FP.add ${f.e} ${f.m} ${to.e} ${to.m} ${_exactWidth(f, to)} '
        '${_rounding[specified ?? mode]} a b) = true',
  );
}

/// [_sum] with a check of the adder on one pair of operands against the
/// [FloatingPointValue] model, which the simulation tests compare with: any
/// NaN where it gives one, and otherwise exactly what it gives.
EnumeratedClaim _sumCheck(String adder, _Format f, _Mode mode) {
  final a = _fp(f);
  final b = _fp(f);
  final stated = _sum(adder, f, mode);
  FloatingPointValuePopulator populator() =>
      FloatingPointValue.populator(exponentWidth: f.e, mantissaWidth: f.m);
  return EnumeratedClaim((
    name: stated.name,
    build: () => _adders[adder]!(a, b, roundingMode: mode),
    statement: stated.statement,
  ), inputs: [
    a,
    b
  ], expectCorrect: (module) {
    final expected = populator().add(
        populator().ofLogicValue(a.value), populator().ofLogicValue(b.value),
        roundingMode: mode);
    final sum = (module as FloatingPointAdder).sum.value;
    if (expected.isNaN
        ? !populator().ofLogicValue(sum).isNaN
        : sum != expected.value) {
      throw StateError('${stated.name}: ${a.value} + ${b.value} gave '
          '$sum, expected ${expected.value}.');
    }
  },
      prefix: 'LeanFloat_',
      unfold: 'float_unfold',
      satSeconds: 120,
      imports: const ['RohdHcl.Spec'],
      opens: const ['Rohd.Spec', 'RohdHcl.Spec']);
}

/// The multiplier's product is the specified product for every pair of
/// operands.
LeanClaim _product(_Format f, _Mode mode, {_Format? out}) {
  final to = out ?? f;
  return (
    name: 'Multiplier_${_tag(f)}${out == null ? '' : '_to_${_tag(to)}'}'
        '_${mode.name}',
    build: () => FloatingPointMultiplierSimple(_fp(f), _fp(f),
        outProduct: out == null ? null : _fp(to), roundingMode: mode),
    statement: (t) => '(a b : BitVec ${_bits(f)}) :\n'
        '    FP.meets ${to.e} ${to.m} ($t a b).product\n'
        '      (FP.mul ${f.e} ${f.m} ${to.e} ${to.m} '
        '${_exactWidth(f, to, fraction: _places(f))} ${_rounding[mode]} a b)'
        ' = true',
  );
}

/// The converter's output is its input rounded into the destination format.
LeanClaim _conversion(_Format from, _Format to, _Mode mode) => (
      name: 'Converter_${_tag(from)}_to_${_tag(to)}_${mode.name}',
      build: () =>
          FloatingPointConverter(_fp(from), _fp(to), roundingMode: mode),
      statement: (t) => '(x : BitVec ${_bits(from)}) :\n'
          '    FP.meets ${to.e} ${to.m} ($t x).destination\n'
          '      (FP.convert ${from.e} ${from.m} ${to.e} ${to.m} '
          '${_exactWidth(from, to)} ${_rounding[mode]} x) = true',
    );

/// The float is the fixed-point input, a two's complement or unsigned
/// integer number of `2 ^ -fraction`, rounded once.
LeanClaim _fromFixed(_Format to,
    {required bool signed,
    required int integer,
    required int fraction,
    _Mode mode = _Mode.roundNearestEven}) {
  final bits = (signed ? 1 : 0) + integer + fraction;
  final width = bits + 1 + max<int>(0, _places(to) - fraction);
  return (
    name: 'FixedToFloat_${signed ? 's' : 'u'}Q${integer}_${fraction}_to_'
        '${_tag(to)}_${mode.name}',
    build: () => FixedToFloat(
        FixedPoint(
            signed: signed, integerWidth: integer, fractionWidth: fraction),
        _fp(to),
        signed: signed,
        roundingMode: mode),
    statement: (t) => '(x : BitVec $bits) :\n'
        '    ($t x).float = FP.ofFixed ${to.e} ${to.m} $width $fraction '
        '$signed ${_rounding[mode]} x',
  );
}

/// The fixed-point output is the finite float input as a two's complement
/// number of `2 ^ -fraction`, rounded once, whenever that fits the output.
///
/// Without [integer] and [fraction] the converter chooses widths that hold
/// every finite value exactly, and the claim is unconditional.
LeanClaim _toFixed(_Format f,
    {int? integer, int? fraction, _Mode mode = _Mode.truncate}) {
  final bias = (1 << (f.e - 1)) - 1;
  final lossless = integer == null && fraction == null;
  final integerWidth = integer ?? bias + (f.e == 4 && f.m == 3 ? 2 : 1);
  final fractionWidth = fraction ?? bias + f.m - 1;
  final bits = 1 + integerWidth + fractionWidth;
  final width = f.m + (1 << f.e) + 2 + max<int>(0, fractionWidth - _places(f));
  final exact = 'FP.toFixed ${f.e} ${f.m} $width $fractionWidth '
      '${_rounding[mode]} x';
  return (
    name: 'FloatToFixed_${_tag(f)}'
        '${lossless ? '' : '_Q${integerWidth}_$fractionWidth'}_${mode.name}',
    build: () => FloatToFixed(_fp(f),
        integerWidth: integer, fractionWidth: fraction, roundingMode: mode),
    statement: (t) => '(x : BitVec ${_bits(f)})\n'
        '    (finite : FP.isFinite ${f.e} ${f.m} x = true)'
        '${lossless ? '' : '\n    (fits : FP.fitsSigned $bits\n'
            '      ($exact) = true)'}'
        ' :\n    ($t x).fixed = ($exact).setWidth $bits',
  );
}

/// Both adder implementations on the same operands.
class _AdderPair extends Module {
  _AdderPair(FloatingPoint a, FloatingPoint b, _Mode mode)
      : super(name: 'adder_pair', definitionName: 'FloatingPointAdderPair') {
    final x = a.clone()..gets(addInput('a', a, width: a.width));
    final y = b.clone()..gets(addInput('b', b, width: b.width));
    addOutput('single', width: a.width) <=
        FloatingPointAdderSinglePath(x, y, roundingMode: mode).sum;
    addOutput('dual', width: a.width) <=
        FloatingPointAdderDualPath(x, y, roundingMode: mode).sum;
  }
}

/// A [FixedToFloat] of a signed Q8.8 value that is told where to expect the
/// leading digit: the leading zeros of the value, or of its complement when
/// negative, which is within one place of those of its magnitude.
class _PredictedFixedToFloat extends Module {
  _PredictedFixedToFloat(Logic raw, _Format to)
      : super(name: 'predicted', definitionName: 'PredictedFixedToFloat') {
    raw = addInput('fixed', raw, width: raw.width);
    final fixed = FixedPoint(integerWidth: 8, fractionWidth: 8)..gets(raw);
    final low = raw.getRange(0, raw.width - 1);
    final lead = RecursiveModulePriorityEncoder(
            mux(raw[-1], ~low, low).reversed,
            generateValid: true)
        .out;
    addOutput('float', width: _bits(to)) <=
        FixedToFloat(fixed, _fp(to), leadingDigitPredict: lead.zeroExtend(9))
            .float;
  }
}

/// A [FixedToFloat] of the sum of two values, told where to expect the
/// leading digit by a [LeadingDigitAnticipate] of the two addends.
class _AnticipatedFixedToFloat extends Module {
  _AnticipatedFixedToFloat(Logic a, Logic b, _Format to, {required bool signed})
      : super(
            name: 'anticipated',
            definitionName: 'AnticipatedFixedToFloat_S${signed ? 1 : 0}') {
    a = addInput('a', a, width: a.width);
    b = addInput('b', b, width: b.width);
    final width = a.width;
    final fixed = FixedPoint(
        signed: signed,
        integerWidth: width ~/ 2 - (signed ? 1 : 0),
        fractionWidth: width ~/ 2)
      ..gets(NativeAdder(a, b).sum.slice(width - 1, 0));
    addOutput('float', width: _bits(to)) <=
        FixedToFloat(fixed, _fp(to),
                signed: signed,
                leadingDigitPredict:
                    LeadingDigitAnticipate(a, b).leadingDigit.zeroExtend(9))
            .float;
  }
}

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  group('specification', () {
    for (final f in [(e: 2, m: 2), (e: 3, m: 2)]) {
      test(
          'agrees with the FloatingPointValue model on every pair of '
          '${_tag(f)}', () async {
        // The value model is what the simulation tests compare components
        // with; this ties the Lean specification to it.
        FloatingPointValuePopulator populator() => FloatingPointValue.populator(
            exponentWidth: f.e, mantissaWidth: f.m);
        final limit = 1 << _bits(f);
        final body = StringBuffer();
        for (final mode in _modes) {
          final rows = StringBuffer();
          for (var a = 0; a < limit; a++) {
            final x = populator().ofLogicValue(LogicValue.ofInt(a, _bits(f)));
            for (var b = 0; b < limit; b++) {
              final y = populator().ofLogicValue(LogicValue.ofInt(b, _bits(f)));
              final sum = populator().add(x, y, roundingMode: mode);
              final product = populator().multiply(x, y, roundingMode: mode);
              rows.writeln('$a $b ${sum.value.toInt()} '
                  '${product.value.toInt()}');
            }
          }
          body
            ..writeln('#guard (Rohd.table? ${limit * limit} 2 4 "')
            ..write(rows)
            ..writeln('").any (·.all fun (v, e) =>')
            ..writeln('  let a := BitVec.ofNat ${_bits(f)} v[0]!')
            ..writeln('  let b := BitVec.ofNat ${_bits(f)} v[1]!')
            ..writeln('  FP.meets ${f.e} ${f.m}')
            ..writeln('      (FP.add ${f.e} ${f.m} ${f.e} ${f.m} '
                '${_exactWidth(f, f)} ${_rounding[mode]} a b : '
                'BitVec ${_bits(f)})')
            ..writeln('      (BitVec.ofNat ${_bits(f)} (e[0]!.getD 0))')
            ..writeln('  && FP.meets ${f.e} ${f.m}')
            ..writeln('      (FP.mul ${f.e} ${f.m} ${f.e} ${f.m} '
                '${_exactWidth(f, f, fraction: _places(f))} ${_rounding[mode]} '
                'a b : BitVec ${_bits(f)})')
            ..writeln('      (BitVec.ofNat ${_bits(f)} (e[1]!.getD 0)))');
        }
        // Any small model carries the checks into the Lean project.
        final carrier = NativeAdder(leanInput('a', 1), leanInput('b', 1));
        await carrier.build();
        final model = LeanModel(carrier,
            synthesizer: LeanSynthesizer(library: 'RohdHcl'),
            name: 'LeanFloat_ValueModel_${_tag(f)}');
        await expectLeanProofs(model, body.toString(),
            imports: const ['RohdHcl.Spec'],
            opens: const ['Rohd.Spec', 'RohdHcl.Spec']);
      });
    }
  });

  group('adders', () {
    // The dual-path adder needs an exponent of at least three bits.
    for (final (adder, smallest) in [
      ('SinglePath', (e: 2, m: 3)),
      ('DualPath', (e: 3, m: 2)),
    ]) {
      test('$adder rounds the exact sum in every mode', () async {
        // The smallest format has 2^12 pairs of operands, which cost less
        // to simulate than to prove; the others are proved.
        final sums = [
          for (final mode in _Mode.values) _sumCheck(adder, smallest, mode),
          _sumCheck(adder, (e: 3, m: 3), _Mode.truncate),
          _sumCheck(adder, (e: 3, m: 3), _Mode.roundNearestEven),
          _sumCheck(adder, (e: 4, m: 3), _Mode.roundNearestEven),
        ];
        await expectCompleteChecks([for (final sum in sums) sum.obligation],
            unmeasuredProof: _freshProof);
        for (final sum in sums) {
          await sum.expectSystemVerilogAgrees();
        }
      });
    }

    test('DualPath rounds far and near subtractions in every mode', () async {
      // Wide exponents put the smaller operand entirely below the larger
      // one's last place; simulation visits a few thousand such pairs.
      await _prove([
        for (final f in [(e: 4, m: 3), (e: 5, m: 2)])
          for (final mode in _Mode.values)
            if (!(f.e == 4 && mode == _Mode.roundNearestEven))
              _sum('DualPath', f, mode),
        _sum('DualPath', (e: 3, m: 4), _Mode.roundNearestEven),
      ], satSeconds: 120);
    });

    test('a wrong rounding mode is refuted', () async {
      await _prove([
        _sum('SinglePath', (e: 2, m: 3), _Mode.roundNearestEven,
            specified: _Mode.roundNearestTiesAway),
      ], refutedBy: 'counterexample');
    });

    test('the single-path adder rounds into a wider mantissa', () async {
      await _prove([
        for (final mantissa in [6, 9])
          _sum('SinglePath', (e: 3, m: 3), _Mode.roundNearestEven,
              out: (e: 3, m: mantissa)),
      ]);
    });

    test('both implementations agree on all half-precision operands', () async {
      // 2^32 pairs of operands, which no simulation exhausts.
      const f = (e: 5, m: 10);
      await _prove([
        (
          name: 'AdderPair_${_tag(f)}',
          build: () => _AdderPair(_fp(f), _fp(f), _Mode.roundNearestEven),
          statement: (t) => '(a b : BitVec ${_bits(f)}) :\n'
              '    ($t a b).single = ($t a b).dual',
        ),
      ], satSeconds: 120, specified: false);
    });
  });

  group('multiplier', () {
    test('rounds the exact product in every mode', () async {
      await _prove([
        for (final mode in _modes) _product((e: 3, m: 3), mode),
        _product((e: 3, m: 3), _Mode.truncate),
        // A product narrower than the operands in exponent and mantissa.
        _product((e: 4, m: 5), _Mode.roundNearestEven, out: (e: 3, m: 2)),
      ], systemVerilog: true, satSeconds: 120);
    });
  });

  group('fixed point', () {
    test('fixed to float rounds the fixed-point value', () async {
      await _prove([
        // The widths that the simulation tests exhaust.
        for (final signed in [false, true])
          _fromFixed((e: 8, m: 16), signed: signed, integer: 8, fraction: 8),
        // Narrow floats, which must round and can overflow.
        for (final mode in _modes)
          _fromFixed((e: 3, m: 2),
              signed: true, integer: 5, fraction: 3, mode: mode),
        _fromFixed((e: 4, m: 3), signed: true, integer: 5, fraction: 3),
      ], systemVerilog: true, satSeconds: 120);
    });

    test('a predicted leading digit gives the same float', () async {
      const to = (e: 8, m: 16);
      await _prove([
        (
          name: 'PredictedFixedToFloat',
          build: () => _PredictedFixedToFloat(leanInput('fixed', 17), to),
          statement: (t) => '(x : BitVec 17) :\n'
              '    ($t x).float = FP.ofFixed ${to.e} ${to.m} '
              '${18 + _places(to) - 8} 8 true .nearestEven x',
        ),
        for (final signed in [false, true])
          (
            name: 'AnticipatedFixedToFloat_${signed ? 'Signed' : 'Unsigned'}',
            build: () => _AnticipatedFixedToFloat(
                leanInput('a', 8), leanInput('b', 8), to,
                signed: signed),
            statement: (t) => '(a b : BitVec 8) :\n'
                '    ($t a b).float = FP.ofFixed ${to.e} ${to.m} '
                '${9 + _places(to) - 4} 4 $signed .nearestEven (a + b)',
          ),
      ], satSeconds: 120);
    });

    test('fixed to float accepts a fixed-point type with no integer bits',
        () async {
      // ROHD cannot generate SystemVerilog for a structure port with an
      // empty field, so this is compared with ROHD's simulator alone.
      await _prove([
        _fromFixed((e: 2, m: 2), signed: false, integer: 0, fraction: 3),
      ]);
    });

    test('float to fixed holds the value of the float', () async {
      await _prove([
        for (final f in [(e: 3, m: 4), (e: 4, m: 5), (e: 2, m: 2)]) _toFixed(f),
        // Fewer integer and fraction bits than the value may need.
        for (final mode in _modes)
          _toFixed((e: 4, m: 5), integer: 4, fraction: 3, mode: mode),
        _toFixed((e: 4, m: 5), integer: 2, fraction: 9),
      ], systemVerilog: true, satSeconds: 120);
    });
  });

  group('converter', () {
    test('rounds into narrower, wider and equal formats', () async {
      await _prove([
        for (final mode in _modes)
          _conversion((e: 4, m: 6), (e: 3, m: 4), mode),
        _conversion((e: 5, m: 2), (e: 4, m: 3), _Mode.roundNearestEven),
        _conversion((e: 4, m: 5), (e: 5, m: 7), _Mode.roundNearestEven),
        _conversion((e: 4, m: 5), (e: 4, m: 3), _Mode.roundNearestEven),
        _conversion((e: 4, m: 3), (e: 4, m: 3), _Mode.roundNearestEven),
      ], systemVerilog: true);
    });
  });
}
