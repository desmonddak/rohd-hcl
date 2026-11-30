// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// bit_sum_certificate.dart
// Bits written as gates of chosen bits, and the check that their weighted
// sum is a given polynomial in those bits.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:collection';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A polynomial in numbered bits: the factor of each product of bits, where
/// a product is the set of the numbers of its bits. A bit times itself is
/// itself, so no bit has a power.
typedef BitPolynomial = Map<BigInt, BigInt>;

BitPolynomial _plus(BitPolynomial a, BitPolynomial b, [BigInt? times]) {
  final sum = Map.of(a);
  final by = times ?? BigInt.one;
  for (final MapEntry(key: product, value: factor) in b.entries) {
    final total = (sum[product] ?? BigInt.zero) + factor * by;
    if (total == BigInt.zero) {
      sum.remove(product);
    } else {
      sum[product] = total;
    }
  }
  return sum;
}

BitPolynomial _times(BitPolynomial a, BitPolynomial b) {
  final product = <BigInt, BigInt>{};
  for (final MapEntry(key: left, value: by) in a.entries) {
    for (final MapEntry(key: right, value: factor) in b.entries) {
      final bits = left | right;
      final total = (product[bits] ?? BigInt.zero) + by * factor;
      if (total == BigInt.zero) {
        product.remove(bits);
      } else {
        product[bits] = total;
      }
    }
  }
  return product;
}

/// Sums and products of polynomials in numbered bits.
extension BitPolynomialArithmetic on BitPolynomial {
  /// This plus [other], or plus [times] times [other].
  BitPolynomial plus(BitPolynomial other, {BigInt? times}) =>
      _plus(this, other, times);

  /// This times [other], where a bit times itself is itself.
  BitPolynomial times(BitPolynomial other) => _times(this, other);
}

/// The polynomial of the number whose bit `i` of [width] is numbered bit
/// `first + i`, whose last bit counts as negative if it is [signed], or,
/// with [signedIf], where that numbered bit is set.
BitPolynomial bitNumber(int first, int width,
        {required bool signed, int? signedIf}) =>
    {
      for (var bit = 0; bit < width; bit++)
        BigInt.one << (first + bit): signed && bit == width - 1
            ? -(BigInt.one << bit)
            : BigInt.one << bit,
      if (signedIf != null && width > 0)
        (BigInt.one << (first + width - 1)) | (BigInt.one << signedIf):
            -(BigInt.one << width)
    };

/// A polynomial that is known, by other means, to be a multiple of two to
/// the width of a [BitSumCertificate] whatever its numbered bits are.
///
/// A certificate takes it some number of times from what is left of its
/// bits less its total: as many as cancel numbered bit [lead], which must
/// have the factor one in a term of its own and be in no other term.
class BitRelation {
  /// The numbered bit that is cancelled.
  final int lead;

  /// What is a multiple of two to the width.
  final BitPolynomial polynomial;

  /// Why it is not known to be, or `null` if it is.
  final String? unmet;

  /// The Lean `RohdHcl.Spec.BitPoly` of [polynomial], if it has a shorter
  /// form than its terms.
  final String? lean;

  /// A [polynomial] known to be a multiple of two to the width unless
  /// [unmet], to be taken as many times as cancel bit [lead].
  BitRelation(this.lead, BitPolynomial polynomial, {this.unmet, this.lean})
      : polynomial = UnmodifiableMapView(polynomial) {
    final mask = BigInt.one << lead;
    if (polynomial[mask] != BigInt.one ||
        polynomial.keys
                .where((product) => product & mask != BigInt.zero)
                .length !=
            1) {
      throw RohdHclException('Bit $lead must have the factor one in a term '
          'of its own and be in no other term.');
    }
  }
}

final BitPolynomial _one = {BigInt.zero: BigInt.one};

/// A bit made from numbered bits by gates.
sealed class BitExpr {
  /// The polynomial that is one where this bit is set and zero where not.
  BitPolynomial get polynomial;

  /// The Lean `RohdHcl.Spec.BitExpr` of this bit, given the names of its
  /// parts.
  String _lean(String Function(BitExpr part) name);

  /// The bits this is made of directly.
  List<BitExpr> get _parts;
}

/// Numbered bit [index].
final class BitAtom extends BitExpr {
  /// The number of the bit.
  final int index;

  /// Numbered bit [index].
  BitAtom(this.index);

  @override
  late final BitPolynomial polynomial = {BigInt.one << index: BigInt.one};

  @override
  String _lean(String Function(BitExpr part) name) => '.atom $index';

  @override
  List<BitExpr> get _parts => const [];
}

/// A bit that is always [value].
final class BitConst extends BitExpr {
  /// Whether the bit is set.
  final bool value;

  /// A bit that is always [value].
  BitConst({required this.value});

  @override
  late final BitPolynomial polynomial = value ? _one : {};

  @override
  String _lean(String Function(BitExpr part) name) => '.const $value';

  @override
  List<BitExpr> get _parts => const [];
}

/// The inverse of a bit.
final class BitNot extends BitExpr {
  /// The bit inverted.
  final BitExpr of;

  /// The inverse of [of].
  BitNot(this.of);

  @override
  late final BitPolynomial polynomial = _plus(_one, of.polynomial, -BigInt.one);

  @override
  String _lean(String Function(BitExpr part) name) => '.not ${name(of)}';

  @override
  List<BitExpr> get _parts => [of];
}

/// The operation of a two-input gate.
enum BitGate {
  /// Both.
  and,

  /// Either.
  or,

  /// One and not the other.
  xor
}

/// A gate of two bits.
final class BitBinary extends BitExpr {
  /// What the gate computes.
  final BitGate gate;

  /// The first input.
  final BitExpr left;

  /// The second input.
  final BitExpr right;

  /// The [gate] of [left] and [right].
  BitBinary(this.gate, this.left, this.right);

  @override
  late final BitPolynomial polynomial = () {
    final both = _times(left.polynomial, right.polynomial);
    return switch (gate) {
      BitGate.and => both,
      BitGate.or =>
        _plus(_plus(left.polynomial, right.polynomial), both, -BigInt.one),
      BitGate.xor =>
        _plus(_plus(left.polynomial, right.polynomial), both, -BigInt.two),
    };
  }();

  @override
  String _lean(String Function(BitExpr part) name) =>
      '.${gate.name} ${name(left)} ${name(right)}';

  @override
  List<BitExpr> get _parts => [left, right];
}

/// Writes bits of built hardware as gates of chosen bits, by following each
/// back through connections, concatenations, slices, replications, shifts
/// by a constant, multiplexers, and AND, OR, XOR and NOT gates and
/// reductions.
class BitTracer {
  /// What each bit of each chosen or already followed signal is.
  final Map<Logic, List<BitExpr?>> _known = Map.identity();

  final BitExpr _clear = BitConst(value: false);
  final BitExpr _set = BitConst(value: true);

  /// A tracer that stops at the signals in [chosen], each of whose bits is
  /// what the entry gives.
  BitTracer(Map<Logic, List<BitExpr>> chosen) {
    for (final MapEntry(key: signal, value: bits) in chosen.entries) {
      _known[signal] = List.of(bits);
    }
  }

  /// How far a shift gate shifts, which must be a constant.
  int _amount(Module shift) {
    Logic? amount = shift.inputs.values.elementAt(1);
    while (amount != null && amount is! Const) {
      amount = amount.srcConnection;
    }
    if (amount == null) {
      throw RohdHclException('${shift.name} shifts by a signal.');
    }
    return amount.value.toInt();
  }

  /// What bit [index] of [signal] is.
  ///
  /// Throws a [RohdHclException] on reaching anything but a chosen signal,
  /// a constant, a connection, a concatenation, a slice, a replication, a
  /// shift by a constant, a multiplexer or a bitwise gate or reduction.
  BitExpr bit(Logic signal, [int index = 0]) {
    final cached = _known[signal]?[index];
    if (cached != null) {
      return cached;
    }
    final BitExpr found;
    final source = signal.srcConnection;
    final module = signal.isOutput ? signal.parentModule : null;
    Logic input(int which) => module!.inputs.values.elementAt(which);
    BitExpr reduced(BitGate gate) => [
          for (var i = 0; i < input(0).width; i++) bit(input(0), i)
        ].reduce((so, next) => BitBinary(gate, so, next));
    if (signal is Const) {
      found = signal.value[index] == LogicValue.one ? _set : _clear;
    } else if (source != null) {
      found = bit(source, index);
    } else if (module is Concat) {
      var first = 0;
      BitExpr? part;
      for (final input in module.inputs.values) {
        if (index < first + input.width) {
          part = bit(input, index - first);
          break;
        }
        first += input.width;
      }
      found = part!;
    } else if (module is BusSubset) {
      found = bit(
          module.original,
          module.startIndex <= module.endIndex
              ? module.startIndex + index
              : module.startIndex - index);
    } else if (module is ReplicationOp) {
      found = bit(input(0), index % input(0).width);
    } else if (module is LShift) {
      final from = index - _amount(module);
      found = from < 0 ? _clear : bit(input(0), from);
    } else if (module is RShift) {
      final from = index + _amount(module);
      found = from >= signal.width ? _clear : bit(input(0), from);
    } else if (module is ARShift) {
      final from = index + _amount(module);
      found = bit(input(0), from >= signal.width ? signal.width - 1 : from);
    } else if (module is Mux) {
      final control = bit(input(0));
      found = BitBinary(
          BitGate.or,
          BitBinary(BitGate.and, control, bit(input(2), index)),
          BitBinary(BitGate.and, BitNot(control), bit(input(1), index)));
    } else if (module is NotGate) {
      found = BitNot(bit(input(0), index));
    } else if (module is And2Gate) {
      found =
          BitBinary(BitGate.and, bit(input(0), index), bit(input(1), index));
    } else if (module is Or2Gate) {
      found = BitBinary(BitGate.or, bit(input(0), index), bit(input(1), index));
    } else if (module is Xor2Gate) {
      found =
          BitBinary(BitGate.xor, bit(input(0), index), bit(input(1), index));
    } else if (module is AndUnary) {
      found = reduced(BitGate.and);
    } else if (module is OrUnary) {
      found = reduced(BitGate.or);
    } else if (module is XorUnary) {
      found = reduced(BitGate.xor);
    } else {
      final from = module == null ? '' : ', an output of ${module.name}';
      throw RohdHclException('${signal.name}$from is not a chosen bit, a '
          'constant, a connection, a concatenation, a slice, a shift by a '
          'constant, a multiplexer or a bitwise gate.');
    }
    (_known[signal] ??= List.filled(signal.width, null))[index] = found;
    return found;
  }
}

/// Bits of hardware, each with a weight and written as gates of numbered
/// bits, and the polynomial in those bits that they are to add up to.
///
/// If [addsUp] holds, the weighted bits add up to [total] modulo two to the
/// [width] whatever the numbered bits are, so long as each of [given] is a
/// multiple of that: `RohdHcl.Spec.BitSumRecord.adds_up_given` in
/// `lean/RohdHcl/Spec/BitPolynomial.lean` proves that of every record.
/// The check compares polynomials, so it does not grow with the number of
/// values the bits can take.
class BitSumCertificate {
  /// How many numbered bits there are.
  final int count;

  /// The sum is taken modulo two to this.
  final int width;

  /// Each bit with its weight.
  final List<(BigInt weight, BitExpr bit)> bits;

  /// What the weighted bits are to add up to.
  final BitPolynomial total;

  /// What is known of the numbered bits by other means.
  final List<BitRelation> given;

  /// The Lean `RohdHcl.Spec.BitPoly` of [total], if it has a shorter form
  /// than its terms.
  final String? leanTotal;

  /// What each numbered bit is, for [failure].
  final List<String> _names;

  /// The certificate that [bits] add up to [total] modulo two to the
  /// [width], given that each of [given] is a multiple of that, where
  /// numbered bit `i` is described by entry `i` of [names].
  BitSumCertificate(
      {required this.width,
      required List<(BigInt weight, BitExpr bit)> bits,
      required BitPolynomial total,
      required List<String> names,
      List<BitRelation> given = const [],
      this.leanTotal})
      : count = names.length,
        bits = UnmodifiableListView(bits),
        total = UnmodifiableMapView(total),
        given = UnmodifiableListView(given),
        _names = names;

  /// The weighted bits less [total], and what each of [given] is taken
  /// times to cancel its bit.
  late final (BitPolynomial left, List<BitPolynomial> times) _reduced = () {
    var sum = <BigInt, BigInt>{};
    for (final (weight, bit) in bits) {
      sum = _plus(sum, bit.polynomial, weight);
    }
    sum = _plus(sum, total, -BigInt.one);
    final times = <BitPolynomial>[];
    for (final known in given) {
      final mask = BigInt.one << known.lead;
      final by = {
        for (final MapEntry(key: product, value: factor) in sum.entries)
          if (product & mask != BigInt.zero) product & ~mask: factor
      };
      sum = _plus(sum, _times(by, known.polynomial), -BigInt.one);
      times.add(by);
    }
    return (sum, times);
  }();

  /// What each of [given] is taken times.
  List<BitPolynomial> get givenTimes => _reduced.$2;

  /// What is left of the weighted bits less [total] and what is [given],
  /// as a polynomial with factors modulo two to the [width]: empty if they
  /// agree.
  late final BitPolynomial difference = () {
    final modulus = BigInt.one << width;
    return {
      for (final MapEntry(key: product, value: factor) in _reduced.$1.entries)
        if (factor % modulus != BigInt.zero) product: factor % modulus
    };
  }();

  /// Why the bits do not add up to [total], or `null` if they do.
  late final String? failure = () {
    for (final known in given) {
      if (known.unmet != null) {
        return known.unmet;
      }
    }
    if (difference.isEmpty) {
      return null;
    }
    final MapEntry(key: product, value: factor) = difference.entries.first;
    final modulus = BigInt.one << width;
    final less = factor > modulus >> 1;
    final of = [
      for (var index = 0; index < count; index++)
        if ((product >> index) & BigInt.one == BigInt.one) _names[index]
    ];
    final others =
        difference.length == 1 ? '' : ', among ${difference.length} such terms';
    return 'The bits add up to ${less ? modulus - factor : factor} '
        '${of.isEmpty ? '' : 'times ${of.join(' and ')} '}'
        '${less ? 'less' : 'more'} than they are to$others.';
  }();

  /// Whether the weighted bits add up to [total] as polynomials.
  bool get addsUp => failure == null;

  /// The Lean definitions of the gates under each namespace asked for, and
  /// the name each gate has there.
  final Map<String, (List<String> lines, Map<BitExpr, String> names)>
      _leanGates = {};

  (List<String> lines, Map<BitExpr, String> names) _gates(String name) =>
      _leanGates.putIfAbsent(name, () {
        final names = Map<BitExpr, String>.identity();
        final lines = <String>[];
        for (final (_, bit) in bits) {
          // Parts first, without recursion as deep as the gates are.
          final pending = [bit];
          while (pending.isNotEmpty) {
            final next = pending.last;
            final missing =
                next._parts.where((part) => !names.containsKey(part)).toList();
            if (missing.isNotEmpty) {
              pending.addAll(missing);
              continue;
            }
            pending.removeLast();
            if (!names.containsKey(next)) {
              final defined = '$name.e${names.length}';
              lines.add('def $defined : BitExpr := '
                  '${next._lean((part) => names[part]!)}');
              names[next] = defined;
            }
          }
        }
        return (lines, names);
      });

  /// The name that [toLean] with the same [name] gives entry [index] of
  /// [bits].
  String leanBit(String name, int index) => _gates(name).$2[bits[index].$2]!;

  /// A Lean definition named [name] of this as a
  /// `RohdHcl.Spec.BitSumRecord`, with each gate defined once in the
  /// namespace [name].
  String toLean(String name) {
    final (lines, names) = _gates(name);
    final listed = [
      for (final (weight, bit) in bits) '($weight, ${names[bit]})'
    ].join(', ');
    String terms(BitPolynomial polynomial) => '[${[
          for (final MapEntry(key: product, value: factor)
              in polynomial.entries)
            '($product, $factor)'
        ].join(', ')}]';
    String pair(int index) => '(${terms(givenTimes[index])}, '
        '${given[index].lean ?? terms(given[index].polynomial)})';
    final known = [
      for (var index = 0; index < given.length; index++) pair(index)
    ].join(',\n    ');
    return '${lines.join('\n')}\n'
        'def $name : BitSumRecord where\n'
        '  count := $count\n'
        '  width := $width\n'
        '  bits := [$listed]\n'
        '  total := ${leanTotal ?? terms(total)}\n'
        '${given.isEmpty ? '' : '  given := [\n    $known]\n'}';
  }
}
