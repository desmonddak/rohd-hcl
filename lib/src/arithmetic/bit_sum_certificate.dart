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
/// back through connections, concatenations, slices and one-bit AND, OR,
/// XOR and NOT gates.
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

  /// What bit [index] of [signal] is.
  ///
  /// Throws a [RohdHclException] on reaching anything but a chosen signal,
  /// a constant, a connection, a concatenation, a slice or a one-bit gate.
  BitExpr bit(Logic signal, [int index = 0]) {
    final cached = _known[signal]?[index];
    if (cached != null) {
      return cached;
    }
    final BitExpr found;
    final source = signal.srcConnection;
    final module = signal.isOutput ? signal.parentModule : null;
    BitExpr input(int which) => bit(module!.inputs.values.elementAt(which));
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
    } else if (signal.width == 1 && module is NotGate) {
      found = BitNot(input(0));
    } else if (signal.width == 1 && module is And2Gate) {
      found = BitBinary(BitGate.and, input(0), input(1));
    } else if (signal.width == 1 && module is Or2Gate) {
      found = BitBinary(BitGate.or, input(0), input(1));
    } else if (signal.width == 1 && module is Xor2Gate) {
      found = BitBinary(BitGate.xor, input(0), input(1));
    } else {
      final from = module == null ? '' : ', an output of ${module.name}';
      throw RohdHclException('${signal.name}$from is not a chosen bit, a '
          'constant, a connection, a concatenation, a slice or a one-bit '
          'gate.');
    }
    (_known[signal] ??= List.filled(signal.width, null))[index] = found;
    return found;
  }
}

/// Bits of hardware, each with a weight and written as gates of numbered
/// bits, and the polynomial in those bits that they are to add up to.
///
/// If [addsUp] holds, the weighted bits add up to [total] modulo two to the
/// [width] whatever the numbered bits are: `RohdHcl.Spec.BitSumRecord.adds_up`
/// in `lean/RohdHcl/Spec/BitPolynomial.lean` proves that of every record.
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

  /// What each numbered bit is, for [failure].
  final List<String> _names;

  /// The certificate that [bits] add up to [total] modulo two to the
  /// [width], where numbered bit `i` is described by entry `i` of [names].
  BitSumCertificate(
      {required this.width,
      required List<(BigInt weight, BitExpr bit)> bits,
      required BitPolynomial total,
      required List<String> names})
      : count = names.length,
        bits = UnmodifiableListView(bits),
        total = UnmodifiableMapView(total),
        _names = names;

  /// What is left of the weighted bits less [total], as a polynomial with
  /// factors modulo two to the [width]: empty if they agree.
  late final BitPolynomial difference = () {
    var sum = <BigInt, BigInt>{};
    for (final (weight, bit) in bits) {
      sum = _plus(sum, bit.polynomial, weight);
    }
    sum = _plus(sum, total, -BigInt.one);
    final modulus = BigInt.one << width;
    return {
      for (final MapEntry(key: product, value: factor) in sum.entries)
        if (factor % modulus != BigInt.zero) product: factor % modulus
    };
  }();

  /// Why the bits do not add up to [total], or `null` if they do.
  late final String? failure = () {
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
    final terms = [
      for (final MapEntry(key: product, value: factor) in total.entries)
        '($product, $factor)'
    ].join(', ');
    return '${lines.join('\n')}\n'
        'def $name : BitSumRecord where\n'
        '  count := $count\n'
        '  width := $width\n'
        '  bits := [$listed]\n'
        '  total := [$terms]\n';
  }
}
