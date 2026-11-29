// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// prefix_certificate.dart
// A record of how a prefix network is wired, and the check that makes it
// compute ordered prefixes for every associative operation.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:collection';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// How one wire of a prefix network is made: an input, or the operation
/// applied to two wires.
sealed class PrefixTerm {
  /// The first and last input that this wire combines, if every operation in
  /// it joins a run of consecutive inputs to the run that follows it, and
  /// `null` otherwise.
  ///
  /// A wire with a span has the value of its inputs combined in order, for
  /// any associative operation.
  (int first, int last)? get span;
}

/// An input of a prefix network.
final class PrefixInput extends PrefixTerm {
  /// The position of this input.
  final int index;

  /// Input [index].
  PrefixInput(this.index);

  @override
  (int first, int last)? get span => (index, index);

  @override
  String toString() => 'x$index';
}

/// The operation of a prefix network applied to two of its wires.
final class PrefixCombine extends PrefixTerm {
  /// The first argument of the operation, which is to hold the lower inputs.
  final PrefixTerm left;

  /// The second argument of the operation.
  final PrefixTerm right;

  /// The operation applied to [left] and [right].
  PrefixCombine(this.left, this.right);

  @override
  late final (int first, int last)? span = switch ((left.span, right.span)) {
    ((final first, final middle), (final next, final last))
        when middle + 1 == next =>
      (first, last),
    _ => null,
  };

  @override
  String toString() => '($left $right)';
}

/// How the outputs of a [ParallelPrefix] network are made from its inputs,
/// read from the network as built.
///
/// The record holds only which wires each use of the operation was given, so
/// it is the same for every operation and payload. If [isPrefix] holds, each
/// output is its inputs combined in order for any associative operation:
/// `RohdHcl.Spec.prefix_of_certified` in `lean/RohdHcl/Spec/PrefixNetwork.lean`
/// proves that of every network, at every size.
class PrefixCertificate {
  /// How each output is made, in output order.
  final List<PrefixTerm> outputs;

  /// How many times the operation is applied.
  final int operations;

  PrefixCertificate._(List<PrefixTerm> outputs, this.operations)
      : outputs = UnmodifiableListView(outputs);

  /// Records the network that [generator] builds on [count] inputs.
  ///
  /// The network is built on inputs and an operation with no logic of their
  /// own, so nothing is simulated.
  factory PrefixCertificate.of(
      ParallelPrefixGenerator<Logic> generator, int count) {
    late PrefixCertificate certificate;
    tracing<Logic>(generator, (built) => certificate = built)(
        [for (var i = 0; i < count; i++) Logic(name: 'x$i')],
        (left, right) => Logic(name: 'combined'));
    return certificate;
  }

  /// A generator that builds what [generator] builds, and gives [built] the
  /// record of each network as it is made.
  ///
  /// Pass the result wherever a generator is accepted to record the network
  /// inside a component. A network whose wires cannot be followed back to
  /// its inputs through connections alone throws a [RohdHclException].
  static ParallelPrefixGenerator<T> tracing<T extends Logic>(
          ParallelPrefixGenerator<T> generator,
          void Function(PrefixCertificate certificate) built) =>
      (inputs, operation) {
        final trace = _PrefixTrace(inputs);
        final network = generator(inputs, (left, right) {
          final result = operation(left, right);
          trace.combined(left, right, result);
          return result;
        });
        built(trace.certificate(network.val));
        return network;
      };

  /// Why this is not a prefix network, or `null` if it is one: output `i`
  /// spans inputs `0` through `i`.
  late final String? failure = () {
    for (final (i, term) in outputs.indexed) {
      final span = term.span;
      if (span != (0, i)) {
        final found = span == null
            ? 'combines inputs that are not consecutive runs in order'
            : 'combines inputs ${span.$1} through ${span.$2}';
        return 'Output $i $found, not inputs 0 through $i.';
      }
    }
    return null;
  }();

  /// Whether every output `i` spans inputs `0` through `i`.
  bool get isPrefix => failure == null;

  /// A Lean definition named [name] of [outputs] as a
  /// `List RohdHcl.Spec.PrefixTerm`, with each wire defined once in the
  /// namespace [name].
  String toLean(String name) {
    final names = Map<PrefixTerm, String>.identity();
    final lines = <String>[];
    String wire(PrefixTerm term) => names[term] ??= () {
          final made = switch (term) {
            PrefixInput(:final index) => 'PrefixTerm.input $index',
            PrefixCombine(:final left, :final right) =>
              'PrefixTerm.combine ${wire(left)} ${wire(right)}',
          };
          final wireName = '$name.w${names.length}';
          lines.add('def $wireName : PrefixTerm := $made');
          return wireName;
        }();
    final listed = outputs.map(wire).join(', ');
    return '${lines.join('\n')}\ndef $name : List PrefixTerm := [$listed]\n';
  }
}

/// The uses of the operation while one network is built.
class _PrefixTrace<T extends Logic> {
  /// The wire that each known signal is a part of, and which part.
  final Map<Logic, (Object wire, int part)> _parts = Map.identity();

  /// The arguments that made each result of the operation.
  final Map<Object, (T left, T right)> _arguments = Map.identity();

  /// The term of each wire resolved so far.
  final Map<Object, PrefixTerm> _terms = Map.identity();

  /// The results whose arguments are being resolved.
  final Set<Object> _resolving = Set.identity();

  _PrefixTrace(List<T> inputs) {
    for (final (index, input) in inputs.indexed) {
      final wire = Object();
      _terms[wire] = PrefixInput(index);
      _own(wire, input);
    }
  }

  static List<Logic> _leaves(Logic signal) =>
      signal is LogicStructure ? signal.leafElements : [signal];

  void _own(Object wire, Logic signal) {
    for (final (part, leaf) in _leaves(signal).indexed) {
      _parts[leaf] = (wire, part);
    }
  }

  /// Notes that the operation made [result] from [left] and [right].
  void combined(T left, T right, T result) {
    if (_leaves(result).any(_parts.containsKey)) {
      throw RohdHclException(
          'A prefix operation must return a signal of its own.');
    }
    final wire = Object();
    _arguments[wire] = (left, right);
    _own(wire, result);
  }

  /// The wire that [signal] is a connection of.
  Object _wireOf(Logic signal) {
    Object? found;
    for (final (part, leaf) in _leaves(signal).indexed) {
      Logic? at = leaf;
      final seen = Set<Logic>.identity();
      while (at != null && !_parts.containsKey(at) && seen.add(at)) {
        at = at.srcConnection;
      }
      final source = at == null ? null : _parts[at];
      if (source == null || source.$2 != part) {
        throw RohdHclException('${signal.name} of a prefix network is not a '
            'connection of an input or of a result of the operation.');
      }
      if (found != null && !identical(found, source.$1)) {
        throw RohdHclException('${signal.name} of a prefix network is '
            'connected to parts of more than one wire.');
      }
      found = source.$1;
    }
    return found ?? (throw RohdHclException('A prefix wire has no bits.'));
  }

  PrefixTerm _term(Object wire) =>
      _terms[wire] ??
      () {
        if (!_resolving.add(wire)) {
          throw RohdHclException('A prefix network has a cycle.');
        }
        final (left, right) = _arguments[wire]!;
        final term = PrefixCombine(_term(_wireOf(left)), _term(_wireOf(right)));
        _resolving.remove(wire);
        return _terms[wire] = term;
      }();

  /// The record of a network whose outputs are [outputs].
  PrefixCertificate certificate(List<T> outputs) => PrefixCertificate._(
      [for (final output in outputs) _term(_wireOf(output))],
      _arguments.length);
}
