// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// wired_prefix.dart
// Prefix networks with wiring given by a function, including wrong ones,
// for tests of what a prefix certificate accepts and refuses.
//
// 2026 November 29
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:collection';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A prefix network whose outputs are whatever a function makes of its
/// inputs and operation.
class WiredPrefix extends ParallelPrefix<Logic> {
  final List<Logic> _outputs = [];

  @override
  List<Logic> get val => UnmodifiableListView(_outputs);

  /// A network named [name] whose outputs are what [wire] returns.
  WiredPrefix(
      List<Logic> inputs,
      Logic Function(Logic left, Logic right) operation,
      String name,
      List<Logic> Function(List<Logic> inputs,
              Logic Function(Logic left, Logic right) operation)
          wire)
      : super(inputs, name) {
    final ports = [
      for (final (i, input) in inputs.indexed)
        addInput('i$i', input, width: input.width)
    ];
    for (final (i, made) in wire(ports, operation).indexed) {
      _outputs.add(addOutput('o$i', width: made.width)..gets(made));
    }
  }
}

/// A ripple network that gives the operation its arguments the wrong way
/// round, which a commutative operation cannot show.
ParallelPrefix<Logic> swappedPrefix(List<Logic> inputs,
        Logic Function(Logic left, Logic right) operation) =>
    WiredPrefix(inputs, operation, 'swapped', (inputs, operation) {
      final outputs = [inputs.first];
      for (final input in inputs.skip(1)) {
        outputs.add(operation(input, outputs.last));
      }
      return outputs;
    });

/// A ripple network that combines each input after the first into its own
/// output twice, which an idempotent operation cannot show.
ParallelPrefix<Logic> repeatedPrefix(List<Logic> inputs,
        Logic Function(Logic left, Logic right) operation) =>
    WiredPrefix(inputs, operation, 'repeated', (inputs, operation) {
      final outputs = [inputs.first];
      var running = inputs.first;
      for (final input in inputs.skip(1)) {
        running = operation(running, input);
        outputs.add(operation(running, input));
      }
      return outputs;
    });

/// A ripple network whose outputs after the second leave out input zero.
ParallelPrefix<Logic> shortPrefix(List<Logic> inputs,
        Logic Function(Logic left, Logic right) operation) =>
    WiredPrefix(inputs, operation, 'short', (inputs, operation) {
      final outputs = [inputs.first];
      if (inputs.length > 1) {
        outputs.add(operation(inputs[0], inputs[1]));
        var running = inputs[1];
        for (final input in inputs.skip(2)) {
          running = operation(running, input);
          outputs.add(running);
        }
      }
      return outputs;
    });

/// The wrong networks, by name.
const wrongPrefixGenerators = <String, ParallelPrefixGenerator<Logic>>{
  'swapped': swappedPrefix,
  'repeated': repeatedPrefix,
  'short': shortPrefix,
};

/// The prefix networks of the library, by name.
const prefixGenerators = <String, ParallelPrefixGenerator<Logic>>{
  'Ripple': Ripple.new,
  'Sklansky': Sklansky.new,
  'KoggeStone': KoggeStone.new,
  'BrentKung': BrentKung.new,
};
