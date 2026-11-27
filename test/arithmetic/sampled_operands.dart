// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// sampled_operands.dart
// Operand values for arithmetic tests whose components are proved correct
// on every input by the Lean checks in test/formal/hcl.
//
// 2026 November 25
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:math';

/// The values of a [width]-bit operand at which to simulate a component
/// that is proved correct for every value.
///
/// A proof covers every input of one configuration; simulation covers many
/// configurations, other simulators, and a run without Lean installed. For
/// that it needs the values where arithmetic changes behavior rather than
/// all of them: zero, one, the largest two, the top bit alone, and for
/// five bits or more every power of two and the value below it, which put
/// the leading one in every position. Operands of eight bits or more add
/// the two alternating patterns. [random] further values are drawn with
/// [seed].
///
/// Every value is returned for a width of two bits or less.
List<int> sampledOperands(int width, {int random = 0, int seed = 1}) {
  final max = (1 << width) - 1;
  if (width <= 2) {
    return [for (var value = 0; value <= max; value++) value];
  }
  final values = <int>{0, 1, max - 1, max, 1 << (width - 1)};
  if (width >= 5) {
    for (var bit = 1; bit < width; bit++) {
      values
        ..add(1 << bit)
        ..add((1 << bit) - 1);
    }
  }
  if (width >= 8) {
    var alternating = 0;
    for (var bit = 0; bit < width; bit += 2) {
      alternating |= 1 << bit;
    }
    values
      ..add(alternating)
      ..add(alternating ^ max);
  }
  final rng = Random(seed);
  final target = min(values.length + random, max + 1);
  while (values.length < target) {
    values.add(rng.nextInt(max + 1));
  }
  return values.toList()..sort();
}
