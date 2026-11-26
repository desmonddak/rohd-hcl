// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// config_memory_port_arbiter.dart
// Configurator for a synchronous-memory port arbiter.
//
// 2026 September 22
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:collection';
import 'dart:math';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

/// A [Configurator] for [MemoryPortArbiter].
/// {@category Component Config}
class MemoryPortArbiterConfigurator extends Configurator {
  @override
  ComponentCategory get category => ComponentCategory.memory;

  /// Controls the number of logical read clients.
  final IntConfigKnob readClientCountKnob = IntConfigKnob(value: 2);

  /// Controls the number of logical write clients.
  final IntConfigKnob writeClientCountKnob = IntConfigKnob(value: 1);

  /// Controls the memory word width.
  final IntConfigKnob dataWidthKnob = IntConfigKnob(value: 8);

  /// Controls the memory address width.
  final IntConfigKnob addrWidthKnob = IntConfigKnob(value: 4);

  @override
  final String name = 'Synchronous Memory Port Arbiter';

  @override
  late final Map<String, ConfigKnob<dynamic>> knobs = UnmodifiableMapView({
    'Read Client Count': readClientCountKnob,
    'Write Client Count': writeClientCountKnob,
    'Data Width': dataWidthKnob,
    'Address Width': addrWidthKnob,
  });

  @override
  Module createModule() {
    final readClients = max(1, readClientCountKnob.value);
    final writeClients = max(0, writeClientCountKnob.value);
    final dataWidth = max(1, dataWidthKnob.value);
    final addrWidth = max(1, addrWidthKnob.value);
    return MemoryPortArbiter(
      clk: Logic(name: 'clk'),
      reset: Logic(name: 'reset'),
      readRequests: List.generate(readClients,
          (_) => ReadyAndValidInterface<Logic>(Logic(width: addrWidth))),
      readResponses: List.generate(readClients,
          (_) => ReadyAndValidInterface<Logic>(Logic(width: dataWidth))),
      writeRequests: List.generate(
          writeClients,
          (_) => ReadyAndValidInterface<MemoryWriteRequest>(
              MemoryWriteRequest(dataWidth: dataWidth, addrWidth: addrWidth))),
      dataWidth: dataWidth,
      addrWidth: addrWidth,
      depth: 1 << addrWidth,
      memoryFunctor: synchronousRegisterFileFunctor,
      maximumOutstandingReads: readClients,
    );
  }
}
