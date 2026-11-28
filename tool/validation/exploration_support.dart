// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// exploration_support.dart
// What is particular to ROHD-HCL in exploring its classes of module, and
// the work of one process that explores a share of them.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:io';

import 'package:rohd/exploration.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:rohd_hcl/src/component_config/components/component_registry.dart';

/// What a process exploring a share of the classes writes before the name
/// of each as it begins.
const exploringPrefix = 'exploring: ';

/// An explorer for ROHD-HCL. Its constructors reject what they do not
/// support with an [ArgumentError], which says that an argument is at
/// fault, or with a [RohdHclException].
Explorer hclExplorer(
        {Duration elaboration = const Duration(seconds: 10),
        Duration budget = const Duration(seconds: 10),
        bool lean = true,
        bool systemVerilog = true,
        void Function(String name)? progress}) =>
    Explorer(
        elaboration: elaboration,
        budget: budget,
        lean: lean,
        systemVerilog: systemVerilog,
        leanLibrary: 'RohdHcl',
        isRejection: (error) =>
            Explorer.rejects(error) || error is RohdHclException,
        progress: progress);

/// An instance of each configurable component as its configurator makes it
/// by default, for the classes that cannot be built from their signatures.
Map<String, Module Function()> hclExamples() => {
      for (final configurator in componentRegistry)
        'configurator "${configurator.name}"': configurator.createModule
    };

/// Explores the share of [signatures] that [arguments] name, and writes a
/// report on each. This is what each of the processes that
/// `tool/validation/explore.dart` starts does, with the signatures that
/// were generated for it; see there for the arguments.
Future<void> exploreShare(
    List<String> arguments, List<ModuleSignature> signatures) async {
  late String out;
  var budget = 10.0;
  var elaboration = 10.0;
  var lean = true;
  var systemVerilog = true;
  String? simulationSources;
  String? discoverySources;
  var share = (0, 1);
  final skip = <String>{};
  final only = <String>{};
  for (var index = 0; index < arguments.length; index++) {
    switch (arguments[index]) {
      case '--out':
        out = arguments[++index];
      case '--budget':
        budget = double.parse(arguments[++index]);
      case '--elaboration':
        elaboration = double.parse(arguments[++index]);
      case '--share':
        final parts = arguments[++index].split('/').map(int.parse).toList();
        share = (parts[0], parts[1]);
      case '--skip':
        skip.add(arguments[++index]);
      case '--no-lean':
        lean = false;
      case '--no-systemverilog':
        systemVerilog = false;
      case '--stimulus-code':
        simulationSources = arguments[++index];
      case '--discovery-code':
        discoverySources = arguments[++index];
      default:
        only.add(arguments[index]);
    }
  }

  final wanted = [
    for (final signature in signatures)
      if ((only.isEmpty || only.contains(signature.name)) &&
          !skip.contains(signature.name))
        signature
  ];
  final reports = await hclExplorer(
      elaboration: Duration(milliseconds: (elaboration * 1000).round()),
      budget: Duration(milliseconds: (budget * 1000).round()),
      lean: lean,
      systemVerilog: systemVerilog,
      progress: (name) => stdout.writeln('$exploringPrefix$name')).explore([
    for (final (index, signature) in wanted.indexed)
      if (index % share.$2 == share.$1) signature
  ],
      examples: hclExamples(),
      simulationSources: simulationSources,
      discoverySources: discoverySources);
  ComponentReport.write(reports, Directory(out));
  exit(0);
}
