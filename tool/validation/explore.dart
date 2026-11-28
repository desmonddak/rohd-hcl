// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// explore.dart
// Explores every class of module in ROHD-HCL with nothing but the classes,
// and writes a report on each.
//
// 2026 November 27
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'dart:async';
import 'dart:convert';
import 'dart:io';

import 'package:rohd/exploration.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:rohd_hcl/src/component_config/components/component_registry.dart';

/// The classes of module that ROHD-HCL declares, apart from the wrappers
/// that the component configurators define for themselves.
List<ModuleSignature> hclSignatures() => ModuleSignature.inPackage('rohd_hcl',
    include: (library) => !library.path.contains('/component_config/'));

/// An explorer for ROHD-HCL, whose constructors reject what they do not
/// support with a [RohdHclException].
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
            error is RohdHclException || error is RohdException,
        progress: progress);

/// An instance of each configurable component as its configurator makes it
/// by default, for the classes that cannot be built from their signatures.
Map<String, Module Function()> hclExamples() => {
      for (final configurator in componentRegistry)
        'configurator "${configurator.name}"': configurator.createModule
    };

/// What a process exploring a share of the classes writes before the name
/// of each as it begins.
const _exploring = 'exploring: ';

/// Usage: `dart run tool/validation/explore.dart [options] [Class ...]`
///
/// - `--out DIRECTORY`: where the reports go (default `build/exploration`).
/// - `--budget SECONDS`: time for the checks of a class that are not known
///   from an earlier run (default 10).
/// - `--elaboration SECONDS`: the most time for building configurations
///   of a class (default 10). Most classes reach the number of
///   configurations tried first, and are then explored alike in every run.
/// - `--jobs NUMBER`: how many processes share the classes (default half
///   the processors).
/// - `--skip CLASS`: leave a class out. May be given more than once.
/// - `--stall SECONDS`: how long one class may take before the exploration
///   is given up (default 600). Building or simulating a module cannot be
///   interrupted from within, so a class that never finishes is named and
///   has to be skipped.
/// - `--no-lean`, `--no-systemverilog`: leave out a comparison.
///
/// With class names, only those are explored.
Future<void> main(List<String> arguments) async {
  var out = 'build/exploration';
  var budget = 10.0;
  var elaboration = 10.0;
  var jobs = (Platform.numberOfProcessors ~/ 2).clamp(1, 16);
  var stall = 600;
  final skip = <String>{};
  var lean = true;
  var systemVerilog = true;
  // Which of how many shares of the classes this process explores.
  (int, int)? share;
  final only = <String>{};
  for (var index = 0; index < arguments.length; index++) {
    switch (arguments[index]) {
      case '--out':
        out = arguments[++index];
      case '--budget':
        budget = double.parse(arguments[++index]);
      case '--elaboration':
        elaboration = double.parse(arguments[++index]);
      case '--jobs':
        jobs = int.parse(arguments[++index]);
      case '--skip':
        skip.add(arguments[++index]);
      case '--stall':
        stall = int.parse(arguments[++index]);
      case '--share':
        final parts = arguments[++index].split('/').map(int.parse).toList();
        share = (parts[0], parts[1]);
      case '--no-lean':
        lean = false;
      case '--no-systemverilog':
        systemVerilog = false;
      default:
        only.add(arguments[index]);
    }
  }

  final watch = Stopwatch()..start();
  final signatures = [
    for (final signature in hclSignatures())
      if ((only.isEmpty || only.contains(signature.name)) &&
          !skip.contains(signature.name))
        signature
  ];
  final List<ComponentReport> reports;
  if (share == null && jobs > 1 && signatures.length > 1) {
    // Each process explores the classes that fall to it in turn, with one
    // Lean process of its own, and writes its reports where they are read
    // from here.
    final shares = signatures.length < jobs ? signatures.length : jobs;
    final processes = await Future.wait([
      for (var index = 0; index < shares; index++)
        Process.start(Platform.resolvedExecutable, [
          ...Platform.executableArguments,
          Platform.script.toFilePath(),
          ...arguments,
          '--share',
          '$index/$shares',
          '--out',
          '$out/share_$index'
        ], environment: {
          'ROHD_LEAN_WORKERS': '1'
        })
    ]);
    // Each says which class it is on, and is given up on if it stays on
    // one for too long.
    final doing = List.filled(shares, 'starting');
    final since = List.generate(shares, (_) => DateTime.now());
    for (final (index, process) in processes.indexed) {
      process.stdout
          .transform(utf8.decoder)
          .transform(const LineSplitter())
          .listen((line) {
        if (line.startsWith(_exploring)) {
          doing[index] = line.substring(_exploring.length);
          since[index] = DateTime.now();
          stderr.writeln(doing[index]);
        }
      });
      process.stderr.listen(stderr.add);
    }
    final watchdog = Timer.periodic(const Duration(seconds: 5), (_) {
      for (var index = 0; index < shares; index++) {
        if (DateTime.now().difference(since[index]).inSeconds > stall) {
          stderr.writeln('The exploration of ${doing[index]} had not '
              'finished after $stall s. Leave it out with --skip.');
          for (final process in processes) {
            process.kill(ProcessSignal.sigkill);
          }
          exit(1);
        }
      }
    });
    final codes =
        await Future.wait([for (final process in processes) process.exitCode]);
    watchdog.cancel();
    if (codes.any((code) => code != 0)) {
      stderr.writeln('A share of the exploration failed: $codes');
      exit(1);
    }
    reports = ComponentReport.relate([
      for (var index = 0; index < shares; index++)
        for (final report in jsonDecode(
                File('$out/share_$index/exploration.json').readAsStringSync())
            as List)
          ComponentReport.fromJson(report as Map<String, dynamic>)
    ]..sort((a, b) => a.name.compareTo(b.name)));
    for (var index = 0; index < shares; index++) {
      Directory('$out/share_$index').deleteSync(recursive: true);
    }
  } else {
    reports = await hclExplorer(
            elaboration: Duration(milliseconds: (elaboration * 1000).round()),
            budget: Duration(milliseconds: (budget * 1000).round()),
            lean: lean,
            systemVerilog: systemVerilog,
            progress: share == null
                ? stderr.writeln
                : (name) => stdout.writeln('$_exploring$name'))
        .explore([
      for (final (index, signature) in signatures.indexed)
        if (share == null || index % share.$2 == share.$1) signature
    ], examples: hclExamples());
  }
  final index = ComponentReport.write(reports, Directory(out),
      title: 'ROHD-HCL components explored');
  if (share == null) {
    stdout
      ..writeln(index.readAsStringSync().split('\n## Components').first)
      ..writeln('${reports.length} reports in $out, '
          '${watch.elapsed.inSeconds} s.');
  }
  exit(0);
}
