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

import 'package:crypto/crypto.dart';
import 'package:rohd/exploration.dart';
import 'package:yaml/yaml.dart';

import 'exploration_support.dart';

/// Where what is generated for the exploration is kept.
const _generated = '.dart_tool/rohd_exploration';

const _packageConfig = '.dart_tool/package_config.json';

String _digest(Iterable<File> files) => sha256.convert([
      for (final file in files) ...[
        ...utf8.encode(file.path),
        ...file.readAsBytesSync()
      ]
    ]).toString();

bool _current(String made, String from) {
  final note = File('$made.from');
  return File(made).existsSync() &&
      note.existsSync() &&
      note.readAsStringSync() == from;
}

void _run(List<String> command, String what) {
  final result = Process.runSync(Platform.resolvedExecutable, command);
  if (result.exitCode != 0) {
    throw StateError('$what failed:\n${result.stdout}${result.stderr}');
  }
}

/// Includes the actual code of editable dependencies, not just their version.
String _simulationSources(String program) {
  final config = File(_packageConfig);
  final packages =
      jsonDecode(config.readAsStringSync()) as Map<String, dynamic>;
  final lockFile = File('pubspec.lock');
  final lock = loadYaml(lockFile.readAsStringSync()) as YamlMap;
  final resolved = lock['packages'] as YamlMap;
  final sources = <File>[
    config,
    lockFile,
    File(program),
    File('$_generated/rohd_hcl_builders.g.dart'),
    File('tool/validation/exploration_support.dart'),
  ];
  for (final package
      in (packages['packages'] as List).cast<Map<String, dynamic>>()) {
    final descriptor = resolved[package['name']] as YamlMap?;
    // Hosted dependencies are pinned by the lock file. Workspace, path,
    // and SDK packages are read as source.
    if (descriptor != null && descriptor['source'] == 'hosted') {
      continue;
    }
    final root = package['rootUri'] as String;
    final library = config.absolute.uri
        .resolve(root.endsWith('/') ? root : '$root/')
        .resolve(package['packageUri'] as String);
    sources.addAll(Directory.fromUri(library)
        .listSync(recursive: true)
        .whereType<File>()
        .where((file) => file.path.endsWith('.dart')));
  }
  sources.sort((a, b) => a.path.compareTo(b.path));
  return sha256
      .convert(utf8.encode(jsonEncode([
        Platform.version,
        for (final file in sources)
          [file.path, sha256.convert(file.readAsBytesSync()).toString()],
      ])))
      .toString();
}

String _compiledWorker(String program, String sources) {
  final compiled = File('$_generated/explore_share.$sources.dill');
  if (!compiled.existsSync()) {
    stderr.writeln('Compiling the exploration worker.');
    final temporary = File('${compiled.path}.$pid.tmp');
    try {
      _run([
        'compile',
        'kernel',
        '-p',
        _packageConfig,
        '-o',
        temporary.path,
        program
      ], 'Compiling the exploration worker');
      temporary.renameSync(compiled.path);
    } finally {
      if (temporary.existsSync()) {
        temporary.deleteSync();
      }
    }
    final expired = DateTime.now().subtract(const Duration(days: 30));
    final worker = RegExp(r'^explore_share\.[a-f0-9]{64}\.dill$');
    for (final file in compiled.parent.listSync().whereType<File>()) {
      if (worker.hasMatch(file.uri.pathSegments.last) &&
          file.lastModifiedSync().isBefore(expired)) {
        file.deleteSync();
      }
    }
  }
  compiled.setLastModifiedSync(DateTime.now());
  return compiled.path;
}

/// Writes how to build each class of module in `lib`, apart from the
/// wrappers that the component configurators define for themselves, and a
/// program that explores them, and returns the program.
///
/// The generator, `tool/exploration/generate_builders.dart`, reads the
/// constructors from the source. It is run only when the source has
/// changed, and compiled only when it has. It is the same file as ROHD's,
/// kept here because a tool of another package cannot be imported.
String generateExploration() {
  final generator = File('tool/exploration/generate_builders.dart');
  const packages = _packageConfig;
  const builders = '$_generated/rohd_hcl_builders.g.dart';
  const compiled = '$_generated/generate_builders.dill';
  Directory(_generated).createSync(recursive: true);

  final tools = _digest([generator, File(packages)]);
  final sources = _digest([
    generator,
    File(packages),
    ...Directory('lib')
        .listSync(recursive: true)
        .whereType<File>()
        .where((file) => file.path.endsWith('.dart'))
        .toList()
      ..sort((a, b) => a.path.compareTo(b.path))
  ]);
  if (!_current(builders, sources)) {
    if (!_current(compiled, tools)) {
      stderr.writeln('Compiling the generator of signatures.');
      _run(
        ['compile', 'kernel', '-p', packages, '-o', compiled, generator.path],
        'Compiling the generator of signatures',
      );
      File('$compiled.from').writeAsStringSync(tools);
    }
    stderr.writeln('Reading the constructors of the classes of module.');
    _run([
      compiled,
      '--out',
      builders,
      '--what',
      'ROHD-HCL',
      '--exclude',
      '/component_config/',
      // Only compiled, and formatting it takes about a minute.
      '--no-format',
      'lib'
    ], 'Generating the signatures of the classes of module');
    File('$builders.from').writeAsStringSync(sources);
  }

  const program = '$_generated/explore_share.dart';
  const contents = '''
// Generated by tool/validation/explore.dart. Do not edit.
import '../../tool/validation/exploration_support.dart';
import 'rohd_hcl_builders.g.dart';

Future<void> main(List<String> arguments) =>
    exploreShare(arguments, signatures);
''';
  final file = File(program);
  if (!file.existsSync() || file.readAsStringSync() != contents) {
    file.writeAsStringSync(contents);
  }
  return program;
}

/// Explores the classes of module as [arguments] say, writes the reports,
/// and returns them. See [main] for the arguments.
Future<List<ComponentReport>> explore(List<String> arguments) async {
  var out = 'build/exploration';
  var jobs = (Platform.numberOfProcessors ~/ 2).clamp(1, 16);
  var stall = 600;
  var reuseStimulus = false;
  var reuseDiscovery = false;
  // What is passed on to each process.
  final passed = <String>[];
  for (var index = 0; index < arguments.length; index++) {
    switch (arguments[index]) {
      case '--out':
        out = arguments[++index];
      case '--jobs':
        jobs = int.parse(arguments[++index]);
      case '--stall':
        stall = int.parse(arguments[++index]);
      case '--reuse-stimulus':
        reuseStimulus = true;
      case '--reuse-discovery':
        reuseDiscovery = true;
      case '--budget' || '--elaboration' || '--skip':
        passed.addAll([arguments[index], arguments[++index]]);
      default:
        passed.add(arguments[index]);
    }
  }

  // Each process explores the classes that fall to it in turn, with one
  // Lean process of its own, and writes its reports where they are read
  // from here.
  var program = generateExploration();
  if (reuseStimulus || reuseDiscovery) {
    final sources = _simulationSources(program);
    passed.addAll([
      if (reuseStimulus) ...['--stimulus-code', sources],
      if (reuseDiscovery) ...['--discovery-code', sources],
    ]);
    program = _compiledWorker(program, sources);
  }
  final processes = await Future.wait([
    for (var index = 0; index < jobs; index++)
      Process.start(Platform.resolvedExecutable, [
        program,
        ...passed,
        '--share',
        '$index/$jobs',
        '--out',
        '$out/share_$index'
      ], environment: {
        'ROHD_LEAN_WORKERS': '1'
      })
  ]);
  // Each says which class it is on, and is given up on if it stays on one
  // for too long.
  final doing = List.filled(jobs, 'starting');
  final since = List.generate(jobs, (_) => DateTime.now());
  for (final (index, process) in processes.indexed) {
    process.stdout
        .transform(utf8.decoder)
        .transform(const LineSplitter())
        .listen((line) {
      if (line.startsWith(exploringPrefix)) {
        doing[index] = line.substring(exploringPrefix.length);
        since[index] = DateTime.now();
        stderr.writeln(doing[index]);
      }
    });
    process.stderr.listen(stderr.add);
  }
  final watchdog = Timer.periodic(const Duration(seconds: 5), (_) {
    for (var index = 0; index < jobs; index++) {
      if (DateTime.now().difference(since[index]).inSeconds > stall) {
        for (final process in processes) {
          process.kill(ProcessSignal.sigkill);
        }
        throw StateError('The exploration of ${doing[index]} had not '
            'finished after $stall s. Leave it out with --skip.');
      }
    }
  });
  final codes =
      await Future.wait([for (final process in processes) process.exitCode]);
  watchdog.cancel();
  if (codes.any((code) => code != 0)) {
    throw StateError('A share of the exploration failed: $codes');
  }

  final reports = ComponentReport.relate([
    for (var index = 0; index < jobs; index++)
      for (final report in jsonDecode(
              File('$out/share_$index/exploration.json').readAsStringSync())
          as List)
        ComponentReport.fromJson(report as Map<String, dynamic>)
  ]..sort((a, b) => a.name.compareTo(b.name)));
  for (var index = 0; index < jobs; index++) {
    Directory('$out/share_$index').deleteSync(recursive: true);
  }
  ComponentReport.write(reports, Directory(out),
      title: 'ROHD-HCL components explored');
  return reports;
}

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
/// - `--reuse-stimulus`: reuse the compiled worker and ROHD observations for
///   exact signature builds with unchanged code and RTL. Use only with fixed
///   external inputs.
/// - `--reuse-discovery`: reuse completed signature sweeps and the compiled
///   worker when their sources and settings match. Backend checks are separate.
///
/// With class names, only those are explored.
Future<void> main(List<String> arguments) async {
  final watch = Stopwatch()..start();
  final out = arguments.contains('--out')
      ? arguments[arguments.indexOf('--out') + 1]
      : 'build/exploration';
  final reports = await explore(arguments);
  stdout
    ..writeln(File('$out/README.md')
        .readAsStringSync()
        .split('\n## Components')
        .first)
    ..writeln('${reports.length} reports in $out, '
        '${watch.elapsed.inSeconds} s.');
  exit(0);
}
