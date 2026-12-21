// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_parameter_space_test.dart
// Proves components across their parameters, widths included, and binds
// instances to those proofs.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 10))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'component_parameter_spaces.dart';

ShiftRegisterConfiguration _shift(int width, int depth,
        {bool structured = false,
        bool enable = false,
        bool reset = false,
        bool asyncReset = false,
        int? resetValue}) =>
    (
      width: width,
      structured: structured,
      depth: depth,
      enable: enable,
      reset: reset,
      asyncReset: asyncReset,
      resetValue: resetValue
    );

ReadyValidRegisterConfiguration _register(int width,
        {bool structured = false}) =>
    (width: width, structured: structured);

ElasticPipelineConfiguration _pipeline(int width, int depth,
        {bool structured = false, bool fallThrough = false}) =>
    (
      width: width,
      structured: structured,
      depth: depth,
      fallThrough: fallThrough
    );

/// Certifies each of [configurations], whose bindings are `LeanChecks`,
/// expecting all to be covered. Gives the certificates, or null where
/// Lean was needed and is missing.
Future<List<ParameterCertificate>?> _certified<C>(
    ParameterSpace<C> space, Iterable<C> configurations) async {
  final certificates = <ParameterCertificate>[];
  for (final configuration in configurations) {
    final certificate = await space.certify(configuration);
    if (certificate == null) {
      return null;
    }
    expect(certificate.covered, isTrue,
        reason: '$configuration: ${certificate.gap}');
    certificates.add(certificate);
    await Simulator.reset();
  }
  return certificates;
}

/// The bindings of [configurations], which are one structure if a
/// parameter that differs among them is covered symbolically.
Future<Set<String>> _structures<C>(
    ParameterSpace<C> space, Iterable<C> configurations) async {
  final structures = <String>{};
  for (final configuration in configurations) {
    structures.add(await space.structureOf(configuration));
    await Simulator.reset();
  }
  return structures;
}

/// Expects [space] to report each of [configurations] as a gap.
Future<void> _expectGaps<C>(
    ParameterSpace<C> space, Map<C, String> configurations) async {
  for (final MapEntry(key: configuration, value: region)
      in configurations.entries) {
    final certificate = await space.certify(configuration);
    expect(certificate!.covered, isFalse);
    expect(certificate.region, region);
    expect(certificate.gap, isNotEmpty);
  }
}

class _Pair extends LogicStructure {
  _Pair({String name = 'd'})
      : super([Logic(name: 'low', width: 3), Logic(name: 'high', width: 5)],
            name: name);

  @override
  _Pair clone({String? name}) => _Pair(name: name ?? this.name);
}

const _widths = [1, 2, 8, 64, 200];

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  group('ShiftRegister', () {
    test('a width does not change what is bound', () async {
      for (final (enable, reset) in [(false, false), (true, true)]) {
        expect(
            await _structures(shiftRegisterSpace, [
              for (final width in _widths)
                _shift(width, 3, enable: enable, reset: reset)
            ]),
            hasLength(1));
      }
    });

    test('every depth and set of ports is bound to the general theorems',
        () async {
      await _certified(shiftRegisterSpace, [
        for (final depth in [0, 1, 2, 3, 8, 33])
          for (final enable in [false, true])
            for (final reset in [false, true])
              _shift(8, depth, enable: enable, reset: reset),
      ]);
    });

    test('another width of a bound depth needs no further check', () async {
      final first = await _certified(
          shiftRegisterSpace, [_shift(8, 5, enable: true, reset: true)]);
      if (first == null) {
        return;
      }
      final others = await _certified(shiftRegisterSpace, [
        for (final width in [1, 13, 64, 512])
          _shift(width, 5, enable: true, reset: true),
      ]);
      expect(others!.map((certificate) => certificate.reused),
          everyElement(isTrue));
    });

    test('a register is not bound to another depth', () async {
      final wrong = await shiftRegisterBinding(_shift(8, 3), claimedDepth: 2);
      await wrong.expectRejected('.length = 2');
    });

    test('what is not proved is reported as a gap', () async {
      await _expectGaps(shiftRegisterSpace, {
        _shift(8, 3, reset: true, asyncReset: true): 'asynchronous reset',
        _shift(8, 3, reset: true, resetValue: 5):
            'reset to a value other than zero',
        _shift(8, 3, structured: true): 'structured payload',
        _shift(0, 3): 'no bits',
      });
    });
  });

  group('ReadyValidRegister', () {
    test('a width does not change what is bound', () async {
      expect(
          await _structures(readyValidRegisterSpace,
              [for (final width in _widths) _register(width)]),
          hasLength(1));
    });

    test('the stage is bound to the general theorems', () async {
      await _certified(readyValidRegisterSpace, [_register(8)]);
    });
  });

  group('ReadyValidElasticPipeline', () {
    test('a width does not change what is bound', () async {
      expect(
          await _structures(elasticPipelineSpace,
              [for (final width in _widths) _pipeline(width, 3)]),
          hasLength(1));
    });

    test('every depth is bound to the general theorems', () async {
      await _certified(elasticPipelineSpace, [
        for (final depth in [1, 2, 3, 8, 17]) _pipeline(8, depth),
      ]);
    });

    test('a pipeline is not bound to another depth', () async {
      final wrong =
          await elasticPipelineBinding(_pipeline(8, 3), claimedDepth: 2);
      await wrong.expectRejected('.length = 2');
    });

    test('what is not proved is reported as a gap', () async {
      await _expectGaps(elasticPipelineSpace, {
        _pipeline(8, 2, fallThrough: true): 'fall-through stages',
        _pipeline(8, 2, structured: true): 'structured payload',
        _pipeline(0, 2): 'no bits',
      });
    });
  });

  group('the boundaries of the proved regions are real', () {
    test('a structured payload is built to one layout', () async {
      final pipeline = ReadyValidElasticPipeline<_Pair>(
          clk: Logic(name: 'clk'),
          reset: Logic(name: 'reset'),
          upstream: ReadyValidInterface(_Pair()),
          downstream: ReadyValidInterface(_Pair()),
          depth: 3);
      await pipeline.build();
      final model = LeanModel(pipeline,
          synthesizer: LeanSynthesizer(
              library: 'RohdHcl', genericWidths: true, plainLocals: true));
      expect(model.topDefinition.widthParameters, isEmpty);
    });

    test('hardware of no bits has no model', () async {
      await expectLater(shiftRegisterBinding(_shift(0, 3)),
          throwsA(isA<LeanSynthesisException>()));
    });
  });

  test('every configuration is in one region', () {
    for (final width in [0, 1, 8]) {
      for (final structured in [false, true]) {
        for (final depth in [0, 1, 4]) {
          for (final enable in [false, true]) {
            for (final reset in [false, true]) {
              for (final asyncReset in [false, true]) {
                for (final resetValue in [null, 3]) {
                  expect(
                      shiftRegisterSpace.regionOf(_shift(width, depth,
                          structured: structured,
                          enable: enable,
                          reset: reset,
                          asyncReset: asyncReset,
                          resetValue: resetValue)),
                      isNotNull);
                }
              }
            }
          }
        }
        expect(
            readyValidRegisterSpace
                .regionOf(_register(width, structured: structured)),
            isNotNull);
        for (final fallThrough in [false, true]) {
          expect(
              elasticPipelineSpace.regionOf(_pipeline(width, 2,
                  structured: structured, fallThrough: fallThrough)),
              isNotNull);
        }
      }
    }
    // A pipeline needs a stage, so this is not one of its configurations.
    expect(elasticPipelineSpace.regionOf(_pipeline(8, 0)), isNull);
    expect(shiftRegisterSpace.describe(), contains('gap: asynchronous reset'));
  });
}
