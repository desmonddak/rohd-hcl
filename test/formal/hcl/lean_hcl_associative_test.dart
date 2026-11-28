// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_associative_test.dart
// Checks legacy CAM and modern associative RTL against the same table laws.
//
// 2026 November 28
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

// Keep the migration proof for the legacy API without using it in new RTL.
// ignore_for_file: deprecated_member_use_from_same_package

@Timeout(Duration(minutes: 5))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

const _keyWidth = 3;
const _imports = ['RohdHcl.Spec.Associative'];
const _opens = ['RohdHcl.Spec.Associative'];
const _lookupDefinitions = [
  'Priority.firstToLast',
  'selectedIndex',
  'hit',
  'List.zipIdx_cons',
  'List.zipIdx_nil',
  'List.foldr_cons',
  'List.foldr_nil',
  'List.any_cons',
  'List.any_nil',
  'id',
];

Cam<Logic> _legacy(int entries, int ports) => Cam<Logic>(
  Logic(),
  Logic(),
  [for (var p = 0; p < ports; p++) TagInterface(widthFor(entries), _keyWidth)],
  [for (var p = 0; p < ports; p++) TagInterface(widthFor(entries), _keyWidth)],
  numEntries: entries,
  enableValidTracking: true,
);

ParallelAssociativeMemory _parallel(
  int entries,
  int ports, {
  required AssociativeMatchSelection selection,
  required AssociativeUpdateCollisionPolicy collision,
}) {
  final indexWidth = widthFor(entries);
  return ParallelAssociativeMemory(
    clk: Logic(),
    reset: Logic(),
    updates: [
      for (var p = 0; p < ports; p++)
        TypedAssociativeUpdatePortInterface(
          Logic(width: _keyWidth),
          indexWidth: indexWidth,
        ),
    ],
    lookups: [
      for (var p = 0; p < ports; p++)
        TypedAssociativeLookupPortInterface(
          Logic(width: _keyWidth),
          indexWidth: indexWidth,
          matchEntryCount: entries,
        ),
    ],
    entryCount: entries,
    sideReadRequest: AssociativeIndexedSideReadRequest(indexWidth: indexWidth),
    enableValidTracking: true,
    contract: AssociativeMemoryContract(
      lookupLatency: 0,
      updateLatency: 0,
      duplicateKeyPolicy: AssociativeDuplicateKeyPolicy.allow,
      matchSelection: selection,
      resultShape: AssociativeResultShape.matchVectorAndSelectedIndex,
      lookupUpdatePolicy: AssociativeLookupUpdatePolicy.lookupAfterUpdate,
      updateCollisionPolicy: collision,
      resetBehavior: AssociativeMemoryResetBehavior.clearValidity,
      implementationKind: AssociativeMemoryImplementationKind.synthesizable,
    ),
  );
}

Future<LeanModel> _model(
  Module memory,
  String name, {
  bool fourState = false,
}) async {
  await memory.build();
  return LeanModel(
    memory,
    synthesizer: LeanSynthesizer(
      library: 'RohdHcl',
      plainLocals: true,
      fourState: fourState,
      invalidConstantsAsZero: !fourState,
    ),
    name: name,
  );
}

/// Projects the generated registers and ports onto the shared table contract
/// and proves the transition and observations against that contract.
String _certify(LeanModel model) {
  final top = model.topName;
  final module = model.top;
  final (entries, updates, lookups, collision, selection) = switch (module) {
    Cam<Logic>() => (
      module.numEntries,
      module.numWrites,
      module.numLookups,
      '.highest',
      '.lowest',
    ),
    ParallelAssociativeMemory() => (
      module.entryCount,
      module.numUpdates,
      module.numLookups,
      module.contract.updateCollisionPolicy ==
              AssociativeUpdateCollisionPolicy.highestPortWins
          ? '.highest'
          : '.lowest',
      module.contract.matchSelection == AssociativeMatchSelection.highestIndex
          ? '.highest'
          : '.lowest',
    ),
    _ => throw ArgumentError('Expected CAM or parallel associative RTL.'),
  };
  final legacy = module is Cam<Logic>;
  final addressWidth = widthFor(entries);
  final countWidth = module.outputs['valid_count']!.width;
  final keyField = legacy ? 'd0_' : '${module.name}_storedKey_';
  final validField = legacy ? 'valid_' : '${module.name}_entryValid_';
  final write = legacy ? 'wr' : 'update';
  final address = legacy ? 'idx' : 'index';
  final key = legacy ? 'tag' : 'key';
  final validity = legacy ? 'hit' : 'entryValid';
  final view = '($top.table s)';
  final out = '($top.cycleIn s i).out';
  const specStep = 'RohdHcl.Spec.Associative.step';
  final definitions = [
    '$top.stepIn',
    '$top.cycleIn',
    '$top.table',
    '$top.requests',
    '$top.refStep',
    specStep,
    'Entry.write',
    'matchBits',
    ..._lookupDefinitions,
    'mask',
    'count',
    'sideRead',
    'List.map_cons',
    'List.map_nil',
    'List.reverse_cons',
    'List.reverse_nil',
    'List.append_assoc',
    'List.nil_append',
    'List.cons_append',
    'List.foldl_cons',
    'List.foldl_nil',
    'List.cons.injEq',
    'Entry.mk.injEq',
  ];
  String proof({int? lookup}) => model.bvDecideTactic(
    specifications: [...definitions, if (lookup != null) '$top.bits_$lookup'],
  );
  String update(int p) =>
      '{ enable := i.${write}_en_$p, address := i.${write}_${address}_$p,\n'
      '     entry := { key := i.${write}_${key}_$p, '
      'valid := i.${write}_${validity}_$p } }';
  return '''
def $top.table (s : $top.State) : List (Entry $_keyWidth) :=
  [${[for (var e = 0; e < entries; e++) '{ key := s.$keyField$e, valid := s.$validField$e }'].join(',\n   ')}]

def $top.requests (i : $top.In) : List (Update $addressWidth $_keyWidth) :=
  [${List.generate(updates, update).join(',\n   ')}]

def $top.refStep (table : List (Entry $_keyWidth)) (i : $top.In) :=
  $specStep $collision i.reset ($top.requests i) table

theorem $top.stepRefines (s : $top.State) (i : $top.In) :
    $top.table ($top.stepIn s i) = $top.refStep $view i := by
  ${proof()}

theorem $top.traceRefines (s : $top.State) (inputs : List $top.In) :
    $top.table ($top.runState s inputs) = inputs.foldl $top.refStep $view := by
  symm
  exact List.foldl_hom $top.table (fun s i => ($top.stepRefines s i).symm)

${[for (var p = 0; p < lookups; p++) '''
def $top.bits_$p (s : $top.State) (i : $top.In) : List Bool :=
  matchBits ${legacy ? '1#1' : 'i.lookup_en_$p'} i.lookup_${key}_$p $view

theorem $top.lookup_$p (s : $top.State) (i : $top.In) :
    $out.lookup_hit_$p = hit ($top.bits_$p s i) ∧
    $out.lookup_${address}_$p = selectedIndex $selection ($top.bits_$p s i)${legacy ? '' : ' ∧\n    $out.lookup_matchVector_$p = mask $entries ($top.bits_$p s i)'} := by
  ${proof(lookup: p)}
'''].join('\n')}

theorem $top.tracking (s : $top.State) (i : $top.In) :
    $out.valid_count = count $countWidth $view ∧
    $out.empty = BitVec.ofBool (count $countWidth $view == 0) ∧
    $out.full = BitVec.ofBool (count $countWidth $view == $entries#$countWidth)${legacy ? '' : ' ∧\n    $out.valid_mask = mask $entries ($view.map fun e => e.valid == 1)'} := by
  ${proof()}

${legacy ? '' : '''
theorem $top.indexedRead (s : $top.State) (i : $top.In) :
    $out.side_read_key = sideRead Entry.key i.side_read_index $view ∧
    $out.side_read_valid = sideRead Entry.valid i.side_read_index $view := by
  ${proof()}
'''}
''';
}

/// Migration uses the proven laws rather than unfolding either state machine.
String _migration(LeanModel old, LeanModel modern, int lookups) {
  final cam = old.topName;
  final table = modern.topName;
  return '''
theorem migration_step (s : $cam.State) (t : $table.State)
    (i : $cam.In) (j : $table.In)
    (state : $cam.table s = $table.table t)
    (writes : $cam.requests i = $table.requests j) (reset : i.reset = j.reset) :
    $cam.table ($cam.stepIn s i) = $table.table ($table.stepIn t j) := by
  simp only [$cam.stepRefines, $table.stepRefines, $cam.refStep, $table.refStep,
    state, writes, reset]

${[for (var p = 0; p < lookups; p++) '''
theorem migration_lookup_$p (s : $cam.State) (t : $table.State)
    (i : $cam.In) (j : $table.In)
    (state : $cam.table s = $table.table t)
    (query : i.lookup_tag_$p = j.lookup_key_$p) (enable : j.lookup_en_$p = 1#1) :
    ($cam.cycleIn s i).out.lookup_hit_$p = ($table.cycleIn t j).out.lookup_hit_$p ∧
    ($cam.cycleIn s i).out.lookup_idx_$p = ($table.cycleIn t j).out.lookup_index_$p := by
  have ⟨oldHit, oldIndex⟩ := $cam.lookup_$p s i
  have ⟨newHit, newIndex, _⟩ := $table.lookup_$p t j
  constructor <;> simp only [oldHit, oldIndex, newHit, newIndex, $cam.bits_$p, $table.bits_$p,
    state, query, enable]
'''].join('\n')}
''';
}

/// One four-state tick that writes and looks up the same unknown key.
String _unknownWrite(LeanModel model, {required bool legacy}) {
  final prefix = legacy ? 'wr' : 'update';
  final key = legacy ? 'tag' : 'key';
  final values = {
    '${prefix}_en_0': '(Rohd.LV.ofBV 1#1)',
    '${prefix}_${legacy ? 'hit' : 'entryValid'}_0': '(Rohd.LV.ofBV 1#1)',
    '${prefix}_${key}_0': 'Rohd.LV.allX $_keyWidth',
    'lookup_${key}_0': 'Rohd.LV.allX $_keyWidth',
    'lookup_en_0': '(Rohd.LV.ofBV 1#1)',
  };
  final fields = model.topDefinition.result.inputIdentifiers;
  final assignments = model.top.inputs.entries.map((port) {
    final value = values[port.key] ?? 'Rohd.LV.ofBV 0#${port.value.width}';
    return '${fields[port.key]!} := $value';
  });
  return '{ ${assignments.join(', ')} }';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  for (final (entries, ports) in [(1, 1), (3, 2)]) {
    test('$entries-entry CAM migration preserves enabled known-bit lookup '
        'and indexed updates', () async {
      final cam = await _model(_legacy(entries, ports), 'LegacyCamE$entries');
      final parallel = await _model(
        _parallel(
          entries,
          ports,
          selection: AssociativeMatchSelection.lowestIndex,
          collision: AssociativeUpdateCollisionPolicy.highestPortWins,
        ),
        'ParallelE$entries',
      );
      await (LeanChecks()..add(
            cam,
            '''
${_certify(cam)}
${_certify(parallel)}
${_migration(cam, parallel, ports)}
''',
            others: [parallel],
            imports: _imports,
            opens: _opens,
          ))
          .run();
    });
  }

  test(
    'parallel RTL also meets the reversed lookup and collision priorities',
    () async {
      final model = await _model(
        _parallel(
          3,
          2,
          selection: AssociativeMatchSelection.highestIndex,
          collision: AssociativeUpdateCollisionPolicy.lowestPortWins,
        ),
        'ParallelReversed',
      );
      await (LeanChecks()
            ..add(model, _certify(model), imports: _imports, opens: _opens))
          .run();
    },
  );

  test(
    'legacy lookup uses four-state identity, not logical equality',
    () async {
      const entries = 3;
      final old = await _model(
        _legacy(entries, 1),
        'LegacyExact',
        fourState: true,
      );
      final modern = await _model(
        _parallel(
          entries,
          1,
          selection: AssociativeMatchSelection.lowestIndex,
          collision: AssociativeUpdateCollisionPolicy.highestPortWins,
        ),
        'ParallelLogical',
        fourState: true,
      );
      final c = old.topName;
      final p = modern.topName;
      final bits = List.generate(
        entries,
        (index) =>
            '(Rohd.LV.isTrue s.valid_$index && '
            'Rohd.LV.same s.d0_$index i.lookup_tag_0)',
      ).join(', ');
      final proof = old.bvDecideTactic(
        specifications: [
          '$c.cycleIn',
          '$c.exactMatches',
          ..._lookupDefinitions,
        ],
      );
      await (LeanChecks()..add(
            old,
            '''
def $c.exactMatches (s : $c.State) (i : $c.In) : List Bool :=
  [$bits]

theorem $c.exactLookup (s : $c.State) (i : $c.In) :
    ($c.cycleIn s i).out.lookup_hit_0 = Rohd.LV.ofBV (hit ($c.exactMatches s i)) ∧
    ($c.cycleIn s i).out.lookup_idx_0 =
      Rohd.LV.ofBV (selectedIndex .lowest ($c.exactMatches s i)) := by
  $proof

def camWrite : $c.In := ${_unknownWrite(old, legacy: true)}
def parallelWrite : $p.In := ${_unknownWrite(modern, legacy: false)}
def camClear := $c.stepIn $c.init { camWrite with reset := Rohd.LV.ofBV 1#1 }
def parallelClear := $p.stepIn $p.init { parallelWrite with reset := Rohd.LV.ofBV 1#1 }
#guard Rohd.LV.same
  ($c.cycleIn ($c.stepIn camClear camWrite) camWrite).out.lookup_hit_0 (Rohd.LV.ofBV 1#1)
#guard Rohd.LV.same
  ($p.cycleIn ($p.stepIn parallelClear parallelWrite) parallelWrite).out.lookup_hit_0 (Rohd.LV.allX 1)
''',
            others: [modern],
            imports: _imports,
            opens: _opens,
          ))
          .run();
    },
  );
}
