// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_cache_test.dart
// Proves blocking cache behavior by composing its child contracts.
//
// 2026 November 28
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 5))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

const _keyWidth = 2;
const _dataWidth = 3;
const _ways = 2;
const _spec = 'RohdHcl.Spec.BlockingCache';

Future<LeanModel> _model(CacheReadDuringFill mode) async {
  final cache = Cache<Logic>.fullyAssociative(
    clk: Logic(),
    reset: Logic(),
    lookup: CacheLookupPort(
        addressWidth: _keyWidth, dataSchema: Logic(width: _dataWidth)),
    fill: CacheFillPort(
        addressWidth: _keyWidth, dataSchema: Logic(width: _dataWidth)),
    entryCount: _ways,
    readDuringFill: mode,
  );
  await cache.build();
  return LeanModel(cache,
      synthesizer: LeanSynthesizer(
          library: 'RohdHcl', plainLocals: true, invalidConstantsAsZero: true),
      name: 'Cache_${mode.name}');
}

/// Read-before-write, reset, and addressed write/frame laws of the data store.
String _certifyData(LeanModel model, RegisterFile<Logic> module) {
  final data = model.definitionNameOf(module);
  final ports = leanCyclePorts(model, module);
  final binders = '(s : $data.State) ${ports.binders}';
  final cycle = '($data.cycle s ${ports.args})';
  final read = leanMemoryRead(data, module.inputs, 's', 'way');
  final proof = model.bvDecideTactic(specifications: ['$data.atWay']);
  return '''
def $data.atWay (s : $data.State) (way : BitVec 1) : BitVec $_dataWidth :=
  $read

theorem $data.reads $binders :
    $cycle.out.rd_data_0 = (if rd_en_0 = 1 then $data.atWay s rd_addr_0 else 0) ∧
    $cycle.out.rd_data_1 = (if rd_en_1 = 1 then $data.atWay s rd_addr_1 else 0) := by
  $proof

theorem $data.writes $binders (way : BitVec 1) :
    $data.atWay $cycle.next way =
      (if reset = 1 then 0
       else if wr_en_0 = 1 ∧ wr_addr_0 = way then wr_data_0 else $data.atWay s way) := by
  $proof
''';
}

/// Proves the single-allocation policy on arbitrary validity and eligibility,
/// including an empty mask and an offer that is not committed.
String _certifyReplacement(LeanModel model, RoundRobinReplacement module) {
  final rr = model.definitionNameOf(module);
  final ports = leanCyclePorts(model, module);
  final binders = '(s : $rr.State) ${ports.binders}';
  final cycle = '($rr.cycle s ${ports.args})';
  final choice =
      '(allocate ($rr.cursor s) validMask eligibleMask allocation_0_en)';
  final proof = model.bvDecideTactic(specifications: [
    '$rr.cursor',
    'allocate',
    'atWay',
    'advance',
    'ringSuccessor'
  ]);
  return '''
def $rr.cursor (s : $rr.State) : BitVec 1 := s.replacementState

theorem $rr.offers $binders :
    $cycle.out.allocation_0_valid = $choice.granted ∧
    $cycle.out.allocation_0_index = $choice.way ∧
    $cycle.out.allocation_0_evict = $choice.evicts := by
  $proof

theorem $rr.commits $binders :
    $rr.cursor $cycle.next = advance ($rr.cursor s) reset allocation_0_commit $choice := by
  $proof
''';
}

typedef _CacheParts = (
  ParallelAssociativeMemory,
  RegisterFile<Logic>,
  RoundRobinReplacement,
);

_CacheParts _parts(LeanModel model) => (
      model.top.subModules.whereType<ParallelAssociativeMemory>().single,
      model.top.subModules.whereType<RegisterFile<Logic>>().single,
      model.top.subModules.whereType<RoundRobinReplacement>().single,
    );

String _proveCache(LeanModel model, _CacheParts parts) {
  final top = model.topName;
  final (tags, data, rr) = parts;
  final td = model.definitionNameOf(tags);
  final dd = model.definitionNameOf(data);
  final rd = model.definitionNameOf(rr);
  final tagState = model.instanceNameOf(tags);
  final dataState = model.instanceNameOf(data);
  final rrState = model.instanceNameOf(rr);
  final cache = model.top as Cache<Logic>;
  final forward = cache.readDuringFill == CacheReadDuringFill.forward;
  final request = '($top.request i)';
  final view = '($top.view s)';
  final resolved = '$top.cycleIn, $top.cycle, $top.view, $top.request, plan, '
      '$td.mooreValidity, $td.lookup_0, $td.lookup_1, '
      '$rd.offers, evictsWhenFull, cacheOneAnd, BitVec.zero_or';
  return '''
section
attribute [local irreducible] $td.cycle $td.moore $dd.cycle $rd.cycle
attribute [local irreducible] $td.table $dd.atWay $rd.cursor

def $top.view (s : $top.State) : $_spec.State $_keyWidth $_dataWidth where
  tags := $td.table s.$tagState
  data := $dd.atWay s.$dataState
  cursor := $rd.cursor s.$rrState

def $top.request (i : $top.In) : Request $_keyWidth $_dataWidth where
  reset := i.reset
  lookupValid := i.lookup_valid
  lookupKey := i.lookup_address
  fillValid := i.fill_valid
  fillKey := i.fill_address
  fillData := i.fill_data
  evictionReady := i.eviction_ready

def $top.response (o : $top.Out) : Response $_keyWidth $_dataWidth where
  lookupReady := o.lookup_ready
  lookupHit := o.lookup_hit
  lookupData := o.lookup_data
  fillReady := o.fill_ready
  evictionValid := o.eviction_valid
  evictionKey := o.eviction_address
  evictionData := o.eviction_data

theorem $top.observes (s : $top.State) (i : $top.In) :
    $top.response ($top.cycleIn s i).out = observe $forward $view $request := by
  apply Response.ext <;>
    simp only [$top.response, observe, $resolved, $td.indexedRead, $dd.reads] <;> bv_decide

theorem $top.steps (s : $top.State) (i : $top.In) :
    $top.view ($top.stepIn s i) = $_spec.step $view $request := by
  apply $_spec.State.ext
  · simp only [$top.stepIn, $_spec.step, $resolved, $td.portStep, $td.refStep, $td.requests] <;> rfl
  · funext way
    simp only [$top.stepIn, $_spec.step, $resolved, $dd.writes] <;> rfl
  · simp only [$top.stepIn, $_spec.step, $resolved, $rd.commits, advance, allocate, atWay]
    bv_decide

theorem $top.traceState (s : $top.State) (inputs : List $top.In) :
    $top.view ($top.runState s inputs) =
      inputs.foldl (fun st i => $_spec.step st ($top.request i)) $view := by
  symm
  exact List.foldl_hom $top.view (fun st i => ($top.steps st i).symm)

def $top.refTrace (s : $_spec.State $_keyWidth $_dataWidth) :
    List $top.In → List (Response $_keyWidth $_dataWidth)
  | [] => []
  | i :: rest => observe $forward s $request ::
      $top.refTrace ($_spec.step s $request) rest

theorem $top.traceObservations (s : $top.State) (inputs : List $top.In) :
    ($top.run s inputs).map $top.response = $top.refTrace $view inputs := by
  induction inputs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    change $top.response ($top.cycleIn s i).out ::
      ($top.run ($top.stepIn s i) rest).map $top.response = _
    simp only [$top.refTrace, $top.observes, ih, $top.steps]

/-- Holding the offered fill through a stall preserves the victim, even
if the lookup changes or the eviction consumer becomes ready. -/
theorem $top.evictionStall (s : $top.State) (i : $top.In)
    (lookupValid ready : BitVec 1) (lookupKey : BitVec $_keyWidth)
    (noReset : i.reset = 0) (blocked : i.eviction_ready = 0) :
    let before := $top.response ($top.cycleIn s i).out
    let next := $top.stepIn s i
    let after := $top.response ($top.cycleIn next
      { i with lookup_valid := lookupValid, lookup_address := lookupKey, eviction_ready := ready }).out
    before.evictionValid = 1 →
      before.fillReady = 0 ∧ $top.view next = $view ∧
      after.evictionValid = before.evictionValid ∧ after.evictionKey = before.evictionKey ∧
      after.evictionData = before.evictionData := by
  dsimp only
  intro offered
  rw [$top.observes] at offered
  have ⟨wait, held⟩ := stalled $forward $view $request noReset blocked offered
  have unchanged := ($top.steps s i).trans held
  refine ⟨?_, unchanged, ?_, ?_, ?_⟩
  · rw [$top.observes]
    exact wait
  all_goals rw [$top.observes, $top.observes, unchanged] <;> rfl
end

def $top.firstFill : $top.In :=
  { clk := 1, reset := 0, lookup_valid := 1, lookup_address := 2, fill_valid := 1,
    fill_address := 2, fill_data := 5, eviction_ready := 0 }

def $top.cleared := $top.stepIn $top.init { $top.firstFill with reset := 1 }
def $top.firstRead := ($top.cycleIn $top.cleared $top.firstFill).out
def $top.afterFill := $top.stepIn $top.cleared $top.firstFill
def $top.nextRead := ($top.cycleIn $top.afterFill { $top.firstFill with fill_valid := 0 }).out

#guard $top.firstRead.fill_ready == 1
#guard $top.firstRead.lookup_hit == ${forward ? 1 : 0} &&
  $top.firstRead.lookup_data == ${forward ? 5 : 0}
#guard $top.nextRead.lookup_hit == 1 && $top.nextRead.lookup_data == 5
''';
}

void main() {
  tearDownAll(closeLeanSession);
  tearDown(Simulator.reset);

  test('blocking cache shares child contracts across forwarding modes',
      () async {
    final old = await _model(CacheReadDuringFill.oldData);
    final forwarding = await _model(CacheReadDuringFill.forward);
    final oldParts = _parts(old);
    final forwardParts = _parts(forwarding);
    final (tags, data, replacement) = oldParts;
    for (final (a, b) in [
      (tags, forwardParts.$1),
      (data, forwardParts.$2),
      (replacement, forwardParts.$3),
    ]) {
      expect(old.definitionNameOf(a), forwarding.definitionNameOf(b));
    }

    await (LeanChecks()
          ..add(
            old,
            '''
theorem cacheOneAnd (b : BitVec 1) : 1#1 &&& b = b := BitVec.allOnes_and

${associativeCertificate(old, tags)}
${_certifyData(old, data)}
${_certifyReplacement(old, replacement)}
${_proveCache(old, oldParts)}
${_proveCache(forwarding, forwardParts)}
''',
            others: [forwarding],
            imports: const [_spec],
            opens: const ['RohdHcl.Spec', 'RohdHcl.Spec.Associative', _spec],
          ))
        .run();
  });
}
