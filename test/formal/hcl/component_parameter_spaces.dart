// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// component_parameter_spaces.dart
// The parameter spaces of the components proved across their parameters.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

const _opens = ['RohdHcl.Spec'];

/// Signals that are treated alike at every width are given a symbolic one,
/// so that a binding does not depend on the payload width.
LeanSynthesizer _anyWidth() =>
    LeanSynthesizer(library: 'RohdHcl', genericWidths: true, plainLocals: true);

/// Commands that fail unless each of [theorems] rests on Lean's kernel
/// alone.
String _kernelChecked(Iterable<String> theorems) =>
    [for (final theorem in theorems) '#kernel_checked $theorem'].join('\n');

const _structuredGap = 'A structured payload is packed and unpacked at the '
    'ports, which fixes the width of each field, so its definition is of one '
    'layout and is not the one bound here.';

const _zeroWidthGap = 'The translator to Lean does not model a signal of no '
    'bits, so no hardware of this width can be bound.';

const _payload = ComponentParameter(
    'payload',
    'a plain signal of any number of bits, or a structure',
    ParameterCoverage.symbolic);

/// A [ShiftRegister]. Its payload is a plain `Logic` of `width` bits
/// unless it is `structured`.
typedef ShiftRegisterConfiguration = ({
  int width,
  bool structured,
  int depth,
  bool enable,
  bool reset,
  bool asyncReset,
  int? resetValue,
});

const _shiftRegisterTheorems = [
  'RohdHcl.Spec.shiftRun_eq_take',
  'RohdHcl.Spec.ShiftRegisterView.Refines.run',
  'RohdHcl.Spec.ShiftRegisterView.Refines.latency',
  'RohdHcl.Spec.ShiftRegisterView.Refines.resets',
  'RohdHcl.Spec.ShiftRegisterView.Refines.holds',
  'RohdHcl.Spec.ShiftRegisterView.Refines.disabledRun',
];

Future<LeanModel> _shiftRegisterModel(
    ShiftRegisterConfiguration configuration) async {
  final (:width, :depth, :enable, :reset, :asyncReset, :resetValue) = (
    width: configuration.width,
    depth: configuration.depth,
    enable: configuration.enable,
    reset: configuration.reset,
    asyncReset: configuration.asyncReset,
    resetValue: configuration.resetValue
  );
  final register = ShiftRegister(Logic(name: 'd', width: width),
      clk: Logic(name: 'clk'),
      depth: depth,
      enable: enable ? Logic(name: 'enable') : null,
      reset: reset ? Logic(name: 'reset') : null,
      asyncReset: asyncReset,
      resetValue: resetValue);
  await register.build();
  return LeanModel(register,
      synthesizer: _anyWidth(),
      name: 'ShiftRegister_D$depth${enable ? '_En' : ''}'
          '${reset ? '_Rst' : ''}${reset && asyncReset ? '_Async' : ''}'
          '_AnyWidth');
}

/// The check that a [ShiftRegister] of no stages gives its input as its
/// output in the same cycle, at every width.
Future<LeanChecks> shiftRegisterWireBinding(
    ShiftRegisterConfiguration configuration) async {
  final model = await _shiftRegisterModel(configuration);
  final t = model.topName;
  final widths = [
    for (var i = 0; i < model.topDefinition.widthParameters.length; i++) 'w$i'
  ].join(' ');
  return LeanChecks()
    ..add(
        model,
        '''
theorem shiftRegister_wire {$widths : Nat} (s : $t.State $widths) (i : $t.In $widths) :
    ($t.cycleIn s i).out.data_out = i.data_in := rfl

#kernel_checked shiftRegister_wire
''',
        suffix: 'ParameterSpace');
}

/// The checks that the [ShiftRegister] of [configuration] is a shift
/// register of [claimedDepth] stages at every width, which is its depth
/// unless a test of a wrong claim says otherwise.
Future<LeanChecks> shiftRegisterBinding(
    ShiftRegisterConfiguration configuration,
    {int? claimedDepth}) async {
  final (:depth, :enable, :reset) = (
    depth: configuration.depth,
    enable: configuration.enable,
    reset: configuration.reset
  );
  final model = await _shiftRegisterModel(configuration);
  final t = model.topName;
  final stages = [for (var i = 0; i < depth; i++) 's.data_stage_$i'];
  final taps = [
    for (var i = 0; i < depth; i++) '($t.cycleIn s i).out.data_stage_$i'
  ];
  final fields = ['data_in', 'clk', if (reset) 'reset', if (enable) 'enable'];
  final conditions = [if (reset) 'i.reset = 0#1', if (enable) 'i.enable = 1#1'];
  final hypothesis = conditions.isEmpty
      ? ''
      : '(enabled : ∀ i ∈ first :: later, ${conditions.join(' ∧ ')})';
  final enabled = switch ((reset, enable)) {
    (true, true) => 'enabled',
    (true, false) => '(fun i present => ⟨enabled i present, rfl⟩)',
    (false, true) => '(fun i present => ⟨rfl, enabled i present⟩)',
    (false, false) => '(fun _ _ => ⟨rfl, rfl⟩)',
  };
  return LeanChecks()
    ..add(
        model,
        '''
def ${t}_view {w : Nat} :
    ShiftRegisterView ($t.State w) ($t.In w) (BitVec w) where
  stages := fun s => [${stages.join(', ')}]
  step := $t.stepIn
  reset := fun i => ${reset ? 'i.reset' : '0#1'}
  enable := fun i => ${enable ? 'i.enable' : '1#1'}
  data := fun i => i.data_in
  zero := 0#w

/-- The hardware is a shift register of this depth, at every width. -/
theorem ${t}_refines {w : Nat} :
    (${t}_view (w := w)).Refines ${claimedDepth ?? depth} := by
  refine ⟨fun _ => rfl, ?_⟩
  intro s i
  obtain ⟨${fields.join(', ')}⟩ := i
  bv1_cases <;>
    simp [${t}_view, $t.stepIn, $t.cycleIn, $t.cycle, shiftEdge, shiftStep_eq_take]

/-- The output port is the last stage, and each tap is its stage. -/
theorem ${t}_ports {w : Nat} (s : $t.State w) (i : $t.In w) :
    (${t}_view.stages s).getLast? = some ($t.cycleIn s i).out.data_out ∧
      ${t}_view.stages s = [${taps.join(', ')}] :=
  ⟨rfl, rfl⟩

/-- What the general theorem says of the ports of this hardware. -/
theorem ${t}_latency {w : Nat} (s : $t.State w) (first final : $t.In w)
    (later : List ($t.In w))
    $hypothesis
    (full : later.length + 1 = $depth) :
    ($t.cycleIn ($t.runState ($t.stepIn s first) later) final).out.data_out =
      first.data_in := by
  have reached := (${t}_refines (w := w)).latency s first later $enabled full
  exact Option.some.inj ((${t}_ports _ final).1.symm.trans reached)

${_kernelChecked([
              '${t}_refines',
              '${t}_ports',
              '${t}_latency',
              ..._shiftRegisterTheorems
            ])}
''',
        suffix: 'ParameterSpace',
        imports: const ['RohdHcl.Spec.ShiftChain'],
        opens: _opens);
}

bool _plain(({int width, bool structured}) payload) =>
    payload.width >= 1 && !payload.structured;

bool _plainShift(ShiftRegisterConfiguration c) =>
    _plain((width: c.width, structured: c.structured));

/// How a [ShiftRegister] is proved across its parameters.
final shiftRegisterSpace = ParameterSpace<ShiftRegisterConfiguration>(
  'ShiftRegister',
  parameters: const [
    _payload,
    ComponentParameter(
        'depth', 'any number of stages, or none', ParameterCoverage.inductive),
    ComponentParameter(
        'enable', 'present or absent', ParameterCoverage.enumerated),
    ComponentParameter(
        'reset',
        'absent, or synchronous or asynchronous to given values',
        ParameterCoverage.enumerated),
  ],
  regions: [
    ParameterRegion.proved('any width and depth, reset to zero if at all',
        contains: (c) =>
            _plainShift(c) &&
            c.depth >= 1 &&
            (!c.reset || (!c.asyncReset && c.resetValue == null)),
        theorems: _shiftRegisterTheorems,
        binding: shiftRegisterBinding),
    ParameterRegion.proved('no stages, any width',
        contains: (c) => _plainShift(c) && c.depth == 0,
        theorems: const ['shiftRegister_wire'],
        binding: shiftRegisterWireBinding),
    ParameterRegion.gap('asynchronous reset',
        contains: (c) =>
            _plainShift(c) && c.depth >= 1 && c.reset && c.asyncReset,
        gap: 'With an asynchronous reset every stage reads as its reset '
            'value while the reset is asserted, which the general model, '
            'of a synchronous reset, does not say.'),
    ParameterRegion.gap('reset to a value other than zero',
        contains: (c) =>
            _plainShift(c) &&
            c.depth >= 1 &&
            c.reset &&
            !c.asyncReset &&
            c.resetValue != null,
        gap: 'A reset value is a constant of one width, so a symbolic '
            'width does not cover it. The general model allows any value, '
            'but no binding is written for one.'),
    ParameterRegion.gap('structured payload',
        contains: (c) => c.width >= 1 && c.structured, gap: _structuredGap),
    ParameterRegion.gap('no bits',
        contains: (c) => c.width == 0, gap: _zeroWidthGap),
  ],
);

/// A [ReadyValidRegister]. Its payload is a plain `Logic` of `width` bits
/// unless it is `structured`.
typedef ReadyValidRegisterConfiguration = ({int width, bool structured});

/// A [ReadyValidElasticPipeline]. Its payload is a plain `Logic` of
/// `width` bits unless it is `structured`.
typedef ElasticPipelineConfiguration = ({
  int width,
  bool structured,
  int depth,
  bool fallThrough,
});

const _elasticPipelineTheorems = [
  'RohdHcl.Spec.slotsStep_conserves',
  'RohdHcl.Spec.ElasticPipelineView.Refines.streamContract',
  'RohdHcl.Spec.StreamContract.conservesTrace',
  'RohdHcl.Spec.StreamContract.deliveredPrefix',
  'RohdHcl.Spec.ElasticPipelineView.Refines.latency',
  'RohdHcl.Spec.ElasticPipelineView.Refines.notEarly',
  'RohdHcl.Spec.ElasticPipelineView.Refines.stalls',
  'RohdHcl.Spec.ElasticPipelineView.Refines.resets',
  'RohdHcl.Spec.ElasticPipelineView.Refines.bounded',
];

const _occupancyTheorems = [
  'RohdHcl.Spec.ElasticPipelineView.Counts.afterReset',
  'RohdHcl.Spec.ElasticPipelineView.Counts.preserved',
  'RohdHcl.Spec.ElasticPipelineView.Counts.reachable',
  'RohdHcl.Spec.ElasticPipelineView.Counts.empty_iff',
  'RohdHcl.Spec.ElasticPipelineView.Counts.full_iff',
];

/// What the general theorems say of the ports of the hardware [t], whose
/// view is `${t}_view` and which `${t}_refines` binds at [depth] stages.
String _elasticPipelineCorollaries(String t, int depth) => '''
/-- Beats leave in the order they entered, none lost and none repeated. -/
theorem ${t}_stream {w : Nat} : StreamContract (${t}_view (w := w)).stream :=
  ${t}_refines.streamContract

/-- After a reset, the first beat is offered downstream exactly as many
edges after it is taken as there are stages. -/
theorem ${t}_latency {w : Nat} (s : $t.State w) (clear first final : $t.In w)
    (later : List ($t.In w)) (reset : clear.reset = 1#1)
    (active : ∀ i ∈ first :: later, i.reset = 0#1)
    (valid : first.upstream_valid = 1#1) (full : later.length + 1 = $depth) :
    let reached := $t.runState ($t.stepIn ($t.stepIn s clear) first) later
    ($t.cycleIn reached final).out.downstream_valid = 1#1 ∧
      ($t.cycleIn reached final).out.downstream_d = first.upstream_d :=
  ${t}_refines.latency _ first later final (${t}_refines.resets s clear reset)
    active valid full

/-- Full and not read, it refuses a beat and keeps what it holds. -/
theorem ${t}_stalls {w : Nat} (s : $t.State w) (i : $t.In w)
    (full : ∀ slot ∈ ${t}_view.slots s, slot.isSome = true)
    (active : i.reset = 0#1) (blocked : i.downstream_ready = 0#1) :
    ($t.cycleIn s i).out.upstream_ready = 0#1 ∧
      ${t}_view.slots ($t.stepIn s i) = ${t}_view.slots s :=
  ${t}_refines.stalls s i full active blocked

${_kernelChecked([
          '${t}_refines',
          '${t}_stream',
          '${t}_latency',
          '${t}_stalls',
          ..._elasticPipelineTheorems
        ])}
''';

/// Binds a [ReadyValidRegister] definition to one elastic stage. Omit
/// [width] for a definition with a symbolic payload width.
String leanReadyValidRegisterRefinement(String t, {int? width}) {
  final parameter = width == null ? ' {w : Nat}' : '';
  final typeArg = width == null ? ' w' : '';
  final viewArg = width == null ? ' (w := w)' : '';
  final bits = width?.toString() ?? 'w';
  final unfold = '${t}_view, ${t}_slot, offer, $t.stepIn, $t.cycleIn, $t.cycle';
  return '''
/-- What the stage holds. -/
def ${t}_slot$parameter (s : $t.State$typeArg) : Option (BitVec $bits) :=
  offer s.occupied s.d

def ${t}_view$parameter :
    ElasticPipelineView ($t.State$typeArg) ($t.In$typeArg) (BitVec $bits) where
  slots := fun s => [${t}_slot s]
  step := $t.stepIn
  reset := fun i => i.reset
  valid := fun i => i.upstream_valid
  data := fun i => i.upstream_d
  ready := fun i => i.downstream_ready
  upstreamReady := fun s i => ($t.cycleIn s i).out.upstream_ready
  downstreamValid := fun s i => ($t.cycleIn s i).out.downstream_valid
  downstreamData := fun s i => ($t.cycleIn s i).out.downstream_d

/-- The hardware is one registered elastic stage. -/
theorem ${t}_refines$parameter : (${t}_view$viewArg).Refines 1 := by
  refine ⟨by decide, fun _ => rfl, ?_, ?_, fun _ _ => rfl⟩
  · intro s i
    obtain ⟨occupied, held⟩ := s
    obtain ⟨clk, reset, d, v, r⟩ := i
    bv1_cases <;> simp [$unfold, slotsEdge_active, slotsEdge_reset, slotsStep_cons,
      slotsStep_nil, slotsReady_cons, slotsReady_nil]
  · intro s i
    obtain ⟨occupied, held⟩ := s
    obtain ⟨clk, reset, d, v, r⟩ := i
    bv1_cases <;> simp [$unfold, slotsReady_cons, slotsReady_nil]
''';
}

/// The checks that a [ReadyValidRegister] is a chain of one stage, at
/// every width.
Future<LeanChecks> readyValidRegisterBinding(
    ReadyValidRegisterConfiguration configuration) async {
  final register = ReadyValidRegister(
      clk: Logic(name: 'clk'),
      reset: Logic(name: 'reset'),
      upstream:
          ReadyValidInterface(Logic(name: 'd', width: configuration.width)),
      downstream:
          ReadyValidInterface(Logic(name: 'd', width: configuration.width)));
  await register.build();
  final model = LeanModel(register,
      synthesizer: _anyWidth(), name: 'ReadyValidRegister_AnyWidth');
  final t = model.topName;
  final unfold = '${t}_view, ${t}_slot, offer, $t.stepIn, $t.cycleIn, $t.cycle';
  return LeanChecks()
    ..add(
        model,
        '''
${leanReadyValidRegisterRefinement(t)}

/-- The status outputs say whether the stage holds a beat. -/
theorem ${t}_status {w : Nat} (s : $t.State w) (i : $t.In w) :
    let held := BitVec.ofBool (${t}_slot s).isSome
    ($t.cycleIn s i).out.occupied = held ∧
      ($t.cycleIn s i).out.occupancy = held ∧
      ($t.cycleIn s i).out.full = held ∧
      ($t.cycleIn s i).out.empty = ~~~held := by
  obtain ⟨occupied, held⟩ := s
  bv1_cases <;> simp [$unfold]

${_elasticPipelineCorollaries(t, 1)}
#kernel_checked ${t}_status
''',
        suffix: 'ParameterSpace',
        imports: const ['RohdHcl.Spec.ElasticPipeline'],
        opens: _opens);
}

/// How a [ReadyValidRegister] is proved across its parameters.
final readyValidRegisterSpace = ParameterSpace<ReadyValidRegisterConfiguration>(
  'ReadyValidRegister',
  parameters: const [_payload],
  regions: [
    const ParameterRegion.proved('any width',
        contains: _plain,
        theorems: _elasticPipelineTheorems,
        binding: readyValidRegisterBinding),
    ParameterRegion.gap('structured payload',
        contains: (c) => c.width >= 1 && c.structured, gap: _structuredGap),
    ParameterRegion.gap('no bits',
        contains: (c) => c.width == 0, gap: _zeroWidthGap),
  ],
);

/// The checks that the registered [ReadyValidElasticPipeline] of
/// [configuration] is a chain of [claimedDepth] stages at every width,
/// which is its depth unless a test of a wrong claim says otherwise.
Future<LeanChecks> elasticPipelineBinding(
    ElasticPipelineConfiguration configuration,
    {int? claimedDepth}) async {
  final (:width, :depth) =
      (width: configuration.width, depth: configuration.depth);
  final pipeline = ReadyValidElasticPipeline(
      clk: Logic(name: 'clk'),
      reset: Logic(name: 'reset'),
      upstream: ReadyValidInterface(Logic(name: 'd', width: width)),
      downstream: ReadyValidInterface(Logic(name: 'd', width: width)),
      depth: depth);
  await pipeline.build();
  final model = LeanModel(pipeline,
      synthesizer: _anyWidth(),
      name: 'ReadyValidElasticPipeline_D${depth}_AnyWidth');
  final t = model.topName;
  int index(Module stage) => int.parse(stage.name.split('_').last);
  final stages = pipeline.subModules.whereType<ReadyValidRegister>().toList()
    ..sort((a, b) => index(a).compareTo(index(b)));
  final g = model.definitionNameOf(stages.first);
  final slots = [
    for (final stage in stages) '${g}_slot s.${model.instanceNameOf(stage)}'
  ];
  final unfold = '${t}_view, $t.stepIn, $t.cycleIn, $t.cycle';
  final bits = pipeline.occupancy.width;
  return LeanChecks()
    ..add(
        model,
        '''
/-- What a stage holds. -/
def ${g}_slot {w : Nat} (s : $g.State w) : Option (BitVec w) :=
  offer s.occupied s.d

/-- A stage takes a beat when it is empty or is being read. -/
theorem ${g}_ready {w : Nat} (s : $g.State w) (clk reset v r : BitVec 1)
    (d : BitVec w) :
    ($g.cycle s clk reset d v r).out.upstream_ready =
      BitVec.ofBool (${g}_slot s).isNone ||| r := by
  obtain ⟨occupied, held⟩ := s
  bv1_cases <;> simp [$g.cycle, ${g}_slot, offer]

/-- A stage that takes a beat holds what it was offered; one that does not
keeps what it held. -/
theorem ${g}_next {w : Nat} (s : $g.State w) (clk reset v r : BitVec 1)
    (d : BitVec w) :
    ${g}_slot ($g.cycle s clk reset d v r).next =
      if reset = 1#1 then none
      else if BitVec.ofBool (${g}_slot s).isNone ||| r = 1#1 then offer v d
      else ${g}_slot s := by
  obtain ⟨occupied, held⟩ := s
  bv1_cases <;> simp [$g.cycle, ${g}_slot, offer]

/-- A stage offers what it holds. -/
theorem ${g}_offers {w : Nat} (s : $g.State w) :
    offer ($g.moore s).downstream_valid ($g.moore s).downstream_d =
      ${g}_slot s := rfl

def ${t}_view {w : Nat} :
    ElasticPipelineView ($t.State w) ($t.In w) (BitVec w) where
  slots := fun s => [${slots.join(', ')}]
  step := $t.stepIn
  reset := fun i => i.reset
  valid := fun i => i.upstream_valid
  data := fun i => i.upstream_d
  ready := fun i => i.downstream_ready
  upstreamReady := fun s i => ($t.cycleIn s i).out.upstream_ready
  downstreamValid := fun s i => ($t.cycleIn s i).out.downstream_valid
  downstreamData := fun s i => ($t.cycleIn s i).out.downstream_d

/-- The hardware is a chain of this many stages, at every width. Only the
connections between the stages are opened: what a stage does is taken from
the three laws above. -/
theorem ${t}_refines {w : Nat} :
    (${t}_view (w := w)).Refines ${claimedDepth ?? depth} := by
  refine ⟨by decide, fun _ => rfl, ?_, ?_, ?_⟩
  · intro s i
    obtain ⟨clk, reset, d, v, r⟩ := i
    rcases reset.eq_zero_or_eq_one with rfl | rfl
    all_goals simp only [$unfold, ${g}_next, ${g}_ready, ${g}_offers,
      slotsEdge_active, slotsEdge_reset, slotsStep_cons, slotsStep_nil, slotsReady_cons, slotsReady_nil]
    all_goals rfl
  · intro s i
    simp only [$unfold, ${g}_ready, slotsReady_cons, slotsReady_nil]
  · intro s i
    simp only [$unfold, ${g}_offers]
    rfl

${_elasticPipelineCorollaries(t, depth)}
/-- The occupancy counter follows the transfers at the two boundaries. -/
theorem ${t}_counts {w : Nat} :
    (${t}_view (w := w)).Counts ${claimedDepth ?? depth} (fun s => s.occupancy) :=
  ⟨by decide, fun _ _ => rfl⟩

/-- The status outputs are the counter and its comparisons with zero and
the depth. -/
theorem ${t}_status {w : Nat} (s : $t.State w) (i : $t.In w) :
    ($t.cycleIn s i).out.occupancy = s.occupancy ∧
      ($t.cycleIn s i).out.empty = BitVec.ofBool (s.occupancy == 0#$bits) ∧
      ($t.cycleIn s i).out.full = BitVec.ofBool (s.occupancy == $depth#$bits) :=
  ⟨rfl, rfl, rfl⟩

/-- After a reset and any run, the occupancy output is the number of beats
held. -/
theorem ${t}_occupancy {w : Nat} (s : $t.State w) (clear final : $t.In w)
    (later : List ($t.In w)) (reset : clear.reset = 1#1) :
    let reached := $t.runState ($t.stepIn s clear) later
    ($t.cycleIn reached final).out.occupancy.toNat =
      (slotsContents (${t}_view.slots reached)).length :=
  ${t}_counts.reachable ${t}_refines _ later
    (${t}_counts.afterReset ${t}_refines s clear reset)

${_kernelChecked([
              '${g}_ready',
              '${g}_next',
              '${t}_counts',
              '${t}_status',
              '${t}_occupancy',
              ..._occupancyTheorems
            ])}
''',
        suffix: 'ParameterSpace',
        imports: const ['RohdHcl.Spec.ElasticPipeline'],
        opens: _opens);
}

/// How a [ReadyValidElasticPipeline] is proved across its parameters.
final elasticPipelineSpace = ParameterSpace<ElasticPipelineConfiguration>(
  'ReadyValidElasticPipeline',
  parameters: const [
    _payload,
    ComponentParameter(
        'depth', '1 or more stages', ParameterCoverage.inductive),
    ComponentParameter('fallThrough', 'registered or fall-through stages',
        ParameterCoverage.enumerated),
  ],
  regions: [
    ParameterRegion.proved('registered stages, any width and depth',
        contains: (c) =>
            _plain((width: c.width, structured: c.structured)) &&
            c.depth >= 1 &&
            !c.fallThrough,
        theorems: [..._elasticPipelineTheorems, ..._occupancyTheorems],
        binding: elasticPipelineBinding),
    ParameterRegion.gap('fall-through stages',
        contains: (c) =>
            _plain((width: c.width, structured: c.structured)) &&
            c.depth >= 1 &&
            c.fallThrough,
        gap: 'A fall-through stage offers a beat in the cycle it arrives, '
            'which the chain of registered stages does not model.'),
    ParameterRegion.gap('structured payload',
        contains: (c) => c.width >= 1 && c.depth >= 1 && c.structured,
        gap: _structuredGap),
    ParameterRegion.gap('no bits',
        contains: (c) => c.width == 0 && c.depth >= 1, gap: _zeroWidthGap),
  ],
);
