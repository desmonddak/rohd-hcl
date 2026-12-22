# Formal Verification with Lean 4

ROHD-HCL can emit an executable [Lean 4](https://lean-lang.org/) model of any
built ROHD `Module` and prove properties about it that hold for *every* input
and state, not just the vectors a simulation happens to try. The models are
produced by `LeanSynthesizer`, a ROHD `Synthesizer`, and collected per top
module by `LeanModel`. This is an experimental flow; the API may change.

## Why

Small building blocks can be validated exhaustively at minimum width. Two
things remain out of reach of simulation:

- **Composition.** The state space of a pipeline or buffer chain built from
  verified blocks is the product of its parts, and the properties that matter
  (exact latency, no lost or duplicated beats, correct backpressure) belong to
  the composition, not to any leaf.
- **Parameters.** Sweeping every legal width is a sweep over instances. A
  model whose payload width is a variable is proved once for all of them,
  and a depth is covered by induction; see
  [Covering a parameter space](#covering-a-parameter-space).

## Layers

The flow is built in two layers. The foundation is part of ROHD; paths in
its row are in the ROHD package.

| Layer | Dart | Lean | Tests |
| --- | --- | --- | --- |
| ROHD | `LeanSynthesizer`, `LeanModel`, and `LeanContract` from `rohd.dart`; the test support in `package:rohd/lean.dart` | `lean/Rohd/` | `test/formal/` |
| ROHD-HCL | (uses the ROHD layer) | `lean/RohdHcl/` | `test/formal/hcl/` |

ROHD's Lean library ships as sources inside the `rohd` package. Lake builds
a library beside its project file, so it is not built where it is
installed: `lean/lakefile.toml` here requires a package `rohd` at
`../.dart_tool/rohd_lean/rohd`, a small Lake project that ROHD's test
support writes, naming the installed sources. It also writes
`lean/lean-toolchain`, so that ROHD decides the version of Lean.

### Reusing the current ROHD foundation

HCL imports ROHD theorems directly through that dependency; do not copy them
into `RohdHcl`. The resolved Dart `rohd` package must contain the same sources
that the generated Lake package builds. A local dependency override is useful
while developing the two repositories together, but is not a proof certificate.

The reusable foundation now includes:

| ROHD import | Reusable guarantees |
| --- | --- |
| `Rohd.Spec.Arith`, `Rohd.Spec.Gates` | Width-independent two-state arithmetic and primitive meanings |
| `Rohd.Spec.Bitwise`, `Rohd.Spec.FourStateRegions` | Exact four-state bit/reduction definedness, controlling-bit and exceptional regions, Z-to-X normalization, conditional and register/event contracts |
| `Rohd.Spec.Layouts`, `Rohd.Spec.ArrayPermutation`, `Rohd.Spec.ArrayEventBank` | Recursive typed codecs, inverse-certified permutations and counted independent register-event domains, subject to their checked hardware annotations |
| `Rohd.Spec.Sequential`, `Rohd.Spec.ReadyValid` | One-step-to-arbitrary-run refinement, elastic FIFO conservation, safety and explicitly assumed progress/deadlines |

`LeanParameterization` declares parameter values, symbolic port/field widths,
child substitutions and legal constraints. A concrete seed checks the actual
built wiring; the theorem must still quantify over the declared parameters.
Changing topology, field types, clock/reset wiring or read/write-port counts
requires the corresponding structural binding, not merely another seed.

Parameter-space declarations and certificates also come directly from
`package:rohd/lean.dart`. The former local pilot implementation is now a
compatibility re-export, so both packages share the same coverage types and
reject theorem-free or empty bindings.
The zero-stage wire and one-bit adder regions explicitly name the
kernel-audited theorems established by their bindings.

The shared `proveLeanClaimsFromContracts` helper preserves its finite defaults
and additionally accepts:

- `synthesizer`: a factory selecting parameterization, `fourState` and/or `eventDriven` modes.
- `proof`: explicit width-independent tactics instead of the default finite `bv_decide`.
- `kernelChecked: true`: audit the final claim, parent link and every child obligation against the permitted standard axioms.
- `hardwareChecks`: replay checks on the unabstracted hardware. This is required for sequential models; event mode needs settled event replay rather than synthesized sampling edges.

Multiline tactics are supported. A custom parent tactic never bypasses child
checks. A reference contract must preserve symbolic parameter names, port
expressions and validity-evidence interfaces; initialization correspondence
must be established separately from its one-step state map. The ready/valid
reference helper now preserves nested payload types and independently sized
fields rather than flattening them into seed-sized storage.

The focused integration tests in `test/formal/hcl/lean_rohd_reuse_test.dart`
establish these representative chains:

| HCL hardware | Checked reuse and boundary |
| --- | --- |
| `NativeAdder` inside an arithmetic parent | All positive operand widths; checked wide-sum child contract and parent cancellation, with kernel-audited child/link/parent proofs |
| `ReadyValidRegister` carrying a nested payload | Independent positive data/tag widths; checked two-state reference contract, ready/valid equations and stored-payload stability under backpressure |
| `RegisterFile`, one entry, one write/read port, enabled address zero | All positive payload widths; actual RTL event-state binding to `FourEvent`, explicit X initialization, read-output correspondence and arbitrary settled histories via `runState_refines`; raw RTL and ROHD replay retains startup and unsafe-control differences |

The seeds 1, 8 and 65 (with independent tag widths for the typed example) are
replay/binding cases, not the extent of the quantified proofs. Storage uses
ROHD's `xor_zero_normalizes`: writing Z stores X. Its event theorem models RTL;
ROHD agreement still needs the clock/control assumptions of `FourEvent`.
The existing two-state `ReferenceMemory`/`invalidConstantsAsZero` abstraction
has **not** been promoted to four-state correctness or arbitrary RF geometry.

`RohdHcl.Spec.ElasticPipeline` uses ROHD's ready, step, reset, and contents
definitions directly, adapting the one-bit controls to Booleans.
`slotsStep_conserves` reuses ROHD's conservation theorem. Its `slotsOut` is
the stored offer: HCL's `slotsOut []` is empty, whereas ROHD's zero-stage
elastic model passes its input through. `RohdHcl.Spec.ShiftChain` similarly
reuses ROHD's identity pipeline shift and its list laws. The generated-stage
and pipeline bindings remain separate obligations.

Run the integration tests with required Lean:

```shell
ROHD_REQUIRE_LEAN=1 dart test test/formal/hcl/lean_rohd_reuse_test.dart --no-retry
```

This is a reusable foundation, not verification of every HCL generator.
Four-state protocol composition, arbitrary memory geometries, physical CDC,
metastability/reset-release, net resolution, general derived triggers and
external RTL require their own contracts and are not certified by these tests.

## What is generated

By default a signal becomes a two-state `BitVec`; `fourState: true` instead
retains both rails in `Rohd.LV`. For each hierarchical module
definition there is one Lean module, placed under `lean/<library>/Gen/` (`Rohd` by
default; HCL tests use `LeanSynthesizer(library: 'RohdHcl')`):

- **Combinational** modules become a function from inputs to an `Out`
  structure: `def RippleCarryAdder_W4 (a b : BitVec 4) (carryIn : BitVec 1) :
  RippleCarryAdder_W4.Out`. Sub-modules are calls to their own definitions, so
  the Lean hierarchy mirrors the ROHD hierarchy, with child instances named as
  ROHD names them.
- **Sequential** modules (containing a `FlipFlop` or `Sequential` anywhere
  beneath them) become a transition system: a `State` structure whose fields
  are named after the signals they drive (`s.count`, `s.currentState`), a
  `cycle` function returning the current `Out` and the next `State`, and
  derived `out`, `step`, `moore`, `init`, `run`, and `runState` helpers.
  `moore` gives the outputs that depend only on the state, which is how a
  parent reads a child's registered outputs without needing the child's
  current-cycle inputs; input-dependent (Mealy) outputs are read through
  `cycle`.

Gates, `Mux`, `BusSubset`, `Concat`, `FlipFlop`, `Combinational`, and
`Sequential` are inlined into the enclosing definition. `If`/`Case`/`CaseZ`
blocks are lowered to nested `if … then … else` by evaluating each assigned
signal on demand, so a block may read a signal it assigned earlier (as
`Combinational.ssa` and `Pipeline` do) and sees its final value.

Non-top definitions are content-addressed (`FullAdder_W1_5c0e…`), so the
same sub-component generated under different tops shares one definition and
any lemmas proved about it. Top definitions keep their ROHD definition name
unless `LeanModel(name: …)` overrides it; keep them unique within a library.

A model can be written two ways. `LeanModel.files` is one module per
definition, each importing its children: the form to keep, or to build a
library of proved components from. `LeanModel.bundle` is one file that
checks one or more models and stands alone: the definitions the models
share, each once, and then each check in a namespace of its own with the
top definition of its model. The tests write neither. They add the same
text to a Lean process that stays running; see
[A running Lean process and a record of checks](#a-running-lean-process-and-a-record-of-checks).

The hand-written library is divided by what has to be loaded. Definitions
import only `Rohd.Core`, which holds the few definitions that models refer
to and itself imports nothing. Checks import `Rohd.Prelude` for the lemmas
and the co-simulation tables; `bv_decide` is built into Lean and needs no
more. `Rohd.Tactics` holds `bv1_cases` and `#kernel_checked`, which are
written against Lean's elaborator and take half a second to load, and is
imported only by checks that use them.

A structure with more than `LeanSynthesizer.maxExtensionalFields` fields is
given neither an `ext` lemma nor decidable equality, which Lean generates in
time that grows faster than the square of the field count (seconds for the
64 outputs of a prefix tree): statements about such a structure are made
field by field. A submodule none of whose outputs is used has no definition
in the model.

A shift by a signal is emitted as `Rohd.shl`, `Rohd.shr`, or `Rohd.sar`,
which limit the amount to the width shifted. The result is the same, and
the model stays cheap to evaluate when the amount is a wide bus holding a
huge value. The proof tactics rewrite them to the core operators.

### Modeling limits

- Two-state by default: `X`/`Z` are not representable. A constant with `X`
  bits is an error unless `LeanSynthesizer(invalidConstantsAsZero: true)` is
  used; properties must then not depend on that value.
  [Four-state models](#four-state-models) represent `X` and `Z`.
- In default sampled mode, a register with an asynchronous reset reads as its reset value for as long
  as the reset is asserted, so its outputs depend on the reset within the
  cycle. The reset value must be constant; a signal is rejected.
- In default sampled mode each `Sequential` has one clock and clock inputs are carried but unused. Opt-in `eventDriven` mode tracks direct trigger histories, supports checked multiple trigger domains and synchronous/asynchronous reset events, and requires settled data/control changes; see ROHD's formal guide for its exact supported wiring.
- Division and modulo by zero follow Lean `BitVec` semantics, and a
  `Combinational` receiver left unassigned on some path evaluates to zero
  there; ROHD reports `X` in both cases.
- A `unique` or `priority` case is modeled as a plain case: the first
  matching item is taken, as in a SystemVerilog simulation. ROHD reports `X`
  when two items of a `unique` case match, and when no item of either kind
  matches and there is no default; the tests check that those are exactly
  the inputs on which it does.
- `LogicNet`, inOut ports, and modules whose behavior exists only as
  SystemVerilog text are rejected, as are combinational loops. Feeding an
  output of a child back into one of its inputs is not a loop when that
  output does not depend on that input (a counter around an asynchronously
  reset register, for example): the output is then evaluated from just the
  inputs it depends on.
- A path of about a thousand gates within one definition overflows the
  translator's stack; see
  [A definition too large to elaborate](#a-definition-too-large-to-elaborate).

## Coverage of ROHD

The following inventory describes the original finite, known-input baseline.
It is not a certificate for every generator or four-state value region.
The current symbolic/exceptional/event contracts are summarized above and
specified in ROHD's formal verification guide.

Two independent things are established for every ROHD construct the
synthesizer accepts, and the tests fail if either is missing for any of them.

**The model agrees with ROHD.** A proof about a model says nothing about the
hardware unless the model means what ROHD means, so `LeanModel` generates Lean
`#guard` checks from ROHD's own evaluation:

- `exhaustiveGuards()` drives every input combination of a combinational
  module and compares every output.
- `sampledGuards()` does the same for modules too wide to exhaust, using
  every combination of boundary values (zero, one, all ones, the sign bit,
  and values either side of 2^32 and 2^64) followed by random vectors.
- `depositState()`, `beginTransition()`, and `endTransition()` force a
  sequential module into each state in turn, so that *every* combination of
  state and input is simulated for one clock edge and compared, outputs and
  next state both, with one `cycle` of the model.
- `recordVector()` / `vectorGuards()` replay a simulated trace of a sequential
  module cycle by cycle from `init`, covering multi-cycle behavior.

Outputs that ROHD reports as `X` are not compared, so a model is checked
wherever ROHD's two-state behavior is defined. The gate test also checks
where that is: an output is `X` for a division or modulo by zero and for an
index beyond the width, and for no other input.

**The generated SystemVerilog agrees too.** The same recorded vectors are
replayed through the SystemVerilog ROHD emits for the module, simulated by
Icarus Verilog, so the model, ROHD's simulator, and the artifact that becomes
hardware are compared on identical stimulus. State cannot be deposited into
that simulation, so for sequential designs `leanTransitionTour` uses the
exhaustive transition table to drive a path, starting at reset, through
every transition the design can then make, and that path is replayed.

**The model has its intended meaning.** `lean/Rohd/Spec/Gates.lean` states the
elementary meaning of every operator the synthesizer emits, for all widths:
each bit of a bitwise gate is the Boolean function of the operand bits;
arithmetic is the natural-number operation modulo `2 ^ w`; the carry is set
exactly when the sum does not fit; comparisons are unsigned; shifts multiply
or divide by a power of two; reductions quantify over the bits. These lemmas
are proved once and depend only on Lean's standard axioms. The gates whose
operation is the same at every width are modeled with a symbolic width (see
[One proof for every width](#one-proof-for-every-width)), so each of their
theorems is stated and proved once, for all widths, and the tests check that
every width built produces that same definition.

| ROHD construct | Agrees with ROHD and its SystemVerilog | Proved |
| --- | --- | --- |
| Gates that are the same at every width: `NotGate`, `And2Gate`, `Or2Gate`, `Xor2Gate`, `AndUnary`, `OrUnary`, `Add` (sum and carry), `Subtract`, `Multiply`, `Divide`, `Modulo`, `Power`, the six comparisons, `LShift`, `RShift`, `ARShift` (by signal and constant amounts), `Mux` | One definition, compared exhaustively at widths 1, 2, and 4 and on boundary and random values at 63, 64, 65, and 128; shifts also by 200-bit amounts and by constants far beyond the width | A theorem for every output, for all widths at once |
| Gates whose structure depends on the width: `XorUnary`, `IndexGate`, `BusSubset`, `Concat`, `ReplicationOp`, `Passthrough` | Exhaustively at small widths; on boundary and random values across the 64-bit boundary | A theorem for every output at each width built |
| Derived `Logic` operations: slices and reversal, `split`, `packed`, `assignSubset`, `zeroExtend`, `signExtend`, `pad`, `abs`, `replicate`, `withSet`, `isIn`, `selectFrom` and `selectIndex`, constant operands | Exhaustively; wiring across the 64-bit boundary on sampled values | A theorem for every output |
| `Combinational`: `If`/`ElseIf`/`Else`, nesting, `Case` (plain, `unique`, `priority`), `CaseZ`, `cases`, groups, read-after-write, `ssa` | Exhaustively | Specification of every output |
| `FlipFlop`: enable, reset, constant and signal reset values, asynchronous reset; structured | Every transition; random traces | Next-state equations; an asynchronous reset shows at once |
| `Sequential`: simultaneous updates, reset values, asynchronous reset, self-reference, structure assignment, `incr`/`decr`/`mulAssign`/`divAssign`, single assignment, falling edge | Every transition; random traces | Next-state equations |
| `FiniteStateMachine`, with setup actions and an asynchronous reset | Every transition from a defined state; random traces | Every transition; legality of the state for runs of any length |
| `Pipeline`, with stalls, reset values, and an asynchronous reset, and `ReadyValidPipeline` | Every transition; random traces | Latency and result; a stalled stage holds; reset empties |
| `LogicStructure`, `LogicArray`, `TypedLogicArray`, and interface ports; structured `Mux` and `Passthrough` | Exhaustively or random traces | Packing and field equations |
| Hierarchy: Moore and Mealy children; a child's output fed back to its input, with and without an asynchronous reset | Every transition; random traces | Composed behavior |

"Every transition" is checked on a version of the design small enough to
enumerate (9,140 state and input combinations in all), and every one of
those that is reachable from reset is replayed through the generated
SystemVerilog, on the falling edge for the design that samples there.

Inventories make this enforceable rather than a claim. The gate test fails
unless every gate class appears in a co-simulated module *and* directly
drives an output that has a theorem. The structure test records which
constructs each modeled module contains and fails if any is never modeled.
The coverage test reads ROHD's own source and fails unless every module
class, every conditional class, every member of `Logic` that returns a
signal or a conditional, and every signal-building function is in one of
those inventories, is rejected by the synthesizer, or is listed with the
reason it needs no model. A construct added to ROHD therefore fails that
test until it is covered. The check that a member or function is exercised
is by name in the test sources.
Further tests confirm that the checks have teeth: a model that disagrees
with ROHD on a vector or a transition, a synchronous model of an
asynchronous reset, vectors replayed on the wrong clock edge, a false
theorem, and a solver-checked proof audited as kernel-checked are each
rejected.

What this does not establish: the behavior of generated SystemVerilog in
states it cannot reach from reset, or agreement beyond the vectors compared.
How `X` and `Z` propagate is the subject of the
[four-state models](#four-state-models), which these two-state checks do not
exercise. Above four bits the gate
comparison is sampled, not exhaustive. For the gates that are the same at
every width that is a check on ROHD's simulator rather than on the model,
whose meaning is proved for all widths; for the others it rests on the
widths built.

### Using the checks to shorten a regression

A simulation is redundant with these checks when it re-establishes, input
by input, something a theorem already states for all inputs. Three conditions
make that so for a module: its model agrees with ROHD and the generated
SystemVerilog (exhaustively, or on every transition, for an instance small
enough to enumerate); its theorem covers the configuration being simulated
(it is proved at that width, or for all widths with that instance producing
the same definition); and the theorem states what the simulation checks. An
exhaustive sweep of a wider instance then repeats the proof and can be
replaced by building that instance and comparing its `contentHash`.
Simulations of behavior no theorem states and of tool flows remain
necessary. A simulation that checks an output is never `X` is redundant with
a theorem that the four-state model's output is known.

The arithmetic tests are divided this way. Where a component is proved for
every input of a configuration, its simulation at that configuration takes
its operands from `sampledOperands` (`test/arithmetic/sampled_operands.dart`):
zero, one, the largest values, every power of two and the value below it,
and some random ones, rather than every input. That keeps each component
exercised in a run without Lean, and in the other simulators, at the values
where arithmetic changes behavior. Simulation keeps in full what a proof of
one instance cannot afford or does not state: every input of every pairing
of formats and output widths in the conversion sweeps, pipelined and clocked
operation, formats with an explicit leading bit or with subnormals as zero,
status flags, and wide random operands.

Reading the sweeps for this showed that several were slow for a reason
unrelated to coverage. They built one converter after another on a single
input signal, so that driving the input simulated every converter built so
far; giving each its own input removed that without changing what is
checked, and was made as a separate change. Together the two took the seven
files concerned from 1,275 to 394 seconds of test time (378 to 113 seconds
of wall-clock time), measured back to back; they were not measured apart.

### Defects these checks have found

- **ROHD: XOR reduction of a 64-bit value hangs.** `Logic.xor()` on a 64-bit
  signal whose top bit is set never returns, because the reduction shifts a
  negative native integer right arithmetically until it reaches zero. Parity
  is therefore proved but not simulated at 64 bits; a test fails as soon as
  ROHD is fixed so that the exclusion is removed. Any design reducing a
  64-bit bus with `xor()`, including the HCL parity components, is affected.
- **Icarus Verilog 12: wide division.** For operands wider than 64 bits,
  `x / 1` evaluates to zero when the quotient needs more than 64 bits. ROHD,
  the model, and Verilator agree on the correct value, so above 64 bits the
  quotient is compared with Verilator (when installed) instead of Icarus.
- **ROHD: a left shift reduces a constant amount to the width shifted.**
  `a << c` builds its amount as a constant of the width of `a`, so a 40-bit
  value shifted left by 2^100 is unchanged, and by 2^40 + 1 is shifted by
  one, instead of being cleared; `>>>` and `>>` by the same constants give
  zero. ROHD's simulator and its SystemVerilog agree with each other. ROHD's
  own test of this case passes only because its input is zero. A theorem
  pins the present behavior and fails when ROHD is fixed.
- **ROHD: an unknown reset is reported as a repeated assignment.** A
  `Sequential` built with `allowMultipleAssignments: false` throws
  `SignalRedrivenException` when its reset is `X` or undriven at a clock
  edge, although the block assigns each signal once. The transition tests
  therefore start from known inputs, and a test fails when ROHD is fixed.
- **ROHD: unknown values do not follow SystemVerilog.** See
  [Where ROHD's simulator differs](#where-rohds-simulator-differs).
- **ROHD-HCL: `SignMagnitudeDualAdder` shared its components' definition
  name.** Replaying vectors through the generated SystemVerilog gave wrong
  sums although ROHD's simulator was right: the top and the two differently
  configured `SignMagnitudeAdder`s inside it were all named
  `SignMagnitudeAdder_W<n>`, ROHD renamed the top `..._0`, and instantiating
  the generated module by its definition name reached a component adder.
  Fixed by naming it `SignMagnitudeDualAdder_W<n>`.
- **ROHD: an empty field in a structure input cannot be generated.**
  `dumpSystemVerilog()` throws for a module with a typed structure input
  that has a zero-width element, so `FixedToFloat` from a fixed-point type
  with no integer bits simulates but cannot be emitted. That configuration
  is compared with ROHD's simulator alone.
- **These checks: a proof left as `sorry` passed.** The check for Lean's
  warning looked for `'sorry'` in quotation marks, and the pinned Lean
  writes it in backquotes. No committed proof used `sorry`; a test now
  shows that one is refused.
- **ROHD-HCL: `FloatingPointAdderDualPath` did not check its exponent
  width.** It needs at least three exponent bits and threw a `RangeError`
  from inside the constructor for fewer. Fixed by rejecting such formats
  with an error that names the limit; the single-path adder likewise says
  that it needs two.
- **ROHD-HCL: `FixedToFloat` said that E4M3 is unsupported.** Its
  constructor built an `UnimplementedError` for that format without
  throwing it. The conversion meets the specification there, so the
  statement and its documentation were removed.

## Proving properties

`LeanModel.proofFile` produces a file importing the model. For properties at
concrete widths, `bv_decide` closes goals automatically after the generated
definitions are unfolded; `bvDecideTactic()` writes that step:

```dart
final adder = RippleCarryAdder(a, b, carryIn: cin);
await adder.build();
final model = LeanModel(adder, synthesizer: LeanSynthesizer(library: 'RohdHcl'));
await expectLeanProofs(model, '''
theorem ${model.topName}_correct (a b : BitVec 4) (cin : BitVec 1) :
    (${model.topName} a b cin).sum = addWideCarry a b cin := by
  ${model.bvDecideTactic(specifications: ['addWideCarry'])}
''', imports: ['RohdHcl.Spec'], opens: ['RohdHcl.Spec']);
```

Sequential properties are stated over `step` and `out`; a latency of exactly
three is `(T.out (T.step (T.step (T.step s d0) d1) d2) d3).y = f d0` for an
arbitrary starting state `s`. Hypotheses about the state are used
automatically, whole-structure equalities are split with `ext` first, and a
false property is answered with a concrete counterexample.

Properties of unbounded runs are proved by induction: `runState s inputs` is
`inputs.foldl stepIn s`, and `Rohd.runState_invariant` lifts a one-step
preservation proof to every input sequence.

### One proof for every width

With `LeanSynthesizer(genericWidths: true)`, a signal used only in ways that
are the same at every width is given a symbolic width instead of its concrete
one. Those ways are module ports, `Mux` data inputs, flip-flops, conditional
assignments, constants, and the bitwise, arithmetic, comparison, AND and OR
reduction, and shift gates. Connected signals share an implicit parameter
named after their first input port:

```lean
def Buffer.cycle {w_d : Nat} (s : Buffer.State w_d) (clk reset valid ready : BitVec 1)
    (d : BitVec w_d) (tag : BitVec 3) : Buffer.Cycle w_d
```

Anything that slices, indexes, concatenates, extends, or XOR-reduces a signal
fixes its width, as `tag` is fixed above by selecting one of its bits. The
consequences:

- Instances of every payload width yield the *same* definition, which
  `LeanDefinition.contentHash` makes checkable without Lean. Building one more
  width and comparing hashes certifies that instance against every theorem
  already proved.
- The hash is what ties a theorem to an instance. A generator that derives a
  constant, a shift amount, or its structure from the width produces a
  different definition at each width, and the theorem then covers only the
  widths whose definitions match.
- Theorems quantify over the width. `bv_decide` needs concrete widths, so
  these use `bv1_cases`, which splits each one-bit control variable into its
  two values, followed by `simp`; `bv1CasesTactic()` writes that step.
  Destructure the state first when the goal depends on one-bit state fields
  that no hypothesis fixes.

Among HCL components, the two-cycle latency of `ReadyValidElasticPipeline`
and the latency and reset of `ShiftRegister` are proved for all data widths.

### One theorem for every size of a generator

A generator that derives its structure from a parameter gives a different
definition at each value, so a symbolic width does not cover it. What does is
a property of the structure that is cheap to check on each instance, with one
theorem that the property is enough. The instance is then covered by the
check, not by a proof of its own, at any size.

Prefix networks are done this way. `PrefixCertificate` records, from the
network as built, which wires each use of the operation was given.
`lean/RohdHcl/Spec/PrefixNetwork.lean` states the property and proves it
sufficient:

```lean
/-- The first and last input of a wire, when every operation in it joins a
run of consecutive inputs to the run that follows it. -/
def PrefixTerm.span : PrefixTerm → Option (Nat × Nat)

theorem prefix_of_certified {op : α → α → α}
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (x : Nat → α)
    (outputs : List PrefixTerm) (certified : prefixCertified 0 outputs = true)
    (i : Nat) (h : i < outputs.length) :
    outputs[i].eval op x = PrefixTerm.ordered op x 0 i
```

The theorem holds for every associative operation, on values of any type, at
every number of inputs and whatever the shape of the network, and rests on
Lean's kernel alone. `prefixAdder_carry` and `prefixAdder_sum` take it to
addition: over the carry groups of `a + b + carryIn`, output `i` of any
certified network generates the carry out of position `i`, and the sum bits
formed from those carries are those of the sum, at every width.

What is checked, and what each part rests on:

| Part | How | Covers |
| --- | --- | --- |
| A certified record computes ordered prefixes | proved once in Lean | every size, shape, associative operation and payload |
| The record of an instance is certified | `PrefixCertificate.isPrefix` in Dart, in milliseconds | that instance; `Ripple`, `Sklansky`, `KoggeStone` and `BrentKung` at 1 to 66 inputs and around 128 and 256, and the networks inside the adder, scans, incrementer and decrementer |
| The Dart check is Lean's `prefixCertified` | the same records checked by Lean's kernel | the four networks at 1, 2, 3, 5, 8 and 13 inputs, and at 64 inside an adder; three wrong networks refused by both |
| The record is the hardware | `bv_decide`: the translated network equals its record evaluated with an operation that is not commutative | the four networks at 1, 2, 3, 5, 8 and 13 inputs |

At other sizes the record is taken to be the hardware because it is read
from the same connections that the translator reads. It does not depend on
the operation or the payload: an adder's network over
`GeneratePropagate` records has the record of the same network over single
bits. For a network inside a `ParallelPrefixAdder`, Lean checks the record
against the hardware at whatever width is built; see
[Adders of every width](#adders-of-every-width).

A simulation cannot stand in for the certificate. A network that gives the
operation its arguments the wrong way round, or combines an input twice,
passes an OR scan on every input, since OR is commutative and combining a
value with itself changes nothing; both are refused. For the same reason the
hardware of a correct network *is* the record of one that repeats inputs when
the operation is a carry group's, and that record is still refused: a
certificate is for every associative operation, not for the one in hand.

The certificate says nothing of what surrounds the network, such as how an
adder forms its carry groups and sum bits; those are the same at every bit
and are proved with the whole adder at the widths in the table below.

#### Compression trees

A compression tree is covered the same way. `CompressionCertificate` records
the compressors between the input rows and the output rows of a tree, by
following each output bit back through the hardware as built: through
connections, concatenations and slices to a `Compressor2` or `Compressor3`
or to a bit of an input row. Nothing is taken from the generator's own
account of what it placed. `lean/RohdHcl/Spec/CompressionTree.lean` states
when a record is certified and proves what follows:

```lean
/-- Whether every wire is used exactly once at its own weight: each input
and each compressor output is taken by one compressor of its column or
sits at the position of its column in one output row, and nothing else
does. -/
def CompressionRecord.certified (record : CompressionRecord) : Bool

theorem CompressionRecord.keeps_sum (record : CompressionRecord)
    (certified : record.certified = true) (inputs : List Bool)
    (sized : inputs.length = record.columns.length) :
    weighted (compressed inputs record.steps) (outputWires record.rows) % 2 ^ record.width =
      weighted inputs (inputWires 0 record.columns) % 2 ^ record.width
```

`weighted` counts a set wire of column `c` as `2 ^ c`, and `compressed` gives
the value of every wire. So the output rows add up to the input rows, each
shifted to its place, modulo two to the width: for any number of rows of any
widths and shifts, and whatever compressors are placed where. A carry out of
the last column is dropped, and a 4:2 compressor is the two full adders it
is made of. The theorem rests on Lean's kernel alone.

| Part | How | Covers |
| --- | --- | --- |
| A certified record keeps the sum | proved once in Lean | every width, arrangement of rows and placement |
| The record of an instance is certified | `CompressionCertificate.keepsSum` in Dart, in milliseconds | that instance; the trees of multipliers of radix 2, 4 and 16 at 4 to 16 bits, signed and not, and at 32 and 64 bits, with 3:2 and 4:2 compressors and a delay table; of a multiply-accumulate and a dot product; and of 300 arrangements of rows with random widths and shifts |
| The Dart check is Lean's `certified` | the same records checked by Lean's kernel | nine trees of up to 27 input bits; three wrong trees refused by both |
| The record is the hardware | `bv_decide`: each output bit of the translated tree is its wire of the record | the same nine trees: four rows of four bits, rows that are not arranged as partial products are, and the rows of a signed 6-bit radix-4 multiplier, each with 3:2 and 4:2 compressors |
| What the theorem says is what the hardware does | `bv_decide`: the two output rows add up to the shifted input rows | the same nine trees |

The record of a tree of 3:2 compressors is not the hardware of the 4:2 tree
on the same rows, and Lean refuses the claim that it is.

This covers the tree at widths where a multiplier is neither proved whole
nor simulated on every input. It does not cover the partial products that
enter the tree or the adder that follows it: the adder has its own
[contract](#proving-a-component-from-the-contracts-of-what-it-holds), and
the partial products are proved with the whole multiplier at the widths in
the table below. A clocked tree is not recorded.

The check found a defect on its first run over arbitrary rows: without 4:2
compressors, `ColumnCompressor` packed the bits of an output row above the
shift of its input row, which is right for partial products and wrong for
rows in general. Two one-bit rows shifted by 1 and 0, both set, added up to
2. The certificate and a simulation agreed on each of 1,200 arrangements,
of which 309 added up wrongly; an output row that would not pack now keeps
its columns.

#### Sign extension of partial products

A sign extension scheme rewrites the rows of partial products: it inverts
signs, adds stop bits and ones, folds one row's sign into another through
chains of gates. Whether the rewritten rows add up to what the rows were is
a question about the scheme, not about the multiplicand or the multiplier,
and it is answered at any size without a proof of that size.

`signExtensionCertificate` follows each bit of the extended rows back
through the gates the scheme added to the bits and signs of the rows before
it ran, and writes it as a polynomial in those: `x & y` is `x * y`, `!x` is
`1 - x`, `x ^ y` is `x + y - 2 * x * y`. The weighted sum of those
polynomials is compared, factor by factor modulo two to the width of the
product, with the rows before read as signed numbers: each row's bits, less
its top bit carried on, plus its sign. `lean/RohdHcl/Spec/BitPolynomial.lean`
proves that the comparison is enough:

```lean
theorem BitSumRecord.adds_up (record : BitSumRecord) (certified : record.certified = true)
    (values : Nat → Bool) (alone : record.given = [] := by rfl) :
    weightedBits values record.bits % 2 ^ record.width =
      BitPoly.eval values record.count record.total % 2 ^ record.width
```

for any bits, gates and width, on Lean's kernel alone. The check is told
nothing of how a scheme works.

| Part | How | Covers |
| --- | --- | --- |
| A certified record adds up | proved once in Lean | every size, scheme and arrangement of gates |
| The record of an instance is certified | `BitSumCertificate.addsUp` in Dart; half a second at 64 by 64 bits | that instance; `Brute`, `StopBits`, `Compact` and `CompactRect` in radix 2, 4, 8 and 16, each at nine shapes to 32 by 32 bits and four pairings of signedness; and 64 by 64 inside a multiplier |
| The Dart check is Lean's `certified` | the same records checked by Lean's kernel | six matrices of up to 12 operand bits; two wrong schemes refused by both |
| The record is the hardware | `bv_decide`: each bit of the extended rows is its bit of the record | the same six |
| What the theorem says is what the hardware does | `bv_decide`: the extended rows add up to the rows before as signed numbers | the same six |

Signedness selected at run time is not recorded. The last digit of an
unsigned multiplier is never negative, and its row's sign is taken to be
clear.

The check finds what is wrong as well as that something is. Of the stop-bit
scheme in radix 2 as it was, it says at 4 by 7 bits that the bits are 1024
away from what they are to add up to: the one that was missing.

This is half of what the rows need. The other half is that each row before
extension is its Booth digit times the multiplicand. The next check takes
both halves at once.

#### Partial products of any width

`partialProductCertificate` does not stop at the rows before extension. It
follows each bit of the extended rows on through the selection of a multiple
and the encoding of the multiplier to the bits of the two operands, and
compares the weighted sum with the product of the operands, itself a
polynomial: one term for each pair of a bit of one and a bit of the other.
Nothing of Booth recoding is stated. If the encoder, the selector and the
scheme together make rows that add up to the product, the polynomials agree,
and if they do not, they differ.

Three, five, six and seven times the multiplicand, which radix 8 and 16
select from, are made with an adder, and the polynomial of a carry chain
grows with every bit. So those multiples are not followed. Their bits are
numbered like the operands', and the record is *given* that each reads as
that many times the multiplicand: a polynomial that is known to be a
multiple of two to the width, which the check takes as many times as cancel
the multiple's bits. `lean/RohdHcl/Spec/ProductRows.lean` proves what is
given, and what follows from a record that passes, for operands of any
widths:

```lean
/-- A multiple of a number made one bit wider than `columns`, as the
multiples of a multiplicand are, is in its low `columns` the multiple of
the number. -/
theorem widenAs_multiple (signed : Bool) (multiple columns width : Nat) {n : Nat} (a : BitVec n)
    (positive : 0 < n) (some : 0 < multiple) (narrow : n ≤ columns)
    (fits : multiple * 2 ^ n ≤ 2 ^ columns) (wide : columns ≤ width) :
    widenAs signed width
        ((BitVec.ofNat (columns + 1) multiple * widenAs signed (columns + 1) a).setWidth columns) =
      BitVec.ofNat width multiple * widenAs signed width a

theorem timesThree (w : Nat) (x : BitVec w) : (x <<< 2) - x = BitVec.ofNat w 3 * x

theorem BitSumRecord.rows_are_product (record : BitSumRecord)
    (certified : record.certified = true) (signedA signedB : Bool) {n w : Nat}
    (a : BitVec n) (b : BitVec w)
    (total : record.total =
      BitPoly.times (BitPoly.number signedA 0 n) (BitPoly.number signedB n w))
    (inside : n + w ≤ record.count) (values : Nat → Bool)
    (isA : ∀ i, i < n → values i = a.getLsbD i)
    (isB : ∀ i, i < w → values (n + i) = b.getLsbD i)
    (holds : ∀ pair ∈ record.given,
      (2 ^ record.width : Int) ∣ BitPoly.eval values record.count pair.2) :
    weightedBits values record.bits % 2 ^ record.width =
      (readAs signedA a * readAs signedB b) % 2 ^ record.width
```

with `timesFive`, `timesSix` and `timesSeven` alike. All rest on Lean's
kernel alone, and none names a width.

| Part | How | Covers |
| --- | --- | --- |
| A certified record's bits add up to the product | proved once in Lean | operands of any widths, any radix, scheme and gates |
| A multiple made with an adder is that multiple | proved once in Lean, from how the selector makes it | any width |
| The record of an instance is certified | `BitSumCertificate.addsUp` in Dart; at 64 by 64 bits, 1.5 s in radix 2 and 4, 6 s in radix 8 and 45 s in radix 16 | that instance; four schemes in radix 2, 4, 8 and 16 at four shapes with each pairing of signedness, and at two shapes with either or both selected by a signal; 64 by 64 inside a multiplier; 32 by 32 in radix 16 |
| The selector makes each multiple as the theorem has it | in Dart: the multiple is a sum or difference of two words that come to it | the same instances |
| The Dart check is Lean's `certified` | the same records checked by Lean | seven matrices to 16 by 16 bits; one set of rows refused by both |
| The record is the hardware | `bv_decide`: each bit of the rows is its bit of the record, and each multiple is the theorem's | the same seven |
| What the theorem says is what the hardware does | `bv_decide`: the rows add up to the product of the extended operands | six of them, to 12 operand bits |

Lean's kernel evaluates the check of a record up to 12 operand bits in
radix 2 to 8. It is slow on the polynomials of radix 16, and at 16 by 16
bits, where Lean's compiler evaluates the check instead (`native_decide`,
three seconds) and the proof rests on the compiler as `bv_decide` does.

Signedness selected by a signal is one more numbered bit for each operand
it selects: the operand's last bit counts as negative where that bit is
set, which is one more term of the polynomial. The check covers both
settings at once, by the theorem `BitSumRecord.adds_up`. One such matrix is
tied in Lean as the others are; that its total is the product of the
operands as the signals have them read is not a theorem of every width
yet, and is shown there by `bv_decide`.

What remains per instance is the check, which is not a proof of that size:
at 64 by 64 bits it compares 4,096 terms. What remains unproved above the
tied sizes is that the recorder reads the hardware rightly, as for
[prefix networks](#one-theorem-for-every-size-of-a-generator) and
[trees](#compression-trees).

#### Multipliers from their parts

A multiplier is partial products, a compression tree and an adder. Proved
whole against the product it is out of reach above 8 bits. Proved by parts
it is not, because each part has a statement that does not grow with the
others.

**The rows add up to the product.** This is now covered at every width by
[the check above](#partial-products-of-any-width); the proof here came
first, is of each width, and is kept because it ends in a Lean theorem
about the hardware's rows, which `product_of_tree` uses.
A sign extension scheme moves bits
between rows and folds constants in, so no row of the matrix is one Booth
digit times the multiplicand. But each bit of the matrix depends on few
digits of the multiplier, and the bits that depend on the same digits, at
their weights, are those digits times the multiplicand and a constant; the
constants add up to zero. `test/formal/hcl/booth_rows_proof.dart` finds
these parts by simulation and writes the proof: each part by `bv_decide`,
which is a problem as wide as the multiplicand and a few bits of the
multiplier, and then one theorem of `lean/RohdHcl/Spec/Booth.lean`:

```lean
/-- `a` times Booth digit `row` of `y` in radix `2 ^ (most + 1)`, at the
weight of that digit. -/
def boothRow (most : Nat) (a y : BitVec w) (row : Nat) : BitVec w

theorem boothRows_eq_mul (most : Nat) (a y : BitVec w) (rows : Nat)
    (signed : y = (y.setWidth (rows * (most + 1) + most + 1)).signExtend w) :
    boothRows most a y (rows + 1) = a * y
```

The theorem holds in every radix, at every width and for every number of
rows, and rests on Lean's kernel alone. The parts are only a plan: nothing
is assumed of how they were found, and Lean refuses a plan that is wrong.
The same code proves every scheme and radix tried, since it is told nothing
of how a scheme works.

**The product follows from the tree's law.** `product_of_tree` proves that
the multiplier computes `a * b` given only that its tree's two output rows
add up to its input rows. The matrix and the tree are not unfolded: the
matrix is known by the theorem above, the tree by its law, and the adder is
`+`.

| Proved | Sizes | Time |
| --- | --- | --- |
| Rows add up to the product: `CompactRectSignExtension` in radix 2, 4, 8 and 16, signed and not, with either operand the wider; `BruteSignExtension` and `StopBitsSignExtension` in radix 4 | 8 by 8 to 16 by 16 and 12 by 20 | about 10 s each |
| `CompressionTreeMultiplier` computes the product, with the tree's law proved by `bv_decide` | 6 and 12 bits signed, 8 bits unsigned | 3 to 15 s |
| `CompressionTreeMultiplier` computes the product of any tree that keeps the sum of its rows | 16 bits unsigned, 32 bits signed | 15 s, 2 minutes |

Above 12 bits `bv_decide` does not prove the tree's law (not in ten minutes
at 16 bits), so there the theorem is stated for any tree that keeps the sum,
and that this tree does is what its
[certificate](#compression-trees) says, checked in the same test. That one
step is checked in Dart, not by Lean, at those sizes: the record of a tree
is tied to the hardware in Lean only up to 27 input bits.

The two records can also be composed. `CompressionRecord.output_adds_BitSumProduct`
proves that a certified partial-product record followed by a certified
compression tree has output rows equal to the operand product modulo their
width. `lean_hcl_partial_product_test.dart` pilots this at 4 by 4 bits: Lean
ties the generated partial-product bits to their record, ties the compressor
outputs to its record, and proves the bridge between the two input lists.
This stops at the compressor's two output rows; it does not yet include the
final adder or prove the full multiplier output from these composed records.

Rows that do not add up to the product are refused before any proof is
written, and by Lean when asked directly: of signed operands whose rows are
not sign extended, `bv_decide` gives a pair whose product is wrong.

Looking for the parts found two schemes that were wrong for a signed
multiplier wider than the multiplicand. `StopBitsSignExtension` in radix 2,
with both operands signed, left the rows one column short of the product,
so that every bit but its sign was right. `CompactSignExtension` added up
wrongly in many bits wherever the last row's sign lands beyond the
extension of the first, and now uses the rectangular form there. Neither
case is reached by a component of the library.

### Covering a parameter space

A proof by `bv_decide` is of one configuration: it covers every input and
state of it, and says nothing of another width or depth. A component is
proved across its parameters when its theorems are general in them. What
is then left for one configuration is its *binding*: a check, with no
search, that the hardware as built is an instance of what the theorems
are about. Each parameter is covered in one of three ways:

| Coverage | When | What is checked of a configuration |
| --- | --- | --- |
| Symbolic | The hardware does the same to a signal at every value, as to a payload of any width. [One definition](#one-proof-for-every-width) serves them all and the theorems quantify over the value | Nothing new: the binding has the same text at every value, so one that is recorded serves the rest |
| Inductive | The hardware is built differently at each value, as a chain is at each depth. A recursive model written by hand, and theorems proved of it by induction, cover every value | One lemma for that value, which opens only the connections between the parts |
| Enumerated | The parameter has a few values, such as whether a port is present | A binding for each |

ROHD's `ParameterSpace`, exported by `package:rohd/lean.dart` and the local
[`parameter_space.dart`](../test/formal/hcl/parameter_space.dart) compatibility shim, declares
this for a component: its parameters; the regions that are proved, each
with its theorems and its binding; and the regions that are not, each
with the reason. The regions may not overlap. `certify(configuration)`
finds the region of a configuration and checks its binding. In a gap it
reports the reason and certifies nothing. `structureOf(configuration)` is
the text of the binding: configurations with the same text are one
structure, which is how a parameter is seen to be symbolic and how the
edge of a region is found.

The [pilot](../test/formal/hcl/lean_hcl_parameter_space_test.dart) declares
three components in
[`component_parameter_spaces.dart`](../test/formal/hcl/component_parameter_spaces.dart),
and the plain adders are declared [below](#adders-of-every-width):

| Component | Proved for | What is proved | Gaps |
| --- | --- | --- | --- |
| `ShiftRegister` | a plain payload of any width; any depth; with and without an enable; with no reset or a synchronous reset to zero | the whole state after any run of enabled edges; a latency of exactly the depth; an edge that is not enabled changes nothing; a reset sets every stage to zero; the output and each tap is its stage. With no stages, the output is the input | asynchronous reset; a reset value other than zero; a structured payload; a payload of no bits |
| `ReadyValidRegister` | a plain payload of any width | as the pipeline, at one stage; the four status outputs say whether a beat is held | a structured payload; a payload of no bits |
| `ReadyValidElasticPipeline` | registered stages; a plain payload of any width; any depth | beats leave in the order they entered, none lost and none repeated, on any run between resets and under any backpressure; an empty pipeline offers a beat exactly `depth` edges after taking it, whatever is offered behind it and whatever the consumer does, and nothing before; full and not read, it refuses a beat and holds every stage; a reset empties it; `occupancy` is the number of beats held after a reset and any run, so `empty` and `full` say what they should | fall-through stages; a structured payload; a payload of no bits |

The models are in
[`ShiftChain.lean`](../lean/RohdHcl/Spec/ShiftChain.lean) and
[`ElasticPipeline.lean`](../lean/RohdHcl/Spec/ElasticPipeline.lean). A
pipeline is a list of stages that each hold a beat or nothing; the list
may be of any length and the beats of any type. One fact is asked of a
machine, that it is such a list:

```lean
structure ElasticPipelineView.Refines (view : ElasticPipelineView State Input Data)
    (depth : Nat) : Prop where
  positive : 0 < depth
  depth : ∀ s, (view.slots s).length = depth
  edge : ∀ s i, view.slots (view.step s i) =
    slotsEdge (view.slots s) (view.reset i) (offer (view.valid i) (view.data i)) (view.ready i)
  accepts : ∀ s i, view.upstreamReady s i = slotsReady (view.slots s) (view.ready i)
  offers : ∀ s i, offer (view.downstreamValid s i) (view.downstreamData s i) =
    slotsOut (view.slots s)
```

Every law in the table follows from it for any `depth` and `Data`, by
induction on the list. The order of beats is the
[stream contract](#comparing-queue-streams-without-fixing-latency) of the
queues, so a pipeline composes with a queue or another pipeline by
`StreamContract.cascadeAcrossLinks`. The inductive step is the same
argument: the stages after the first are a shorter pipeline, whose
accepted beats are what the first stage delivers.

The binding of a pipeline of `depth` stages is the proof of `Refines
depth` for its generated definition, with the payload width a variable.
It first proves three laws of the stage definition, for every width: when
it is ready, what it holds next, and that it offers what it holds. It
then unfolds only the pipeline's own definition, which is the stages
connected in a row, rewrites each stage by those laws, and is left with
the two sides alike. Nothing is searched, and nothing depends on what is
being proved of the pipeline. Then the general theorems are stated of the
ports of that hardware, as that the output is valid and is the first beat
`depth` edges after a reset; these are the certificate. Every theorem
named, general or of the instance, is checked to rest on Lean's kernel
alone.

| Binding | Time, when not recorded |
| --- | --- |
| `ReadyValidElasticPipeline` of 4, 16, 32 and 64 stages | 2.6 s, 3.9 s, 6.5 s, 7.6 s |
| `ShiftRegister` with enable and reset, of 16, 64 and 128 stages | 2.7 s, 7.4 s, 29 s |
| Either, at another width of a depth that is bound | none: the text is the same, and is recorded |

A binding that is wrong is refused: a pipeline of three stages is not
bound as one of two.

What this does and does not give:

- The theorems need no sweep. They hold at every width and depth, and are
  proved once, when the Lean library is built.
- A binding is checked for a structure when it is first used, not for
  every structure in advance. Nothing in Lean says that the generator, a
  Dart constructor, builds a row of stages at every depth; the binding
  says so of the depth that was built. This is the place of the
  [certificates](#one-theorem-for-every-size-of-a-generator) of prefix
  networks and compression trees, with the check made by Lean.
- That a width is symbolic is likewise seen of the widths built: the test
  compares five from 1 to 200 bits. A configuration whose definition did
  depend on its width would have a binding of its own text, which is then
  checked for itself and is not taken from the record.
- A binding rests on the translator to Lean, as every proof here does.

The edges of the proved regions were found by building, and each is
tested. A structured payload is packed and unpacked at the ports, so no
width of it is symbolic and its definition is of one layout. The
translator has no model of a signal of no bits, though a `ShiftRegister`
of them can be built. These are gaps, with the fall-through pipeline,
whose stages are a different module, and the resets the model of the
shift register does not have.

A configuration in a gap can still be checked by itself, on every input,
by [whichever of a proof and enumeration costs less](#choosing-between-a-proof-and-enumeration).
That is a check of the configuration and not of the region. A region of
finitely many small configurations can be covered that way in full: the
one-bit adders below are, by cases on their inputs.

#### Adders of every width

An adder is built bit by bit, so its width is an inductive parameter: the
hardware is different at each width and no one definition serves them all.
[`Adders.lean`](../lean/RohdHcl/Spec/Adders.lean) says what each generator
builds at a width `w`, as a recursive function of `w`, and proves that it
adds, for every `w`:

| Architecture | What the generator builds | Why it adds |
| --- | --- | --- |
| `NativeAdder` | the operands and the carry in, each extended by a bit, added | `toNat_add_extended`: no carry is lost in the extra bit |
| `RippleCarryAdder` | `rippleFrom`: a cell for each bit, taking its carry from the one before | `ripple_toNat`, by induction on the width, for any cell that adds its three bits |
| `ParallelPrefixAdder` | `prefixAdderSum`: generate and propagate wires for each bit, a network over them, and sum bits from the carries it gives | `prefixAdder_toNat`, for any [certified network](#one-theorem-for-every-size-of-a-generator) of that width, with or without a carry in |

All three come to `bitsValue_carrySum`: sum bits formed from the carries
of `a + b + carryIn`, with the last carry above them, are that sum. The
theorems name no width and rest on Lean's kernel alone.

[`adder_parameter_spaces.dart`](../test/formal/hcl/adder_parameter_spaces.dart)
declares the space, and the
[test](../test/formal/hcl/lean_hcl_adder_parameter_space_test.dart) binds
instances of it:

| Region | Covered by |
| --- | --- |
| `NativeAdder`, 1 or more bits, with and without a carry in | the theorem and a binding |
| `RippleCarryAdder` and `ParallelPrefixAdder` with `Ripple`, `Sklansky`, `KoggeStone` or `BrentKung`, 2 or more bits, with and without a carry in | the theorems and a binding |
| The same five at 1 bit | cases on the 4 or 8 inputs. A one-bit operand is not sliced into bits, so this hardware is not the first of the family the theorems are about |
| `NativeAdder` of no bits | a gap: it can be built, and the translator has no model of it |

The binding of a width is the statement that the generated definition is
the recursive function at that width, and is checked by unfolding both
with the gates left closed, so that only the connections are compared.
For a prefix adder it is preceded by the check that the record of the
network is certified. From the binding and the theorem, the certificate
is the same statement that `bv_decide` proves of one width:

```lean
theorem KoggeStoneAdder_W64_CarryIn_adds (a b : BitVec 64) (carryIn : BitVec 1) :
    (KoggeStoneAdder_W64_CarryIn a b carryIn).sum = addWideCarry a b carryIn
```

The record of a network is no longer taken on trust here. It is read from
the hardware in Dart, but the binding fails unless the generated
definition is the adder around the network *as recorded*, so a record
that misread the hardware is refused. A Kogge-Stone adder is not bound to
the record of a Brent-Kung network, a prefix adder whose network takes
its operands in the wrong order has no certified record, and a chain of
cells that drops a carry is not `rippleFrom`. Each is refused in a few
seconds. With the gates open the last took ten minutes to refuse, since
Lean then looks for another way in which the two might agree.

What a binding costs, when it is not recorded, with a carry in:

| Width | `Native` | `RippleCarry` | `Ripple` prefix | `Sklansky` | `KoggeStone` | `BrentKung` |
| --- | --- | --- | --- | --- | --- | --- |
| 64 | 2 s | 3 s | 8 s | 10 s | 14 s | 10 s |
| 128 | 2 s | 6 s | 17 s | 20 s | 26 s | 16 s |
| 256 | not measured | 20 s | 57 s | 81 s | 170 s or more; [see below](#a-definition-too-large-to-elaborate) | 60 s |

A binding is not cheaper than a search at these widths. `bv_decide`
proved the Brent-Kung adder at 64, 128 and 256 bits in 3, 8 and 27
seconds, and the Kogge-Stone adder at 128 bits in 19; the other
architectures were not compared. What the binding gives instead is that
the theorem is of every width and is proved once; that an instance rests
on Lean's kernel alone, where a proof by `bv_decide` also trusts the
compiled checker of its certificate; and that a wrong instance is refused
by a comparison, with nothing to time out.

#### A definition too large to elaborate

A Kogge-Stone adder was at first bound to 179 bits and not at 180. The
cause was in how a model is generated, and was not particular to that
network or to the theorems.

A generated definition is a chain of `let` bindings, one for each gate
and slice, and Lean goes one level deeper for each. Generated files set
`maxRecDepth 4096`. A Kogge-Stone network is a single definition, of
about 27 bindings for each bit at this size:

| Inputs | `let` bindings | Elaborated at that depth |
| --- | --- | --- |
| 128 | 2,691 | yes |
| 179 | 4,068 | yes |
| 180 | 4,095 | no: `maximum recursion depth has been reached` |
| 192 | 4,419 | no |
| 256 | 6,147 | no |

The other networks stay under the limit to 256 bits. A Sklansky network
is a definition for each half, and the ripple and Brent-Kung networks
have fewer operations.

That error is not what was seen at first, because of what follows it.
The network is then not defined, and Lean goes on to elaborate the adder
against a name it does not know: every use of an output of the network
is of a value whose type is not known. Alone, the definition of a
128-bit adder without its network took 3 GB before Lean's limit on work
stopped it, in 37 seconds. A check is given twenty times that limit
(`maxHeartbeats 4000000`), and with it the same definition passed 5.8 GB
in 97 seconds and was still growing when it was stopped. The runs that
met this at 192 and 256 bits were stopped at 8, 12 and 24 GB, before
Lean had printed the first error.

ROHD's translator now writes the depth a definition needs before any
definition of more than 4,000 bindings, for that definition alone:

```lean
set_option maxRecDepth 12934 in
def KoggeStone_… (i0 : BitVec 2) (i1 : BitVec 2) …
```

A smaller definition is written as it was, so no check that is recorded
is set aside; raising the depth in the header of every file would have
changed the text of them all. The 192-bit Kogge-Stone adder is now bound
in 59 seconds, in 2.0 GB, and is in the test. The 256-bit adder is bound
too, in 2.4 GB. It took 170 seconds when first tried, and 6 and 13
minutes in two later runs on a machine that was then in use, so its cost
is not well measured.

Two things remain:

- A generated definition that fails for another reason can still take
  memory without limit in what uses it. A check of a large model is best
  run under a limit on memory until it is known to pass.
- The translator itself follows each path of gates by recursion, and
  runs out of stack on a long one: a chain of 500 gates in one
  definition is translated and a chain of 1,000 is not. No component
  here was found to have such a path: a prefix network is shallow, and a
  ripple adder of 256 bits is translated. A much wider ripple adder was
  not tried.

#### Not covered this way yet

The other adders are still proved at each width in the tables below: the
compound, ones-complement and sign-magnitude adders, and the prefix
scans, incrementer and decrementer, which have the certified network and
no model of what is built around it. So are multipliers: compression
trees and partial products have the general theorem and the check of an
instance, without a binding that Lean checks at every size. Nor are the
queues covered, whose depth sets the widths of their pointers, or
`ReadyValidFixedLatency`.

## ROHD-HCL arithmetic

`test/formal/hcl/lean_hcl_arithmetic_test.dart` and
`lean_hcl_floating_point_test.dart` prove that arithmetic components compute
their specification on every input. Each component is translated, the
translation is compared with ROHD's simulation of the component (on every
input when there are at most ten input bits, otherwise on boundary and
random values), most are also replayed through the generated SystemVerilog
in Icarus Verilog, and the claim is proved with `bv_decide`.
`proveLeanClaims` in `test/formal/hcl/lean_hcl_test_helpers.dart` does all
of that for a list of components in one Lean build.

The widths in this table are those proved by `bv_decide`. The adders of
its first row are also proved [at every width](#adders-of-every-width).

| Components | Proved | Specification (`lean/RohdHcl/Spec/`) |
| --- | --- | --- |
| `NativeAdder`, `RippleCarryAdder`, `ParallelPrefixAdder` with `Ripple`, `Sklansky`, `KoggeStone`, `BrentKung` | width 4 with and without carry in; width 64 with carry in; prefix trees at width 13 | `addWide`, `addWideCarry` |
| `TrivialCompoundAdder`, `CarrySelectCompoundAdder` (4-bit blocks, one block, ones-complement blocks) | widths 4, 8, 13, 64 | the sum and the sum plus one |
| `OnesComplementAdder` (add, subtract, end-around carry out, runtime subtract), `SignMagnitudeAdder`, `SignMagnitudeDualAdder`, `CarrySelectOnesComplementCompoundAdder` | width 6 | `signedValue` of the result is the signed sum |
| `ParallelPrefixOrScan`, `ParallelPrefixPriorityFinder`, `ParallelPrefixIncr`, `ParallelPrefixDecr` | widths 8, 64 | `orScan`, `lowestSet`, `x + 1`, `x - 1` |
| `UnsignedAddWithOverflow`, `UnsignedMulWithOverflow` | width 4, each result width | truncated result and whether bits were lost |
| `AbsoluteValue`, `Log2Ceil`, `CeilDivide` | widths 4 and 8 or 16 | `magnitudeWide`, `isLog2Ceil`, `isCeilDivide` |
| `NativeMultiplier`, `CompressionTreeMultiplier` (radix 2 and 4, signed) | widths 4, 6 | the product of the extended operands |
| `CompressionTreeMultiplier` [from its parts](#multipliers-from-their-parts) | 6, 8 and 12 bits; 16 and 32 bits given the tree's certificate | the product of the extended operands |
| `PartialProduct` rows in radix 2, 4, 8 and 16 with three sign extension schemes | to 16 by 16 and 12 by 20, and 32 by 32 inside a multiplier | the rows add up to the product |
| `PartialProductGenerator` rows in radix 2, 4, 8 and 16 with four sign extension schemes, [by a check and one theorem](#partial-products-of-any-width) | any widths; checked to 64 by 64 | the rows add up to the product |
| `FloatingPointAdderSinglePath`, `FloatingPointAdderDualPath` | every rounding mode at E2M3 or E3M2; E3M3, E3M4, E4M3, E5M2; a wider result mantissa; equal to each other at E5M10 | `FP.add` |
| `FloatingPointMultiplierSimple` | every rounding mode at E3M3; E4M5 into E3M2 | `FP.mul` |
| `FloatingPointConverter` | every rounding mode E4M6 to E3M4; narrower, wider, equal | `FP.convert` |
| `FixedToFloat` | signed and unsigned Q8.8 to E8M16; every rounding mode into E3M2; with a predicted or anticipated leading digit | `FP.ofFixed` |
| `FloatToFixed` | exact widths for three formats; every rounding mode into narrower widths | `FP.toFixed` |

### The floating-point specification

`lean/RohdHcl/Spec/Float.lean` states what an operation's result is, rather
than how to compute it: the exact result, rounded once. A finite value is
its sign and its magnitude as a whole number of the format's smallest
subnormal, so a sum is an integer sum and a product an integer product, of
integers wide enough never to overflow. `FP.round` then cuts that magnitude
at the last place the result format holds (the mantissa width below the
leading one, or the smallest subnormal if that is higher) and rounds on what
was cut off, in the direction of a `Rounding` mode. Infinities and NaNs
follow IEEE 754; where the result is a NaN any NaN is accepted (`FP.meets`).
Formats are ordinary arguments, so `FP.add 4 3 4 3 19 .nearestEven` is the
sum of two E4M3 values in E4M3.

The specification is itself checked three ways. Lean proves, for every
magnitude, that each finite value rounds to itself, that rounding is
monotone, that rounding toward zero and toward positive infinity bracket the
value, and that rounding to nearest returns one of those two. A test
compares it with the `FloatingPointValue` model, which is what the
simulation tests compare components with, on every pair of operands of E2M2
and E3M2 for both sum and product in every rounding mode. And a claim made
against the wrong rounding mode is refuted with a counterexample.

The status flags, formats with an explicit leading bit, and subnormals
treated as zero are not specified; the square root, divider, and dot
product are not yet proved.

### Proving a component from the contracts of what it holds

Many components take what they are built from as a function: an adder, a
multiplier, a prefix tree. Others are built of stages that hold state.
Proved as built, a component is proved again for each thing it could be
given, and through every detail of each stage.
`test/formal/hcl/lean_hcl_contracts_test.dart` proves it from what its
parts promise instead.

A `LeanContract` says what a module behaves as, in one of two ways. For a
module without state it gives each output as a Lean term over the inputs:
[`Adder.leanContract`](../lib/src/arithmetic/addition/adder.dart) says that
the sum of a plain adder is `addWide a b`, or `addWideCarry a b carryIn`
when the carry input is present. For any module it gives another
module, written as plainly as can be, with the same ports:
`readyValidStageContract` says that a `ReadyValidRegister` behaves as
`ReferenceReadyValidStage`, twenty lines that take a beat when empty or
giving one up and offer it from the next cycle.

A component can optionally declare a contract in the library using
`LeanContract` from `package:rohd/rohd.dart`; only the proof runner needs
the VM-only `package:rohd/lean.dart`. A declaration says what the component
should do, not which configurations have been proved. A confapp
`Configurator`, when present, supplies an example configuration, not a
contract, a supported parameter domain, or a coverage claim.

`LeanModel.abstracted` gives a model of a component in which each
submodule that a contract applies to is replaced by the definition its
contract gives; the text of that model does not depend on which module is
there. A claim proved of it is recorded once. That the claim holds of the
component as built is two more checks:

- each such submodule meets its contract, which is a check of the
  submodule alone and is shared with every other component that holds it.
  With state, it is that in any cycle, from any state and the state of
  the reference that corresponds to it, every output is the same and the
  next states correspond. A register of the reference corresponds to the
  register of the same name unless the contract says otherwise;
- every output of the component is that of the model if they do, likewise
  from states that correspond, which needs no search.

`LeanChecks.addContractChecks` adds both, and
`proveLeanClaimsFromContracts` does all of it for a component built in
several ways.

| Component | Proved from | For | Size |
| --- | --- | --- | --- |
| `CompressionTreeMultiplier` | `Adder.leanContract` | the six architectures of adder | 6 bits |
| `OnesComplementAdder`, subtracting | `Adder.leanContract` | the six architectures of adder | 6 bits |
| `FloatingPointAdderSinglePath`, round to nearest even | `Adder.leanContract` below the carry-select and ones-complement wrappers | the six architectures of the inner adder | E2M3 |
| `ReadyValidElasticPipeline`: a beat comes out after exactly as many cycles as there are stages; a full pipeline that is not read takes nothing and moves nothing; the count of beats is the number of stages holding one, after a reset and after every cycle from then | `readyValidStageContract` | `ReadyValidRegister` | 1 and 3 stages of 8 bits |
| `Fifo`: see below | `storageContract` | `RegisterFile` | 1, 2, 3, 5, 8 and 32 entries of 8 bits |

For the pipeline, `pipelineNext_count` proves by induction over an arbitrary
list of occupied stages that each edge preserves the beat count after
accounting for accepted and delivered beats. `pipelineFull_stalls` likewise
proves that a full list stalls and holds under downstream backpressure. The
contract test ties both results to generated pipelines of depth 1 and 3. The
order of beats, the exact latency and the occupancy count are proved at every
depth and payload width in
[Covering a parameter space](#covering-a-parameter-space).

A module that is a cycle late does not meet a contract that is not: the
check of the submodule fails with the state and input that show it. One
whose outputs depend on its inputs within the cycle where the reference's
do not, as `ReadyValidFallThroughBuffer` against the stage, is refused
before any check, because the component would be written differently
around it.

#### Reusing a contract below the first level

Pass `recursive: true` to `LeanModel.abstracted` to look for matching
contracts through combinational children. In the single-path
floating-point adder, the same `Adder.leanContract` applies behind the
carry-select and ones-complement wrappers; neither wrapper needs a new
contract. The six inner architectures generate identical normalized
Lean definitions, so the E2M3 nearest-even theorem is checked once.
The links unfold the affected wrappers' wiring, not the contracted
leaves. A separate leaf check still rejects an incorrect replacement
even when the parent theorem is already cached.

The [compression-product matrix](../test/formal/hcl/lean_hcl_compression_products_test.dart)
shares the same law across 18 final-adder sites: a multiplier, MAC,
and two-product dot product for three delay tables, each with and without
4:2 compressors. Only three native-adder definitions (9, 10, and 12 bits)
need child proofs. The parent proof and its link check all 18 outputs for every
pair of unsigned 4-bit operands and every 9-bit MAC addend. The MAC and
dot results are compared at their output widths.

A current passing proof replaces the full Dart sweep with 25 boundary
vectors. Without optional Lean, the same test runs all 256 original Dart
vectors. The Icarus check retains all 256 vectors, and the test still checks
that each compressor receives the selected delay table. Neither a proof
failure nor missing required Lean can select the simulation alternative.
The signed and clocked tests are separate from this matrix.

The search stops at a matching contract or at an unmatched stateful
child. The top may have state, and direct stateful reference contracts
work as before. Use `plainLocals: true` when implementation-dependent
signal names would otherwise make equivalent wrappers differ. Changing
the wrapper logic itself can still change the normalized model.

What it costs and saves. With the six adders, a 7-bit multiplier took 32 s
proved as built and 16 s from the contract: 6 s once for the multiplier,
and for each adder about half a second that the multiplier is the model
and about a second that the adder adds. Where the component is small it
costs more than it saves: a 32-bit ones-complement subtraction took 11 s
as built and 17 s from the contract, and the count of beats in an 8-stage
pipeline 1.5 s as built and 7 s from the contract, because Lean takes
about a second to read a model before it proves anything of it and each
way of building adds a check. What the pipeline gains is not time: its
theorems no longer depend on how a stage is built, only on the stage being
shown to behave as the reference.

Pass `plainLocals: true` to the `LeanSynthesizer` where a component holds
the same module several times. Signals inside a module are often named
after where it was placed, which makes each placement a definition of its
own; with plain names the eight stages of that pipeline are one
definition, and the count of beats proved as built takes 1.5 s and not
5.9 s.

#### Storage

`test/formal/hcl/lean_hcl_storage_test.dart` has two things.

What every memory does, stated by its ports alone, so that it can be
asked of anything with read and write ports: after a reset every entry
is zero; with nothing written every entry stays; what is written to an
entry is what a read of it gives in the next cycle, whatever is written
in that cycle (a read sees the entry as it was before a write of the same
cycle) and whatever an earlier port wrote (the later port wins); a write
leaves every other entry as it was; a write to an address that is of no
entry changes none. Each is of two cycles from any state. They are proved
of `RegisterFile` and of `ReferenceMemory`, the forty lines that
`storageContract` says a `RegisterFile` behaves as, at 1, 2, 3, 4 and 5
entries with one port of each kind or two.

And a `Fifo` proved with the reference in place of its `RegisterFile`, in
theorems of one cycle from any state in which the pointers are at entries
and a full FIFO has them together, which a further theorem shows every
cycle and a reset to keep:

- a beat written when it is not full goes into the entry the write
  pointer is at, nothing else changes, and one more is held;
- a read when it is not empty gives the entry the read pointer is at,
  changes no entry, and one fewer is held;
- both in one cycle give the oldest, take the new, and hold as many;
- full is when as many are held as there are entries, empty when none,
  and a beat can go in when it is not full or one is being read.

The depths are one entry, ones that fill the pointers (2, 8, 32) and ones
that wrap short of that (3, 5). Theorems of one cycle do not grow with
what a FIFO can hold as a run of cycles does: at 16 entries they take 4 s
and at 64 entries 15 s. That beats come out in the order they went in is
also proved outright at 3 entries, filled from a reset and emptied. That
proof is where the contract pays: at 5 entries it took 39 s as built and
18 s from the contract, and at 8 entries it did not finish in 300 s as
built and took 190 s from the contract.

A two-state model has zero where a `RegisterFile` gives unknown, for a
read that is not enabled or is of no entry, and so does the reference.
Nothing here relies on that: every read in these theorems is enabled and
of an entry.

#### Ready/valid wrappers from FIFO laws

The [FIFO contract](../lean/RohdHcl/Spec/Fifo.lean) describes logical
contents by occupancy and index, with index zero the oldest item. It
does not prescribe addresses, pointer arithmetic, storage implementation,
or the value of an invalid payload. A legal cycle returns the old head
on a dequeue, preserves the order of every retained item, and appends
an accepted item. An empty fall-through transfer retains nothing.

The [wrapper proofs](../test/formal/hcl/lean_hcl_fifo_contract_test.dart)
first prove those laws of the generated `Fifo`. They then prove
`ReadyValidFifo` and ring-backed `ReadyValidQueue` against the laws,
with the core transition and storage view kept opaque while checking
the wrappers. The two legacy admission policies share one child proof.
The checks cover no acceptance while full unless the policy permits
replacement and a head transfers, stable valid and data under stall,
registered versus fall-through visibility, and synchronous clear.
For the ring queue they also prove that occupancy and the almost-full
and almost-empty flags describe retained items. The invariant is
proved to hold over any number of steps after reset or flush, not
just a bounded trace.

The 4-bit checks cover legacy depth 3 with both replacement settings,
registered rings at depths 1 and 3, and a fall-through ring at depth 3.
Both depth-three ring policies are also proved at 8 bits, with
almost-full at two entries, almost-empty at one, and synchronous flush.
The logical laws are independent of physical storage; the generated
implementations are certified at these concrete geometries. This is a
theorem-based proof in Lean, not automatic substitution of a reference
through `LeanModel.abstracted`.

The 8-bit proofs and the [Dart and Icarus traces](../test/flow_control/ready_valid/queues/ready_valid_queue_icarus_test.dart)
use the same queue fixture. The `eight-bit ring fixtures preserve transfers`
test runs the two 300-cycle random checks if Lean is unavailable. With Lean
available it checks the proof for this fixture instead, reusing a prior
pass only when the model, claim, imports, and toolchain still match. A failed
proof fails the test; it does not fall back to simulation. With
`ROHD_REQUIRE_LEAN=1`, missing Lean is also a failure.

The short Dart and Icarus traces run in either case. They check the sampling
edges and the generated RTL through reset, both empty-queue latencies,
stall, full replacement, wrap, drain, and flush. Other depths,
register-backed queues, typed payloads, and behavior on unknown inputs are
not covered by this substitution.

#### Directional ready/valid attachments

The [attachment proof](../test/formal/hcl/lean_hcl_ready_valid_attachments_test.dart)
checks the generated `ReadyValidIngressAttachmentPolicy` and
`ReadyValidEgressAttachmentPolicy` wiring for arbitrary payload widths. Lean
proves ingress ready and accept mapping, egress valid and transfer mapping,
and payload preservation. The generic `ReadyValidLink` laws state that a
directly connected source and sink observe the same transfers over any finite
sampled trace, and that a source's stable-under-stall guarantee passes through
the link. The generated adapter proofs instantiate those laws: ingress maps
the source boundary to a core admission action, and egress maps a core offer
to the downstream boundary. They do not prove that the core itself retains
its offer.

Within a shared no-clear epoch, `StreamContract.cascadeAcrossLinks` composes
two components' conservation equations when the downstream accepted trace is
the upstream delivered trace. It preserves order by placing downstream-
retained data before upstream-retained data. The test also checks an
identity-core example where both adapters preserve the same cycle's valid,
ready, and payload. For a stateful or data-transforming core, its own contract
must establish the relation between accepted inputs and offered outputs; that
relation is not inferred from the adapters. Static `ReadyValidContract`
dependency metadata and whole-network combinational-cycle freedom are not yet
proved by these Lean laws.

#### Composition invariants

- **Ready/valid:** The [FIFO contract tests](../test/formal/hcl/lean_hcl_fifo_contract_test.dart)
  also bind a generated three-entry ring queue directly to a registered
  ready/valid stage at four payload bits. The parent proves that both ends
  see the same transfer, that reset or flush clears both children, and that
  the downstream's retained beats precede the upstream's. The one-edge
  `StreamContract.cascadeEdge` law cancels the shared transfer. The checked
  child stream contracts then give conservation on every finite prefix
  after a clear. The output also preserves its valid payload across a stall,
  even when the upstream queue can still take work. These are sampled,
  known-bit safety proofs, not a network-wide progress guarantee.
- **Credit-based:** [`Credit.lean`](../lean/RohdHcl/Spec/Credit.lean) conserves
  available credits plus forward reservations, retained beats, and credits
  in flight back to the sender. Each move consumes its pool as of the start
  of the edge; a return cannot fund a send on that same edge. An epoch starts
  with all receiver slots available and no traffic or returns in flight.
  The FIFO test binds credit release to an actual retained dequeue on a
  one-entry fall-through FIFO: an empty bypass does not release a slot, but
  a full replacement does. The same [FIFO contract tests](../test/formal/hcl/lean_hcl_fifo_contract_test.dart)
  also bind a complete synchronous pilot: a two-entry, non-bypassing FIFO,
  a one-edge forward register, and a one-edge credit-return register.
  Shared reset restores both credits and clears all in-flight work. On every
  subsequent edge, the sender spends only an existing credit and every
  arrival has room even if the consumer never takes a beat. Each retained
  dequeue drives the return register once; the sender can spend that credit
  only after sampling the registered return. The parent uses the FIFO's
  checked count and release laws without unfolding its storage. A mutant
  that repeats one return on the next edge violates the budget on a trace
  starting at reset. Dart, Lean, and generated SystemVerilog also replay a
  full-buffer stall and recovery. This is a proof of the pilot geometry and
  timing, not of arbitrary credit interfaces, reset domains, or link delays.
- **Scheduled cores:** [`PipelineTiming.lean`](../lean/RohdHcl/Spec/PipelineTiming.lean)
  proves that serial latencies add and paths of equal latency can join on
  the same input sample. The [fixed-latency tests](../test/formal/hcl/lean_hcl_fixed_latency_test.dart)
  bind a generated registered sum followed by a registered inversion:
  after exactly two shared advancing edges, the result, valid, and tag refer
  to the same sample. Lean rejects moving the tag a cycle earlier or later.
  The theorem holds at every position of the sampled, reset-free input
  sequence; it does not cover independently stalled paths.

#### Fixed-latency tracker: one-cycle pilot

The [tracker proof](../test/formal/hcl/lean_hcl_fixed_latency_test.dart)
checks a generated `FixedLatencyTracker` with latency 1, initiation interval
1, and capacity 2. Its invariant bounds outstanding work by capacity, bounds
completed-but-unretired work by outstanding work, and relates that count to
the single in-flight completion bit. An induction over arbitrary input traces
shows the invariant holds from reset. Separate theorems check reset clearing
and that a completion in the next cycle matches the current accepted pulse,
when reset is inactive on both edges.

The reset and cycle-alignment theorems are kernel-audited. The concrete
one-step invariant is checked with `bv_decide`, then lifted to arbitrary
traces by induction. Other latency, initiation-interval, and capacity values
are not yet covered.

The same test includes an end-to-end `ReadyValidFixedLatency` pilot: a
one-cycle identity core, 4-bit payloads and IDs, initiation interval 1, and
capacity 2. A concrete trace accepts two requests, blocks a third while the
result queue is full and the consumer is stalled, then accepts that request
on the same edge the oldest result retires. It checks ordered payload/ID
results and no error on this trace. From the full, stalled state, a
kernel-audited fixed-point theorem and induction prove the state remains
unchanged through any number of cycles with the same stable request and
downstream backpressure. A `bv_decide` theorem also checks that the request
remains blocked while the oldest payload and ID remain valid at the output.
This is not yet a proof for arbitrary request traces or other wrapper
configurations, latencies, initiation intervals, or capacities.

#### Comparing queue streams without fixing latency

The [stream contract](../lean/RohdHcl/Spec/ReadyValid.lean) counts a beat
only when both `valid` and `ready` are high at the sampling edge. Starting
after a synchronous reset or flush, on every finite prefix before the next
clear, Lean proves:

```text
delivered beats ++ retained beats = accepted beats
```

The indexed FIFO laws give this equation on one edge, including a full
replacement and an empty fall-through transfer. Induction extends it to
arbitrarily many edges, with no restriction on backpressure. Once both
queues are empty, equal accepted streams imply equal delivered streams;
the runs may differ in length and in when either handshake occurs. A
clear starts a new epoch: the equation does not count transfers on a
reset or flush edge or promise to retain discarded beats.

The [wrapper checks](../test/formal/hcl/lean_hcl_fifo_contract_test.dart)
use the same stream contract for the two legacy admission policies and
the registered and fall-through rings at the geometries above. They also
prove that those queues empty within their depth in cycles when no input
is offered, the consumer is continuously ready, and clear is inactive.
An empty-queue witness delivers the same beat on the accepting edge in
fall-through mode and one edge later in registered mode. This is
known-bit stream equivalence, not cycle-for-cycle interchangeability or
a progress guarantee under arbitrary stalls.

#### Sharing FIFO pointer arithmetic

[`ringSuccessor`](../lean/RohdHcl/Spec/Fifo.lean) advances once and wraps at
the last legal address. Its in-range theorem is proved for every positive
address width. The [pointer checks](../test/formal/hcl/lean_hcl_components_test.dart)
show that `Counter.simple` with unit increment and a standalone `Sum`
both implement this law at depths 1, 3, 5 and 8. They also show that reset
sets the counter to the prefill count modulo depth. `CircularPointer`
agrees on the unit step at the three depths it supports.

Reusing the law does not require substituting the general-purpose
counter hardware. In an isolated depth-5 read/write pointer and
full-detection slice, Yosys 0.33 `synth -flatten` counted 31 cells for
the FIFO's increment-and-wrap logic, 242 for two counters with a
separate `Sum` for lookahead, and 177 when the write counter's next
value was shared. The existing variable-increment `CircularPointer`
in the same slice used 61 cells and does not provide prefill reset or
next-address lookahead. These counts exclude the memory and occupancy
counter. The FIFO keeps the small RTL and shares the next write
address between pointer update and full detection.

#### Associative memory and CAM migration

The [associative specification](../lean/RohdHcl/Spec/Associative.lean)
describes a table of keys and valid bits. A sampling edge either clears the
table on reset or applies the enabled indexed writes with the specified
port precedence. Writes to addresses outside the table have no effect.
Combinational lookup observes the table before the edge; the same lookup
on the next state sees the committed writes. Match priority selects an
index when keys are duplicated, and a miss returns zero hit and index.

The [refinement proofs](../test/formal/hcl/lean_hcl_associative_test.dart)
relate the generated `Cam` and `ParallelAssociativeMemory` RTL to that
table. They cover reset, updates and invalidation, collision precedence,
lookup, and occupancy flags. For the parallel RTL they also cover lookup
enable, match and validity masks, and one indexed key/valid side read.
One-step refinement implies that the state relation holds over any
number of cycles. The checks use 3-bit keys at 1 entry with one update
and lookup port and at 3 entries with two of each. Both RTLs are checked
with lowest-index selection and highest-port write precedence; the
3-entry parallel RTL is also checked with both priorities reversed.

Migration uses the two refinements rather than unfolding either circuit:
with the same logical state, updates, reset, and known-bit queries,
lookups agree when the replacement's enable is asserted. This is not a
four-state equivalence claim. A separate four-state proof at 3 entries
with one update and lookup port checks CAM's exact case matching: only
a known-valid entry with an identical key, including X/Z, can hit. A
reset followed by storing and querying the same X-filled key gives a
known hit in CAM and an unknown hit in the parallel RTL.

The table specification is independent of the register layout. A
software or behavioral model can be related to it at the same pre- and
post-edge boundaries; a transaction step that returns post-update
lookup results must be compared with the post-edge table. These proofs
do not certify the Dart or SystemC models, other port geometries, or
registered and ready/valid timing policies.

#### A blocking cache from its memory and replacement laws

The [blocking cache specification](../lean/RohdHcl/Spec/BlockingCache.lean)
uses the associative table for tags, indexed storage for data, and a
round-robin cursor that advances only when an allocation commits. The
[cache proofs](../test/formal/hcl/lean_hcl_cache_test.dart) first certify the
ports used on the actual `ParallelAssociativeMemory`, `RegisterFile`, and
`RoundRobinReplacement` children. The parent proofs keep those generated
child implementations opaque and rewrite their port calls using the
certified laws. Both read-during-fill modes use the same child proofs.

Lean checks every one-cycle observation and state transition. A fill hit
writes the matched way without evicting or advancing the cursor. A miss
prefers an invalid way; if all ways are valid, the old victim is offered
and lookups are blocked. While the fill is held and the eviction consumer
is not ready, the tag and data contents and the cursor do not change, and
the same victim is offered on the next cycle. An accepted fill commits its
tag and data to the same way. The old-data mode reads before the edge; the
forwarding mode may return the incoming data in that cycle. An enabled,
unblocked lookup of that block after the edge sees the committed data in
both modes.

The proof covers arbitrary-length traces at one concrete geometry: a
single set with two ways, one lookup and one fill port, 2-bit block
addresses and 3-bit payloads. It assumes known bits and synchronous
sampling; it does not certify other geometries, tree pseudo-LRU,
buffered evictions, or software models.

Limits of generated reference substitution. Widths must be concrete and
the model two-state. Nested descent does not pass through stateful
children. A stateful reference must hold state in registers of its own and
match the module cycle for cycle, so it cannot yet say "a queue, of
whatever latency". A declaration on a class does not apply to every
subclass: `OnesComplementAdder`, `CompoundAdder` and
`SignMagnitudeAdderBase` extend `Adder` and do more than add.
`Adder.leanContract` matches only plain adders with `a`, `b`,
optional `carryIn`, and `sum`.

### Where a proof replaces a simulation

Proving a claim about a small instance takes one to three seconds, and
each definition file of its model about one more to elaborate, however few
inputs the instance has. Simulating a component on a few thousand inputs
costs about the same. A proof is therefore the cheaper way to cover every
input once there are more than about 2^14 of them, and the only way beyond
about 2^24:

| Claim | Inputs | Proof | Simulation of every input |
| --- | --- | --- | --- |
| 8-bit carry-select compound adder | 2^16 | 1 s | 28 to 46 s |
| Q8.8 to E8M16, also with a predicted leading digit | 2^17 | 3 s | 63 to 76 s |
| dual-path adder at E5M2 against the specification | 2^16 | 7 s | 172 s for a tenth of them, with E4M3 |
| a 64-bit adder of any architecture, with carry in | 2^129 | 1 to 3 s | impossible |
| single-path and dual-path adders agree at E5M10 | 2^32 | 10 s | impossible |
| E5M10 to E8M23 conversion, and back | 2^16, 2^32 | 53 s, 117 s | impossible for the second |
| dual-path adder against the specification at E5M10 | 2^32 | 380 s | impossible |

The last two rows are not in the regression. Sweeping a parameter (every
pair of small formats, every fraction width) is as costly by proof as by
simulation, since each configuration is a separate instance: it is the
breadth of inputs, not of configurations, that proofs remove.

A check that has passed is recorded and not made again until the hardware
it is about, or its statement, changes. With every check recorded the two
arithmetic test files take about 40 seconds between them, all of it
building the components and comparing the models with ROHD and Icarus. A
regression gets faster only where the record is kept, as it is on a
developer's machine and, through a cache of the record, in CI.

#### Choosing between a proof and enumeration

Where every input of a configuration can also be enumerated, a test states
the obligation once and lets the cheaper complete method discharge it.
`CompleteObligation` (`package:rohd/lean.dart`) names a property with the
number of cases, a check of one case, and the Lean checks that prove it
for all of them. `expectCompleteChecks` then decides for each obligation:

| Situation | What runs |
| --- | --- |
| Lean is not installed | Enumeration, if it fits the budget. Otherwise the obligation is reported as not checked and the test is skipped. |
| `ROHD_REQUIRE_LEAN=1` | The same choice as when it is optional. Missing Lean is a failure, so nothing is left unchecked. |
| The proof is recorded as made | Nothing more: the record is the check. |
| The proof is not recorded | Whichever is expected to cost less; the proof, if these theorems were passed over for enumeration before. |
| The obligation is a premise of another proof | The proof. |

Enumeration is costed from a timed sample of its cases, using an unbounded
count so that 2^129 cases cannot look affordable, and it must fit a budget
of 20 seconds. A proof that is not recorded is costed at what it took the
last time it was made, or at three seconds if it never was. Preparing a
theorem is itself work, so where enumeration is expected to cost no more
than the preparation did last time, the cases are enumerated and Lean is
not consulted. These measurements only choose between two complete
methods: a wrong estimate costs time, never coverage.

A counterexample fails the test under either method. A theorem that Lean
rejects fails it and is not enumerated instead. The two methods must
state the same property of the same hardware; what neither states, such
as agreement of the generated SystemVerilog, is checked separately
whichever is chosen.

The plain adders are checked this way (`PlainAdderCheck` in
`test/formal/hcl/lean_hcl_test_helpers.dart`). At 4 bits an adder has at
most 512 inputs, which take 10 to 110 milliseconds to enumerate against
0.3 to 1.4 seconds for a fresh proof, so they are enumerated unless the
proof is already recorded and quicker to look up. Enumerating every input
is a proof of the instance, and needs no theorem beside it. At 13
and 64 bits enumeration would take hours or longer and the
proof is the only complete method; without Lean those cells are reported
as not checked. After a change that sets the adder proofs aside, the 4-bit
test takes 1.2 seconds instead of 4.3, and the three adder tests together
18.3 seconds instead of 18.7. With every proof recorded they take 3.3
seconds either way.

Floating point is where this matters more. At the smallest formats an
adder has 2^12 pairs of operands, which take 0.8 to 2.1 seconds to simulate
against the `FloatingPointValue` model, where a fresh proof against the
specification takes 5 to 9. From 2^14 pairs the proof is the cheaper, and
it is the only complete method well before 2^32. The two tests that an
adder rounds the exact sum in every mode state each claim with both
methods (`EnumeratedClaim`), and the single-path adder with each of six
inner adders is likewise simulated on all 2^12 pairs, in 22 seconds, where
the proof from the adder contract takes 74. With nothing recorded those
three tests took 105 seconds in place of 156.

A recorded proof is free on every later run, and enumeration is paid for
each time. So an obligation that was enumerated, and comes again with the
same theorems, is proved then: the second run with the same record made
the deferred proofs, in 98 seconds, and from the third run the tests took
8 seconds, as they did before. A run with nothing recorded, as in CI
without a restored record, always takes the cheaper method. What
enumeration took is recorded too, and is its cost afterwards.

Because an enumerated obligation's theorem is otherwise never made where
records are not kept, `ROHD_PREFER_PROOF=1` makes every theorem given. Run
the Lean tests with it from time to time, or when a specification changes.

Enumeration does not help where a proof covers what simulation only
samples. The compression-product matrix above is an example: enumerating
its 2^17 inputs would take about 50 minutes, against 50 seconds for a
fresh proof, so its fallback without Lean remains the original 256-vector
sweep, which is a sample and is not presented as complete.

The [adder matrix](../tool/validation/adder_matrix.dart) reports the same
choice for a matrix of cells without being part of the regression:

```sh
dart run tool/validation/adder_matrix.dart [--widths=FIRST-LAST] [--calibrate]
```

By default it covers the 22 cells of the arithmetic proofs. `--widths`
covers every architecture, with and without a carry in, at each width in
the range. Each JSON line gives a cell's domain, the method, the reason,
both estimates, and what the method took; a final line counts the cells
by method. A method is stopped after a minute, and its cell is then
pending. `--calibrate` also runs the method that was not chosen on two
small cells. Use an empty `ROHD_CACHE` to measure fresh proofs and the
same directory again to measure reuse. The exit status is 1 if an adder is
wrong and 2 if a cell was not checked completely.

With `--widths=1-12` and nothing recorded, the 144 cells were checked
completely in 41 seconds: 91 by enumerating 1.6 million cases in 11
seconds, and 53 by proofs. The methods cross over between 7 and 9 bits,
depending on the architecture. A second run reused the 53 proofs and took
12 seconds. The sample overestimates enumeration by a factor of two to
four, since the simulator runs faster once warm, which errs towards the
proof and never past the budget.

### A running Lean process and a record of checks

Starting Lean and loading its imports takes 0.3 seconds for a file that
needs only `bv_decide` and 0.8 with Lean's elaborator, and a typical
generated definition elaborates in less than that. Built as one module per
definition and one per proof, the two arithmetic test files started about
440 processes and spent most of their time doing so.

`LeanChecks` instead adds checks to Lean processes that stay running for
the life of a test file (`LeanSession`, in ROHD). Each is
a Lean file worker, the process that Lean's language server runs for an
open file, holding one document that only ever grows. Lean elaborates what
is added and keeps the rest, so a definition is elaborated once however
many checks use it, and nothing is paid to start Lean or load imports
after the first check. Definitions named by their content go into the
shared generated namespace; each check goes into a namespace of its own
with the top definition of its model, so checks that declare the same
theorem names, or models of different hardware with the same name, never
meet. Call `closeLeanSession` from `tearDownAll` in a test file that makes
checks.

A test file has a quarter of the machine's processors in such processes by
default (`ROHD_LEAN_WORKERS` overrides it), and a batch of checks is dealt
out between them. One process elaborates one thing at a time, so more of
them shorten the wait for a large batch, at the cost of elaborating in
each the definitions that checks in different processes share.

For an isolated cold run of a proof file with several expensive checks,
try increasing the Lean workers while keeping Dart's suite concurrency
at one. For example, from the package root:

```sh
ROHD_REQUIRE_LEAN=1 ROHD_LEAN_WORKERS=4 dart test --concurrency=1 \
  --plain-name 'DualPath rounds' test/formal/hcl/lean_hcl_floating_point_test.dart
```

On an eight-thread host, four Lean workers shortened the selected
floating-point proof batches but made little difference to the
nested-adder contract test. Use a fresh `ROHD_CACHE` directory for each
cold measurement. Do not extrapolate to the full suite, where multiple
Dart test files and their Lean workers already compete for the same cores.

What a running process holds is gone when it ends, so what has been
checked is recorded on disk for each user, in `~/.cache/rohd/lean` unless
`ROHD_CACHE` names a directory to use in place of `~/.cache/rohd`
(`LeanLedger`), so that every checkout and every package shares it. A
record is the complete text of a Lean file that makes one check by itself:
every definition it depends on, the check, and a first line naming the
toolchain, how the Lake project is set up, and the contents of the
hand-written files that the check imports, directly or through another. A
check is skipped only if a record holds exactly its text. Nothing is
inferred about a check that differs in any character. A change to the
toolchain sets every record aside, a change to a hand-written file sets
aside the checks that import it and no others, and a run in which nothing
has changed starts no Lean process at all. A check that a test expects Lean to reject
is recorded, with what Lean said, once the test has seen the rejection it
expected.

That record starts empty in a new checkout and in CI, where every check
would be made again. A proof holds wherever it is checked, so the package
also keeps a record with its sources: `test/formal/lean_proved.txt` lists
the SHA-256 of the text of each check that the tests make and Lean has
passed. A check listed there is taken to have passed where the user has no
record of it. The text is the complete file described above, so a change
to the hardware, the claim, the toolchain or a specification it imports
makes a different check, which is not listed and is made.

Lean is needed only to make a check. Where it is not installed, a test
whose checks are all listed runs and passes, and `runProofOrSimulation`
takes the proof's side; only a test with a check that has changed is
skipped or falls back to its full simulation. With nothing recorded for
the user, the formal tests then make one check, the claim that Lean is
expected to reject, and take 208 seconds of test time where making every
check takes about 1,100. Without Lean, 69 of the 70 run, where 60 were
skipped.

```sh
dart run tool/validation/record_proofs.dart
```

runs the tests that make checks, making every theorem, and writes the
record. Run it after changing hardware that is proved, a claim, a
specification or the version of ROHD, and commit what it writes; with
paths it adds the checks of those test files, and `--check` only says
whether the record is current. A record that is behind costs time and
nothing else, since what is not listed is made. A hash in the record
stands for a proof until the checks are all made again:
`ROHD_IGNORE_CACHE=1` disregards both records, and the Lean job in CI
runs that way once a week.

Because each record stands alone it can be confirmed without trusting the
running process or the record:

```sh
ROHD_LEAN_AUDIT=1 dart test test/formal/lean_audit_test.dart
```

run in ROHD, runs a fresh Lean on every record made there and fails unless
each gives the recorded result. Deleting the record's directory makes every
check again.

Measured on a laptop with four cores and eight threads, with nothing
checked before, the two arithmetic test files run alone took:

| How the checks are made | Integer | Floating point |
| --- | --- | --- |
| a module per definition and per proof, eight at once | 75 s | 196 s |
| files of whole models, two at once | 70 s | 289 s |
| one running process | 78 s | 292 s |
| two running processes (the default on that machine) | 69 s | 256 s |

The first row used three to four times the processor time of the others,
which is what the other test files running beside it would otherwise have.
The whole formal suite, which runs four test files at once, took 363
seconds with files of whole models and 348 with running processes; with
every check recorded it takes 70, all of it building the hardware and
simulating it. What remains when nothing is recorded is the proving
itself, one to seven seconds a claim of unfolding, SAT solving, and
checking the certificate, and no arrangement of processes removes that.
These are single runs on a machine whose speed varied, so differences of
less than a fifth mean little.

## Four-state models

`LeanSynthesizer(fourState: true)` models every signal as a `Rohd.LV w`: a
pair of bit vectors `val` and `inv`, in the encoding ROHD's `LogicValue`
uses. A bit is `0` or `1` (its `val` bit) when its `inv` bit is clear, and is
`X` (`val` clear) or `Z` (`val` set) when its `inv` bit is set. The model
follows the SystemVerilog standard for the SystemVerilog that ROHD generates,
so it predicts a SystemVerilog simulation of the design on any inputs, known
or not. Its definitions are named with a `_4s` suffix, so the two-state and
four-state models of a design can be used together.

| Construct | Rule |
| --- | --- |
| `~ & \| ^` | Each bit follows the three-valued table (`0 & x` is `0`); `Z` reads as `X` |
| AND and OR reduction | Settled by one `0` (or `1`), otherwise `X` if any bit is unknown |
| Arithmetic, `< <= > >=`, XOR reduction, carry | `X` in every bit unless every operand is known; division and modulo by zero are `X` |
| `==`, `!=` | `X` only when no pair of known bits already differs |
| Shifts | Bits move with their state; an unknown amount gives `X`; an arithmetic shift fills with the sign bit whatever its state |
| `mux` (the conditional operator) | With an unknown select, keeps the bits on which both inputs are the same known value |
| Index | `X` when the index is unknown or out of range |
| Slices, concatenation, replication | Bits are carried with their state |
| `If`, register enable and reset | A condition that is `X` or `Z` is false: the else branch is taken; a register holds, or loads its data instead of resetting |
| `Case` | An item matches when every bit is in the same state (`===`) |
| `CaseZ` | A `Z` in either value matches anything; every other bit must be identical |
| Registers | `X` until something is loaded |

**The model agrees with a SystemVerilog simulation.** `leanFourStateGuards`
runs the generated SystemVerilog in Icarus Verilog and checks that the model
gives exactly the same outputs, `X` and `Z` included. The tests do this for
every gate class and for `If`, `Case`, and `CaseZ` on *every* combination of
`0`, `1`, `X`, and `Z` inputs at small widths, and cycle by cycle under
seeded four-state stimulus for registers, `Sequential`, a state machine,
structured signals, and hierarchy, starting from unknown registers.

**On known inputs it is the two-state model.** Every operator has a lemma
that on known operands it is the two-state operator, so for a combinational
module

```lean
theorem M_4s_y_known (a b : BitVec 2) :
    (M_4s (LV.ofBV a) (LV.ofBV b)).y = LV.ofBV (M a b).y := by
  simp [M_4s, M]
```

and everything proved about `M` holds of the four-state model on known
inputs. The exceptions need the hypothesis that makes the result defined: a
nonzero divisor, an index within range. Stating that an output is never `X`
is then a theorem rather than a simulation, and it can quantify over unknown
state: after one cycle of a known reset the reset registers are known,
whatever they held.

**The operators treat `X` as either value, but `If` does not.**
`LV.stands a c` says the two-state value `c` is one that `a` may have. For
the bitwise operators, and for those that yield `X` unless every operand is
known (addition, subtraction, multiplication, relational comparison), it is
proved that applying the two-state operator to values the operands stand for
gives a value the four-state result stands for, so one evaluation with
unknown bits covers every way of filling them in. This is false of a model
containing an `If`
(`LV.if_not_sound`): with an unknown condition SystemVerilog takes the else
branch, which hides the case where the condition is true. A known result
from unknown inputs is therefore what a SystemVerilog simulation shows, not
a guarantee about the hardware.

Not modeled: a `Combinational` receiver left unassigned on some path, which
is a latch in SystemVerilog, is `X` there; an asynchronous reset is modeled
only while it is known; clocks are assumed known; and `LogicNet` and
tri-state drivers are rejected.

Icarus Verilog is the only reference these checks have for unknown values.
In one place the model follows the standard as read here rather than Icarus:
with an unknown select and both inputs `Z`, the conditional operator's table
gives `X`, and Icarus Verilog 12 gives `Z`. The tests pin that as the one
exception. It should be confirmed against the text of IEEE 1800 and, if
confirmed, reported to Icarus Verilog.

### Where ROHD's simulator differs

The same tests compare ROHD's simulator with the standard on the same
inputs and pin every difference, so a change in ROHD shows up as a test
failure here.

| Construct | ROHD's simulator | SystemVerilog |
| --- | --- | --- |
| `==`, `!=` | `X` if any bit is unknown | Known when a pair of known bits already differs |
| `>>` with a `Z` sign bit | Fills with `X` | Fills with `Z` |
| `mux`, unknown select, both inputs `Z` | `Z` | `X` (as read here; Icarus gives `Z`) |
| `If`, `ElseIf`, unknown condition | `X` on everything the `If` assigns | Takes the else branch |
| `Case`, `CaseZ`, unknown selector or item | `X` | Exact four-state match |
| Register or `Sequential`, unknown enable | `X` | Holds |
| Register or `Sequential`, unknown reset | `X` | Loads its data |
| Register never clocked | `Z` | `X` |

In every one of these ROHD reports something less known than SystemVerilog
does; it never reports a known value that SystemVerilog contradicts. ROHD's
documentation describes the `Case` behavior as deliberate.

### What a proof rests on

Proofs by `bv1_cases` and `simp`, the induction lemma, and the gate
specifications depend on no axioms beyond Lean's three standard ones and are
checked by the kernel alone; `kernelCheckedAudit(theorem)` emits a
`#kernel_checked` command that fails otherwise. When
`bv_decide` needs its SAT solver, the solver is not trusted, but its
certificate is validated by a checker that, although proven correct in Lean,
runs as compiled code. Lean records this as an additional axiom on the
theorem, so those proofs also trust the Lean compiler.

## Running the checks

Install [elan](https://github.com/leanprover/elan) (or run
`tool/gh_actions/install_lean.sh`); the toolchain is pinned by
`lean/lean-toolchain` and uses only Lean core, so no Mathlib download is
needed.

Tests make their checks through `LeanChecks` or `expectLeanProofs` from
`package:rohd/lean.dart`, which return futures to await. They skip when
`lake` is unavailable and fail instead when `ROHD_REQUIRE_LEAN=1`, as in the
**Lean Checks** job of the Native Backends workflow. That job caches the
record of checks and the built libraries, so that a pull request makes only
the checks it changes. Nothing generated is
committed, and `lake build` in `lean/` builds just the hand-written
libraries. A proof left as `sorry`, which Lean accepts with a warning,
fails a check.

## Scaling

`bv_decide` proves 64-bit adders of every architecture in seconds, and
floating-point adders, multipliers, and converters against the
specification for formats of up to about ten bits; see
[Where a proof replaces a simulation](#where-a-proof-replaces-a-simulation)
for what larger instances cost. Two limits are firm. Multiplier equivalence
grows quickly: a radix-4 compression-tree multiplier is proved equal to the
product at 8 bits in 19 seconds and not at 10 bits in 200, which is why a
multiplier is proved [from its parts](#multipliers-from-their-parts)
instead. And a proof by `bv_decide`
is of one instance: symbolic widths cover only operations that are the same
at every width, so arithmetic built bit by bit is proved that way width by
width.
Prefix networks, compression trees and the partial products of Booth
encoders are covered at every size by
[a check of each instance and one theorem](#one-theorem-for-every-size-of-a-generator).
Proving a generator itself for all widths needs a hand-written model of it
with induction lemmas, connected to generated instances. This is done for
the depth of `ShiftRegister` and `ReadyValidElasticPipeline`, whose payload
width is symbolic, and for the width of the plain adders; see
[Covering a parameter space](#covering-a-parameter-space).
An equivalence of two implementations is much cheaper than either against a
specification, so a wide instance is best reached by proving one
implementation at a small format and the others equal to it at a large one.
The generated `step`/`out` form is the input a verified BDD library would
consume for symbolic reachability over handshake protocols.
