// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// adder_parameter_spaces.dart
// The parameter space of the plain adders: every architecture at every
// width, with and without a carry in.
//
// 2026 November 30
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

const _imports = ['RohdHcl.Spec.Adders'];
const _opens = ['RohdHcl.Spec', 'Rohd.Spec'];

/// The networks a [ParallelPrefixAdder] is built around, by the names the
/// arithmetic proofs give those adders.
final prefixAdderNetworks =
    <String, ParallelPrefixGenerator<GeneratePropagate>>{
  'PrefixRipple': Ripple.new,
  'Sklansky': Sklansky.new,
  'KoggeStone': KoggeStone.new,
  'BrentKung': BrentKung.new,
};

/// The architectures of plain adder: `Native`, `RippleCarry`, and those of
/// [prefixAdderNetworks].
final plainAdderArchitectures = [
  'Native',
  'RippleCarry',
  ...prefixAdderNetworks.keys
];

/// A plain adder: one output, the sum of two operands of `width` bits and
/// a carry in if it has one, in one more bit.
typedef PlainAdderConfiguration = ({
  String architecture,
  int width,
  bool carryIn,
});

const _generalTheorems = [
  'RohdHcl.Spec.bitsValue_carrySum',
  'RohdHcl.Spec.eq_addWideCarry_of_toNat',
  'RohdHcl.Spec.eq_addWide_of_toNat',
];

const _nativeTheorems = ['RohdHcl.Spec.toNat_add_extended'];

const _rippleTheorems = [
  'RohdHcl.Spec.ripple_value',
  'RohdHcl.Spec.ripple_toNat'
];

const _prefixTheorems = [
  'RohdHcl.Spec.prefix_of_certified',
  'RohdHcl.Spec.prefixAdder_carry',
  'RohdHcl.Spec.prefixCarry_eq',
  'RohdHcl.Spec.prefixAdder_toNat',
];

/// The theorems of every width that cover [architecture].
List<String> plainAdderTheorems(String architecture) => [
      ..._generalTheorems,
      ...switch (architecture) {
        'Native' => _nativeTheorems,
        'RippleCarry' => _rippleTheorems,
        _ => _prefixTheorems,
      }
    ];

/// Keeps a comparison of hardware with what it should be to how the two
/// are connected: the gates, and [cells], are not opened. Hardware that is
/// connected otherwise is then refused at once, where opening the gates
/// would look for another way in which the two might agree.
///
/// The comparison goes as deep as the longest path through the hardware,
/// which in a 256-bit ripple network is past Lean's usual limit.
String _sealed(Iterable<String> cells) => 'set_option maxRecDepth 100000 in\n'
    'attribute [local irreducible] '
    "BitVec.extractLsb' BitVec.append BitVec.and BitVec.or BitVec.xor "
    "BitVec.ofNat ${cells.join(' ')} in";

String _kernelChecked(Iterable<String> theorems) =>
    [for (final theorem in theorems) '#kernel_checked $theorem'].join('\n');

/// The statement that the adder `top` adds, from `value`, a proof that its
/// sum stands for the sum of its operands and carry in.
String _adds(String top, PlainAdderConfiguration configuration, String value,
    {int? claimedWidth}) {
  final width = claimedWidth ?? configuration.width;
  return configuration.carryIn
      ? '''
/-- The hardware adds, on every input. -/
theorem ${top}_adds (a b : BitVec $width) (carryIn : BitVec 1) :
    ($top a b carryIn).sum = addWideCarry a b carryIn :=
  eq_addWideCarry_of_toNat a b carryIn _ ($value)
'''
      : '''
/-- The hardware adds, on every input. -/
theorem ${top}_adds (a b : BitVec $width) :
    ($top a b).sum = addWide a b :=
  eq_addWide_of_toNat a b _ ($value)
''';
}

/// Builds a plain adder.
typedef PlainAdderBuilder = Adder Function(Logic a, Logic b, {Logic? carryIn});

/// The checks that bind the plain adder of [configuration] to the theorems
/// of every width.
///
/// The rest are for tests of what is not bound. With [network], a prefix
/// adder is built around it and not the network of its architecture. With
/// [recordOf], it is bound to the record of that network and not its own.
/// With [chain], that adder is bound as a ripple-carry adder.
Future<LeanChecks> plainAdderBinding(PlainAdderConfiguration configuration,
    {ParallelPrefixGenerator<GeneratePropagate>? network,
    ParallelPrefixGenerator<Logic>? recordOf,
    PlainAdderBuilder? chain}) async {
  final (:architecture, :width, :carryIn) = configuration;
  final a = Logic(name: 'a', width: width);
  final b = Logic(name: 'b', width: width);
  final carry = carryIn ? Logic(name: 'carryIn') : null;
  final name = '${architecture}Adder_W$width${carryIn ? '_CarryIn' : ''}';
  final arguments = carryIn ? 'a b carryIn' : 'a b';
  final binders =
      '(a b : BitVec $width)${carryIn ? ' (carryIn : BitVec 1)' : ''}';
  final carryWire = carryIn ? 'carryIn' : '0#1';
  final carryOption = carryIn ? '(some carryIn)' : 'none';
  LeanModel modelOf(Module adder) => LeanModel(adder,
      synthesizer: LeanSynthesizer(library: 'RohdHcl', plainLocals: true),
      name: name);

  final String body;
  final LeanModel model;
  switch (architecture) {
    case 'Native':
      final adder = NativeAdder(a, b, carryIn: carry);
      await adder.build();
      model = modelOf(adder);
      final t = model.topName;
      body = _adds(
          t,
          configuration,
          carryIn
              ? 'toNat_add_extended _ _ _ a b carryIn (toNat_zero_append a) '
                  '(toNat_zero_append b) (toNat_zero_append carryIn) rfl'
              : 'toNat_add_extended_pair _ _ a b (toNat_zero_append a) '
                  '(toNat_zero_append b) rfl');
    case 'RippleCarry':
      final adder = (chain ?? RippleCarryAdder.new)(a, b, carryIn: carry);
      await adder.build();
      model = modelOf(adder);
      final t = model.topName;
      final cell =
          model.definitionNameOf(adder.subModules.whereType<FullAdder>().first);
      body = '''
/-- A cell adds its three bits. -/
theorem ${cell}_adds (x y carry : BitVec 1) :
    ($cell x y carry).sum.toNat = x.toNat + y.toNat + carry.toNat := by
  bv1_cases <;> rfl

${_sealed([cell])}
/-- The hardware is the chain of cells of this width. -/
theorem ${t}_refines $binders :
    ($t $arguments).sum.toNat =
      (concatLE (rippleFrom (fun x y carry => ($cell x y carry).sum)
        a b 0 $width $carryWire)).toNat := by
  rfl

${_adds(t, configuration, '(${t}_refines $arguments).trans '
              '(ripple_toNat _ ${cell}_adds a b $carryWire)')}
#kernel_checked ${cell}_adds
#kernel_checked ${t}_refines
''';
    default:
      late PrefixCertificate certificate;
      final adder = ParallelPrefixAdder(a, b,
          carryIn: carry,
          ppGen: PrefixCertificate.tracing(
              network ?? prefixAdderNetworks[architecture]!,
              (built) => certificate = built));
      await adder.build();
      if (recordOf != null) {
        certificate = PrefixCertificate.of(recordOf, width);
      }
      model = modelOf(adder);
      final t = model.topName;
      body = '''
${certificate.toLean('wires')}
/-- The network as built gives each output its inputs in order. -/
theorem certified : prefixCertified 0 wires = true := by decide +kernel

${_sealed(const [])}
/-- The hardware is the adder of this width around that network. -/
theorem ${t}_refines $binders :
    ($t $arguments).sum.toNat =
      (prefixAdderSum wires a b $carryOption $width).toNat := by
  simp only [${model.unfoldNames.join(', ')}, extract_low_pair,
    extract_high_pair, zero_or_bit, or_zero_bit, xor_zero_bit, zero_xor_bit]
  rfl

${_adds(t, configuration, '(${t}_refines $arguments).trans '
              '(prefixAdder_toNat wires certified a b $carryOption rfl)')}
#kernel_checked certified
#kernel_checked ${t}_refines
''';
  }
  return LeanChecks()
    ..add(
        model,
        '''
$body
#kernel_checked ${model.topName}_adds
${_kernelChecked(plainAdderTheorems(architecture))}
''',
        suffix: 'ParameterSpace',
        imports: _imports,
        opens: _opens);
}

/// The check that the one-bit plain adder of [configuration] adds, made on
/// each of its inputs.
///
/// A one-bit operand is not sliced into bits, so this hardware is not the
/// first of the family that the theorems of every width are about.
Future<LeanChecks> oneBitAdderBinding(
    PlainAdderConfiguration configuration) async {
  final (:architecture, width: _, :carryIn) = configuration;
  final a = Logic(name: 'a');
  final b = Logic(name: 'b');
  final carry = carryIn ? Logic(name: 'carryIn') : null;
  final adder = architecture == 'RippleCarry'
      ? RippleCarryAdder(a, b, carryIn: carry)
      : ParallelPrefixAdder(a, b,
          carryIn: carry, ppGen: prefixAdderNetworks[architecture]!);
  await adder.build();
  final model = LeanModel(adder,
      synthesizer: LeanSynthesizer(library: 'RohdHcl', plainLocals: true),
      name: '${architecture}Adder_W1${carryIn ? '_CarryIn' : ''}');
  final t = model.topName;
  return LeanChecks()
    ..add(
        model,
        '''
/-- The hardware adds, on each of its inputs. -/
theorem ${architecture}OneBitAdder_adds (a b : BitVec 1)${carryIn ? ' (carryIn : BitVec 1)' : ''} :
    ($t a b${carryIn ? ' carryIn' : ''}).sum =
      ${carryIn ? 'addWideCarry a b carryIn' : 'addWide a b'} := by
  bv1_cases <;> rfl

#kernel_checked ${architecture}OneBitAdder_adds
''',
        suffix: 'ParameterSpace',
        imports: _imports,
        opens: _opens);
}

bool _sliced(String architecture) => architecture != 'Native';

/// How the plain adders are proved across their parameters.
final plainAdderSpace = ParameterSpace<PlainAdderConfiguration>(
  'Plain adders',
  parameters: [
    ComponentParameter('architecture', plainAdderArchitectures.join(', '),
        ParameterCoverage.enumerated),
    const ComponentParameter(
        'width', '1 or more bits', ParameterCoverage.inductive),
    const ComponentParameter(
        'carryIn', 'present or absent', ParameterCoverage.enumerated),
  ],
  regions: [
    ParameterRegion.proved('Native, any width',
        contains: (c) => c.architecture == 'Native' && c.width >= 1,
        theorems: plainAdderTheorems('Native'),
        binding: plainAdderBinding),
    const ParameterRegion.gap('Native, no bits',
        contains: _nativeWithoutBits,
        gap: 'The translator to Lean does not model a signal of no bits.'),
    for (final architecture in plainAdderArchitectures.where(_sliced)) ...[
      ParameterRegion.proved('$architecture, 2 or more bits',
          contains: (c) => c.architecture == architecture && c.width >= 2,
          theorems: plainAdderTheorems(architecture),
          binding: plainAdderBinding),
      ParameterRegion.proved('$architecture, 1 bit, on each input',
          contains: (c) => c.architecture == architecture && c.width == 1,
          theorems: ['${architecture}OneBitAdder_adds'],
          binding: oneBitAdderBinding),
    ],
  ],
);

bool _nativeWithoutBits(PlainAdderConfiguration configuration) =>
    configuration.architecture == 'Native' && configuration.width == 0;
