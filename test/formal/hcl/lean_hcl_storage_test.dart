// Copyright (C) 2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// lean_hcl_storage_test.dart
// Lean proofs of what every memory does, and of a FIFO from the contract
// of its storage.
//
// 2026 November 28
// Author: Desmond Kirkpatrick <desmond.a.kirkpatrick@intel.com>

@Timeout(Duration(minutes: 20))
library;

import 'package:rohd/lean.dart';
import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';
import 'package:test/test.dart';

import 'lean_hcl_test_helpers.dart';

/// Unknown values are zero in these models: a [RegisterFile] gives unknown
/// for a read that is not enabled. Plain names, so that a memory is the
/// same definition wherever it is placed.
LeanSynthesizer _synthesizer() => LeanSynthesizer(
    library: 'RohdHcl', plainLocals: true, invalidConstantsAsZero: true);

/// The theorems that hold of anything that is a memory, stated of the
/// model [model] of [memory] by its ports alone: `rd_en_N`, `rd_addr_N` and
/// `rd_data_N` for each read port, `wr_en_N`, `wr_addr_N` and `wr_data_N`
/// for each write port, a `reset`, and [entries] entries.
///
/// What a memory holds is not named. It is what a read gives, so each
/// theorem is of two cycles from any state: what is done in the first, and
/// what a read in the second then gives, whatever else is done in either.
String memoryTheorems(LeanModel model, Module memory, int entries) {
  final t = model.topName;
  final inputs = memory.inputs;
  final reads = inputs.keys.where((name) => name.startsWith('rd_en_')).length;
  final writes = inputs.keys.where((name) => name.startsWith('wr_en_')).length;
  final address = inputs['rd_addr_0']!.width;
  final whole = entries == 1 << address;

  /// Every input of a cycle as a variable, by a [prefix] for the cycle.
  String all(String prefix) => [
        for (final input in inputs.entries)
          ' (${prefix}_${input.key} : BitVec ${input.value.width})'
      ].join();

  /// The inputs of a cycle: those in [set], and the rest as its variables.
  String cycle(String prefix, Map<String, String> set) => [
        for (final name in inputs.keys) ' ${set[name] ?? '${prefix}_$name'}'
      ].join();

  /// That [a] is the address of an entry.
  String entry(String a) => whole ? '' : ' (h$a : $a < $entries#$address)';

  final proof = model.bvDecideTactic();
  final theorems = StringBuffer();
  for (var read = 0; read < reads; read++) {
    /// What a read of [a] in the next cycle gives, from [state].
    String readOf(String state, String a) => '($t.out $state${cycle('next', {
              'rd_en_$read': '1#1',
              'rd_addr_$read': a
            })}).rd_data_$read';

    theorems.writeln('''
/-- After a reset every entry is zero. -/
theorem ${t}_reset_r$read (s : $t.State) (a : BitVec $address)${all('now')}${all('next')}${entry('a')} :
    ${readOf('($t.step s${cycle('now', {'reset': '1#1'})})', 'a')} = 0 := by
  $proof

/-- With nothing written, every entry stays as it was. -/
theorem ${t}_idle_r$read (s : $t.State) (a : BitVec $address)${all('now')}${all('next')}${entry('a')} :
    ${readOf('($t.step s${cycle('now', {
                  'reset': '0#1',
                  for (var w = 0; w < writes; w++) 'wr_en_$w': '0#1'
                })})', 'a')} = ${readOf('s', 'a')} := by
  $proof
''');
    for (var write = 0; write < writes; write++) {
      // What the other ports do: the later ones nothing, where the one
      // that is later would win.
      final later = {
        for (var w = write + 1; w < writes; w++) 'wr_en_$w': '0#1'
      };
      final others = {
        for (var w = 0; w < writes; w++)
          if (w != write) 'wr_en_$w': '0#1'
      };
      final written = '($t.step s${cycle('now', {
            'reset': '0#1',
            'wr_en_$write': '1#1',
            'wr_addr_$write': 'a',
            ...later
          })})';
      final alone = '($t.step s${cycle('now', {
            'reset': '0#1',
            'wr_addr_$write': 'a',
            ...others
          })})';
      theorems.writeln('''
/-- What is written to an entry is what a read of it gives in the next
cycle, whatever is written in that cycle and whatever an earlier port
wrote in this one. -/
theorem ${t}_written_w${write}_r$read (s : $t.State) (a : BitVec $address)${all('now')}${all('next')}${entry('a')} :
    ${readOf(written, 'a')} = now_wr_data_$write := by
  $proof

/-- A write to one entry, or none, leaves every other as it was. -/
theorem ${t}_frame_w${write}_r$read (s : $t.State) (a b : BitVec $address)${all('now')}${all('next')}${entry('b')}
    (hne : a ≠ b) :
    ${readOf(alone, 'b')} = ${readOf('s', 'b')} := by
  $proof
''');
      if (!whole) {
        theorems.writeln('''
/-- A write to an address that is of no entry changes none. -/
theorem ${t}_beyond_w${write}_r$read (s : $t.State) (a b : BitVec $address)${all('now')}${all('next')}${entry('b')}
    (hbeyond : $entries#$address ≤ a) :
    ${readOf('($t.step s${cycle('now', {
                      'reset': '0#1',
                      'wr_en_$write': '1#1',
                      'wr_addr_$write': 'a',
                      ...others
                    })})', 'b')} = ${readOf('s', 'b')} := by
  $proof
''');
      }
    }
  }
  return '$theorems';
}

/// The theorems of one cycle of the model [model] of the FIFO [fifo],
/// from any state: where a beat goes, which one a read gives, how many are
/// held and what the flags say of that.
///
/// What the storage holds at an address is what a read of it there gives.
String fifoTheorems(LeanModel model, Fifo fifo) {
  final t = model.topName;
  final depth = fifo.depth;
  final width = fifo.dataWidth;
  final memory = fifo.subModules.whereType<RegisterFile>().single;
  final field = model.instanceNameOf(memory);
  final standIn =
      model.opened.where((opening) => opening.module == memory).firstOrNull;
  final definition = standIn?.name ?? model.definitionNameOf(memory);
  final ports = (standIn?.reference?.top ?? memory).inputs;
  final address = memory.inputs['rd_addr_0']!.width;
  final count = address + 1;
  final whole = depth == 1 << address;

  /// What the storage in [s] holds at [a].
  String held(String s, String a) => '($definition.cycle $s.$field${[
        for (final port in ports.entries)
          switch (port.key) {
            'rd_en_0' => ' 1#1',
            'rd_addr_0' => ' $a',
            _ => ' 0#${port.value.width}'
          }
      ].join()}).out.rd_data_0';

  String entry(String name, String a) =>
      whole ? '' : ' ($name : $a < $depth#$address)';
  String next(String pointer) => '(if $pointer = ${depth - 1}#$address '
      'then 0#$address else $pointer + 1#$address)';
  // The inputs of a cycle are the clock, the reset, whether a beat is
  // written, the beat, and whether one is read.
  String step(String write, String read) =>
      '($t.step s clk 0#1 $write d $read)';
  String out(String write, String read) => '($t.out s clk 0#1 $write d $read)';
  const any = 'clk reset we d re';

  /// How many beats [s] holds, by its pointers.
  String beats(String s) => '(if $s.full = 1#1 then $depth#$count else '
      'if $s.rdPointer ≤ $s.wrPointer '
      'then ($s.wrPointer - $s.rdPointer).setWidth $count '
      'else ($s.wrPointer.setWidth $count + $depth#$count '
      '- $s.rdPointer.setWidth $count))';
  // What holds of every state that can be reached: the pointers are at
  // entries, and a full FIFO has them together.
  final sound = '${entry('hw', 's.wrPointer')}${entry('hr', 's.rdPointer')} '
      '(hfull : s.full = 1#1 → s.wrPointer = s.rdPointer)';
  const some = '(hsome : s.wrPointer ≠ s.rdPointer ∨ s.full = 1#1)';
  final proof = model.bvDecideTactic();
  final binders = '(s : $t.State) (clk : BitVec 1) (d : BitVec $width) '
      '(a : BitVec $address)';
  return '''
/-- A beat written to a FIFO that is not full goes into the entry the write
pointer is at, nothing else changes, and one more is held. -/
theorem ${t}_push $binders$sound${entry('ha', 'a')}
    (hroom : s.full = 0#1) :
    ${held(step('1#1', '0#1'), 'a')}
      = (if a = s.wrPointer then d else ${held('s', 'a')}) ∧
    ${step('1#1', '0#1')}.wrPointer = ${next('s.wrPointer')} ∧
    ${step('1#1', '0#1')}.rdPointer = s.rdPointer ∧
    ${beats(step('1#1', '0#1'))} = ${beats('s')} + 1#$count := by
  $proof

/-- A read of a FIFO that is not empty gives the entry the read pointer is
at, no entry changes, and one fewer is held. -/
theorem ${t}_pop $binders$sound${entry('ha', 'a')}
    $some :
    ${out('0#1', '1#1')}.readData = ${held('s', 's.rdPointer')} ∧
    ${held(step('0#1', '1#1'), 'a')} = ${held('s', 'a')} ∧
    ${step('0#1', '1#1')}.rdPointer = ${next('s.rdPointer')} ∧
    ${step('0#1', '1#1')}.wrPointer = s.wrPointer ∧
    ${beats(step('0#1', '1#1'))} = ${beats('s')} - 1#$count := by
  $proof

/-- Both in one cycle, on a FIFO that is not empty: the read gives the
oldest, the beat goes in, and as many are held. -/
theorem ${t}_through $binders$sound${entry('ha', 'a')}
    $some :
    ${out('1#1', '1#1')}.readData = ${held('s', 's.rdPointer')} ∧
    ${held(step('1#1', '1#1'), 'a')}
      = (if a = s.wrPointer then d else ${held('s', 'a')}) ∧
    ${beats(step('1#1', '1#1'))} = ${beats('s')} := by
  $proof

/-- The pointers stay at entries and a full FIFO has them together, after
any cycle before which that was so. A reset makes it so, and empty. -/
theorem ${t}_kept (s : $t.State) (clk reset we re : BitVec 1)
    (d : BitVec $width)$sound :
    ${whole ? '' : '($t.step s $any).wrPointer < $depth#$address ∧\n    '
          '($t.step s $any).rdPointer < $depth#$address ∧\n    '}(($t.step s $any).full = 1#1 →
      ($t.step s $any).wrPointer = ($t.step s $any).rdPointer) ∧
    ($t.out ($t.step s clk 1#1 we d re) clk 0#1 0#1 d 0#1).empty = 1#1 ∧
    ${beats('($t.step s clk 1#1 we d re)')} = 0#$count := by
  $proof

/-- Full is when as many are held as there are entries, empty when none,
and a beat can go in when it is not full or one is being read. -/
theorem ${t}_flags (s : $t.State) (clk reset we re : BitVec 1)
    (d : BitVec $width)$sound :
    (($t.out s $any).full = 1#1 ↔ ${beats('s')} = $depth#$count) ∧
    (($t.out s $any).empty = 1#1 ↔ ${beats('s')} = 0#$count) ∧
    (($t.out s $any).canEnqueue = 1#1
      ↔ ${beats('s')} ≠ $depth#$count ∨ re = 1#1) := by
  $proof
''';
}

Fifo _fifo(int depth, {int width = 8}) =>
    Fifo(Logic(name: 'clk'), Logic(name: 'reset'),
        writeEnable: Logic(name: 'writeEnable'),
        writeData: Logic(name: 'writeData', width: width),
        readEnable: Logic(name: 'readEnable'),
        depth: depth);

void main() {
  tearDownAll(closeLeanSession);

  tearDown(() async {
    await Simulator.reset();
  });

  group('what every memory does', () {
    // One entry; a number of entries that fills its addresses and ones
    // that do not, odd and even; one port of each kind and two.
    for (final (entries, ports) in [(1, 1), (2, 1), (3, 2), (4, 2), (5, 1)]) {
      test('$entries entries, $ports port${ports == 1 ? '' : 's'} of each kind',
          () async {
        const width = 4;
        final address = entries <= 2 ? 1 : (entries - 1).bitLength;
        final registerFile = RegisterFile(
            Logic(name: 'clk'),
            Logic(name: 'reset'),
            [for (var i = 0; i < ports; i++) DataPortInterface(width, address)],
            [for (var i = 0; i < ports; i++) DataPortInterface(width, address)],
            numEntries: entries);
        await registerFile.build();
        final reference = ReferenceMemory(registerFile);
        await reference.build();
        final checks = LeanChecks();
        for (final (name, memory) in [
          ('RegisterFile', registerFile),
          ('ReferenceMemory', reference)
        ]) {
          final model = LeanModel(memory,
              synthesizer: _synthesizer(),
              name: 'LeanStorage_${name}_E${entries}_P$ports');
          checks.add(model, memoryTheorems(model, memory, entries),
              suffix: 'Memory');
        }
        await checks.run();
      });
    }
  });

  group('a FIFO, from the contract of its storage', () {
    // One entry; depths that fill the pointers and ones that wrap short
    // of that; more entries than a state is given decidable equality for.
    for (final depth in [1, 2, 3, 5, 8, 32]) {
      test('depth $depth: where a beat goes, which comes out, how many',
          () async {
        final fifo = _fifo(depth);
        await fifo.build();
        final model = await LeanModel(fifo,
                synthesizer: _synthesizer(), name: 'LeanStorage_Fifo_D$depth')
            .abstracted([storageContract],
                name: 'LeanStorage_Fifo_D${depth}_FromStorage');
        expect(model.opened.single.module, isA<RegisterFile>());
        final checks = LeanChecks()
          ..add(model, fifoTheorems(model, fifo), suffix: 'Cycle')
          ..addContractChecks(model);
        await checks.run();
      });
    }

    test('beats come out in the order they went in', () async {
      // Filled from a reset and then emptied, which no theorem of one
      // cycle says by itself.
      const depth = 3;
      final fifo = _fifo(depth);
      await fifo.build();
      final model = await LeanModel(fifo,
              synthesizer: _synthesizer(), name: 'LeanStorage_Fifo_D$depth')
          .abstracted([storageContract],
              name: 'LeanStorage_Fifo_D${depth}_FromStorage');
      final t = model.topName;
      var state = '($t.step s clk 1#1 we x re)';
      for (var beat = 0; beat < depth; beat++) {
        state = '($t.step $state 0#1 0#1 1#1 d$beat 0#1)';
      }
      final filled = state;
      final reads = <String>[];
      for (var beat = 0; beat < depth; beat++) {
        reads.add('($t.out $state 0#1 0#1 0#1 x 1#1).readData = d$beat');
        state = '($t.step $state 0#1 0#1 0#1 x 1#1)';
      }
      final checks = LeanChecks()
        ..add(
            model,
            '''
theorem ${t}_order (s : $t.State) (clk we re : BitVec 1)
    (x ${[
              for (var beat = 0; beat < depth; beat++) 'd$beat'
            ].join(' ')} : BitVec 8) :
    ($t.out $filled 0#1 0#1 0#1 x 0#1).full = 1#1 ∧
    ${reads.join(' ∧\n    ')} ∧
    ($t.out $state 0#1 0#1 0#1 x 0#1).empty = 1#1 := by
  ${model.bvDecideTactic()}
''',
            suffix: 'Order')
        ..addContractChecks(model);
      await checks.run();
    });
  });
}
