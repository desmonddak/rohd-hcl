# Contributing to the ROHD Hardware Component Library

Thank you for considering contributing to the ROHD Hardware Component Library
(ROHD-HCL)! Contributions from the community are vital to making this a
successful project.

Anyone interested in participating in ROHD-HCL is more than welcome to help!

Check out the [component list](./doc/README.md) to see what's already
implemented and where there's more work to do.

## Code of Conduct

ROHD-HCL adopts the [Contributor
Covenant](https://www.contributor-covenant.org/) v2.1 for the code of conduct.
Read the [ROHD-HCL Code of Conduct](CODE_OF_CONDUCT.md).

## Getting Help

### Chat on Discord

[Discord](https://discord.com/) is a free online instant messaging app which you
can use directly in your web browser or install to your device. Feel free to
join to look around at the conversations and have a real-time discussion with
the ROHD community. This a great place to ask questions, get help, engage with
the rest of the community, and discuss new ideas.

Join the Discord server here: <https://discord.com/invite/jubxF84yGw>

### GitHub Discussions

GitHub Discussions is a place where you can find announcements, ask questions,
share ideas, show new things you're working on, or just discuss in general with
the community! If you have a question or need some help, this is a great place
to go.

You can access the discussions area here:
<https://github.com/intel/rohd-hcl/discussions>

### GitHub Issues

If something doesn't seem right, you're stuck, there's a critical
feature/enhancement missing, you find a bug, etc. then filing an issue on the
GitHub repository is a great option. Please try to provide as much detail as
possible. Complete, stand-alone reproduction instructions are extremely helpful
for bugs!

You can file an issue here:
<https://github.com/intel/rohd-hcl/issues/new/choose>

### Stack Overflow

[Stack Overflow](https://stackoverflow.com/) is a great tool to ask questions
and get answers from the community. Use the `rohd` and/or `rohd-hcl` tag when
asking your question so that others in the community who subscribe to that tag
can find and answer your question more quickly!

### Meetings in the ROHD Forum

The [ROHD Forum](https://intel.github.io/rohd-website/forum/rohd-forum/) is a
periodic virtual meeting for developers and users of ROHD that anyone can join.
Feel free to join the call!

## Getting Started

### Requirements

You must have [Flutter](https://docs.flutter.dev/get-started/install) installed
to develop ROHD-HCL. Flutter provides the Dart SDK and is required because the
pub workspace contains both the Dart `rohd_hcl` package and the Flutter
`confapp` package.

The root test suite uses Icarus Verilog. Verilator and SystemC checks are
optional locally and skip when their toolchains are unavailable. On Ubuntu,
install the native dependencies for full coverage with:

```shell
sudo apt-get update
sudo apt-get install -y iverilog verilator g++ libsystemc-dev ccache
```

CI and the development-container setup install these dependencies. Set
`ROHD_REQUIRE_VERILATOR=1` and `ROHD_REQUIRE_SYSTEMC=1` to require both optional
backends, as CI does. A failure compiling or running a generated design with
an available tool is still a test failure.

A check in one of these tools that has passed is recorded for each user under
`~/.cache/rohd` (or the directory `ROHD_CACHE` names) and made again only when
something it depends on changes: the tool, its options, or any character of
the generated design and its test bench. `SimCompare` does this for the checks
it makes. A test that writes a harness by hand runs its tools through
`RecordedProcesses` (`package:rohd/src/utilities/recorded_processes.dart`) in
place of `Process.run`, as the tests under `test/memory` do. A failure is
never recorded. Set `ROHD_IGNORE_CACHE=1` to make every check again.

After a change, run only the test files that it could affect:

```shell
dart run tool/validation/affected_tests.dart
```

A test file that has passed is not run again until something it depends on
changes: the code it can run, in ROHD-HCL and in a ROHD used from a path,
what the other libraries it imports declare, the files it names, the tools,
and the settings in the environment. Comments and layout are not code. Paths
after the options limit the run to those files or directories, `--list` only
names what would run, `--why FILE` writes what a test file depends on, to
compare before and after a change, and what follows `--` goes to
`dart test`. Use `dart test` itself to run a test regardless. The file is a
copy of ROHD's, kept the same by a test.

A test file is run after every change if its code can find a file it does
not name: by asking for the current directory, the directory above another
or where the program is, or by running a program other than a simulator or
a compiler (`--free` lists these files and the reason for each). Name
fixture paths as standalone string literals, even when passing them in
options such as `--yaml=$fixture`. Keep what a test writes under `tmp_test`
or in a temporary directory; what git ignores is taken to be left by a
run, and is in no key.

Lean 4 checks of generated models are likewise optional locally: tests using
`LeanChecks` or `expectLeanProofs` skip when `lake` is not found on `PATH`, in
`~/.elan/bin`, or at `ROHD_LAKE`, and `ROHD_REQUIRE_LEAN=1` makes that a
failure. Await them, and call `closeLeanSession` from `tearDownAll` in a test
file that uses them. They come from `package:rohd/lean.dart`: ROHD provides
the translator, the Lean `Rohd` library, the running Lean process and the
record of checks, and ROHD-HCL adds its specifications in `lean/RohdHcl` and
its component proofs in `test/formal/hcl`. Checks that have passed are
recorded in the same way, under `~/.cache/rohd/lean`, and not repeated until
they change; delete that directory to make them all again. The checks that
have passed are also listed, by the SHA-256 of their text, in
`test/formal/lean_proved.txt`, so that a new checkout makes only those
that have changed and a machine without Lean still runs the tests whose
checks are all listed. After changing hardware that is proved, a claim or
a Lean specification, run `dart run tool/validation/record_proofs.dart`
and commit the file; `ROHD_IGNORE_CACHE=1` makes every check whatever is
recorded. Install `elan` with `tool/gh_actions/install_lean.sh`. ROHD decides
the version of Lean: the first Lean check writes `lean/lean-toolchain` and
the Lake project for ROHD's library under `.dart_tool/rohd_lean`, so run a
Lean test before opening `lean/` in an editor. See
[formal verification](doc/formal_verification.md).

When a component is proved for every input in `test/formal/hcl`, simulate
that configuration on the operands from `sampledOperands`
(`test/arithmetic/sampled_operands.dart`) rather than on every input, and
spend simulation on what the proof does not cover: other configurations,
clocked behavior, and other simulators.

Where a configuration can be both enumerated and proved, state it once as a
`CompleteObligation` and call `expectCompleteChecks`, which runs the
cheaper of the two and never enumerates in place of a rejected theorem.
Without Lean it enumerates what fits its budget and skips the test for the
rest. Check separately what neither method states, such as the generated
SystemVerilog. `PlainAdderCheck` and `EnumeratedClaim` in
`test/formal/hcl/lean_hcl_test_helpers.dart` are the pattern. Up to about
2^12 inputs, simulating every one usually costs less than a fresh proof.

A proof at selected widths does not replace an exhaustive parameter sweep.
The `FloatToFixed` narrowing test still drives every finite input at each
geometry and checks the outputs that fit. It saves work by computing the
reference result once per fractional width, then checking its signed range
at each integer width. Verify the input order, fit decisions, and expected
bits against the original oracle when making this kind of change.

In hot arithmetic sweeps, build detailed diagnostics only on failure.
Reuse a reference result that does not change between cases, while still
driving and checking each case in the original order.

Compiling for the native backends is most of what their tests cost, so use
the helpers that share that work rather than calling the tools directly.
`checkVerilatorVector` in `test/verilator_test_utils.dart` builds the model
without C++ optimization and, when `ccache` is installed, reuses compiled
objects: Verilator's runtime is the same for every design and is most of
building a small one. A test that compiles its own SystemC harness passes
`systemCHeaderArguments` from `test/systemc_test_utils.dart` to the compiler,
before the source file, to use a `<systemc>` header precompiled once under
`tmp_test/systemc_pch`. Run a tool's `main` in the test rather than starting
`dart run`, which compiles the tool again each time.

Every class of module can be explored with nothing written for it:

```shell
dart run tool/validation/explore.dart
```

This reads the constructors from the source (with `analyzer`, a development
dependency, and `tool/exploration/generate_builders.dart`, which is a copy of
the file of that name in ROHD and is kept the same as it by a test), builds
each class with arguments made up from its constructor's signature, varies
each parameter, divides the configurations that build into
regions in which the generator produced one design, and for one
configuration of each region compares ROHD's simulation with the generated
SystemVerilog in Icarus Verilog and with a Lean model, on inputs made up
from the ports. A parameter that is a function is given what fits it: the
constructors of that type, an operator on signals, or a function that makes
up what it returns. Packed typed values can use ROHD's identity codec.
If the uniform sizes fail, exploration also tries one numeric or width
boundary at a time in a small configuration. The constructor still decides
which arguments work. If a class cannot be built from its signature and has a
`Configurator`, exploration can use that example. The reports are written
to `build/exploration`: one page for each class and an index.
`--budget` and `--elaboration` set the
time allowed for each class, and class names as arguments limit the run to
those. Results are recorded as for the other checks, so a second run makes
only the checks that have changed.

For deterministic signature builds, `--reuse-stimulus` reuses a compiled
exploration worker and looks up ROHD observations before driving the
simulator. The observations are keyed by the exact construction, the
closed RTL fingerprint, and the Dart sources and dependency resolution.
The Icarus and Lean comparisons retain their own independent keys. A Lean
translation is skipped only if the exact prepared check still has a
passing record under the current Lean sources and toolchain. This opt-in
does not skip elaboration by itself, use Confapp examples as cache
evidence, or extend coverage beyond the recorded stimulus. Leave it off when
component behavior depends on untracked runtime inputs, such as external
files. `ROHD_IGNORE_CACHE=1` controls lookup as for the other recorded
results.

`--reuse-discovery` skips an already completed signature sweep when the
same sources, builder, and discovery settings are in use. The report
marks the recorded configurations and regions as reused. It rebuilds
their representative and edge points for the requested backend checks,
with their own budget; the record supplies no check outcomes. A sweep
that exhausted its elaboration time or encountered a build fault is not
stored. As with stimulus reuse, use this only for deterministic builders
with known external inputs, not Confapp examples.

A report is facts and no score. What helps it most:

- Reject arguments that a component does not support with an `ArgumentError`,
  which says that an argument is at fault, so that what it supports can be
  told from what breaks it: the report counts the two apart. A
  `RohdHclException` is counted as a rejection too. A `RangeError` is not,
  because an index out of range throws one where nothing was meant.
- Name a clock `clk` or `clock`, or end its name with one of those, and a
  reset likewise with `reset` or `rst`: that is how they are told from data.
- Configurators are optional examples, not sources of supported parameter
  ranges, component contracts, or formal coverage.

The exploration checks that three accounts of a component agree, not that
any is right: tests and proofs do that.

A component stays connected to the signals it was built on. When a loop, or
the tests of a group, build one component after another on the same input
signals, driving those signals simulates every component built so far. Give
each component its own inputs: create them inside the loop, or in `setUp`.

Cache behavioral-SystemC hierarchy checks use a three-minute per-test
compilation budget, matching the existing CSR checks, rather than the default
30 seconds. Native compiler contention can exceed the default even when
simulation is fast. These checks report native generation, compilation, and
execution phases on failure; this does not change the global test timeout.

The **Native Backends** workflow reports separate **SystemC Checks**,
**Verilator Checks**, and **Lean Checks** on pull requests, pushes to `main`,
and manual runs. It selects test files using the SystemC availability guards,
the Verilator warning-check helper, or the Lean proof helper and runs them with
two concurrent suites to limit native compiler contention. These checks supplement, rather than replace, the full
root suite in the General workflow and the main-branch coverage workflow.
`tool/gh_actions/run_tests.sh` accepts test-runner arguments for focused CI runs;
without arguments it still runs the full root suite and requires both backends.

Local native SystemC skips use a concise availability message rather than
printing the compiler probe output. `ROHD_REQUIRE_SYSTEMC=1` turns an
unavailable toolchain into a failure with the full probe diagnostic.

ROHD caches a precompiled SystemC header in `tmp_test/pch`. If SystemC is
first used by concurrent test isolates, they can race while building this
shared cache, corrupting it and causing native compiler errors. The shared CI
test runner and coverage workflow prepare the cache serially using ROHD's
compiler path before starting parallel tests. This preflight requires SystemC,
checks generated behavior, and fails if the precompiled header is not created.
For local parallel native runs with a cold cache, prepare it first:

```shell
dart run test:test tool/gh_actions/prepare_systemc_test.dart --concurrency=1
```

If SystemC is upgraded or replaced, linker errors mentioning a different
`sc_api_version` can indicate a stale cache. When no tests are running, remove
`tmp_test/pch/systemc.h.gch` and rerun the tests; ROHD rebuilds the header using
the installed SystemC version.

### Setup Recommendations

#### On your own system

[Visual Studio Code (VSCode)](https://code.visualstudio.com/) is a great IDE for
development. You can find installation instructions for VSCode here:
<https://visualstudio.microsoft.com/#vscode-section>

The Dart extension extends VSCode with support for the Dart programming language
and provides tools for effectively editing, refactoring and running. Check out
the detailed information: <https://dartcode.org/>

If you're developing on a remote host, VSCode has a Remote SSH extension that
can help: <https://code.visualstudio.com/docs/remote/ssh>

If you're on Microsoft Windows, you may want to consider developing with Ubuntu
WSL for a Linux environment: <https://learn.microsoft.com/windows/wsl/install>

#### In GitHub Codespaces

[GitHub Codespaces](https://github.com/features/codespaces) are a great feature
provided by GitHub allowing you to get into a development environment based on a
pre-configured container very quickly! You can use them for a limited number of
hours per month for free. ROHD-HCL has set up GitHub Codespaces so that you can
immediately start running examples and developing.

The below button will allow you to create a GitHub Codespace with ROHD-HCL
already cloned and ready to roll:

[![Open in GitHub
Codespaces](https://github.com/codespaces/badge.svg)](https://github.com/codespaces/new?hide_repo_select=true&ref=main&repo=621521356)

To run the component Configurator, especially useful for visualizing the RTL
output of your component using different parameters:

```shell
flutter pub get
bash tool/generate_confapp_assets.sh
cd build/confapp
flutter run --no-pub --profile -d web-server --web-hostname=0.0.0.0 --web-port=3000
```

### Cloning and Running the Tests

Once requirements are installed, you can clone and run the test suite:

```shell
git clone https://github.com/intel/rohd-hcl.git
cd rohd-hcl
flutter pub get
dart test
```

The optional `test/netlist_yosys_components_test.dart` compares selected
combinational components' ROHD JSON and SystemVerilog using Yosys. It requires
a local ROHD checkout with `omitRohdMetadata` and
`tool/yosys_netlist_miter.dart`, plus `yosys` on `PATH` (or `ROHD_YOSYS` set to
its executable). The test skips when the local ROHD support or Yosys is absent;
when ROHD support is present, an explicitly configured but invalid `ROHD_YOSYS`
fails. These are two-state combinational checks, and their techmaps are
specific to the tested configurations, not general models for every design.

The checked-in root `pubspec_overrides.yaml` defines the local Pub workspace
containing `confapp`, so dependency resolution is shared and should be run from
the repository root. Pub excludes this override and Confapp from the published
`rohd_hcl` package.
Confapp's source assets are generated only for app builds and tests. The
generator creates an ignored project in `build/confapp`, leaving the workspace
manifest and ordinary root tests independent of the generated assets.

The app includes the root `analysis_options.yaml`, keeping both packages on the same
analyzer policy while retaining app-specific generated-file exclusions. Open
`rohd-hcl-multipackage.code-workspace` in VS Code to load both workspace
packages as top-level folders.

See [confapp/DEVELOPER.md](confapp/DEVELOPER.md) for the local checkout
assumptions, dependency-source selection, and generated override workflow.

To validate both workspace packages:

```shell
dart analyze --fatal-infos
dart test
(cd confapp && flutter analyze --fatal-infos)
bash tool/generate_confapp_assets.sh
(cd build/confapp && flutter test --no-pub --platform chrome)
```

The coverage workflow runs the root test suite with Dart line coverage and
publishes a badge for `main` after successful collection. With `lcov` installed,
produce a local HTML report and badge using:

```shell
tool/generate_coverage.sh --generate-svg
```

## How to Contribute

### Reporting Vulnerabilities

Please report any vulnerabilities according to the information provided in the
[SECURITY.md](SECURITY.md) file.

### Reporting Bugs

Please report any bugs you find as a GitHub issue. Please try to provide as much
detail as possible. Complete, stand-alone reproduction instructions are
extremely helpful for bugs!

Some helpful information you can include:

* Output of `dart --version`
* Your dependencies from `pubspec.yaml`
* The version of ROHD and ROHD-HCL you're using
* Command you ran and output
* Reproduction code and steps

### Suggesting Enhancements

If you have an idea for a feature or enhancement that would make ROHD better,
feel free to submit a GitHub issue! Discussion on the ticket about pros & cons,
strategy, etc. is encouraged.

### Discussing Issues

If you have an opinion or helpful information on any open issue, feel free to
comment! Even if you don't have the time to implement a change, providing
valuable input is great too!

### Fix or implement an Issue

Take a look around the issues on the repo and see if there's any you'd like to
take ownership of. For your first contributions, look for issues tagged with
`good first issue`, which are intended to be easier to get started with. Feel
free to ask for help or guidance!

### Pull Requests

If you have a change that you have implemented and would like to contribute, you
can open a pull request. Please try to make sure you have implemented tests
covering the changes, if applicable. Smaller, simpler pull requests are easier
to review.

Be sure to run the test suite (`dart test`) before asking for your code to be
merged. You may also locally generate API documentation (`dart doc`) to make
sure it looks right and doesn't have any errors. You should use the dart
formatter on all code (`dart format .`), and may prefer to have it automatically
format on every file save. If you are using VSCode with the Dart extension, then
consider using the recommended settings:
<https://dartcode.org/docs/recommended-settings/>

**Tests must pass, documentation must generate, and the formatter must be run on
every pull request or the automated GitHub Actions flow will fail.**

Maintainers of the project and other community members will provide feedback and
help iterate as necessary until the contribution is ready to be merged.

Please include the SPDX tag near the top of any new files you create:

```dart
// SPDX-License-Identifier: BSD-3-Clause
```

Here is an example of a recommended file header template:

```dart
// Copyright (C) 2021-2026 Intel Corporation
// SPDX-License-Identifier: BSD-3-Clause
//
// example.dart
// A very basic example of a counter module.
//
// 2021 September 17
// Author: Max Korbel <max.korbel@intel.com>
```

### Component design and ownership

Organize components by their public responsibility and dependency contract,
not by the branch or PR that introduced them. Start with the
[component guide and index](doc/README.md) and reuse, extend, or compose an
existing component when it already supplies the needed behavior.

* Keep synthesizable hardware, simulation-only models, and verification
  helpers clearly identified. Components should be reusable and configurable
  where useful, with tests and documentation for timing and restrictions.
* Keep domain algorithms and state in their functional category. Separate
  protocol-neutral cores from transport handshakes, buffering, and accounting;
  see [protocol composition](doc/components/protocol_composition.md).
* ROHD owns fundamental signal/value operations, simulation, and backend
  generation. HCL owns configurable components and their behavioral models;
  ROHD-VF owns reusable verification infrastructure.
* Preserve existing arithmetic and interface behavior when adopting upstream
  primitives. Define width, signedness, X/Z, reset, and compatibility semantics
  and test relevant reference and generated-RTL behavior. Moving an HCL
  operation upstream requires a compatibility review and migration plan.

#### Adding a New Component

Check existing components and open issues first. The
[component authoring guide](doc/Component.md) covers construction, testing,
and integration requirements.

You can generate a schematic netlist from a module while developing it; a
`Configurator` is not required. Create a small runner such as
`tool/generate_my_component_netlist.dart`:

```dart
import 'dart:io';

import 'package:rohd/rohd.dart';
import 'package:rohd_hcl/rohd_hcl.dart';

Future<void> main() async {
  final module = MyComponent(/* constructor arguments */);
  await module.build();

  final output = File('build/my_component.rohd.json');
  output.parent.createSync(recursive: true);
  await output.writeAsString(module.generateNetlist());
}
```

Replace `MyComponent` and its arguments with the module you want to inspect,
then run:

```shell
dart run tool/generate_my_component_netlist.dart
```

This writes a native ROHD netlist to `build/my_component.rohd.json`. The
standalone [ROHD schematic viewer](doc/schematic_viewer/README.md) loads a
netlist through its `json` query parameter.

To add the component to the library, follow the steps below, referencing other
components as examples.

1. Create the dart code for constructing the module in the matching
   `lib/src/<category>/<subcategory>/` directory (see the source layout in
   [doc/README.md](doc/README.md)) and export it from that subcategory's barrel.
1. Create unit tests in `test/<category>/`, matching the component's
   `lib/src/<category>/` family. When a category grows beyond roughly six direct
   test files, split them into `test/<category>/<subcategory>/` directories
   matching the source subcategories.
1. To expose the component in the configuration app and include it in the
   registry-wide netlist generation:
   1. Create a new config in `lib/src/component_config/components`, overriding
      `category` and `subcategory` to match the source directory.
   1. Update the component registry in
      `lib/src/component_config/components/component_registry.dart`.
   1. Add the module's source path to
      `confapp/lib/hcl/module_source_assets.dart` and run `bash
      tool/generate_confapp_assets.sh`.
1. Add or update the permanent topic documentation under `doc/components/` and
   link it from [doc/README.md](doc/README.md). Update the root README when
   introducing a new category.
1. Add user-visible changes and compatibility notes to the Unreleased section
   of [CHANGELOG.md](CHANGELOG.md).
1. Track planned typed-payload and compatibility removals in
   [DEPRECATION_PLAN.md](DEPRECATION_PLAN.md); deprecate APIs only when their
   replacement and migration guidance are available.

After registering a `Configurator`, run `dart run gen/generate.dart` to generate
native ROHD netlists for the registered components in `build/*.rohd.json`.
The configuration app also offers a synthesized schematic by running Yosys in
a web worker. For equivalent command-line conversion, install OSS CAD Suite
with `tool/gh_actions/install_opencadsuite.sh` and run
`tool/converters/verilog_json.sh <module.sv>`.

The `confapp/` directory contains the source code for the Flutter configuration
app, if you would like to run that locally.

### Creating a New Package

Not every new contribution has to go directly into the ROHD or ROHD-HCL
frameworks! If you have an idea for a reusable piece of hardware, tooling,
verification collateral, or anything else that helps the ROHD ecosystem but is
somewhat standalone, you can make your own package that depends on ROHD.
Building an ecosystem of reusable components is important to the success of
ROHD. Reach out if you want some help or guidance deciding if or how you should
create a new package.

## Style

Like ROHD, ROHD-HCL follows the official Dart recommended style guides and
lints. The analyzer will help ensure that your code is written consistently with
the rest of ROHD.

Here are some links to help guide you on style as recommended by Dart:

* Effective Dart: <https://dart.dev/guides/language/effective-dart>
* Style: <https://dart.dev/guides/language/effective-dart/style>
* Documentation: <https://dart.dev/guides/language/effective-dart/documentation>
* Usage: <https://dart.dev/guides/language/effective-dart/usage>
* Design: <https://dart.dev/guides/language/effective-dart/design>

We recommend following these same guidelines for any of your own packages you
may create for the ecosystem, as well.
