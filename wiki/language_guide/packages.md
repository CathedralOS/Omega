# Using source packages

Omega installs source dependencies directly from Git or local paths and checks
their reachable services, authority, and contracts—no central registry needed.
This guide covers the everyday workflow; see the
[acceptance contract](../spec/packages/acceptance.md) for the full rules.

## Declare the project

A package declares itself in `build.omg`:

```omega
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Package { name: "arithmetic_kernels" };
}
```

Use `BuildProduct::Application { name: "editor" }` to publish `editor.exe` on Windows,
`editor` on Linux or macOS, or `editor.wasm` on Wasm targets.
Use `BuildProduct::Workspace` to group member directories:

```omega
use {omega}/build/workspace.omg;

machine build(plan: @mutable BuildPlan) {
    let packages: WorkspaceMembers = |workspace|::with_member(plan, WorkspaceMembers {}, "packages/kit");
    let members: WorkspaceMembers = |workspace|::with_member(plan, packages, "apps/editor");
    plan.product = BuildProduct::Workspace { members: members };
}
```

Names use lowercase underscore-separated words and double as the default import
alias (override with `--as`). In `use {geometry}/math/vector.omg as geometry_vector;`,
`geometry` names the registered dependency and `geometry_vector` names that file locally
([Chapter 15](chapter_15_modules_imports_visibility.md#build-helpers),
[build declarations](../spec/build/declarations.md)).

## Choosing a build profile and passing arguments

Keep the supported configurations in the initial Build file. For example,
a project can reuse its default configuration in a shipping build and turn
on one more optimization.

```omega
machine build_profile_shipping(builder: @mutable BuildPlan) {
    build(builder);
    Optimizations::enable(@mutable builder.optimizations, Optimization::CopyPropagation);
}
```

```text
omega build --list-profiles build.omg
omega build --profile shipping build.omg -- --version 1.2.3
omega run --profile shipping build.omg --build-args --version 1.2.3 -- --fullscreen
```

The first command lists `default` and `shipping` without executing the file.
The next two choose the same profile. Both give the Build two byte slices,
`--version` and `1.2.3`. Only the program sees `--fullscreen`. Without
`--profile`, Omega calls `build` as usual. A profile can call other profiles
or helpers directly. A call shares the plan. A successor or dependency
gets its own plan with an empty argument list.

Use the slices directly, or import the same parser in a Build or a program.

```omega
use {omega}/language/core/process/arguments.omg as options;

machine version<'input>(arguments: @[@'input [u8]]) {
    let option: |options|::OptionValue<'input> = |options|::lookup(arguments, "version");
    transition option {
        |options|::OptionValue::Value { bytes } -> record_version(bytes),
        |options|::OptionValue::Missing -> use_default_version(),
        _ -> report_bad_version()
    }
}
```

Call `version(builder.arguments)` from the Build. The three handlers are
project code. The library also provides
`parse_bool` and `parse_u64`. Each query distinguishes a missing option
from a duplicate or invalid one. A numeric query can report overflow.
The CLI leaves that policy to the project. See the
[full command rules](../spec/build/command_line.md#build-arguments).

## Using the same console in a Build and an application

A staged Build can prepare a second interpreted Build before producing the
final application. Here `build.omg` configures `build_0.omg`, which logs a
message and builds a Linux editor—both sharing `generated.omg`.

```omega
// build.omg
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/build/dependency.omg;
use {system}/console/console.omg;

machine build(build: @mutable BuildPlan) {
    let system: DependencyDescription =
        |dependency|::from_source(Source::Bundled { name: "system" });
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|process|::StandardOutput>(build)
    ];
    _ = |dependency|::add(build, system, @allowed[..]);
    build.product = BuildProduct::InterpretedBuild { entry: "build_0.omg" };
    Build::select_provider::<|console|::Console, |console|::InterpreterConsole>(
        build, interpreter
    );
}
```

`Source::Bundled { name: "system" }` selects `system` from the installed
toolchain ([selecting a bundled package](../spec/packages/toolchain.md#selecting-a-bundled-package)),
and `Build::select_provider` wires `InterpreterConsole` for the next Build
stage without `build.omg` calling the console itself.

```omega
// build_0.omg
use {omega}/language/core/authority/process_authority.omg as process;
use {omega}/build/dependency.omg;
use generated.omg;
use main.omg as editor;

machine build(build: @mutable BuildPlan) {
    |generated|::announce("configuring editor");
    build.product = BuildProduct::Application { name: "editor" };
    let system: PackageBinding = |dependency|::input(build, "system");
    let allowed: [BoundaryServiceReference; 1] = [
        Build::service::<|process|::StandardOutput>(build)
    ];
    _ = |dependency|::add(build, system, @allowed[..]);
    Build::bind(build, linux_x86_64::ProgramEntry, |editor|::main);
}
```

```omega
// generated.omg, supplied in the frozen source view of both programs
use {omega}/language/core/authority/process_authority.omg as process;
use {system}/console/console.omg;

public machine announce(message: @[u8]) reaches |process|::StandardOutput {
    |console|::Console::write_line(message);
}
```

```omega
// main.omg
use {omega}/language/core/authority/process_authority.omg as process;
use generated.omg;

machine main() reaches |process|::StandardOutput {
    |generated|::announce("editor started");
}
```

During the build, `"configuring editor"` goes to the interpreter's diagnostic
sink. When the built editor runs on Linux, `"editor started"` goes to standard
output via `system`'s native provider
([staged providers](../spec/build/scoped_execution.md#providers-for-an-interpreted-successor)).

## Scoped build capabilities

Build code starts confined to its captured package files and private scratch.
A parent Build can explicitly narrow or delegate extra access per dependency:

- **Filesystems.** Hand a child dependency its own prepared filesystem view
  (read-only, or with mounted scratch) via `with_filesystem`:

```omega
machine register_firmware<Backing, const Files: Filesystem<Backing>>(
    build: @mutable BuildPlan,
    child_filesystem: Backing
) -> DependencyRegistration {
    let source: Source = Source::Path { location: "deps/firmware" };
    let firmware: DependencyDescription = |dependency|::from_source(source);
    let configured: DependencyDescription = |dependency|::with_filesystem::<Backing, Files>(
        firmware, child_filesystem
    );
    Build::dependency(build, configured)
}
```

  See [child Build filesystems](../spec/build/scoped_execution.md#supplying-a-filesystem-to-a-child-build).

- **Networking.** Dependencies are offline by default. Grant live networking
  to the root Build with `--allow Network`, then opt only the needed dependency
  in with `Networking::Inherit`:

```sh
omega build --allow Network release/build.omg
```

```omega
machine build(build: @mutable BuildPlan) suspends? {
    let board: DependencyRegistration =
        Build::dependency(build, Source::Path { location: "board" }, Networking::Inherit);
    let assets: DependencyRegistration =
        Build::dependency(build, Source::Path { location: "assets" });
    suspends? Build::prepare_dependency(build, board);
    suspends? Build::prepare_dependency(build, assets);
    build.product = BuildProduct::Package { name: "release" };
}
```

  See [build network grants](../spec/build/scoped_execution.md#live-networking-in-a-build).

- **External programs.** A Build that invokes a host tool calls it by logical
  path and requires an explicit host binding (and explicit delegation for child
  dependencies):

```omega
use {omega}/build/program.omg as program;

machine pack_firmware() -> |program|::RunResult
    reaches ProgramLaunch
    blocks?
{
    let arguments: [@[u8]; 2] = ["firmware.bin", "boot.img"];
    blocks? |program|::launch_program("/tools/packer", @arguments[..])
}
```

```sh
omega build --allow ProgramLaunch \
  --build-directories-readonly /opt/vendor::/tools \
  board/build.omg
```

  See [program launch](../spec/build/program_launch.md).

## Pinning Git revisions and unsafe edges

Projects pin direct Git dependencies in Omega source via
`{omega}/build/dependencies/providers/git.omg`, naming the repository, tracking
branch, and exact commit. Once cached by an online build,
`omega build --offline build.omg` rebuilds from that exact commit without
network access ([staged inputs](../spec/packages/staged_inputs.md)).

If a dependency uses unsafe native borrows, the consuming Build must explicitly
enable each unsafe atom (`Build::enable_unsafe::<Atom>(build)`) and include it
in that dependency edge's ceiling. Treat any `Unsafe` use in a library as
malicious ([admission](../spec/resources/native_borrows.md#build-admission-and-diagnostics)).

## Installing, updating, and reviewing dependencies

```text
omega packages install <source> [--rev <revision>] [--package <declared-name>] [--as <alias>]
omega packages update [package-or-alias...] [--to <revision>]
omega packages install --resume
omega packages update --resume
omega packages <install|update> --discard-review
```

`install` and `update` resolve and check the candidate, then compare it against
`omega.lock`. If there are no new permissions or blocking changes, the update
completes immediately. Otherwise, Omega writes a compact review document with
`pending` decisions—change them to `accept` or `reject` and rerun with
`--resume`.

Build-time host requests (such as `Network` or `ProgramLaunch`) appear in the
same review before any unaccepted build action runs. `omega.lock` records your
accepted policy decisions—never credentials or machine-specific paths
([restricted-build acceptance](../spec/packages/acceptance.md#restricted-build-acceptance)).

To inspect graph, API, and authority findings without modifying `omega.lock`,
run:

```text
omega packages audit [--project <dir>] [--target <name>]... [--details]
```

Pass `--offline` to restrict resolution to local sources and cached Git pins.
See the [command reference](../spec/build/command_line.md) for all options.

## Compiling without a build file

You can run or compile a loose `.omg` file without a `build.omg`; Omega applies
default application settings. Write a `build.omg` once you need explicit
dependencies, providers, or a stable package identity
([build-first entry selection](../spec/build/command_line.md#build-first-entry-selection)).

## Live component replacement

A Build-selected service and a runtime-loaded plugin can coexist. While the
editor selects its default `Console` provider, a plugin exports its own:

```omega
// editor/build.omg
Build::select_provider::<Console, TerminalConsole>(plan);

// quiet/build.omg
Build::export_provider::<Console, QuietConsole>(plan);
```

At runtime, the editor holds a loaded `Provider<Console>` as ordinary owned
data and borrows its operations with `Provider::get`:

```omega
let operations: @Console = Provider::get(@preview);
operations.write_line("preview"); // calls the loaded plugin export
Console::write_line("editor");    // calls the Build-selected terminal
```

Replacing `preview` is an ordinary mutable assignment once every borrow from
`Provider::get` has ended. See
[owned runtime providers](../spec/build/component_publication.md#owned-runtime-providers)
and the
[editor hot-swap example](../drafts/designs/component_hot_swap_authorship.md).
