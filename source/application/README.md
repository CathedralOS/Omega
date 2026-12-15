# Hosted Omega CLI

Start at [main.omg](main.omg). The bound program entry calls
[application.omg](application.omg), which reads a single invocation and
dispatches it. The corresponding Rust entry is
[main.rs](../../source-rust/application/src/main.rs).

[arguments/arguments.omg](arguments/arguments.omg) reads complete process
arguments, skips global `--verbose` flags and keeps values literal after
`--`. It calls [cli_subcommand_arguments](cli_subcommand_arguments) for
source command selection. [arguments/usage.omg](arguments/usage.omg)
carries the Rust command synopses.

The hosted entry currently handles top-level help, `--version` / `-V`, source help, source
command errors, `source parse`, live
`source format [--check] [--] <path>...` (for files and recursive directories),
live `source analyze --artifact <file> [--target <name>] [--padding | --sparse-access | --allocations | --all] [--summary | --details | --finding <number>] [--wire <new-file>] [--max-psi-input-bytes <bytes>]`
saved-Psi layout, cycle, and binary wire analysis,
live `psi inspect --artifact <file> [--max-psi-input-bytes <bytes>] [--emit-observation-profile <file> | --verify-observation-profile <file>]`
artifact validation, observation profile derivation/verification, and reporting,
live `run [--target <name>] [--psi-work-budget <positive-u64>] <source.omg>` for a single-file application,
and live `run [--max-psi-input-bytes <bytes>] [--psi-work-budget <positive-u64>] [--trusted-artifact <manifest-id>] <program.psi>`
saved-Psi execution via `omega_interpreter`. Each argument has 4096 bytes of storage.

For a standalone source file, `build [--target <name>]... [--build-dir <dir>] <source.omg>`
parses and checks the file once. Each target gets its own entry slot and
Psi publication. The [application dispatcher](source_to_native/application_image.omg)
sends those bytes to the selected backend. The CLI checks entry and program
identity before installing a native executable or an [Alpha tape](../subsystems/compiler/psi-to-alpha/README.md).
An unsupported target or body fails that target. Explicit Build
execution and registered test builds remain unavailable in the hosted CLI.

Source `run` and `build` share manifest extraction and target planning for
the named file. Neighboring manifests have no effect. A free `build` takes
precedence over `main`. Both commands report malformed bindings during
planning and refuse explicit Build execution after a successful plan.
With [core's default Build](../../wiki/spec/build/command_line.md#build-first-entry-selection),
`run` checks the already parsed source and uses the planner's entry slot.
A free `main` must take no parameters and return unit. The hosted frontend checks the program and publishes Psi in memory. The
interpreter checks the publication fingerprint and selected entry before
running it. This path supports straight-line machines with simple scalar
values and calls. Packages, host services and other Build logic are outside
this profile.

Saved execution currently supports the synchronization-free profile. The
engine decodes the immutable input, checks the whole synchronization
projection (including dormant machines) and indexes only supported
instructions before entering the first frame. A nonzero obligation, such
as a boundary call, an atomic access, or suspension metadata, refuses
execution. The optional trusted manifest also has to match and cannot
override these checks. Inspection remains available for rejected images.
[commands/source.omg](commands/source.omg) reads through EOF and validates
UTF-8. The [single-file parser](../subsystems/compiler/source-to-psi/source-syntax/source_syntax.omg)
then lexes the input into the compact stream and passes it to Stage 01.
Encoding and lexical errors report the byte range, line and byte column.
[commands/format.omg](commands/format.omg),
[commands/analyze.omg](commands/analyze.omg),
[commands/inspect.omg](commands/inspect.omg), and
[commands/run.omg](commands/run.omg) allocate their working tables in
OS virtual memory so all four commands run cleanly under Linux's default 8 MiB
stack limit.

Only a complete parse succeeds. Stage 01 currently accepts package declarations,
file imports and trivia. It checks imports across the whole file after parsing.
Unsupported declarations and exhausted token
storage return 1. Help describes the target CLI.

## Linux x86-64 smoke checks

Run these from the repository root with the Rust compiler on PATH.

```sh
omega build --target linux_x86_64 --build-dir /tmp/omega-app source/application/build.omg
/tmp/omega-app/omega-program --version
/tmp/omega-app/omega-program source parse --help
/tmp/omega-app/omega-program source format --check source/application/main.omg
/tmp/omega-app/omega-program source analyze --help
/tmp/omega-app/omega-program source analyze --artifact <saved.psi>
/tmp/omega-app/omega-program psi inspect --help
/tmp/omega-app/omega-program psi inspect --artifact <saved.psi>
/tmp/omega-app/omega-program psi inspect --artifact <saved.psi> --emit-observation-profile /tmp/out.obs
/tmp/omega-app/omega-program psi inspect --artifact <saved.psi> --verify-observation-profile /tmp/out.obs
/tmp/omega-app/omega-program run --help
/tmp/omega-app/omega-program run samples/programs/basics/standalone/main.omg
/tmp/omega-app/omega-program build --build-dir /tmp/omega-standalone samples/programs/basics/standalone/main.omg
/tmp/omega-standalone/omega-program
/tmp/omega-app/omega-program run <saved.psi>
omega build --compare-tests --target linux_x86_64 source/application/arguments/cli_subcommand_arguments/build.omg
```

The [bootstrap compiler](../../bootstrap/omega/README.md) must build this
same application. The hosted CLI can compile standalone scalar programs to
[Alpha tape](../subsystems/compiler/psi-to-alpha/README.md) using the shared
frontend and Psi publication path.

```sh
/tmp/omega-app/omega-program build --target alpha_bootstrap --build-dir /tmp/omega-alpha example.omg
python3 tests/bootstrap/interpreted/alpha/reference/alpha_ref.py /tmp/omega-alpha/omega-program.tape
```
