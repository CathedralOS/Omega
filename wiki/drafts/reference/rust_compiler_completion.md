# Rust compiler completion

Finish the Rust reference compiler against the ratified language and toolchain
specs before resuming Omega self-hosting. All six gates below must pass on the
same revision across all six hosted targets. This document defines the checks;
it does not claim they currently pass.

These are release gates, not per-PR checks. Day-to-day fixes follow the focused
[sample loop](../../../AGENTS.md#the-sample-loop) using existing crate tests,
fixtures, and sample tooling — do not rebuild a giant fixture corpus, results
ledger, or second task board.

## Scope

The compiler builds `.omg` source through the lowered-form checker and Psi
publication to native executables on Linux x86-64, Linux AArch64, macOS
AArch64, macOS x86-64, Windows x86-64, and Windows AArch64. The owner added
Windows AArch64 (`windows_arm64`) on 2026-11-23 and macOS x86-64
(`macos_x86_64`) on 2026-12-01.

The [specification and guide](../../README.md) define the required language,
not whatever the compiler happens to accept today. Returning an unsupported
error is honest, not a reduction in release scope — narrowing scope needs an
owner ruling. Unratified proposals are excluded.

Freestanding EFI, optimization quality, the bootstrap chain, and the
Omega-written compiler are separate tracks: they neither excuse a failing hosted
gate nor block one. The Rust compiler stays as an independent reference after
self-hosting resumes.

## Release matrix

| Gate | Required result | Evidence source |
| --- | --- | --- |
| `RC-REPOSITORY` | Formatting, lint, compilation, and crate boundary rules pass. | Repository commands below. |
| `RC-SOURCE-SEMANTICS` | Every ratified feature has positive and negative tests; valid source compiles and invalid source fails on the right obligation. | Workspace unit/integration tests and their fixtures (untested features remain open). |
| `RC-BUILD-AND-PACKAGES` | Build, immutable inputs, package identity, review, resolution, and compiler handoff agree without hidden authority or name-based guessing. | Package/build and workspace integration tests. |
| `RC-NATIVE-MATRIX` | All six targets pass independent ABI/calling and machine/object/image validators, with native execution verified on matching hosts. | Target/validator tests plus native/Psi sample runs on each host. |
| `RC-DIAGNOSTICS` | Invalid inputs report clear, stable errors instead of panicking, blaming an unrelated unsupported feature, or compiling silently. | Diagnostic/rejection tests and pinned sample-gate rejections. |
| `RC-REPRESENTATIVE-PROGRAMS` | Maintained samples check cleanly, hosted entries build native binaries, and deterministic exit/output oracles pass. | Unfiltered `sample-gate` on each host, inspecting every result category. |

One test run can satisfy multiple gates, but passing existing tests never proves
untested features. Add missing coverage in the owning crate rather than building
another repo-wide inventory. Log the exact commands and test sets — empty or
filtered runs never count as full release evidence.

## Commands

Run from a clean checkout with the pinned toolchain and host setup from
[testing prerequisites](../../../AGENTS.md#commands).

Repository checks:

```text
mbx xtask fmt --check
mbx clippy --workspace --all-targets -- -D warnings
mbx check --workspace --all-targets
mbx xtask check-boundary
```

Library and integration tests:

```text
mbx nextest run --workspace --no-fail-fast
```

Never restrict release runs to `--lib` (integration tests cover source,
publication, and diagnostics), and remember nextest skips doctests. Run package
and Build tests plus doctests with:

```text
mbx nextest run -p build-declarations -p source-acquisition --no-fail-fast
mbx test --doc -p build-declarations -p source-acquisition
```

On each hosted target machine:

```text
mbx xtask sample-gate
```

Run unfiltered and record the full sample list (optionally saving with `--out`).
`checked`, `no-oracle`, and `not-host-runnable` never count as native execution
passes: check-only samples must hit their expected check result, runnable
samples with oracles must actually execute, and invalid samples must fail with
their intended error. Unexpected skips, missing validators, or unimplemented
features stay open.

## Integration and trust checks

Finish full end-to-end use cases rather than toy demos. Allocation and
collections must reserve backing, create and lend elements, end loans, handle
failed growth, drop values, and return backing under the
[allocation contract](../../spec/resources/allocation.md) and its existing task
(no second collection API).

Compile-time evaluation must use the checked evaluation path with its real
dependencies — never a syntax-only evaluator or pass-order hack for missing
constants, operations, or target facts
([semantic evaluation](../../spec/language/evaluation.md)).

The [automatic proof floor](../../spec/proofs/contracts.md#required-automatic-discharge)
is mandatory: floor goals must discharge with no hints or extra search budget,
and `--floor-only` must work as specified.

Emit saved Psi with `omega --target <target> --emit-psi <program.psi> <build.omg>`.
If package review selected files with `--build-input` or `--optional-build-input`,
pass the same options to the producer. The sample gate records them in the
`arguments` array of the project's `update.json`. Omitting them can include a
nested control in the source snapshot and invalidate the reviewed identity.
[Local Build inputs](../../spec/build/command_line.md#local-build-inputs)

Record the manifest ID printed by the producer. After it exits, run
`omega run --target <target> --trusted-artifact <manifest-id> --outputs <observations> <program.psi>`
from the receiving directory. For a program that needs installed providers,
such as system console output, set `OMEGA_HOST_PACKAGE_LOCK` to the absolute
path of the receiving host's reviewed lock and `OMEGA_HOST_PACKAGE_LOCK_BLAKE3`
to the 64-digit hexadecimal BLAKE3 digest the host approved for that file.

Publish a native executable from the same saved program with
`omega --target <target> --trusted-artifact <manifest-id> --build-dir <native-out> <program.psi>`.
Run it with the same input. Compare its stdout, stderr and termination with
`stdout`, `stderr` and `termination.tsv` in the Psi observation directory.
Record the manifest ID, target and
host lock digest (if used) with the result. If
preparation reports `has no provider on target`, compare the package owner and
operation in the diagnostic with the reviewed binding for that target. Two
revisions can publish the same console operation under different package owners.
[Loading and preparation](../../spec/build/embedding.md#loading-and-preparation)

Publication fixes must test a standalone consumer without live producer source
objects, keeping exact applications, borrows, writes, and proof dependencies.
Tamper tests must fail at the owning boundary. Because native/Psi agreement
misses semantic bugs shared by both engines, keep expected-result, rejection,
and independent-validator tests.

Generalize fixes across normal uses of an operation using small targeted tests
(such as a loan forwarded through a generic helper and published contract)
rather than adding special cases or huge placement matrices.

Release-facing examples must match current rules and have tests verifying both
their positive behavior and advertised rejections; editing docs never replaces
running tests.

## Required platform runs

| Runner | Product identity | Required native observation |
| --- | --- | --- |
| Linux x86-64 | `linux_x86_64` | Execute emitted ELF x86-64 programs. |
| Linux AArch64 | `linux_arm64` | Execute emitted ELF AArch64 programs. For QEMU on Linux, run `qemu-aarch64 <native-out>/omega-program`. For emulated runs, record the host architecture, emulator and version (e.g. `qemu-aarch64 --version`). |
| macOS AArch64 | `macos_arm64` | Execute emitted Mach-O AArch64 programs. |
| macOS x86-64 | `macos_x86_64` | Execute emitted Mach-O x86-64 programs. |
| Windows x86-64 | `windows_x86_64` | Execute emitted PE x86-64 programs. |
| Windows AArch64 | `windows_arm64` | Execute emitted PE AArch64 programs. |

Generating bytes for another target never replaces executing on that target.
Platform-specific tests may skip where inapplicable, but missing runners,
unavailable engines, unexpected ignores, timeouts, and OOMs leave gates open.
List expected exclusions beside results rather than hiding them in pass rates.

## Pending host-qualification runs

These checks wait only on execution on the named target host, not on missing
compiler code. Keep them here rather than in `TASKS.md`; if a host run fails,
open a concrete bug in `TASKS.md` for that failure.

- **Windows AArch64 (`windows_arm64`):** run native/Psi comparisons on a real
  Windows ARM64 host for the six static-machine families
  (`positional_implementation_binder`, `open_const_implementation`,
  `open_record_const_implementation`, `named_conformance_dispatch`,
  `generic_calling_policy`, `domain_selected_cleanup`), the locked
  positioned-I/O fixture
  (`source-rust/application/tests/fixtures/filesystem/run/locked_position/build.omg`),
  and lossless argv (`prism_runtime_io.rs` and `runtime_program_launch.rs`).
- **macOS x86-64 (`macos_x86_64`):** run the remaining 21 of 33
  `generic_calling_policy` cases ([previous run #7893](https://github.com/CathedralOS/Omega/pull/7893)),
  `macos_indexed_arguments_agree_between_psi_and_native`, and the launcher
  round trip.
- **Linux AArch64 (`linux_arm64`):** run
  `linux_cli_entry_receives_kernel_argument_bytes` with the Build launcher
  (`source-rust/application/tests/fixtures/arguments/run/launcher_round_trip/build_launcher/build.omg`).
- **Desktop GUI programs (for example [Hollow](../../../samples/programs/gui/dungeon_crawler/README.md)):**
  verify movement and rendering via an automated input/framebuffer test harness
  rather than manual window-focus checks.

## Closure rule

All six gates close only on one clean commit with all six hosted runs recorded
(commit, pinned toolchain, OS/arch, commands, test sets, results, elapsed time,
and exclusions). When an unfiltered six-host run fails, group failures by the
first stage that loses the required fact (including callback-result borrow
relations and placed linear-field take/refill/swap) and open concrete repair
items in [TASKS.md](../../../TASKS.md). Keep results tied to their exact
revision and host; Git history holds older runs.

Any regression reopens its gate, and chronically slow, flaky, or OOMing gates
stay open until fixed or replaced with equal or stronger deterministic tests.
Never narrow scope, weaken checks, or mark skipped checks as passed.

Open concrete bugs discovered by these gates in [TASKS.md](../../../TASKS.md)
and delete this plan once the release gates close.
