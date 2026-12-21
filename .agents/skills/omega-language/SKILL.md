---
name: omega-language
disable-model-invocation: true
description: >-
  Use only when the user explicitly requests omega-language. Authoritative
  Omega programming language reference for writing, reviewing, and verifying
  .omg code — machines, transitions, termination, recasts, const/CLayout
  literals, builds, test groups, native bindings, and doc routing.
---

# Omega Language

Omega is a proof-carrying systems language whose programs are data-oriented
state machines. There is no `if`, `for`/`while`, growable heap, or unchecked
arithmetic — nested machines, tail `transition`s, contracts, and boundary
providers replace them. Code that looks plausible because it resembles Rust,
Zig, Ada, or Dafny is the usual way Omega examples come out wrong.

## Verification loop for every example

1. **Look up the form.** Open the governing file in `wiki/spec/` (or
   `wiki/language_guide/`) and read its current spelling.
2. **Find a passing instance.** Search `samples/` and crate-local
   `tests/fixtures/<feature>/pass/` for a passing program; verify copied forms
   against `wiki/spec/` before adapting.
3. **Prove it.** Compile and run through the current compiler built from `main`
   (`mbx build --release -p omega`). For runnable code, verify expected exit
   and output streams on both native and Psi (`omega build --compare-tests` for
   registered test groups).
4. **Cite it.** When showing an example, name the source file and report
   whether you ran it. If the wiki and compiler disagree, say so plainly.

## Ground truth ordering

1. **What the language is:** `wiki/spec/`. Start at `wiki/README.md`.
2. **Tutorials:** `wiki/language_guide/` (`language_guide.md` is the index;
   list the directory rather than assuming chapter names). Where the guide is
   silent, `wiki/spec/` decides.
3. **What works today:** the compiler built from current `main`.
4. **Evidence, not authority:** `samples/`, `source/library/`, and crate-local
   `tests/fixtures/<feature>/{pass,fail,run}/`. Check `samples/README.md` and
   `TASKS.md` for active migrations before copying a spelling.
5. **Not current rules:** `wiki/proposals/`, `wiki/drafts/`, `OWNER_QUESTIONS.md`.

## CLI & build workflow (`wiki/spec/build/command_line.md`)

- **Check:** `omega --check [--floor-only] <root.omg>` (`--floor-only` checks
  portability against the minimum required automatic proof floor).
- **Build native:** pass a distinct `--build-dir` per build root and explicit
  `--build-input` files to scope capture (avoids pulling in sibling `build.omg`
  files and stays under capture limits):
  ```sh
  omega build --target <target> \
    --build-dir ./build_application \
    --build-input build_application.omg --build-input source/main.omg \
    build_application.omg
  ```
  Set `OMEGA_LIBRARY_ROOT=<omega-repo>/source/library` when compiling outside
  the Omega repository.
- **Targets:** `windows_x86_64`, `windows_arm64`, `linux_x86_64`,
  `linux_arm64`, `macos_arm64`, `macos_x86_64` (never `windows_x64`).
- **Run / Psi:** `omega run <root.omg> [-- <args>...]` lowers to **Psi** and
  interprets. Verify native codegen by running the built binary directly.
- **Compare tests:** `omega build --compare-tests --build-dir build_tests ... build_tests.omg`
  runs registered test groups on both Psi and native and compares exit, stdout,
  stderr, and outputs.
- **Source & inspection tools:** `omega source parse <file>`,
  `omega source format [--check] <path>`,
  `omega source rewrite <ExactRule>... [--check] <root.omg>`,
  `omega psi inspect --machine <qualified> <root.omg>`.

## Core syntax & modern idioms

- **Clear, semantic naming:** Name every variable, parameter, field, and import
  alias for what it represents (`entry_index`, `array`, `destination`,
  `byte_count`, `remaining`, `numeric_policy`). Do not use single-letter or
  academic names (`i`, `j`, `n`, `x`, `s`, `e`) or shorthand (`arr`, `dst`,
  `rem`, `val`, `cur`, `lim`, `np`, `op`).
- **Imports** are package-root-relative (never `../`); `{omega}/...` for core
  and `{system}/...` for system providers. Qualify with `|alias|::Item`:
  ```omega
  use source/math.omg as math;
  use {omega}/language/core/numeric/numeric_policy.omg as numeric_policy;
  use {system}/console/console.omg as console;
  ```
- **Data (`wiki/spec/language/data_and_literals.md`):** `data` is either a
  record (fields only) or a sum (`case`s only) — never mixed. Nest a sum inside
  a record (or inline `operation: data Operation { case ... };`). Omitting
  runtime fields in a literal requires trailing `..` (zero-initializes omitted
  fields).
- **String literals & `CLayout<Record>` (`wiki/spec/language/constants.md`):**
  Quoted literals copy exact source bytes into fixed `[u8; LENGTH]` arrays
  (`let label: [u8; 13] = "Performative\0";`). Never hand-code ASCII byte arrays
  (`bytes[0] = 80u8; ...`). For fixed-offset `public const` C-ABI string pools
  (`CLayout<Record>`), pair exact-length `[u8; LENGTH]` fields with explicit
  `padding: [u8; PADDING_BYTES]` fields so every entry is a 1-line compile-time
  literal assignment (no loops, no `terminates?`).
- **Recasts (`wiki/spec/layouts/recasts.md`):** Borrow existing storage under a
  representation-compatible type with zero copy when geometry, alignment,
  validity, and authority match:
  - Fixed array to slice: `block as @[Element]` (required when a slice is
    expected).
  - Slice to fixed array: `@row[0..16] as @[u8; 16]` (range proves length 16).
  - Bit views: `let float_view: @f32 = @raw_bits as @f32; let value: f32 = $float_view;`.
  - Exclusive casts (`@mutable storage as @mutable Target`) require
    bidirectional validity or deferred establishment (invariant window).
- **Exact memory sizing & zero hardcoded caps (`/perfaware`):** Never invent
  arbitrary fixed buffer/loop/arg truncation limits or `Vec`-style growable
  heaps. Use Omega's size-prediction contracts: `Filesystem::metadata_path` +
  `VirtualMemoryHost` / `page_round_up_4k` for whole-file buffers,
  `InsufficientStorage(required)` for args/env sizing, and
  `PipeProbe::available` + cache-resident fixed streaming chunks for unbounded
  streams.
- **Control flow:** `transition` is always a completing (tail) statement; no
  `if` or `loop`. Factor inline branches followed by more work into nested
  `machine` helpers. Parenthesize binary expressions in arms:
  `true -> (left + right)`. Use `_ ->` for the false arm when dispatching on
  indexed fields.
- **Termination (`wiki/spec/language/termination.md`):**
  - **Termination is the default everywhere.** Acyclic straight-line machines
    terminate automatically — do not annotate straight-line helpers with
    `terminates?`.
  - Cyclic terminating machines prove descent with `terminates by`:
    `terminates by remaining -> |nat|::Nat::Descending`,
    `terminates by entry_index -> |nat|::Nat::IncreasingTo(entry_count)`, or
    `terminates by (current_offset, end_offset) -> |nat|::Nat::BoundedDistance`.
  - Use `terminates?` only for unranked cycles or machines calling a
    `terminates?` callee.
  - `const` evaluation (`wiki/spec/language/constants.md`) requires `reaches none`
    and ordinary checked termination (no `terminates?` anywhere in the call
    closure).
- **Effects & arithmetic:** Calls to `blocks?` machines require `blocks?` at the
  call site. Plain `+`, `-`, `*`, `<<`, and narrowing `as` are proof obligations;
  guard bounds explicitly or use declared numeric policies
  (`u32 in |numeric_policy|::Saturating`).
- **Builds & native bindings (`wiki/spec/build/foreign_bindings.md`):**
  - Bind program entry with `Build::bind(builder, windows_x86_64::ProgramEntry, |application|::main);`.
  - Bind native symbols with `Build::bind_native::<HostApi::symbol_name>(builder, target, ForeignBinding::DllImport { import: DllImport::PeByName { library: "...", export: "..." } });`
    (other cases: `PeByOrdinal`, `ElfVersioned`, `MachODylibSymbol`, `WasmImport`, `Syscall`).
- **Tests (`wiki/spec/build/testing.md`):** Register exact trait machine
  requirements via `builder.tests.group::<MyTests::unit>()`. Never wire tests
  into a release `ProgramEntry` — use a separate test build so release binaries
  carry 0 bytes of test code.

## On-demand references

- **Current traps & gotchas:** read [references/traps.md](references/traps.md)
  when hitting a compiler/proof error or writing native FFI.
- **Spec map (`wiki/spec/`):**
  - Language: `machines.md`, `data_and_literals.md`, `constants.md`,
    `termination.md`, `effects.md`, `numeric_values.md`, `ownership.md`,
    `state_contracts.md`, `simd.md`, `assembly.md`, `concurrency.md`.
  - Layouts: `plans.md`, `recasts.md`, `codecs.md`.
  - Build: `command_line.md`, `declarations.md`, `entry_roots.md`,
    `foreign_bindings.md`, `provider_selection.md`, `testing.md`, `embedding.md`.
  - Known compiler gaps: `TASKS.md`.
