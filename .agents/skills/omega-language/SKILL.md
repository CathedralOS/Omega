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
    --build-dir ./build_app \
    --build-input build_app.omg --build-input src/main.omg \
    build_app.omg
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

- **Imports** are package-root-relative (never `../`); `{omega}/...` for core
  and `{system}/...` for system providers. Qualify with `|alias|::Item`:
  ```omega
  use src/math.omg as math;
  use {omega}/language/core/numeric/numeric_policy.omg as np;
  use {system}/console.omg as console;
  ```
- **Data (`wiki/spec/language/data_and_literals.md`):** `data` is either a
  record (fields only) or a sum (`case`s only) — never mixed. Nest a sum inside
  a record (or inline `op: data Operation { case ... };`). Omitting runtime
  fields in a literal requires trailing `..` (zero-initializes omitted fields).
- **String literals & `CLayout<T>` (`wiki/spec/language/constants.md`):**
  Quoted literals copy exact source bytes into fixed `[u8; N]` arrays
  (`let s: [u8; 13] = "Performative\0";`). Never hand-code ASCII byte arrays
  (`b[0]=80u8; ...`). For fixed-offset `public const` C-ABI string pools
  (`CLayout<T>`), pair exact-length `[u8; N]` fields with explicit `_pad: [u8; P]`
  fields so every entry is a 1-line compile-time literal assignment (no loops,
  no `terminates?`).
- **Recasts (`wiki/spec/layouts/recasts.md`):** Borrow existing storage under a
  representation-compatible type with zero copy when geometry, alignment,
  validity, and authority match:
  - Fixed array to slice: `block as @[T]` (required when a slice is expected).
  - Slice to fixed array: `@row[0..16] as @[u8; 16]` (range proves length 16).
  - Bit views: `let v: @f32 = @bits as @f32; let x: f32 = $v;`.
  - Exclusive casts (`@mutable x as @mutable T`) require bidirectional validity
    or deferred establishment (invariant window).
- **Control flow:** `transition` is always a completing (tail) statement; no
  `if` or `loop`. Factor inline branches followed by more work into nested
  `machine` helpers. Parenthesize binary expressions in arms: `true -> (a + b)`.
  Use `_ ->` for the false arm when dispatching on indexed fields.
- **Termination (`wiki/spec/language/termination.md`):**
  - **Termination is the default everywhere.** Acyclic straight-line machines
    terminate automatically — do not annotate straight-line helpers with
    `terminates?`.
  - Cyclic terminating machines prove descent with `terminates by`:
    `terminates by remaining -> |nat|::Nat::Descending`,
    `terminates by i -> |nat|::Nat::IncreasingTo(limit)`, or
    `terminates by (cur, lim) -> |nat|::Nat::BoundedDistance`.
  - Use `terminates?` only for unranked cycles or machines calling a
    `terminates?` callee.
  - `const` evaluation (`wiki/spec/language/constants.md`) requires `reaches none`
    and ordinary checked termination (no `terminates?` anywhere in the call
    closure).
- **Effects & arithmetic:** Calls to `blocks?` machines require `blocks?` at the
  call site. Plain `+`, `-`, `*`, `<<`, and narrowing `as` are proof obligations;
  guard bounds explicitly or use declared numeric policies (`u32 in |np|::Saturating`).
- **Builds & native bindings (`wiki/spec/build/foreign_bindings.md`):**
  - Bind program entry with `Build::bind(builder, windows_x86_64::ProgramEntry, |app|::main);`.
  - Bind native symbols with `Build::bind_native::<Trait::req>(builder, target, ForeignBinding::DllImport { import: DllImport::PeByName { library: "...", export: "..." } });`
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
