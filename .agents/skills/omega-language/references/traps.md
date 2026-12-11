# Omega Field-Tested Traps

Active, verified traps for the current compiler. Re-verify against `main`
before designing around any item.

## Source & Build

- **LF line endings only:** Windows CRLF (`\r\n`) — e.g. introduced by `git checkout`
  with `core.autocrlf=true` — fails lexing with `token is not valid in Omega syntax`.
  Keep all `.omg` files strictly LF (`\n`).
- **One `--build-dir` per build root:** Reusing `build/` across multiple build
  roots (e.g. `build.omg`, `build_tests.omg`) errors (`build directory ... is
  already the output of a different source root`). Always pass a distinct
  `--build-dir`.
- **Scope secondary build entries with `--build-input`:** Without explicit
  `--build-input` flags, local capture may pick up a sibling `build.omg`
  (causing `installed Build files are available only in Build scope` when
  compiling a separate build root). List required inputs explicitly.
- **Stale `.omega-occupant` lock:** Killing an in-progress `omega` build can
  leave `<build-dir>/.omega-occupant`; delete it before retrying.

## Proofs, Loops & Contracts

- **Avoid `rem == N - i` in loop `requires`:** The prover struggles to deduce
  `i < N` across `(i + 1, rem - 1)`. Instead guard the loop header with
  `transition rem > 0 && i < N` and put `requires i < N && rem > 0` on the body.
- **Const evaluation rejects `terminates?`:** A `public const` initializer
  must be `reaches none` and provably terminating (`Terminates`). Calling any
  `terminates?` helper (even a bounded recursive copy loop) fails build-time
  admission. Use direct literal/struct initialization or a proved
  `terminates by` witness.
- **Don't over-annotate straight-line machines with `terminates?`:** Acyclic
  machines terminate automatically. Adding `terminates?` unnecessarily poisons
  callers and blocks const-eval.
- **Exact casts and shifts:** Narrowing `as` and `<<` are proof obligations.
  Guard bounds explicitly (`val <= 4096u64` before `val as u32`, mask shift
  amounts) rather than weakening contracts.
- **Bool dispatch on indexed struct fields:** Use `_ ->` for the false arm of
  `transition arr[i].flag { true -> ..., _ -> ... }` so exhaustiveness passes.

## Ownership, Borrows & Slices

- **No overlapping slice borrows in one call:** Never pass both `s: @[u8]` and
  `@s[a..b]` to the same machine; pass indices `(a, b)` and slice inside.
- **Don't read `.length` alongside `@mutable` in the same argument list:**
  Bind `let n: u64 = dst.length;` before calling `f(@mutable dst[0], n)`.
- **Indexed `[copy]` struct subslices:** Copy `let e: Entry = arr[i];` to a
  local before slicing `@e.name[0..n]` to avoid lowered-form indexed-field
  subslice errors.
- **Tail-call borrows:** Never pass a borrow of a local variable across a tail
  `transition`. Keep the call non-tail, hoist the `mutable` to an outer frame,
  or pass `[copy]` values by value.
- **Fixed array to slice parameter:** A `@[T; N]` does not implicitly coerce to
  `@[T]`; pass `arr as @[T]` or `@arr[..]`.

## Native FFI, DLLs & Concurrency

- **Self-module lookup in renameable DLLs:** Local `const` arrays materialize
  on the stack, not in `.rdata`, so `GetModuleHandleExA(6, @local_const, &h)`
  fails. Capture a real `.text` address via `kernel32.dll!RtlCaptureStackBackTrace`
  (declare return type `u32` per Win64 32-bit return rules) and pass that RIP to
  `GetModuleHandleExA(6, rip, &h)`.
- **Native callbacks & boundary reachability:** Native bindings reached *only*
  through a `native callback` (e.g. `CreateThread`, window procs) may not be
  settled unless also reachable from the main entry path.
- **Avoid stray `AtomicU32` in unbounded `terminates?` loops:** Triggers
  synchronization-progress spin-wait analysis; use an explicit OS lock
  (`SRWLOCK`) unless writing a proved atomic protocol.
