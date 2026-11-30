# Ground-Truth Audit: MARK II (`source-rust/`) vs. MARK III Skeleton

**Purpose:** Before locking any MARK III architecture decisions, audit every
stage of MARK II (`source-rust/`) against the actual codebase to see which
stages exist because of real Omega language rules vs. which exist because of
MARK II's internal Rust structure, and name every gap our initial 4-pass
skeleton missed.

**Sources audited:**
- [source-to-psi/pipeline/README.md](../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/README.md)
- [04_typed-trees-to-prepared-typed-trees/README.md](../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/04_typed-trees-to-prepared-typed-trees/README.md)
- [05_prepared-typed-trees-to-lowered-program/README.md](../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/05_prepared-typed-trees-to-lowered-program/README.md)
- [06_lowered-program-to-checked-program/README.md](../../../../source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/README.md)
- [psi-to-native/README.md](../../../../source-rust/subsystems/compiler/psi-to-native/README.md)
- [build/README.md](../../../../source-rust/subsystems/compiler/build/README.md)

## Part 1: `source-to-psi` (8 Stages in MARK II)

| MARK II Stage | Real Language Requirement It Serves | Verdict for MARK III |
| --- | --- | --- |
| **00 Lex + 01 Parse** | Fixed ASCII/UTF-8 lexing (no host locale); exact source spans for every clause (`reaches`, `suspends`, `blocks`, `crashes`, `requires`/`ensures`). | **Cleanly fits** Pass 1 (header scan) + Pass 2 (per-machine `ScratchAST[]`). |
| **02 Resolve** | Cross-file imports, package visibility, ambiguity checks (cases vs domains vs modules), collecting overload families before typing. | **Cleanly fits** Pass 1 (`ProgramArena`) + Pass 2 (local scan of nested-machine siblings). |
| **03 Typing** | Bidirectional typing: anonymous exact-rational arithmetic (`7 / 2 * 2`), numeric `match` joins, overload selection, generic inference, domain qualification casts. | **Must keep per-machine (Step 2b):** `NodeType[]` in `ScratchArena` over `ScratchAST[]` before emitting `FlatIR`. No whole-program `TypedTree` needed. |
| **04 Prepare** | **(1)** Evaluating `const` expressions & array lengths (`[u8; WIDTH]`, `Buffer<capacity()>`); **(2)** Monomorphizing closed generic machines, data, and providers (`relay::<u8>`); **(3)** Binding `build.omg` provider selections. | **REAL GAP IN INITIAL SKELETON.** Cannot freeze layouts before demanded `const`s run, and cannot lower generic calls without a specialization worklist. **Fix:** A flat **Worklist in `ProgramArena`** (demanded `const`s, Build selections, `(DeclId, TypeArgs[])` specializations) — still compiling 1 machine at a time in `ScratchArena`. |
| **05 Lower** | Lowers executable machines to explicit blocks/places/values/ops. **Also** routes self-referential mathematical data (`Nat`, `Seq<T>`, indexed families, quotients) to a separate **mathematical signature** (no runtime storage). | **REAL GAP IN INITIAL SKELETON.** Full MARK III (`omega1`) must split pure mathematical declarations (`proof_stratum`) away from runtime emission, and publish only compact **MachineSummaries** (`reaches`, `crashes`, write-frame) to `ProgramArena`. (Gen-0 Bootstrap Subset does not need mathematical data.) |
| **06 Check** | **(1)** Ownership, loans, initialization, payload access, cleanup; **(2)** Intervals, difference-bound zones, crash coverage, rankings; **(3)** **Callees-first private call summaries** (`result_summaries` + `entry_inputs`) & mutual-recursion SCCs; **(4)** **Proof kernel** (predicative sMLTT: `Id`, `W`, quotients, induction/rewriting for laws). | **TWO REAL GAPS IN INITIAL SKELETON:** **(a)** Machines cannot be checked in arbitrary order — private helpers need **callees-first (SCC) order** storing a compact `MachineSummary` in `ProgramArena`; **(b)** Full MARK III needs the **Proof Kernel** alongside Engines A & B in Pass 3. |
| **07 Publish** | Canonical `.psi` wire encoding + validation-subject closure (checking every declaration of subject packages, even unused ones, plus reached dependencies). | **Cleanly fits** Pass 4 + Pass 1 subject-root selection. |

## Part 2: `psi-to-native` (14 Stages / ~249,000 Lines in MARK II)

Measured in `psi-to-native/README.md` (lines 65–80): MARK II's native backend
spans **14 stages (`00`..`15`, ~249K lines of Rust)**.

**What was MARK II overhead (safe to drop in MARK III):**
- Dozens of in-memory SHA-256 plan digests & replay receipts between internal
  stages (MARK II itself has already been deleting these).
- 57 optional optimization catalog entries split across 7 phases.
- Separate object-file & image-assembly wrappers when direct `OutputBuffer` +
  `Fixup[]` + container header stamping does the job.

**What is real language/target work (MUST keep in MARK III Pass 4):**
1. **Callee & dispatch-table closure:** Every reachable body and every dynamic
   dispatch slot must be emitted and relocated.
2. **Whole-image stack-bound measurement (bare-metal / UEFI only):** Installed
   interrupt/exception handlers need measured frame sizes across the call
   closure (MARK II's Stage 09 two-phase sync point).
3. **Target ABI & container formats:** SysV (`linux_x86_64`), Win64
   (`windows_x86_64`), AAPCS64 (`linux_arm64`, `macos_arm64`, `windows_arm64`),
   and ELF64 / Mach-O / PE32+ writers.

## Summary: What Survives, What Must Be Added

- **What survives 100% intact:** The **2-Arena model** (`ProgramArena` +
  per-machine `ScratchArena` reset via `pos = 0`), **ZII**, **no caching**,
  **per-machine `FlatIR`**, and **one lowered-form checker** all survive this
  audit cleanly! None of MARK II's real requirements force whole-program ASTs
  in RAM.
- **Four real mechanisms that MUST be added to the MARK III architecture** (not
  skipped):
  1. **Demand Worklist in `ProgramArena`** — for `const`/array-extent
     evaluation, `build.omg` provider selection, and generic specialization
     `(DeclId, TypeArgs[])`.
  2. **Callees-First (SCC) Order + `MachineSummary[]` in `ProgramArena`** — for
     inferred private `reaches`, `crashes`, write-frames, and local call
     summaries.
  3. **Bidirectional Typing (`NodeType[]`) over `ScratchAST[]`** in Pass 2 —
     for anonymous rational landing, overloads, and generic inference.
  4. **Mathematical Stratum & Proof Kernel** in full MARK III (`omega1`) — for
     inductive/indexed data, quotients, and laws (not required in Gen-0's
     Bootstrap Subset, required in `omega1`).
