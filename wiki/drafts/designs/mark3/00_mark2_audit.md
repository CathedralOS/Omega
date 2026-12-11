# Ground-Truth Audit: MARK II (`source-rust/`) vs. MARK III Skeleton

**Purpose:** Audit every MARK II stage (`source-rust/`) against the codebase
before locking MARK III decisions. Separate stages required by the Omega
language from stages caused by MARK II's Rust layout, and list every gap in our
initial 4-pass skeleton.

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
| **00 Lex + 01 Parse** | Fixed ASCII/UTF-8 lexing (no host locale); exact source spans for every clause (`reaches`, `suspends`, `blocks`, `crashes`, `requires`/`ensures`). | **Fits** Pass 1 (header scan) + Pass 2 (per-machine `ScratchAST[]`). |
| **02 Resolve** | Cross-file imports, package visibility, ambiguity checks (cases vs domains vs modules), and overload families before typing. | **Fits** Pass 1 (`ProgramArena`) + Pass 2 (local scan of nested-machine siblings). |
| **03 Typing** | Bidirectional typing: exact-rational anonymous arithmetic (`7 / 2 * 2`), numeric `match` joins, overload selection, generic inference, domain casts. | **Keep per-machine (Step 2b):** store `NodeType[]` in `ScratchArena` over `ScratchAST[]` before emitting `FlatIR`. No whole-program `TypedTree` needed. |
| **04 Prepare** | **(1)** Evaluating `const` expressions and array lengths (`[u8; WIDTH]`, `Buffer<capacity()>`); **(2)** Monomorphizing closed generic machines, data, and providers (`relay::<u8>`); **(3)** Binding `build.omg` provider selections. | **REAL GAP IN INITIAL SKELETON.** Pass 1 cannot freeze layouts before demanded `const`s run, and Pass 2 cannot lower generic calls without a specialization worklist. **Fix:** add a flat **Worklist in `ProgramArena`** for demanded `const`s, Build selections, and `(DeclId, TypeArgs[])` specializations, still compiling one machine at a time in `ScratchArena`. |
| **05 Lower** | Lowers executable machines to explicit blocks, places, values, and ops. Also routes self-referential math data (`Nat`, `Seq<Element>`, indexed families, quotients) to a separate **mathematical signature** with no runtime storage. | **REAL GAP IN INITIAL SKELETON.** Full MARK III (`omega1`) must split pure math declarations (`proof_stratum`) away from runtime emission, and publish compact **MachineSummaries** (`reaches`, `crashes`, write-frame) to `ProgramArena`. Gen-0's Bootstrap Subset needs no math data. |
| **06 Check** | **(1)** Ownership, loans, initialization, payload access, cleanup; **(2)** Intervals, difference-bound zones, crash coverage, rankings; **(3)** **Callees-first private call summaries** (`result_summaries` + `entry_inputs`) and mutual-recursion SCCs; **(4)** **Proof kernel** (predicative sMLTT: `Id`, `W`, quotients, induction/rewriting for laws). | **TWO REAL GAPS IN INITIAL SKELETON:** **(a)** Pass 3 cannot check machines in arbitrary order — private helpers need **callees-first (SCC) order** storing a compact `MachineSummary` in `ProgramArena`; **(b)** Full MARK III needs the **Proof Kernel** beside Engines A and B in Pass 3. |
| **07 Publish** | Canonical `.psi` wire encoding and validation-subject closure (checking every declaration of subject packages, even unused ones, plus reached dependencies). | **Fits** Pass 4 + Pass 1 subject-root selection. |

## Part 2: `psi-to-native` (14 Stages / ~249,000 Lines in MARK II)

Measured in `psi-to-native/README.md` (lines 65–80): MARK II's native backend
spans **14 stages (`00`..`15`, ~249K lines of Rust)**.

**MARK II overhead we can drop in MARK III:**
- Dozens of in-memory SHA-256 plan digests and replay receipts between internal
  stages (MARK II is already deleting these).
- 57 optional optimization passes split across 7 phases.
- Separate object-file and image-assembly wrappers where direct `OutputBuffer` +
  `Fixup[]` + container header stamping suffice.

**Real language and target work MARK III Pass 4 must keep:**
1. **Callee and dispatch-table closure:** emit and relocate every reachable body
   and every dynamic-dispatch slot.
2. **Whole-image stack-bound measurement (bare-metal / UEFI only):** installed
   interrupt and exception handlers need measured frame sizes across the call
   closure (MARK II's Stage 09 two-phase sync point).
3. **Target ABI and container formats:** SysV (`linux_x86_64`), Win64
   (`windows_x86_64`), AAPCS64 (`linux_arm64`, `macos_arm64`, `windows_arm64`),
   and ELF64 / Mach-O / PE32+ writers.

## Summary: What Survives, What Must Be Added

- **What survives intact:** the **2-Arena model** (`ProgramArena` plus
  per-machine `ScratchArena` reset via `pos = 0`), **ZII**, **no caching**,
  **per-machine `FlatIR`**, and **one lowered-form checker**. None of MARK II's
  real requirements force whole-program ASTs into RAM.
- **Four real mechanisms to add to MARK III:**
  1. **Demand Worklist in `ProgramArena`** for `const` and array-extent
     evaluation, `build.omg` provider selection, and generic specialization
     `(DeclId, TypeArgs[])`.
  2. **Callees-First (SCC) Order + `MachineSummary[]` in `ProgramArena`** for
     inferred private `reaches`, `crashes`, write-frames, and local call
     summaries.
  3. **Bidirectional Typing (`NodeType[]`) over `ScratchAST[]`** in Pass 2 for
     anonymous rational landing, overloads, and generic inference.
  4. **Mathematical Stratum & Proof Kernel** in full MARK III (`omega1`) for
     inductive/indexed data, quotients, and laws (omitted from Gen-0's Bootstrap
     Subset, required in `omega1`).
