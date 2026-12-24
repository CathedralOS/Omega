# Compiler Pipeline Architecture and 1:1 Porting Plan

This plan defines the shared pipeline structure for both the Rust compiler in
[source-rust/](../../../source-rust/README.md) and the Omega-written product
compiler in [source/](../../../source/README.md). Both compilers keep one
architecture with numbered `NN_x-to-y` and `NN_x-to-x` stages, allocate only
two frontend representations (`Ast` and `TerminalPsi`), pass prior
tables forward by zero-copy ownership move with additive side-tables, and
transfer measured silicon-native architecture directly between `source/` and
`source-rust/` (including structural data-layout rewrites that preserve stage
boundaries, soundness verdicts, and sample gates).

Historically, separating the frontend into three cloned AST crates (`syntax-trees`,
`symbol-resolved-trees`, and `typed-trees`, totaling ~133k lines of Rust)
duplicated node enums, copy-walkers, and cross-tree ID maps, while a greenfield
monolith rewrite loses 1:1 differential verification against `source-rust/`.
Both `source-rust/` (whose `symbol-resolved-trees`, `typed-trees`, and
`prepared-source` crates now hold additive side-tables keyed by dense `u32`
syntax handles) and `source/` use additive zero-copy side-tables inside strict
`NN_x-to-y` / `NN_x-to-x` stages: they keep narrow, auditable stage contracts
for humans and coding agents while eliminating redundant tree allocations and
inter-stage marshalling overhead.

> [!IMPORTANT]
> **Core Rule:** Arena lookups into immutable prior tables; new stages are
> **disjoint, additive, and referential** instead of re-representing the tree.

---

## 1. Naming and Sub-Stage Discipline

The pipeline uses a **uniform two-level directory layout** across both
`source-to-psi/pipeline/` and `psi-to-code/pipeline/`:

- **Outer folders (`NN_<phase>/`):** Short numbered grouping buckets
  (`00_ingest/`, `01_analyze/`, `02_lower/`, `03_check/` in the frontend;
  `00_admit/`, `01_select/`, `02_allocate/`, `03_emit/` in the backend). Every
  phase — even a single-stage phase — contains its stage package(s) as inner
  sub-folders so every executable stage package sits at uniform depth
  (`pipeline/<NN_phase>/<NN_x-to-y>/`) with zero duplicate `x-to-y/x-to-y`
  folder stutter.
- **Inner stage folders (`NN_x-to-y/` or `NN_x-to-x/`):** Every actual stage
  package keeps the repository's number-prefixed `x-to-y` or `x-to-x` naming
  convention:
  - **`NN_x-to-y` (required representation or table-addition stage):** Takes
    `x` by ownership (zero-copy move for additive frontend tables) and produces
    `y`.
  - **`NN_x-to-x` (optional, decoupled optimization stage):** Takes and returns
    the exact same canonical IR type. Disabling it (`--no-opt`) must produce
    identical observable program semantics.

The Omega port keeps the phase, stage number and directory name of every
Rust stage. The boundary checker reads both layouts from the same stage
list in `tools/xtask/boundary/linear_pipeline.omg`. An optional pass
inside a stage keeps its own bypass without adding a stage number.


---

## 2. Frontend Pipeline (`source-to-psi`)

Only **two** frontend representations are allocated:

1. **`Ast`** — headers, signatures, and body byte spans live whole-program in
   `ProgramArena`; each machine body's `BodyAst` streams through a reused
   per-machine `ScratchArena` (retained across machines only when cross-body
   comptime evaluation or generic specialization demands it; see §5.7), indexed
   by dense integer handles (`FileId`, `DeclId`, `ExprId`, `StmtId`,
   `TypeSyntaxId`).
2. **`TerminalPsi`** — flat, canonical lowered IR consumed by the lowered-form
   checker, interpreter, and native backend.

```text
source-to-psi/pipeline/
  00_ingest/                                              # Per-file streaming funnel -> single join
    00_source-files-to-tokens/                            # Pull-stream lexer on per-file scratch (no Vec<Token>)
    01_tokens-to-syntax-trees/                            # Per-file flat frozen Ast + top-level export headers
    02_syntax-trees-to-symbol-resolved-trees/             # Funnel neck: move Ast + sparse symbols
  01_analyze/                                             # Additive semantic analysis tables (zero AST copy)
    03_symbol-resolved-trees-to-typed-trees/              # Move Ast, symbols + TypePool + dense expr_types + coercions
    04_typed-trees-to-prepared-typed-trees/               # Move Ast, symbols, types + consts + specs + per-spec slices + bindings
  02_lower/                                               # Translation cliff -> TerminalPsi (drops frontend tables)
    05_prepared-typed-trees-to-lowered-program/           # Lower to canonical Terminal Psi and free Ast/symbols/types/consts/specs
  03_check/                                               # Check, optional X-to-X psi_opt, and .psi wire seal
    06_lowered-program-to-checked-program/                # Sole user-facing soundness verdict (invariant to --no-opt)
    07_checked-program-to-psi/                            # Optional psi_opt, recheck, provider closure and canonical .psi wire seal
```

```mermaid
flowchart TD
    SRC["SourceFiles (FileId -> bytes)"]

    subgraph P00["00_ingest (Per-File Streaming Funnel)"]
        S00_00["00_source-files-to-tokens<br/>(pull-stream lexer on per-file scratch)"]
        S00_01["01_tokens-to-syntax-trees<br/>(per-file flat frozen Ast + export headers)"]
        S00_02["02_syntax-trees-to-symbol-resolved-trees<br/>(funnel join: move Ast + sparse symbols)"]
        S00_00 --> S00_01 --> S00_02
    end

    subgraph P01["01_analyze (Additive Tables)"]
        S01_03["03_symbol-resolved-trees-to-typed-trees<br/>(move Ast, symbols + TypePool + dense expr_types + coercions)"]
        S01_04["04_typed-trees-to-prepared-typed-trees<br/>(move Ast, symbols, types + consts + specs + per-spec slices + bindings)"]
        S01_03 --> S01_04
    end

    subgraph P02["02_lower (Translation Cliff)"]
        S02_05["05_prepared-typed-trees-to-lowered-program<br/>(TerminalPsi; drop Ast, symbols, types, consts, specs)"]
    end

    subgraph P03["03_check"]
        S03_06["06_lowered-program-to-checked-program<br/>(sole user-facing soundness verdict; invariant to --no-opt)"]
        S03_07["07_checked-program-to-psi<br/>(optional psi_opt with recheck, then provider closure and publication)"]
        S03_06 --> S03_07
    end

    SRC --> S00_00
    S00_02 --> S01_03
    S01_04 --> S02_05 --> S03_06
```

### Frontend Stage Contracts

| Phase / Stage | Kind | Ownership In | New Data Added | Dropped Here | Debug Dump |
| --- | --- | --- | --- | --- | --- |
| `00_ingest/00_source-files-to-tokens` | Required (`A -> B`, pull-stream) | `SourceFile` bytes | Streaming token iterator + tiny lookahead scratch | Per-file scratch after parse | — |
| `00_ingest/01_tokens-to-syntax-trees` | Required (`A -> B`, per-file) | Token stream | Fixed-size flat frozen `Ast` arenas (`exprs`, `stmts`, `decls`, flat `extra: Vec<u32>`, interned `StringPool`), cold byte-offset `spans`, + top-level export headers | Token stream | `--dump-ast` |
| `00_ingest/02_syntax-trees-to-symbol-resolved-trees` | Required (`A -> B`, funnel neck) | `ParsedProgram` *(zero-copy move)* | `symbols` (`decls`, dense `u32` sentinel `expr_syms` with `0 = NONE`, flat `type_syms`) | Scope stacks, import maps | `--dump-symbols` |
| `01_analyze/03_symbol-resolved-trees-to-typed-trees` | Required (`A -> B`) | `ResolvedProgram` *(zero-copy move)* | `type_pool`, dense `expr_types` (monomorphic bodies), flat sparse `coercions` | Inference scratch, unification tables | `--dump-types` |
| `01_analyze/04_typed-trees-to-prepared-typed-trees` | Required (`A -> B`) | `TypedProgram` *(zero-copy move)* | `consts`, `specs` (`(DeclId, TypeArgs)`), per-specialization dense slices `(SpecId, local_expr_idx)` for specialized types/symbols/coercions/consts, `provider_bindings` | Specialization scratch | `--dump-specs` |
| `02_lower/05_prepared-typed-trees-to-lowered-program` | Required (`A -> B`, translation cliff) | `PreparedProgram` *(read-only)* | `LoweredPsi` (canonical Terminal Psi: flat blocks, explicit affine cleanup, crash routes, ranking edges) | **`Ast`, `symbols`, `types`, `consts`, `specs`** | `--dump-psi` |
| `03_check/06_lowered-program-to-checked-program` | Required (`A -> B`) | `LoweredPsi` | `CheckedPsi` (sole soundness verdict, proof records, summaries) | Checker scratch state | `--dump-checked` |
| `03_check/07_checked-program-to-psi` | Required (`A -> B`) | `CheckedPsi` | Optional `psi_opt` with internal recheck, provider-demand closure and canonical `PublishedPsi` wire bytes | — | `--dump-psi-opt` / `--no-opt` / `--dump-published` |

### Key Frontend Invariants

1. **Generic specialization indexing:** Because frozen `Ast` allocates one set
   of `ExprId`s per generic machine body, `01_analyze/03` stores dense
   `ExprId`-indexed types for monomorphic bodies while `01_analyze/04` stores
   per-specialization dense slices keyed by `(SpecId, local_expr_idx)` for
   specialized types, resolved trait methods, coercions, and constants. Frozen
   `Ast` is never cloned per specialization.
2. **`Check` precedes `psi_opt`:** `03_check/06_lowered-program-to-checked-program`
   always runs before `03_check/07_checked-program-to-psi` so `--no-opt`
   never changes whether a user program compiles or which diagnostic it reports.
   After `03_check/07` transforms `CheckedPsi`, re-running `03_check/06`'s
   checker proves the optimization preserved soundness; a post-optimization
   refusal is an internal compiler error, never a user error.
3. **Why `Ast` clones go away:** Current `source-rust/` maintains ~133k lines
   across `syntax-trees` (9.8k), `symbol-resolved-trees` (23.1k), and
   `typed-trees` (100.0k). Additive side-tables keep the exact same semantic
   facts while removing duplicate tree enums, copy-walkers, and ID remapping.

---

## 3. Backend Pipeline (`psi-to-code`)

The backend uses the exact same uniform two-level layout (`00_admit`,
`01_select`, `02_allocate`, `03_emit` with inner `NN_x-to-y` / `NN_x-to-x`
stage packages), collapsing ceremonial intermediate DTO hops in `source-rust/`'s
14-stage native pipeline while preserving the external contract (`PublishedPsi`
in, verified native image out), the independent ABI/correspondence validators
(`TargetOperationCorrespondence`, `FixedFrameCorrespondence`), and bare-metal
whole-call-closure interrupt stack measurement (`X86StaticInterruptScope`):

```text
psi-to-code/pipeline/
  00_admit/                                               # Provider admission, target ABI/calling plan, layout binding
    00_admitted-native-inputs-to-abstract-operations/     # Admit & target-bind
  01_select/                                              # Instruction selection + optional target opt
    01_abstract-operations-to-selected-instructions/      # Target lowering & selection (TargetOperationCorrespondence seam)
    02_selected-instructions-to-selected-instructions/    # Optional X-to-X target opt (--no-opt)
  02_allocate/                                            # Regalloc, framing, stack closure + optional machine opt
    03_selected-instructions-to-bound-framed-machine/     # Register allocation, framing, stack closure and optional machine optimization
  03_emit/                                                # Encoding, layout/linking, ELF/Mach-O/PE, unwind/debug, verification
    04_bound-framed-machine-to-image/                     # Emit & verify native image
```

```mermaid
flowchart TD
    IN["PublishedPsi + target providers"]

    subgraph B00["00_admit"]
        B00_00["00_admitted-native-inputs-to-abstract-operations<br/>(provider admission, target ABI/calling plan, layout binding)"]
    end

    subgraph B01["01_select"]
        B01_01["01_abstract-operations-to-selected-instructions<br/>(instruction selection; TargetOperationCorrespondence seam)"]
        B01_02["02_selected-instructions-to-selected-instructions<br/>(optional X-to-X target opt; bypassable via --no-opt)"]
        B01_01 -->|"default"| B01_02
    end

    subgraph B02["02_allocate"]
        B02_03["03_selected-instructions-to-bound-framed-machine<br/>(allocation, framing, stack closure, optional machine optimization)"]
    end

    subgraph B03["03_emit"]
        B03_04["04_bound-framed-machine-to-image<br/>(encoding, layout/linking, ELF/Mach-O/PE, unwind/debug, object verification)"]
    end

    OUT["Verified Native Image"]

    IN --> B00_00 --> B01_01
    B01_02 --> B02_03
    B01_01 -->|"--no-opt"| B02_03
    B02_03 --> B03_04
    B03_04 --> OUT
```

| Phase / Stage | Kind | Responsibility |
| --- | --- | --- |
| `00_admit/00_admitted-native-inputs-to-abstract-operations` | Required (`A -> B`) | Provider admission, target ABI/calling plan, layout binding |
| `01_select/01_abstract-operations-to-selected-instructions` | Required (`A -> B`) | Target lowering and instruction selection; preserves `TargetOperationCorrespondence` validator seam |
| `01_select/02_selected-instructions-to-selected-instructions` | **Optional (`X -> X`)** | Target-level rewrites (`--no-opt` bypasses with identical semantics) |
| `02_allocate/03_selected-instructions-to-bound-framed-machine` | Required (`A -> B`) | Register allocation, stack framing, and bare-metal/UEFI whole-call-closure handler stack measurement; optional machine optimization preserves the `FixedFrameCorrespondence` validator seam |
| `03_emit/04_bound-framed-machine-to-image` | Required (`A -> B`) | Instruction encoding, placement, ELF/Mach-O/PE image emission, unwind/debug metadata, and published-object verification |

## 4. The `X -> X` Optimization Stage Contract

An optional optimization pass must meet these conditions.

1. Input and output are the **exact same canonical IR type** (`CheckedPsi`,
   `TargetOperations`, or `MachineProgram`).
2. Bypassing it with `--no-opt` yields **identical observable behavior** (same
   verdict, same diagnostics, same output and exit code — only slower or
   larger).
3. Required semantic transforms (monomorphization, constant evaluation,
   affine cleanup lowering, frame binding) never live behind an `--no-opt`
   toggle; they belong in their owning `NN_x-to-y` stage.

Instruction optimization owns stage `01_select/02`. Psi optimization runs
inside `03_check/07` before publication, and post-allocation optimization
runs inside `02_allocate/03` before emission. Disabling either pass leaves
its enclosing stage in place.


---

## 5. Silicon-Native Target Architecture and Data-Layout Invariants

Both `source/` and `source-rust/` target the same **CPU-only, single-core-first
silicon-native architecture** (`RAYON_NUM_THREADS=1 OMEGA_WORKERS=1`) inside the
strict `NN_x-to-y` / `NN_x-to-x` stage boundaries — zero fact dropout, zero
checker weakening, zero monolith shortcuts, and never masking heap-graph churn
with thread pools.

Every stage operates over the same ten data-layout primitives, converging
end-to-end on L2-tiled per-unit streaming, hardware SIMD structural filtering,
canonical `PropId(u32)` Fact DAG checking, zero-copy `mmap` flat binary slabs,
and `O(1)` incremental modular Proof DAG reuse:

### The 10 Green-Lit Silicon-Native Data Structures

Lock these ten data structures across both `source-rust/` and `source/`:

1. **Dense `u32` handle-indexed flat SoA tables** — contiguous arrays indexed by `u32` IDs; ban `HashMap`/`BTreeMap`/`HashSet` and pointer-chasing graphs on hot paths.
2. **Disjoint additive zero-copy side-tables** over frozen `Ast` and `TerminalPsi` — never clone trees across stages.
3. **Flat CSR slices (`offsets[] + items[]`)** — pack variable-length edges, operands, children, and spans contiguously with zero per-node `Vec`s.
4. **L2-tiled `offset = 0` bump scratch arenas** — size per-machine / per-function scratch to the local machine domain (`inst_slot - machine_inst_start`), never whole-program `MAX_LOWERED_INSTS`; reset via `offset = 0` with `0` steady-state page faults and `0` stack `zero_value`.
5. **Fixed L1d open-addressing linear-probe tables** (`<= 50%` load) or tightly packed sorted key arrays for hot symbol/interner/constraint lookups.
6. **Hot/cold column splitting & `<= 64 B` inline cache-line packing** — keep cold spans (`(start_byte: u32, byte_length: u32)`), diagnostics, and rare metadata out of hot loops; pack hot instruction/legality rows into `16–64 B` `Copy` POD slabs.
7. **`O(1)` `u32` epoch-stamped generation arrays (ban gratuitous bitsets)** — per-node visited/active/membership flags use `u32` epoch arrays (`mark[id] == epoch`, `epoch += 1` instant reset) or compact `u8`/`u16` tables, **not** bitsets. Bitsets add shift/mask/RMW instructions per access plus `memset(0)` clears; reserve bitmasks strictly for hardware SIMD structural masks (`vpmovmskb`/`tzcnt`/`blsr`), narrow register masks, or rare bulk bitwise `AND`/`OR` over thousands of dense flags.
8. **Hardware SIMD structural bitmasks & homogeneous kind buckets** — in-register trivia masking (`starts & !(ws | comments)` → `tzcnt`/`blsr`) across `00 -> 01`, plus `op_kind: [u8]` SoA columns for branchless sparse-pass filtering.
9. **Canonical interned `PropId(u32)` Fact DAG & flat dominator trail** — intern propositions into a flat deduplicated `u32`-ID arena (`O(1)` ID equality instead of cloning heap `Proposition` trees) with an append-only dominator trail rewound by `trail_len` on block exit.
10. **Zero-copy `mmap` flat binary slabs & modular Proof DAG** — naturally aligned pointer-free slabs (`(PackageId: u32, LocalId: u32)` + `u64` byte offsets) so on-disk and in-memory layouts are byte-for-byte identical.

### Operational Data-Layout Invariants

Self-hosting `source/` is ~33 MB across ~1,846 `.omg` files (~18 KB/file average).
At that scale, a single file's or machine's working set fits in L1/L2 cache **if**
the layout stays compact:

1. **Cold byte-offset spans only:** Store spans as `(start_byte: u32, byte_length: u32)`
   in a separate cold parallel array (`expr_spans`, `stmt_spans`), never inline
   inside `Ast` nodes. Compute `(line, column)` only when formatting a diagnostic
   at the outermost I/O edge. Happy-path analysis and lowering never touch
   spans; keeping them inline wastes 30–50% of L1/L2 cache lines.
2. **Fixed-size `Ast` nodes + flat `extra: Vec<u32>` child pool + interned
   `StringPool`:** Ban heap containers (`Vec`, `String`, `Box`) inside `Ast`
   nodes. Keep nodes fixed-size (~16–24 bytes), pack variable-length child lists
   (call arguments, match arms, record fields) contiguously into one flat
   `extra: Vec<u32>` slice (`start_offset, element_count`), and intern identifiers into a flat
   byte buffer returning `StrId = u32`.
3. **Dense `u32` sentinel arrays over `HashMap`/`BTreeMap`:** For tables more
   than ~10% populated (`expr_syms`, `expr_types`), use a dense 4-byte
   `Vec<u32>` with `0 = NONE` rather than a hash or tree map (a 20%-populated
   `HashMap<u32, u32>` uses more RAM and causes random cache misses). For truly
   sparse tables (<10% populated, such as `coercions` or `consts`), use a flat
   sorted `(ExprId, Value)` slice or flat open-addressed table — never `BTreeMap`.
4. **Thread-local ingest arenas (no shared locks):** During parallel per-file
   `00_ingest/00..01`, each worker writes into its own thread-local `Ast` chunk
   and local string table, merging and deduplicating once at the `00_ingest/02`
   funnel neck. Never contend on a shared `Mutex<StringPool>` or `Mutex<Ast>`.
5. **Pre-size from `file.len()` + reset-and-reuse scratch arenas:** Pre-size
   per-file `Ast` arenas from `source_bytes.len()` to eliminate `Vec` realloc
   copies and soft page faults. In `02_lower`, `03_check`, `01_select`, and
   `02_allocate`, reset and reuse one scratch arena per machine/function (clear
   length to 0, keep capacity hot in L1/L2) instead of allocating fresh scratch
   per function.
6. **Instrument work-trigger currencies early (`--stats`):** Wire `--stats`
   alongside `--dump-*` and `--no-opt` in Step 2 (not after porting completes)
   to report per-stage time, source throughput (MB/s), bytes allocated, peak
   live bytes, `Ast` node count, `SpecId` count, `TerminalPsi` op count, and
   minor page faults (`ru_minflt`). Regressions such as $O(N^2)$
   monomorphization fanout or hidden allocations surface on the exact PR that
   introduces them.
7. **Preserve per-machine streaming (do not regress to whole-program body
   retention):** Today `source/` allocates **zero** whole-program body AST —
   `index.omg` keeps only declarations, signatures, and body byte spans in
   `ProgramArena`, while `driver.omg` processes one machine body at a time
   through a reused `TokenStream` and `TerminalMachine`. Because Omega requires explicit
   machine signatures, preserve that L2-resident (~100 KB) working set: keep
   `ProgramArena` whole-program for headers/symbols/signatures, and run body
   `parse -> resolve -> type -> prepare -> lower` inside a reset-and-reused
   per-machine `ScratchArena` (`BodyAst` + additive tables), retaining a body's
   `Ast` across machines only when cross-body comptime evaluation or generic
   specialization demands it.
8. **Fast path + growable spill (zero hard caps):** Treat Mark 3's fixed
   constants (`MAX_DECLS`, `MAX_BLOCKS`, `MAX_PLACES`, `MAX_LOANS`,
   `MAX_VARIANTS`, 16-limb `BigInt`) strictly as $O(1)$ inline fast paths,
   never as hard compile-time rejections. Inline `u64` loan, tag, and
   initialization bitmasks spill to a growable `Vec<u64>` (or caller-owned
   slice) above 64 entries; 16-limb 1024-bit `[copy]` `BigInt`/`BigRational`
   values spill to heap storage above 1024 bits; dynamic CFG pools and
   open-addressed FNV-1a tables grow automatically above 70% load.
9. **Hot/cold tiered `ScratchArena` and `O(dirty)` resets:** Pack hot
   inner-loop state (`Zone` 2 KiB, `PlaceState`, `u64` masks, `TokenCursor`)
   into the front `<16 KB` of `ScratchArena` so it stays L1d-resident. Keep
   the active machine body (`BodyAst`, dense `u32` side-tables, and
   `LoweredPsi`, typically ~64–256 KB) in private L2. Push cold parallel arrays
   (spans, diagnostics, `DeadlockGraph` gated by `has_sync_ops`, and
   `MathKernelState` kept at 0 B in `CfgStates`) out of hot cache lines.
   Between machines, clear only touched slots (`dirty_buckets`, `m17_dirty`,
   `dirty_end`, `pos = 0`) instead of zeroing full capacities.
10. **1 trillion LOC scaling axes:** Scale beyond single-package self-hosting
    without whole-program memory or $O(N^2)$ rescans along four axes:
    - **Modular `.psi` Section 6 interface summaries:** Emit naturally aligned
      64-byte `MachineSummary` records carrying `abi_hash` and `content_sha256`
      for zero-copy `mmap` loading under [stage_trust.md](stage_trust.md)
      admission checks, compiling downstream packages in $O(|P|)$ without
      re-lexing or re-checking upstream bodies.
    - **Per-machine body streaming:** Hold only declarations, headers, and body
      byte spans in `ProgramArena` while streaming each body through a reused
      L2-resident `ScratchArena`.
    - **Bounded sliding I/O windows:** Bound source reads to `ProjectPool`'s
      224 KiB window and object emission to `stream_code`/`stream_elf`'s 64 KiB
      positional relocation patching window, paired with the zero-page SHA-256
      Mach-O fast path, `dirty`-gated unwind/line tables, and an $O(N)$
      `LineCursor`.
    - **Scoped handle widths:** Use `u32` local IDs per machine or package to
      halve memory bandwidth, and `(PackageId: u32, LocalId: u32)` pairs plus
      `u64` byte offsets globally so nothing wraps at 4 GiB.

---

## 6. 1:1 Porting and Measured Backport Policy

Both compilers (`source-rust/` and `source/`) converge onto this single
architecture rather than evolving as separate designs:

1. **Finish release gates first:** Completing the six release gates in
   [rust_compiler_completion.md](../reference/rust_compiler_completion.md) on
   `source-rust/` remains the primary shipping gate. Do not pause release-gate
   fixes for speculative rewrites.
2. **Port stage-by-stage 1:1 into `source/`:** Replace single-file monoliths
   in `source/subsystems/compiler/` (`index.omg`, `lower.omg`, `check.omg`,
   `emit.omg`) with real `check-boundary`-enforced `NN_x-to-y` / `NN_x-to-x`
   stage packages matching the contracts above, keeping `source-rust/` as the
   automated differential oracle (`LoweredPsi`, `PublishedPsi`, and native/Psi
   execution agreement) and keeping self-hosting green on every PR.
3. **Ideas from MARK III fit inside this pipeline:** The notes under
   [mark3/](mark3/README.md) remain an idea and design reference. Any idea
   adopted from `mark3/` must fit inside the `NN_x-to-y` / `NN_x-to-x` stage
   boundaries above rather than collapsing stages or weakening soundness:

   | Kept Mark 3 win (inside `NN_x-to-y` / `NN_x-to-x` stages) | Retired Mark 3 shortcut (forbidden) |
   | --- | --- |
   | Flat arenas, fixed-size `Ast` nodes, dense `u32` side-tables, and zero-copy moves across `00_ingest`..`02_lower` | **1.** Fusing frontend Stages 01–05 into monolithic `lower.omg` |
   | Streaming emission (`stream_code`/`stream_elf` 64 KiB relocation patching), zero-page Mach-O SHA-256, `dirty`-gated unwind/line tables, and caller-owned `RegAllocPlan` across `01_select`..`03_emit` | **2.** Fusing backend Stages 01–03 into monolithic `emit.omg` |
   | L1d/L2 hot-cold `ScratchArena` layout, `u64` inline bitmasks, `O(dirty)` resets (`dirty_buckets`, `m17_dirty`, `dirty_end`), `has_sync_ops`-gated `DeadlockGraph`, and 0 B `MathKernelState` in `CfgStates` | **3.** Inferring body-derived `ret_lo`/`ret_hi` and call-site bounds on private helpers instead of checking written contracts ([check_on_lowered_form.md](check_on_lowered_form.md)) |
   | Modular `.psi` Section 6 (`MachineSummary` 64 B `mmap` with `abi_hash` + `content_sha256`), `ProjectPool` 224 KiB source window, and $O(N)$ `LineCursor` | **4.** Re-parsing raw source spans downstream instead of trusting predecessor stage outputs ([stage_trust.md](stage_trust.md)) |
   | Inline fast paths (`u64` masks, 16-limb `BigInt`/`BigRational`, open-addressed FNV-1a tables, dynamic CFG pools) paired with automatic growable spill | **5.** Fixed hard compile-time caps (`MAX_DECLS`, `MAX_BLOCKS`, `MAX_PLACES`, `MAX_LOANS`, `MAX_VARIANTS`) without growable spill |
   | Per-machine body streaming (`ProgramArena` headers + reused `ScratchArena`) and scoped `(PackageId: u32, LocalId: u32)` / `u64` byte offsets | **6.** Checking only instantiated generic call sites instead of universal generic declaration checking |
4. **Direct architectural transfer between `source/` and `source-rust/`:**
   Transfer proven silicon-native data-layout and architectural wins directly
   between `source/` and `source-rust/` — including structural slab/arena/Fact-DAG
   rewrites — whenever measured on 1 core (`RAYON_NUM_THREADS=1 OMEGA_WORKERS=1`)
   with exact bit-exact parity, `sample-gate --canary`, and all stage boundaries
   and soundness verdicts preserved. Avoid low-ROI micro-shaves on legacy heap
   graphs when replacing the underlying representation removes the work
   structurally.

---

## 7. Execution Sequence

1. **Lock shared handles and stage boundaries:** Define the canonical dense
   handle types (`FileId`, `DeclId`, `ExprId`, `StmtId`, `TypeSyntaxId`,
   `SymbolId`, `TypeId`, `SpecId`) in `source/subsystems/compiler/foundation/`
   and enforce the `NN_x-to-y` / `NN_x-to-x` stage DAG in
   `./target/release/xtask check-boundary`.
2. **Pin the differential oracle and `--stats`:** Align `LoweredPsi`,
   `PublishedPsi`, `--dump-*`, `--no-opt`, and `--stats` (per-stage time, MB/s,
   allocated/peak bytes, node/spec/op counts, minor page faults) so every
   frontend and backend stage in `source/` can be verified for both correctness
   and data-layout health against `source-rust/`.
3. **Migrate frontend stages (`00`..`03` and their sub-stages) incrementally:**
   Split existing `source/subsystems/compiler/source-to-psi/` files
   (`index.omg`, `mono.omg`, `lower.omg`, `check.omg`, `psi_opt.omg`) into the
   four nested numbered stage packages above while keeping self-hosting green on
   every PR.
4. **Migrate backend stages (`00`..`03` and their sub-stages) and backport
   winners:** Bring `source/subsystems/compiler/psi-to-code/` to full
   six-target parity under the four numbered backend stages (with nested
   `x-to-x` optimization sub-stages), benchmark against `source-rust/`, and
   transfer measured silicon-native wins directly across both trees.

---

## 8. Code-Mapped Baseline (`source/subsystems/compiler/`, ~100.2k LOC)

Audit of the existing Omega-written compiler shows most of the flat data-layout
foundation is already built (`lexer.omg` 1.9k, `program.omg` 4.4k,
`arena_slab.omg` 0.9k, `psi/psi.omg` 2.9k, `psi_opt.omg` 1.6k, `regalloc.omg`
1.9k, plus container emitters and verifiers). The migration work concentrates on
splitting **four monolith files** and closing the remaining code gaps:

### Monolith Split Targets

| Existing file | LOC | Target stage packages |
| --- | ---: | --- |
| `source-to-psi/lower.omg` | 18,895 | Split fused body parse / lookup / typing / lowering into `00_ingest/01..02`, `01_analyze/03..04`, and `02_lower/05` over per-machine `BodyAst` + additive tables |
| `source-to-psi/check.omg` | 16,636 | `03_check/06_lowered-program-to-checked-program` (alongside `bounded_proof.omg`, `private_progress.omg`, `math-kernel/`) |
| `source-to-psi/index.omg` | 10,614 | `00_ingest/01_tokens-to-syntax-trees` (headers) + `00_ingest/02_syntax-trees-to-symbol-resolved-trees` |
| `psi-to-code/emit.omg` (+ `emit_arm64.omg`) | 6,798 (+ 2,902) | Separate `01_select/01`, `02_allocate/03` (with `regalloc.omg`), and `03_emit/04` (with `elf64`/`macho64`/`pe64`/`obj_verify`) |

The hosted native driver routes ARM64 targets (`2`, `3`, `5`) and x86-64
targets (`1`, `4`, `6`) through the same `01_select` → `02_allocate` →
`03_emit` stages. Allocation computes the caller-owned `RegAllocPlan` once
using `representations/regalloc_plan.omg`. The target emitter consumes it by
immutable reference with the target's ABI.

### Concrete Code Gaps to Close First

1. **Finish the growable arena migration.** The body driver walks the live
   declaration count with a `u32` ID, bounded by the current backing array.
   The declaration hash probe and cached import handles also use `u32`.
   Finish migrating callers onto the growable views in `arena_slab.omg`
   (`ProgramView`, `TokenStreamView`, `OutputView`, and `ImageView`).
2. **Share the body publication flow.** Checked and optimized bodies now use
   the same driver sequence, from lowering through checking, optional Psi
   optimization with self-check, and publication.
3. **Extend driver stats coverage before splitting files.** The hosted
   `--stats` report uses the frontend driver for source counts, load and total
   time, and source pool accounting. The body driver records instruction and
   specialization counts for its stats callers. Add per-stage timing and
   process-level allocation and minor page fault measurements to the hosted
   report. Record per-stage time, MB/s, allocated and peak bytes, declaration,
   instruction and specialization counts, and minor page faults on every
   migration PR.
