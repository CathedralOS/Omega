# Compiler Pipeline Architecture and 1:1 Porting Plan

This plan defines the shared pipeline structure for both the Rust compiler in
[source-rust/](../../../source-rust/README.md) and the Omega-written product
compiler in [source/](../../../source/README.md). Both compilers keep one
architecture with numbered `NN_x-to-y` and `NN_x-to-x` stages, allocate only
two frontend representations (`Ast` and `TerminalPsi`), pass prior
tables forward by zero-copy ownership move with additive side-tables, and
backport measured improvements from `source/` into `source-rust/` when they pay
back during active maintenance (with large Rust-side structural rewrites gated
by explicit owner approval).

Separating the frontend into three cloned AST crates (`syntax-trees`,
`symbol-resolved-trees`, and `typed-trees`, totaling ~133k lines of Rust)
duplicates node enums, copy-walkers, and cross-tree ID maps, while a greenfield
monolith rewrite loses 1:1 differential verification against `source-rust/`.
Additive zero-copy side-tables inside strict `NN_x-to-y` / `NN_x-to-x` stages
solve both problems at once: they keep narrow, auditable stage contracts for
humans and coding agents while eliminating redundant tree allocations and
inter-stage marshalling overhead.

> [!IMPORTANT]
> **Core Rule:** Arena lookups into immutable prior tables; new stages are
> **disjoint, additive, and referential** instead of re-representing the tree.

---

## 1. Naming and Sub-Stage Discipline

The pipeline uses a **uniform two-level directory layout** across both
`source-to-psi/pipeline/` and `psi-to-native/pipeline/`:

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

Both phase order and inner stage order form a strict one-way DAG enforced by
`mbx xtask check-boundary`.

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
  00_ingest/                                    # Per-file streaming funnel -> single join
    00_source-bytes-to-token-stream/            # Pull-stream lexer on per-file scratch (no Vec<Token>)
    01_token-stream-to-parsed-program/          # Per-file flat frozen Ast + top-level export headers
    02_parsed-program-to-resolved-program/      # Funnel neck: move Ast + sparse symbols
  01_analyze/                                   # Additive semantic analysis tables (zero AST copy)
    03_resolved-program-to-typed-program/       # Move Ast, symbols + TypePool + dense expr_types + coercions
    04_typed-program-to-prepared-program/       # Move Ast, symbols, types + consts + specs + per-spec slices + bindings
  02_lower/                                     # Translation cliff -> TerminalPsi (drops frontend tables)
    05_prepared-program-to-lowered-psi/         # Lower to canonical Terminal Psi and free Ast/symbols/types/consts/specs
  03_check/                                     # Check, optional X-to-X psi_opt, and .psi wire seal
    06_lowered-psi-to-checked-psi/              # Sole user-facing soundness verdict (invariant to --no-opt)
    07_checked-psi-to-checked-psi/              # Optional X-to-X psi_opt (--no-opt; re-verified by 03_check/06)
    08_checked-psi-to-published-psi/            # Provider-demand closure + canonical .psi wire seal
```

```mermaid
flowchart TD
    SRC["SourceFiles (FileId -> bytes)"]

    subgraph P00["00_ingest (Per-File Streaming Funnel)"]
        S00_00["00_source-bytes-to-token-stream<br/>(pull-stream lexer on per-file scratch)"]
        S00_01["01_token-stream-to-parsed-program<br/>(per-file flat frozen Ast + export headers)"]
        S00_02["02_parsed-program-to-resolved-program<br/>(funnel join: move Ast + sparse symbols)"]
        S00_00 --> S00_01 --> S00_02
    end

    subgraph P01["01_analyze (Additive Tables)"]
        S01_03["03_resolved-program-to-typed-program<br/>(move Ast, symbols + TypePool + dense expr_types + coercions)"]
        S01_04["04_typed-program-to-prepared-program<br/>(move Ast, symbols, types + consts + specs + per-spec slices + bindings)"]
        S01_03 --> S01_04
    end

    subgraph P02["02_lower (Translation Cliff)"]
        S02_05["05_prepared-program-to-lowered-psi<br/>(TerminalPsi; drop Ast, symbols, types, consts, specs)"]
    end

    subgraph P03["03_check"]
        S03_06["06_lowered-psi-to-checked-psi<br/>(sole user-facing soundness verdict; invariant to --no-opt)"]
        S03_07["07_checked-psi-to-checked-psi<br/>(optional X-to-X psi_opt; re-checked by 06 as internal self-check)"]
        S03_08["08_checked-psi-to-published-psi<br/>(provider-demand closure + canonical .psi wire seal)"]
        S03_06 -->|"default"| S03_07 --> S03_08
        S03_06 -->|"--no-opt (bypass)"| S03_08
    end

    SRC --> S00_00
    S00_02 --> S01_03
    S01_04 --> S02_05 --> S03_06
```

### Frontend Stage Contracts

| Phase / Stage | Kind | Ownership In | New Data Added | Dropped Here | Debug Dump | Maps from current `source-rust/` |
| --- | --- | --- | --- | --- | --- | --- |
| `00_ingest/00_source-bytes-to-token-stream` | Required (`A -> B`, pull-stream) | `SourceFile` bytes | Streaming token iterator + tiny lookahead scratch | Per-file scratch after parse | — | `00_source-files-to-tokens` |
| `00_ingest/01_token-stream-to-parsed-program` | Required (`A -> B`, per-file) | Token stream | Fixed-size flat frozen `Ast` arenas (`exprs`, `stmts`, `decls`, flat `extra: Vec<u32>`, interned `StringPool`), cold byte-offset `spans`, + top-level export headers | Token stream | `--dump-ast` | `01_tokens-to-syntax-trees` |
| `00_ingest/02_parsed-program-to-resolved-program` | Required (`A -> B`, funnel neck) | `ParsedProgram` *(zero-copy move)* | `symbols` (`decls`, dense `u32` sentinel `expr_syms` with `0 = NONE`, flat `type_syms`) | Scope stacks, import maps | `--dump-symbols` | `02_syntax-trees-to-symbol-resolved-trees` |
| `01_analyze/03_resolved-program-to-typed-program` | Required (`A -> B`) | `ResolvedProgram` *(zero-copy move)* | `type_pool`, dense `expr_types` (monomorphic bodies), flat sparse `coercions` | Inference scratch, unification tables | `--dump-types` | `03_symbol-resolved-trees-to-typed-trees` |
| `01_analyze/04_typed-program-to-prepared-program` | Required (`A -> B`) | `TypedProgram` *(zero-copy move)* | `consts`, `specs` (`(DeclId, TypeArgs)`), per-specialization dense slices `(SpecId, local_expr_idx)` for specialized types/symbols/coercions/consts, `provider_bindings` | Specialization scratch | `--dump-specs` | `04_typed-trees-to-prepared-typed-trees` |
| `02_lower/05_prepared-program-to-lowered-psi` | Required (`A -> B`, translation cliff) | `PreparedProgram` *(read-only)* | `LoweredPsi` (canonical Terminal Psi: flat blocks, explicit affine cleanup, crash routes, ranking edges) | **`Ast`, `symbols`, `types`, `consts`, `specs`** | `--dump-psi` | `05_prepared-typed-trees-to-lowered-program` |
| `03_check/06_lowered-psi-to-checked-psi` | Required (`A -> B`) | `LoweredPsi` | `CheckedPsi` (sole soundness verdict, proof records, summaries) | Checker scratch state | `--dump-checked` | `06_lowered-program-to-checked-program` |
| `03_check/07_checked-psi-to-checked-psi` | **Optional (`X -> X`)** | `CheckedPsi` | Optimized `CheckedPsi` (same IR type), re-verified by `03_check/06` as an internal compiler self-check | — | `--dump-psi-opt` / `--no-opt` | Psi-to-Psi optimization passes |
| `03_check/08_checked-psi-to-published-psi` | Required (`A -> B`) | `CheckedPsi` | `PublishedPsi` (provider-demand closure + canonical `.psi` wire bytes) | — | `--dump-published` | `07_checked-program-to-psi` |

### Key Frontend Invariants

1. **Generic specialization indexing:** Because frozen `Ast` allocates one set
   of `ExprId`s per generic machine body, `01_analyze/03` stores dense
   `ExprId`-indexed types for monomorphic bodies while `01_analyze/04` stores
   per-specialization dense slices keyed by `(SpecId, local_expr_idx)` for
   specialized types, resolved trait methods, coercions, and constants. Frozen
   `Ast` is never cloned per specialization.
2. **`Check` precedes `psi_opt`:** `03_check/06_lowered-psi-to-checked-psi`
   always runs before `03_check/07_checked-psi-to-checked-psi` so `--no-opt`
   never changes whether a user program compiles or which diagnostic it reports.
   After `03_check/07` transforms `CheckedPsi`, re-running `03_check/06`'s
   checker proves the optimization preserved soundness; a post-optimization
   refusal is an internal compiler error, never a user error.
3. **Why `Ast` clones go away:** Current `source-rust/` maintains ~133k lines
   across `syntax-trees` (9.8k), `symbol-resolved-trees` (23.1k), and
   `typed-trees` (100.0k). Additive side-tables keep the exact same semantic
   facts while removing duplicate tree enums, copy-walkers, and ID remapping.

---

## 3. Backend Pipeline (`psi-to-native`)

The backend uses the exact same uniform two-level layout (`00_admit`,
`01_select`, `02_allocate`, `03_emit` with inner `NN_x-to-y` / `NN_x-to-x`
stage packages), collapsing ceremonial intermediate DTO hops in `source-rust/`'s
14-stage native pipeline while preserving the external contract (`PublishedPsi`
in, verified native image out), the independent ABI/correspondence validators
(`TargetOperationCorrespondence`, `FixedFrameCorrespondence`), and bare-metal
whole-call-closure interrupt stack measurement (`X86StaticInterruptScope`):

```text
psi-to-native/pipeline/
  00_admit/                                     # Provider admission, target ABI/calling plan, layout binding
    00_published-psi-to-target-program/         # Admit & target-bind
  01_select/                                    # Instruction selection + optional target opt
    01_target-program-to-target-operations/     # Target lowering & selection (TargetOperationCorrespondence seam)
    02_target-operations-to-target-operations/  # Optional X-to-X target opt (--no-opt)
  02_allocate/                                  # Regalloc, framing, stack closure + optional machine opt
    03_target-operations-to-machine-program/    # Regalloc, framing, interrupt stack closure (FixedFrameCorrespondence seam)
    04_machine-program-to-machine-program/      # Optional X-to-X machine opt (--no-opt)
  03_emit/                                      # Encoding, layout/linking, ELF/Mach-O/PE, unwind/debug, verification
    05_machine-program-to-verified-image/       # Emit & verify native image
```

```mermaid
flowchart TD
    IN["PublishedPsi + target providers"]

    subgraph B00["00_admit"]
        B00_00["00_published-psi-to-target-program<br/>(provider admission, target ABI/calling plan, layout binding)"]
    end

    subgraph B01["01_select"]
        B01_01["01_target-program-to-target-operations<br/>(instruction selection; TargetOperationCorrespondence seam)"]
        B01_02["02_target-operations-to-target-operations<br/>(optional X-to-X target opt; bypassable via --no-opt)"]
        B01_01 -->|"default"| B01_02
    end

    subgraph B02["02_allocate"]
        B02_03["03_target-operations-to-machine-program<br/>(regalloc, framing, interrupt stack closure; FixedFrameCorrespondence seam)"]
        B02_04["04_machine-program-to-machine-program<br/>(optional X-to-X machine opt; bypassable via --no-opt)"]
        B02_03 -->|"default"| B02_04
    end

    subgraph B03["03_emit"]
        B03_05["05_machine-program-to-verified-image<br/>(encoding, layout/linking, ELF/Mach-O/PE, unwind/debug, object verification)"]
    end

    OUT["Verified Native Image"]

    IN --> B00_00 --> B01_01
    B01_02 --> B02_03
    B01_01 -->|"--no-opt"| B02_03
    B02_04 --> B03_05
    B02_03 -->|"--no-opt"| B03_05
    B03_05 --> OUT
```

| Phase / Stage | Kind | Responsibility | Maps from current `source-rust/subsystems/compiler/psi-to-native/` |
| --- | --- | --- | --- |
| `00_admit/00_published-psi-to-target-program` | Required (`A -> B`) | Provider admission, target ABI/calling plan, layout binding | `00`, `01`, `02` |
| `01_select/01_target-program-to-target-operations` | Required (`A -> B`) | Target lowering and instruction selection; preserves `TargetOperationCorrespondence` validator seam | `04`, `05` |
| `01_select/02_target-operations-to-target-operations` | **Optional (`X -> X`)** | Target-level rewrites (`--no-opt` bypasses with identical semantics) | `06` |
| `02_allocate/03_target-operations-to-machine-program` | Required (`A -> B`) | Register allocation, stack framing, and bare-metal/UEFI whole-call-closure handler stack measurement; preserves `FixedFrameCorrespondence` validator seam | `07`, `08`, `09` |
| `02_allocate/04_machine-program-to-machine-program` | **Optional (`X -> X`)** | Post-allocation machine/block-layout optimizations (`--no-opt` bypasses) | Machine opt / branch threading |
| `03_emit/05_machine-program-to-verified-image` | Required (`A -> B`) | Instruction encoding, placement, ELF/Mach-O/PE image emission, unwind/debug metadata, and published-object verification | `11`, `12`, `13`, `14`, `15` |

---

## 4. The `X -> X` Optimization Stage Contract

An optimization pass belongs in an `NN_x-to-x` stage **if and only if**:

1. Input and output are the **exact same canonical IR type** (`CheckedPsi`,
   `TargetOperations`, or `MachineProgram`).
2. Bypassing it with `--no-opt` yields **identical observable behavior** (same
   verdict, same diagnostics, same output and exit code — only slower or
   larger).
3. Required semantic transforms (monomorphization, constant evaluation,
   affine cleanup lowering, frame binding) never live behind an `--no-opt`
   toggle; they belong in their owning `NN_x-to-y` stage.

Keeping `NN_x-to-x` passes as separate stages decouples optimization work from
correctness stages without introducing new IR types or DTO marshalling.

---

## 5. Data-Layout and Measurement Invariants

Self-hosting `source/` is ~10 MB across ~400 `.omg` files (~25 KB/file average).
At that scale, a single file's working set fits in L1/L2 cache and the whole
self-hosting frontend fits inside L3 cache (~20–30 MB) **if** the data layout
stays compact. Lock these seven invariants in from the start rather than
retrofitting them after porting:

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
   [mark3/](mark3/README.md) remain an idea and design reference (flat arenas,
   zero-initialized `u32` handles, per-machine scratch reuse, avoiding
   per-node heap churn). Any idea adopted from `mark3/` must fit inside the
   `NN_x-to-y` / `NN_x-to-x` stage boundaries above rather than collapsing
   stages into a monolith.
4. **Measured backport to `source-rust/` when it pays back (owner-gated for
   large Rust rewrites):** Backport proven wins from `source/` into
   `source-rust/` with benchmark or memory evidence whenever they pay back
   while `source-rust/` is the active host compiler and differential oracle —
   including soundness/bug fixes, `X -> X` optimization passes, targeted
   arena/allocation cleanups (`Box`/`Rc`/`BTreeMap`/`Vec` churn), and
   localized backend simplifications. Large Rust-side structural rewrites (such
   as replacing all ~133k lines of `source-rust/`'s cloned AST crates with
   additive side-tables) require explicit owner approval rather than running
   automatically.

---

## 7. Execution Sequence

1. **Lock shared handles and stage boundaries:** Define the canonical dense
   handle types (`FileId`, `DeclId`, `ExprId`, `StmtId`, `TypeSyntaxId`,
   `SymbolId`, `TypeId`, `SpecId`) in `source/subsystems/compiler/foundation/`
   and enforce the `NN_x-to-y` / `NN_x-to-x` stage DAG in
   `mbx xtask check-boundary`.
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
   winners:** Bring `source/subsystems/compiler/psi-to-native/` to full
   six-target parity under the four numbered backend stages (with nested
   `x-to-x` optimization sub-stages), benchmark against `source-rust/`, and
   backport measured wins that pay back into `source-rust/` (escalating any
   large Rust-side structural rewrite for owner sign-off first).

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
| `source-to-psi/check.omg` | 16,636 | `03_check/06_lowered-psi-to-checked-psi` (alongside `bounded_proof.omg`, `private_progress.omg`, `math-kernel/`) |
| `source-to-psi/index.omg` | 10,614 | `00_ingest/01_token-stream-to-parsed-program` (headers) + `00_ingest/02_parsed-program-to-resolved-program` |
| `psi-to-native/emit.omg` (+ `emit_arm64.omg`) | 6,798 (+ 2,902) | Separate `01_select/01`, `02_allocate/03` (with `regalloc.omg`), and `03_emit/05` (with `elf64`/`macho64`/`pe64`/`obj_verify`) |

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
