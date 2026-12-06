# Compiler Pipeline Architecture and 1:1 Porting Plan

This plan defines the shared pipeline structure for both the Rust compiler in
[source-rust/](../../../source-rust/README.md) and the Omega-written product
compiler in [source/](../../../source/README.md). Both compilers keep one
architecture with numbered `NN_x-to-y` and `NN_x-to-x` stages, allocate only
two full-program frontend representations (`Ast` and `TerminalPsi`), pass prior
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

Every pipeline stage — and every sub-stage inside a grouped phase — keeps the
repository's number-prefixed `NN_x-to-y` or `NN_x-to-x` naming convention:

- **`NN_x-to-y` (required representation or table-addition stage):** Takes `x`
  by ownership (zero-copy move for additive frontend tables) and produces `y`.
- **`NN_x-to-x` (optional, decoupled optimization stage):** Takes and returns
  the exact same canonical IR type. Disabling it (`--no-opt`) must produce
  identical observable program semantics.

Do not invent abstract macro-phase names (`analyze`, `bind`, etc.) in place of
`NN_x-to-y` / `NN_x-to-x`. When a stage groups tightly coupled internal steps
(such as the per-file streaming ingest funnel or a stage's main pass alongside
its `x-to-x` optimizer), those sub-stages use the same `NN_x-to-y` / `NN_x-to-x`
naming and follow a strict one-way DAG enforced by `mbx xtask check-boundary`.

---

## 2. Frontend Pipeline (`source-to-psi`)

Only **two** full-program representations are allocated in the frontend:

1. **`Ast`** — allocated once during parsing, frozen immediately after, and
   indexed by dense integer handles (`FileId`, `DeclId`, `ExprId`, `StmtId`,
   `TypeSyntaxId`).
2. **`TerminalPsi`** — flat, canonical lowered IR consumed by the lowered-form
   checker, interpreter, and native backend.

Top-level `source-to-psi/pipeline/` has **four** `NN_x-to-y` stages, with
nested `NN_x-to-y` / `NN_x-to-x` sub-stages where steps group naturally:

```text
source-to-psi/pipeline/
  00_source-files-to-resolved-program/          # Per-file streaming funnel -> single join
    00_source-bytes-to-token-stream/            # Pull-stream lexer on per-file scratch (no Vec<Token>)
    01_token-stream-to-parsed-program/          # Per-file flat frozen Ast + top-level export headers
    02_parsed-program-to-resolved-program/      # Funnel neck: move Ast + sparse symbols
  01_resolved-program-to-prepared-program/      # Additive semantic analysis tables (zero AST copy)
    00_resolved-program-to-typed-program/       # Move Ast, symbols + TypePool + dense expr_types + coercions
    01_typed-program-to-prepared-program/       # Move Ast, symbols, types + consts + specs + per-spec slices + bindings
  02_prepared-program-to-lowered-psi/           # Translation cliff -> TerminalPsi (drops frontend tables)
  03_lowered-psi-to-published-psi/              # Check, optional X-to-X psi_opt, and .psi wire seal
    00_lowered-psi-to-checked-psi/              # Sole user-facing soundness verdict (invariant to --no-opt)
    01_checked-psi-to-checked-psi/              # Optional X-to-X psi_opt (--no-opt; re-verified by 00)
    02_checked-psi-to-published-psi/            # Provider-demand closure + canonical .psi wire seal
```

```mermaid
flowchart TD
    SRC["SourceFiles (FileId -> bytes)"]

    subgraph P00["00_source-files-to-resolved-program (Per-File Streaming Funnel)"]
        S00_00["00_source-bytes-to-token-stream<br/>(pull-stream lexer on per-file scratch)"]
        S00_01["01_token-stream-to-parsed-program<br/>(per-file flat frozen Ast + export headers)"]
        S00_02["02_parsed-program-to-resolved-program<br/>(funnel join: move Ast + sparse symbols)"]
        S00_00 --> S00_01 --> S00_02
    end

    subgraph P01["01_resolved-program-to-prepared-program (Additive Tables)"]
        S01_00["00_resolved-program-to-typed-program<br/>(move Ast, symbols + TypePool + dense expr_types + coercions)"]
        S01_01["01_typed-program-to-prepared-program<br/>(move Ast, symbols, types + consts + specs + per-spec slices + bindings)"]
        S01_00 --> S01_01
    end

    P02["02_prepared-program-to-lowered-psi<br/>(translation cliff -> TerminalPsi; drop Ast, symbols, types, consts, specs)"]

    subgraph P03["03_lowered-psi-to-published-psi"]
        S03_00["00_lowered-psi-to-checked-psi<br/>(sole user-facing soundness verdict; invariant to --no-opt)"]
        S03_01["01_checked-psi-to-checked-psi<br/>(optional X-to-X psi_opt; re-checked by 00 as internal self-check)"]
        S03_02["02_checked-psi-to-published-psi<br/>(provider-demand closure + canonical .psi wire seal)"]
        S03_00 -->|"default"| S03_01 --> S03_02
        S03_00 -->|"--no-opt (bypass)"| S03_02
    end

    SRC --> S00_00
    S00_02 --> S01_00
    S01_01 --> P02 --> S03_00
```

### Frontend Stage Contracts

| Stage / Sub-stage | Kind | Ownership In | New Data Added | Dropped Here | Debug Dump | Maps from current `source-rust/` |
| --- | --- | --- | --- | --- | --- | --- |
| `00/00_source-bytes-to-token-stream` | Required (`A -> B`, pull-stream) | `SourceFile` bytes | Streaming token iterator + tiny lookahead scratch | Per-file scratch after parse | — | `00_source-files-to-tokens` |
| `00/01_token-stream-to-parsed-program` | Required (`A -> B`, per-file) | Token stream | Flat frozen `Ast` arenas (`exprs`, `stmts`, `decls`, `spans`) + top-level export headers | Token stream | `--dump-ast` | `01_tokens-to-syntax-trees` |
| `00/02_parsed-program-to-resolved-program` | Required (`A -> B`, funnel neck) | `ParsedProgram` *(zero-copy move)* | `symbols` (`decls`, sparse `expr_syms`, sparse `type_syms`) | Scope stacks, import maps | `--dump-symbols` | `02_syntax-trees-to-symbol-resolved-trees` |
| `01/00_resolved-program-to-typed-program` | Required (`A -> B`) | `ResolvedProgram` *(zero-copy move)* | `type_pool`, dense `expr_types` (monomorphic bodies), sparse `coercions` | Inference scratch, unification tables | `--dump-types` | `03_symbol-resolved-trees-to-typed-trees` |
| `01/01_typed-program-to-prepared-program` | Required (`A -> B`) | `TypedProgram` *(zero-copy move)* | `consts`, `specs` (`(DeclId, TypeArgs)`), per-specialization dense slices `(SpecId, local_expr_idx)` for specialized types/symbols/coercions/consts, `provider_bindings` | Specialization scratch | `--dump-specs` | `04_typed-trees-to-prepared-typed-trees` |
| `02_prepared-program-to-lowered-psi` | Required (`A -> B`, translation cliff) | `PreparedProgram` *(read-only)* | `LoweredPsi` (canonical Terminal Psi: flat blocks, explicit affine cleanup, crash routes, ranking edges) | **`Ast`, `symbols`, `types`, `consts`, `specs`** | `--dump-psi` | `05_prepared-typed-trees-to-lowered-program` |
| `03/00_lowered-psi-to-checked-psi` | Required (`A -> B`) | `LoweredPsi` | `CheckedPsi` (sole soundness verdict, proof records, summaries) | Checker scratch state | `--dump-checked` | `06_lowered-program-to-checked-program` |
| `03/01_checked-psi-to-checked-psi` | **Optional (`X -> X`)** | `CheckedPsi` | Optimized `CheckedPsi` (same IR type), re-verified by `03/00` as an internal compiler self-check | — | `--dump-psi-opt` / `--no-opt` | Psi-to-Psi optimization passes |
| `03/02_checked-psi-to-published-psi` | Required (`A -> B`) | `CheckedPsi` | `PublishedPsi` (provider-demand closure + canonical `.psi` wire bytes) | — | `--dump-published` | `07_checked-program-to-psi` |

### Key Frontend Invariants

1. **Generic specialization indexing:** Because frozen `Ast` allocates one set
   of `ExprId`s per generic machine body, `01/00` stores dense `ExprId`-indexed
   types for monomorphic bodies while `01/01` stores per-specialization dense
   slices keyed by `(SpecId, local_expr_idx)` for specialized types, resolved
   trait methods, coercions, and constants. Frozen `Ast` is never cloned per
   specialization.
2. **`Check` precedes `psi_opt`:** `03/00_lowered-psi-to-checked-psi` always
   runs before `03/01_checked-psi-to-checked-psi` so `--no-opt` never changes
   whether a user program compiles or which diagnostic it reports. After `03/01`
   transforms `CheckedPsi`, re-running `03/00`'s checker proves the optimization
   preserved soundness; a post-optimization refusal is an internal compiler
   error, never a user error.
3. **Why `Ast` clones go away:** Current `source-rust/` maintains ~133k lines
   across `syntax-trees` (9.8k), `symbol-resolved-trees` (23.1k), and
   `typed-trees` (100.0k). Additive side-tables keep the exact same semantic
   facts while removing duplicate tree enums, copy-walkers, and ID remapping.

---

## 3. Backend Pipeline (`psi-to-native`)

The backend uses the same **four** top-level `NN_x-to-y` stages with nested
`NN_x-to-y` / `NN_x-to-x` sub-stages, collapsing ceremonial intermediate DTO
hops in `source-rust/`'s 14-stage native pipeline while preserving the external
contract (`PublishedPsi` in, verified native image out), the independent
ABI/correspondence validators (`TargetOperationCorrespondence`,
`FixedFrameCorrespondence`), and bare-metal whole-call-closure interrupt stack
measurement (`X86StaticInterruptScope`):

```text
psi-to-native/pipeline/
  00_published-psi-to-target-program/           # Provider admission, target ABI/calling plan, layout binding
  01_target-program-to-target-operations/       # Instruction selection + optional target opt
    00_target-program-to-target-operations/     # Target lowering & selection (TargetOperationCorrespondence seam)
    01_target-operations-to-target-operations/  # Optional X-to-X target opt (--no-opt)
  02_target-operations-to-machine-program/      # Regalloc, framing, stack closure + optional machine opt
    00_target-operations-to-machine-program/    # Regalloc, framing, interrupt stack closure (FixedFrameCorrespondence seam)
    01_machine-program-to-machine-program/      # Optional X-to-X machine opt (--no-opt)
  03_machine-program-to-verified-image/         # Encoding, layout/linking, ELF/Mach-O/PE, unwind/debug, object verification
```

```mermaid
flowchart TD
    IN["PublishedPsi + target providers"]
    B00["00_published-psi-to-target-program<br/>(provider admission, target ABI/calling plan, layout binding)"]

    subgraph B01["01_target-program-to-target-operations"]
        B01_00["00_target-program-to-target-operations<br/>(instruction selection; TargetOperationCorrespondence seam)"]
        B01_01["01_target-operations-to-target-operations<br/>(optional X-to-X target opt; bypassable via --no-opt)"]
        B01_00 -->|"default"| B01_01
    end

    subgraph B02["02_target-operations-to-machine-program"]
        B02_00["00_target-operations-to-machine-program<br/>(regalloc, framing, interrupt stack closure; FixedFrameCorrespondence seam)"]
        B02_01["01_machine-program-to-machine-program<br/>(optional X-to-X machine opt; bypassable via --no-opt)"]
        B02_00 -->|"default"| B02_01
    end

    B03["03_machine-program-to-verified-image<br/>(encoding, layout/linking, ELF/Mach-O/PE, unwind/debug, object verification)"]
    OUT["Verified Native Image"]

    IN --> B00 --> B01_00
    B01_01 --> B02_00
    B01_00 -->|"--no-opt"| B02_00
    B02_01 --> B03
    B02_00 -->|"--no-opt"| B03
    B03 --> OUT
```

| Stage / Sub-stage | Kind | Responsibility | Maps from current `source-rust/subsystems/compiler/psi-to-native/` |
| --- | --- | --- | --- |
| `00_published-psi-to-target-program` | Required (`A -> B`) | Provider admission, target ABI/calling plan, layout binding | `00`, `01`, `02` |
| `01/00_target-program-to-target-operations` | Required (`A -> B`) | Target lowering and instruction selection; preserves `TargetOperationCorrespondence` validator seam | `04`, `05` |
| `01/01_target-operations-to-target-operations` | **Optional (`X -> X`)** | Target-level rewrites (`--no-opt` bypasses with identical semantics) | `06` |
| `02/00_target-operations-to-machine-program` | Required (`A -> B`) | Register allocation, stack framing, and bare-metal/UEFI whole-call-closure handler stack measurement; preserves `FixedFrameCorrespondence` validator seam | `07`, `08`, `09` |
| `02/01_machine-program-to-machine-program` | **Optional (`X -> X`)** | Post-allocation machine/block-layout optimizations (`--no-opt` bypasses) | Machine opt / branch threading |
| `03_machine-program-to-verified-image` | Required (`A -> B`) | Instruction encoding, placement, ELF/Mach-O/PE image emission, unwind/debug metadata, and published-object verification | `11`, `12`, `13`, `14`, `15` |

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

## 5. 1:1 Porting and Measured Backport Policy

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

## 6. Execution Sequence

1. **Lock shared handles and stage boundaries:** Define the canonical dense
   handle types (`FileId`, `DeclId`, `ExprId`, `StmtId`, `TypeSyntaxId`,
   `SymbolId`, `TypeId`, `SpecId`) in `source/subsystems/compiler/foundation/`
   and enforce the `NN_x-to-y` / `NN_x-to-x` stage DAG in
   `mbx xtask check-boundary`.
2. **Pin the differential oracle:** Align `LoweredPsi`, `PublishedPsi`, and
   `--dump-*` / `--no-opt` hooks so every frontend and backend stage in
   `source/` can be compared directly against `source-rust/`.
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
