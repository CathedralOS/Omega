# MARK III Compiler Architecture Plan

**Purpose:** Design the MARK III Omega-written compiler and its bootstrap path
from first principles so an engineer can read and trace every stage end to end.
The language specification in [wiki/spec/](../../../spec/) is fixed; compiler
layout and bootstrap construction are open under
[MINIMIZATION.md](../../../../bootstrap/MINIMIZATION.md).

**Status:** Retired design archive (Mark3 monolith implementation moved out of `source/` to `__recycling/mark3/`). The sole governing architecture for both
`source-rust/` and `source/` is
[compiler_pipeline_architecture.md](../compiler_pipeline_architecture.md): keep
numbered `NN_x-to-y` / `NN_x-to-x` pipeline stages with additive zero-copy
side-tables, port 1:1 against `source-rust/` as the differential oracle, and
transfer measured silicon-native wins directly across both trees (including
structural data-layout rewrites that preserve stage boundaries and soundness). Any idea drawn from this directory (flat
arenas, ZII handles, per-machine scratch reuse, avoiding per-node heap churn)
must fit inside that pipeline rather than growing a separate monolith
architecture.

## Design Principles

1. **Simple and auditable.** Keep every data structure, pass, and invariant
   small enough to trace by hand, with no hidden layers.
2. **ZII (Zero Is Initialization).** Every handle (`DeclId`, `TypeId`, `NodeId`,
   `BlockId`, `ValId`, `PlaceId`) is a `u32` where `0` means *none / empty*.
   Slot `0` of every table is a zeroed sentinel, so zeroed memory is a valid
   empty state.
3. **Two arenas, no per-node heap churn.** Use two bump-allocated arenas with
   explicit lifetimes:
   - **Program Arena** lives for the whole compile and becomes read-only after
     Pass 1.
   - **Scratch Arena** holds one machine at a time and resets via `pos = 0`
     between machines, keeping the hot working set in L1/L2 cache and avoiding
     repeated page faults.
4. **No caching.** Skip memoization tables and invalidation state. Every pass
   scans flat contiguous arrays in a straight line.
5. **Check on the lowered form (MARK II's core lesson).** Lower one machine to
   explicit values, places, operations, and basic blocks *first*, then run one
   checker on that flat IR ([check_on_lowered_form.md](../check_on_lowered_form.md)).
6. **Optimize from measurements.** Build the flat, correct version first. Add
   complexity only when measurements name the hardware limit (Waste, Latency,
   Throughput, Front end, Branch, Bandwidth, Cache, Fault / I/O).

## Top-Level Data & Arena Flow

```mermaid
flowchart LR
    subgraph Input["Input (Disk / Request)"]
        SRC["Contiguous source byte slices<br/>(read once, never copied)"]
    end

    subgraph ProgArena["Program Arena (whole compile, bump-only)"]
        STR["Ident / Slice Spans<br/>(file_id, offset, len into SRC)"]
        DECL["Declaration Table<br/>DeclId (u32, 0 = none)<br/>signatures, fields, cases, layouts"]
        TYPE["Type Table<br/>TypeId (u32, 0 = none)<br/>flat struct-of-arrays"]
        OUT["Output Buffer<br/>(.psi / Alpha tape / ELF / PE / Mach-O)"]
    end

    subgraph ScratchArena["Scratch Arena (reset pos = 0 per machine)"]
        direction TB
        TOK["Tokens[]<br/>(kind, start, len)"]
        AST["Scratch AST[]<br/>(NodeId u32, flat array)"]
        IR["Flat IR (Terminal Psi)<br/>Blocks[] + Insts[] + Places[] + Vals[]"]
        CHK["Checker State<br/>Loans[] + Fact Matrix (Zone)"]
        TOK -->|"Parse"| AST
        AST -->|"Resolve + Type + Lower"| IR
        IR -->|"Check Ownership + Proofs"| CHK
    end

    SRC -->|"Pass 1: Scan headers only"| DECL
    SRC --> STR
    DECL <--> TYPE

    SRC -->|"Pass 2: One machine's byte slice"| TOK
    DECL -.->|"read-only"| AST
    TYPE -.->|"read-only"| AST
    DECL -.->|"read-only"| CHK

    IR -->|"Pass 4: Emit (if CHK = OK)"| OUT
    CHK -->|"OK → emit, then Scratch.pos = 0"| OUT
```

### Memory Layout

```text
┌──────────────────────────────────────────────────────────────────────┐
│ PROGRAM ARENA  (grows linearly, read-only once Pass 1 finishes)      │
│ [Source Bytes] [Decls: Decl[DECL_COUNT]] [Types: Type[TYPE_COUNT]] [Fields: Field[FIELD_COUNT]] │
└──────────────────────────────────────────────────────────────────────┘
        │ (read-only)                                        ▲
        ▼                                                    │ (append bytes)
┌──────────────────────────────────────────────────────────────────────┐
│ SCRATCH ARENA  (small, stays hot in L1/L2 cache)                     │
│ [Tokens] → [AST Nodes] → [IR Blocks & Insts] → [Loans & Zone]        │
│ ◄─────────────── reset to pos = 0 after each machine ──────────────► │
└──────────────────────────────────────────────────────────────────────┘
                                                             │
                                                             ▼
┌──────────────────────────────────────────────────────────────────────┐
│ OUTPUT BUFFER  (flat byte stream → .psi / Alpha / x86-64 / ARM64)    │
└──────────────────────────────────────────────────────────────────────┘
```

## Stage Testing & Measurement Contract

Because each stage scans explicit arenas in a straight line without hidden
caches or lazy callbacks, we can test and measure each stage on its own under
`/perfaware` repetition testing:

| Stage | Isolated Test Input → Output | Measured Metrics | Physical Ceiling |
| --- | --- | --- | --- |
| **1. Index** | `src_bytes[]` → frozen `ProgramArena` | `cycles`, `MB/s` scanned, `page_faults`, `ProgramArena` bytes | Sequential memory bandwidth + first-touch page faults |
| **2. Lower** | `(frozen ProgramArena, decl_id)` → `FlatIR` in `ScratchArena` | `cycles/byte`, `peak ScratchArena.pos` (L1 32 KiB vs L2 256 KiB) | Front-end decode width / branch predictability |
| **3. Check** | `(frozen ProgramArena, FlatIR)` → `OK` or exact `Reject` | `cycles/block`, `cycles/obligation`, zone matrix bytes | Cache working-set threshold + dependency chain latency |
| **4. Emit** | `(frozen ProgramArena, Checked FlatIR)` → `.psi` / Alpha / native | `cycles/inst`, emitted bytes/sec, native/Psi execution agreement | Write bandwidth / instruction count per IR op |

Each stage boundary carries a compile-time `RDTSC` hook (`cycles`, `bytes_in`,
`scratch_peak_bytes`). Resetting `ScratchArena.pos = 0` lets the repetition
tester separate warm L1/L2 throughput from cold first-touch page faults.

## Plan Chapters (Built Incrementally)

0. [00_mark2_audit.md](00_mark2_audit.md) — Audit of all 8 `source-to-psi` and
   14 `psi-to-code` stages in MARK II (`source-rust/`), naming what survives
   and the 4 mechanisms MARK III must add.
1. [01_program_arena_and_decls.md](01_program_arena_and_decls.md) — Program
   Arena, Declaration Table, Type Table, imports, and layout freeze.
2. [02_scratch_arena_and_lowering.md](02_scratch_arena_and_lowering.md) —
   Scratch Arena, per-machine lexing, scratch AST, and direct lowering to flat
   IR (Terminal Psi).
3. [03_lowered_checker.md](03_lowered_checker.md) — Ownership, loans, interval +
   difference-bound zone matrix, contracts, and fail-closed checking on
   `FlatIR`.
4. [04_emission_and_targets.md](04_emission_and_targets.md) — `.psi` wire
   output, Alpha tape, and native codegen (`x86_64`, `arm64`) with flat fixups
   and no external linkers.
5. [05_bootstrap_chain.md](05_bootstrap_chain.md) — Bootstrap Subset, collapsed
   seed-to-Gen-0 path, `omega0 → omega1 == omega2` self-hosting, and vertical
   slice build order.

## Implementation Status (Branch `mark3`, 2026-11-28)

The 6-layer vertical slice in `source/mark3/` passes **52/52 test groups**
under `mbx run -p omega -- run source/mark3/build.omg` (`Psi exit 0`, zero
warnings):

- **Layer 1 (`lex/lexer.omg`):** Lexer with closed whitespace and string
  escapes, nested block comments up to depth 64, `<<`/`>>`, `match`, `const`.
- **Layer 2 (`arena/program.omg`, `pass1_index/index.omg`):** Multi-file
  `SourceFile[]` indexing (`scan_file_append`), `use ... as alias`, `const`,
  `data` layouts, `machine` headers with `@Value`/`@mutable Value` params, `requires`
  clauses, and nested `machine` declarations (`parent_decl`).
- **Layer 3 (`arena/flat_ir.omg`, `pass2_lower/lower.omg`):** Per-machine
  `FlatIR` lowering with `|alias|::name` visibility checks, nested machine
  scoping, `transition` CFG, value `match` (`OP_SELECT`), `data` records and
  field projections, `@`/`@mutable` borrows and dereferenced field access, ZII
  fixed arrays `[Element; COUNT]`, `u8`/`u16`/`u32`/`u64`/`bool`, `*`/`/`/`%`/`&`/`|`/
  `<<`/`>>`/`!`/`&&`/`||`, and `as` casts.
- **Layer 4 (`pass3_check/check.omg`):** Fail-closed lowered-form checker
  (Engine A field-sensitive storage liveness, Engine B interval arithmetic and
  branch-guard tightening, Engine C `Loan[]` borrow exclusivity and call-loan
  release) with positive, negative, and mutated-IR twins for all 11 refusal codes.
- **Layer 5 (`pass4_emit/emit.omg`):** Direct x86-64 codegen into a 4 KiB
  `OutputBuffer` with `FIXUP_BLOCK`, cross-machine `FIXUP_CALL`, $O(1)$-stack
  tail-call `JMP` optimization, branchless `cmovne`, SIB-indexed array access,
  `LEA` borrows, and dereferenced `@mutable` struct field loads and stores.
- **Layer 6 (`pass4_emit/pe64.omg`, `pass4_emit/elf64.omg`):** Zero-linker
  Windows x86-64 PE32+ (5,120 B) and static Linux x86-64 ELF64 emitters sharing
  one `OutputBuffer`, verified byte-for-byte deterministic.

### Observed Native Windows x86-64 Execution Evidence

All 4 MARK III-emitted 5,120-byte PE32+ executables ran directly on Windows
x86-64 with no external assembler or linker:

| Binary | Features Exercised | Observed Native Exit Code |
| --- | --- | --- |
| `DEMO1.exe` | Multi-machine `add100(42)`, `requires a <= 100`, tail-call `JMP` | `142` |
| `DEMO2.exe` | Nested `machine walk`, `match` (`cmovne`), 5-iter $O(1)$-stack tail loop | `15` |
| `DEMO3.exe` | `data Point`, `set_x(@mutable pt, 77)` cross-call pointer mutation | `77` |
| `DEMO4.exe` | `const`, ZII `[u8; 4]` SIB indexing, `match`, `requires`, `@mutable Acc` | `54` |

