# Chapter 1: Program Arena & Declaration Indexing

**Purpose:** Define the flat structs in `ProgramArena` and show how Pass 1
builds them from raw source bytes without keeping whole-program ASTs or token
streams in RAM.

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## What Pass 1 Must Produce

Once Pass 1 finishes, `ProgramArena` becomes **read-only** for the rest of the
compile. Everything Pass 2 (lowering) and Pass 3 (checking) need about *other*
files and declarations sits in flat contiguous arrays:

1. **Every file and its imports** (`File[]`, `Import[]`).
2. **Every top-level declaration header** (`Decl[]`): `data`, `machine`,
   `trait`, `conformance`, `domain`, `const`, `proposition`.
3. **Every type named in a signature** (`Type[]`), with resolved `DeclId`s and
   computed `(size, align)` for concrete layouts.
4. **The raw byte span `(body_start, body_len)` of each machine body**, without
   parsing or storing any statements or expressions.

Because Pass 1 **skips bodies by counting braces**, its memory scales with the
*number of declarations*, not the *size of all function bodies*.

## The Relationship Graph (Handles & Contiguous Ranges)

Every arrow below is a `u32` index (`0 = none`) or a `(first: u32, count: u32)`
slice into another flat array. There are **no pointers**, **no `Vec`s inside
structs**, and **no linked lists**.

```mermaid
flowchart TB
    subgraph Slab["Raw Source Slab (Program Arena)"]
        BYTES["src_bytes: u8[]<br/>all files concatenated, read once"]
    end

    subgraph Files["File & Import Tables"]
        PKG["Package[P]<br/>name_span, first_dep, dep_count"]
        FILE["File[F]<br/>pkg_id, path_span, byte_start, byte_len<br/>first_import, import_count<br/>first_decl, decl_count"]
        IMP["Import[I]<br/>alias_span, target_file: FileId"]
    end

    subgraph Decls["Declaration & Signature Tables"]
        DECL["Decl[D]<br/>kind, flags, file_id, parent_decl<br/>name_span, body_span<br/>first_param, param_count<br/>first_member, member_count<br/>return_type: TypeId"]
        PARAM["Param[K]<br/>name_span, type_id: TypeId, flags"]
        MEMB["Member[M]<br/>kind (Field/Case), schema_id: u64<br/>name_span, type_id: TypeId<br/>byte_offset: u32"]
    end

    subgraph Types["Flat Type Table"]
        TYPE["Type[T]<br/>kind (Int/Float/Bool/Ref/Array/Slice/Named)<br/>decl_id: DeclId, inner_type: TypeId<br/>array_len: u64, size: u32, align: u32"]
    end

    PKG -->|"owns"| FILE
    FILE -->|"byte_start..+len"| BYTES
    FILE -->|"first_import..+count"| IMP
    IMP -->|"target_file"| FILE
    FILE -->|"first_decl..+count"| DECL
    DECL -->|"name_span / body_span"| BYTES
    DECL -->|"first_param..+count"| PARAM
    DECL -->|"first_member..+count"| MEMB
    DECL -->|"return_type"| TYPE
    PARAM -->|"type_id"| TYPE
    MEMB -->|"type_id"| TYPE
    TYPE -->|"decl_id (if Named)"| DECL
    TYPE -->|"inner_type (if Ref/Array/Slice)"| TYPE
```

## Exact POD Structs (ZII Everywhere)

Slot `0` of every table is all-zeros (the null/sentinel entry). Any zeroed
struct is immediately a valid "empty" record.

```text
Span (8 bytes) — points directly into src_bytes, zero string copies:
  start: u32   // byte offset into src_bytes (0 with len=0 = empty)
  len:   u32   // byte length

File (32 bytes — 2 files per 64-byte cache line):
  pkg_id:       u32   // PackageId (0 = none)
  path_start:   u32   // Span into src_bytes or path slab
  path_len:     u32
  byte_start:   u32   // where this file's bytes begin in src_bytes
  byte_len:     u32
  first_import: u32   // index into Import[]
  import_count: u32
  first_decl:   u32   // index into Decl[]
  decl_count:   u32

Decl (64 bytes — exactly 1 cache line per declaration!):
  kind:         u8    // 0=None, 1=Data, 2=Machine, 3=Trait, 4=Conformance, 5=Domain, 6=Const, 7=Prop
  flags:        u8    // bit0=public, bit1=boundary, bit2=copy, bit3=linear, bit4=has_body
  _pad:         u16
  file_id:      u32   // owning FileId
  parent_decl:  u32   // 0 = top-level; nonzero = enclosing Trait / Conformance / Machine
  name_start:   u32   // Span of identifier in src_bytes
  name_len:     u32
  body_start:   u32   // Span of `{ ... }` (or `= expr;`) in src_bytes
  body_len:     u32
  first_generic: u32  // index into GenericParam[]
  generic_count: u16
  param_count:   u16  // count in Param[]
  first_param:   u32  // index into Param[]
  first_member:  u32  // index into Member[] (fields/cases) or Clause[]
  member_count:  u32
  return_type:   u32  // TypeId (0 = Unit / none)
  first_clause:  u32  // index into ClauseSpan[] (requires/ensures/reaches/etc.)
  clause_count:  u32

Type (32 bytes — 2 types per 64-byte cache line):
  kind:        u8     // 0=None, 1=Unit, 2=Bool, 3=Int, 4=Float, 5=Ref, 6=Array, 7=Slice, 8=Named, 9=GenericParam
  flags:       u8     // mutability / write-only / signed / domain policy bits
  bit_width:   u16    // for Int/Float (8, 16, 32, 64, etc.)
  decl_id:     u32    // for Named (Data/Trait/Conformance)
  inner_type:  u32    // for Ref / Array / Slice
  first_arg:   u32    // generic args in TypeArg[]
  arg_count:   u32
  size:        u32    // computed byte size (0 if unsized/generic)
  align:       u32    // computed alignment
  array_len:   u32    // fixed array extent (or ConstExprId)
```

> Notice `Decl` is **64 bytes** (one x86-64 / ARM64 cache line), and `Type` is
> **32 bytes** (two per cache line). Reading a declaration header is a single
> cache-line fetch.

## How Pass 1 Executes (Step by Step)

```mermaid
flowchart LR
    A["1a. Load all files<br/>into src_bytes[]"] --> B["1b. Per-file Header Scan<br/>(ScratchArena resets per file)"]
    B --> C["1c. Resolve Imports<br/>(Import.alias → FileId)"]
    C --> D["1d. Resolve Header Types<br/>(raw name spans → TypeId)"]
    D --> D5["1d.5 Evaluate Demanded consts<br/>(Pass 2+3+Psi-eval for [Element; COUNT] / Build)"]
    D5 --> E["1e. Compute Layouts<br/>(size, align, field byte_offset)"]
    E --> F["Freeze ProgramArena<br/>(read-only from here on)"]
```

### Step 1b: The Per-File Header Scan (Why It Never Blows Up)
For each `file_id` in `1..file_count`:
1. Lex `src_bytes[file.byte_start .. +file.byte_len]` into `ScratchArena.tokens[]`.
2. Walk the tokens in one linear scan:
   - `use ...;` → append to `ProgramArena.Import[]`.
   - `data / trait / conformance / domain / const / machine` → append header to
     `ProgramArena.Decl[]`, parameters to `Param[]`, fields/cases to `Member[]`,
     and clause token spans to `ClauseSpan[]`.
   - When a machine body `{` opens, **do not parse statements**. Count braces in
     `depth` until `depth == 0`, and save `(body_start, body_len)` on the `Decl`.
3. Reset `ScratchArena.pos = 0` so this file's tokens vanish in one instruction.

### Step 1c–1e: Resolve, Evaluate Demanded `const`s & Freeze
- **1c (Imports):** Match each `Import` path to a file in the same package or a
  dependency package and write `target_file: FileId`. Fail immediately on a
  missing file.
- **1d (Header Types):** Walk `Decl[1..decl_count]` and resolve each written type in
  `Param[]`, `Member[]`, and `return_type` into `Type[]`.
- **1d.5 (Demanded `const` & Build Evaluation — MARK II Stage 04):** When an
  array extent `[Element; COUNT]` or `Build` selection depends on a `const` expression or
  compile-time `machine` call, Pass 1 runs Pass 2 (Lower), Pass 3 (Check), and
  the Psi interpreter on that machine inside `ScratchArena`, records the result
  in `ProgramArena.ConstVal[]`, and resets `ScratchArena.pos = 0`.
- **1e (Layouts):** With every concrete array extent known, compute `size`,
  `align`, and `Member.byte_offset` for each concrete `data` declaration,
  rejecting infinite-size cycles, then freeze the declaration and type tables
  read-only.

## Demand Worklist & `MachineSummary[]` (From MARK II Audit)

Per [00_mark2_audit.md](00_mark2_audit.md), two small append-only tables in
`ProgramArena` track cross-machine dependencies without keeping bodies in RAM:

```text
WorkItem (16 bytes — flat queue in ProgramArena):
  kind:       u8    // 1=ConstEval, 2=BuildProvider, 3=GenericSpecialization, 4=CheckBody
  state:      u8    // 0=Queued, 1=InProgress, 2=Done
  _pad:       u16
  decl_id:    u32   // target DeclId
  first_arg:  u32   // slice of concrete TypeIds / ConstVals in TypeArg[] (for generics)
  arg_count:  u32

MachineSummary (64 bytes — 1 cache line per checked machine, written once by Pass 3):
  reaches_mask: u64 // inferred + authored service reach bitmask
  crashes_mask: u32 // inferred + authored crash routes (Trap/Abort)
  flags:        u32 // bit0=can_return_normally, bit1=summarized, bit2=is_math_only
  write_frame:  u64 // summary of mutated parameter fields
  ret_lo:       i64 // proved body-derived scalar return lower bound (private helpers)
  ret_hi:       i64 // proved body-derived scalar return upper bound (private helpers)
  frame_bytes:  u32 // measured native frame size (for bare-metal handler stack bounds)
  code_offset:  u32 // byte offset in OutputBuffer (filled by Pass 4)
  _pad:         u64[2]
```

This keeps `Decl[]` and `Type[]` frozen while Pass 2 and Pass 3 queue demanded
generic specializations `(DeclId, TypeArgs[])` and write compact 64-byte
summaries for callees-first checking.

## Two Concrete Design Choices to Settle

1. **Nested machines:** A `machine` can declare nested `machine`s, which never
   capture runtime locals and stay invisible outside their parent.
   - **Option A (Record during Step 1b brace-skip):** While counting braces in
     Step 1b, record each nested `machine` header in `Decl[]` with
     `parent_decl = enclosing_id` and its own `body_span`. Pass 2 then becomes
     one flat loop `for decl_id in 1..decl_count` with no special cases.
   - **Option B (Discover inside Pass 2):** Step 1b skips everything between
     `{` and `}`, and Pass 2 parses nested machines while lowering the parent.
     This keeps Step 1b simpler at the cost of a small local stack in Pass 2.
2. **Name lookup (no caching):** When Pass 2 resolves `|alias|::foo` in a
   target `File`:
   - **Option A (Direct linear scan of `File.first_decl..+decl_count`):** A
     typical `.omg` file has 5–40 declarations. Scanning `file.decl_count`
     contiguous entries (comparing `name_len`, then bytes) stays in L1 cache
     with no extra memory or hash collisions.
   - **Option B (One flat open-addressed hash table in `ProgramArena`):** Build
     `(file_id, name_hash) -> DeclId` once at the end of Step 1b, read-only
     afterward. Add this only if measurements show lookup limits throughput (per
     `/perfaware`, start with Option A).
