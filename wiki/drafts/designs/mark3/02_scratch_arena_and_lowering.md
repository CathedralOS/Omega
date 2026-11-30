# Chapter 2: Scratch Arena & Direct Lowering (One Machine at a Time)

**Purpose:** Define how Pass 2 takes a single `DeclId` (a `machine`) from the
frozen `ProgramArena`, parses its `body_span` into a tiny ephemeral scratch
tree, resolves names and types on the fly, and emits a flat, explicit **Lowered
IR (Terminal Psi)** — all inside `ScratchArena`, with zero heap allocations and
zero intermediate whole-program trees.

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## Why We Collapse 4 MARK II Stages Into 1 Pass

In MARK II (`source-rust/`), a machine body walks through four separate tree
representations before lowering:

`Tokens → SyntaxTree → SymbolResolvedTree → TypedTree → PreparedTypedTree → LoweredIR`

Each boundary allocates another parallel table, copies spans/IDs, and requires
another walker. In MARK III, because `ProgramArena` already holds every
declaration signature and resolved `TypeId` from Pass 1, **one machine body
only needs two ephemeral forms inside `ScratchArena`**:

1. **`ScratchAST[]`** — flat array of syntax nodes for *this one machine*.
2. **`FlatIR`** (`Blocks[]`, `Insts[]`, `Places[]`, `Vals[]`) — the explicit,
   target-neutral lowered form (Terminal Psi) that Pass 3 checks and Pass 4
   emits.

Once `FlatIR` is built for this machine, `ScratchAST[]` and `Tokens[]` are
dead. After Pass 3 checks `FlatIR` and Pass 4 emits its bytes, `ScratchArena.pos
= 0` wipes everything in 1 instruction.

## Inside `ScratchArena` (Linear Bump Layout)

```text
SCRATCH ARENA (reused for every machine; stays hot in L1/L2 cache)
┌──────────────┬──────────────┬───────────────────────────────────────┬───────────────┐
│ 1. Tokens[]  │ 2. AstNode[] │ 3. FlatIR: Blocks[], Insts[],         │ 4. Pass 3     │
│ (12 B/tok)   │ (24 B/node)  │    Places[], Vals[], LocalScope[]     │ Checker State │
└──────────────┴──────────────┴───────────────────────────────────────┴───────────────┘
▲              ▲              ▲                                       ▲               ▲
0            tok_end        ast_end                                 ir_end          pos
                                                                      └── reset to 0 ─┘
```

## The Lowering Dataflow

```mermaid
flowchart LR
    PA["Frozen ProgramArena<br/>Decl[id].body_span<br/>File[], Import[], Type[]"]
    TOK["1. Tokens[]<br/>(lex body_span only)"]
    AST["2. ScratchAST[]<br/>(flat 24 B nodes,<br/>+ local nested-machine headers)"]
    TYPE["2b. Bidirectional Typing<br/>(NodeType[] in ScratchArena:<br/>anonymous landing, overloads, generics)"]
    SCOPE["LocalScope[]<br/>(flat stack of locals,<br/>params, pattern binders)"]
    IR["3. FlatIR (Terminal Psi)<br/>Blocks[] + Insts[]<br/>Places[] + Vals[]"]

    PA -->|"body_span"| TOK
    TOK -->|"Parse"| AST
    AST -->|"Top-down expected types<br/>+ bottom-up inference"| TYPE
    TYPE -->|"Emit explicit places/vals/ops"| IR
    PA -.->|"read-only lookup"| TYPE
    PA -.->|"read-only lookup"| IR
    SCOPE <-->|"push/pop lexical frame"| IR
```

> **Why `2b` (Bidirectional Typing on `ScratchAST[]`) cannot be skipped:**
> Omega has anonymous integer/float expressions (`let x: u8 = 7 / 2 * 2`),
> overloaded machines, and generic type inference. The destination type must
> flow *top-down* into `ScratchAST[]` (stored in a tiny per-machine
> `NodeType[N]` array in `ScratchArena`) before `FlatIR` instructions are
> emitted. What MARK III eliminates is keeping 305 files' `TypedTree`s alive in
> RAM at once — not the typing step itself. Similarly, any nested machines
> inside this body have their sibling headers scanned first so forward calls
> within the same parent work.

## Exact POD Structs (ZII: `0 = none` Everywhere)

### 1. `Token` (12 bytes)
```text
Token (12 bytes):
  kind:  u16   // 0=Eof, keywords, ident, int_lit, punctuation...
  flags: u16   // whitespace/newline/escape flags
  start: u32   // byte offset into ProgramArena.src_bytes
  len:   u32   // byte length
```

### 2. `AstNode` (24 bytes — ~2.6 per cache line)
```text
AstNode (24 bytes):
  kind:  u8    // 0=None, Let, Assign, Transition, Arm, Call, Field, BinOp, Lit, Ident, Construct...
  op:    u8    // sub-kind (e.g., Add, Sub, Eq, Borrow, MutBorrow)
  flags: u16   // mutable, suspend, block, acknowledged, etc.
  tok:   u32   // primary Token index (exact source span for diagnostics!)
  a:     u32   // child 1 (AstId) or first_child in ChildList[]
  b:     u32   // child 2 (AstId) or child_count
  c:     u32   // extra (type AstId, target AstId, or literal slot)
  _pad:  u32
```

### 3. `FlatIR` — Explicit Values, Places, Operations, Basic Blocks

This is the core data model from [check_on_lowered_form.md](../check_on_lowered_form.md),
represented as four flat POD arrays:

```text
Place (16 bytes — 4 per cache line):
  kind:       u8    // 0=None, 1=Param, 2=Local, 3=FieldProj, 4=IndexProj, 5=Deref
  flags:      u8    // bit0=mutable, bit1=write_only, bit2=borrowed
  _pad:       u16
  base_place: u32   // parent PlaceId (0 for root Param/Local)
  index_or_field: u32 // field_index (for FieldProj) OR captured ValId (for IndexProj!)
  type_id:    u32   // resolved TypeId in ProgramArena.Type[]

Val (16 bytes — 4 per cache line):
  kind:       u8    // 0=None, 1=ConstInt, 2=ReadPlace, 3=OpResult, 4=CallResult, 5=Borrow
  flags:      u8
  _pad:       u16
  type_id:    u32   // resolved TypeId (every value knows its exact type!)
  def_inst:   u32   // InstId that produced this value (0 = entry param/const)
  src_tok:    u32   // Token index for diagnostics

Inst (32 bytes — 2 per cache line):
  op:         u8    // 0=Nop, Read, Store, Add, Sub, Mul, Div, Cmp, Construct,
                    // Borrow, Call, Drop, Assert, Branch, Switch, Return, Crash
  flags:      u8    // arithmetic policy (Trapping/Wrapping/Saturating), suspend/block
  _pad:       u16
  dst:        u32   // ValId or PlaceId produced/written
  arg0:       u32   // ValId, PlaceId, or DeclId (callee)
  arg1:       u32   // ValId, BlockId, or first_arg in ArgList[]
  arg2:       u32   // BlockId (false branch), arg_count, or extra
  src_tok:    u32   // exact source Token for error reporting

Block (16 bytes — 4 per cache line):
  first_inst: u32   // contiguous slice into Insts[]
  inst_count: u32
  term_inst:  u32   // terminating InstId (Branch / Switch / Return / Crash)
  flags:      u32   // loop header, reachable, etc.
```

## Why This Representation Makes Pass 3 (Checking) Simple

1. **Evaluation order is already fixed.** `Insts[]` is a flat linear sequence.
   In `a[i] = f(@mutable i)`, `IndexProj` captures `i`'s `ValId` *before* `f`
   runs — Pass 3 never has to guess evaluation order from an AST.
2. **Storage (`PlaceId`) and Values (`ValId`) are separate.** Reading `p.a`
   creates `Val[1] = Read(Place[2])`. A later write to `Place[2]` updates what
   `Place[2]` holds, *never* what `Val[1]` was. Snapshots happen for free!
3. **Every `Inst` knows its exact `src_tok` and `TypeId`.** Diagnostics point
   to the exact source byte without keeping the AST alive.
4. **No hidden recursion.** The parser uses an explicit small stack in
   `ScratchArena`, and lowering walks `ScratchAST` linearly. Stack depth is
   strictly O(1) — critical for bootstrap hosts with tiny call stacks.

## Concrete Trace: `add_pair(p: Pair) -> u32 { p.a + p.b }`

- **Input:** `Decl[2].body_span = {82, 17}` (`{ p.a + p.b }`), `Param[1] = p: Type[2] (Pair)`.
- **Places created:**
  - `Place[1]` = `Param(0)` (`p`, `Type[2] Pair`)
  - `Place[2]` = `FieldProj(base=Place[1], field=0)` (`p.a`, `Type[1] u32`)
  - `Place[3]` = `FieldProj(base=Place[1], field=1)` (`p.b`, `Type[1] u32`)
- **Instructions emitted into `Block[1]`:**
  1. `Inst[1]`: `Val[1] = Read(Place[2])` (`p.a`, `u32`)
  2. `Inst[2]`: `Val[2] = Read(Place[3])` (`p.b`, `u32`)
  3. `Inst[3]`: `Val[3] = Add[Trapping](Val[1], Val[2])` (`u32`) — *this single instruction tells Pass 3 to prove `Val[1] + Val[2] <= u32::MAX`!*
  4. `Inst[4]`: `Return(Val[3])`
- **Total `ScratchArena` used:** ~760 bytes (~2.3% of L1d cache).

## Handling the Two Tricky Cases Cleanly

- **Anonymous integer/float literals (exact rational folding):** During lowering
  of a constant expression tree (like `7 / 2 * 2`), evaluate exact rationals
  using a tiny stack value, then emit one `ConstInt` `Val` at its landing
  `TypeId` (checking integrality & range right there).
- **Compile-time `const` / array extents:** Lowered through the *exact same*
  `lower_machine` path into `FlatIR` and evaluated by the Psi interpreter when
  demanded — no second expression evaluator.

## Profiling & Testing Hook for Pass 2

- **Test:** Feed `(frozen ProgramArena, DeclId)` → dump `Places[]`, `Vals[]`,
  `Blocks[]`, `Insts[]` and compare against spec / MARK II Terminal Psi.
- **Profile:** Repetition-test `lower_machine` over a hot `ScratchArena` (reset
  `pos = 0` per iteration) and record `cycles/source_byte` and
  `peak ScratchArena.pos`.
