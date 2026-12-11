# Chapter 2: Scratch Arena & Direct Lowering (One Machine at a Time)

**Purpose:** Show how Pass 2 reads one `DeclId` (a `machine`) from the frozen
`ProgramArena`, parses its `body_span` into a small scratch tree, resolves names
and types in place, and writes flat **Lowered IR (Terminal Psi)** inside
`ScratchArena` with no heap allocations and no whole-program trees.

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## Why We Collapse 4 MARK II Stages Into 1 Pass

MARK II (`source-rust/`) moves each machine body through four separate trees
before lowering:

`Tokens → SyntaxTree → SymbolResolvedTree → TypedTree → PreparedTypedTree → LoweredIR`

Each handoff allocates parallel tables, copies spans and IDs, and adds another
walker. Because `ProgramArena` already holds every declaration signature and
resolved `TypeId` from Pass 1, **MARK III keeps only two short-lived forms per
machine inside `ScratchArena`**:

1. **`ScratchAST[]`** — a flat array of syntax nodes for *this machine*.
2. **`FlatIR`** (`Blocks[]`, `Insts[]`, `Places[]`, `Vals[]`) — the explicit,
   target-neutral lowered form (Terminal Psi) that Pass 3 checks and Pass 4
   emits.

Once Pass 2 builds `FlatIR`, `ScratchAST[]` and `Tokens[]` are dead. After Pass
3 checks `FlatIR` and Pass 4 emits bytes, `ScratchArena.pos = 0` clears
everything in one instruction.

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

> **Why `2b` (Bidirectional Typing on `ScratchAST[]`) stays:** Omega supports
> anonymous integer and float expressions (`let x: u8 = 7 / 2 * 2`), overloaded
> machines, and generic type inference. Expected types must flow *top-down* into
> `ScratchAST[]` (stored in a small per-machine `NodeType[N]` array in
> `ScratchArena`) before Pass 2 emits `FlatIR`. MARK III avoids keeping 305
> files' `TypedTree`s in RAM at once, not the typing step itself. Pass 2 also
> scans nested-machine sibling headers first so forward calls within a parent
> resolve.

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

1. **Fixed evaluation order.** `Insts[]` is a linear sequence. In
   `elements[entry_index] = update(@mutable entry_index)`, `IndexProj` captures `entry_index`'s `ValId` *before* `update` runs,
   so Pass 3 never reconstructs evaluation order from an AST.
2. **Separate storage (`PlaceId`) and values (`ValId`).** Reading `pair.first` creates
   `Val[1] = Read(Place[2])`. A later write to `Place[2]` changes what
   `Place[2]` holds without changing `Val[1]`, giving snapshots for free.
3. **Exact source locations on every `Inst`.** Each `Inst` stores its `src_tok`
   and `TypeId`, so diagnostics point to the exact source byte after the AST is
   gone.
4. **No hidden recursion.** The parser uses an explicit stack in `ScratchArena`,
   and lowering walks `ScratchAST` linearly. Call-stack depth stays O(1), which
   matters on bootstrap hosts with small stacks.

## Concrete Trace: `add_pair(pair: Pair) -> u32 { pair.first + pair.second }`

- **Input:** `Decl[2].body_span = {82, 17}` (`{ pair.first + pair.second }`), `Param[1] = pair: Type[2] (Pair)`.
- **Places created:**
  - `Place[1]` = `Param(0)` (`pair`, `Type[2] Pair`)
  - `Place[2]` = `FieldProj(base=Place[1], field=0)` (`pair.first`, `Type[1] u32`)
  - `Place[3]` = `FieldProj(base=Place[1], field=1)` (`pair.second`, `Type[1] u32`)
- **Instructions emitted into `Block[1]`:**
  1. `Inst[1]`: `Val[1] = Read(Place[2])` (`pair.first`, `u32`)
  2. `Inst[2]`: `Val[2] = Read(Place[3])` (`pair.second`, `u32`)
  3. `Inst[3]`: `Val[3] = Add[Trapping](Val[1], Val[2])` (`u32`) — tells Pass 3 to prove `Val[1] + Val[2] <= u32::MAX`.
  4. `Inst[4]`: `Return(Val[3])`
- **Total `ScratchArena` used:** ~760 bytes (~2.3% of L1d cache).

## Handling the Two Tricky Cases Cleanly

- **Anonymous integer/float literals (exact rational folding):** Fold constant
  expressions like `7 / 2 * 2` as exact rationals on the stack, then check
  integrality and range and emit one `ConstInt` `Val` at the landing `TypeId`.
- **Compile-time `const` / array extents:** Run them through the same
  `lower_machine` path into `FlatIR` and execute them on the Psi interpreter —
  no second expression evaluator.

## Profiling & Testing Hook for Pass 2

- **Test:** Feed `(frozen ProgramArena, DeclId)` to Pass 2, dump `Places[]`,
  `Vals[]`, `Blocks[]`, `Insts[]`, and compare with the spec or MARK II Terminal
  Psi.
- **Profile:** Repetition-test `lower_machine` on a hot `ScratchArena` (resetting
  `pos = 0` each run) and record `cycles/source_byte` and
  `peak ScratchArena.pos`.
