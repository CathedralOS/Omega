# Chapter 3: The Lowered-Form Checker (Pass 3)

**Purpose:** Define how Pass 3 verifies one machine's `FlatIR` inside
`ScratchArena` — checking ownership, loans, bounds, arithmetic safety,
contracts, and termination in a single fail-closed pass without ever touching
`ScratchAST[]` or `Tokens[]`.

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## Core Rules (Inherited From MARK II)

1. **One checker, one verdict.** Pass 3 runs strictly on `FlatIR` (`Places[]`,
   `Vals[]`, `Insts[]`, `Blocks[]`) + frozen `ProgramArena`. It returns either
   `Verdict::Ok` or `Verdict::Reject { kind, inst_id, src_tok }`.
2. **Fail-closed.** If an obligation cannot be proved from known facts, **reject**.
   Never silently weaken a check or fall back to an unchecked runtime trap.
3. **Storage (`PlaceId`) and Values (`ValId`) stay separate.** Every `ValId` is
   immutable SSA. A later `Store(Place[2], new_val)` updates `PlaceState[2]`
   (and invalidates its enclosing aggregate), *never* the facts already proved
   about an earlier `ValId`, and *never* sibling fields (`Place[3]`).
4. **No AST re-walking, no caching.** All checker working tables live linearly
   at the tail of `ScratchArena` and vanish on `pos = 0`.

## Two Flat Sub-Engines Inside `ScratchArena`

```mermaid
flowchart LR
    IR["FlatIR (in ScratchArena)<br/>Blocks[], Insts[], Places[], Vals[]"]
    PA["Frozen ProgramArena<br/>Decl.clauses (requires/ensures)<br/>Type[] ranges"]

    subgraph Pass3["Pass 3: Lowered-Form Checker (tail of ScratchArena)"]
        direction TB
        OWN["Engine A: Ownership & Loans<br/>PlaceState[P] (16 B) + Loan[L] (16 B)<br/>moves, writes, overlaps, escapes"]
        FACTS["Engine B: Intervals & Zone Matrix<br/>Interval[V] (24 B) + Zone[N×N] (i64)<br/>bounds, overflow, div0, contracts, ranking"]
    end

    VERDICT["Verdict<br/>OK → Pass 4 (Emit)<br/>Reject(kind, tok) → Stop"]

    IR --> OWN
    IR --> FACTS
    PA -.->|"read-only contracts & ranges"| FACTS
    OWN --> VERDICT
    FACTS --> VERDICT
```

## Exact POD Structs (ZII: `0 = none`)

### Engine A: Ownership & Loan Tables
```text
PlaceState (16 bytes — 4 per cache line, indexed by PlaceId):
  status:      u8    // 0=Uninit, 1=Live, 2=Moved, 3=PartiallyMoved
  flags:       u8    // bit0=mutable, bit1=write_only
  _pad:        u16
  current_val: u32   // ValId currently stored in this place (0 = unknown/clobbered)
  loan_bits:   u64   // bitmask of active LoanIds touching this place (fast O(1) conflict check!)

Loan (16 bytes — 4 per cache line):
  kind:        u8    // 0=None, 1=Shared, 2=Mutable, 3=WriteOnly
  active:      u8    // 1=live, 0=released
  _pad:        u16
  place_id:    u32   // exact borrowed PlaceId (e.g. Place[2] = p.a)
  root_place:  u32   // backing root PlaceId (for escape & ancestor overlap checks)
  origin_inst: u32   // InstId that created this loan
```

> **Why `loan_bits: u64` is fast:** Most machines have fewer than 64
> simultaneously live loans. Checking whether a `Read` or `Store` conflicts
> with an active exclusive loan is a single bitwise `&` in a CPU register!

### Engine B: Intervals + Difference-Bound Zone Matrix
```text
Interval (24 bytes — indexed by ValId):
  lo:    i64   // lower bound (exact, or clamped + flag for u64 > i64::MAX)
  hi:    i64   // upper bound
  flags: u32   // bit0=valid, bit1=unsigned_high_bit, bit2=exact_const
  _pad:  u32

Zone (flat N × N array of i64 in ScratchArena):
  // Entry zone[i * N + j] = c  means:  subject[i] - subject[j] <= c
  // Subject 0 is always the constant zero (0), so:
  //   zone[i * N + 0] = hi   means  subject[i] <= hi
  //   zone[0 * N + i] = -lo  means  subject[i] >= lo
  //   zone[i * N + j] = -1   means  subject[i] < subject[j]   (e.g., idx < slice.len!)
```

> **Cache footprint:** A machine with 16 integer subjects needs a `16 × 16 × 8 B`
> = **2,048-byte** zone matrix (32 cache lines — fits easily inside 32 KiB L1d!).

## Step-by-Step Execution Over `Blocks[]` (Forward Dataflow)

1. **Seed entry state (`Block[1]`):**
   - Each parameter `Place` starts `status = Live` with a fresh entry `ValId`.
   - Each entry `ValId` gets its `TypeId`'s carrier interval (`u32` → `[0, 4_294_967_295]`).
   - Assume the machine's own `requires` clauses into `Interval[]` and `Zone[]`.
2. **Walk `Insts[]` linearly inside each reachable `Block`:**
   - **`Read(place)` → `Val[v]`:**
     - Engine A: Verify `place` is `Live` and has no conflicting `WriteOnly` / incompatible exclusive loan.
     - Engine B: Copy `Interval` from `PlaceState[place].current_val` (if known) to `Val[v]`, else seed from `place.type_id`.
   - **`Store(place, val)`:**
     - Engine A: Verify `place` is mutable and has **zero** active loans (`loan_bits == 0` on `place`, its ancestors, and its descendants).
     - Engine B: Set `PlaceState[place].current_val = val`. Clear `current_val` on ancestors (`p`), **keep** sibling fields (`p.b`) intact!
   - **`Add[Trapping](v1, v2)` → `Val[v3]`:**
     - Engine B: Compute exact sum bounds `[lo1 + lo2, hi1 + hi2]`.
     - **Obligation:** Must prove `lo1 + lo2 >= type.min` AND `hi1 + hi2 <= type.max`. If not → **Reject (`ArithmeticOverflow`, `inst.src_tok`)**.
   - **`IndexProj(slice, idx)`:**
     - Engine B: Must prove `Interval[idx].lo >= 0` AND `Zone[idx, slice_len] <= -1`. If not → **Reject (`IndexOutOfBounds`, `inst.src_tok`)**.
   - **`Call(callee, args)`:**
     - Engine A: Verify no overlapping exclusive borrows among `args`; invalidate only `callee`'s published write frame below each `@mutable` arg.
     - Engine B: Prove every `requires` clause of `callee` against `args`; assume `callee`'s `ensures` clauses on the result `ValId`.
   - **`Branch(cond, true_blk, false_blk)`:**
     - Clone the small `Interval[]` + `Zone[]` state onto `true_blk` (tightened by `cond == true`) and `false_blk` (tightened by `cond == false`). At block joins, take the conservative hull (`min(lo)`, `max(hi)`, `max(zone[i,j])`).
   - **`Return(val)`:**
     - Engine A: Verify no loan of local storage escapes in `val`, and all linear values are consumed/dropped.
     - Engine B: Prove every `ensures` postcondition of the current machine.

## Cross-Machine Rules & Full-Spec Proof Kernel (From MARK II Audit)

Per [00_mark2_audit.md](00_mark2_audit.md), two requirements sit alongside
Engines A and B:

1. **Callees-First (SCC) Order + `MachineSummary[]`:**
   - Private helpers in the same package can omit `requires`/`ensures` and let
     callers rely on their body-derived result bounds, `reaches`, `crashes`,
     and write-frames.
   - Pass 3 checks machines in callees-first topological order (grouping
     mutually recursive machines into SCCs for `terminates by` ranking) and
     writes one 64-byte `MachineSummary` per machine into `ProgramArena`.
     Callers read only that summary — never the callee's body.
2. **Mathematical Stratum & Proof Kernel (Full MARK III `omega1` Only):**
   - Self-referential mathematical data (`Nat`, `Seq<T>`, indexed families like
     `Vector<Length, Total>`, and quotients `Rep % rel`) have no runtime
     storage and are never sent to Pass 4 emission.
   - Full MARK III (`omega1`) checks their laws by induction/rewriting inside
     its proof kernel (predicative sMLTT: `Id`, `W`, quotients).
   - **Gen-0 Bootstrap Subset does not need the proof kernel** — `source-mark3/`
     uses only flat runtime data and scalar contracts — so Gen-0 stays tiny
     while `omega1` implements the complete spec.

## Positive / Negative Twin: `add_pair`

- **Negative twin (no `requires`):**
  - `Val[1]` (`p.a`) has `Interval = [0, 4_294_967_295]`.
  - `Val[2]` (`p.b`) has `Interval = [0, 4_294_967_295]`.
  - At `Inst[3]: Add[Trap](Val[1], Val[2])`: `hi1 + hi2 = 8_589_934_590 > 4_294_967_295` → **REJECTED at `tok=4` (`+`)!**
- **Positive twin (`requires p.a <= 1000, p.b <= 1000`):**
  - Entry `requires` tightens `Val[1]` → `[0, 1000]` and `Val[2]` → `[0, 1000]`.
  - At `Inst[3]: Add[Trap](Val[1], Val[2])`: `hi1 + hi2 = 2000 <= 4_294_967_295` → **PROVED!** `Val[3]` gets `Interval = [0, 2000]`.
  - `Inst[4]: Return(Val[3])` → **`Verdict::Ok`** → hand off to Pass 4!

## Profiling & Testing Hook for Pass 3

- **Test:** Feed `(frozen ProgramArena, FlatIR)` directly to `check_machine` —
  including **mutated/synthetic `FlatIR`** (e.g., removing a `requires` or
  injecting an overlapping `@mutable` loan) to verify every refusal path
  independently of the parser.
- **Profile:** Repetition-test `check_machine` over `ScratchArena`, recording
  `cycles/inst`, `cycles/obligation`, and `zone_matrix_bytes` (watching for L1
  32 KiB spill on huge machines).
