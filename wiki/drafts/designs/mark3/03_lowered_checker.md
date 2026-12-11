# Chapter 3: The Lowered-Form Checker (Pass 3)

**Purpose:** Show how Pass 3 verifies one machine's `FlatIR` inside
`ScratchArena` — checking ownership, loans, bounds, arithmetic safety,
contracts, and termination in one fail-closed pass without reading `ScratchAST[]`
or `Tokens[]`.

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## Core Rules (Inherited From MARK II)

1. **One checker, one verdict.** Pass 3 reads only `FlatIR` (`Places[]`,
   `Vals[]`, `Insts[]`, `Blocks[]`) and the frozen `ProgramArena`, returning
   `Verdict::Ok` or `Verdict::Reject { kind, inst_id, src_tok }`.
2. **Fail-closed.** If Pass 3 cannot prove a requirement from known facts, it
   **rejects** the machine. It never weakens a proof or inserts an unchecked
   runtime trap.
3. **Separate storage (`PlaceId`) and values (`ValId`).** Every `ValId` is
   immutable SSA. A later `Store(Place[2], new_val)` updates `PlaceState[2]`
   and invalidates its enclosing aggregate, *never* facts already proved about
   an earlier `ValId` or sibling fields (`Place[3]`).
4. **No AST re-walking, no caching.** Checker tables sit linearly at the tail
   of `ScratchArena` and disappear on `pos = 0`.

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
   - Start each parameter `Place` with `status = Live` and a fresh `ValId`.
   - Give each entry `ValId` the full range of its `TypeId` (`u32` → `[0, 4_294_967_295]`).
   - Assume the machine's `requires` clauses into `Interval[]` and `Zone[]`.
2. **Walk `Insts[]` linearly inside each reachable `Block`:**
   - **`Read(place)` → `Val[value_id]`:**
     - Engine A: check that `place` is `Live` with no conflicting `WriteOnly` or exclusive loan.
     - Engine B: copy `Interval` from `PlaceState[place].current_val` if known, else seed from `place.type_id`.
   - **`Store(place, value)`:**
     - Engine A: check that `place` is mutable and has **zero** active loans (`loan_bits == 0` on `place`, its ancestors, and its descendants).
     - Engine B: set `PlaceState[place].current_val = value`. Clear `current_val` on ancestors (`pair`), keeping sibling fields (`pair.second`) intact.
   - **`Add[Trapping](left_val, right_val)` → `Val[sum_val]`:**
     - Engine B: compute exact sum bounds `[left_min + right_min, left_max + right_max]`.
     - Prove `left_min + right_min >= type.min` and `left_max + right_max <= type.max`, or **Reject (`ArithmeticOverflow`, `inst.src_tok`)**.
   - **`IndexProj(slice, element_index)`:**
     - Engine B: prove `Interval[element_index].lo >= 0` and `Zone[element_index, slice_len] <= -1`, or **Reject (`IndexOutOfBounds`, `inst.src_tok`)**.
   - **`Call(callee, arguments)`:**
     - Engine A: reject overlapping exclusive borrows among `arguments`; invalidate only `callee`'s published write frame under each `@mutable` argument.
     - Engine B: prove each `requires` clause of `callee` against `arguments`, then assume `callee`'s `ensures` clauses on the result `ValId`.
   - **`Branch(condition, true_block, false_block)`:**
     - Copy `Interval[]` and `Zone[]` to `true_block` (tightened by `condition == true`) and `false_block` (tightened by `condition == false`). At joins, take the conservative hull (`min(lower)`, `max(upper)`, `max(zone[row, column])`).
   - **`Return(value)`:**
     - Engine A: verify no loan of local storage escapes in `value`, and every linear value was consumed or dropped.
     - Engine B: prove every `ensures` postcondition of the current machine.

## Cross-Machine Rules & Full-Spec Proof Kernel (From MARK II Audit)

Per [00_mark2_audit.md](00_mark2_audit.md), two mechanisms sit beside Engines A
and B:

1. **Callees-First (SCC) Order + `MachineSummary[]`:**
   - Private helpers in the same package can omit `requires`/`ensures` and let
     callers use their body-derived result bounds, `reaches`, `crashes`, and
     write-frames.
   - Pass 3 checks machines in callees-first topological order (grouping
     mutually recursive machines into SCCs for `terminates by` ranking) and
     writes one 64-byte `MachineSummary` per machine into `ProgramArena`.
     Callers read only that summary, never the callee's body.
2. **Mathematical Stratum & Proof Kernel (Full MARK III `omega1` Only):**
   - Self-referential math data (`Nat`, `Seq<Element>`, indexed families like
     `Vector<Length, Total>`, and quotients `Rep % rel`) have no runtime
     storage and never reach Pass 4 emission.
   - Full MARK III (`omega1`) checks their laws by induction and rewriting in
     its proof kernel (predicative sMLTT: `Id`, `W`, quotients).
   - **Gen-0's Bootstrap Subset needs no proof kernel:** `source-mark3/` uses
     only flat runtime data and scalar contracts, keeping Gen-0 small while
     `omega1` implements the full spec.

## Positive / Negative Twin: `add_pair`

- **Negative twin (no `requires`):**
  - `Val[1]` (`pair.first`) has `Interval = [0, 4_294_967_295]`.
  - `Val[2]` (`pair.second`) has `Interval = [0, 4_294_967_295]`.
  - At `Inst[3]: Add[Trap](Val[1], Val[2])`: `left_max + right_max = 8_589_934_590 > 4_294_967_295` → **REJECTED at `tok=4` (`+`)**.
- **Positive twin (`requires pair.first <= 1000, pair.second <= 1000`):**
  - Entry `requires` tightens `Val[1]` → `[0, 1000]` and `Val[2]` → `[0, 1000]`.
  - At `Inst[3]: Add[Trap](Val[1], Val[2])`: `left_max + right_max = 2000 <= 4_294_967_295` → **PROVED**. `Val[3]` gets `Interval = [0, 2000]`.
  - `Inst[4]: Return(Val[3])` → **`Verdict::Ok`** → proceed to Pass 4.

## Profiling & Testing Hook for Pass 3

- **Test:** Feed `(frozen ProgramArena, FlatIR)` directly to `check_machine`,
  including **mutated/synthetic `FlatIR`** (such as dropping a `requires` or
  injecting an overlapping `@mutable` loan), to verify every refusal path
  without the parser.
- **Profile:** Repetition-test `check_machine` over `ScratchArena`, recording
  `cycles/inst`, `cycles/obligation`, and `zone_matrix_bytes` (watching for L1
  32 KiB spills on large machines).
