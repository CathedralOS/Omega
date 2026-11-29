# MARK III Tier 1 Implementation Blueprints (D10 + D3, and D9)

**Date:** 2026-11-28
**Governing Spec:** `wiki/spec/terminal-psi/control_flow.md`, `wiki/spec/language/expressions.md`, `wiki/spec/layouts/plans.md`, `wiki/spec/language/numeric_values.md`

---

## Blueprint 1: D10 (General CFG + Join Merges) + D3 (Precedence Climbing + Short-Circuit `&&`/`||` + Lazy `match`)

### 1. `arena/flat_ir.omg` Additions & Invariants
- **`OP_JUMP` (opcode `12`)** is already defined (`arg0 = target BlockId`). No new opcode is required for control joins.
- **Value-producing joins (`&&`, `||`, lazy `match`)** use a compiler-generated mutable temp `Place` (`PLACE_LOCAL`, `mutable_flag: 1`, `name_start: 0, name_len: 0`) + `OP_STORE` on each arm + `OP_READ` in the join block.
  - Zero phi tables needed; `emit.omg` already lowers `OP_STORE`/`OP_READ` cleanly.
  - `check.omg` already falls back to `place_lo`/`place_hi` on `OP_READ` when `place_val[slot] == 0`.
- **Track open block on `FlatIR`**:
  ```omega
  cur_blk: u64;       // Active BlockId being appended to (0 if closed).
  cur_blk_start: u64; // First InstId of cur_blk (ir.inst_count + 1 when opened).
  ```
  Reset both to `0` in `reset_flat_ir`.
- **Strict Topological DAG Invariant (zero RPO pass, zero worklist)**:
  - Pass 2 always allocates each target block *after* its predecessors (`target_blk > cur_blk`) by emitting `OP_BRANCH`/`OP_JUMP` with placeholder `0` and patching `ir.insts[idx].arg0` / `arg1` / `imm` once the target block is opened.
  - Every block's instructions remain a contiguous slice `[first_inst .. first_inst + inst_count)` in `ir.insts[]`, and `1..=ir.block_count` is already reverse-postorder.

### 2. `pass3_check/check.omg` General DAG-CFG + Meet Algorithm
- **Prerequisite fix (exact per-slot bounds)**:
  - In `check_store_inst::apply_store`, `check_field_write_inst::apply_fw`, and `bind_read_place`, mirror the stored/tightened `ValId` bounds into `cs.place_lo[slot] = cs.val_lo[vid]; cs.place_hi[slot] = cs.val_hi[vid];` (using `place_slot(ir, pid)` in `bind_read_place` too).
- **Extend `BlockOutcome`**:
  - `TERM_FALLTHROUGH = 0`, `TERM_BRANCH = 1`, `TERM_JUMP = 2` (replacing `branched: bool` with `term_kind: u8`).
- **Per-block incoming state table**:
  ```omega
  data CfgStates {
      in_state: [CheckState; 16]; // Indexed by BlockId 1..=15.
      reached: [u8; 16];          // 1 if >= 1 predecessor merged into block.
  }
  ```
- **Forward topological walk in `check_machine` (single 2-state loop `blk_id = 1..=ir.block_count`)**:
  1. Seed `cfg.in_state[1]` via `seed_places`; set `cfg.reached[1] = 1`.
  2. For `blk_id = 1 ..= ir.block_count`:
     - If `cfg.reached[blk_id] == 0`, skip.
     - `copy_check_state(@cfg.in_state[blk_id], cs)`; run `check_linear_block(prog, ir, blk_id, cs)`.
     - `TERM_FALLTHROUGH`: continue.
     - `TERM_JUMP`: enforce `res.true_blk > blk_id && res.true_blk <= ir.block_count`; call `merge_into_block(@mutable cfg, res.true_blk, cs)`.
     - `TERM_BRANCH`: enforce both targets `> blk_id && <= ir.block_count`; copy `cs` to `alt_cs`, tighten true -> merge `true_blk`, restore `alt_cs`, tighten false -> merge `false_blk`.
- **`merge_into_block(cfg, target, incoming)`** (all 2-state loops):
  - First arrival: `copy_check_state`; `cfg.reached[target] = 1`.
  - Subsequent arrival: intersect `place_live`, keep `place_val` only if equal (else `0`), interval hull `[min, max]` on `place_lo`/`place_hi` and `val_lo`/`val_hi` (intersect `val_known`), keep `slice_len_val` only if equal (else `0`), conservative loans (`max(loan_shared)`, `or(loan_mut)`), intersect `rel_lhs < rel_rhs`.

### 3. `pass2_lower/lower.omg` Pratt Parser + Short-Circuit `&&`/`||` + Lazy `match`
- **Precedence table** (matches `wiki/spec/language/expressions.md`):
  - `1`: `||` (left, short-circuit CFG)
  - `2`: `&&` (left, short-circuit CFG)
  - `3`: `==`, `!=`, `<`, `<=`, `>`, `>=` (**non-assoc** — reject `a < b < c`)
  - `4`: `|` (left)
  - `5`: `&` (left)
  - `6`: `<<`, `>>` (left)
  - `7`: `+`, `-` (left)
  - `8`: `*`, `/`, `%` (left)
  - Prefix (`!`, `-`, `@`, `@mutable`, `$`): tighter than `*`, looser than postfix `.`/`[]`/`()`/`as`.
  - Postfix (`.field`, `[idx]`, `(args)`, `as Type`/`as +/-Domain`): tightest.
- **2-state loop + recursion guard**: `lower_expr_bp(..., min_bp: u8, depth: u64)` requires `depth < 32`.
- **Short-circuit `&&`/`||` & lazy `match`**: lower using `OP_BRANCH` + `OP_JUMP` + temp mutable `Place` (`OP_STORE` per arm, `OP_READ` in join block).

### 4. `pass4_emit/emit.omg` Changes
- Add `emit_jump(out, target_blk)` emitting `0xE9 rel32` with `FIXUP_BLOCK`, wired into `OP_JUMP`.
- Bump `OutputBuffer.bytes` to `[u8; 2048]` and `fixups` to `[Fixup; 64]` if needed.

---

## Blueprint 2: D9 (Interned `Type[]` Table + Signed Ints + Real `size_of`/`align_of` Layouts)

### 1. Interned `TypeEntry` Table in `arena/program.omg`
- Kinds: `TYK_NONE=0`, `TYK_PRIM=1`, `TYK_ARRAY=2`, `TYK_SLICE=3`, `TYK_BORROW=4`, `TYK_RECORD=5`, `TYK_SUM=6`.
- Flags: `TYF_SIGNED=1`, `TYF_WRAP=2`, `TYF_MUT=4`, `TYF_BOOL=8`, `TYF_UNIT=16`.
- `TypeEntry [copy] { kind: u8; flags: u8; elem_ty: u16; decl_id: u64; array_len: u64; bit_width: u64; byte_size: u64; align: u64; }`.
- `ProgramArena` adds `types: [TypeEntry; 128]; type_count: u64;`; `Decl` adds `align: u64;`.
- Pre-seeded builtin IDs `1..=16` (preserving `1..=12`, adding `TY_I8=13`, `TY_I16=14`, `TY_I32=15`, `TY_I64=16`); dynamic interned types at `17..=127`.
- `resolve_layouts`: real `align_up` for records, arrays, slices `(16, 8)`, borrows `(8, 8)`, and sums; `size_of`/`align_of` lower to `OP_CONST_INT(TY_U64, ...)`.

### 2. Low-Address Frame Layout & Width-Aware `emit.omg`
- Replace `Place.slot_offset` with `Place.byte_offset` (`end_off = align_up(ir.frame_bytes + size, align)` -> lowest address `[rbp - end_off]`).
- Field `f` at `[rbp - (p.byte_offset - f_off)]`; `@place` = `lea rax, [rbp - p.byte_offset]`; array indexing uses positive SIB `[rbp - base + i * E]` (no `neg rcx`).
- Width-aware loads (`movzx`/`movsx`/`mov`/`movsxd`) and stores (`1B`/`2B`/`4B`/`8B`), plus signed `setl`/`setle`, `cqo + idiv`, and `sar`.

### 3. Sign-Magnitude Signed Intervals in `CheckState`
- Add `place_lo_neg: [u8; 64]; place_hi_neg: [u8; 64]; val_lo_neg: [u8; 128]; val_hi_neg: [u8; 128];` (ZII = 0 = nonnegative).
- Canonical invariant: `neg == 1 => mag > 0`. Exact range `[-2^63, 2^64 - 1]`.
- Pure `u64` helpers `sm_le`, `sm_min`, `sm_max`, `sm_neg`, `sm_add_checked` (subtraction = `sm_add_checked(a, sm_neg(b))`).
- Signed division/modulo proves `0` not in `[lo1, hi1]` AND `!(MIN / -1)`; signed indexing/shifts prove `idx_lo_neg == 0`.
