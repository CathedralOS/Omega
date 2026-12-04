# MARK III Tier 1 Implementation Blueprints (D10 + D3, and D9)

**Date:** 2026-11-28
**Governing Spec:** `wiki/spec/terminal-psi/control_flow.md`, `wiki/spec/language/expressions.md`, `wiki/spec/layouts/plans.md`, `wiki/spec/language/numeric_values.md`

---

## Blueprint 1: D10 (General CFG + Join Merges) + D3 (Precedence Climbing + Short-Circuit `&&`/`||` + Lazy `match`)

### 1. `arena/flat_ir.omg` Additions & Invariants
- **`OP_JUMP` (opcode `12`)** already exists (`arg0 = target BlockId`); control joins need no new opcode.
- **Value-producing joins (`&&`, `||`, lazy `match`)** allocate a mutable temp `Place` (`PLACE_LOCAL`, `mutable_flag: 1`, `name_start: 0, name_len: 0`), `OP_STORE` per arm, and `OP_READ` at join.
  - No phi tables; `emit.omg` lowers `OP_STORE`/`OP_READ`.
  - `check.omg` falls back to `place_lo`/`place_hi` on `OP_READ` when `place_val[slot] == 0`.
- **Track open block on `FlatIR`**:
  ```omega
  cur_blk: u64;       // Active BlockId being appended to (0 if closed).
  cur_blk_start: u64; // First InstId of cur_blk (ir.inst_count + 1 when opened).
  ```
  Reset both to `0` in `reset_flat_ir`.
- **Strict Topological DAG Invariant (no RPO pass, no worklist)**:
  - Pass 2 allocates targets *after* predecessors (`target_blk > cur_blk`): emit `OP_BRANCH`/`OP_JUMP` with placeholder `0`, then patch `ir.insts[idx].arg0` / `arg1` / `imm` when opening the target.
  - Each block's ops stay contiguous in `[first_inst .. first_inst + inst_count)` of `ir.insts[]`, so `1..=ir.block_count` is already reverse-postorder.

### 2. `pass3_check/check.omg` General DAG-CFG + Meet Algorithm
- **Prerequisite fix (exact per-slot bounds)**:
  - In `check_store_inst::apply_store`, `check_field_write_inst::apply_fw`, and `bind_read_place`, copy `ValId` bounds into `cs.place_lo[slot] = cs.val_lo[vid]; cs.place_hi[slot] = cs.val_hi[vid];` (using `place_slot(ir, pid)` in `bind_read_place` too).
- **Extend `BlockOutcome`**:
  - `TERM_FALLTHROUGH = 0`, `TERM_BRANCH = 1`, `TERM_JUMP = 2` (replace `branched: bool` with `term_kind: u8`).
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
     - Skip if `cfg.reached[blk_id] == 0`.
     - Run `copy_check_state(@cfg.in_state[blk_id], cs)` and `check_linear_block(prog, ir, blk_id, cs)`.
     - `TERM_FALLTHROUGH`: continue.
     - `TERM_JUMP`: check `res.true_blk > blk_id && res.true_blk <= ir.block_count`, then `merge_into_block(@mutable cfg, res.true_blk, cs)`.
     - `TERM_BRANCH`: check both targets `> blk_id && <= ir.block_count`; save `cs` to `alt_cs`, tighten true and merge `true_blk`, restore `alt_cs`, tighten false and merge `false_blk`.
- **`merge_into_block(cfg, target, incoming)`** (all 2-state loops):
  - First arrival: `copy_check_state`; set `cfg.reached[target] = 1`.
  - Later arrivals: intersect `place_live`, keep equal `place_val` (else `0`), take `[min, max]` hull on `place_lo`/`place_hi` and `val_lo`/`val_hi` (intersect `val_known`), keep equal `slice_len_val` (else `0`), merge loans (`max(loan_shared)`, `or(loan_mut)`), intersect `rel_lhs < rel_rhs`.

### 3. `pass2_lower/lower.omg` Pratt Parser + Short-Circuit `&&`/`||` + Lazy `match`
- **Precedence table** (`wiki/spec/language/expressions.md`):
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
- **Short-circuit `&&`/`||` & lazy `match`**: lower with `OP_BRANCH`, `OP_JUMP`, and temp mutable `Place` (`OP_STORE` per arm, `OP_READ` at join).

### 4. `pass4_emit/emit.omg` Changes
- Add `emit_jump(out, target_blk)` emitting `0xE9 rel32` with `FIXUP_BLOCK` for `OP_JUMP`.
- Grow `OutputBuffer.bytes` to `[u8; 2048]` and `fixups` to `[Fixup; 64]` if needed.

---

## Blueprint 2: D9 (Interned `Type[]` Table + Signed Ints + Real `size_of`/`align_of` Layouts)

### 1. Interned `TypeEntry` Table in `arena/program.omg`
- Kinds: `TYK_NONE=0`, `TYK_PRIM=1`, `TYK_ARRAY=2`, `TYK_SLICE=3`, `TYK_BORROW=4`, `TYK_RECORD=5`, `TYK_SUM=6`.
- Flags: `TYF_SIGNED=1`, `TYF_WRAP=2`, `TYF_MUT=4`, `TYF_BOOL=8`, `TYF_UNIT=16`.
- `TypeEntry [copy] { kind: u8; flags: u8; elem_ty: u16; decl_id: u64; array_len: u64; bit_width: u64; byte_size: u64; align: u64; }`.
- `ProgramArena` adds `types: [TypeEntry; 128]; type_count: u64;`; `Decl` adds `align: u64;`.
- Pre-seed builtins `1..=16` (keep `1..=12`, add `TY_I8=13`, `TY_I16=14`, `TY_I32=15`, `TY_I64=16`); intern dynamic types at `17..=127`.
- `resolve_layouts`: `align_up` records, arrays, slices `(16, 8)`, borrows `(8, 8)`, sums; lower `size_of`/`align_of` to `OP_CONST_INT(TY_U64, ...)`.

### 2. Low-Address Frame Layout & Width-Aware `emit.omg`
- Replace `Place.slot_offset` with `Place.byte_offset` (`end_off = align_up(ir.frame_bytes + size, align)` -> lowest address `[rbp - end_off]`).
- Field `f`: `[rbp - (p.byte_offset - f_off)]`; `@place`: `lea rax, [rbp - p.byte_offset]`; array indexing: positive SIB `[rbp - base + i * E]` (no `neg rcx`).
- Width-aware loads (`movzx`/`movsx`/`mov`/`movsxd`), stores (`1B`/`2B`/`4B`/`8B`), signed `setl`/`setle`, `cqo + idiv`, `sar`.

### 3. Sign-Magnitude Signed Intervals in `CheckState`
- Add `place_lo_neg: [u8; 64]; place_hi_neg: [u8; 64]; val_lo_neg: [u8; 128]; val_hi_neg: [u8; 128];` (ZII = 0 = nonnegative).
- Invariant: `neg == 1 => mag > 0`, covering `[-2^63, 2^64 - 1]`.
- Pure `u64` helpers `sm_le`, `sm_min`, `sm_max`, `sm_neg`, `sm_add_checked` (sub calls `sm_add_checked(a, sm_neg(b))`).
- Signed div/mod proves `0` outside `[lo1, hi1]` and `!(MIN / -1)`; signed indexing/shifts prove `idx_lo_neg == 0`.
