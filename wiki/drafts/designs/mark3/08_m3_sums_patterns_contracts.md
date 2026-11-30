# MARK III Milestone 3 Blueprint: Sums (`data` + `case`), `Never`, Pattern Matching, and General `requires`/`ensures`

**Date:** 2026-11-29
**Builds on:** M1 (`07_tier1_blueprints.md` Blueprint 1 — DAG CFG, `OP_JUMP`, `CfgStates`) and M2 (`07_tier1_blueprints.md` Blueprint 2 — `TypeEntry`, `TYK_SUM = 6`, low-address frame layout, sign-magnitude intervals).
**Governing Spec:** `wiki/spec/language/data_and_literals.md`, `wiki/spec/language/expressions.md`, `wiki/spec/terminal-psi/patterns.md`, `wiki/spec/language/state_contracts.md`.

> **Spec alignment note:** Omega declares sums inside `data` with `case` members (`data Name [copy] { case V1; case V2(x: T); }`), never a standalone `case Name { ... }` block, and rejects mixing fields and `case` members in one `data`. Case values are always carrier-qualified (`Name::V1`, `Name::V2 { x: e }`, or `..` zero-omission). Header clauses (`requires`, `ensures`) have no trailing semicolons.

---

## 1. `arena/program.omg` + `pass1_index/index.omg`

### A. `ProgramArena` additions
- `FLAG_IS_SUM: u8 = 8` on `Decl.flags`; `TYF_NEVER: u8 = 32` on `TypeEntry.flags`; pre-seed `TY_NEVER: u16 = 17` (`TYK_PRIM`, `TYF_NEVER`, `size=0`, `align=1`). Dynamic interned types start at `18..=127`.
- `CONTRACT_NONE = 0`, `CONTRACT_REQUIRES = 1`, `CONTRACT_ENSURES = 2`.
- `Variant [copy] { tag: u8; uninhabited: u8; name_start: u64; name_len: u64; first_field: u64; field_count: u64; payload_size: u64; payload_align: u64; }` (`variants: [Variant; 128]; variant_count: u64;`).
- `ContractSpan [copy] { kind: u8; start: u64; len: u64; }` (`contracts: [ContractSpan; 128]; contract_count: u64;`), indexed by `Decl.first_contract` / `Decl.contract_count`.
- For sum `Decl` (`FLAG_IS_SUM`), `d.first_member` / `d.member_count` index `prog.variants[]` (max 64 variants per sum so tag masks fit in `u64`).

### B. Scanning & Layout Resolution
- `scan_data`: optional `requires <expr>` before `{`; inside `{ ... }`, if first token is `TOK_CASE`, set `FLAG_IS_SUM` and only accept `case` variants (reject mixed field+case).
- `scan_machine`: scan `requires`/`ensures` comma-separated expression spans (tracking nesting depth, no trailing semicolons) into `prog.contracts[]`.
- `resolve_layouts`: compute per-variant `payload_align`/`payload_size`, set `uninhabited = 1` if any field has `TYF_NEVER`, place 1-byte `u8` tag at offset `0`, rebase payload `Member.byte_offset += payload_base`, propagate `TYF_NEVER` to uninhabited records/sums.

---

## 2. `arena/flat_ir.omg` + `pass2_lower/lower.omg`

- Add `flags: u8;` to `Inst` (`INST_ERASED: u8 = 1`, skipped in Pass 4) and `erased_mode: u8;` to `FlatIR`.
- New opcodes:
  - `OP_MAKE_CASE = 39` (`dst = sum PlaceId`, `arg0 = first_call_arg`, `arg1 = field_count`, `imm = tag`)
  - `OP_GET_TAG = 40` (`dst = ValId` `TY_U8`, `arg0 = sum/borrow PlaceId`, `imm = is_deref`)
  - `OP_CASE_PAYLOAD = 41` (`dst = ValId`, `arg0 = sum/borrow PlaceId`, `arg1 = tag`, `imm = field_idx`)
  - `OP_UNREACHABLE = 42` (`TERM_UNREACHABLE = 3`)
  - `OP_ASSUME = 43`, `OP_ASSERT_REQ = 44`, `OP_ASSERT_ENS = 45` (all `INST_ERASED`)
- Pattern arm lowering (strict DAG `target_blk > cur_blk`): wildcard `_`, bare binding (no shadowing), literal, `lo..=hi` range, `Sum::V { ... }` variant + payload, record destructuring (`let Rec { ... } = e` irrefutable). Fallthrough after last arm emits `OP_UNREACHABLE`.
- Contracts: snapshot entry params into `param_entry_val[p]` (erased), emit `OP_ASSUME` for machine `requires`, `OP_ASSERT_REQ` + `OP_ASSUME` (callee `ensures`) around `OP_CALL`, and `OP_ASSERT_ENS` before `OP_RETURN`.

---

## 3. `pass3_check/check.omg`
- Error codes: `CHK_WRONG_TAG = 12`, `CHK_NON_EXHAUSTIVE = 13`, `CHK_POSTCOND = 14`, `CHK_NEVER_RETURN = 15`.
- `CheckState` additions: `place_tag_mask: [u64; 64]`, `val_tag_place: [u64; 128]`, `val_eq_val: [u64; 128]`, `blk_dead: u8`.
- Seed sum params with bitmask of inhabited variants; join via bitwise OR (`|=`).
- Tag refinement on `OP_CMP_EQ`/`OP_CMP_NEQ` of `OP_GET_TAG`; empty mask or empty interval marks edge dead (not merged into successor).
- `OP_CASE_PAYLOAD` requires `place_tag_mask[p] == (1u64 << tag)` else `CHK_WRONG_TAG`.
- Reachable `OP_UNREACHABLE` -> `CHK_NON_EXHAUSTIVE`; reachable `OP_RETURN` in `-> Never` -> `CHK_NEVER_RETURN`; `OP_ASSERT_REQ`/`OP_ASSERT_ENS` require `1..=1`.

---

## 4. `pass4_emit/emit.omg`
- Skip `INST_ERASED` (0 bytes).
- `OP_MAKE_CASE`: `mov byte ptr [rbp - base], tag` + 2-state loop storing payload fields at `[rbp - (base - f_off)]`.
- `OP_GET_TAG`: `movzx eax, byte ptr [rbp - base]` (or via `[rax]` if borrowed).
- `OP_CASE_PAYLOAD`: width/sign-aware load from `[rbp - (base - f_off)]` (or `[rax + f_off]` if borrowed).
- `OP_UNREACHABLE`: `0F 0B` (`ud2`) or 0 bytes if unreached.
