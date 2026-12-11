# MARK III Milestone 5 Blueprint: D6–D7 (Affine Ownership, `[copy]`/`[linear]`, Per-Field NLL Loans, Reborrow Lineage, `@write`, Lifetimes)

**Builds on:** M1 (`07_tier1_blueprints.md` — DAG CFG, SoA `CfgStates`), M2 (`TypeEntry` table, low-address frame layout), M3 (`08_m3_sums_patterns_contracts.md` — `data`+`case` sums, `INST_ERASED`, `blk_dead`), and M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, Win64/SysV64 ABIs).
**Governing Spec:** `wiki/spec/language/ownership.md`, `wiki/spec/language/lifetimes.md`, `wiki/spec/terminal-psi/ownership.md`, `wiki/spec/terminal-psi/loans.md`, `wiki/spec/terminal-psi/structural_access.md`.

---

## 1. Spec Rules Summary

### 1.1 Multiplicity: Default Affine vs. `[copy]` vs. `[linear]`
- **Spec:** `wiki/spec/language/ownership.md#property-declarations`, `#establishment-and-erasure`, `#paths-and-control-flow`; `wiki/spec/terminal-psi/ownership.md#claim-paths`.
- Attach `[copy]` or `[linear]` to `data` (`data Record [copy] { ... }`, `data Token [linear] { ... }`); never both. Plain owned `data` is **affine**: move at most once, or discard when allowed.
- Primitives (`u8..u64`, `i8..i64`, `bool`, `Unit`, `Never`), `@Value`, and `@[u8]` are `[copy]`. Exclusive references (`@mutable Value`, `@write Value`) are **affine**, even when `Value` is `[copy]`.
- **Declaration checks:** Pass 1 rejects `data Record [copy]` if any field or payload is not `[copy]` (affine, linear, `@mutable`, or `@write`). All-`[copy]` records stay **affine** unless marked `[copy]`.
- **Linear values:** Any record or active sum payload holding a `[linear]` value must transfer or consume it before `OP_RETURN` or scope exit (inactive sum cases do not). Joining paths must **agree identically** on live `[linear]` values.

### 1.2 Partial Moves, Field-Level Restoration, and Borrowed-Storage Invariant Windows
- **Spec:** `wiki/spec/language/ownership.md#paths-and-control-flow`, `#borrowed-storage-invariant-windows`; `wiki/spec/terminal-psi/ownership.md#partial-ownership-and-residuals`, `#borrowed-storage-restoration`.
- Moving `record.first` marks `record.first` moved and `record` partially moved. You cannot read, move, borrow, or return `record` or `record.first`, while sibling `record.second` stays usable. Pass 3 rejects duplicate or overlapping moves.
- Assigning a replacement into `record.first` (`record` must be `mutable`) restores `record.first`; once all fields are initialized, `record` is whole again.
- Moving an owned field out through `@mutable` opens a **restoration window** on `(borrow_place, field_idx)`. Until you refill that exact field, Pass 3 rejects reading, moving, or borrowing it or the whole referent; siblings stay usable. No open windows may remain at return, scope exit, or parent loan end, and joining paths must agree on open windows.

### 1.3 Per-Field NLL Loans & Reborrow Lineage
- **Spec:** `wiki/spec/language/ownership.md#borrows-and-aliases`, `#owned-local-mutability`; `wiki/spec/terminal-psi/loans.md#reborrow-lineage-and-access`, `#restoration-and-publication`.
- Taking `@mutable` or `@write` on owned storage requires `mutable_flag == 1` (`immutable-binding-exclusive-loan`).
- **Per-field overlap** on `(root_place, field_mask)` (overlaps when `(left_mask & right_mask) != 0`):
  - `SHARED` with `SHARED`: allowed.
  - `MUT` or `WRITE` with any overlapping loan: **conflict** (`CHK_BORROW_CONFLICT`).
  - Direct read of `(place, field)`: conflicts with overlapping `MUT` or `WRITE`.
  - Direct write or move of `(place, field)`: conflicts with overlapping `SHARED`, `MUT`, or `WRITE`.
- **Reborrow matrix (`loans.md#reborrow-lineage-and-access`):**
  | Parent | Shared child (`@`) | Mutable child (`@mutable`) | Write-only child (`@write`) |
  | --- | --- | --- | --- |
  | **Owned** | Freeze writes on subtree | Suspend subtree | Suspend subtree |
  | **Shared (`@`)** | Release child; no exclusive restore | Reject | Reject |
  | **Mutable (`@mutable`)** | Freeze parent writes until shared children end | Suspend parent branch | Suspend parent branch |
  | **Write-only (`@write`)** | Reject | Reject | Suspend parent branch |
- **NLL release:** A local borrow ends right after the **last use** (`last_use_inst`) of it and every child loan derived from it. Pass 3 closes nested exclusive reborrows deepest-first and shared groups together.

### 1.4 `@write Value` Authority — Spec Alignment Note
- **Spec:** `wiki/spec/language/ownership.md#borrows-and-aliases`, `wiki/spec/terminal-psi/structural_access.md#write-only-authority`.
- **Key rule:** `@write Value` borrows an **already-initialized `Value`**, not vacant out-parameter storage:
  - Taking `@write target` requires `target` to be initialized (`PSTATE_INIT`) and `mutable` (or narrowed from `@mutable Value`).
  - Pass 3 rejects reading through `@write Value` (`$writer`, reading `writer.field`, sum tag checks), moving out of `@write Value`, or taking `@$writer` / `@mutable $writer` (`CHK_WRITE_ONLY_READ`).
  - Writing (`$writer = next_value`, `writer.field = next_value`) and reborrowing `@write $writer` / `@write writer.field` are **allowed**. Overwriting a `[linear]` value through `@write Value` fails.
  - Because the referent is already valid on entry, `@write Value` does **not** require a write before return. (Uninitialized owned locals `let mutable binding: Value;` use `PSTATE_UNINIT` and fail reads with `CHK_UNINIT_READ`.)

### 1.5 Lifetimes & Return-Borrow Provenance
- **Spec:** `wiki/spec/language/lifetimes.md#binders-and-source-applications`, `#returned-views`, `#caller-chosen-result-lifetimes`.
- `data` and `machine` bind lifetimes with `<'a, 'b>`; references write `@'a Value`, `@'a mutable Value`, or `@'a write Value`.
- **Elision:**
  - One reference input: elided output lifetime matches that input.
  - Multiple reference inputs with elided output: Pass 1 **rejects** as ambiguous.
  - Zero reference inputs: **caller-chosen result lifetime**. Only image-backed literals `"..."` or caller-chosen calls satisfy it—never locals or input borrows.
- **Return checks (`OP_RETURN`):** Pass 3 rejects returning a borrow rooted at `PLACE_LOCAL` (`CHK_ESCAPE_LOCAL`), or one whose origin disagrees with the declared or caller-chosen return lifetime (`CHK_LIFETIME_MISMATCH`).

---

## 2. Data Structures (SoA, Fixed-Capacity, M4-Scaled)

All capacities align with M4's `MAX_*` constants (`MAX_PLACES = 128`, `MAX_VALS = 512`, `MAX_INSTS = 512`, `MAX_BLOCKS = 32`, `MAX_DECLS = 512`, `MAX_PARAMS = 1024`).

### 2.1 `arena/program.omg` Additions
- **Multiplicity & access flags:**
  - `Decl.flags`: add `public const FLAG_LINEAR: u8 = 16;` (alongside `FLAG_PUBLIC=1`, `FLAG_COPY=2`, `FLAG_HAS_BODY=4`, `FLAG_IS_SUM=8`).
  - `TypeEntry.flags`: add `public const TYF_WRITE: u8 = 64;` (alongside `TYF_MUT=4`, `TYF_NEVER=32`).
  - `TypeEntry`: add:
    ```omega
    copy_kind: u8;    // COPY_AFFINE=0 (ZII default), COPY_COPY=1, COPY_LINEAR=2
    lifetime_id: u8;  // 0 = none/elided, 1..=8 = 1-based binder on owning Decl
    ```
  - `LifetimeParam [copy] { name_start: u64; name_len: u64; }`
  - `ProgramArena`: add `lifetimes: [LifetimeParam; 128]; lifetime_count: u64;`.
  - `Decl`: add `first_lifetime: u64; lifetime_count: u64; ret_lifetime_origin: u8;` (`0` = non-borrow return, `1..=param_count` = param index, `255` = caller-chosen).
  - `Param`: add `type_id: u16; lifetime_id: u8;`.

### 2.2 `arena/flat_ir.omg` Additions
- Continuing after M3's `OP_ASSERT_ENS = 45`:
  ```omega
  public const OP_MOVE: u8 = 46;             // dst = ValId, arg0 = src PlaceId, imm = field_idx (FIELD_WHOLE = u64::MAX)
  public const OP_BORROW_FIELD: u8 = 47;     // dst = ValId, arg0 = target PlaceId, arg1 = field_idx, imm = access (1=sh, 2=mut, 3=write)
  public const OP_REBORROW: u8 = 48;         // dst = ValId, arg0 = parent borrow PlaceId, arg1 = field_idx (or FIELD_WHOLE), imm = access (1/2/3)
  public const OP_DEREF_READ: u8 = 49;       // dst = ValId, arg0 = borrow PlaceId (`$r`)
  public const OP_DEREF_WRITE: u8 = 50;      // dst = borrow PlaceId, arg0 = ValId (`$r = v`)
  public const OP_DEREF_MOVE_FIELD: u8 = 51; // dst = ValId, arg0 = @mutable borrow PlaceId, imm = field_idx (opens restoration window)

  public const FIELD_WHOLE: u64 = 18446744073709551615;
  public const ACCESS_SHARED: u64 = 1;
  public const ACCESS_MUT: u64 = 2;
  public const ACCESS_WRITE: u64 = 3;
  ```
- **No `OP_END_LOAN` opcode:** Pass 3 computes NLL last-use points directly on `FlatIR` per `wiki/spec/terminal-psi/loans.md`, so Pass 2 never emits explicit loan-end ops.
- Add `Place.copy_kind: u8;` and `Place.lifetime_origin: u8;` (`param_index` `1..=param_count` for `PLACE_PARAM` borrows, `0` for locals).

### 2.3 `pass3_check/check.omg` SoA Additions (`CheckState` + `CfgStates`)
- **New verdict codes** (continuing after M3's `CHK_NEVER_RETURN = 15`):
  ```omega
  public const CHK_USE_AFTER_MOVE: u8 = 16;
  public const CHK_LINEAR_UNCONSUMED: u8 = 17;
  public const CHK_LINEAR_JOIN_MISMATCH: u8 = 18;
  public const CHK_WRITE_ONLY_READ: u8 = 19;
  public const CHK_RESTORE_MISSING: u8 = 20;
  public const CHK_RESTORE_JOIN_MISMATCH: u8 = 21;
  public const CHK_ESCAPE_LOCAL: u8 = 22;
  public const CHK_LIFETIME_MISMATCH: u8 = 23;
  public const CHK_COPY_CONTAINS_NONCOPY: u8 = 24;
  ```
- **Per-place bitmask ownership & restoration state** (replaces boolean `place_live`; max 64 fields per record matches M3's 64-variant cap):
  ```omega
  public const PSTATE_UNINIT: u8 = 0;
  public const PSTATE_INIT: u8 = 1;
  public const PSTATE_MOVED: u8 = 2;
  public const PSTATE_PARTIAL: u8 = 3;

  // In CheckState (indexed by PlaceId 1..=127):
  place_state: [u8; 128];        // PSTATE_*
  place_init_mask: [u64; 128];   // bit f == 1 iff field f (or bit 0 for scalar) is initialized
  place_linear_mask: [u64; 128]; // bit f == 1 iff field f holds an undischarged [linear] obligation
  place_rest_mask: [u64; 128];   // bit f == 1 iff @mutable borrow has open restoration window on field f
  place_loan_id: [u8; 128];      // LoanId (1..=63) currently held by this borrow-typed Place, else 0
  val_loan_id: [u8; 512];        // LoanId (1..=63) carried by this borrow-typed Val, else 0
  ```
- **Per-field NLL Loan Table** (`MAX_LOANS = 64`, 1-based `1..=63`, replaces root-only `loan_shared`/`loan_mut`):
  ```omega
  public const LOAN_DEAD: u8 = 0;
  public const LOAN_ACTIVE: u8 = 1;
  public const LOAN_SUSPENDED: u8 = 2; // suspended by exclusive child reborrow
  public const LOAN_FROZEN: u8 = 3;    // mutation frozen by shared child cohort

  // In CheckState (indexed by LoanId 1..=63):
  loan_active: [u8; 64];         // LOAN_*
  loan_kind: [u8; 64];           // ACCESS_SHARED(1) / ACCESS_MUT(2) / ACCESS_WRITE(3)
  loan_root: [u16; 64];          // root PlaceId (1..=127), or 0 for image-backed literal
  loan_field_mask: [u64; 64];    // bitmask of borrowed fields on loan_root
  loan_carrier: [u16; 64];       // PlaceId storing this borrow (0 if temp Val only)
  loan_val: [u16; 64];           // ValId that formed this loan
  loan_parent: [u8; 64];         // parent LoanId (1..=63) if reborrow, 0 if root borrow
  loan_child_cnt: [u8; 64];      // active direct child loans (must reach 0 before parent restores)
  loan_origin_param: [u8; 64];   // 0 = local, 1..=param_count = param origin, 255 = caller-chosen/image
  loan_count: u64;               // <= 63
  ```
- **NLL Last-Use Table (separate read-only struct `NllUses` computed once before CFG walk):**
  ```omega
  data NllUses {
      place_last_use: [u16; 128]; // max InstId that uses PlaceId p
      val_last_use: [u16; 512];   // max InstId that uses ValId v
  }
  ```
- **`CfgStates` flat 1D SoA additions** (stride `MAX_PLACES = 128`, `MAX_LOANS = 64`, `MAX_BLOCKS = 32`):
  - `place_state: [u8; 4096]`, `place_init_mask: [u64; 4096]`, `place_linear_mask: [u64; 4096]`, `place_rest_mask: [u64; 4096]`, `place_loan_id: [u8; 4096]`
  - `loan_active: [u8; 2048]`, `loan_kind: [u8; 2048]`, `loan_root: [u16; 2048]`, `loan_field_mask: [u64; 2048]`, `loan_carrier: [u16; 2048]`, `loan_parent: [u8; 2048]`, `loan_child_cnt: [u8; 2048]`, `loan_origin_param: [u8; 2048]`, `loan_count: [u64; 32]`

### 2.4 CFG Join Rules in `merge_into_block` (Fail Closed)
Change `merge_into_block` to return `bool` and record mismatches in `cs`:
1. **Linear values (`place_linear_mask`):** Require `cfg.place_linear_mask[idx] == inc.place_linear_mask[p]`, or call `reject(cs, CHK_LINEAR_JOIN_MISMATCH, ...)`.
2. **Restoration windows (`place_rest_mask`):** Require `cfg.place_rest_mask[idx] == inc.place_rest_mask[p]`, or call `reject(cs, CHK_RESTORE_JOIN_MISMATCH, ...)`.
3. **Initialization (`place_init_mask` and `place_state`):** Compute `merged_mask = cfg.place_init_mask[idx] & inc.place_init_mask[p]`, then update `place_state` from `merged_mask` against `all_fields_mask(ir, p)` (`== all` becomes `PSTATE_INIT`, `== 0` becomes `PSTATE_MOVED` or `PSTATE_UNINIT`, otherwise `PSTATE_PARTIAL`).
4. **Loans (`loan_*`):** Set `loan_count = max(cfg_cnt, inc_cnt)`. Keep each `lid` live if either edge uses it, taking priority `SUSPENDED(2) > FROZEN(3) > ACTIVE(1) > DEAD(0)`, `loan_field_mask |= inc.loan_field_mask`, and `loan_child_cnt = max(cfg_c, inc_c)`. Never drop a loan live on either incoming edge.

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- Add `TOK_WRITE = 31` (`write`), `TOK_MOVE = 32` (`move`), `TOK_DOLLAR = 64` (`$`), and `TOK_TICK_IDENT = 4` (`'ident`, scanning `'` followed by `[A-Za-z_][A-Za-z0-9_]*`).
- Keep `copy` and `linear` as contextual `TOK_IDENT` matched inside `[ ... ]` property lists (`wiki/spec/language/ownership.md#property-declarations`).

### 3.2 `pass1_index/index.omg`
- **`scan_data`:**
  - Parse `<'a, 'b>` lifetime binders after `data Name` into `prog.lifetimes[]`.
  - Parse `[copy]` or `[linear]` properties (rejecting duplicates or `[copy, linear]`), setting `FLAG_COPY` or `FLAG_LINEAR` on `Decl.flags`.
- **`scan_machine`:**
  - Parse `<'a, 'b>` lifetime binders into `prog.lifetimes[]` and `@['a] [mutable | write] T` in parameter and return types.
- **`resolve_layouts` (2-state fixed-point / post-order pass):**
  - Compute `TypeEntry.copy_kind` for all interned types:
    - Primitives, `@T`, and `@[u8]` get `COPY_COPY`.
    - `@mutable T` and `@write T` get `COPY_AFFINE`.
    - `[T; N]` inherits `T.copy_kind`.
    - `DECL_DATA`: scan fields and variants (2-state loop). Any `COPY_LINEAR` field forces `copy_kind = COPY_LINEAR`. If `FLAG_COPY` is set and any field is `!= COPY_COPY`, reject with `CHK_COPY_CONTAINS_NONCOPY`. Otherwise assign `COPY_COPY` for `FLAG_COPY`, `COPY_LINEAR` for `FLAG_LINEAR`, or `COPY_AFFINE`.
  - Set `Decl.ret_lifetime_origin` for borrow-returning machines:
    - Explicit `'a` on return: find the matching parameter (`1..=param_count`), or set `255` (caller-chosen) if none carries `'a`.
    - Elided return lifetime: count reference parameters (`0` sets `255`, `1` uses its 1-based index, `>= 2` fails Pass 1 as ambiguous).

### 3.3 `pass2_lower/lower.omg`
- **Explicit `move` and non-copy moves:**
  - Lowering `x` or `x.f` in value position (RHS of `let`, assignment, call argument, `return`, or record/case field):
    - When `type.copy_kind == COPY_COPY`, emit `OP_READ` or `OP_FIELD_READ` (or `OP_DEREF_READ` / `OP_DEREF_FIELD_READ`).
    - When `type.copy_kind != COPY_COPY` (or explicit `move`), emit `OP_MOVE` for owned places or fields, or `OP_DEREF_MOVE_FIELD` for `r.f` through `@mutable`.
- **Borrows and reborrows (`@['a] [mutable | write] <place>`):**
  - Owned `x`: emit `OP_BORROW` (`imm = ACCESS_SHARED / ACCESS_MUT / ACCESS_WRITE`).
  - Owned `x.f`: emit `OP_BORROW_FIELD` (`arg0 = pid, arg1 = f_idx, imm = access`).
  - Borrow `$r` or `r.f`: emit `OP_REBORROW` (`arg0 = r_pid, arg1 = FIELD_WHOLE | f_idx, imm = access`).
- **Dereference (`$r` and `$r = expr`):** Reading `$r` emits `OP_DEREF_READ`; writing `$r = rhs` emits `OP_DEREF_WRITE`.
- **String literals `"..."`:** Tag `OP_MAKE_SLICE` with `arg0 = 0` so Pass 3 sets `loan_origin_param = 255` (image-backed caller-chosen lifetime).

### 3.4 `pass3_check/check.omg`
1. **Pre-pass `compute_nll_uses(ir, @mutable uses)` (2-state loop `idx = 1..=ir.inst_count`):**
   - Since `FlatIR` is a topological DAG, instruction `idx` only reaches `j > idx`.
   - Set `uses.place_last_use[p] = idx` for each `PlaceId` operand (`arg0`, `dst` for deref writes, and `call_args` whose `def_inst` borrowed or read `p`), and `uses.val_last_use[v] = idx` for each `ValId` operand.
   - Walk backward once (`idx = ir.inst_count..1`): for `OP_REBORROW` (`dst = v`, `arg0 = parent_p`) stored in `child_p`, extend `place_last_use[parent_p] = max(place_last_use[parent_p], place_last_use[child_p])` (and `val_last_use[v]`).
2. **Entry setup (`seed_places`):**
   - For each `PLACE_PARAM` `p`, set `place_state[p] = PSTATE_INIT`, `place_init_mask[p] = all_fields_mask(ir, p)`, and `place_linear_mask[p] = linear_fields_mask(prog, ir, p)`.
   - For borrow parameters (`@T`, `@mutable T`, `@write T`), allocate root loan `lid` with `loan_active = LOAN_ACTIVE`, `loan_kind = access`, `loan_root = p`, `loan_field_mask = FIELD_WHOLE`, `loan_carrier = p`, `loan_origin_param = p_idx`, and `place_loan_id[p] = lid`.
3. **Per-instruction checks (acyclic helpers from `dispatch_check_inst`):**
   - **`has_loan_conflict(cs, root, mask, need_excl)`** (2-state loop `lid = 1..=cs.loan_count`):
     - Conflicts when `loan_active[lid] != LOAN_DEAD && loan_root[lid] == root && (loan_field_mask[lid] & mask) != 0` and `need_excl || loan_kind[lid] != ACCESS_SHARED`.
   - **`OP_READ` / `OP_FIELD_READ`:**
     - Require `(place_init_mask[p] & mask) == mask` (else `CHK_USE_AFTER_MOVE` if `place_state[p] == PSTATE_MOVED || PSTATE_PARTIAL`, or `CHK_UNINIT_READ`) and `!has_loan_conflict(cs, p, mask, false)` (else `CHK_BORROW_CONFLICT`).
   - **`OP_MOVE` (`arg0 = p, imm = f_idx`):**
     - Set `mask = (f_idx == FIELD_WHOLE) ? all_fields_mask(ir, p) : (1u64 << f_idx)`.
     - Require `(place_init_mask[p] & mask) == mask` (else `CHK_USE_AFTER_MOVE` or `CHK_UNINIT_READ`) and `!has_loan_conflict(cs, p, mask, true)` (else `CHK_BORROW_CONFLICT`).
     - Clear `place_init_mask[p] &= ~mask`, `place_linear_mask[p] &= ~mask`, and refresh `place_state[p]`.
     - If `place_loan_id[p] != 0`, move `val_loan_id[dst] = place_loan_id[p]` and clear `place_loan_id[p] = 0` without ending the loan.
   - **`OP_STORE` / `OP_FIELD_WRITE`:**
     - Require `!has_loan_conflict(cs, p, mask, true)` (else `CHK_BORROW_CONFLICT`) and `(place_linear_mask[p] & mask) == 0` (else `CHK_LINEAR_UNCONSUMED` — cannot overwrite live `[linear]` values).
     - Overwriting live storage (`(place_init_mask[p] & mask) != 0`) requires `ir.places[p].mutable_flag == 1` (else `CHK_IMMUTABLE_WRITE`).
     - Set `place_init_mask[p] |= mask`, refresh `place_state[p]`, and set `place_linear_mask[p] |= incoming_linear_mask`.
     - Storing a borrow `ValId` (`val_loan_id[vid] != 0`) binds `loan_carrier[lid] = p` and `place_loan_id[p] = lid`.
   - **`OP_BORROW` / `OP_BORROW_FIELD`:**
     - Set `mask = (op == OP_BORROW) ? all_fields_mask(ir, p) : (1u64 << f_idx)`.
     - Require `(place_init_mask[p] & mask) == mask` (else `CHK_USE_AFTER_MOVE` or `CHK_UNINIT_READ`), `ir.places[p].mutable_flag == 1` when `access != ACCESS_SHARED` (else `CHK_IMMUTABLE_WRITE`), and `!has_loan_conflict(cs, p, mask, access != ACCESS_SHARED)` (else `CHK_BORROW_CONFLICT`).
     - Allocate `lid` with `loan_active = LOAN_ACTIVE`, `loan_kind = access`, `loan_root = p`, `loan_field_mask = mask`, `loan_val = dst`, `loan_parent = 0`, `loan_origin_param = 0`, and `val_loan_id[dst] = lid`.
   - **`OP_REBORROW` (`arg0 = parent_p, arg1 = f_idx, imm = child_access`):**
     - Look up `plid = cs.place_loan_id[parent_p]`. Require `plid > 0 && cs.loan_active[plid] == LOAN_ACTIVE` (when `LOAN_FROZEN`, allow only `ACCESS_SHARED`), or fail with `CHK_BORROW_CONFLICT`.
     - Check reborrow rules: `SHARED` parents reject `MUT` or `WRITE`; `WRITE` parents reject `SHARED` or `MUT` (`CHK_WRITE_ONLY_READ`).
     - Require `(cs.place_rest_mask[parent_p] & child_mask) == 0` (else `CHK_RESTORE_MISSING`).
     - Set `loan_active[plid] = LOAN_SUSPENDED` when `child_access != ACCESS_SHARED`, or `loan_active[plid] = LOAN_FROZEN` when `loan_kind[plid] == ACCESS_MUT`; bump `loan_child_cnt[plid] += 1`.
     - Allocate `clid` with `loan_parent = plid`, `loan_root = loan_root[plid]`, `loan_field_mask = child_mask`, `loan_origin_param = loan_origin_param[plid]`, and `val_loan_id[dst] = clid`.
   - **`OP_DEREF_READ` / `OP_DEREF_FIELD_READ`:**
     - Require `plid = place_loan_id[p]` (`LOAN_ACTIVE` or `LOAN_FROZEN`), `loan_kind[plid] != ACCESS_WRITE` (else `CHK_WRITE_ONLY_READ`), and `(place_rest_mask[p] & mask) == 0` (else `CHK_RESTORE_MISSING`).
   - **`OP_DEREF_WRITE` / `OP_DEREF_FIELD_WRITE`:**
     - Require `plid` `LOAN_ACTIVE` and `loan_kind[plid] == ACCESS_MUT || ACCESS_WRITE` (else `CHK_IMMUTABLE_WRITE`).
     - If `(place_rest_mask[p] & mask) != 0`, close the window (`place_rest_mask[p] &= ~mask`). Otherwise, if the field is `[linear]`, fail with `CHK_LINEAR_UNCONSUMED`.
     - Drop facts on `loan_root[plid]`.
   - **`OP_DEREF_MOVE_FIELD`:**
     - Require `plid` `LOAN_ACTIVE`, `loan_kind[plid] == ACCESS_MUT` (reject `SHARED` or `WRITE` with `CHK_WRITE_ONLY_READ` or `CHK_IMMUTABLE_WRITE`), and `(place_rest_mask[p] & mask) == 0` (else `CHK_USE_AFTER_MOVE`). Open `place_rest_mask[p] |= mask`.
   - **After each `idx`: `expire_nll_loans(uses, idx, cs)` (2-state loop `lid = 1..=cs.loan_count`):**
     - Expire `lid` when `loan_active[lid] == LOAN_ACTIVE && loan_child_cnt[lid] == 0` and (`loan_carrier[lid] != 0 && uses.place_last_use[carrier] <= idx` or `loan_carrier[lid] == 0 && uses.val_last_use[loan_val[lid]] <= idx`).
     - Before expiring place `p`, require `cs.place_rest_mask[p] == 0` (else `CHK_RESTORE_MISSING`).
     - Set `loan_active[lid] = LOAN_DEAD`; if `loan_kind[lid] != ACCESS_SHARED`, drop facts on `loan_root[lid]`.
     - If `plid = loan_parent[lid] > 0`, run `loan_child_cnt[plid] -= 1`; when `loan_child_cnt[plid] == 0`, restore `loan_active[plid] = LOAN_ACTIVE` and re-check `plid` in a bounded cascade.
   - **`OP_RETURN` (`check_return_inst`):**
     - **Linear and restoration sweep (2-state loop `p = 1..=ir.place_count`):** Require `cs.place_linear_mask[p] == 0` (else `CHK_LINEAR_UNCONSUMED`) and `cs.place_rest_mask[p] == 0` (else `CHK_RESTORE_MISSING`).
     - **Return-borrow checks (for borrow or slice `ir.ret_type`):**
       - Look up `lid = cs.val_loan_id[ins.arg0]` (`lid > 0`), `orig = cs.loan_origin_param[lid]`, and `req_orig = prog.decls[ir.decl_id].ret_lifetime_origin`.
       - When `orig == 0`, call `reject(cs, CHK_ESCAPE_LOCAL, ...)`.
       - When `req_orig == 255 && orig != 255`, call `reject(cs, CHK_LIFETIME_MISMATCH, ...)` (an input borrow cannot satisfy a caller-chosen lifetime).
       - When `req_orig > 0 && req_orig < 255 && orig != req_orig && orig != 255`, call `reject(cs, CHK_LIFETIME_MISMATCH, ...)` (wrong parameter lifetime; image-backed `255` satisfies any lifetime).

### 3.5 `pass4_emit/emit.omg`
- `@write T` shares the 8-byte pointer ABI and frame slot of `@mutable T` (`TYK_BORROW`, `size = 8, align = 8`).
- `OP_BORROW_FIELD`: emit `lea rax, [rbp - (p.byte_offset - f_off)]` into the destination slot.
- `OP_REBORROW`: emit `mov rax, [rbp - parent.byte_offset]`, add `add rax, f_off` if `f_off > 0`, and store.
- `OP_DEREF_READ` and `OP_DEREF_WRITE`: load `mov rcx, [rbp - p.byte_offset]`, then emit a width- and sign-aware load or store at `[rcx]`.
- `OP_MOVE` and `OP_DEREF_MOVE_FIELD`: same direct scalar or word copy as `OP_READ`, `OP_FIELD_READ`, and `OP_DEREF_FIELD_READ` (no runtime liveness flags or drop bitmaps).

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Rule Covered | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Default affine move | `data Box { x: u64; }`: move `b` once into `consume(move b)` | Read or move `b` again after `consume(move b)` -> `CHK_USE_AFTER_MOVE` |
| **T2** | `[copy]` declaration & use | `data Pt [copy] { x: u64; y: u64; }`: use `p` twice (`p.x + p.x`, pass `p` twice) | `data Bad [copy] { b: Box; }` (affine field in `[copy]`) -> `CHK_COPY_CONTAINS_NONCOPY` |
| **T3** | `[linear]` must-consume | `data Tok [linear] { id: u64; }`: pass `t` to `close(move t)` before return | Return without transferring or consuming `t` -> `CHK_LINEAR_UNCONSUMED` |
| **T4** | `[linear]` across CFG join | Both arms of `transition` consume `t` (or neither consumes and post-join consumes) | Only true arm consumes `t` before arms join -> `CHK_LINEAR_JOIN_MISMATCH` |
| **T5** | Partial move & sibling access | Move affine `pair.a`, then read or move sibling `pair.b` | Move `pair.a`, then read `pair.a` or move whole `pair` -> `CHK_USE_AFTER_MOVE` |
| **T6** | Field-level restoration | `let mutable pair: Pair = ...; consume(move pair.a); pair.a = make_a(); use_pair(move pair);` | Omit `pair.a = make_a();` before `use_pair(move pair)` -> `CHK_USE_AFTER_MOVE` |
| **T7** | Per-field disjoint borrows | `let rx: @mutable u64 = @mutable p.x; let ry: @mutable u64 = @mutable p.y; $rx = 1; $ry = 2;` | `let rx = @mutable p.x; let rx2 = @p.x; $rx = 1; $rx2` -> `CHK_BORROW_CONFLICT` |
| **T8** | NLL last-use loan release | `let r: @mutable u64 = @mutable x; $r = 1; x = 2;` (`r` unused after line 2) | `let r = @mutable x; $r = 1; x = 2; $r` (`r` live across `x = 2`) -> `CHK_BORROW_CONFLICT` |
| **T9** | Reborrow lineage & suspension | `let r2: @mutable u64 = @mutable $r1; $r2 = 5; $r1 = 6;` (`r2` ends before `$r1 = 6`) | `let r2 = @mutable $r1; $r1 = 6; $r2 = 5;` (`r1` used while `r2` active) -> `CHK_BORROW_CONFLICT` |
| **T10** | Borrowed-storage restoration window | Move `r.box` out of `r: @mutable Wrap`, assign `r.box = new_box`, return | Move `r.box` out of `r: @mutable Wrap` and return or read `r.box` without replacing -> `CHK_RESTORE_MISSING` |
| **T11** | `@write T` authority | Pass `@write x` to `init_w(w: @write u64) { $w = 42; }` and reborrow `@write $w` | Read `$w` or take `@$w` / `@mutable $w` inside `init_w` -> `CHK_WRITE_ONLY_READ` |
| **T12** | Lifetimes & return-borrow escape | `machine id<'a>(x: @'a u64) -> @'a u64 { x }` and `machine tag() -> @[u8] { "ok" }` | (a) Return `@local` -> `CHK_ESCAPE_LOCAL`; (b) `machine bad<'a>(x: @[u8]) -> @'a [u8] { x }` -> `CHK_LIFETIME_MISMATCH` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA in `CfgStates`:** Never nest `[CheckState; 32]` or `[Loan; 64]` in `CfgStates`. Keep per-block arrays flat 1D (`blk * 128 + p` or `blk * 64 + lid`) so Psi 05/06 field tracking stays $O(\text{fields})$, not $O(\text{blocks} \times \text{fields})$.
2. **Strict 2-state loops + acyclic helpers:** Write every loop (`compute_nll_uses`, `has_loan_conflict`, `expire_nll_loans`, `check_return_linear_loop`, `store/load/merge_cfg_state`) as a 2-state tail-recursive loop (`walk` <-> `step`) calling standalone acyclic helpers; never nest loops or multi-branch machines inside a loop SCC.
3. **Bitmasks per place over subplace tables:** Storing init, linear, and restoration state as `u64` masks per `PlaceId` avoids inner field loops during move, borrow, and join checks (constant-time `&`, `|`, `~`).
4. **Explicit bounds guards:** Guard `PlaceId < 128`, `ValId < 512`, `LoanId < 64`, and `BlockId < 32` at loop or helper entries so `source-rust` proves array bounds in $O(1)$ without widening.
5. **No large struct copies:** Pass `@CheckState`, `@mutable CheckState`, `@CfgStates`, `@mutable CfgStates`, and `@NllUses` by reference; never return a `CheckState` or `Loan` array by value.
