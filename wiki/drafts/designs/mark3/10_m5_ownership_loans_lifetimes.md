# MARK III Milestone 5 Blueprint: D6–D7 (Affine Ownership, `[copy]`/`[linear]`, Per-Field NLL Loans, Reborrow Lineage, `@write`, Lifetimes)

**Builds on:** M1 (`07_tier1_blueprints.md` — DAG CFG, SoA `CfgStates`), M2 (`TypeEntry` table, low-address frame layout), M3 (`08_m3_sums_patterns_contracts.md` — `data`+`case` sums, `INST_ERASED`, `blk_dead`), M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, Win64/SysV64 ABIs).
**Governing Spec:** `wiki/spec/language/ownership.md`, `wiki/spec/language/lifetimes.md`, `wiki/spec/terminal-psi/ownership.md`, `wiki/spec/terminal-psi/loans.md`, `wiki/spec/terminal-psi/structural_access.md`.

---

## 1. Spec Rules Summary

### 1.1 Multiplicity: Default Affine vs. `[copy]` vs. `[linear]`
- **Spec:** `wiki/spec/language/ownership.md#property-declarations`, `#establishment-and-erasure`, `#paths-and-control-flow`; `wiki/spec/terminal-psi/ownership.md#claim-paths`.
- `[copy]` and `[linear]` attach to `data` declarations (`data Foo [copy] { ... }`, `data Tok [linear] { ... }`) and are mutually exclusive. Default owned `data` is **affine** (move at most once; discard allowed when eligible).
- Primitives (`u8..u64`, `i8..i64`, `bool`, `Unit`, `Never`), `@T`, and `@[u8]` are `[copy]`. Exclusive references (`@mutable T`, `@write T`) are **affine** (non-copyable carriers), even when `T` is `[copy]`.
- **Declaration validation:** `data Foo [copy]` rejects if any field or variant payload is non-`[copy]` (affine, linear, `@mutable`, `@write`). A record with all `[copy]` fields remains **affine** unless explicitly marked `[copy]`.
- **Linear propagation & obligation:** Any record containing a `[linear]` field, or active sum payload containing a `[linear]` value, carries that linear obligation (an inactive sum case creates no obligation). Every normal path must transfer or consume every live `[linear]` value before `OP_RETURN` / scope exit. At CFG reconvergence, predecessor paths must **agree identically** on live linear obligations.

### 1.2 Partial Moves, Field-Level Restoration, and Borrowed-Storage Invariant Windows
- **Spec:** `wiki/spec/language/ownership.md#paths-and-control-flow`, `#borrowed-storage-invariant-windows`; `wiki/spec/terminal-psi/ownership.md#partial-ownership-and-residuals`, `#borrowed-storage-restoration`.
- Moving field `a.f` marks `a.f` moved and `a` partially moved: `a.f` cannot be read/moved/borrowed; whole `a` cannot be read/moved/returned/borrowed; disjoint siblings `a.g` remain usable. Duplicate or overlapping moves reject.
- Storing a valid replacement into `a.f` (requires `a` to be `mutable`) restores `a.f`; once all fields are initialized, `a` is whole/initialized again.
- Moving an owned field out through `@mutable` opens a **restoration window** on `(borrow_place, field_idx)`. While open, reading/moving/borrowing the vacated field or whole referent rejects; disjoint siblings remain usable. Storing a valid replacement to the exact vacant place closes the window. Every return, scope exit, or parent loan restoration must have zero open windows; CFG predecessors must agree identically on open windows.

### 1.3 Per-Field NLL Loans & Reborrow Lineage
- **Spec:** `wiki/spec/language/ownership.md#borrows-and-aliases`, `#owned-local-mutability`; `wiki/spec/terminal-psi/loans.md#reborrow-lineage-and-access`, `#restoration-and-publication`.
- Forming `@mutable` or `@write` from owned storage requires `mutable_flag == 1` (`immutable-binding-exclusive-loan`).
- **Per-field compatibility** on `(root_place, field_mask)` (overlap iff `(m1 & m2) != 0`):
  - `SHARED` + `SHARED`: allowed.
  - `MUT` or `WRITE` + any overlapping loan: **conflict** (`CHK_BORROW_CONFLICT`).
  - Direct read of `(p, f)`: conflicts with overlapping `MUT` or `WRITE`.
  - Direct write/move of `(p, f)`: conflicts with any overlapping `SHARED`, `MUT`, or `WRITE`.
- **Reborrow matrix (`loans.md#reborrow-lineage-and-access`):**
  | Parent | Shared child (`@`) | Mutable child (`@mutable`) | Write-only child (`@write`) |
  | --- | --- | --- | --- |
  | **Owned** | Freeze mutation on subtree | Suspend subtree | Suspend subtree |
  | **Shared (`@`)** | Release child; no exclusive restore | Reject | Reject |
  | **Mutable (`@mutable`)** | Freeze parent mutation until shared cohort ends | Suspend parent branch | Suspend parent branch |
  | **Write-only (`@write`)** | Reject | Reject | Suspend parent branch |
- **NLL release:** A local borrow closes immediately after the **last use** of that carrier and of every loan derived from it (`last_use_inst`), closing exclusive lineages deepest-first and shared cohorts as a set.

### 1.4 `@write T` Authority — Spec Alignment Note
- **Spec:** `wiki/spec/language/ownership.md#borrows-and-aliases`, `wiki/spec/terminal-psi/structural_access.md#write-only-authority`.
- **Important spec clarification:** In Omega, `@write T` borrows an **already-established valid `T`**, NOT vacant uninitialized out-parameter storage:
  - Forming `@write x` requires `x` to be already initialized (`PSTATE_INIT`) and `mutable` (or attenuated from `@mutable T`).
  - Reading through `@write T` (`$w`, `w.f` read, sum tag observation), taking/moving out of `@write T`, or forming `@$w` / `@mutable $w` are **rejected** (`CHK_WRITE_ONLY_READ`).
  - Writing (`$w = v`, `w.f = v`) and reborrowing `@write $w` / `@write w.f` are **allowed**. Displacing a `[linear]` value through `@write T` rejects (cannot drop linear debt).
  - Because the referent is already valid on entry, `@write T` does **not** require an unconditional write on every branch before return. (Uninitialized owned locals `let mutable x: T;` use `PSTATE_UNINIT` and reject reads with `CHK_UNINIT_READ`.)

### 1.5 Lifetimes & Return-Borrow Provenance
- **Spec:** `wiki/spec/language/lifetimes.md#binders-and-source-applications`, `#returned-views`, `#caller-chosen-result-lifetimes`.
- Syntax: `<'a, 'b>` on `data`/`machine` headers; `@'a T`, `@'a mutable T`, `@'a write T`.
- **Elision:**
  - Exactly one unambiguous reference input -> elided output lifetime relates to that input.
  - Multiple reference inputs with elided output -> **reject** (ambiguous).
  - Zero reference inputs -> **caller-chosen result lifetime** (only image-backed literals `"..."` or caller-chosen call results satisfy it; never local storage or input borrows).
- **Escape & mismatch checks at `OP_RETURN`:** Returning a borrow whose origin is `PLACE_LOCAL` rejects (`CHK_ESCAPE_LOCAL`). Returning a borrow whose origin param does not match the declared result lifetime (or returning an input borrow for a caller-chosen result lifetime) rejects (`CHK_LIFETIME_MISMATCH`).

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
- **No `OP_END_LOAN` opcode:** per `wiki/spec/terminal-psi/loans.md`, Pass 3 computes NLL last-use directly on `FlatIR`; Pass 2 does not pre-bake loan closure points.
- Add `Place.copy_kind: u8;` and `Place.lifetime_origin: u8;` (for `PLACE_PARAM` borrows: `param_index` `1..=param_count`; for locals: `0`).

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
Change `merge_into_block` to return `bool` (failing closed into `cs` on ownership/restoration mismatch):
1. **Linear debt (`place_linear_mask`):** require `cfg.place_linear_mask[idx] == inc.place_linear_mask[p]`. If unequal -> `reject(cs, CHK_LINEAR_JOIN_MISMATCH, ...)`.
2. **Restoration windows (`place_rest_mask`):** require `cfg.place_rest_mask[idx] == inc.place_rest_mask[p]`. If unequal -> `reject(cs, CHK_RESTORE_JOIN_MISMATCH, ...)`.
3. **Initialization (`place_init_mask` & `place_state`):** `merged_mask = cfg.place_init_mask[idx] & inc.place_init_mask[p]`. Recompute `place_state` from `merged_mask` vs `all_fields_mask(ir, p)` (`== all` -> `PSTATE_INIT`, `== 0` -> `PSTATE_MOVED`/`PSTATE_UNINIT`, else `PSTATE_PARTIAL`).
4. **Loans (`loan_*`):** `loan_count = max(cfg_cnt, inc_cnt)`. For each `lid`: if active on either predecessor, keep active with conservative priority `SUSPENDED(2) > FROZEN(3) > ACTIVE(1) > DEAD(0)`, `loan_field_mask |= inc.loan_field_mask`, `loan_child_cnt = max(cfg_c, inc_c)`. Never release a loan at a join if still live on either incoming edge.

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- Add keywords: `TOK_WRITE = 31` (`write`), `TOK_MOVE = 32` (`move`), `TOK_DOLLAR = 64` (`$`), `TOK_TICK_IDENT = 4` (`'ident`, scanning `'` followed by `[A-Za-z_][A-Za-z0-9_]*`).
- Keep `copy` and `linear` as contextual `TOK_IDENT` matched inside `[ ... ]` property lists (matching `wiki/spec/language/ownership.md#property-declarations`).

### 3.2 `pass1_index/index.omg`
- **`scan_data`:**
  - Parse optional lifetime binder list `<'a, 'b>` after `data Name` into `prog.lifetimes[]`.
  - Parse optional property list `[copy]` / `[linear]` after name/binders (reject duplicate or `[copy, linear]` together). Set `FLAG_COPY` or `FLAG_LINEAR` on `Decl.flags`.
- **`scan_machine`:**
  - Parse optional `<'a, 'b>` lifetime binders into `prog.lifetimes[]`.
  - Parse `@['a] [mutable | write] T` in parameter and return type spans.
- **`resolve_layouts` (2-state fixed-point / post-order pass):**
  - Compute `TypeEntry.copy_kind` for all interned types:
    - Primitives, `@T`, `@[u8]` -> `COPY_COPY`.
    - `@mutable T`, `@write T` -> `COPY_AFFINE`.
    - `[T; N]` -> `T.copy_kind`.
    - `DECL_DATA`: scan fields/variants (2-state loop). If any field is `COPY_LINEAR`, effective `copy_kind = COPY_LINEAR`. If `FLAG_COPY` is set and any field is `!= COPY_COPY` -> fail with `CHK_COPY_CONTAINS_NONCOPY`. Else if `FLAG_COPY` -> `COPY_COPY`; else if `FLAG_LINEAR` -> `COPY_LINEAR`; else `COPY_AFFINE`.
  - Resolve `Decl.ret_lifetime_origin` for borrow-returning machines:
    - If return type has explicit `'a`: find matching param with `'a` (`1..=param_count`); if no param carries `'a`, set `255` (caller-chosen).
    - If return type has elided lifetime: count reference-carrying params; `0` -> `255` (caller-chosen), `1` -> that param's 1-based index, `>= 2` -> fail Pass 1 (ambiguous elision).

### 3.3 `pass2_lower/lower.omg`
- **Explicit `move` & implicit non-copy moves:**
  - When lowering a place expression `x` or `x.f` in value position (RHS of `let`, assignment, call arg, `return`, record/case field):
    - If `type.copy_kind == COPY_COPY`: emit `OP_READ` / `OP_FIELD_READ` (or `OP_DEREF_READ` / `OP_DEREF_FIELD_READ`).
    - If `type.copy_kind != COPY_COPY` (or explicit `move` prefix): emit `OP_MOVE` (for owned place / field) or `OP_DEREF_MOVE_FIELD` (for `r.f` through `@mutable`).
- **Borrows & reborrows (`@['a] [mutable | write] <place>`):**
  - Target is owned `x`: emit `OP_BORROW` (`imm = ACCESS_SHARED / ACCESS_MUT / ACCESS_WRITE`).
  - Target is owned `x.f`: emit `OP_BORROW_FIELD` (`arg0 = pid, arg1 = f_idx, imm = access`).
  - Target is borrow `$r` or `r.f`: emit `OP_REBORROW` (`arg0 = r_pid, arg1 = FIELD_WHOLE | f_idx, imm = access`).
- **Dereference (`$r` and `$r = expr`):**
  - Rvalue `$r`: emit `OP_DEREF_READ`.
  - Lvalue `$r = rhs`: emit `OP_DEREF_WRITE`.
- **String literals `"..."`:** tag their `OP_MAKE_SLICE` (with `arg0 = 0`) so Pass 3 records `loan_origin_param = 255` (image-backed caller-chosen lifetime).

### 3.4 `pass3_check/check.omg`
1. **Pre-pass: `compute_nll_uses(ir, @mutable uses)` (single 2-state loop over `idx = 1..=ir.inst_count`):**
   - Because `FlatIR` is a topological forward DAG, every instruction `idx` only reaches `j > idx`.
   - For each instruction `idx`, update `uses.place_last_use[p] = idx` for every `PlaceId` operand (`arg0`, `dst` for deref writes, `call_args` whose `def_inst` borrowed/read `p`) and `uses.val_last_use[v] = idx` for every `ValId` operand.
   - Then propagate parent lifetimes in one reverse 2-state pass over `idx = ir.inst_count..1`: for `OP_REBORROW` (`dst = v`, `arg0 = parent_p`) stored into `child_p`, set `place_last_use[parent_p] = max(place_last_use[parent_p], place_last_use[child_p])` (and `val_last_use[v]`).
2. **Entry seeding (`seed_places`):**
   - For each `PLACE_PARAM` `p`: set `place_state[p] = PSTATE_INIT`, `place_init_mask[p] = all_fields_mask(ir, p)`, `place_linear_mask[p] = linear_fields_mask(prog, ir, p)`.
   - If `p` is a borrow param (`@T` / `@mutable T` / `@write T`), allocate a root entry loan `lid` with `loan_active = LOAN_ACTIVE`, `loan_kind = access`, `loan_root = p`, `loan_field_mask = FIELD_WHOLE`, `loan_carrier = p`, `loan_origin_param = p_idx`, `place_loan_id[p] = lid`.
3. **Per-instruction checks (all standalone acyclic helpers called from `dispatch_check_inst`):**
   - **`has_loan_conflict(cs, root, mask, need_excl)`** (2-state loop `lid = 1..=cs.loan_count`):
     - Conflict if `loan_active[lid] != LOAN_DEAD && loan_root[lid] == root && (loan_field_mask[lid] & mask) != 0` AND (`need_excl || loan_kind[lid] != ACCESS_SHARED`).
   - **`OP_READ` / `OP_FIELD_READ`:**
     - Require `(place_init_mask[p] & mask) == mask` else `CHK_USE_AFTER_MOVE` (if `place_state[p] == PSTATE_MOVED || PSTATE_PARTIAL`) or `CHK_UNINIT_READ`.
     - Require `!has_loan_conflict(cs, p, mask, false)` else `CHK_BORROW_CONFLICT`.
   - **`OP_MOVE` (`arg0 = p, imm = f_idx`):**
     - `mask = (f_idx == FIELD_WHOLE) ? all_fields_mask(ir, p) : (1u64 << f_idx)`.
     - Require `(place_init_mask[p] & mask) == mask` else `CHK_USE_AFTER_MOVE` / `CHK_UNINIT_READ`.
     - Require `!has_loan_conflict(cs, p, mask, true)` else `CHK_BORROW_CONFLICT`.
     - Clear moved bits: `place_init_mask[p] &= ~mask`; `place_linear_mask[p] &= ~mask`; update `place_state[p]`.
     - If `p` held a borrow (`place_loan_id[p] != 0`), transfer `val_loan_id[dst] = place_loan_id[p]` and clear `place_loan_id[p] = 0` (moving a carrier transfers the loan without ending it).
   - **`OP_STORE` / `OP_FIELD_WRITE`:**
     - Require `!has_loan_conflict(cs, p, mask, true)` else `CHK_BORROW_CONFLICT`.
     - Require `(place_linear_mask[p] & mask) == 0` (cannot overwrite an unconsumed `[linear]` value!) else `CHK_LINEAR_UNCONSUMED`.
     - If `(place_init_mask[p] & mask) != 0` (overwriting live storage), require `ir.places[p].mutable_flag == 1` else `CHK_IMMUTABLE_WRITE`.
     - Set `place_init_mask[p] |= mask`, update `place_state[p]`, set `place_linear_mask[p] |= incoming_linear_mask`.
     - If storing a borrow `ValId` (`val_loan_id[vid] != 0`): bind `loan_carrier[lid] = p`, `place_loan_id[p] = lid`.
   - **`OP_BORROW` / `OP_BORROW_FIELD`:**
     - `mask = (op == OP_BORROW) ? all_fields_mask(ir, p) : (1u64 << f_idx)`.
     - Require `(place_init_mask[p] & mask) == mask` else `CHK_USE_AFTER_MOVE` / `CHK_UNINIT_READ`.
     - If `access != ACCESS_SHARED`: require `ir.places[p].mutable_flag == 1` else `CHK_IMMUTABLE_WRITE`.
     - Require `!has_loan_conflict(cs, p, mask, access != ACCESS_SHARED)` else `CHK_BORROW_CONFLICT`.
     - Allocate `lid`: `loan_active = LOAN_ACTIVE`, `loan_kind = access`, `loan_root = p`, `loan_field_mask = mask`, `loan_val = dst`, `loan_parent = 0`, `loan_origin_param = 0`, `val_loan_id[dst] = lid`.
   - **`OP_REBORROW` (`arg0 = parent_p, arg1 = f_idx, imm = child_access`):**
     - Look up `plid = cs.place_loan_id[parent_p]`. Require `plid > 0 && cs.loan_active[plid] == LOAN_ACTIVE` (not dead, not suspended; if `LOAN_FROZEN`, only `ACCESS_SHARED` child is allowed) else `CHK_BORROW_CONFLICT`.
     - Check reborrow table: `SHARED` parent rejects `MUT`/`WRITE` child; `WRITE` parent rejects `SHARED`/`MUT` child (`CHK_WRITE_ONLY_READ`).
     - Require `(cs.place_rest_mask[parent_p] & child_mask) == 0` else `CHK_RESTORE_MISSING`.
     - Suspend/freeze parent: if `child_access != ACCESS_SHARED` -> `loan_active[plid] = LOAN_SUSPENDED`; else if `loan_kind[plid] == ACCESS_MUT` -> `loan_active[plid] = LOAN_FROZEN`. Increment `loan_child_cnt[plid] += 1`.
     - Allocate child `clid` with `loan_parent = plid`, `loan_root = loan_root[plid]`, `loan_field_mask = child_mask`, `loan_origin_param = loan_origin_param[plid]`, `val_loan_id[dst] = clid`.
   - **`OP_DEREF_READ` / `OP_DEREF_FIELD_READ`:**
     - Require `plid = place_loan_id[p]` active (`LOAN_ACTIVE` or `LOAN_FROZEN`), `loan_kind[plid] != ACCESS_WRITE` (else `CHK_WRITE_ONLY_READ`), and `(place_rest_mask[p] & mask) == 0` (else `CHK_RESTORE_MISSING`).
   - **`OP_DEREF_WRITE` / `OP_DEREF_FIELD_WRITE`:**
     - Require `plid` active (`LOAN_ACTIVE`), `loan_kind[plid] == ACCESS_MUT || ACCESS_WRITE` (else `CHK_IMMUTABLE_WRITE`).
     - If `(place_rest_mask[p] & mask) != 0`: close restoration window `place_rest_mask[p] &= ~mask` (no old value displaced).
     - Else if target field is `[linear]`: reject `CHK_LINEAR_UNCONSUMED` (cannot overwrite live linear value without extracting it).
     - Invalidate facts on `loan_root[plid]`.
   - **`OP_DEREF_MOVE_FIELD`:**
     - Require `plid` active (`LOAN_ACTIVE`), `loan_kind[plid] == ACCESS_MUT` (reject on `SHARED` or `WRITE` -> `CHK_WRITE_ONLY_READ` / `CHK_IMMUTABLE_WRITE`), `(place_rest_mask[p] & mask) == 0` (else `CHK_USE_AFTER_MOVE`).
     - Open window: `place_rest_mask[p] |= mask`.
   - **After each instruction `idx`: `expire_nll_loans(uses, idx, cs)` (2-state loop `lid = 1..=cs.loan_count`):**
     - A loan `lid` is ready to expire when `loan_active[lid] == LOAN_ACTIVE && loan_child_cnt[lid] == 0` AND (`loan_carrier[lid] != 0 && uses.place_last_use[carrier] <= idx` OR `loan_carrier[lid] == 0 && uses.val_last_use[loan_val[lid]] <= idx`).
     - Before expiring a borrow carrier `p`, require `cs.place_rest_mask[p] == 0` else `CHK_RESTORE_MISSING`.
     - Mark `loan_active[lid] = LOAN_DEAD`; if `loan_kind[lid] != ACCESS_SHARED`, invalidate facts on `loan_root[lid]`.
     - If `plid = loan_parent[lid] > 0`: decrement `loan_child_cnt[plid] -= 1`; when `loan_child_cnt[plid] == 0`, restore `loan_active[plid] = LOAN_ACTIVE` (and re-check `plid` in a bounded cascade loop).
   - **`OP_RETURN` (`check_return_inst`):**
     - **Linear & restoration sweep (2-state loop over `p = 1..=ir.place_count`):**
       - Require `cs.place_linear_mask[p] == 0` else `CHK_LINEAR_UNCONSUMED`.
       - Require `cs.place_rest_mask[p] == 0` else `CHK_RESTORE_MISSING`.
     - **Return-borrow escape & lifetime check (when `ir.ret_type` is a borrow/slice):**
       - Look up `lid = cs.val_loan_id[ins.arg0]`. Require `lid > 0`.
       - Let `orig = cs.loan_origin_param[lid]` and `req_orig = prog.decls[ir.decl_id].ret_lifetime_origin`.
       - If `orig == 0` -> `reject(cs, CHK_ESCAPE_LOCAL, ...)`.
       - If `req_orig == 255 && orig != 255` -> `reject(cs, CHK_LIFETIME_MISMATCH, ...)` (cannot return input borrow for caller-chosen lifetime).
       - If `req_orig > 0 && req_orig < 255 && orig != req_orig && orig != 255` -> `reject(cs, CHK_LIFETIME_MISMATCH, ...)` (wrong param lifetime; note image-backed `255` satisfies any lifetime).

### 3.5 `pass4_emit/emit.omg`
- `@write T` uses the exact same 8-byte pointer ABI and frame slot as `@mutable T` (`TYK_BORROW`, `size = 8, align = 8`).
- `OP_BORROW_FIELD`: `lea rax, [rbp - (p.byte_offset - f_off)]`; store to dst val slot.
- `OP_REBORROW`: `mov rax, [rbp - parent.byte_offset]`; if `f_off > 0`, `add rax, f_off`; store to dst val slot.
- `OP_DEREF_READ` / `OP_DEREF_WRITE`: load pointer `mov rcx, [rbp - p.byte_offset]`, then width/sign-aware load/store at `[rcx]`.
- `OP_MOVE` / `OP_DEREF_MOVE_FIELD`: zero-overhead scalar/word copy identical to `OP_READ` / `OP_FIELD_READ` / `OP_DEREF_FIELD_READ` (zero runtime liveness flags, zero drop bitmaps).

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Rule Covered | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Default affine move | `data Box { x: u64; }`: move `b` once to `consume(move b)` | Read or move `b` a second time after `consume(move b)` -> `CHK_USE_AFTER_MOVE` |
| **T2** | `[copy]` declaration & use | `data Pt [copy] { x: u64; y: u64; }`: use `p` twice (`p.x + p.x`, pass `p` twice) | `data Bad [copy] { b: Box; }` (affine field inside `[copy]`) -> `CHK_COPY_CONTAINS_NONCOPY` |
| **T3** | `[linear]` must-consume | `data Tok [linear] { id: u64; }`: transfer `t` to `close(move t)` before return | Drop `t` without transferring/consuming before return -> `CHK_LINEAR_UNCONSUMED` |
| **T4** | `[linear]` across CFG join | Both arms of `transition` consume `t` (or neither consumes and post-join consumes) | True arm consumes `t`, false arm does not, arms join -> `CHK_LINEAR_JOIN_MISMATCH` |
| **T5** | Partial move & sibling access | Move `pair.a` (affine), then read/move disjoint sibling `pair.b` | Move `pair.a`, then read `pair.a` or move whole `pair` -> `CHK_USE_AFTER_MOVE` |
| **T6** | Field-level restoration | `let mutable pair: Pair = ...; consume(move pair.a); pair.a = make_a(); use_pair(move pair);` | Omit `pair.a = make_a();` before `use_pair(move pair)` -> `CHK_USE_AFTER_MOVE` |
| **T7** | Per-field disjoint borrows | `let rx: @mutable u64 = @mutable p.x; let ry: @mutable u64 = @mutable p.y; $rx = 1; $ry = 2;` | `let rx = @mutable p.x; let rx2 = @p.x; $rx = 1; $rx2` -> `CHK_BORROW_CONFLICT` |
| **T8** | NLL last-use loan release | `let r: @mutable u64 = @mutable x; $r = 1; x = 2;` (`r` unused after line 2) | `let r = @mutable x; $r = 1; x = 2; $r` (`r` still live across `x = 2`) -> `CHK_BORROW_CONFLICT` |
| **T9** | Reborrow lineage & suspension | `let r2: @mutable u64 = @mutable $r1; $r2 = 5; $r1 = 6;` (`r2` ends before `$r1 = 6`) | `let r2 = @mutable $r1; $r1 = 6; $r2 = 5;` (`r1` used while `r2` active) -> `CHK_BORROW_CONFLICT` |
| **T10** | Borrowed-storage restoration window | Move `r.box` out of `r: @mutable Wrap`, assign `r.box = new_box`, return | Move `r.box` out of `r: @mutable Wrap` and return (or read `r.box`) without replacing -> `CHK_RESTORE_MISSING` |
| **T11** | `@write T` authority | Pass `@write x` to `init_w(w: @write u64) { $w = 42; }` and `@write $w` reborrow | Read `$w` or form `@$w` / `@mutable $w` inside `init_w` -> `CHK_WRITE_ONLY_READ` |
| **T12** | Lifetimes & return-borrow escape | `machine id<'a>(x: @'a u64) -> @'a u64 { x }` and `machine tag() -> @[u8] { "ok" }` | (a) Return `@local` -> `CHK_ESCAPE_LOCAL`; (b) `machine bad<'a>(x: @[u8]) -> @'a [u8] { x }` -> `CHK_LIFETIME_MISMATCH` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA in `CfgStates`:** Never nest `[CheckState; 32]` or `[Loan; 64]` arrays inside `CfgStates`. Keep every per-block array flat 1D (`blk * 128 + p` or `blk * 64 + lid`) so Psi 05/06 field-path tracking stays $O(\text{fields})$, not $O(\text{blocks} \times \text{fields})$.
2. **Strict 2-state loops + acyclic helpers:** Every loop (`compute_nll_uses`, `has_loan_conflict`, `expire_nll_loans`, `check_return_linear_loop`, `store/load/merge_cfg_state`) must be a 2-state tail-recursive loop (`walk` <-> `step`) calling standalone acyclic helpers. Never put a nested loop or multi-branch state machine inside a loop SCC.
3. **Bitmask-per-place over subplace tables:** Encoding field init/linear/restoration state as `u64` masks per `PlaceId` eliminates nested field loops during move/borrow/join checks (constant-time `&`, `|`, `~`).
4. **Explicit bounds guards on every index:** Guard every `PlaceId < 128`, `ValId < 512`, `LoanId < 64`, `BlockId < 32` at the loop/helper entry so `source-rust` discharges array bounds in $O(1)$ without widening.
5. **No large struct copies by value:** Pass `@CheckState`, `@mutable CheckState`, `@CfgStates`, `@mutable CfgStates`, `@NllUses` by reference; never return a `CheckState` or `Loan` array by value.
