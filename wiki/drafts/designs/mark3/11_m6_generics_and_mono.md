# MARK III Milestone 6 Blueprint: Generics, Width/Const Params, Bounds, Type Aliases & Monomorphization

**Builds on:** M1 (`07_tier1_blueprints.md` — DAG CFG), M2 (`TypeEntry` table, low-address frame layout), M3 (`data`+`case` sums, `requires`/`ensures`), M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, FNV-1a hash tables, Win64/SysV64 ABIs), M5 (`10_m5_ownership_loans_lifetimes.md` — `[copy]`/`[linear]`, lifetimes).  
**Governing Spec:** `wiki/spec/language/generics.md`, `wiki/spec/language/numeric_values.md`, `wiki/spec/language/ownership.md`, `wiki/spec/language/lifetimes.md`.

---

## 1. Spec Rules Summary

### 1.1 Generic Declarations & Binder Ordering
- **Spec:** `wiki/spec/language/generics.md#applications-and-specialization`, `#value-binders-and-const-requirements`, `#typed-static-parameters`; `wiki/spec/language/lifetimes.md#binders-and-source-applications`.
- Both `data` and `machine` declare angle-bracket generic lists: `<'a, T [copy], const N: u64>`.
- **Ordering:** Lifetime binders (`'a`) precede type/const/implementation parameters. Lifetimes are erased regions and **never** enter monomorphization keys (`lifetimes.md#binders-and-source-applications`).
- **Value vs. `const` binders:** `const N: u64` requires a statically known value at specialization (usable in `[T; N]`, `u<N>`, `i<N>`, layouts, and expressions). Non-`const` value binders (`N: u64`) are runtime-capable and reject in static-only positions (`[T; N]`, `u<N>`).
- **Trait/conformance bounds (M7 hook):** Omega passes trait implementations as explicit `const` parameters (`const Order: Ranked<T>`, `generics.md#typed-static-parameters`), not `T: Trait` colon bounds. M6 parses `const Name: Trait<...>` into `GPARAM_TRAIT_IMPL` and stubs resolution cleanly for M7.
- **Nested machines:** Lexically nested machines inside a generic outer machine inherit the enclosing static substitution (`generics.md#applications-and-specialization`); distinct outer instantiations never merge.

### 1.2 Width-Indexed Integers (`u<N>` / `i<N>` and `uN` / `iN`)
- **Spec:** `wiki/spec/language/numeric_values.md#width-indexed-integers`, `wiki/spec/language/generics.md#integer-carrier-constraints`.
- `u<N>` and `i<N>` take a positive (`N >= 1`) proof-static `u64` width. Concrete decimal spellings (`u1`, `i1`, `u13`, `u32`, `i24`) abbreviate `u<N>`/`i<N>`: `u32` and `u<32>` normalize to the **exact same** `TypeEntry`.
- Zero widths (`u<0>`, `i<0>`) and runtime widths reject (`CHK_INVALID_WIDTH`).
- Unsigned range is `[0, 2^N - 1]`; signed range is `[-2^(N-1), 2^(N-1) - 1]`. M6 realizes `1 <= N <= 64` natively in single-word storage (`byte_size`/`align`: `1` for `1..=8`, `2` for `9..=16`, `4` for `17..=32`, `8` for `33..=64`) and fails closed on `N > 64` with `CHK_WIDTH_OVER_LIMIT` (distinct from semantic invalidity per `numeric_values.md#storage-and-realization`).

### 1.3 Transparent Type Aliases (Spec Syntax Clarification)
- **Spec:** `wiki/spec/language/generics.md#transparent-type-aliases`.
- **Important spec rule:** Omega spells transparent type aliases with **`data`**, NOT a `type` keyword:
  ```omega
  public data ByteBuffer<const Capacity: u64> = Buffer<u8, Capacity>;
  data SmallBytes = ByteBuffer<64>;
  ```
- Expansion substitutes exact declaration identities, validates all underlying arguments and obligations, and precedes canonical type identity. An alias and its expansion are the **same type** (identical layout, ABI, multiplicity, and ownership).
- Expansion must be acyclic, including indirect and growing generic cycles (`data Loop<T> = Loop<Box<T>>;`), rejecting with `CHK_ALIAS_CYCLE`.

### 1.4 Explicit Application & Call-Site Type Inference
- **Spec:** `wiki/spec/language/generics.md#source-spelling`, `#applications-and-specialization`, `#inferring-operand-types-from-a-generic-result`.
- **Type position:** `Foo<u64, 4>`, `u<13>`, `ByteBuffer<64>`.
- **Expression position:** Turbofish `::<...>` (`id::<u64>(x)`, `|mod|::f::<u32>(x)`, `Pair::<u64, u8> { a: 1, b: 2 }`).
- **Call-site inference:** When `::<...>` is omitted on a call `id(x)`, structurally unify formal parameter types against actual argument `TypeId`s (and expected destination `TypeId` when available). Repeated occurrences of a parameter must agree on the exact normalized `TypeId` / `u64` const; missing, underdetermined, or conflicting bindings reject (`CHK_GENERIC_INFER_FAIL`).

### 1.5 Bounds Syntax & Instantiation Checking (Spec Syntax Clarification)
- **Spec:** `wiki/spec/language/ownership.md#property-declarations`, `wiki/spec/language/generics.md#static-type-equality`.
- **Important spec rule:** Multiplicity bounds attach as **lowercase bracket properties on the type parameter**, e.g. `data Box<T [copy]> [copy] { v: T; }` or `machine dup<T [copy]>(x: T) -> ...` (admits `copy` and `linear`). Colon bounds (`T: copy`) are explicitly forbidden by `ownership.md#property-declarations`.
- At instantiation: `T [copy]` requires `concrete_ty.copy_kind == COPY_COPY`; `T [linear]` requires `concrete_ty.copy_kind == COPY_LINEAR`; mismatch rejects (`CHK_BOUND_FAILED`).
- **Static type-equality clauses:** `requires T == u32 || T == u64` (`generics.md#static-type-equality`) checks the substituted `TypeId` against the disjunction of normalized target `TypeId`s; failure rejects (`CHK_TYPE_EQ_FAILED`).

### 1.6 Monomorphization Semantics
- **Spec:** `wiki/spec/language/generics.md#closed-applications-and-canonical-identity`, `#finite-specialization-boundary`.
- Every distinct concrete tuple `(template_decl_id, concrete_type_args[], concrete_const_args[])` (lifetimes erased) maps to **one** concrete `Decl` (`DECL_DATA` or `DECL_MACHINE`), one `TypeEntry` (for `data`), and one lowered/checked/emitted `FlatIR` (for `machine`).
- Enforces a strict instantiation depth cap (`MAX_MONO_DEPTH = 16`) and table cap (`MAX_MONOS = 128`) so infinite polymorphic recursion (`f<T> -> f<Box<T>>`) fails closed (`CHK_MONO_DEPTH`).

---

## 2. Data Structures (SoA, Fixed-Capacity, M4-Scaled)

All capacities align with M4's `MAX_*` constants (`MAX_DECLS = 512`, `MAX_PARAMS = 1024`, `MAX_MEMBERS = 512`, `MAX_REQS = 256`). Bump `ProgramArena.types` to `MAX_TYPES = 256` to hold monomorphized concrete types.

### 2.1 `arena/program.omg` Additions
- **Declaration kinds & flags:**
  ```omega
  public const DECL_ALIAS: u8 = 4;            // `data Name<...> = TypeExpr;`
  public const FLAG_GENERIC_TEMPLATE: u8 = 32; // Has >= 1 non-lifetime generic param; not emitted directly.
  public const REQ_TYPE_EQ: u8 = 4;           // `requires T == Type` (disjunction group in reqs[]).
  ```
- **Generic parameter table (`MAX_GPARAMS = 256`, 1-based sentinel 0):**
  ```omega
  public const GPARAM_NONE: u8 = 0;
  public const GPARAM_LIFETIME: u8 = 1;   // `'a` (erased from MonoKey)
  public const GPARAM_TYPE: u8 = 2;       // `T` or `T [copy]` / `T [linear]`
  public const GPARAM_CONST: u8 = 3;      // `const N: u64`
  public const GPARAM_TRAIT_IMPL: u8 = 4; // `const Order: Trait<T>` (M7 stub)

  public const BOUND_NONE: u8 = 0;
  public const BOUND_COPY: u8 = 1;
  public const BOUND_LINEAR: u8 = 2;

  public data GenericParam [copy] {
      kind: u8;         // GPARAM_*
      prop_bound: u8;   // BOUND_* (for GPARAM_TYPE)
      const_ty_id: u16; // Carrier TypeId for GPARAM_CONST (e.g. TY_U64)
      name_start: u64;  // Identifier span in src
      name_len: u64;
  }
  ```
- **`Decl` additions:**
  ```omega
  first_gparam: u64;     // Contiguous slice start in ProgramArena.gparams[]
  gparam_count: u64;     // Total generic params (lifetimes prefix + type/const params)
  alias_type_start: u64; // RHS type span for DECL_ALIAS (0 otherwise)
  alias_type_len: u64;
  mono_origin_decl: u64; // Template DeclId for monomorphized clones (0 for non-mono)
  mono_id: u64;          // 1-based MonoId in MonoTable (0 for non-mono)
  ```
- **`TypeEntry` additions (continuing after `TYK_SUM = 6`):**
  ```omega
  public const TYK_TYPE_ALIAS: u8 = 7;  // Unexpanded alias ref (decl_id = alias DeclId)
  public const TYK_PARAM_REF: u8 = 8;   // Generic param ref (decl_id = owner DeclId, array_len = gparam_idx)
  public const TYK_GENERIC_APP: u8 = 9; // Uninstantiated template app (decl_id = template DeclId, elem_ty = arg_slice_id)
  ```
  *Invariant:* `TYK_TYPE_ALIAS`, `TYK_PARAM_REF`, and `TYK_GENERIC_APP` exist only during Pass 1 / inference. Every monomorphized `data` produces a concrete `TYK_RECORD` / `TYK_SUM` pointing to its concrete `decl_id`; Pass 3 and Pass 4 **never** see uninstantiated type kinds.
- **`ProgramArena` additions:**
  ```omega
  gparams: [GenericParam; 256]; // 1..=gparam_count
  gparam_count: u64;            // <= 255
  types: [TypeEntry; 256];      // Scaled from 128 -> 256
  ```

### 2.2 `pass1_5_mono/mono.omg` — Flat SoA `MonoTable` & `TypeSubst`
- **Fixed substitution frame** (passed by `@TypeSubst`, never heap-allocated):
  ```omega
  public const MAX_MONO_ARGS: u64 = 4; // Max non-lifetime generic args per decl
  public const MAX_MONOS: u64 = 128;   // 1..=127 live instantiations
  public const MAX_MONO_DEPTH: u64 = 16;

  public data TypeSubst [copy] {
      template_decl: u64;     // Owning generic template DeclId (0 = non-generic)
      arg_count: u8;          // <= 4 (non-lifetime args only)
      arg_kinds: [u8; 4];     // GPARAM_TYPE or GPARAM_CONST
      arg_types: [u16; 4];    // Concrete TypeId for GPARAM_TYPE slots
      arg_consts: [u64; 4];   // Concrete u64 value for GPARAM_CONST slots
  }
  ```
- **Interned `MonoTable` (flat 1D SoA — zero nested structs, doubles as FIFO worklist):**
  ```omega
  public const MONO_PENDING: u8 = 1; // Concrete Decl created; machine body not yet lowered/checked/emitted
  public const MONO_DONE: u8 = 2;

  public data MonoTable {
      // Indexed by MonoId 1..=mono_count (0 = sentinel):
      template_decl: [u64; 128];
      arg_count: [u8; 128];
      // Flattened 1D [mono_id * 4 + k] (size 128 * 4 = 512):
      arg_kinds: [u8; 512];
      arg_types: [u16; 512];
      arg_consts: [u64; 512];

      concrete_decl: [u64; 128]; // Allocated concrete DeclId in ProgramArena.decls[]
      concrete_ty: [u16; 128];   // Interned TypeId (for DECL_DATA instantiations)
      mangle_hash: [u64; 128];   // Deterministic FNV-1a hash of (template_name, arg_types, arg_consts)
      state: [u8; 128];          // MONO_PENDING / MONO_DONE
      depth: [u8; 128];          // Instantiation recursion depth (<= MAX_MONO_DEPTH)

      buckets: [u16; 256];       // Open-addressed FNV-1a hash table -> MonoId (0 = empty)
      mono_count: u64;           // Always <= 127
      work_head: u64;            // Next MonoId to lower/check/emit (1..=mono_count)
      err_code: u8;              // CHK_* code on failure
      ok: bool;
  }
  ```
- **New diagnostic codes** (continuing after M5's `CHK_COPY_CONTAINS_NONCOPY = 24`):
  ```omega
  public const CHK_GENERIC_ARITY: u8 = 25;
  public const CHK_BOUND_FAILED: u8 = 26;
  public const CHK_ALIAS_CYCLE: u8 = 27;
  public const CHK_MONO_DEPTH: u8 = 28;
  public const CHK_INVALID_WIDTH: u8 = 29;
  public const CHK_WIDTH_OVER_LIMIT: u8 = 30;
  public const CHK_GENERIC_INFER_FAIL: u8 = 31;
  public const CHK_TYPE_EQ_FAILED: u8 = 32;
  ```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- **No new keywords required:** `data`, `const`, `::`, `<`, `>`, `[`, `]`, `=`, and `'ident` (M5) already exist.
- **Nested `>>` splitting:** Keep `TOK_SHR` (`>>`) in the lexer so shift expressions remain unchanged. In the type-argument parser (`parse_type_expr`), track a 1-bit `pending_gt: u8` on the cursor: when expecting `>` and seeing `TOK_SHR`, consume the token and set `pending_gt = 1`; the next closing `>` consumes `pending_gt` without advancing the token index.

### 3.2 `pass1_index/index.omg`
1. **Generic parameter list (`scan_gparams`):**
   - After `data Name` or `machine Name`, if `TOK_LT`, parse comma-separated binders until `TOK_GT`:
     - `'ident` -> `GPARAM_LIFETIME` (must precede all non-lifetime binders; reject out-of-order lifetimes).
     - `const ident : Type` -> `GPARAM_CONST` (record `const_ty_id`; if `Type` names a `DECL_TRAIT`, record `GPARAM_TRAIT_IMPL` for M7).
     - `ident [[copy | linear]]` -> `GPARAM_TYPE` (reject `[copy, linear]` together or colon syntax `T: copy`).
   - If any non-lifetime `GPARAM_*` exists, set `Decl.flags |= FLAG_GENERIC_TEMPLATE`.
2. **Transparent type aliases (`scan_data`):**
   - After `data Name[<...>][[props]]`, if next token is `TOK_EQ`, scan the RHS type span up to `TOK_SEMI` and emit `DECL_ALIAS` with `(alias_type_start, alias_type_len)`.
3. **Width-indexed integers (`resolve_type_span`):**
   - Match `u<Expr>` / `i<Expr>` (evaluating static const expression `Expr` via `eval_static_u64` under active `@TypeSubst`) and decimal abbreviations `u<digits>` / `i<digits>` (`u1`..`u64`, `i1`..`i64`, rejecting `u0`/`i0` with `CHK_INVALID_WIDTH` and `> 64` with `CHK_WIDTH_OVER_LIMIT`).
   - Intern as `TYK_PRIM` with `bit_width = N`, `TYF_SIGNED` (for `i`), and `byte_size`/`align = width_to_bytes(N)` (`1/2/4/8`). Because `type_entry_eq` compares `(kind, flags, bit_width)`, `u<32>` and `u32` automatically return the exact same `TypeId` (`TY_U32 = 4`).
4. **Alias expansion with cycle detection (`expand_alias_type`):**
   - Maintain a fixed active-alias stack `active: [u64; 16], depth: u64` during type resolution.
   - Before expanding `DECL_ALIAS` `d`, scan `active[0..depth]` (2-state loop); if `d` is already present or `depth >= 16` -> fail with `CHK_ALIAS_CYCLE`.
   - Push `d`, build child `TypeSubst` from alias arguments, resolve `(d.alias_type_start, d.alias_type_len)` under that `TypeSubst`, and pop `d`.
5. **Type-equality clauses (`scan_requires`):**
   - Recognize `requires T == Type (|| T == Type)*` where `T` matches a `GPARAM_TYPE` on the owning `Decl`; record each allowed target in `prog.reqs[]` with `op = REQ_TYPE_EQ`.
6. **Layout resolution (`resolve_layouts`):**
   - Skip `DECL_DATA` with `FLAG_GENERIC_TEMPLATE` set (instantiated per concrete tuple in `mono.omg`). Non-generic `DECL_DATA` and concrete `DECL_ALIAS` resolve normally.

### 3.3 `pass1_5_mono/mono.omg` — On-Demand Monomorphization + 2-State Worklist
- **`instantiate_decl(src, prog, mono, template_id, subst, depth) -> u64` (returns concrete `DeclId`, or `0` on error):**
  1. **Lookup / Deduplicate (O(1) 2-state probe):** Compute `h = fnv1a_mono_key(template_id, subst)` and probe `mono.buckets[256]`. If an entry matches `(template_id, arg_count, arg_kinds, arg_types, arg_consts)`, return `mono.concrete_decl[mid]` immediately.
  2. **Guards & Bounds Validation:**
     - Require `depth < MAX_MONO_DEPTH` (else `CHK_MONO_DEPTH`) and `mono.mono_count < 127`.
     - Verify non-lifetime arity matches `template.gparam_count - template.lifetime_count` and each arg kind matches `GPARAM_TYPE` / `GPARAM_CONST` (else `CHK_GENERIC_ARITY`).
     - For each `GPARAM_TYPE` with `prop_bound != BOUND_NONE`: check `prog.types[arg_ty].copy_kind` against `BOUND_COPY` (`COPY_COPY`) / `BOUND_LINEAR` (`COPY_LINEAR`); fail `CHK_BOUND_FAILED` on mismatch.
     - For each `REQ_TYPE_EQ` group on `template_id`: verify the substituted `TypeId` matches at least one disjunct; fail `CHK_TYPE_EQ_FAILED` on mismatch.
  3. **Allocate Concrete `Decl` & Register Early (handles recursive generic data/machines):**
     - Bump `new_decl_id = prog.decl_count + 1` and `new_mid = mono.mono_count + 1`.
     - Copy header metadata from `prog.decls[template_id]` with `FLAG_GENERIC_TEMPLATE` **cleared**, `mono_origin_decl = template_id`, `mono_id = new_mid`.
     - Record `mono` SoA arrays + insert into `mono.buckets[]` **before** resolving fields/params so recursive self-calls (`f::<T>`) hit the cache immediately!
  4. **Instantiate `DECL_DATA`:**
     - Clone each `Member` from `template.first_member..`, resolving its `(type_start, type_len)` under `subst` (which may recursively call `instantiate_decl` at `depth + 1` for nested generic fields!).
     - Run `resolve_single_data_layout(prog, new_decl_id)` (exact alignment/size + M5 `[copy]`/`[linear]` field validation) and intern the resulting `TYK_RECORD` / `TYK_SUM` into `prog.types[]`. Mark `mono.state[new_mid] = MONO_DONE`.
  5. **Instantiate `DECL_MACHINE`:**
     - Clone each `Param` with its type resolved under `subst`; resolve `ret_type` under `subst`; clone `ReqClause`s (evaluating any `const` param immediates).
     - Leave `mono.state[new_mid] = MONO_PENDING` so the top-level driver worklist lowers, checks, and emits it.
- **Top-Level Driver Worklist (2-state loop in `main.omg` / driver):**
  1. Lower -> Check -> Emit every non-template `DECL_MACHINE` (`(flags & FLAG_GENERIC_TEMPLATE) == 0 && mono_origin_decl == 0`), passing `@mutable mono` to Pass 2 so any generic types/calls enqueue into `MonoTable`.
  2. Then run a single 2-state loop `while mono.work_head <= mono.mono_count`:
     - Pop `mid = mono.work_head; mono.work_head += 1`.
     - If `mono.state[mid] == MONO_PENDING`, reconstruct `subst` from `mono` SoA arrays, run **Pass 2 (`lower_machine_with_subst`) -> Pass 3 (`check_machine`, unchanged!) -> Pass 4 (`emit_x64`, unchanged!)** on `mono.concrete_decl[mid]`, and set `mono.state[mid] = MONO_DONE`.
     - Any new generic instantiations discovered inside that body simply append to `mono.mono_count` and are drained by the same 2-state loop!

### 3.4 `pass2_lower/lower.omg`
- Thread `subst: @TypeSubst` through type resolution, expression lowering, and nested-machine lowering (zero-initialized empty `TypeSubst` for concrete machines).
- **Const params in expressions:** In `lower_primary`, if an identifier matches a `GPARAM_CONST` in `subst`, emit `OP_CONST_INT(const_ty_id, subst.arg_consts[k])`.
- **Generic types & record literals:** Resolve `Foo<u64, 4>` via `expand_alias_type` / `instantiate_decl` -> concrete `TypeId` (`TYK_RECORD` / `TYK_SUM`).
- **Generic calls & inference (`lower_call`):**
  - If callee `Decl` has `FLAG_GENERIC_TEMPLATE`:
    - If `::<...>` is present: parse explicit type/const args under current `subst`.
    - If omitted: lower actual argument expressions first, then call `infer_call_generic_args(prog, callee_decl, arg_types, expected_ret_ty, @mutable call_subst)` (2-state loop unifying formal param type spans against actual `TypeId`s, including inside `@T`, `@mutable T`, `[T; N]`, `u<N>`, and concrete generic `data` apps; verify all non-lifetime params are bound and consistent, else `CHK_GENERIC_INFER_FAIL`).
    - Call `concrete_id = instantiate_decl(src, prog, mono, callee_decl, @call_subst, cur_depth + 1)`.
    - Emit `OP_CALL` / `OP_TAIL_CALL` targeting `concrete_id` (concrete `DeclId`).

### 3.5 `pass3_check/check.omg` & `pass4_emit/emit.omg`
- **Zero generic logic in Pass 3:** Pass 3 only checks concrete `Decl`s and concrete `FlatIR`.
- **Width-indexed `u<N>`/`i<N>` (`1 <= N <= 64`) in Pass 3 & Pass 4:**
  - `check.omg`: compute `carrier_max(ty)` (`bit_width == 64 ? u64::MAX : (1u64 << bit_width) - 1`) and signed `[-2^(N-1), 2^(N-1)-1]` directly from `TypeEntry.bit_width` instead of a 4-way switch on `8/16/32/64`.
  - `emit.omg`: for wrapping/bitwise ops on non-hardware widths (`bit_width` not in `{8, 16, 32, 64}`), emit `and rax, mask` (unsigned) or `shl rax, 64-N; sar rax, 64-N` (signed).
- **Deterministic Symbol Naming (`emit.omg`, `elf64.omg`, `pe64.omg`):**
  - Internal cross-machine calls already patch by numeric `DeclId` via `OutputBuffer.decl_offsets[decl_id]` and `FIXUP_CALL`, so monomorphized machines can never collide internally.
  - For exported/debug symbols (ELF `.symtab` / PE COFF / Mach-O), format `<base_name>__m<mono_id>_<hex8(mono.mangle_hash[mono_id])>` using the deterministic FNV-1a hash of `(template_name, canonical_arg_types, arg_consts)` — guaranteeing unique, reproducible labels across all targets.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Rule Covered | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Generic `data` & arity | `data Pair<A, B> { a: A; b: B; }` instantiated as `Pair<u64, u8>` and `Pair<u32, u32>` with distinct layouts | `Pair<u64>` (too few args) or `Pair<u64, u8, u8>` (too many args) -> `CHK_GENERIC_ARITY` |
| **T2** | Generic `machine` + turbofish & dedup | `machine id<T>(x: T) -> T { x }` called twice as `id::<u64>(7)` and once as `id::<u8>(3)` (only 2 monos emitted) | `id::<u8>(300)` (literal overflows instantiated `u8`) -> `CHK_OVERFLOW` / `CHK_TYPE_MISMATCH` |
| **T3** | Call-site type inference | `id(42u64)` and `first(Pair::<u64, u8> { a: 9, b: 1 })` infer `T = u64` without `::<...>` | `same(1u64, 2u32)` on `machine same<T>(a: T, b: T) -> T` (conflicting `T`) -> `CHK_GENERIC_INFER_FAIL` |
| **T4** | Const generic array length | `data Buf<T, const N: u64> { items: [T; N]; }` with `Buf<u8, 4>` and `len_of::<4>() -> 4` | Passing a runtime param `n: u64` as `const N` in `Buf<u8, n>` -> `CHK_GENERIC_ARITY` |
| **T5** | Width-indexed `u<N>`/`i<N>` & `uN`/`iN` | `u13` / `u<13>` (value `8191`), `i<5>` (`-16..=15`), and `u<32>` interchangeable with `u32` | `u<0>` / `i0` -> `CHK_INVALID_WIDTH`; `u<65>` -> `CHK_WIDTH_OVER_LIMIT` |
| **T6** | Transparent `data` type aliases | `data ByteBuf<const N: u64> = Buf<u8, N>; data Small = ByteBuf<4>;` passed where `Buf<u8, 4>` is expected | `data Loop<T> = Loop<Box<T>>;` (growing alias cycle) -> `CHK_ALIAS_CYCLE` |
| **T7** | Property bounds (`T [copy]` / `[linear]`) | `data Box<T [copy]> [copy] { v: T; }` instantiated with `u64` (copied twice) | `Box<Handle>` where `data Handle { id: u64; }` is affine (non-`[copy]`) -> `CHK_BOUND_FAILED` |
| **T8** | Static type-equality `requires` | `machine dbl<T>(x: T) -> T requires T == u32 \|\| T == u64 { x + x }` called with `u64` | `dbl::<u8>(1u8)` (fails `T == u32 \|\| T == u64`) -> `CHK_TYPE_EQ_FAILED` |
| **T9** | Nested `>>` generics & nested machines | `Box<Pair<u64, u8>>` (`>>` split) and nested `step` machine inside generic `machine fold<T>(...)` | Malformed `Box<Pair<u64, u8>` (missing closing `>`) -> Pass 1 parse error |
| **T10** | Recursion depth cap | Bounded recursive generic instantiation (depth 3, e.g. `Wrap<Wrap<Wrap<u64>>>`) | Infinite polymorphic recursion `machine inf<T>(x: T) -> u64 { inf::<Box<T>>(Box { v: x }) }` -> `CHK_MONO_DEPTH` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA in `MonoTable`:** Store `arg_kinds`, `arg_types`, `arg_consts` as flat `[T; 512]` indexed by `mid * 4 + k`, never `[MonoEntry; 128]` with nested arrays, keeping Psi 05/06 field-path tracking $O(\text{fields})$.
2. **Strict 2-state loops + acyclic helpers:** Every loop (`mono_lookup`, `expand_alias_cycle_check`, `infer_call_generic_args`, `drain_mono_worklist`, `clone_template_members`) must be a 2-state tail-recursive loop (`walk` <-> `step`) calling standalone acyclic helpers.
3. **Pass 3/4 isolation:** Monomorphization materializes ordinary concrete `Decl`s and `TypeEntry`s before Pass 3/4 run, so `check.omg` and `emit.omg` pay **zero** extra CFG branching or state-array overhead for generics.
4. **Explicit bounds guards on every index:** Guard `mid < 128`, `k < 4`, `depth < 16`, `type_id < 256`, `decl_id < 512`, `gparam_idx < 256` at every helper/loop entry so `source-rust` discharges array bounds in $O(1)$.
5. **Pass large tables by reference:** Always pass `@ProgramArena` / `@mutable ProgramArena`, `@MonoTable` / `@mutable MonoTable`, and `@TypeSubst` by reference; never return `MonoTable` by value.
