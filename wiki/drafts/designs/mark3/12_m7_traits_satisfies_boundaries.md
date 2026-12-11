# MARK III Milestone 7 Blueprint: Traits, `satisfies`, and `boundary` Providers (`R::op(...)`)

**Builds on:** M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, FNV-1a hash tables, Win64/SysV64 ABIs) and M6 (`11_m6_generics_and_mono.md` — `GenericParam`, `GPARAM_TRAIT_IMPL`, `TypeSubst`, `MonoTable`, worklist driver).  
**Governing Spec:** `wiki/spec/language/conformances.md`, `wiki/spec/language/generics.md`, `wiki/spec/language/effects.md`, `wiki/spec/build/provider_selection.md`, `wiki/spec/build/entry_roots.md`, `wiki/spec/terminal-psi/boundary_calls.md`.

---

## 1. Spec Rules Summary

### 1.1 `trait` Declarations (Data and Code Are Independent)
- **Spec:** `wiki/spec/language/conformances.md#data-and-code-are-independent`, `#declaration-and-selection`, `#implementations-are-operation-records`, `#complete-row-identity`.
- **No `self`, `Self`, or methods on data:** Data declares storage; traits declare named machine requirements over explicit type and const parameters (`trait Ranked<Element> { ... }`). Data never satisfies traits.
- **Syntax:**
  ```omega
  public trait Ranked<Element> [: Parent<Element>] {
      requires OtherParent<Element>;                 // Normalizes identically to `: OtherParent<Element>`
      machine before(left: @Element, right: @Element) -> bool; // Required operation (bodyless, ends with `;`)
      machine after(left: @Element, right: @Element) -> bool { // Optional default body
          Ranked::before(right, left)
      }
  }
  ```
- **Clauses:** Machine clauses (`requires`, `ensures`, `reaches`, `crashes`, `terminates`) omit internal semicolons; bodyless requirements end with one `;` (`wiki/spec/language/effects.md#declarations`).
- **Inheritance:** Ordinary `trait`s cannot inherit a `boundary trait` (`conformances.md#complete-row-identity`).

### 1.2 `satisfies` Conformances & Complete Row Checking
- **Spec:** `wiki/spec/language/conformances.md#declaration-and-selection`, `#implementations-are-operation-records`, `#exact-requirement-edges`, `#binding-a-machine-to-a-requirement`.
- **Named conformance:** No `impl Trait for Type`. Multiple named implementations for the same type coexist because callers choose explicitly, with no implicit lookup:
  ```omega
  public PowerOrder satisfies Ranked<Card> {
      machine before(left: @Card, right: @Card) -> bool { left.power < right.power }
  }
  WireCodec satisfies Codec<Message> {
      Codec::encode = |encoder_library|::encode;     // Selection row: reuses existing machine, no wrapper
      Codec::decode = |decoder_library|::decode;
  }
  ```
- **Generic conformances** declare their own generic parameters (`public PairOrder<First, Second> satisfies Ranked<Pair<First, Second>> { ... }`).
- **Exact requirement edge:** `machine handler(...) satisfies Trait<...>::operation { ... }` binds a standalone machine to one requirement (at most one per machine).
- **Checking rules:**
  1. **Complete coverage:** Supply every required operation from the trait and inherited parents **exactly once** (inline body, selection row, or trait default). Pass 1 rejects missing operations without defaults (`CHK_TRAIT_MISSING_OP`) and duplicates (`CHK_TRAIT_DUPLICATE_OP`).
  2. **Signature and contract checks:** Each implementation must match parameter count, normalized parameter `TypeId`s, and return `TypeId` (`CHK_TRAIT_SIG_MISMATCH`), with preconditions no stronger and postconditions at least as strong (`CHK_TRAIT_CONTRACT_MISMATCH`).
  3. **No implicit binding:** Plain machines bind to `Trait::operation` only via a `satisfies` block, selection row, or `(target_machine satisfies Trait::operation)` (`conformances.md#binding-a-machine-to-a-requirement`).

### 1.3 Static Trait Dispatch via M6's `const Impl: Trait<Element>`
- **Spec:** `wiki/spec/language/generics.md#typed-static-parameters`, `#static-calls`, `#generic-machine-requirements`.
- Generic machines take trait implementations as typed `const` parameters and call operations via `Impl::operation(...)`:
  ```omega
  machine comes_first<Element, const Order: Ranked<Element>>(left: @Element, right: @Element) -> bool {
      Order::before(left, right)
  }
  let ordered: bool = comes_first::<Card, PowerOrder>(@left, @right);
  ```
- **No dynamic dispatch:** Monomorphization specializes `comes_first` for `Order = PowerOrder` and lowers `Order::before(...)` to a static `OP_CALL` to `PowerOrder::before`—no vtables, fat pointers, or hidden receivers.

### 1.4 `boundary` Traits, Provider Selection, and `ProgramEntry`
- **Spec:** `wiki/spec/language/effects.md#declarations`, `#boundary-services-with-parameters`, `#open-callable-contracts`; `wiki/spec/language/conformances.md#boundary-slots-as-static-implementations`, `#binding-a-machine-to-a-requirement`; `wiki/spec/build/provider_selection.md#declaration-and-choice`, `#build-owned-target-selection`; `wiki/spec/build/entry_roots.md#slots`, `#source-selection-is-not-invocation`, `#entry-shape-and-arrival-bridge`; `wiki/spec/terminal-psi/boundary_calls.md#call-and-requirement-identity`, `#scalar-requires`, `#checked-providers`.
- **Closed-contract rule:**
  ```omega
  public boundary trait TimeObservation {}                  // Memberless service identity
  public boundary trait Console {
      machine write_byte(byte: u8) reaches StandardOutput crashes none;
  }
  public boundary trait WallClock: ClockOps<NoState> {}     // Inherits ordinary trait
  ```
  Every `boundary trait` requirement **must** declare explicit `reaches` and `crashes` clauses; Pass 1 rejects open contracts (`CHK_BOUNDARY_OPEN_CONTRACT`).
- **Calling `Requirement::operation(...)`:** Callers invoke boundary operations by static path (`Console::write_byte(byte)`, `Sensor::<17u64>::read()`), with no hidden handle.
- **Boundary slot as static implementation:** With `boundary trait WallClock: ClockOps<NoState> {}`, pass `WallClock` for `const Clock: ClockOps<NoState>` (`stamp::<NoState, WallClock>(...)`); calls keep the boundary route and published contract (`conformances.md#boundary-slots-as-static-implementations`).
- **Provider binding and `ProgramEntry`:**
  - Providers are ordinary named conformances (`public LinuxConsole satisfies Console { ... }`, `public TestConsole satisfies Console { ... }`). Target-prefixed machines are retired (`provider_selection.md#build-owned-target-selection`).
  - `build.omg` / driver registers target bindings via `Build::select_provider::<Slot, Provider>(builder[, target])`, OS leaves via `Build::bind_native::<Req>(builder, target, locator)`, and entry points via `Build::bind(builder, Target::ProgramEntry, entry_machine)` (`entry_roots.md#source-selection-is-not-invocation`).
  - `ProgramEntry` binds a parameterless machine returning Unit (exit status via `ProcessExit::exit_process`); the target entry bridge and provider bindings replace M4's temporary `__io_*` stubs.
  - **Encapsulation:** You **cannot** call a boundary provider directly by name (`CHK_BOUNDARY_DIRECT_CALL`). Callers go through `R::op(...)` and rely strictly on `R::op`'s published contract, never a narrower provider body (`boundary_calls.md#scalar-requires`).

---

## 2. Data Structures (SoA, Fixed-Capacity, M4/M6-Aligned)

### 2.1 `arena/program.omg` Additions
- **New `DECL_*` & `FLAG_*` constants** (continuing after M6's `DECL_ALIAS = 4`, `FLAG_GENERIC_TEMPLATE = 32`):
  ```omega
  public const DECL_TRAIT: u8 = 5;          // `trait Name<...> { ... }`
  public const DECL_BOUNDARY: u8 = 6;       // `boundary trait Name<...> { ... }`
  public const DECL_SATISFIES: u8 = 7;      // `ImplName[<...>] satisfies Trait<...> { ... }`

  public const FLAG_BOUNDARY_OP: u8 = 64;   // Requirement owned by DECL_BOUNDARY
  public const FLAG_HAS_DEFAULT: u8 = 128;  // Trait requirement has a default `{ ... }` body

  public const SAT_ROW_NONE: u8 = 0;
  public const SAT_ROW_INLINE: u8 = 1;      // Inline `machine op(...) { ... }`
  public const SAT_ROW_SELECT: u8 = 2;      // Selection row `Trait::op = Existing::m;`
  public const SAT_ROW_DEFAULT: u8 = 3;     // Inherited trait default body
  ```
- **Reuse `Decl` for requirement headers:** Store each `machine op(...)` inside a `DECL_TRAIT` or `DECL_BOUNDARY` as an ordinary `DECL_MACHINE` with `parent_decl = trait_decl_id`, reusing `params[]`, `ret_type_*`, `reqs[]`, `gparams[]`, and optional default `body_*` with no duplicate signature tables.
- **New `Decl` fields** (for `DECL_TRAIT`, `DECL_BOUNDARY`, `DECL_SATISFIES`, and exact-edge `DECL_MACHINE`):
  ```omega
  first_op: u64;         // Contiguous slice in ProgramArena.trait_ops[] (DECL_TRAIT/BOUNDARY)
  op_count: u64;
  first_parent: u64;     // Contiguous slice in ProgramArena.trait_parents[]
  parent_count: u64;
  sat_trait_decl: u64;   // Target DECL_TRAIT/BOUNDARY for DECL_SATISFIES (or exact-edge req DeclId)
  sat_args_start: u64;   // Raw `<...>` trait argument span in src (0 if non-generic)
  sat_args_len: u64;
  first_sat_row: u64;    // Contiguous slice in ProgramArena.sat_rows[] (DECL_SATISFIES)
  sat_row_count: u64;
  ```
- **New flat POD tables in `ProgramArena`** (all 1-based with sentinel slot `0`):
  ```omega
  public const MAX_TRAIT_OPS: u64 = 256;
  public const MAX_TRAIT_PARENTS: u64 = 128;
  public const MAX_SAT_ROWS: u64 = 256;

  public data TraitOp [copy] {
      owner_trait: u64; // DECL_TRAIT or DECL_BOUNDARY DeclId
      sig_decl: u64;    // Requirement DECL_MACHINE DeclId
      is_boundary: u8;  // 1 if owner is DECL_BOUNDARY
      has_default: u8;  // 1 if default body present
      has_reaches: u8;  // 1 if explicit `reaches` clause parsed
      has_crashes: u8;  // 1 if explicit `crashes` clause parsed
  }

  public data TraitParent [copy] {
      child_trait: u64;     // Child DECL_TRAIT / DECL_BOUNDARY
      parent_trait: u64;    // Parent DECL_TRAIT / DECL_BOUNDARY
      type_args_start: u64; // Raw `<...>` span (0 if none)
      type_args_len: u64;
  }

  public data SatisfiesRow [copy] {
      sat_decl: u64;      // Owning DECL_SATISFIES DeclId
      trait_op_decl: u64; // Requirement DECL_MACHINE DeclId
      impl_decl: u64;     // Concrete implementing DECL_MACHINE DeclId
      row_kind: u8;       // SAT_ROW_*
  }
  ```
- **`GenericParam` extension** (for M6's `GPARAM_TRAIT_IMPL = 4`):
  - Store `trait_decl_id: u64` (target `DECL_TRAIT` / `DECL_BOUNDARY`) and `trait_args_start: u64`, `trait_args_len: u64` (e.g., `<T>` in `const Order: Ranked<T>`).
  - Add `public const GPARAM_BOUNDARY: u8 = 5;` for `TypeSubst` / `MonoTable` slots instantiated with a boundary-slot view (e.g., `WallClock` passed to `const C: ClockOps<NoState>`).

### 2.2 Flat SoA `ProviderTable` (`build/providers.omg` or `arena/program.omg`)
```omega
public const MAX_PROVIDERS: u64 = 64;
public const PROV_NONE: u8 = 0;
public const PROV_CHECKED: u8 = 1; // Bound to a concrete DECL_SATISFIES
public const PROV_NATIVE: u8 = 2;  // Bound to a target native leaf / OS syscall stub

public data ProviderTable {
    slot_decl: [u64; 64];     // DECL_BOUNDARY DeclId (1..=count; 0 = sentinel)
    slot_arg_hash: [u64; 64]; // FNV-1a hash of closed generic args (0 if non-generic)
    target_id: [u8; 64];      // ABI_WIN64 / ABI_SYSV64 / 0 (target-independent override)
    prov_kind: [u8; 64];      // PROV_CHECKED / PROV_NATIVE
    prov_decl: [u64; 64];     // Concrete DECL_SATISFIES DeclId (or native leaf ID)
    entry_decl: u64;          // Selected ProgramEntry DECL_MACHINE DeclId
    active_target: u8;        // Current target ABI_WIN64 / ABI_SYSV64
    count: u64;               // <= 63
    err_code: u8;
    ok: bool;
}
```

### 2.3 Zero-Overhead Integration with M6 `TypeSubst` & `MonoTable`
- **No new arrays in `MonoTable` or `TypeSubst`!**
  - For `GPARAM_TRAIT_IMPL`: `arg_kinds[k] = GPARAM_TRAIT_IMPL`, `arg_consts[k] = concrete_sat_decl_id` (`DECL_SATISFIES`).
  - For `GPARAM_BOUNDARY`: `arg_kinds[k] = GPARAM_BOUNDARY`, `arg_consts[k] = boundary_slot_decl_id` (`DECL_BOUNDARY`).
- Because `fnv1a_mono_key` already hashes `(template_decl, arg_count, arg_kinds, arg_types, arg_consts)`, `comes_first::<Card, PowerOrder>` and `comes_first::<Card, CostOrder>` automatically receive distinct `MonoId`s, distinct concrete `DeclId`s, and distinct deterministic mangled symbols.

### 2.4 New Diagnostic Codes (Continuing After M6's `CHK_TYPE_EQ_FAILED = 32`)
```omega
public const CHK_TRAIT_MISSING_OP: u8 = 33;
public const CHK_TRAIT_DUPLICATE_OP: u8 = 34;
public const CHK_TRAIT_SIG_MISMATCH: u8 = 35;
public const CHK_TRAIT_CONTRACT_MISMATCH: u8 = 36;
public const CHK_TRAIT_IMPL_MISMATCH: u8 = 37;
public const CHK_BOUNDARY_OPEN_CONTRACT: u8 = 38;
public const CHK_BOUNDARY_UNBOUND: u8 = 39;
public const CHK_BOUNDARY_DIRECT_CALL: u8 = 40;
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- **No new keywords:** `TOK_TRAIT (26)`, `TOK_SATISFIES (27)`, `TOK_CONST (28)`, `TOK_BOUNDARY (29)`, `TOK_REACHES (20)`, `TOK_CRASHES (21)`, `TOK_REQUIRES (18)`, `TOK_ENSURES (19)`, and `TOK_COLON2 (71)` already exist in `lexer.omg`.
- Keep `none` as a contextual `TOK_IDENT` matched with `span_eq(..., "none")` in `reaches none` / `crashes none`, so `none` stays usable as an identifier.

### 3.2 `pass1_index/index.omg`
1. **`scan_trait(is_boundary: u8)`:**
   - Parse `[public] [boundary] trait Name[<gparams>] [: Parent[<args>], ...] { ... }`.
   - Inside `{ ... }`:
     - `requires Parent[<args>];` appends a `TraitParent` (same as `: Parent`).
     - `machine op[<gparams>](...) [-> Ret] [clauses] (; | { <brace-skip> })` allocates requirement `DECL_MACHINE` (`parent_decl = trait_decl`, `FLAG_BOUNDARY_OP` if boundary, `FLAG_HAS_DEFAULT` if `{ ... }`) and appends a `TraitOp`.
   - **Checks:** When `is_boundary == 1`, require `has_reaches == 1 && has_crashes == 1` on every `TraitOp` (`CHK_BOUNDARY_OPEN_CONTRACT`). After scanning headers, reject any `DECL_TRAIT` whose `TraitParent` points to `DECL_BOUNDARY` (`CHK_BOUNDARY_OPEN_CONTRACT`).
2. **`scan_satisfies` and exact edges:**
   - Top-level `[public] Ident[<gparams>] satisfies Trait[<args>] { ... }` allocates `DECL_SATISFIES` and sets `FLAG_GENERIC_TEMPLATE` if `<gparams>` has non-lifetime parameters.
   - Inside `{ ... }`:
     - `machine op(...) { <brace-skip> }` allocates `DECL_MACHINE` (`parent_decl = sat_decl`) and appends `SatisfiesRow { row_kind: SAT_ROW_INLINE }`.
     - `Trait::op = Existing::m;` resolves the target and appends `SatisfiesRow { row_kind: SAT_ROW_SELECT }`.
   - In `scan_machine`, accept optional `satisfies Trait[<args>]::op` after the signature and clauses and record `Decl.sat_trait_decl = req_decl_id` (at most one per machine).
3. **`scan_gparams` (M6 hook):**
   - For `const Name: Type`, when `Type` names `DECL_TRAIT` or `DECL_BOUNDARY`, record `GPARAM_TRAIT_IMPL` with `(trait_decl_id, trait_args_start, trait_args_len)`.
4. **`validate_conformances(src, prog)`** (runs at Pass 1 end for non-generic `DECL_SATISFIES` and in `mono.omg` for generic ones):
   - Collect all required `TraitOp`s from `sat_trait_decl` and inherited `TraitParent`s (bounded 2-state walk, depth <= 8).
   - Count matching `SatisfiesRow`s on `sat_decl` per `TraitOp`: reject `> 1` with `CHK_TRAIT_DUPLICATE_OP`; for `0` with `has_default == 1`, append `SAT_ROW_DEFAULT` pointing to `sig_decl`; for `0` with `has_default == 0`, fail with `CHK_TRAIT_MISSING_OP`.
   - Call `check_op_conformance(prog, req_decl, impl_decl, @trait_subst)`:
     - Check parameter count, normalized parameter `TypeId`s, and return `TypeId` (`CHK_TRAIT_SIG_MISMATCH`).
     - Check contract refinement: `req_decl`'s `requires` imply `impl_decl`'s `requires`, and `impl_decl`'s `ensures` imply `req_decl`'s `ensures` (`CHK_TRAIT_CONTRACT_MISMATCH`).

### 3.3 `pass1_5_mono/mono.omg`
1. **Checking `GPARAM_TRAIT_IMPL` arguments in `instantiate_decl`:**
   - Substitute parent `TypeSubst` into the expected `Trait<Args>`.
   - **Named conformance (`DECL_SATISFIES`):** Instantiate generic conformances via `instantiate_decl` and `validate_conformances`. Check `arg.sat_trait_decl == expected_trait` and matching canonical arguments (`CHK_TRAIT_IMPL_MISMATCH`), then bind `(GPARAM_TRAIT_IMPL, concrete_sat_decl)`.
   - **Boundary slot (`DECL_BOUNDARY`):** Check that `arg` declares `expected_trait` (with matching substituted arguments) as a direct or inherited `TraitParent` (`CHK_TRAIT_IMPL_MISMATCH`), then bind `(GPARAM_BOUNDARY, boundary_decl)`.
2. **Default bodies:** Calling a `SAT_ROW_DEFAULT` op instantiates the trait's default `Decl` with a `TypeSubst` mapping trait parameters to the conformance's arguments and resolving `Trait::other_op` through `sat_decl`.

### 3.4 `pass2_lower/lower.omg`
- Thread `prov: @ProviderTable` alongside `prog: @ProgramArena`, `mono: @mutable MonoTable`, and `subst: @TypeSubst`.
- **Resolving `Base[:::<args>]::op[:::<op_args>](call_args)` in `lower_call`:**
  1. **`Base` matches `GPARAM_TRAIT_IMPL` in `subst`:**
     - Read `sat_decl = subst.arg_consts[k]` and look up `(sat_decl, op)` in `prog.sat_rows[]` to get `impl_decl`.
     - Instantiate `impl_decl` via `mono.omg` if it has its own generic parameters, then emit `OP_CALL` or `OP_TAIL_CALL` to `impl_decl`.
  2. **`Base` matches `GPARAM_BOUNDARY` in `subst`:**
     - Read `slot_decl = subst.arg_consts[k]` and handle via case 4.
  3. **`Base` names concrete `DECL_SATISFIES`:**
     - Reject with `CHK_BOUNDARY_DIRECT_CALL` if `prog.decls[Base].sat_trait_decl` has `kind == DECL_BOUNDARY`; else look up `(Base, op)` in `prog.sat_rows[]` to get `impl_decl` and emit `OP_CALL`.
  4. **`Base` names `DECL_BOUNDARY` (`R::op(...)`):**
     - Find `op` in `R`'s `TraitOp`s (or inherited parents) to get `req_decl`.
     - Look up `(R, slot_arg_hash, prov.active_target)` in `prov` (active target or `target_id == 0` override; reject missing or duplicate rows with `CHK_BOUNDARY_UNBOUND`).
     - `PROV_CHECKED`: look up `(prov_decl, req_decl)` in `prog.sat_rows[]` to get `impl_decl` (instantiating if generic), enqueue `impl_decl`, and emit `OP_CALL` to `impl_decl` with `contract_decl = req_decl` so Pass 3 checks against `R::op`'s published contract.
     - `PROV_NATIVE`: emit `OP_CALL` or a native leaf call to `prov_decl` (e.g. `ProcessExit::exit_process`, Win64/Linux `Console` leaf) with `contract_decl = req_decl`.
- **Direct-call guard:** Reject direct calls to any `DECL_MACHINE` whose `sat_trait_decl` belongs to `DECL_BOUNDARY` (`CHK_BOUNDARY_DIRECT_CALL`).

### 3.5 `pass3_check/check.omg` & `pass4_emit/emit.omg`
- **Pass 3 (`check.omg`):** No trait or vtable logic. Every `Impl::op(...)` and `R::op(...)` is an `OP_CALL` checked by the existing contract engine (using `contract_decl` when non-zero for boundary slots so callers never depend on provider-private facts). Pass 3 verifies provider bodies independently.
- **Pass 4 (`emit.omg`, `pe64.omg`, `elf64.omg`):** Zero runtime overhead. Every `Impl::op(...)` and `PROV_CHECKED` `R::op(...)` emits a direct `call rel32` (or `jmp rel32`) patched via `OutputBuffer.decl_offsets[decl_id]` and `FIXUP_CALL`. `PROV_NATIVE` leaves emit target-ABI calls or syscalls under M4's Win64 and SysV64 plans, retiring `__io_*` intrinsics.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Rule Covered | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | `trait` + named `satisfies` (no `Self`) | `trait Ranked<T>` with two named impls `PowerOrder` and `CostOrder` for `data Card`, both invoked explicitly | `PartialOrder satisfies Ranked<Card>` omitting `rank_value` (no default) -> `CHK_TRAIT_MISSING_OP` |
| **T2** | Selection row + default body | `WireCodec satisfies Codec<u64>` using `Codec::encode = fast_enc;` plus inherited default `encode_twice` | Conformance supplying `before` both inline and via `Ranked::before = f;` -> `CHK_TRAIT_DUPLICATE_OP` |
| **T3** | Generic `const Impl: Trait<T>` dispatch | `machine pick<T, const O: Ranked<T>>(...)` called with `PowerOrder` and `CostOrder` (2 static `OP_CALL` monos) | Passing `PowerOrder` (`Ranked<Card>`) where `const O: Ranked<u64>` is expected -> `CHK_TRAIT_IMPL_MISMATCH` |
| **T4** | Signature & contract refinement | Implementer with matching types and weaker `requires x <= 100` satisfying `requires x <= 50` | Wrong param or return type -> `CHK_TRAIT_SIG_MISMATCH`; stronger `requires x <= 10` -> `CHK_TRAIT_CONTRACT_MISMATCH` |
| **T5** | Trait inheritance (`:` / `requires`) | `trait Managed<T>: Resettable<T>` satisfied by a conformance providing both parent and child ops | Ordinary `trait Bad: Console {}` inheriting a `boundary trait` -> `CHK_BOUNDARY_OPEN_CONTRACT` |
| **T6** | `boundary trait` + checked provider `R::op(...)` | `boundary trait CounterSink { machine put(v: u64) -> u64 reaches CounterSink crashes none; }` bound to `MemSink` in `ProviderTable`, called via `CounterSink::put(7)` | `boundary trait Open { machine put(v: u64); }` omitting `reaches`/`crashes` -> `CHK_BOUNDARY_OPEN_CONTRACT` |
| **T7** | Target-keyed provider swap | Same `Console::write_byte` source bound to `TestConsole` vs `HostConsole` in `ProviderTable` | Calling `UnboundSlot::ping()` with no matching row in `ProviderTable` for `active_target` -> `CHK_BOUNDARY_UNBOUND` |
| **T8** | Boundary slot as static implementation | `boundary trait WallClock: ClockOps<NoState> {}` passed to `stamp::<NoState, WallClock>(...)` | Passing `OtherBoundary` (does not inherit `ClockOps<NoState>`) to `const C: ClockOps<NoState>` -> `CHK_TRAIT_IMPL_MISMATCH` |
| **T9** | Boundary conformer encapsulation | Calling `HostConsole`'s op through `Console::write_byte(65)` | Calling `HostConsole::write_byte(65)` directly by implementation name -> `CHK_BOUNDARY_DIRECT_CALL` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA tables:** `ProviderTable` stores flat 1D arrays (`slot_decl`, `slot_arg_hash`, `target_id`, `prov_kind`, `prov_decl` of length `64`); `TraitOp`, `TraitParent`, and `SatisfiesRow` are flat POD records in `ProgramArena` with sentinel `0` and no nested arrays.
2. **No extra `MonoTable` columns:** `GPARAM_TRAIT_IMPL` and `GPARAM_BOUNDARY` reuse M6's flat `arg_kinds[512]` and `arg_consts[512]` arrays.
3. **Strict 2-state loops + acyclic helpers:** Write every scan (`find_trait_op`, `find_satisfies_row`, `walk_trait_parents`, `validate_conformances`, `lookup_provider`) as a 2-state tail-recursive loop (`walk` <-> `step`) calling standalone acyclic helpers (`check_op_conformance`, `resolve_provider_row`).
4. **Explicit bounds guards:** Guard `op_id < 256`, `parent_id < 128`, `row_id < 256`, `prov_id < 64`, `decl_id < 512`, and `parent_depth < 8` at helper or loop entries so `source-rust` proves bounds in $O(1)$.
5. **Pass by reference and Pass 3/4 isolation:** Pass `@ProgramArena`, `@mutable ProgramArena`, and `@ProviderTable` by reference; trait and boundary calls resolve to concrete `OP_CALL`s before Pass 3 and Pass 4 with zero CFG or state-array overhead.
