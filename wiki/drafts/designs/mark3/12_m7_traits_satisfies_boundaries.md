# MARK III Milestone 7 Blueprint: Traits, `satisfies`, and `boundary` Providers (`R::op(...)`)

**Builds on:** M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, FNV-1a hash tables, Win64/SysV64 ABIs), M6 (`11_m6_generics_and_mono.md` — `GenericParam`, `GPARAM_TRAIT_IMPL`, `TypeSubst`, `MonoTable`, worklist driver).  
**Governing Spec:** `wiki/spec/language/conformances.md`, `wiki/spec/language/generics.md`, `wiki/spec/language/effects.md`, `wiki/spec/build/provider_selection.md`, `wiki/spec/build/entry_roots.md`, `wiki/spec/terminal-psi/boundary_calls.md`.

---

## 1. Spec Rules Summary

### 1.1 `trait` Declarations (Data and Code Are Independent)
- **Spec:** `wiki/spec/language/conformances.md#data-and-code-are-independent`, `#declaration-and-selection`, `#implementations-are-operation-records`, `#complete-row-identity`.
- **No `self` / `Self` / data-attached methods:** Data declares storage; traits declare named machine requirements over ordinary explicit type/const parameters (`trait Ranked<T> { ... }`). Data never satisfies traits.
- **Syntax:**
  ```omega
  public trait Ranked<T> [: Parent<T>] {
      requires OtherParent<T>;                 // Normalizes identically to `: OtherParent<T>`
      machine before(a: @T, b: @T) -> bool;    // Required op (bodyless, ends with `;`)
      machine after(a: @T, b: @T) -> bool {    // Optional default body
          Ranked::before(b, a)
      }
  }
  ```
- **Clauses:** Machine clauses (`requires`, `ensures`, `reaches`, `crashes`, `terminates`) have no internal semicolons; a bodyless requirement ends with one final `;` (`wiki/spec/language/effects.md#declarations`).
- **Inheritance rule:** An ordinary `trait` cannot inherit a `boundary trait` (`conformances.md#complete-row-identity`).

### 1.2 `satisfies` Conformances & Complete Row Checking
- **Spec:** `wiki/spec/language/conformances.md#declaration-and-selection`, `#implementations-are-operation-records`, `#exact-requirement-edges`, `#binding-a-machine-to-a-requirement`.
- **Named whole-trait conformance** (not `impl Trait for Type`; multiple named implementations for the same type coexist because selection is always explicit, with zero ambient search):
  ```omega
  public PowerOrder satisfies Ranked<Card> {
      machine before(a: @Card, b: @Card) -> bool { a.power < b.power }
  }
  WireCodec satisfies Codec<Message> {
      Codec::encode = |lib_a|::encode;         // Selection row: reuses existing machine, no wrapper
      Codec::decode = |lib_b|::decode;
  }
  ```
- **Generic conformances** own their own generic telescope (`public PairOrder<A, B> satisfies Ranked<Pair<A, B>> { ... }`).
- **Exact requirement edge:** `machine foo(...) satisfies Trait<...>::op { ... }` binds a standalone machine to one exact requirement (at most one per machine).
- **Checking rules (fail closed):**
  1. **Complete row coverage:** Every required op across the target trait and its transitive parents must be supplied **exactly once** (inline body, selection row, or trait default). Missing required ops without defaults reject (`CHK_TRAIT_MISSING_OP`); duplicate rows reject (`CHK_TRAIT_DUPLICATE_OP`).
  2. **Signature & contract refinement:** Each implementing machine must match the requirement's exact parameter count, normalized parameter `TypeId`s, and return `TypeId` (`CHK_TRAIT_SIG_MISMATCH`), and refine its contracts (preconditions no stronger, postconditions at least as strong — `CHK_TRAIT_CONTRACT_MISMATCH`).
  3. **No implicit binding:** A bare plain machine is not bound to `Trait::op` unless bound by a `satisfies` declaration, selection row, or `(m satisfies Trait::op)` expression (`conformances.md#binding-a-machine-to-a-requirement`).

### 1.3 Static Trait Dispatch via M6's `const Impl: Trait<T>`
- **Spec:** `wiki/spec/language/generics.md#typed-static-parameters`, `#static-calls`, `#generic-machine-requirements`.
- Generic consumers accept trait implementations as typed static parameters and invoke members via `Impl::op(...)`:
  ```omega
  machine comes_first<T, const Order: Ranked<T>>(a: @T, b: @T) -> bool {
      Order::before(a, b)
  }
  let ok: bool = comes_first::<Card, PowerOrder>(@left, @right);
  ```
- **Zero dynamic dispatch:** Monomorphization specializes `comes_first` with `Order = PowerOrder`, rewriting `Order::before(...)` directly into a static `OP_CALL` to `PowerOrder::before`. No vtables, no fat pointers, no hidden receiver argument.

### 1.4 `boundary` Traits, Provider Selection, and `ProgramEntry`
- **Spec:** `wiki/spec/language/effects.md#declarations`, `#boundary-services-with-parameters`, `#open-callable-contracts`; `wiki/spec/language/conformances.md#boundary-slots-as-static-implementations`, `#binding-a-machine-to-a-requirement`; `wiki/spec/build/provider_selection.md#declaration-and-choice`, `#build-owned-target-selection`; `wiki/spec/build/entry_roots.md#slots`, `#source-selection-is-not-invocation`, `#entry-shape-and-arrival-bridge`; `wiki/spec/terminal-psi/boundary_calls.md#call-and-requirement-identity`, `#scalar-requires`, `#checked-providers`.
- **Declaration & closed-contract rule:**
  ```omega
  public boundary trait TimeObservation {}                  // Memberless service identity
  public boundary trait Console {
      machine write_byte(b: u8) reaches StandardOutput crashes none;
  }
  public boundary trait WallClock: ClockOps<NoState> {}     // Inherits ordinary trait
  ```
  Every `boundary trait` machine requirement **must** write explicit `reaches` and `crashes` clauses (open contracts reject: `CHK_BOUNDARY_OPEN_CONTRACT`).
- **Calling `R::op(...)`:** Invoked directly by static path (`Console::write_byte(x)`, `Sensor::<17u64>::read()`). No implicit service handle is threaded through machines.
- **Boundary slot as static implementation:** When `boundary trait WallClock: ClockOps<NoState> {}`, `WallClock` can be passed to `const C: ClockOps<NoState>` (`stamp::<NoState, WallClock>(...)`), preserving the slot's boundary route and published contract (`conformances.md#boundary-slots-as-static-implementations`).
- **Provider binding & `ProgramEntry`:**
  - Providers are ordinary named conformances (`public LinuxConsole satisfies Console { ... }`, `public TestConsole satisfies Console { ... }`). Target-prefixed machines are retired (`provider_selection.md#build-owned-target-selection`).
  - `build.omg` / driver populates target-keyed bindings via `Build::select_provider::<Slot, Provider>(builder[, target])`, `Build::bind_native::<Req>(builder, target, locator)` for irreducible OS leaves, and `Build::bind(builder, Target::ProgramEntry, entry_machine)` (`entry_roots.md#source-selection-is-not-invocation`).
  - `ProgramEntry` binds a parameterless entry machine returning Unit (exit status via `ProcessExit::exit_process`); the target's arrival bridge and checked/native provider rows replace M4's temporary `__io_*` stubs.
  - **Encapsulation & contract stability:** A declared conformer of a boundary requirement is **not** callable directly by its implementation name (`CHK_BOUNDARY_DIRECT_CALL`); callers reach it only through `R::op(...)` and rely strictly on `R::op`'s published contract, never a narrower provider body (`boundary_calls.md#scalar-requires`).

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
- **Reuse `Decl` for requirement headers:** Every `machine op(...)` inside a `DECL_TRAIT` / `DECL_BOUNDARY` is stored as an ordinary `DECL_MACHINE` with `parent_decl = trait_decl_id`, reusing `params[]`, `ret_type_*`, `reqs[]`, `gparams[]`, and optional default `body_*` with zero duplicated signature tables.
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
- **No new keywords required:** `TOK_TRAIT (26)`, `TOK_SATISFIES (27)`, `TOK_CONST (28)`, `TOK_BOUNDARY (29)`, `TOK_REACHES (20)`, `TOK_CRASHES (21)`, `TOK_REQUIRES (18)`, `TOK_ENSURES (19)`, and `TOK_COLON2 (71)` already exist in `lexer.omg`.
- Keep `none` as a contextual `TOK_IDENT` matched by `span_eq(..., "none")` in `reaches none` / `crashes none`, so `none` remains usable as an ordinary identifier.

### 3.2 `pass1_index/index.omg`
1. **`scan_trait(is_boundary: u8)`:**
   - Parses `[public] [boundary] trait Name[<gparams>] [: Parent[<args>], ...] { ... }`.
   - Inside `{ ... }`:
     - `requires Parent[<args>];` -> appends `TraitParent` (identical to header `: Parent`).
     - `machine op[<gparams>](...) [-> Ret] [clauses] (; | { <brace-skip> })` -> allocates requirement `DECL_MACHINE` (`parent_decl = trait_decl`, `FLAG_BOUNDARY_OP` if boundary, `FLAG_HAS_DEFAULT` if `{ ... }`) and appends `TraitOp`.
   - **Fail-closed checks:** If `is_boundary == 1`, require `has_reaches == 1 && has_crashes == 1` on every `TraitOp` (`CHK_BOUNDARY_OPEN_CONTRACT`). After all headers are scanned, reject any `DECL_TRAIT` whose `TraitParent` resolves to `DECL_BOUNDARY` (`CHK_BOUNDARY_OPEN_CONTRACT`).
2. **`scan_satisfies` & exact edges:**
   - Top-level `[public] Ident[<gparams>] satisfies Trait[<args>] { ... }` -> allocates `DECL_SATISFIES`, sets `FLAG_GENERIC_TEMPLATE` if `<gparams>` has non-lifetime params.
   - Inside `{ ... }`:
     - `machine op(...) { <brace-skip> }` -> allocates `DECL_MACHINE` (`parent_decl = sat_decl`), appends `SatisfiesRow { row_kind: SAT_ROW_INLINE }`.
     - `Trait::op = Existing::m;` -> resolves target machine, appends `SatisfiesRow { row_kind: SAT_ROW_SELECT }`.
   - In `scan_machine`: optionally accept `satisfies Trait[<args>]::op` after signature/clauses and record `Decl.sat_trait_decl = req_decl_id` (at most one per machine).
3. **`scan_gparams` (M6 hook):**
   - For `const Name: Type`: if `Type` names a `DECL_TRAIT` or `DECL_BOUNDARY`, record `GPARAM_TRAIT_IMPL` with `(trait_decl_id, trait_args_start, trait_args_len)`.
4. **`validate_conformances(src, prog)`** (runs at end of Pass 1 for non-generic `DECL_SATISFIES`; reused by `mono.omg` for generic `DECL_SATISFIES`):
   - Collect all required `TraitOp`s from `sat_trait_decl` + transitive `TraitParent`s (bounded 2-state walk, depth <= 8).
   - For each required `TraitOp`:
     - Count matching `SatisfiesRow`s on `sat_decl`: `> 1` -> `CHK_TRAIT_DUPLICATE_OP`; `0` and `has_default == 1` -> append `SAT_ROW_DEFAULT` pointing to `sig_decl`; `0` and `has_default == 0` -> `CHK_TRAIT_MISSING_OP`.
   - Call `check_op_conformance(prog, req_decl, impl_decl, @trait_subst)`:
     - Verify exact param count, normalized param `TypeId`s, and return `TypeId` (`CHK_TRAIT_SIG_MISMATCH`).
     - Verify contract refinement: `impl_decl`'s `requires` clauses are implied by `req_decl`'s `requires` (no stronger precondition), and `req_decl`'s `ensures` are implied by `impl_decl`'s `ensures` (`CHK_TRAIT_CONTRACT_MISMATCH`).

### 3.3 `pass1_5_mono/mono.omg`
1. **Validating `GPARAM_TRAIT_IMPL` args in `instantiate_decl`:**
   - Substitute parent `TypeSubst` into the parameter's expected `Trait<Args>`.
   - **Named conformance (`DECL_SATISFIES`):** If generic, instantiate it first via `instantiate_decl` + `validate_conformances`. Verify `arg.sat_trait_decl == expected_trait` and canonical substituted trait args match (`CHK_TRAIT_IMPL_MISMATCH`). Bind `(GPARAM_TRAIT_IMPL, concrete_sat_decl)`.
   - **Boundary slot view (`DECL_BOUNDARY`):** Verify `arg` declares `expected_trait` (with matching substituted args) as a direct or transitive `TraitParent` (`CHK_TRAIT_IMPL_MISMATCH`). Bind `(GPARAM_BOUNDARY, boundary_decl)`.
2. **Default body instantiation:** When a `SAT_ROW_DEFAULT` op is called, instantiate the trait's default `Decl` with a `TypeSubst` mapping the trait's params to the conformance's trait args and `Trait::other_op` calls resolved through `sat_decl`.

### 3.4 `pass2_lower/lower.omg`
- Thread `prov: @ProviderTable` alongside `prog: @ProgramArena`, `mono: @mutable MonoTable`, and `subst: @TypeSubst`.
- **Resolving `Base[:::<args>]::op[:::<op_args>](call_args)` in `lower_call`:**
  1. **`Base` matches a `GPARAM_TRAIT_IMPL` in `subst`:**
     - Fetch `sat_decl = subst.arg_consts[k]`, look up `(sat_decl, op)` in `prog.sat_rows[]` -> `impl_decl`.
     - If `impl_decl` has requirement-local generic params, instantiate via `mono.omg`.
     - Emit ordinary `OP_CALL` / `OP_TAIL_CALL` targeting `impl_decl`.
  2. **`Base` matches a `GPARAM_BOUNDARY` in `subst`:**
     - Fetch `slot_decl = subst.arg_consts[k]` and fall through to case 4 (boundary slot dispatch).
  3. **`Base` names a concrete `DECL_SATISFIES`:**
     - If `prog.decls[Base].sat_trait_decl` has `kind == DECL_BOUNDARY` -> reject (`CHK_BOUNDARY_DIRECT_CALL`).
     - Otherwise look up `(Base, op)` in `prog.sat_rows[]` -> `impl_decl` and emit `OP_CALL`.
  4. **`Base` names a `DECL_BOUNDARY` (`R::op(...)`):**
     - Resolve `op` in `R`'s `TraitOp`s (and inherited parents) -> `req_decl`.
     - Probe `prov` for `(R, slot_arg_hash, prov.active_target)` (target-specific match or `target_id == 0` override; reject missing or duplicate matches with `CHK_BOUNDARY_UNBOUND`).
     - If `PROV_CHECKED`: look up `(prov_decl, req_decl)` in `prog.sat_rows[]` -> `impl_decl` (instantiating if generic), enqueue `impl_decl` if needed, and emit `OP_CALL` targeting `impl_decl` while recording `contract_decl = req_decl` so Pass 3 checks the call against `R::op`'s published contract rather than the provider's narrower body.
     - If `PROV_NATIVE`: emit `OP_CALL` / native leaf call targeting `prov_decl` (e.g., `ProcessExit::exit_process`, Win64/Linux `Console` OS leaf) with `contract_decl = req_decl`.
- **Direct-call guard:** Reject any direct call to a `DECL_MACHINE` whose `sat_trait_decl` belongs to a `DECL_BOUNDARY` (`CHK_BOUNDARY_DIRECT_CALL`).

### 3.5 `pass3_check/check.omg` & `pass4_emit/emit.omg`
- **Pass 3 (`check.omg`):** Zero trait/vtable machinery. Every `Impl::op(...)` and `R::op(...)` is an `OP_CALL` checked by the existing precondition/postcondition engine (using `contract_decl` when non-zero for boundary slots so callers never depend on provider-private facts). Checked provider bodies are verified independently by Pass 3 like any other machine.
- **Pass 4 (`emit.omg`, `pe64.omg`, `elf64.omg`):** Zero runtime overhead — every `Impl::op(...)` and `PROV_CHECKED` `R::op(...)` emits a direct `call rel32` (or tail `jmp rel32`) patched via `OutputBuffer.decl_offsets[decl_id]` and `FIXUP_CALL`. `PROV_NATIVE` leaves emit target-ABI calls/syscalls under M4's Win64/SysV64 calling plans, retiring the temporary `__io_*` intrinsics.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Rule Covered | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | `trait` + named `satisfies` (no `Self`) | `trait Ranked<T>` with two named impls `PowerOrder` and `CostOrder` for `data Card`, both invoked explicitly | `PartialOrder satisfies Ranked<Card>` omitting `rank_value` (no default) -> `CHK_TRAIT_MISSING_OP` |
| **T2** | Selection row + default body | `WireCodec satisfies Codec<u64>` using `Codec::encode = fast_enc;` plus inherited default `encode_twice` | Conformance supplying `before` both inline and via `Ranked::before = f;` -> `CHK_TRAIT_DUPLICATE_OP` |
| **T3** | Generic `const Impl: Trait<T>` dispatch | `machine pick<T, const O: Ranked<T>>(...)` called with `PowerOrder` and `CostOrder` (2 static `OP_CALL` monos) | Passing `PowerOrder` (`Ranked<Card>`) where `const O: Ranked<u64>` is expected -> `CHK_TRAIT_IMPL_MISMATCH` |
| **T4** | Signature & contract refinement | Implementer with matching types and weaker `requires x <= 100` satisfying `requires x <= 50` | Implementer with wrong param/return type -> `CHK_TRAIT_SIG_MISMATCH`; stronger `requires x <= 10` -> `CHK_TRAIT_CONTRACT_MISMATCH` |
| **T5** | Trait inheritance (`:` / `requires`) | `trait Managed<T>: Resettable<T>` satisfied by a conformance providing both parent and child ops | Ordinary `trait Bad: Console {}` inheriting a `boundary trait` -> `CHK_BOUNDARY_OPEN_CONTRACT` |
| **T6** | `boundary trait` + checked provider `R::op(...)` | `boundary trait CounterSink { machine put(v: u64) -> u64 reaches CounterSink crashes none; }` bound to `MemSink` in `ProviderTable`, called via `CounterSink::put(7)` | `boundary trait Open { machine put(v: u64); }` omitting `reaches`/`crashes` -> `CHK_BOUNDARY_OPEN_CONTRACT` |
| **T7** | Target-keyed provider swap | Same `Console::write_byte` source bound to `TestConsole` vs `HostConsole` in `ProviderTable` | Calling `UnboundSlot::ping()` with no matching row in `ProviderTable` for `active_target` -> `CHK_BOUNDARY_UNBOUND` |
| **T8** | Boundary slot as static implementation | `boundary trait WallClock: ClockOps<NoState> {}` passed to `stamp::<NoState, WallClock>(...)` | Passing `OtherBoundary` (does not inherit `ClockOps<NoState>`) to `const C: ClockOps<NoState>` -> `CHK_TRAIT_IMPL_MISMATCH` |
| **T9** | Boundary conformer encapsulation | Calling `HostConsole`'s op through `Console::write_byte(65)` | Calling `HostConsole::write_byte(65)` directly by implementation name -> `CHK_BOUNDARY_DIRECT_CALL` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA tables:** `ProviderTable` uses flat 1D arrays (`slot_decl`, `slot_arg_hash`, `target_id`, `prov_kind`, `prov_decl` of length `64`); `TraitOp`, `TraitParent`, and `SatisfiesRow` are flat POD records in `ProgramArena` with sentinel slot `0` and zero nested arrays.
2. **Zero `MonoTable` layout bloat:** `GPARAM_TRAIT_IMPL` and `GPARAM_BOUNDARY` reuse M6's existing flat `arg_kinds[512]` and `arg_consts[512]` arrays.
3. **Strict 2-state loops + acyclic helpers:** Every scan (`find_trait_op`, `find_satisfies_row`, `walk_trait_parents`, `validate_conformances`, `lookup_provider`) is a 2-state tail-recursive loop (`walk` <-> `step`) calling standalone acyclic helpers (`check_op_conformance`, `resolve_provider_row`).
4. **Explicit bounds guards:** Guard `op_id < 256`, `parent_id < 128`, `row_id < 256`, `prov_id < 64`, `decl_id < 512`, `parent_depth < 8` at every helper/loop entry so `source-rust` discharges indexing proofs in $O(1)$.
5. **Pass by reference & Pass 3/4 isolation:** Always pass `@ProgramArena` / `@mutable ProgramArena` and `@ProviderTable` by reference; all trait and boundary dispatch resolves to concrete `OP_CALL`s before Pass 3/4 so checking and emission pay zero extra CFG or state-array overhead.
