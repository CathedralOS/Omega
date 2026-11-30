# MARK III Milestone 11 Blueprint: Mathematical Proof Kernel (`|proof|::Strict`, `Int`/`Nat`/`Rat`, Proof Machines & Lemmas, Quantification, Induction, `[erased]` Erasure)

**Builds on:** M3 (`08_m3_sums_patterns_contracts.md` — `INST_ERASED`, `erased_mode`, `ContractSpan`, `OP_ASSUME`/`OP_ASSERT_REQ`/`OP_ASSERT_ENS`, sum tags), M4 (`09_m4_abi_and_scaling.md` — Win64/SysV64 ABI, scaled `MAX_DECLS = 512`), M5 (`10_m5_ownership_loans_lifetimes.md` — ownership/multiplicity), M6 (`11_m6_generics_and_mono.md` — generic parameters), M7 (`12_m7_traits_satisfies_boundaries.md` — `boundary`, conformance rows), M8 (`13_m8_effects_and_process_exit.md` — `reaches none crashes none`), M10 (`15_m10_termination_and_ranking.md` — `TermTable`, `OP_RANK_CAPTURE`/`OP_RANK_CHECK`, mutual SCC ranking).  
**Governing Spec:** `wiki/spec/proofs/foundation.md`, `wiki/spec/proofs/mathematical_bindings.md`, `wiki/spec/proofs/contracts.md`, `wiki/spec/proofs/inductive_profile.md`, `wiki/spec/language/numeric_values.md`, `wiki/spec/terminal-psi/mathematical_values.md`.

> **Spec alignment note:** Omega adds **no** `theorem`, `forall`, `exists`, `implies`, `claim`, or `proposition` keywords (`mathematical_bindings.md#scope`, `contracts.md#machines-and-bundles`). Instead:
> - **Theorems & lemmas** are ordinary resultless `machine` declarations with `requires`/`ensures` (plus `terminates [by ...]` when recursive/inductive); **mathematical functions & predicates** are top-level parameterized `let f(x: A): R = expr;` definitions (`boundary let` for named assumptions).
> - **Strict propositions (`Prop`)** are spelled `|proof|::Strict<v>` imported from `{omega}/language/core/foundation.omg as proof;` (alongside `Level`, `Type`, `Squash`, `Box`, `Identity`).
> - **Universal quantification / logical hypotheses** use explicit generic parameters typed by named structural callable aliases (`data H = machine(x: A) requires P(x) ensures Q(x);`) and dependent arrows `(x: A) -> B(x)`.
> - **Existential quantification** uses constrained witness records (`data Witness<...> requires P(value) { value: A; }`) and `|proof|::Squash<Witness<...>>` for witness-hidden existence.

---

## 1. Spec Rules Summary

### 1.1 `[erased]` Bindings & Strict Erasure Boundary
- **Spec:** `wiki/spec/proofs/contracts.md#explicit-erased-bindings`, `#identity-availability-and-erasure`; `wiki/spec/proofs/foundation.md#logical-proofs-and-mathematical-witnesses`, `#mathematical-values-are-not-executable-promises`.
- **Syntax:** `[erased]` marks a binding occurrence on record fields (`proof [erased]: Valid<T>;`), machine parameters (`w [erased]: Int`), and locals (`let k [erased]: Int = embed(x);`).
- **Semantics:**
  - An `[erased]` binding remains in checking, semantic identity, and ownership/multiplicity/custody tracking (erased affine/linear Type witnesses still obey move/use rules; strict proofs are irrelevant).
  - **Strict one-way boundary:** `[erased]` values may flow into `requires`/`ensures`, other `[erased]` bindings, `OP_LEMMA_CALL` arguments, and `OP_PROOF_ASSERT` goals. They **cannot** flow into executable branch conditions (`if`/`transition`/`match` scrutinees), runtime `OP_STORE` / `OP_FIELD_WRITE`, non-erased call arguments, or runtime `OP_RETURN` -> reject `CHK_ERASED_FLOW_TO_RUNTIME`.
  - **Reverse direction:** Pure executable values (and immutable borrows of stable data per `contracts.md#borrowed-proof-inputs`) may flow into erased proofs; computational integers cross into mathematical `Int` via `embed(x)`.
  - **Zero runtime representation:** `[erased]` fields occupy **0 bytes** and are excluded from record layout and ABI classification; `[erased]` parameters are excluded from Win64/SysV64 ABI registers/stack slots; fact-only proof machines emit **0 bytes**.

### 1.2 Proof-Only Mathematical Types (`|proof|::Strict`, `Int`, `Nat`, `Rat`) & `embed`
- **Spec:** `wiki/spec/proofs/contracts.md#total-arithmetic`; `wiki/spec/language/numeric_values.md#unbounded-computational-integers`, `#mathematical-division`; `wiki/spec/terminal-psi/mathematical_values.md#integer-terms`, `#computational-and-rational-arithmetic`.
- **Types (all `TYF_ERASED`, 0 runtime bytes, proof-only):**
  - `|proof|::Strict<v>` (`TY_PROP`): strict logical proposition sort (proof-irrelevant: `p ≡ q : P`).
  - `Int` (`TY_INT`): exact unbounded signed mathematical integer (`+`, `-`, `*` never overflow).
  - `Nat` (`TY_NAT`): exact unbounded nonnegative mathematical integer (`>= 0`; `Nat - Nat` requires `rhs <= lhs`; `|nat|::saturating_sub` is total).
  - `Rat` (`TY_RAT`): exact mathematical rational. Core mathematical `/` on `Nat`, `Int`, `Rat` requires `rhs != 0` before formation and **always** returns `Rat` (never truncating integer division).
- **Runtime exclusion:** Any non-erased parameter, field, local, return, or executable expression with type `TY_PROP`/`TY_INT`/`TY_NAT`/`TY_RAT` (or any use of `embed(...)` in non-erased mode) rejects with `CHK_MATH_TYPE_IN_RUNTIME`.
- **`embed(x)`:** Projects any computational integer (`u8..u64`, `i8..i64`, `u<N>`, `i<N>`, `u`, `i`) into `TY_INT`, preserving its exact carrier bounds (`[MIN, MAX]`, and `>= 0` for unsigned). Exact narrowing `Int -> Nat` requires `x >= 0`.

### 1.3 Proof Machines (Theorems/Lemmas), Named Mathematical `let`, & Lemma Citation
- **Spec:** `wiki/spec/proofs/contracts.md#machines-and-bundles`, `#citation-and-induction`, `#data-identity-in-facts`; `wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions`, `#logical-hypotheses-and-machine-use`.
- **Proof machine ("theorem"/"lemma"):** A resultless `machine` (`ret_type == TY_UNIT`, `reaches none`, `crashes none`, no `@mutable` params) with `ensures` (or `[erased]`/`TYF_ERASED` params). Its body must prove every `ensures` clause under its `requires` clauses (`CHK_THEOREM_UNPROVED`).
- **Named mathematical definitions:** Top-level `let name(p1: T1, ...): R = expr;` defines a transparent pure mathematical function/predicate (prefix application supported). `boundary let name(...): R;` declares an explicit mathematical assumption (recorded in assumption closure; cannot materialize runtime bits).
- **Lemma citation (`foo(a, b);` inside a proof or contract-checked machine):** Establishes every `requires` of `foo` under exact operand substitution (`CHK_LEMMA_PRECOND`), then imports `foo`'s `ensures` facts into the current proof state with **0 runtime cost** (`OP_LEMMA_CALL` with `INST_ERASED`). Imports never install global rewrite rules.
- **Identity:** `|proof|::Identity::<T>(a, b)` forms intensional `Id T a b` (reflexive, congruent, field-decomposable for concrete records per `contracts.md#record-identity-from-field-identities`; for same-type computational integers, `a == b` bridges to/from `Identity`).

### 1.4 Quantification (`Step: Alias`, `Witness`, `Squash`) & Induction
- **Spec:** `wiki/spec/proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use`, `#witnesses-existence-and-proof-construction`; `wiki/spec/proofs/contracts.md#citation-and-induction`; `wiki/spec/proofs/inductive_profile.md#native-inductive-declarations`.
- **Universal hypotheses:** A generic parameter `H: Alias` where `data Alias = machine(x: A) requires P(x) ensures Q(x);` behaves as `∀ x: A. P(x) => Q(x)`. Calling `H(t)` inside a proof checks `P(t)` (`CHK_LEMMA_PRECOND`) and introduces `Q(t)`. Passing a theorem `thm` for `H` checks that `thm` proves `Alias`'s full contract over fresh symbolic parameters (`CHK_QUANTIFIER_FAIL`).
- **Existential witnesses & `Squash`:** Constructing `Witness { value: v }` proves `P(v)` (`CHK_QUANTIFIER_FAIL`). `|proof|::Squash<Witness<...>>` hides the witness; eliminating a `Squash` is permitted **only** when the goal is in `|proof|::Strict` (`CHK_QUANTIFIER_FAIL` / `CHK_ERASED_FLOW_TO_RUNTIME` if witness escapes into a runtime or relevant `Type` result).
- **Induction (Natural & Structural Sum):** A recursive proof machine over `Nat` or a recursive `data`+`case` sum declares `terminates by <subject>`. Case-splitting on `n == 0` / `n > 0` (with recursive lemma call on `n - 1`) or `match s { Sum::Base -> ..., Sum::Step { prev } -> rec(prev) }` discharges the base case directly and discharges the inductive step by verifying: (1) recursive call premises hold, (2) strict descent via M10's `OP_RANK_CHECK` (or structural subterm relation `prev <_{struct} s`), and (3) `ensures` holds after importing the inductive hypothesis -> else `CHK_INDUCTION_STEP_FAIL`.

---

## 2. Data Structures (SoA, Fixed-Capacity, M4–M10-Aligned)

### 2.1 `arena/program.omg` Additions
- **New `Decl.kind` & `Decl.flags`** (continuing after M9's `DECL_DOMAIN = 8` and M3's `FLAG_IS_SUM = 8`):
  ```omega
  public const DECL_MATH_DEF: u8       = 9;  // Top-level `let f(x: A): R = expr;` or `boundary let`
  public const DECL_CALLABLE_ALIAS: u8 = 10; // `data H = machine(...) requires ... ensures ...;`

  public const FLAG_IS_THEOREM: u8     = 16; // Fact-only proof machine (0 emitted bytes)
  public const FLAG_IS_AXIOM: u8       = 32; // `boundary let` assumption (noncomputable)
  ```
- **Pre-seeded proof-only `TypeId`s & flags** (continuing after M3's `TY_NEVER = 17`, `TYF_NEVER = 32`; bump first dynamic interned `TypeId` to `22`):
  ```omega
  public const TY_PROP: u16 = 18; // |proof|::Strict<v> (size=0, align=1, TYF_ERASED)
  public const TY_INT: u16  = 19; // Mathematical unbounded signed Int (size=0, align=1, TYF_ERASED | TYF_SIGNED)
  public const TY_NAT: u16  = 20; // Mathematical unbounded Nat >= 0 (size=0, align=1, TYF_ERASED)
  public const TY_RAT: u16  = 21; // Mathematical exact Rat (size=0, align=1, TYF_ERASED | TYF_SIGNED)

  public const TYF_ERASED: u8 = 64; // Zero-runtime proof-only type (Prop, Int, Nat, Rat, Squash, Box)
  ```
- **Binding erasure flags** (1 byte each on existing flat POD records, ZII `0 = runtime`):
  - `Param.flags: u8;` (`PARAM_ERASED: u8 = 1`)
  - `Member.flags: u8;` (`MEMBER_ERASED: u8 = 1`)

### 2.2 `arena/flat_ir.omg` Additions
- **Place erasure flag:** `Place.flags: u8;` (`PLACE_ERASED: u8 = 1`; erased places allocate `0` frame bytes in `push_place_sized` and occupy a normal `check_slot`).
- **New `INST_ERASED` opcodes** (continuing after M10's `OP_RANK_CHECK = 58`):
  ```omega
  public const OP_EMBED: u8        = 59; // INST_ERASED: dst=ValId(TY_INT), arg0=comp_int ValId
  public const OP_MATH_BINOP: u8   = 60; // INST_ERASED: dst=ValId, arg0=lhs, arg1=rhs, imm=MATH_OP_*
  public const OP_LEMMA_CALL: u8   = 61; // INST_ERASED: arg0=callee_decl, arg1=first_call_arg, imm=arg_count
  public const OP_PROOF_ASSERT: u8 = 62; // INST_ERASED: arg0=PropId, imm=ASSERT_KIND_* (0=ensures,1=precond,2=ind,3=quant)
  public const OP_PROOF_ASSUME: u8 = 63; // INST_ERASED: arg0=PropId
  public const OP_SQUASH_INTRO: u8 = 64; // INST_ERASED: dst=ValId(Squash), arg0=witness ValId
  public const OP_SQUASH_ELIM: u8  = 65; // INST_ERASED: dst=ValId(witness), arg0=squash ValId (strict goal only)

  public const MATH_OP_ADD: u8 = 1; // Int/Nat/Rat +
  public const MATH_OP_SUB: u8 = 2; // Int/Nat/Rat - (Nat checks rhs <= lhs)
  public const MATH_OP_MUL: u8 = 3; // Int/Nat/Rat *
  public const MATH_OP_DIV: u8 = 4; // Exact Rat / (checks rhs != 0, result TY_RAT)
  public const MATH_OP_ID: u8  = 5; // |proof|::Identity::<T>(arg0, arg1)
  ```
- **Flat SoA `ProofArena` in `ScratchArena`** (reset per machine alongside `FlatIR`; slot `0` = ZII sentinel):
  ```omega
  public const MAX_PROPS: u64 = 256;

  public const PROP_NONE: u8      = 0;
  public const PROP_TRUE: u8      = 1;
  public const PROP_FALSE: u8     = 2;
  public const PROP_CMP: u8       = 3;  // lhs ValId (a), rhs ValId (b), aux = CMP_* (EQ/NEQ/LT/LE/GT/GE/ID)
  public const PROP_AND: u8       = 4;  // a = left PropId, b = right PropId
  public const PROP_OR: u8        = 5;  // a = left PropId, b = right PropId
  public const PROP_NOT: u8       = 6;  // a = child PropId
  public const PROP_IMPLIES: u8   = 7;  // a = premise PropId, b = concl PropId
  public const PROP_FORALL: u8    = 8;  // a = binder PlaceId/var, b = body PropId, aux = domain TypeId
  public const PROP_EXISTS: u8    = 9;  // a = witness ValId/binder, b = body PropId, aux = domain TypeId
  public const PROP_CALL_PRED: u8 = 10; // a = DECL_MATH_DEF DeclId, b = first_call_arg, aux = arg_count

  public data ProofArena {
      prop_kind: [u8; 256];   // PROP_*
      prop_aux: [u16; 256];   // CMP_* / TypeId / arg_count
      prop_a: [u32; 256];     // Left operand (ValId / PropId / DeclId)
      prop_b: [u32; 256];     // Right operand (ValId / PropId / arg_slice)
      prop_count: u16;        // Always <= 255
  }
  ```

### 2.3 New Diagnostic Codes (`pass3_check/check.omg`, continuing after M10's `CHK_TERM_MISSING_MEASURE = 56`)
```omega
public const CHK_ERASED_FLOW_TO_RUNTIME: u8 = 57; // [erased] or Squash-extracted value flows to runtime control/write/arg/return
public const CHK_MATH_TYPE_IN_RUNTIME: u8   = 58; // Strict/Int/Nat/Rat or `embed` used in non-erased runtime position
public const CHK_THEOREM_UNPROVED: u8       = 59; // Proof machine `ensures` not established by body + lemmas
public const CHK_LEMMA_PRECOND: u8          = 60; // `OP_LEMMA_CALL` or hypothesis `Step(x)` precondition unproved
public const CHK_INDUCTION_STEP_FAIL: u8    = 61; // Recursive proof lacks valid base/step or strict structural/Nat descent
public const CHK_QUANTIFIER_FAIL: u8        = 62; // Hypothesis alias contract mismatch, unproved Witness, or invalid Squash elim
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- **Zero new reserved keywords** (aligned with `mathematical_bindings.md#scope`):
  - `erased` (inside `[erased]`), `embed`, `Int`, `Nat`, `Rat`, and core-imported `Level`, `Type`, `Strict`, `Squash`, `Box`, `Identity` remain `TOK_IDENT` matched contextually via `span_eq` (or resolved via `{omega}/language/core/foundation.omg` import alias).
  - Existing tokens `TOK_LET`, `TOK_DATA`, `TOK_MACHINE`, `TOK_BOUNDARY`, `TOK_REQUIRES`, `TOK_ENSURES`, `TOK_LBRACKET`, `TOK_RBRACKET`, `TOK_ARROW`, `TOK_BAR` already cover all proof syntax.

### 3.2 `pass1_index/index.omg`
1. **Core foundation recognition:** When `use {omega}/language/core/foundation.omg as <alias>;` is scanned, record `prog.proof_import_id` so `|<alias>|::{Level, Type, Strict, Squash, Box, Identity}` resolves to canonical proof types/constructors without polluting ordinary identifier namespaces.
2. **Scanning `[erased]`:**
   - In `scan_params`: allow optional `[erased]` between param name and `:` (`x [erased]: T`), setting `Param.flags |= PARAM_ERASED`.
   - In `scan_data` fields: allow optional `[erased]` between field name and `:`, setting `Member.flags |= MEMBER_ERASED`.
3. **Scanning `DECL_MATH_DEF` & `DECL_CALLABLE_ALIAS`:**
   - Top-level `[public] [boundary] let name(params): Ret [= expr];`: emit `DECL_MATH_DEF` (set `FLAG_IS_AXIOM` if `boundary`), storing params in `params[]` and body span in `body_start..body_len`.
   - `data Alias<...> = machine(params) requires ... ensures ...;`: emit `DECL_CALLABLE_ALIAS`, storing its formal params and `ContractSpan`s.
4. **Classifying proof machines (`FLAG_IS_THEOREM`):**
   - In `scan_machine`: if `ret_type == TY_UNIT`, no `@mutable` params, `reaches none`, `crashes none`, and (`contract_count > 0` or any param has `PARAM_ERASED`/`TYF_ERASED`), set `Decl.flags |= FLAG_IS_THEOREM`.
5. **Layout resolution (`resolve_layouts`):**
   - Skip every `Member` with `(m.flags & MEMBER_ERASED) != 0` or `(types[m.type_id].flags & TYF_ERASED) != 0` when computing `byte_offset`, `byte_size`, and `align` (set `m.byte_offset = 0`, 0 bytes contributed).
   - If a non-erased `Member` has `TYF_ERASED`, record a deferred error (caught in Pass 2/3 as `CHK_MATH_TYPE_IN_RUNTIME`).

### 3.3 `pass2_lower/lower.omg`
1. **Erased mode & boundary tracking:**
   - For `DECL_MACHINE` with `FLAG_IS_THEOREM`, enter `lower_machine` with `ir.erased_mode = 1` for the entire body.
   - For ordinary machines, `ir.erased_mode = 0` during runtime statements and flips to `1` while lowering `requires`/`ensures`, `[erased]` local initializers (`let w [erased]: T = ...;`), `[erased]` field initializers, `[erased]` call arguments, and `OP_LEMMA_CALL` statements.
   - Track per-`Val` taint `val_erased[v]: u8` (`1` if produced while `ir.erased_mode == 1`, read from a `PLACE_ERASED` place, or typed `TYF_ERASED`).
   - Reject immediately (or tag for Pass 3 `CHK_MATH_TYPE_IN_RUNTIME`) if `TY_PROP`/`TY_INT`/`TY_NAT`/`TY_RAT` or `embed(...)` appears when `ir.erased_mode == 0`.
2. **Lowering mathematical expressions & propositions:**
   - Lower `requires`/`ensures` into `ProofArena` nodes (`PROP_CMP`, `PROP_AND`, `PROP_OR`, `PROP_NOT`, `PROP_IMPLIES`, `PROP_CALL_PRED`, `PROP_FORALL`, `PROP_EXISTS`), emitting `OP_PROOF_ASSUME` at entry/post-call and `OP_PROOF_ASSERT` at pre-call/exit (all `INST_ERASED`).
   - Lower `embed(e)` to `OP_EMBED` (`TY_INT`, `INST_ERASED`); lower mathematical `+`/`-`/`*`/`/` and `|proof|::Identity::<T>(a, b)` to `OP_MATH_BINOP` (`INST_ERASED`).
3. **Lowering lemma calls, hypothesis calls, & induction:**
   - Statement call to a `FLAG_IS_THEOREM` machine or a generic hypothesis `Step: Alias` lowers in `ir.erased_mode = 1`: evaluate actuals, emit `OP_PROOF_ASSERT(precond)` for each substituted `requires`, emit `OP_LEMMA_CALL`, emit `OP_PROOF_ASSUME(concl)` for each substituted `ensures`.
   - If the lemma call is recursive within the same SCC, reuse M10's `OP_RANK_CHECK` (for `Nat` `terminates by n` or structural sum depth) right before `OP_LEMMA_CALL`.
   - Lower `|proof|::Squash` construction/elimination to `OP_SQUASH_INTRO` / `OP_SQUASH_ELIM` (`INST_ERASED`).

### 3.4 `pass3_check/check.omg`
1. **`CheckState` additions (flat 1D SoA, zero heap):**
   - `val_erased: [u8; 128];` (taint bit: `1` = erased/proof-only/squash-derived)
   - `assumed_props: [u16; 64]; assumed_prop_count: u8;` (active `PropId`s assumed along the current path, copied in `CfgStates` joins via intersection)
   - `struct_subterm_of: [u16; 128];` (maps payload `ValId` from `OP_CASE_PAYLOAD` to its parent sum `ValId` for structural induction)
2. **Erasure boundary enforcement (on every non-`INST_ERASED` instruction when `cs.blk_dead == 0`):**
   - If any operand `v` of a runtime instruction (`OP_BRANCH`, `OP_SELECT`, `OP_STORE` to non-erased place, `OP_FIELD_WRITE` to non-erased field, non-erased `OP_CALL` arg, or runtime `OP_RETURN`) has `val_erased[v] == 1` -> reject `CHK_ERASED_FLOW_TO_RUNTIME`.
   - If any non-erased `Place` or runtime `Val` has `(types[ty].flags & TYF_ERASED) != 0` -> reject `CHK_MATH_TYPE_IN_RUNTIME`.
   - Propagate `val_erased[dst] = 1` across any instruction reading a `PLACE_ERASED` or consuming a `val_erased` operand.
3. **Mathematical arithmetic & `OP_EMBED`:**
   - `OP_EMBED(dst, src)`: copy `src`'s sign-magnitude `[lo, hi]` interval into `dst` (for unsigned `src`, `lo >= 0` is preserved); `dst` has `TY_INT` and no finite overflow obligation.
   - `OP_MATH_BINOP`: `ADD`/`SUB`/`MUL` on `TY_INT` are always defined (propagate unbounded sign-magnitude intervals where representable, else widen to unbounded); `SUB` on `TY_NAT` requires `prove_val_le(rhs, lhs)` (`CHK_THEOREM_UNPROVED`); `DIV` requires `rhs != 0` (`lo > 0 || hi < 0`) and produces `TY_RAT`.
4. **Propositional & quantifier discharge (`check_prop(cs, ir, pa, prop_id, depth)` — bounded iterative/depth <= 8):**
   - `PROP_TRUE` -> OK; `PROP_FALSE` -> fail (unless `cs.blk_dead == 1` or contradictory `assumed_props`).
   - `PROP_CMP`: discharge via existing sign-magnitude interval + relational `val_eq_val` / `rel_*` solver, plus congruence (`f(a) == f(b)` when `Identity(a, b)` holds) and record field-identity decomposition (`contracts.md#record-identity-from-field-identities`).
   - `PROP_AND(a, b)`: prove both `a` and `b`; `PROP_OR(a, b)`: prove `a` or `b` (or match an assumed `PROP_OR` by case-split); `PROP_IMPLIES(a, b)`: temporarily push `a` into `assumed_props` and prove `b`.
   - `PROP_CALL_PRED`: check direct structural match in `assumed_props` (congruent under `val_eq_val`), or unfold `DECL_MATH_DEF` body once (bounded by `depth < 4`, never unfolding `FLAG_IS_AXIOM`!).
   - `PROP_FORALL` / hypothesis instantiation: match against `assumed_props` or explicit `OP_LEMMA_CALL` instantiation with exact argument substitution (no unbounded E-matching; depth <= 4) -> else `CHK_QUANTIFIER_FAIL`.
   - `PROP_EXISTS` / `OP_SQUASH_ELIM`: `OP_SQUASH_ELIM` verifies enclosing goal is `TY_PROP` (`|proof|::Strict`) and taints `val_erased[dst] = 1`; escaping a squash-extracted witness to a relevant `Type` or runtime return rejects with `CHK_QUANTIFIER_FAIL` / `CHK_ERASED_FLOW_TO_RUNTIME`.
5. **Lemma calls & induction (`OP_LEMMA_CALL`, `OP_PROOF_ASSERT`, `OP_PROOF_ASSUME`):**
   - `OP_PROOF_ASSERT`: call `check_prop`; on failure, map `imm` to `CHK_THEOREM_UNPROVED` (`0`), `CHK_LEMMA_PRECOND` (`1`), `CHK_INDUCTION_STEP_FAIL` (`2`), or `CHK_QUANTIFIER_FAIL` (`3`).
   - `OP_PROOF_ASSUME`: append `PropId` to `cs.assumed_props[]` (and if `PROP_CMP`, refine intervals/relations via existing M3 tightening).
   - **Structural induction:** On `OP_CASE_PAYLOAD(dst, sum_place, tag, f_idx)` where `dst` has the same recursive sum `TypeId` as `sum_place`, record `cs.struct_subterm_of[dst] = val_of(sum_place)`. In `OP_RANK_CHECK` for a recursive proof machine on a sum, accept `next_v` as strictly decreasing if `struct_subterm_of[next_v] == entry_rank_val[0]`, else `CHK_INDUCTION_STEP_FAIL`.

### 3.5 `pass4_emit/emit.omg`
- **Complete erasure (0 bytes emitted):**
  1. Skip any `Decl` with `DECL_MATH_DEF`, `DECL_CALLABLE_ALIAS`, or `(Decl.flags & FLAG_IS_THEOREM) != 0` — emit **0 bytes** and no symbol table entry.
  2. Skip all `INST_ERASED` instructions (`OP_EMBED`, `OP_MATH_BINOP`, `OP_LEMMA_CALL`, `OP_PROOF_ASSERT`, `OP_PROOF_ASSUME`, `OP_SQUASH_INTRO`, `OP_SQUASH_ELIM`, plus M3/M10 erased ops).
  3. **ABI filtering (Win64 `rcx/rdx/r8/r9` & SysV64 `rdi/rsi/rdx/rcx/r8/r9` + stack args):** When computing physical register/stack slot indices for machine prologues and `OP_CALL` argument moves, skip every `Param` with `(p.flags & PARAM_ERASED) != 0` or `(types[ty].flags & TYF_ERASED) != 0`. Physical ABI arg index increments **only** for runtime parameters.
  4. **Record layout:** Because `resolve_layouts` skips `[erased]` fields, `OP_FIELD_READ`/`OP_FIELD_WRITE` and struct copies automatically see only runtime fields with 0-byte overhead.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi, 0 Emitted Proof Bytes) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | `[erased]` param & ABI erasure | `machine add_ok(x: u64, w [erased]: u64) -> u64 requires x == w && x <= 100 { x + 1 }` (emitted Win64/SysV64 takes only `rcx`/`rdi`) | Same signature returning `w` or branching `if w == 0 { ... }` -> `CHK_ERASED_FLOW_TO_RUNTIME` |
| **T2** | `[erased]` record field (0-byte layout) | `data Cert { val: u32; tag [erased]: Int; }` has `byte_size == 4`, `align == 4`; reads `c.val` at runtime | Reading `c.tag` into a runtime `let y: u32 = ...` or runtime `if` -> `CHK_ERASED_FLOW_TO_RUNTIME` |
| **T3** | `Int`/`Nat`/`Rat` + `embed` in specs | `machine sum_safe(a: u32, b: u32) -> u64 ensures embed(result) == embed(a) + embed(b) { (a as u64) + (b as u64) }` | `machine bad(x: Int) -> u64 { 0 }` (non-erased `Int` param) or runtime `let z: u64 = embed(a);` -> `CHK_MATH_TYPE_IN_RUNTIME` |
| **T4** | Mathematical `Nat` subtraction & `Rat` division | Proof machine `requires n >= 1` forming `Nat` `n - 1` and `requires d != 0` forming `embed(a) / embed(d)` (`TY_RAT`) | Proof machine forming `Nat` `n - 1` without `n >= 1`, or `embed(a) / embed(d)` without `d != 0` -> `CHK_THEOREM_UNPROVED` |
| **T5** | Proof machine ("theorem") + lemma citation | `machine mono(x: u64) requires x < 10 ensures x + 1 <= 10 {}` cited via `mono(k);` in caller to prove `k + 1 <= 10` (0 bytes emitted for `mono`) | Caller cites `mono(k)` without proving `k < 10` -> `CHK_LEMMA_PRECOND` |
| **T6** | Unproved theorem `ensures` | `machine inc_gt(x: u64) requires x < 100 ensures x + 1 > x {}` | `machine false_law(x: u64) requires x < 100 ensures x + 1 < x {}` -> `CHK_THEOREM_UNPROVED` |
| **T7** | Universal hypothesis (`Step: Alias`) | `data Pos = machine(x: u8) requires x != 0 ensures x > 0; machine use_pos<Step: Pos>(n: u8) requires n != 0 ensures n > 0 { Step(n); }` instantiated with valid `nz_pos` | Instantiating `use_pos` with a theorem whose `requires` is stronger (`x > 5`) or calling `Step(n)` without `n != 0` -> `CHK_QUANTIFIER_FAIL` / `CHK_LEMMA_PRECOND` |
| **T8** | Existential `Witness` + `Squash` elimination | Eliminating `|proof|::Squash<Witness<...>>` inside a proof machine whose `ensures` is `|proof|::Squash<...>` (`Strict`) | Returning the unpacked `Witness.value` from a runtime machine or non-strict `Type` result -> `CHK_QUANTIFIER_FAIL` / `CHK_ERASED_FLOW_TO_RUNTIME` |
| **T9** | `Nat` induction (`terminates by n`) | Recursive proof machine `sum_bound(n [erased]: Nat) terminates by n ensures ...` splitting `n == 0` vs `n >= 1` calling `sum_bound(n - 1)` | Recursive call `sum_bound(n)` (no decrease) or missing `n == 0` base case -> `CHK_INDUCTION_STEP_FAIL` |
| **T10** | Structural sum induction (`data` + `case`) | Recursive proof machine over `data Peano { case Zero; case Succ { prev: Peano }; }` matching `Zero` and recursing on `prev` (`struct_subterm_of[prev] == p`) | Recursing on the original `p` instead of `prev` (not a strict subterm) -> `CHK_INDUCTION_STEP_FAIL` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA `ProofArena`:** Fixed-capacity `prop_kind[256]`, `prop_aux[256]`, `prop_a[256]`, `prop_b[256]` in `ScratchArena` (reset `prop_count = 0` per machine; ~3 KiB total, stays in L1 cache) with sentinel `0` and zero nested arrays or pointers.
2. **2-State Loops & Hard Depth Caps:** `check_prop` uses a bounded iterative worklist (or strict depth cap `depth <= 4` for `DECL_MATH_DEF` unfolding / quantifier instantiation) with explicit loop bounds (`i < 64`, `prop_id < 256`) so `source-rust` proves termination and array bounds in $O(1)$ per helper.
3. **Zero Global Rewrite Search:** Lemmas and universal hypotheses (`Step: Alias`) are applied **only** at explicit `OP_LEMMA_CALL` sites; `assumed_props` is a flat 64-entry array checked by linear scan in $O(k)$ with no E-graph or backtracking search.
4. **Zero Runtime / CFG / ABI Bloat:** All proof opcodes (`59..=65`) carry `INST_ERASED`, theorem machines (`FLAG_IS_THEOREM`) and `[erased]` fields/params produce **0 emitted bytes**, and `CfgStates` adds only a small fixed `assumed_props` mask/array without adding runtime CFG blocks.
