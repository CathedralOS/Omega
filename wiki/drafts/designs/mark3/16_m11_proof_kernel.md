# MARK III Milestone 11 Blueprint: Mathematical Proof Kernel (`|proof|::Strict`, `Int`/`Nat`/`Rat`, Proof Machines & Lemmas, Quantification, Induction, `[erased]` Erasure)

**Builds on:** M3 (`08_m3_sums_patterns_contracts.md` — `INST_ERASED`, `erased_mode`, `ContractSpan`, `OP_ASSUME`/`OP_ASSERT_REQ`/`OP_ASSERT_ENS`, sum tags), M4 (`09_m4_abi_and_scaling.md` — Win64/SysV64 ABI, scaled `MAX_DECLS = 512`), M5 (`10_m5_ownership_loans_lifetimes.md` — ownership/multiplicity), M6 (`11_m6_generics_and_mono.md` — generic parameters), M7 (`12_m7_traits_satisfies_boundaries.md` — `boundary`, conformance rows), M8 (`13_m8_effects_and_process_exit.md` — `reaches none crashes none`), M10 (`15_m10_termination_and_ranking.md` — `TermTable`, `OP_RANK_CAPTURE`/`OP_RANK_CHECK`, mutual SCC ranking).  
**Governing Spec:** `wiki/spec/proofs/foundation.md`, `wiki/spec/proofs/mathematical_bindings.md`, `wiki/spec/proofs/contracts.md`, `wiki/spec/proofs/inductive_profile.md`, `wiki/spec/language/numeric_values.md`, `wiki/spec/terminal-psi/mathematical_values.md`.

> **Spec alignment note:** Omega adds **no** `theorem`, `forall`, `exists`, `implies`, `claim`, or `proposition` keywords (`mathematical_bindings.md#scope`, `contracts.md#machines-and-bundles`). Instead:
> - **Theorems and lemmas** are resultless `machine` declarations with `requires`/`ensures` (and `terminates [by ...]` if recursive). **Math functions and predicates** are top-level `let compute(input: DomainType): ResultType = expression;` definitions (`boundary let` for assumptions).
> - **Strict propositions (`Prop`)** use `|proof|::Strict<level>` from `{omega}/language/core/proof/foundation.omg as proof;` (with `Level`, `Type`, `Squash`, `Box`, `Identity`).
> - **Universal hypotheses** use generic parameters typed by callable aliases (`data Hypothesis = machine(input: DomainType) requires Premise(input) ensures Conclusion(input);`) and dependent arrows `(input: DomainType) -> ResultType(input)`.
> - **Existentials** use witness records (`data Witness<...> requires Predicate(value) { value: DomainType; }`), or `|proof|::Squash<Witness<...>>` to hide the witness.

---

## 1. Spec Rules Summary

### 1.1 `[erased]` Bindings & Strict Erasure Boundary
- **Spec:** `wiki/spec/proofs/contracts.md#explicit-erased-bindings`, `#identity-availability-and-erasure`; `wiki/spec/proofs/foundation.md#logical-proofs-and-mathematical-witnesses`, `#mathematical-values-are-not-executable-promises`.
- **Syntax:** `[erased]` marks record fields (`proof [erased]: Valid<Value>;`), machine parameters (`witness [erased]: Int`), and locals (`let exact_count [erased]: Int = embed(count);`).
- **Semantics:**
  - The checker tracks `[erased]` bindings for identity, ownership, multiplicity, and custody: erased affine/linear Type witnesses obey move/use rules; strict proofs are proof-irrelevant.
  - **Strict one-way boundary:** `[erased]` values may flow into `requires`/`ensures`, other `[erased]` bindings, `OP_LEMMA_CALL` arguments, and `OP_PROOF_ASSERT` goals. They **cannot** reach executable branches (`if`/`transition`/`match` scrutinees), runtime `OP_STORE` / `OP_FIELD_WRITE`, non-erased call args, or runtime `OP_RETURN` (else `CHK_ERASED_FLOW_TO_RUNTIME`).
  - **Reverse direction:** Pure runtime values (and immutable borrows of stable data, `contracts.md#borrowed-proof-inputs`) may enter erased proofs; computational integers enter `Int` via `embed(count)`.
  - **Zero runtime representation:** `[erased]` fields take **0 bytes** (omitted from record layouts and ABI). `[erased]` params take no Win64/SysV64 registers or stack slots; proof machines emit **0 bytes**.

### 1.2 Proof-Only Mathematical Types (`|proof|::Strict`, `Int`, `Nat`, `Rat`) & `embed`
- **Spec:** `wiki/spec/proofs/contracts.md#total-arithmetic`; `wiki/spec/language/numeric_values.md#unbounded-computational-integers`, `#mathematical-division`; `wiki/spec/terminal-psi/mathematical_values.md#integer-terms`, `#computational-and-rational-arithmetic`.
- **Types (all `TYF_ERASED`, 0 runtime bytes, proof-only):**
  - `|proof|::Strict<level>` (`TY_PROP`): strict logical proposition (proof-irrelevant: `first_proof ≡ second_proof : Proposition`).
  - `Int` (`TY_INT`): unbounded signed integer (`+`, `-`, `*` never overflow).
  - `Nat` (`TY_NAT`): unbounded nonnegative integer (`>= 0`; `Nat - Nat` requires `right <= left`; `|nat|::saturating_sub` is total).
  - `Rat` (`TY_RAT`): exact rational. Core `/` on `Nat`, `Int`, `Rat` requires `divisor != 0` and **always** returns `Rat` (never truncates).
- **Runtime exclusion:** Any non-erased param, field, local, return, or runtime expression of type `TY_PROP`/`TY_INT`/`TY_NAT`/`TY_RAT`—or non-erased `embed(...)`—fails with `CHK_MATH_TYPE_IN_RUNTIME`.
- **`embed(value)`:** Maps any computational integer (`u8..u64`, `i8..i64`, `u<BITS>`, `i<BITS>`, `u`, `i`) into `TY_INT`, keeping its bounds (`[MIN, MAX]`, `>= 0` if unsigned). Narrowing `Int -> Nat` requires `value >= 0`.

### 1.3 Proof Machines (Theorems/Lemmas), Named Mathematical `let`, & Lemma Citation
- **Spec:** `wiki/spec/proofs/contracts.md#machines-and-bundles`, `#citation-and-induction`, `#data-identity-in-facts`; `wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions`, `#logical-hypotheses-and-machine-use`.
- **Proof machine ("theorem"/"lemma"):** Resultless `machine` (`ret_type == TY_UNIT`, `reaches none`, `crashes none`, no `@mutable` params) with `ensures` (or `[erased]`/`TYF_ERASED` params). Its body must prove every `ensures` from its `requires` (else `CHK_THEOREM_UNPROVED`).
- **Named mathematical definitions:** Top-level `let name(first: FirstType, ...): ResultType = expression;` defines a pure math function/predicate (prefix calls allowed). `boundary let name(...): ResultType;` declares an assumption (tracked in the assumption set; emits no runtime bits).
- **Lemma citation (`lemma(left, right);` inside a proof or contract-checked machine):** Proves `lemma`'s `requires` by exact operand substitution (else `CHK_LEMMA_PRECOND`), then adds `lemma`'s `ensures` to the proof state at **0 runtime cost** (`OP_LEMMA_CALL` with `INST_ERASED`). Never installs global rewrites.
- **Identity:** `|proof|::Identity::<Value>(left, right)` states intensional equality `Id Value left right` (reflexive, congruent, field-wise for concrete records per `contracts.md#record-identity-from-field-identities`; for same-type computational integers, `left == right` converts both ways).

### 1.4 Quantification (`Step: Alias`, `Witness`, `Squash`) & Induction
- **Spec:** `wiki/spec/proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use`, `#witnesses-existence-and-proof-construction`; `wiki/spec/proofs/contracts.md#citation-and-induction`; `wiki/spec/proofs/inductive_profile.md#native-inductive-declarations`.
- **Universal hypotheses:** Generic parameter `Hypothesis: Alias` where `data Alias = machine(input: DomainType) requires Premise(input) ensures Conclusion(input);` acts as `∀ input: DomainType. Premise(input) => Conclusion(input)`. Calling `Hypothesis(term)` checks `Premise(term)` (`CHK_LEMMA_PRECOND`) and adds `Conclusion(term)`. Passing theorem `proof_machine` for `Hypothesis` checks that `proof_machine` proves `Alias`'s contract over fresh symbolic params (else `CHK_QUANTIFIER_FAIL`).
- **Existential witnesses & `Squash`:** Constructing `Witness { value: witness_value }` proves `Predicate(witness_value)` (else `CHK_QUANTIFIER_FAIL`). `|proof|::Squash<Witness<...>>` hides the witness; unpacking is allowed **only** for a `|proof|::Strict` goal, and witness escape into runtime code or a relevant `Type` fails with `CHK_QUANTIFIER_FAIL` / `CHK_ERASED_FLOW_TO_RUNTIME`.
- **Induction (Natural & Structural Sum):** A recursive proof machine over `Nat` or a recursive `data`+`case` sum declares `terminates by <subject>`. Splitting on `count == 0` / `count > 0` (recursing on `count - 1`) or `match subject { Sum::Base -> ..., Sum::Step { previous } -> recurse(previous) }` proves the base case directly and verifies the inductive step: (1) recursive call premises hold, (2) strict descent via M10's `OP_RANK_CHECK` (or subterm `previous <_{struct} subject`), and (3) `ensures` holds with the inductive hypothesis (else `CHK_INDUCTION_STEP_FAIL`).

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
- **Zero new reserved keywords** (matching `mathematical_bindings.md#scope`):
  - `erased` (inside `[erased]`), `embed`, `Int`, `Nat`, `Rat`, and core-imported `Level`, `Type`, `Strict`, `Squash`, `Box`, `Identity` stay `TOK_IDENT`, matched by `span_eq` or resolved through the `{omega}/language/core/proof/foundation.omg` import alias.
  - Existing tokens `TOK_LET`, `TOK_DATA`, `TOK_MACHINE`, `TOK_BOUNDARY`, `TOK_REQUIRES`, `TOK_ENSURES`, `TOK_LBRACKET`, `TOK_RBRACKET`, `TOK_ARROW`, `TOK_BAR` already cover all proof syntax.

### 3.2 `pass1_index/index.omg`
1. **Core foundation recognition:** When Pass 1 scans `use {omega}/language/core/proof/foundation.omg as <alias>;`, it records `prog.proof_import_id` so `|<alias>|::{Level, Type, Strict, Squash, Box, Identity}` resolves to core proof types and constructors without polluting ordinary namespaces.
2. **Scanning `[erased]`:**
   - In `scan_params`, allow optional `[erased]` between the parameter name and `:` (`x [erased]: T`), setting `Param.flags |= PARAM_ERASED`.
   - In `scan_data` fields, allow optional `[erased]` between the field name and `:`, setting `Member.flags |= MEMBER_ERASED`.
3. **Scanning `DECL_MATH_DEF` & `DECL_CALLABLE_ALIAS`:**
   - Top-level `[public] [boundary] let name(params): Ret [= expr];` emits `DECL_MATH_DEF` (with `FLAG_IS_AXIOM` for `boundary`), storing parameters in `params[]` and the body span in `body_start..body_len`.
   - `data Alias<...> = machine(params) requires ... ensures ...;` emits `DECL_CALLABLE_ALIAS`, storing its formal parameters and `ContractSpan`s.
4. **Classifying proof machines (`FLAG_IS_THEOREM`):**
   - In `scan_machine`, set `Decl.flags |= FLAG_IS_THEOREM` when `ret_type == TY_UNIT`, no `@mutable` params exist, `reaches none`, `crashes none`, and either `contract_count > 0` or any param has `PARAM_ERASED`/`TYF_ERASED`.
5. **Layout resolution (`resolve_layouts`):**
   - Skip every `Member` with `(m.flags & MEMBER_ERASED) != 0` or `(types[m.type_id].flags & TYF_ERASED) != 0` when computing `byte_offset`, `byte_size`, and `align` (set `m.byte_offset = 0`, 0 bytes added).
   - If a non-erased `Member` has `TYF_ERASED`, record a deferred error so Pass 2/3 rejects it with `CHK_MATH_TYPE_IN_RUNTIME`.

### 3.3 `pass2_lower/lower.omg`
1. **Erased mode & boundary tracking:**
   - For `DECL_MACHINE` with `FLAG_IS_THEOREM`, `lower_machine` runs with `ir.erased_mode = 1` for the entire body.
   - For ordinary machines, `ir.erased_mode = 0` during runtime statements and switches to `1` while lowering `requires`/`ensures`, `[erased]` local initializers (`let w [erased]: T = ...;`), `[erased]` field initializers, `[erased]` call arguments, and `OP_LEMMA_CALL` statements.
   - Record per-`Val` erasure in `val_erased[v]: u8` (`1` when produced in `ir.erased_mode == 1`, read from a `PLACE_ERASED` place, or typed `TYF_ERASED`).
   - Reject (or flag for Pass 3 `CHK_MATH_TYPE_IN_RUNTIME`) any `TY_PROP`/`TY_INT`/`TY_NAT`/`TY_RAT` or `embed(...)` used when `ir.erased_mode == 0`.
2. **Lowering mathematical expressions & propositions:**
   - Lower `requires`/`ensures` into `ProofArena` nodes (`PROP_CMP`, `PROP_AND`, `PROP_OR`, `PROP_NOT`, `PROP_IMPLIES`, `PROP_CALL_PRED`, `PROP_FORALL`, `PROP_EXISTS`), emitting `OP_PROOF_ASSUME` at entry and post-call and `OP_PROOF_ASSERT` at pre-call and exit (all `INST_ERASED`).
   - Lower `embed(e)` to `OP_EMBED` (`TY_INT`, `INST_ERASED`), and lower mathematical `+`/`-`/`*`/`/` and `|proof|::Identity::<T>(a, b)` to `OP_MATH_BINOP` (`INST_ERASED`).
3. **Lowering lemma calls, hypothesis calls, & induction:**
   - Lower statement calls to a `FLAG_IS_THEOREM` machine or a generic hypothesis `Step: Alias` in `ir.erased_mode = 1`: evaluate arguments, emit `OP_PROOF_ASSERT(precond)` for each substituted `requires`, emit `OP_LEMMA_CALL`, and emit `OP_PROOF_ASSUME(concl)` for each substituted `ensures`.
   - For a recursive lemma call in the same SCC, emit M10's `OP_RANK_CHECK` (for `Nat` `terminates by n` or structural sum depth) directly before `OP_LEMMA_CALL`.
   - Lower `|proof|::Squash` construction and elimination to `OP_SQUASH_INTRO` and `OP_SQUASH_ELIM` (`INST_ERASED`).

### 3.4 `pass3_check/check.omg`
1. **`CheckState` additions (flat 1D SoA, zero heap):**
   - `val_erased: [u8; 128];` (`1` = erased, proof-only, or squash-derived)
   - `assumed_props: [u16; 64]; assumed_prop_count: u8;` (active `PropId`s on the current path, intersected at `CfgStates` joins)
   - `struct_subterm_of: [u16; 128];` (maps payload `ValId` from `OP_CASE_PAYLOAD` to its parent sum `ValId` for structural induction)
2. **Erasure boundary enforcement (on every non-`INST_ERASED` instruction when `cs.blk_dead == 0`):**
   - Reject with `CHK_ERASED_FLOW_TO_RUNTIME` if any operand `v` of a runtime instruction (`OP_BRANCH`, `OP_SELECT`, `OP_STORE` to a non-erased place, `OP_FIELD_WRITE` to a non-erased field, a non-erased `OP_CALL` arg, or runtime `OP_RETURN`) has `val_erased[v] == 1`.
   - Reject with `CHK_MATH_TYPE_IN_RUNTIME` if any non-erased `Place` or runtime `Val` has `(types[ty].flags & TYF_ERASED) != 0`.
   - Set `val_erased[dst] = 1` for any instruction reading a `PLACE_ERASED` or consuming a `val_erased` operand.
3. **Mathematical arithmetic & `OP_EMBED`:**
   - `OP_EMBED(dst, src)`: copies `src`'s sign-magnitude `[lo, hi]` interval into `dst` (preserving `lo >= 0` for unsigned `src`). `dst` has type `TY_INT` and needs no finite overflow check.
   - `OP_MATH_BINOP`: `ADD`/`SUB`/`MUL` on `TY_INT` always succeed (propagating unbounded sign-magnitude intervals when representable, else widening to unbounded). `SUB` on `TY_NAT` requires `prove_val_le(rhs, lhs)` (else `CHK_THEOREM_UNPROVED`); `DIV` requires `rhs != 0` (`lo > 0 || hi < 0`) and returns `TY_RAT`.
4. **Propositional & quantifier checking (`check_prop(cs, ir, pa, prop_id, depth)` — bounded iterative/depth <= 8):**
   - `PROP_TRUE` passes; `PROP_FALSE` fails unless `cs.blk_dead == 1` or `assumed_props` is contradictory.
   - `PROP_CMP` uses the sign-magnitude interval and relational `val_eq_val` / `rel_*` solver, plus congruence (`f(a) == f(b)` when `Identity(a, b)` holds) and field-by-field record equality (`contracts.md#record-identity-from-field-identities`).
   - `PROP_AND(a, b)` proves both `a` and `b`; `PROP_OR(a, b)` proves `a` or `b` (or splits on an assumed `PROP_OR`); `PROP_IMPLIES(a, b)` temporarily pushes `a` into `assumed_props` and proves `b`.
   - `PROP_CALL_PRED` checks for a direct match in `assumed_props` (congruent under `val_eq_val`), or unfolds the `DECL_MATH_DEF` body once (bounded by `depth < 4`; never unfolds `FLAG_IS_AXIOM`).
   - `PROP_FORALL` / hypothesis instantiation matches `assumed_props` or an explicit `OP_LEMMA_CALL` with exact argument substitution (no unbounded E-matching; depth <= 4), or fails with `CHK_QUANTIFIER_FAIL`.
   - `PROP_EXISTS` / `OP_SQUASH_ELIM`: `OP_SQUASH_ELIM` requires the enclosing goal to be `TY_PROP` (`|proof|::Strict`) and sets `val_erased[dst] = 1`; letting a squash-extracted witness reach a relevant `Type` or runtime return fails with `CHK_QUANTIFIER_FAIL` / `CHK_ERASED_FLOW_TO_RUNTIME`.
5. **Lemma calls & induction (`OP_LEMMA_CALL`, `OP_PROOF_ASSERT`, `OP_PROOF_ASSUME`):**
   - `OP_PROOF_ASSERT` calls `check_prop` and maps failures by `imm` to `CHK_THEOREM_UNPROVED` (`0`), `CHK_LEMMA_PRECOND` (`1`), `CHK_INDUCTION_STEP_FAIL` (`2`), or `CHK_QUANTIFIER_FAIL` (`3`).
   - `OP_PROOF_ASSUME` appends `PropId` to `cs.assumed_props[]` and, for `PROP_CMP`, tightens intervals and relations using M3's narrowing.
   - **Structural induction:** On `OP_CASE_PAYLOAD(dst, sum_place, tag, f_idx)` where `dst` has the same recursive sum `TypeId` as `sum_place`, record `cs.struct_subterm_of[dst] = val_of(sum_place)`. In `OP_RANK_CHECK` for a recursive proof machine on a sum, accept `next_v` as strictly decreasing when `struct_subterm_of[next_v] == entry_rank_val[0]`; otherwise reject with `CHK_INDUCTION_STEP_FAIL`.

### 3.5 `pass4_emit/emit.omg`
- **Complete erasure (0 bytes emitted):**
  1. Skip every `Decl` with `DECL_MATH_DEF`, `DECL_CALLABLE_ALIAS`, or `(Decl.flags & FLAG_IS_THEOREM) != 0`; emit **0 bytes** and no symbol table entry.
  2. Skip all `INST_ERASED` instructions (`OP_EMBED`, `OP_MATH_BINOP`, `OP_LEMMA_CALL`, `OP_PROOF_ASSERT`, `OP_PROOF_ASSUME`, `OP_SQUASH_INTRO`, `OP_SQUASH_ELIM`, plus M3/M10 erased ops).
  3. **ABI filtering (Win64 `rcx/rdx/r8/r9` & SysV64 `rdi/rsi/rdx/rcx/r8/r9` + stack args):** When assigning physical registers or stack slots for machine prologues and `OP_CALL` argument moves, skip every `Param` with `(p.flags & PARAM_ERASED) != 0` or `(types[ty].flags & TYF_ERASED) != 0`. Increment the physical ABI arg index **only** for runtime parameters.
  4. **Record layout:** Because `resolve_layouts` skips `[erased]` fields, `OP_FIELD_READ`/`OP_FIELD_WRITE` and struct copies see only runtime fields with 0-byte overhead.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi, 0 Emitted Proof Bytes) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | `[erased]` param & ABI erasure | `machine add_ok(x: u64, w [erased]: u64) -> u64 requires x == w && x <= 100 { x + 1 }` (emitted Win64/SysV64 takes only `rcx`/`rdi`) | Same signature returning `w` or branching `if w == 0 { ... }` fails with `CHK_ERASED_FLOW_TO_RUNTIME` |
| **T2** | `[erased]` record field (0-byte layout) | `data Cert { val: u32; tag [erased]: Int; }` has `byte_size == 4`, `align == 4`; runtime reads `c.val` | Reading `c.tag` into a runtime `let y: u32 = ...` or runtime `if` fails with `CHK_ERASED_FLOW_TO_RUNTIME` |
| **T3** | `Int`/`Nat`/`Rat` + `embed` in specs | `machine sum_safe(a: u32, b: u32) -> u64 ensures embed(result) == embed(a) + embed(b) { (a as u64) + (b as u64) }` | `machine bad(x: Int) -> u64 { 0 }` (non-erased `Int` param) or runtime `let z: u64 = embed(a);` fails with `CHK_MATH_TYPE_IN_RUNTIME` |
| **T4** | Mathematical `Nat` subtraction & `Rat` division | Proof machine with `requires n >= 1` forming `Nat` `n - 1` and `requires d != 0` forming `embed(a) / embed(d)` (`TY_RAT`) | Forming `Nat` `n - 1` without `n >= 1`, or `embed(a) / embed(d)` without `d != 0`, fails with `CHK_THEOREM_UNPROVED` |
| **T5** | Proof machine ("theorem") + lemma citation | `machine mono(x: u64) requires x < 10 ensures x + 1 <= 10 {}` cited via `mono(k);` to prove `k + 1 <= 10` (0 bytes emitted for `mono`) | Caller cites `mono(k)` without proving `k < 10`, failing with `CHK_LEMMA_PRECOND` |
| **T6** | Unproved theorem `ensures` | `machine inc_gt(x: u64) requires x < 100 ensures x + 1 > x {}` | `machine false_law(x: u64) requires x < 100 ensures x + 1 < x {}` fails with `CHK_THEOREM_UNPROVED` |
| **T7** | Universal hypothesis (`Step: Alias`) | `data Pos = machine(x: u8) requires x != 0 ensures x > 0; machine use_pos<Step: Pos>(n: u8) requires n != 0 ensures n > 0 { Step(n); }` instantiated with valid `nz_pos` | Instantiating `use_pos` with a theorem requiring `x > 5` or calling `Step(n)` without `n != 0` fails with `CHK_QUANTIFIER_FAIL` / `CHK_LEMMA_PRECOND` |
| **T8** | Existential `Witness` + `Squash` elimination | Unpacking `|proof|::Squash<Witness<...>>` inside a proof machine whose `ensures` is `|proof|::Squash<...>` (`Strict`) | Returning unpacked `Witness.value` from a runtime machine or non-strict `Type` result fails with `CHK_QUANTIFIER_FAIL` / `CHK_ERASED_FLOW_TO_RUNTIME` |
| **T9** | `Nat` induction (`terminates by n`) | Recursive proof machine `sum_bound(n [erased]: Nat) terminates by n ensures ...` splitting `n == 0` vs `n >= 1` and calling `sum_bound(n - 1)` | Calling `sum_bound(n)` without decreasing or omitting the `n == 0` base case fails with `CHK_INDUCTION_STEP_FAIL` |
| **T10** | Structural sum induction (`data` + `case`) | Recursive proof machine over `data Peano { case Zero; case Succ { prev: Peano }; }` matching `Zero` and recursing on `prev` (`struct_subterm_of[prev] == p`) | Recursing on `p` instead of `prev` (not a strict subterm) fails with `CHK_INDUCTION_STEP_FAIL` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA `ProofArena`:** Fixed-capacity `prop_kind[256]`, `prop_aux[256]`, `prop_a[256]`, and `prop_b[256]` live in `ScratchArena` (reset `prop_count = 0` per machine; ~3 KiB total, L1-resident) with sentinel `0` and no nested arrays or pointers.
2. **2-State Loops & Hard Depth Caps:** `check_prop` uses a bounded iterative worklist (or strict `depth <= 4` cap for `DECL_MATH_DEF` unfolding and quantifier instantiation) with explicit loop bounds (`i < 64`, `prop_id < 256`) so `source-rust` proves termination and array bounds in $O(1)$ per helper.
3. **Zero Global Rewrite Search:** Lemmas and universal hypotheses (`Step: Alias`) apply **only** at explicit `OP_LEMMA_CALL` sites; `assumed_props` is a flat 64-entry array scanned linearly in $O(k)$ with no E-graph or backtracking search.
4. **Zero Runtime / CFG / ABI Bloat:** All proof opcodes (`59..=65`) carry `INST_ERASED`, theorem machines (`FLAG_IS_THEOREM`) and `[erased]` fields/params emit **0 bytes**, and `CfgStates` adds only a small fixed `assumed_props` mask/array without adding runtime CFG blocks.
