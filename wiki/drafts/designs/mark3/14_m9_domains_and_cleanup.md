# MARK III Milestone 9 Blueprint: D8 (User-Defined `domain`s, `T in D`, `as +D`/`as -D`, `Wrapping`/`Saturating`/`Trapping`, Domain Cleanup)

**Builds on:** M2 (`TypeEntry` table, sign-magnitude intervals), M3 (`INST_ERASED`, `OP_ASSUME`/`OP_ASSERT_REQ`, `ContractSpan`), M4 (scaled `MAX_*` arenas), M5 (`place_linear_mask`, `place_rest_mask`, `NllUses`, partial-move checks), M6 (generics), M8 (`EffectTable`, `CRASH_TRAP`, `EFF_IS_CLEANUP`, `OP_CRASH`).  
**Governing Spec:** `wiki/spec/language/domains.md`, `wiki/spec/language/numeric_values.md`, `wiki/spec/language/ownership.md`, `wiki/spec/terminal-psi/ownership.md`.

> **Spec alignment note:** In Omega, domain conjunction in types uses `&` (`i32 in Km & Positive`), never `+`. Domain casts use `=`, `+`, `-` (`distance as =Km -Positive +Small`), and domain declarations end with `;` with no `{ }` body (`domain-brace-retirement`, `predicate-subject-self`).

---

## 1. Spec Rules Summary

### 1.1 `domain` Declarations, Carrier-Exact Membership, & Refinement
- **Spec:** `wiki/spec/language/domains.md#declaration-and-membership`, `#carrier-exact-membership`, `#refinement-and-tests`, `#aliases-and-identity`.
- **Syntax (semicolon-terminated, no `{ }` body):**
  ```omega
  domain i32::Km;                                           // Predicate-free tag
  domain i32::Positive requires self > 0;                   // Logical subject `self` (carrier i32)
  domain i32::Positive::Small requires self < 100;          // Single-parent refinement (inherits Positive)
  public domain Guard::Held dropped by release_guard;       // Automatic cleanup selection
  public domain Socket::Usable = Socket::Connected & Socket::Authenticated; // Transparent alias
  ```
- In `requires`, `self` names the bare underlying value (no `(value)` binder, field, or runtime parameter).
- **Carrier-exact membership:** A domain on `u16` applies only to `u16`, never `u8` or `u32`.
- **Refinement (`Parent::Child::Leaf`):** Single-parent inheritance; having a child implies having every ancestor. Aliases expand to their underlying domains before identity checks.

### 1.2 Type Syntax (`BaseType in FirstDomain & SecondDomain`) & Domain-Set Algebra
- **Spec:** `wiki/spec/language/domains.md#literals-and-expected-types`, `#domain-composition-and-operators`, `#aliases-and-identity`.
- `BaseType in FirstDomain & SecondDomain` shares the exact layout, size, alignment, and ABI of `BaseType` (no runtime tag or wrapper).
- **Set algebra:** Normalized domain sets expand aliases and include ancestors; order ignores position (`First & Second == Second & First`) and duplicates collapse (`First & First == First`).
- **No implicit subtyping or weakening:** `let` bindings, arguments, fields, returns, and CFG joins require **exact** normalized domain equality (`lhs.domain_mask == rhs.domain_mask`). A proved flow fact `value in Domain` neither changes `value`'s static type nor selects operators.

### 1.3 Domain Casts (`as =Keep -Remove +Add`) & Carrier Casts (`as BaseType +Add`)
- **Spec:** `wiki/spec/language/domains.md#exact-coercion-and-erasure`, `#domain-only-casts`, `#carrier-casts`, `#mutable-views`, `#grouping`.
- **Domain-only cast (`value as =Keep -Remove +Add`):** Keeps the base type and accounts for **every** domain on `value`:
  - `=Domain`: `value` has `Domain`; result keeps it.
  - `-Domain`: `value` has `Domain`; result drops it. Proved facts survive (`value > 0` survives `as -Positive`), but `-Domain` **cannot** drop a `dropped by` cleanup handler or access restriction.
  - `+Domain`: `value` lacks `Domain`; result adds `Domain` and missing ancestors after proving each `requires` predicate on `value`.
  - Rejects unaccounted domains (`CHK_DOMAIN_MISMATCH`), duplicates, `=Domain`/`-Domain` on absent domains, `+Domain` on present domains, or dropping an ancestor while keeping/adding its child (`CHK_DOMAIN_CONFLICT`).
- **Carrier cast (`value as BaseType [+Domain...]`):** Requires **no** domains on `value` (`domain_mask == 0`, else `CHK_DOMAIN_MISMATCH`); converts the base type exactly, then proves any `+Domain`.
- **Mutable views (`@mutable value as -Domain`):** Dropping `-Domain` through `@mutable` records `Domain` in `place_dom_debt_mask` on `value`; when the loan ends, the checker must prove `Domain`'s predicate on `value`.
- **Zero runtime effect:** `as` never runs user code, traps, saturates, wraps, or allocates.

### 1.4 Built-In Numeric Policy Domains (`Wrapping`, `Saturating`, `Trapping`) & Policy Operators
- **Spec:** `wiki/spec/language/numeric_values.md#overflow-policies`, `#policy-operators`, `#policy-domains`, `#integer-quotient-and-remainder`, `#shift-counts`, `#policy-realization`.
- **Mutual exclusion:** At most one of `Wrapping`, `Saturating`, or `Trapping` may qualify a type (`CHK_DOMAIN_CONFLICT`).
- **Operand rules:**
  - Core policy domains define `+`, `-`, `*`, `/`, `%`, unary `-`, `&`, `|`, `^`, `~` on `(Carrier in Policy, Carrier in Policy)`, `(Carrier in Policy, Carrier)`, and `(Carrier, Carrier in Policy)` returning `Carrier in Policy` when no other user domain is attached. Comparisons `<`, `<=`, `>`, `>=`, `==`, `!=` accept the same shapes and return `bool` (`crashes none`).
  - For shifts `<<`, `>>`, the shifted operand picks the policy and result `Carrier in Policy`. The count may be `ShiftCarrier` or `ShiftCarrier in {Wrapping|Saturating|Trapping}`; its policy never changes shift behavior.
  - Suffixed operators (`+%`, `-%`, `*%`, `/%`, `%%`, `<<%`, `>>%`; `+|`, `-|`, `*|`, `/|`, `%|`, `<<|`, `>>|`; `+!`, `-!`, `*!`, `/!`, `%!`, `<<!`, `>>!`) take **unqualified** operands and return **unqualified** `Carrier`.
- **Exact operation semantics (fixed-width `u8..u64`, `i8..i64`):**

| Operation | `Exact` (default) | `Wrapping` | `Saturating` | `Trapping` (`crashes Trap`) |
| --- | --- | --- | --- | --- |
| `+`, `-`, `*` | Static proof in `[MIN, MAX]` | Modulo `2^BITS` (total) | Clamp to `[MIN, MAX]` (total) | Trap if outside `[MIN, MAX]` |
| Unary `-` | Static proof (`u`: `value == 0`; `i`: `value != MIN`) | `0 -% value` (`-MIN -> MIN`) | `u`: `0`; `i`: `-MIN -> MAX` | Trap on `u: value != 0`, `i: value == MIN` |
| `/` | Static `divisor != 0` & `!(MIN / -1)` | Static `divisor != 0`; `MIN / -1 -> MIN` | Static `divisor != 0`; `MIN / -1 -> MAX` | Trap on `divisor == 0` or `MIN / -1` |
| `%` | Static `divisor != 0` & `!(MIN % -1)` | Static `divisor != 0`; `MIN % -1 -> 0` | Static `divisor != 0`; `MIN % -1 -> 0` | Trap on `divisor == 0` or `MIN % -1` |
| `<<`, `>>` | Static `0 <= shift < BITS` (+ `<<` fit) | Count `mod BITS` (Euclidean) | Static `0 <= shift < BITS`; `<<` clamps | Trap if `shift < 0 \|\| shift >= BITS` or `<<` overflows |
| `&`, `\|`, `^`, `~` | Total | Total | Total | Total (`crashes none`) |

- **Crash contract:** Any reachable `Trapping` arithmetic, shift, or negation operation whose trap cannot be statically disproved is a `CRASH_TRAP` site requiring caller `crashes Trap` (M8 `CHK_EFFECT_CRASHES`).

### 1.5 Domain-Selected Automatic Cleanup (`dropped by`)
- **Spec:** `wiki/spec/language/domains.md#domain-selected-automatic-cleanup`, `wiki/spec/language/ownership.md#consumers-and-cleanup`, `wiki/spec/terminal-psi/ownership.md#nominal-cleanup`.
- `domain Carrier::DomainName dropped by release;` or `data Carrier [linear] dropped by release { ... }` binds one static cleanup machine `release(value: Carrier [in DomainName]) -> Unit`.
- Each owned value may select at most one distinct `cleanup_decl` across default and attached domains; identical handlers coalesce, conflicts reject (`CHK_DOMAIN_CONFLICT`).
- **Cleanup contract (M8 `EFF_IS_CLEANUP`):** `release` takes one by-value parameter, returns `Unit`, declares `crashes none`, avoids `ProcessExit`, and has `suspends false` and `blocks false` (`CHK_DOMAIN_CLEANUP_FAIL` / `CHK_CRASH_LINEAR_LEAK`).
- **Scope exit and M5 linearity:** On normal scope exit, return, or overwrite, live owned places with `cleanup_decl != 0` call `cleanup_decl(move place)` in reverse declaration order, clearing `place_linear_mask[place]` for `[linear]` types. Partial moves out of places with cleanup reject (`CHK_DOMAIN_CLEANUP_FAIL`). Inside `cleanup_decl` or the type's owning package, `let Carrier { ... } = move value;` unpacks the value without re-running cleanup.

---

## 2. Data Structures (SoA, Fixed-Capacity, M4–M8-Aligned)

### 2.1 `arena/program.omg` Additions
- **New `Decl.kind`** (continuing after M7's `DECL_SATISFIES = 7`):
  ```omega
  public const DECL_DOMAIN: u8 = 8; // `domain Carrier::Name [requires ...] [dropped by ...];`
  ```
- **Pre-seeded numeric policy bits & constants** (`1..=63` fit in `u64` mask via `1u64 << (bit - 1)`):
  ```omega
  public const MAX_DOMAINS: u64 = 64; // slot 0 = sentinel; live bits 1..=63

  public const DOM_BIT_WRAPPING: u8    = 1;
  public const DOM_BIT_SATURATING: u8  = 2;
  public const DOM_BIT_TRAPPING: u8    = 3;
  public const DOM_FIRST_USER_BIT: u8  = 4;

  public const DOM_MASK_WRAPPING: u64       = 1; // 1 << 0
  public const DOM_MASK_SATURATING: u64     = 2; // 1 << 1
  public const DOM_MASK_TRAPPING: u64       = 4; // 1 << 2
  public const DOM_MASK_NUMERIC_POLICY: u64 = 7; // Wrapping | Saturating | Trapping
  ```
- **Flat POD `DomainEntry` in `ProgramArena`** (1-based indexed by `domain_bit` `1..=63`; slot `0` = ZII sentinel):
  ```omega
  public data DomainEntry [copy] {
      decl_id: u64;       // DECL_DOMAIN DeclId (0 for pre-seeded Wrapping/Saturating/Trapping)
      carrier_ty: u16;    // Exact base carrier TypeId (0 = carrier-generic / core numeric policy)
      parent_bit: u8;     // Immediate parent domain_bit (0 if root domain)
      is_alias: u8;       // 1 if `domain A = B & C;`
      ancestor_mask: u64; // Self bit | all ancestor bits (or expanded alias constituent mask)
      pred_start: u64;    // Raw `requires` expr byte offset in src (0 if predicate-free)
      pred_len: u64;      // Byte length of `requires` expr
      cleanup_decl: u64;  // `dropped by` DECL_MACHINE DeclId (0 if none)
  }
  ```
  Add to `ProgramArena`: `domains: [DomainEntry; 64]; domain_count: u64;` (initialized to `3` in `reset_program` with slots `1..=3` pre-seeded).  
  Add to `Decl`: `domain_bit: u8; cleanup_decl: u64;` (`cleanup_decl` serves both `DECL_DATA` default-domain `dropped by` and `DECL_DOMAIN`).
- **`TypeEntry` unification (replaces ad-hoc `TYF_WRAP`, `TY_U32_WRAP`, `TY_U64_WRAP`):**
  ```omega
  // Add to TypeEntry:
  domain_mask: u64;   // Normalized atomic domain bitmask (0 = exact / unqualified default)
  cleanup_decl: u64;  // Resolved unique `dropped by` machine DeclId (0 if none)
  ```
  Interning key for `intern_type` includes `(kind, flags, elem_ty, decl_id, array_len, bit_width, domain_mask)`. `strip_domains(prog, ty_id)` returns the base unqualified `TypeId` (`domain_mask = 0`).

### 2.2 `arena/flat_ir.omg` Additions
- **Arithmetic policy mode in `Inst.imm`** (ZII `0` = Exact; avoids quadrupling opcode count):
  ```omega
  public const ARITH_EXACT: u64 = 0; // Default Exact (static proof, zero runtime trap)
  public const ARITH_WRAP: u64  = 1; // Wrapping (mod 2^W / count mod W)
  public const ARITH_SAT: u64   = 2; // Saturating (clamp to [MIN, MAX])
  public const ARITH_TRAP: u64  = 3; // Trapping (runtime `ud2` + CRASH_TRAP site)
  ```
  Applies uniformly to `OP_ADD_TRAP (4)`, `OP_SUB_TRAP (5)`, `OP_MUL_TRAP (19)`, `OP_DIV_TRAP (20)`, `OP_MOD_TRAP (21)`, `OP_SHL (26)`, `OP_SHR (27)`, `OP_NEG_TRAP (39)`. (Retire ad-hoc `OP_ADD_WRAP (33)` / `OP_SUB_WRAP (34)` once migrated.)
- **New opcodes** (continuing after M8's `OP_PROCESS_EXIT = 53`):
  ```omega
  public const OP_ADMIT_DOMAIN: u8  = 54; // dst = ValId, arg0 = src ValId, imm = added_mask, type_id = target TypeId
  public const OP_STRIP_DOMAIN: u8  = 55; // dst = ValId, arg0 = src ValId, imm = removed_mask, type_id = target TypeId
  public const OP_DOMAIN_ASSERT: u8 = 56; // INST_ERASED: arg0 = pred bool ValId, imm = domain_bit (must prove 1..=1)
  ```
- **Mutable-view domain debt in `CheckState` / `CfgStates` (`pass3_check/check.omg`):**
  - `place_dom_debt: [u64; 128];` tracks domains dropped via `@mutable p as -D` that must be proved again when the loan ends. `CfgStates` stores it flat in `[u64; 4096]` and requires exact equality at CFG joins, like `place_rest_mask`.

### 2.3 New Diagnostic Codes (`pass3_check/check.omg`, continuing after M8's `CHK_EFFECT_TRAIT_REFINE = 48`)
```omega
public const CHK_DOMAIN_PREDICATE: u8    = 49; // `as +D` (or mutable-view repair) failed to prove domain `requires`
public const CHK_DOMAIN_CONFLICT: u8     = 50; // Mutually exclusive numeric policies, orphaned child, or conflicting `dropped by`
public const CHK_DOMAIN_MISMATCH: u8     = 51; // Unaccounted domain in cast, carrier mismatch, type domain_mask mismatch, or carrier cast on qualified val
public const CHK_DOMAIN_CLEANUP_FAIL: u8 = 52; // Invalid `dropped by` contract/sig, stripping cleanup domain, or partial move of cleanup-bearing place
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- Reuse `TOK_AS (13)`, `TOK_IN (24)`, `TOK_REQUIRES (18)`, `TOK_AMP (61)`, `TOK_PLUS (52)`, `TOK_MINUS (53)`, `TOK_EQ (57)`.
- Add `TOK_DOMAIN: u16 = 37` (`domain`, after M8's `TOK_CRASH = 36`). Keep `dropped`, `by`, `Wrapping`, `Saturating`, `Trapping` as contextual `TOK_IDENT`s.
- Add suffixed policy operator tokens in `82..=102`:
  - Wrapping: `TOK_PLUS_PCT (82)` `+%`, `TOK_MINUS_PCT (83)` `-%`, `TOK_STAR_PCT (84)` `*%`, `TOK_SLASH_PCT (85)` `/%`, `TOK_PCT_PCT (86)` `%%`, `TOK_SHL_PCT (87)` `<<%`, `TOK_SHR_PCT (88)` `>>%`.
  - Saturating: `TOK_PLUS_PIPE (89)` `+|`, `TOK_MINUS_PIPE (90)` `-|`, `TOK_STAR_PIPE (91)` `*|`, `TOK_SLASH_PIPE (92)` `/|`, `TOK_PCT_PIPE (93)` `%|`, `TOK_SHL_PIPE (94)` `<<|`, `TOK_SHR_PIPE (95)` `>>|`.
  - Trapping: `TOK_PLUS_BANG (96)` `+!`, `TOK_MINUS_BANG (97)` `-!`, `TOK_STAR_BANG (98)` `*!`, `TOK_SLASH_BANG (99)` `/!`, `TOK_PCT_BANG (100)` `%!`, `TOK_SHL_BANG (101)` `<<!`, `TOK_SHR_BANG (102)` `>>!`.

### 3.2 `pass1_index/index.omg`
1. **Pre-seed `Wrapping`/`Saturating`/`Trapping`:** In `reset_program`, seed `domains[1..=3]` (`ancestor_mask = 1/2/4`, `carrier_ty = 0`) and register their names in `decl_buckets` (or resolve as core domains when in scope).
2. **`scan_domain`:** Parse `[public] domain Carrier::Name[::Child...]`:
   - If `=` follows, parse `&`-separated domain names (`is_alias = 1`) and end with `;`.
   - Else parse optional `requires <expr>` (`pred_start`, `pred_len`), optional `dropped by <machine_name>`, and trailing `;` (reject `{ }` bodies).
   - Allocate `bit = prog.domain_count + 1` (fail closed if `bit >= 64`); set `Decl.kind = DECL_DOMAIN`, `Decl.domain_bit = bit`.
3. **`scan_data`:** Accept optional `dropped by <machine_name>` after `[copy]`/`[linear]` and before `requires` or `{`.
4. **`resolve_domains` (2-state fixed-point pass in `resolve_layouts`):**
   - Resolve `carrier_ty`, `parent_bit`, and `cleanup_decl` for each `DomainEntry` and `DECL_DATA`.
   - Compute transitive `ancestor_mask` (reject alias cycles).
   - For each `cleanup_decl != 0`, set `prog.effects.decl_op_flags[cleanup_decl] |= EFF_IS_CLEANUP` (M8), verify signature `(1 param of carrier/qualified type) -> TY_UNIT`, and verify `crashes == 0`, no `ProcessExit`, no `EFF_SUSPENDS`, no `EFF_BLOCKS` (`CHK_DOMAIN_CLEANUP_FAIL`).
   - When interning `T in D1 & D2 ...`, compute `mask = union(ancestor_mask[Di])`, verify base-type match for each `Di` (`carrier_ty == 0 || carrier_ty == base_ty`, else `CHK_DOMAIN_MISMATCH`), reject `popcount(mask & DOM_MASK_NUMERIC_POLICY) > 1` (`CHK_DOMAIN_CONFLICT`), and resolve one `cleanup_decl` across `base_decl.cleanup_decl` and `mask` (reject conflicts with `CHK_DOMAIN_CONFLICT`).

### 3.3 `pass2_lower/lower.omg`
1. **Type parsing (`resolve_type_span`):** After base type `T`, if `TOK_IN` follows, parse `&`-separated domain paths (`D1 & D2 ...`) and intern `(T, normalized_mask)`.
2. **Domain & carrier casts (`lower_postfix` on `TOK_AS`):**
   - Parse optional target type `T`, then the longest run of `=`/`+`/`-` `<domain_path>` entries (`domains.md#grouping`).
   - **Carrier cast (`T` present):** Require `src.domain_mask == 0` (`CHK_DOMAIN_MISMATCH`), emit `OP_CAST` to `T`, then lower any `+D` entries below.
   - **Domain-only cast (`=`, `-`, `+`):** Compute `keep_mask`, `rem_mask`, and `add_mask` (expanding aliases and ancestors):
     - Emit `OP_STRIP_DOMAIN` if `rem_mask != 0`.
     - For each added bit `b` in `add_mask` with `domains[b].pred_len > 0`, set `erased_mode = 1`, bind `self` to `src_val` (base type), lower `domains[b].pred_start..pred_len` into `pred_val`, emit `OP_DOMAIN_ASSERT { arg0: pred_val, imm: b, flags: INST_ERASED }`, and restore `erased_mode = 0`.
     - Emit `OP_ADMIT_DOMAIN` if `add_mask != 0`.
   - For `@mutable p as ...`, re-type the borrow and record removed bits on the borrow `ValId` for Pass 3 loan-end checks.
3. **Arithmetic & shift lowering (`lower_binary` / `lower_unary`):**
   - **Suffixed operator (`+%`, `+|`, `+!`, etc.):** Require both operands have `domain_mask == 0` (`CHK_DOMAIN_MISMATCH`); emit with `imm = ARITH_WRAP / ARITH_SAT / ARITH_TRAP` and result `base_ty`.
   - **Unsuffixed operator (`+`, `-`, `*`, `/`, `%`, unary `-`, `<<`, `>>`, `&`, `|`, `^`, `~`, comparisons):**
     - Read `lhs_mask = types[lhs_ty].domain_mask`, `rhs_mask = types[rhs_ty].domain_mask`.
     - If `lhs_mask == 0 && rhs_mask == 0`, emit `imm = ARITH_EXACT`.
     - Else if both masks stay within `DOM_MASK_NUMERIC_POLICY` and match spec rules (arithmetic/cmp/bitwise: `lhs_mask == rhs_mask` or one is `0`; shift: shifted operand picks policy, count has any single policy or `0`), emit `ARITH_WRAP`/`ARITH_SAT`/`ARITH_TRAP` returning `T in P` (or `bool` for comparisons).
     - Else (mixed policies or extra user domains without exact operator decl), reject (`CHK_DOMAIN_CONFLICT` / `CHK_DOMAIN_MISMATCH`).
4. **Automatic cleanup emission (`emit_scope_cleanups`):**
   - Before `OP_RETURN`, scope-closing `OP_JUMP`, or mutable overwrite, walk live owned places in reverse (`p = ir.place_count .. 1`). If `types[p.type_id].cleanup_decl != 0` and `p` was not moved or consumed by a complete pattern in `cleanup_decl`/owning package, emit `OP_MOVE(p)` and `OP_CALL(cleanup_decl, [moved_val])`.
   - In `lower_let_record_pattern`, if the subject has `cleanup_decl != 0`, allow a complete consuming pattern only when `cur_decl == cleanup_decl` or `decls[cur_decl].file_id` is in the owning package, marking `p` consumed so `emit_scope_cleanups` skips it.

### 3.4 `pass3_check/check.omg`
1. **Entry & parameter domain facts:** For each `PLACE_PARAM` with `domain_mask != 0` on its `type_id`, seed its `requires` facts (emitted as `INST_ERASED` `OP_ASSUME` by Pass 2) so the body relies on `param in D`.
2. **Exact domain-mask matching:** `OP_STORE`, `OP_FIELD_WRITE`, `OP_CALL` args, `OP_RETURN`, and `OP_SELECT` require exact `TypeId` equality (`domain_mask` match), else `CHK_DOMAIN_MISMATCH`.
3. **`OP_STRIP_DOMAIN` (`arg0 = src, imm = rem_mask`):**
   - Require `(src_mask & rem_mask) == rem_mask` (`CHK_DOMAIN_MISMATCH`).
   - Require no remaining bit in `src_mask & ~rem_mask` has an ancestor in `rem_mask` (`CHK_DOMAIN_CONFLICT`).
   - Require no bit in `rem_mask` carries `cleanup_decl != 0` (`CHK_DOMAIN_CLEANUP_FAIL`).
   - Copy interval and relational facts from `arg0` to `dst` (`-D` keeps proved facts).
4. **`OP_ADMIT_DOMAIN` (`arg0 = src, imm = add_mask`) & `OP_DOMAIN_ASSERT`:**
   - `OP_DOMAIN_ASSERT`: require `val_lo[arg0] == 1 && val_hi[arg0] == 1` (proved `true` by the interval/relational solver), else `CHK_DOMAIN_PREDICATE`.
   - `OP_ADMIT_DOMAIN`: require `(src_mask & add_mask) == 0` (`CHK_DOMAIN_MISMATCH`), `popcount((src_mask | add_mask) & DOM_MASK_NUMERIC_POLICY) <= 1` (`CHK_DOMAIN_CONFLICT`), and copy interval/relational facts from `arg0` to `dst`.
5. **Arithmetic / shift / negation checking by `inst.imm`:**
   - `ARITH_EXACT (0)`: run existing representability, divisor, and shift-count proofs.
   - `ARITH_WRAP (1)`:
     - `+`, `-`, `*`, unary `-`, `<<`, `>>`: no overflow proof; set `dst` interval to `[MIN, MAX]` (or exact wrapped singleton).
     - `/`, `%`: still prove `0` not in `[rhs_lo, rhs_hi]` (no `MIN / -1` rejection).
   - `ARITH_SAT (2)`:
     - `+`, `-`, `*`, unary `-`: no overflow proof; compute `[clamp(lo), clamp(hi)]`.
     - `/`, `%`: prove `0` not in `[rhs_lo, rhs_hi]`.
     - `<<`, `>>`: still prove `0 <= count < W`.
   - `ARITH_TRAP (3)`:
     - Check whether Exact safety holds statically (`can_trap = !exact_safe`).
     - If `can_trap`, check M8's crash ceiling (`if infer_crashes == 0 && (CRASH_TRAP & ~ceil_crashes) == 0 -> CHK_EFFECT_CRASHES`), update `derived_crashes |= CRASH_TRAP`, and reject (`CHK_CRASH_LINEAR_LEAK`) if `EFF_IS_CLEANUP`.
     - On normal continuation, intersect `dst`'s interval with `[MIN, MAX]`.
6. **Cleanup & partial-move checks:**
   - Reject `OP_MOVE` with `field_idx != FIELD_WHOLE` if `types[p.type_id].cleanup_decl != 0` (`CHK_DOMAIN_CLEANUP_FAIL`).
   - When `OP_CALL(cleanup_decl, [moved_val])` runs on scope exit, `OP_MOVE` already cleared `place_linear_mask[p]`, so `check_return_inst`'s linear sweep passes.
   - At `expire_nll_loans`, if `place_dom_debt[root] != 0`, require lowered `OP_DOMAIN_ASSERT` checks to have cleared all bits, else `CHK_DOMAIN_PREDICATE`.

### 3.5 `pass4_emit/emit.omg` (x86-64 Codegen)
- `OP_ADMIT_DOMAIN`, `OP_STRIP_DOMAIN`, `OP_DOMAIN_ASSERT` emit **0 bytes**.
- **`ARITH_WRAP (1)`:**
  - `+`, `-`, `*`, unary `-`: emit `add`/`sub`/`imul`/`neg` + width truncation (`movzx`/`movsx` for `u8`/`i8`/`u16`/`i16`; 32-bit zero-extends `u32`, `movsxd` for `i32`).
  - Signed `/` & `%`: `cmp rax, MIN; jne .div; cmp rcx, -1; jne .div; mov rax, (MIN | 0); jmp .done; .div: cqo; idiv rcx; .done:`.
  - `<<`, `>>`: `and ecx, (W - 1)` (Euclidean mod for `W ∈ {8, 16, 32, 64}`), then `shl`/`shr`/`sar` + mask/sign-extend.
- **`ARITH_SAT (2)`:**
  - Unsigned `+`: `add` at type width, `mov rdx, MAX`, `cmovc rax, rdx` (for `u8`/`u16`, widen to 32/64-bit, `add`, `cmp rax, MAX`, `cmova rax, rdx`).
  - Unsigned `-`: `sub` at type width, `xor edx, edx`, `cmovc rax, rdx`.
  - Unsigned `*`: `u8`/`u16`/`u32` use 64-bit `imul`, `cmp rax, MAX; cmova rax, rdx`; `u64` uses `mul rcx; mov rdx, -1; cmovo rax, rdx`.
  - Signed `+`/`-`/`*`: compute at width (`add`/`sub`/`imul`); if `OF=1`, pick `MAX`/`MIN` from sign (`mov rdx, MAX; mov r8, MIN; cmovns rdx, r8; cmovo rax, rdx` for `+`/`-`, where `SF=0` means underflow `MIN` and `SF=1` means overflow `MAX`; for `*`, sign of `lhs ^ rhs` selects `MIN`/`MAX`).
  - Signed unary `-`: `neg` at width, `mov rdx, MAX`, `cmovo rax, rdx`. Unsigned unary `-`: `xor eax, eax`.
  - Signed `/` & `%`: `MIN / -1` gives `MAX`, `MIN % -1` gives `0`; else `cqo; idiv rcx`.
- **`ARITH_TRAP (3)`:**
  - Emit inline 4-byte forward-not-taken trap stub (`jcc +2; 0F 0B` `ud2`), no extra CFG blocks or fixups:
    - Unsigned `+`/`-`: `add`/`sub` at width + `jc +2; ud2` (or 64-bit `cmp` + `ja +2; ud2` for `u8`/`u16`).
    - Signed `+`/`-`/unary `-`: `add`/`sub`/`neg` at width + `jo +2; ud2`.
    - `*`: `u64` uses `mul rcx; jo +2; ud2`; narrower unsigned uses 64-bit `imul` + `cmp rax, MAX; ja +2; ud2`; signed uses `imul` at width + `jo +2; ud2`.
    - Unsigned unary `-`: `test rax, rax; jnz +2; ud2`.
    - `/` & `%`: `test rcx, rcx; jz +2; ud2`; signed also checks `lhs == MIN && rhs == -1` -> `ud2`; then `div`/`idiv`.
    - `<<` / `>>`: `cmp rcx, W; jae +2; ud2` (catches negative counts and `>= W`); `<<` also checks `(res >> cnt) == lhs` (`sar` signed, `shr` unsigned) + `jne +2; ud2`.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | `Wrapping` arithmetic (`+`, `-`, `*`, unary `-`, `<<`) | `(250u8 as +Wrapping) + 10 == 4`, `(-128i8 as +Wrapping) / -1 == -128`, `(1u32 as +Wrapping) << 33 == 2` | `(10u32 as +Wrapping) / x` with `x` possibly `0` -> `CHK_DIV_ZERO` (no `/ 0`) |
| **T2** | `Saturating` arithmetic (`+`, `-`, `*`, unary `-`) | `(250u8 as +Saturating) + 20 == 255`, `(3u8 as +Saturating) - 10 == 0`, `-( -128i8 as +Saturating ) == 127` | `(1u32 as +Saturating) << s` with `s == 32` -> out-of-range shift (`0 <= cnt < W`) |
| **T3** | `Trapping` + `crashes Trap` | `public machine add_t(a: u8 in Trapping, b: u8) -> u8 in Trapping crashes Trap { a + b }` (normal agrees; overflow traps) | Omitting `crashes Trap` (public default `crashes none`) -> `CHK_EFFECT_CRASHES` |
| **T4** | Mutually exclusive numeric policies | `let x: u32 in Wrapping = 1u32 as +Wrapping; let y: u32 in Saturating = x as -Wrapping +Saturating;` | `let bad: u32 in Wrapping & Saturating = ...;` -> `CHK_DOMAIN_CONFLICT` |
| **T5** | User predicate `domain` + `as +D` / `as -D` | `domain i32::Positive requires self > 0;`: `let p: i32 in Positive = 5 as +Positive; let prev: i32 = (p as -Positive) - 1;` (`p > 0` survives `-Positive`) | `let bad: i32 in Positive = 0 as +Positive;` (or unproved `x as +Positive`) -> `CHK_DOMAIN_PREDICATE` |
| **T6** | Domain-cast accounting & parent/child refinement | `domain i32::Pos::Small requires self < 100;`: `let s: i32 in Pos::Small = 7 as +Pos::Small; let p: i32 in Pos = s as =Pos -Pos::Small;` | (a) `s as =Pos` (unaccounted `Small`) -> `CHK_DOMAIN_MISMATCH`; (b) `s as -Pos =Pos::Small` (orphaned child) -> `CHK_DOMAIN_CONFLICT` |
| **T7** | Carrier-exact membership & carrier cast | `let a: u16 in Small = 7u16 as +Small; let b: u32 = (a as -Small) as u32;` | (a) `7u8 as +Small` (`u8 != u16`) -> `CHK_DOMAIN_MISMATCH`; (b) `a as u32` (qualified carrier cast) -> `CHK_DOMAIN_MISMATCH` |
| **T8** | Suffixed policy operators (`+%`, `+|`, `+!`) | `let a: u8 = 250u8 +% 10; let b: u8 = 250u8 +| 10;` (plain `u8` in/out, next `+` is Exact) | `let w: u8 in Wrapping = 1u8 as +Wrapping; let bad: u8 = w +% 1;` (qualified operand) -> `CHK_DOMAIN_MISMATCH` |
| **T9** | Automatic `dropped by` cleanup + M5 linearity & M8 `EFF_IS_CLEANUP` | `data Guard [linear] dropped by release_guard { id: u64; }`: `g` auto-calls `release_guard(move g)` on return (clears linear tracking) | (a) `release_guard` declares `crashes Trap` or calls `ProcessExit` -> `CHK_DOMAIN_CLEANUP_FAIL` / `CHK_CRASH_LINEAR_LEAK`; (b) `g as -Held` strips cleanup -> `CHK_DOMAIN_CLEANUP_FAIL` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **$O(1)$ `u64` domain bitmasks:** Each type stores one `domain_mask: u64`. Equality (`m1 == m2`), subset (`(m1 & m2) == m1`), union (`|`), policy exclusion (`(m & 7) & ((m & 7) - 1) == 0`, zero loops), and cast checks run in constant time.
2. **Flat 1D SoA `DomainEntry[64]` & `place_dom_debt[4096]`:** No nested arrays or heap allocations; slot `0` is zero-initialized, and `CfgStates.place_dom_debt` is flat 1D (`blk * 128 + p`), keeping Psi 05/06 field tracking $O(\text{fields})$.
3. **Lowered-form predicate checking (`OP_DOMAIN_ASSERT`):** Pass 2 lowers `requires` once into `INST_ERASED` `FlatIR` instructions; Pass 3 never re-parses source spans and reuses its interval/relational solver with no extra loops.
4. **Strict 2-state loops with explicit bounds:** `resolve_domains`, `emit_scope_cleanups`, and `check_domain_ancestors` use 2-state tail-recursive loops (`walk` <-> `step`) guarded by `bit < 64`, `decl_id < 512`, `p < 128` so `source-rust` proves bounds in $O(1)$.
5. **Zero CFG blowup for `Trapping`:** Pass 4 emits inline 4-byte `jcc +2; ud2` stubs directly in the instruction stream — no synthetic trap blocks, extra `CfgStates` slots, or fixup growth.
