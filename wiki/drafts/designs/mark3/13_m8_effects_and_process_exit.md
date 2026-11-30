# MARK III Milestone 8 Blueprint: Effects (`reaches`, `crashes`, `suspends`, `blocks`, `invokes`, `ProcessExit`)

**Builds on:** M3 (`08_m3_sums_patterns_contracts.md` — `TY_NEVER`, `blk_dead`, `INST_ERASED`), M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, Win64/SysV64 ABIs), M5 (`10_m5_ownership_loans_lifetimes.md` — `place_linear_mask`, `place_rest_mask`), M7 (`12_m7_traits_satisfies_boundaries.md` — `DECL_BOUNDARY`, `TraitParent`, `ProviderTable`, `contract_decl`).  
**Governing Spec:** `wiki/spec/language/effects.md`, `wiki/spec/language/process_exit.md`, `wiki/spec/terminal-psi/calls_and_outcomes.md`, `wiki/spec/terminal-psi/boundary_calls.md`.

---

## 1. Spec Rules Summary

### 1.1 Clause Defaults: Ordinary `machine`s vs. `boundary trait` Requirements
- **Spec:** `wiki/spec/language/effects.md#declarations`, `#open-callable-contracts`, `#static-binder-contract-dependencies`.
- **Header syntax:** Clauses have no internal semicolons; a bodyless declaration ends with one trailing `;` (`machine op() reaches A + B crashes none suspends blocks;`), and a checked body follows directly with `{ ... }`. An empty clause keyword (`reaches` with no service or `none`) rejects.
- **Defaults by context (fail closed):**

| Context | Omitted `reaches` | Omitted `crashes` | Omitted `suspends` / `blocks` | Omitted `invokes` |
| --- | --- | --- | --- | --- |
| **Private checked body** | Infer from calls | Infer from sites/calls | Infer from calls | Infer from calls |
| **Public checked body** | Infer from calls (`optional-reach-ceilings`) | **`crashes none`** | **Never** (`false`) | Infer from calls |
| **Bodyless ordinary `trait` op** | Open (defer to impl) | Open (defer to impl) | Never (`false`) | No sync entry |
| **`boundary trait` op / runtime callable** | **Reject** (`CHK_BOUNDARY_OPEN_CONTRACT`) | **Reject** (`CHK_BOUNDARY_OPEN_CONTRACT`) | Never (`false`) | No sync entry |

### 1.2 `reaches` (Service Reach & Boundary-Parent Closure)
- **Spec:** `wiki/spec/language/effects.md#declarations`, `#boundary-services-with-parameters`, `#normalization-and-composition`; `wiki/spec/terminal-psi/boundary_calls.md#call-and-requirement-identity`.
- Only `boundary trait` declarations (`DECL_BOUNDARY`) are service identities. Ordinary traits are not service identities.
- **Explicit contribution only:** Calling `R::op(...)` contributes what `R::op`'s `reaches` clause declares (with transitive boundary-parent closure), **not** `R` implicitly.
- **Normalization:** Idempotent union (`R + R = R`, `R + none = R`) plus transitive boundary-parent closure (`parents(R) ⊆ normalize(R)`).
- **Ceiling check:** An authored `reaches` clause is an upper bound (`derived ⊆ ceiling`); `reaches none` rejects any non-empty reach. When omitted on a checked body, `published_reaches = derived_reaches`; when authored, `published_reaches = normalized(authored_ceiling)` (never silently narrowed by a smaller body).

### 1.3 `crashes` (Closed Causes & Abandonment Semantics)
- **Spec:** `wiki/spec/language/effects.md#guarded-crashes`, `#recovery-and-execution-domains`; `wiki/spec/terminal-psi/calls_and_outcomes.md#crash`; `wiki/spec/terminal-psi/boundary_calls.md#boundary-crash-contracts`.
- Closed cause set: `Trap` and `Abort`, or `crashes none` (promises neither).
- Crash sites: explicit `crash(Trap)` / `crash(Abort)`, trapping operations (when not statically disproved), and callee crash propagation.
- **Subsumption:** Every reachable crash site's cause must be covered by the caller's `crashes` ceiling (after substituting callee actuals and discarding routes disproved by caller path facts).
- **Crash vs. linear cleanup / restoration windows:** Per `effects.md#recovery-and-execution-domains` and `calls_and_outcomes.md#crash`, a crash is an explicit **no-successor domain-ending abandonment**, not a normal return or missing cleanup list. In-domain `place_linear_mask` and `place_rest_mask` obligations are abandoned on the crash edge and **do not** merge into continuing/returning CFG branches. However, **automatic cleanup machines** (`process_exit.md#graceful-completion-and-cleanup`) must return normally and forbid both crashes and `ProcessExit` (`CHK_CRASH_LINEAR_LEAK`).

### 1.4 `suspends`, `blocks`, and `invokes`
- **Spec:** `wiki/spec/language/effects.md#call-site-acknowledgements`, `#direct-synchronous-invocation`; `wiki/spec/terminal-psi/calls_and_outcomes.md#suspension`.
- **`suspends` & `blocks`:** Independent booleans. Calling a callee whose published contract permits `suspends` requires both (a) caller permits `suspends` (`CHK_EFFECT_SUSPENDS`) and (b) call site carries `suspend` (`CHK_ACK_MISSING`). Same for `blocks` / `block` (`CHK_EFFECT_BLOCKS` / `CHK_ACK_MISSING`).
  - Combined call-site order is strictly `suspend block call(...)`; `block suspend` or duplicate markers reject (`CHK_ACK_MISSING`). Redundant acknowledgements are permitted.
  - A `suspend`-marked call may appear **only** as a complete statement, simple `let` RHS, transition subject, or terminal expression — never nested inside an argument, operator, aggregate, or condition (`CHK_ACK_MISSING`).
- **`invokes`:** Bounds synchronous entry into a callback parameter/binder or `EnvironmentToProgram` slot before returning. Calls to `ProgramToProvider` boundary slots do **not** add the slot itself to `invokes`, but **do** propagate the callee's published `invokes` row. The realized synchronous call graph across component boundaries must be acyclic.

### 1.5 `ProcessExit`
- **Spec:** `wiki/spec/language/process_exit.md#canonical-boundary-and-authority`, `#progress-and-conditional-calls`, `#abandonment-and-survivors`, `#verification-and-implementation-boundary`; `wiki/spec/terminal-psi/calls_and_outcomes.md#external-process-exit`.
- Canonical core boundary trait:
  ```omega
  public boundary trait ProcessExit {
      machine exit_process(return_code: i32) -> Never
      reaches ProcessExit
      crashes none
      terminates;
  }
  ```
- Non-crashing external terminal transfer: requires `reaches ProcessExit` in caller's ceiling (or propagates into inferred reach), produces `TY_NEVER` with no normal successor and no `ensures` discharge on the exit branch, and abandons in-domain linear/restoration obligations on the exit branch without polluting returning branches of conditional helpers. Forbidden inside automatic cleanup (`CHK_CRASH_LINEAR_LEAK`).

---

## 2. Data Structures (SoA, Fixed-Capacity, M4–M7-Aligned)

### 2.1 `arena/program.omg` Additions
- **Bit constants (all powers of 2, `u8`/`u64`):**
  ```omega
  // Crash cause bitmask (u8):
  public const CRASH_NONE: u8  = 0;
  public const CRASH_TRAP: u8  = 1; // bit 0
  public const CRASH_ABORT: u8 = 2; // bit 1

  // Operational effect & presence flags (u8):
  public const EFF_SUSPENDS: u8     = 1;   // May park activation
  public const EFF_BLOCKS: u8       = 2;   // May block worker
  public const EFF_HAS_REACHES: u8  = 4;   // Explicit `reaches` clause written
  public const EFF_HAS_CRASHES: u8  = 8;   // Explicit `crashes` clause written
  public const EFF_HAS_INVOKES: u8  = 16;  // Explicit `invokes` clause written
  public const EFF_HAS_SUSPENDS: u8 = 32;  // Explicit `suspends` / `suspends false`
  public const EFF_HAS_BLOCKS: u8   = 64;  // Explicit `blocks` / `blocks false`
  public const EFF_IS_CLEANUP: u8   = 128; // Automatic cleanup body (forbids crash/exit/suspend/block)

  // Pre-seeded canonical boundary bit (1-based bit index 1 => mask 1u64 << 0):
  public const BOUNDARY_BIT_PROCESS_EXIT: u8 = 1;
  public const REACH_BIT_PROCESS_EXIT: u64   = 1; // 1u64 << (1 - 1)
  public const MAX_BOUNDARY_BITS: u8         = 63;
  ```
- **Flat SoA `EffectTable` in `ProgramArena`** (indexed by `DeclId` `1..=511`; sentinel `0` is all-zero ZII; keeps `Decl` compact and avoids inflating `ProgramArena.decls[]` copy cost):
  ```omega
  public data EffectTable {
      // Boundary service identity (for DECL_BOUNDARY):
      boundary_bit: [u8; 512];         // 0 = not boundary; 1 = ProcessExit; 2..=63 = user/core boundary
      boundary_parent_mask: [u64; 512];// Bitmask of self + transitive DECL_BOUNDARY parents
      next_boundary_bit: u8;           // Starts at 2 (slot 1 reserved for ProcessExit)

      // Authored ceilings (immutable once Pass 1 finishes):
      decl_reaches: [u64; 512];        // Normalized authored `reaches` mask (parent-closed)
      decl_crashes: [u8; 512];         // Authored `crashes` mask (CRASH_TRAP | CRASH_ABORT)
      decl_invokes: [u64; 512];        // Authored `invokes` mask
      decl_op_flags: [u8; 512];        // EFF_* bits

      // Derived summaries (computed in Pass 3 / fixed-point for inferred bodies):
      derived_reaches: [u64; 512];
      derived_crashes: [u8; 512];
      derived_invokes: [u64; 512];
      derived_op_flags: [u8; 512];
  }
  ```
  *(Note: If a project has >63 distinct `DECL_BOUNDARY` services, Pass 1 fails closed rather than aliasing bits.)*

### 2.2 `arena/flat_ir.omg` Additions
- **New opcodes** (continuing after M5's `OP_DEREF_MOVE_FIELD = 51`):
  ```omega
  public const OP_CRASH: u8        = 52; // arg0 = CRASH_TRAP (1) | CRASH_ABORT (2), arg1 = guard ValId (0 if unconditional)
  public const OP_PROCESS_EXIT: u8 = 53; // arg0 = exit_code ValId (TY_I32)
  ```
- **New `Inst.flags` bits** (continuing after M3's `INST_ERASED = 1`):
  ```omega
  public const INST_ACK_SUSPEND: u8 = 2; // Call site written with `suspend`
  public const INST_ACK_BLOCK: u8   = 4; // Call site written with `block`
  ```
- **New `Block` terminators** (continuing after M3's `TERM_UNREACHABLE = 3`):
  ```omega
  public const TERM_CRASH: u8        = 4;
  public const TERM_PROCESS_EXIT: u8 = 5;
  ```

### 2.3 New Diagnostic Codes (`pass3_check/check.omg`, continuing after M7's `CHK_BOUNDARY_DIRECT_CALL = 40`)
```omega
public const CHK_EFFECT_REACHES: u8      = 41; // Callee/exit reach exceeds caller ceiling
public const CHK_EFFECT_CRASHES: u8      = 42; // Crash site/callee cause exceeds caller ceiling
public const CHK_EFFECT_SUSPENDS: u8     = 43; // Callee suspends but caller forbids suspension
public const CHK_EFFECT_BLOCKS: u8       = 44; // Callee blocks but caller forbids blocking
public const CHK_EFFECT_INVOKES: u8      = 45; // Callee/callback entry exceeds caller `invokes` ceiling
public const CHK_ACK_MISSING: u8         = 46; // Missing/misordered/illegally nested `suspend`/`block` marker
public const CHK_CRASH_LINEAR_LEAK: u8   = 47; // Crash/ProcessExit inside cleanup or forbidden abandonment context
public const CHK_EFFECT_TRAIT_REFINE: u8 = 48; // `satisfies` impl effects exceed trait requirement ceiling
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- Reuse existing `TOK_REACHES (20)`, `TOK_CRASHES (21)`, `TOK_BOUNDARY (29)`.
- Add 6 keyword tokens in the free `31..=39` range (before `TOK_LBRACE = 40`):
  ```omega
  public const TOK_SUSPENDS: u16 = 31; // `suspends` (clause)
  public const TOK_BLOCKS: u16   = 32; // `blocks`   (clause)
  public const TOK_INVOKES: u16  = 33; // `invokes`  (clause)
  public const TOK_SUSPEND: u16  = 34; // `suspend`  (call-site ack)
  public const TOK_BLOCK: u16    = 35; // `block`    (call-site ack)
  public const TOK_CRASH: u16    = 36; // `crash`    (explicit crash op)
  ```
- Keep `none`, `Trap`, `Abort`, `ProcessExit`, and `exit_process` as contextual `TOK_IDENT`s matched via `span_eq`.

### 3.2 `pass1_index/index.omg`
1. **Boundary bit assignment (`scan_trait(is_boundary == 1)`):**
   - If the trait is canonical `ProcessExit`, set `effects.boundary_bit[decl_id] = BOUNDARY_BIT_PROCESS_EXIT (1)` and `boundary_parent_mask[decl_id] = 1`.
   - Otherwise allocate `bit = effects.next_boundary_bit` (fail closed if `bit > 63`), increment `next_boundary_bit`, and set `boundary_bit[decl_id] = bit`, `boundary_parent_mask[decl_id] = 1u64 << (bit - 1)`.
2. **Clause scanning (`scan_machine_clauses` shared by `scan_machine` and `scan_trait`):**
   - Loop over header clauses until `{` or `;` (no semicolons between clauses):
     - `TOK_REACHES`: set `EFF_HAS_REACHES`. Accept `none` (`0`) or `+`-separated `DECL_BOUNDARY` names (reject empty or non-boundary names). Record raw span or resolve post-scan.
     - `TOK_CRASHES`: set `EFF_HAS_CRASHES`. Accept `none` (`0`) or `Trap` (`CRASH_TRAP`) / `Abort` (`CRASH_ABORT`) with optional route guard span.
     - `TOK_SUSPENDS`: set `EFF_HAS_SUSPENDS`; if followed by `TOK_FALSE`, leave `EFF_SUSPENDS` clear, else set `EFF_SUSPENDS`.
     - `TOK_BLOCKS`: set `EFF_HAS_BLOCKS`; if followed by `TOK_FALSE`, leave `EFF_BLOCKS` clear, else set `EFF_BLOCKS`.
     - `TOK_INVOKES`: set `EFF_HAS_INVOKES`; parse `+`-separated parameter/entry names and set their bits in `decl_invokes[decl_id]`.
3. **Post-scan resolution & parent closure (2-state fixed-point loop, max depth 8):**
   - Close `boundary_parent_mask[child] |= boundary_parent_mask[parent]` for every `TraitParent` where both are `DECL_BOUNDARY`.
   - Resolve every `reaches` list into `decl_reaches[d] |= boundary_parent_mask[service_decl]`.
   - Enforce M7's closed-contract check on `DECL_BOUNDARY` ops: require `(decl_op_flags & (EFF_HAS_REACHES | EFF_HAS_CRASHES)) == (EFF_HAS_REACHES | EFF_HAS_CRASHES)` (`CHK_BOUNDARY_OPEN_CONTRACT`).
4. **Conformance effect refinement (in M7's `check_op_conformance`):**
   - Compare `impl_decl` published effects against `req_decl` ceilings (when closed):
     - If `req` has `EFF_HAS_REACHES`: `(impl_reaches & ~req_reaches) == 0`
     - If `req` has `EFF_HAS_CRASHES`: `(impl_crashes & ~req_crashes) == 0`
     - `(impl_op_flags & (EFF_SUSPENDS | EFF_BLOCKS)) & ~(req_op_flags & (EFF_SUSPENDS | EFF_BLOCKS)) == 0`
     - `(impl_invokes & ~req_invokes) == 0`
   - Any violation rejects with `CHK_EFFECT_TRAIT_REFINE`.

### 3.3 `pass2_lower/lower.omg`
1. **Call-site acknowledgements (`lower_stmt` / `lower_expr`):**
   - Recognize optional `TOK_SUSPEND` then optional `TOK_BLOCK` prefix before a call expression:
     - Reject `block suspend` or duplicate `suspend suspend` / `block block` (`CHK_ACK_MISSING`).
     - Thread `allow_suspend_pos: u8` (`1` only in statement, simple `let` RHS, transition subject, or terminal expr; `0` inside call arguments, binary/unary operands, aggregate fields, and branch conditions). Reject `TOK_SUSPEND` when `allow_suspend_pos == 0` (`CHK_ACK_MISSING`).
     - Stamp `INST_ACK_SUSPEND` / `INST_ACK_BLOCK` onto the lowered `OP_CALL` / `OP_TAIL_CALL`.
2. **Explicit `crash(...)`:**
   - Parse `TOK_CRASH` (`crash(Trap)` / `crash(Abort)`), emit `OP_CRASH` (`arg0 = cause`, `arg1 = 0`), set `blocks[cur_blk].term_inst`, close `ir.cur_blk = 0` (subsequent statements in the same block are dead/unreachable, matching M3's `Never` handling).
3. **`ProcessExit::exit_process(code)`:**
   - When `lower_call` resolves canonical `ProcessExit::exit_process`, evaluate the single `TY_I32` argument `code_val`, emit `OP_PROCESS_EXIT { arg0: code_val }`, close `ir.cur_blk = 0`, and return `TY_NEVER` (no return value or normal continuation).
4. **Direct callback invocations:**
   - When lowering a call through a callback param / static `const Callback` binder, record its bit index in `inst.imm` (or `call_args`) so Pass 3 attributes the synchronous `invokes` demand cleanly.

### 3.4 `pass3_check/check.omg`
1. **Effective caller ceiling setup (entry of `check_flat_ir`):**
   - Read `prog.effects` for `d = ir.decl_id`, `is_pub = (prog.decls[d].flags & FLAG_PUBLIC) != 0`:
     - `ceil_reaches`: `decl_reaches[d]` if `EFF_HAS_REACHES`, else infer (`infer_reaches = 1`).
     - `ceil_crashes`: `decl_crashes[d]` if `EFF_HAS_CRASHES`, else `0` if `is_pub`, else infer (`infer_crashes = 1`).
     - `ceil_suspends`: `1` if `EFF_SUSPENDS`, else `0` if (`is_pub || EFF_HAS_SUSPENDS`), else infer.
     - `ceil_blocks`: `1` if `EFF_BLOCKS`, else `0` if (`is_pub || EFF_HAS_BLOCKS`), else infer.
     - `ceil_invokes`: `decl_invokes[d]` if `EFF_HAS_INVOKES`, else infer.
   - *(Multi-machine order: check callees before callers or run a bounded 2-state fixed-point over `derived_*` masks for private helper cycles; fail closed if an unannotated cycle cannot stabilize.)*
2. **At every reachable `OP_CALL` / `OP_TAIL_CALL` (`blk_dead == 0`):**
   - Select `eff_d = (inst.contract_decl != 0) ? inst.contract_decl : inst.arg0` (boundary calls use requirement's published ceiling, never provider's body).
   - Fetch callee's published masks `(c_reach, c_crash, c_flags, c_inv)` (authored if explicit, else `derived_*`).
   - **O(1) bitwise subset checks:**
     - **Reaches:** if `infer_reaches == 0`: require `(c_reach & ~ceil_reaches) == 0` else `CHK_EFFECT_REACHES`; always `derived_reaches |= c_reach`.
     - **Crashes:** if `infer_crashes == 0`: require `(c_crash & ~ceil_crashes) == 0` else `CHK_EFFECT_CRASHES`; always `derived_crashes |= c_crash`.
     - **Suspends:** if `(c_flags & EFF_SUSPENDS) != 0`: require `(inst.flags & INST_ACK_SUSPEND) != 0` (`CHK_ACK_MISSING`), and if not inferring require `ceil_suspends == 1` (`CHK_EFFECT_SUSPENDS`).
     - **Blocks:** if `(c_flags & EFF_BLOCKS) != 0`: require `(inst.flags & INST_ACK_BLOCK) != 0` (`CHK_ACK_MISSING`), and if not inferring require `ceil_blocks == 1` (`CHK_EFFECT_BLOCKS`).
     - **Invokes:** let `step_inv = c_inv | direct_callback_bit`; if not inferring require `(step_inv & ~ceil_invokes) == 0` (`CHK_EFFECT_INVOKES`); always `derived_invokes |= step_inv`.
3. **At every reachable `OP_CRASH` (`blk_dead == 0`):**
   - If `(decl_op_flags[d] & EFF_IS_CLEANUP) != 0` -> `CHK_CRASH_LINEAR_LEAK`.
   - Let `cause_bit = inst.arg0 as u8`. If `infer_crashes == 0` and `(cause_bit & ~ceil_crashes) != 0` -> `CHK_EFFECT_CRASHES`.
   - Update `derived_crashes |= cause_bit`.
   - Set `cs.blk_dead = 1` (do **not** check or merge `place_linear_mask` / `place_rest_mask` into successors).
4. **At every reachable `OP_PROCESS_EXIT` (`blk_dead == 0`):**
   - If `(decl_op_flags[d] & EFF_IS_CLEANUP) != 0` -> `CHK_CRASH_LINEAR_LEAK`.
   - Verify `ir.vals[inst.arg0].type_id == TY_I32`.
   - If `infer_reaches == 0` and `(REACH_BIT_PROCESS_EXIT & ~ceil_reaches) != 0` -> `CHK_EFFECT_REACHES`.
   - Update `derived_reaches |= REACH_BIT_PROCESS_EXIT`.
   - Set `cs.blk_dead = 1` (abandons in-domain linear/restoration frontier on this branch without polluting returning branches).

### 3.5 `pass4_emit/emit.omg` (+ `pe64.omg` / `elf64.omg`)
- **`OP_CRASH`:** Emit `0F 0B` (`ud2`, 2 bytes).
- **`OP_PROCESS_EXIT`:**
  - **Win64 (`ABI_WIN64`):**
    1. Load `i32` exit code into `ecx` (`mov ecx, dword ptr [rbp - off]` or `mov ecx, eax`).
    2. Align stack & allocate 32-byte Win64 shadow space (`and rsp, -16; sub rsp, 32`).
    3. Emit `FF 15 00 00 00 00` (`call qword ptr [rip + rel32]`) with a `FIXUP_IAT_EXIT_PROCESS` fixup patched by `pe64.omg` to its existing `KERNEL32.dll!ExitProcess` IAT slot (RVA `0x2038`).
    4. Emit defensive `0F 0B` (`ud2`) in case a faulty provider returns (`process_exit.md#verification-and-implementation-boundary`).
  - **Linux x86-64 (`ABI_SYSV64`):**
    1. Load `i32` exit code into `edi`.
    2. Emit `B8 E7 00 00 00` (`mov eax, 231` — `SYS_exit_group`, ending the whole process domain rather than a single thread).
    3. Emit `0F 05` (`syscall`).
    4. Emit defensive `0F 0B` (`ud2`).

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | `reaches` + boundary-parent closure | `boundary trait NetSend: Network {}` called from `machine f() reaches NetSend` and `machine g() reaches Network + NetSend` | `machine bad() reaches NetOnly` calling op with `reaches FileWrite` -> `CHK_EFFECT_REACHES` |
| **T2** | `reaches none` + explicit-only boundary reach | `machine pure_wrap() reaches none` calling `Reading::total()` whose req declares `reaches none` | `machine bad() reaches none` calling `Console::write_byte(65)` (`reaches StandardOutput`) -> `CHK_EFFECT_REACHES` |
| **T3** | `reaches` slot name ≠ op reach | `WallClock: ClockOps` (`now` declares `reaches TimeObservation`); caller writes `reaches TimeObservation` | Caller writes `reaches WallClock` (omitting `TimeObservation`) -> `CHK_EFFECT_REACHES` |
| **T4** | `crashes` + public default `crashes none` | `public machine may_trap() crashes Trap { crash(Trap); }` and private helper inferring `Trap` | `public machine bad() { crash(Trap); }` (omitted `crashes` = `crashes none`) -> `CHK_EFFECT_CRASHES` |
| **T5** | `suspends` + `suspend` call-site ack & position | `machine f() suspends { let x: u64 = suspend park_op(); x }` | Calling `park_op()` without `suspend`, or nesting `1 + suspend park_op()` -> `CHK_ACK_MISSING`; calling from non-`suspends` public caller -> `CHK_EFFECT_SUSPENDS` |
| **T6** | `blocks` + `suspend block` order | `machine f() suspends blocks { suspend block wait_op(); }` | Reversed `block suspend wait_op()` -> `CHK_ACK_MISSING`; calling `block wait_op()` from non-`blocks` public caller -> `CHK_EFFECT_BLOCKS` |
| **T7** | `invokes` propagation | `machine run<const Cb: Handler::on_tick>() invokes Cb { Cb(); }` called from caller declaring `invokes Cb` | Caller with `invokes none` (or omitted on boundary req) calling `run` -> `CHK_EFFECT_INVOKES` |
| **T8** | `ProcessExit` + conditional linear abandonment | `machine helper(t: Tok, bail: bool) -> u64 reaches ProcessExit crashes none`: exits with `ProcessExit::exit_process(7)` on `bail == true` (abandoning `t`), consumes `t` and returns on `false`; native exits `7` | Same machine declaring `reaches none` -> `CHK_EFFECT_REACHES`; calling `ProcessExit::exit_process(1)` inside cleanup -> `CHK_CRASH_LINEAR_LEAK` |
| **T9** | `satisfies` effect refinement | Impl with `reaches none crashes none` satisfying trait op declaring `reaches StandardOutput crashes Trap` | Impl with `reaches StandardOutput` or `blocks` satisfying trait op declaring `reaches none` (non-blocking) -> `CHK_EFFECT_TRAIT_REFINE` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **$O(1)$ bitwise subset checks:** Every call-site and conformance check is pure bitwise arithmetic (`(callee_mask & ~caller_mask) == 0`) — zero loops, zero string compares, zero allocations inside Pass 3's inner instruction loop.
2. **Flat 1D SoA `EffectTable`:** All per-decl masks live in flat 1D `[u64; 512]` / `[u8; 512]` arrays with sentinel slot `0` and zero nested arrays, avoiding any layout bloat on `Decl` or `CheckState`.
3. **Strict 2-state loops + explicit bounds:** Boundary-parent closure and private-helper effect inference use strict 2-state tail-recursive loops (`walk` <-> `step`) with explicit guards (`decl_id < 512`, `parent_id < 128`, `bit <= 63`, `depth < 8`) so `source-rust` discharges all indexing proofs in $O(1)$.
4. **Pass by reference:** Always pass `@ProgramArena` / `@mutable ProgramArena` (and `@EffectTable`) by reference; never copy `EffectTable` by value.
5. **Zero CFG blowup:** `OP_CRASH` and `OP_PROCESS_EXIT` reuse M3's `blk_dead = 1` termination path with zero extra CFG edges, zero synthetic unwind blocks, and zero join-state array growth.
