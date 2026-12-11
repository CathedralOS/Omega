# MARK III Milestone 8 Blueprint: Effects (`reaches`, `crashes`, `suspends`, `blocks`, `invokes`, `ProcessExit`)

**Builds on:** M3 (`08_m3_sums_patterns_contracts.md` — `TY_NEVER`, `blk_dead`, `INST_ERASED`), M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, Win64/SysV64 ABIs), M5 (`10_m5_ownership_loans_lifetimes.md` — `place_linear_mask`, `place_rest_mask`), M7 (`12_m7_traits_satisfies_boundaries.md` — `DECL_BOUNDARY`, `TraitParent`, `ProviderTable`, `contract_decl`).  
**Governing Spec:** `wiki/spec/language/effects.md`, `wiki/spec/language/process_exit.md`, `wiki/spec/terminal-psi/calls_and_outcomes.md`, `wiki/spec/terminal-psi/boundary_calls.md`.

---

## 1. Spec Rules Summary

### 1.1 Clause Defaults: Ordinary `machine`s vs. `boundary trait` Requirements
- **Spec:** `wiki/spec/language/effects.md#declarations`, `#open-callable-contracts`, `#static-binder-contract-dependencies`.
- **Header syntax:** Clauses omit internal semicolons. Bodyless declarations end with `;` (`machine op() reaches A + B crashes none suspends blocks;`); checked bodies follow directly with `{ ... }`. Empty clauses (`reaches` with no service or `none`) fail to parse.
- **Defaults by context (fail closed):**

| Context | Omitted `reaches` | Omitted `crashes` | Omitted `suspends` / `blocks` | Omitted `invokes` |
| --- | --- | --- | --- | --- |
| **Private checked body** | Infer from calls | Infer from sites/calls | Infer from calls | Infer from calls |
| **Public checked body** | Infer from calls (`optional-reach-ceilings`) | **`crashes none`** | **Never** (`false`) | Infer from calls |
| **Bodyless ordinary `trait` op** | Open (defer to impl) | Open (defer to impl) | Never (`false`) | No sync entry |
| **`boundary trait` op / runtime callable** | **Reject** (`CHK_BOUNDARY_OPEN_CONTRACT`) | **Reject** (`CHK_BOUNDARY_OPEN_CONTRACT`) | Never (`false`) | No sync entry |

### 1.2 `reaches` (Service Reach & Boundary-Parent Closure)
- **Spec:** `wiki/spec/language/effects.md#declarations`, `#boundary-services-with-parameters`, `#normalization-and-composition`; `wiki/spec/terminal-psi/boundary_calls.md#call-and-requirement-identity`.
- Only `boundary trait` declarations (`DECL_BOUNDARY`) name services; ordinary traits do not.
- **Explicit contribution only:** Calling `R::op(...)` adds the services in `R::op`'s `reaches` clause (and their boundary parents), **not** `R` itself.
- **Normalization:** Service sets union idempotently (`R + R = R`, `R + none = R`) and include all transitive boundary parents (`parents(R) ⊆ normalize(R)`).
- **Ceiling check:** A written `reaches` clause caps derived reach (`derived ⊆ ceiling`), so `reaches none` rejects any service reach. Omitting `reaches` on a checked body publishes `published_reaches = derived_reaches`; writing one publishes `published_reaches = normalized(authored_ceiling)` without narrowing it to a smaller body.

### 1.3 `crashes` (Closed Causes & Abandonment Semantics)
- **Spec:** `wiki/spec/language/effects.md#guarded-crashes`, `#recovery-and-execution-domains`; `wiki/spec/terminal-psi/calls_and_outcomes.md#crash`; `wiki/spec/terminal-psi/boundary_calls.md#boundary-crash-contracts`.
- Crash causes are closed: `Trap`, `Abort`, or `crashes none` (neither).
- Crashes come from explicit `crash(Trap)` / `crash(Abort)`, trapping ops not statically ruled out, and callees that may crash.
- **Coverage:** The caller's `crashes` ceiling must cover every reachable crash site after substituting arguments and dropping routes disproved by caller path facts.
- **Crashes and cleanup:** Per `effects.md#recovery-and-execution-domains` and `calls_and_outcomes.md#crash`, a crash ends the domain with no successor rather than returning. On crash edges, the checker drops pending `place_linear_mask` and `place_rest_mask` entries and **does not** merge them into returning branches. **Automatic cleanup machines** (`process_exit.md#graceful-completion-and-cleanup`) must return normally and forbid crashes and `ProcessExit` (`CHK_CRASH_LINEAR_LEAK`).

### 1.4 `suspends`, `blocks`, and `invokes`
- **Spec:** `wiki/spec/language/effects.md#call-site-acknowledgements`, `#direct-synchronous-invocation`; `wiki/spec/terminal-psi/calls_and_outcomes.md#suspension`.
- **`suspends` & `blocks`:** Independent booleans. Calling a callee that permits `suspends` requires caller `suspends` (`CHK_EFFECT_SUSPENDS`) and call-site `suspend` (`CHK_ACK_MISSING`). The same holds for `blocks` / `block` (`CHK_EFFECT_BLOCKS`, `CHK_ACK_MISSING`).
  - Combined markers must appear in order: `suspend block call(...)`. `block suspend` or duplicates fail (`CHK_ACK_MISSING`); redundant markers are allowed.
  - A `suspend`-marked call may appear **only** as a standalone statement, simple `let` RHS, transition subject, or final expression — never nested in arguments, operators, aggregates, or conditions (`CHK_ACK_MISSING`).
- **`invokes`:** Lists callback parameters, binders, or `EnvironmentToProgram` slots a machine may call synchronously before returning. Calling a `ProgramToProvider` boundary slot does **not** add that slot to `invokes`, though it **does** propagate the callee's published `invokes` set. The synchronous call graph across component boundaries must be acyclic.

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
- `ProcessExit::exit_process` ends the process without crashing. Callers must allow `reaches ProcessExit` (or propagate it into inferred reach). The call returns `TY_NEVER` with no normal successor, skips `ensures` on the exit branch, and drops pending linear and restoration entries on that branch without affecting returning branches. Automatic cleanup forbids it (`CHK_CRASH_LINEAR_LEAK`).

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
- **Flat `EffectTable` in `ProgramArena`:** Parallel arrays indexed by `DeclId` `1..=511` (slot `0` is zero-initialized), keeping `Decl` small and avoiding copy cost on `ProgramArena.decls[]`:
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
  If a project defines more than 63 `DECL_BOUNDARY` services, Pass 1 fails closed instead of aliasing bits.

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
- Reuse `TOK_REACHES (20)`, `TOK_CRASHES (21)`, `TOK_BOUNDARY (29)`.
- Add 6 keyword tokens in `31..=39` (before `TOK_LBRACE = 40`):
  ```omega
  public const TOK_SUSPENDS: u16 = 31; // `suspends` (clause)
  public const TOK_BLOCKS: u16   = 32; // `blocks`   (clause)
  public const TOK_INVOKES: u16  = 33; // `invokes`  (clause)
  public const TOK_SUSPEND: u16  = 34; // `suspend`  (call-site ack)
  public const TOK_BLOCK: u16    = 35; // `block`    (call-site ack)
  public const TOK_CRASH: u16    = 36; // `crash`    (explicit crash op)
  ```
- Match `none`, `Trap`, `Abort`, `ProcessExit`, and `exit_process` as contextual `TOK_IDENT`s via `span_eq`.

### 3.2 `pass1_index/index.omg`
1. **Boundary bit assignment (`scan_trait(is_boundary == 1)`):**
   - For `ProcessExit`, set `effects.boundary_bit[decl_id] = BOUNDARY_BIT_PROCESS_EXIT (1)` and `boundary_parent_mask[decl_id] = 1`.
   - Otherwise allocate `bit = effects.next_boundary_bit` (fail closed if `bit > 63`), increment `next_boundary_bit`, and set `boundary_bit[decl_id] = bit` and `boundary_parent_mask[decl_id] = 1u64 << (bit - 1)`.
2. **Clause scanning (`scan_machine_clauses` shared by `scan_machine` and `scan_trait`):**
   - Scan header clauses until `{` or `;` (no internal semicolons):
     - `TOK_REACHES`: set `EFF_HAS_REACHES`; accept `none` (`0`) or `+`-separated `DECL_BOUNDARY` names (reject empty or non-boundary names); record spans or resolve post-scan.
     - `TOK_CRASHES`: set `EFF_HAS_CRASHES`; accept `none` (`0`), `Trap` (`CRASH_TRAP`), or `Abort` (`CRASH_ABORT`) with optional guard span.
     - `TOK_SUSPENDS`: set `EFF_HAS_SUSPENDS`; clear `EFF_SUSPENDS` if `TOK_FALSE` follows, else set it.
     - `TOK_BLOCKS`: set `EFF_HAS_BLOCKS`; clear `EFF_BLOCKS` if `TOK_FALSE` follows, else set it.
     - `TOK_INVOKES`: set `EFF_HAS_INVOKES`; parse `+`-separated parameter/entry names into `decl_invokes[decl_id]`.
3. **Post-scan resolution & parent closure (2-state fixed-point loop, max depth 8):**
   - Propagate `boundary_parent_mask[child] |= boundary_parent_mask[parent]` for every `TraitParent` between two `DECL_BOUNDARY` decls.
   - Resolve each `reaches` item into `decl_reaches[d] |= boundary_parent_mask[service_decl]`.
   - Enforce M7's closed contract on `DECL_BOUNDARY` ops: require `(decl_op_flags & (EFF_HAS_REACHES | EFF_HAS_CRASHES)) == (EFF_HAS_REACHES | EFF_HAS_CRASHES)` (`CHK_BOUNDARY_OPEN_CONTRACT`).
4. **Trait conformance checks (M7 `check_op_conformance`):**
   - Check `impl_decl` published effects against `req_decl` closed ceilings (reject violations with `CHK_EFFECT_TRAIT_REFINE`):
     - If `req` has `EFF_HAS_REACHES`: `(impl_reaches & ~req_reaches) == 0`
     - If `req` has `EFF_HAS_CRASHES`: `(impl_crashes & ~req_crashes) == 0`
     - `(impl_op_flags & (EFF_SUSPENDS | EFF_BLOCKS)) & ~(req_op_flags & (EFF_SUSPENDS | EFF_BLOCKS)) == 0`
     - `(impl_invokes & ~req_invokes) == 0`

### 3.3 `pass2_lower/lower.omg`
1. **Call-site markers (`lower_stmt` / `lower_expr`):**
   - Parse optional `TOK_SUSPEND` then optional `TOK_BLOCK` before a call:
     - Reject `block suspend` or duplicates (`suspend suspend`, `block block`) with `CHK_ACK_MISSING`.
     - Thread `allow_suspend_pos: u8` (`1` only in standalone statements, simple `let` RHS, transition subjects, or final expressions; `0` in arguments, operands, aggregates, and conditions); reject `TOK_SUSPEND` when `allow_suspend_pos == 0` (`CHK_ACK_MISSING`).
     - Stamp `INST_ACK_SUSPEND` / `INST_ACK_BLOCK` on lowered `OP_CALL` / `OP_TAIL_CALL`.
2. **Explicit `crash(...)`:**
   - Parse `TOK_CRASH` (`crash(Trap)` / `crash(Abort)`), emit `OP_CRASH` (`arg0 = cause`, `arg1 = 0`), set `blocks[cur_blk].term_inst`, and set `ir.cur_blk = 0` so trailing statements are dead (matching M3's `Never`).
3. **`ProcessExit::exit_process(code)`:**
   - When `lower_call` resolves `ProcessExit::exit_process`, evaluate `TY_I32` argument `code_val`, emit `OP_PROCESS_EXIT { arg0: code_val }`, close `ir.cur_blk = 0`, and return `TY_NEVER`.
4. **Direct callback calls:**
   - For calls through a callback param or static `const Callback` binder, store its bit index in `inst.imm` (or `call_args`) so Pass 3 checks `invokes`.

### 3.4 `pass3_check/check.omg`
1. **Caller ceilings (entry of `check_flat_ir`):**
   - Read `prog.effects` for `d = ir.decl_id`, `is_pub = (prog.decls[d].flags & FLAG_PUBLIC) != 0`:
     - `ceil_reaches`: `decl_reaches[d]` if `EFF_HAS_REACHES`, else infer (`infer_reaches = 1`).
     - `ceil_crashes`: `decl_crashes[d]` if `EFF_HAS_CRASHES`, else `0` if `is_pub`, else infer (`infer_crashes = 1`).
     - `ceil_suspends`: `1` if `EFF_SUSPENDS`, else `0` if (`is_pub || EFF_HAS_SUSPENDS`), else infer.
     - `ceil_blocks`: `1` if `EFF_BLOCKS`, else `0` if (`is_pub || EFF_HAS_BLOCKS`), else infer.
     - `ceil_invokes`: `decl_invokes[d]` if `EFF_HAS_INVOKES`, else infer.
   - Check callees before callers, or run a bounded 2-state fixed-point loop over `derived_*` masks for private helper cycles; fail closed if unannotated cycles do not stabilize.
2. **Reachable `OP_CALL` / `OP_TAIL_CALL` (`blk_dead == 0`):**
   - Pick `eff_d = (inst.contract_decl != 0) ? inst.contract_decl : inst.arg0` so boundary calls read the requirement's ceiling, never the provider's body.
   - Read callee published masks `(c_reach, c_crash, c_flags, c_inv)` (written if explicit, else `derived_*`).
   - **O(1) bitwise subset checks:**
     - **Reaches:** if `infer_reaches == 0`, require `(c_reach & ~ceil_reaches) == 0` (`CHK_EFFECT_REACHES`); update `derived_reaches |= c_reach`.
     - **Crashes:** if `infer_crashes == 0`, require `(c_crash & ~ceil_crashes) == 0` (`CHK_EFFECT_CRASHES`); update `derived_crashes |= c_crash`.
     - **Suspends:** if `(c_flags & EFF_SUSPENDS) != 0`, require `(inst.flags & INST_ACK_SUSPEND) != 0` (`CHK_ACK_MISSING`) and, unless inferring, `ceil_suspends == 1` (`CHK_EFFECT_SUSPENDS`).
     - **Blocks:** if `(c_flags & EFF_BLOCKS) != 0`, require `(inst.flags & INST_ACK_BLOCK) != 0` (`CHK_ACK_MISSING`) and, unless inferring, `ceil_blocks == 1` (`CHK_EFFECT_BLOCKS`).
     - **Invokes:** let `step_inv = c_inv | direct_callback_bit`; unless inferring, require `(step_inv & ~ceil_invokes) == 0` (`CHK_EFFECT_INVOKES`); update `derived_invokes |= step_inv`.
3. **Reachable `OP_CRASH` (`blk_dead == 0`):**
   - Reject (`CHK_CRASH_LINEAR_LEAK`) if `(decl_op_flags[d] & EFF_IS_CLEANUP) != 0`.
   - Let `cause_bit = inst.arg0 as u8`. If `infer_crashes == 0` and `(cause_bit & ~ceil_crashes) != 0`, reject (`CHK_EFFECT_CRASHES`).
   - Update `derived_crashes |= cause_bit`.
   - Set `cs.blk_dead = 1` (do **not** check or merge `place_linear_mask` / `place_rest_mask` into successors).
4. **Reachable `OP_PROCESS_EXIT` (`blk_dead == 0`):**
   - Reject (`CHK_CRASH_LINEAR_LEAK`) if `(decl_op_flags[d] & EFF_IS_CLEANUP) != 0`.
   - Check `ir.vals[inst.arg0].type_id == TY_I32`.
   - If `infer_reaches == 0` and `(REACH_BIT_PROCESS_EXIT & ~ceil_reaches) != 0`, reject (`CHK_EFFECT_REACHES`).
   - Update `derived_reaches |= REACH_BIT_PROCESS_EXIT`.
   - Set `cs.blk_dead = 1` so pending linear and restoration entries on this branch stay isolated from returning branches.

### 3.5 `pass4_emit/emit.omg` (+ `pe64.omg` / `elf64.omg`)
- **`OP_CRASH`:** Emit `0F 0B` (`ud2`, 2 bytes).
- **`OP_PROCESS_EXIT`:**
  - **Win64 (`ABI_WIN64`):**
    1. Load `i32` exit code into `ecx` (`mov ecx, dword ptr [rbp - off]` or `mov ecx, eax`).
    2. Align stack and reserve 32-byte Win64 shadow space (`and rsp, -16; sub rsp, 32`).
    3. Emit `FF 15 00 00 00 00` (`call qword ptr [rip + rel32]`) with `FIXUP_IAT_EXIT_PROCESS`, patched by `pe64.omg` to `KERNEL32.dll!ExitProcess` (RVA `0x2038`).
    4. Emit defensive `0F 0B` (`ud2`) in case a faulty provider returns (`process_exit.md#verification-and-implementation-boundary`).
  - **Linux x86-64 (`ABI_SYSV64`):**
    1. Load `i32` exit code into `edi`.
    2. Emit `B8 E7 00 00 00` (`mov eax, 231` — `SYS_exit_group`, ending the whole process).
    3. Emit `0F 05` (`syscall`).
    4. Emit defensive `0F 0B` (`ud2`).

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | `reaches` + boundary-parent closure | `boundary trait NetSend: Network {}` called from `machine send_packet() reaches NetSend` and `machine send_any() reaches Network + NetSend` | `machine invalid_sender() reaches NetOnly` calling operation with `reaches FileWrite` -> `CHK_EFFECT_REACHES` |
| **T2** | `reaches none` + explicit-only boundary reach | `machine pure_wrap() reaches none` calling `Reading::total()` whose requirement declares `reaches none` | `machine invalid_pure() reaches none` calling `Console::write_byte(65)` (`reaches StandardOutput`) -> `CHK_EFFECT_REACHES` |
| **T3** | `reaches` slot name ≠ operation reach | `WallClock: ClockOps` (`now` declares `reaches TimeObservation`); caller writes `reaches TimeObservation` | Caller writes `reaches WallClock` (omitting `TimeObservation`) -> `CHK_EFFECT_REACHES` |
| **T4** | `crashes` + public default `crashes none` | `public machine may_trap() crashes Trap { crash(Trap); }` and private helper inferring `Trap` | `public machine invalid_trap() { crash(Trap); }` (omitted `crashes` = `crashes none`) -> `CHK_EFFECT_CRASHES` |
| **T5** | `suspends` + `suspend` call-site marker & position | `machine wait_turn() suspends { let value: u64 = suspend park_operation(); value }` | Calling `park_operation()` without `suspend`, or nesting `1 + suspend park_operation()` -> `CHK_ACK_MISSING`; non-`suspends` public caller -> `CHK_EFFECT_SUSPENDS` |
| **T6** | `blocks` + `suspend block` order | `machine wait_io() suspends blocks { suspend block wait_operation(); }` | Reversed `block suspend wait_operation()` -> `CHK_ACK_MISSING`; non-`blocks` public caller calling `block wait_operation()` -> `CHK_EFFECT_BLOCKS` |
| **T7** | `invokes` propagation | `machine run<const Callback: Handler::on_tick>() invokes Callback { Callback(); }` called from caller declaring `invokes Callback` | Caller with `invokes none` (or omitted on boundary requirement) calling `run` -> `CHK_EFFECT_INVOKES` |
| **T8** | `ProcessExit` + conditional linear abandonment | `machine helper(token: Token, should_exit: bool) -> u64 reaches ProcessExit crashes none`: exits with `ProcessExit::exit_process(7)` on `should_exit == true` (dropping `token`), consumes `token` and returns on `false`; native exits `7` | Same machine with `reaches none` -> `CHK_EFFECT_REACHES`; calling `ProcessExit::exit_process(1)` in cleanup -> `CHK_CRASH_LINEAR_LEAK` |
| **T9** | `satisfies` effect refinement | Impl with `reaches none crashes none` satisfying trait op declaring `reaches StandardOutput crashes Trap` | Impl with `reaches StandardOutput` or `blocks` satisfying trait op declaring `reaches none` (non-blocking) -> `CHK_EFFECT_TRAIT_REFINE` |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **$O(1)$ bitwise subset checks:** Call-site and conformance checks use bitwise arithmetic (`(callee_mask & ~caller_mask) == 0`) with no loops, string compares, or allocations in Pass 3's loop.
2. **Flat 1D SoA `EffectTable`:** Per-decl masks sit in flat 1D `[u64; 512]` and `[u8; 512]` arrays with sentinel `0` and no nested arrays, keeping `Decl` and `CheckState` compact.
3. **Strict 2-state loops with explicit bounds:** Parent closure and private-helper inference use 2-state tail-recursive loops (`walk` <-> `step`) guarded by `decl_id < 512`, `parent_id < 128`, `bit <= 63`, and `depth < 8`, so `source-rust` proves bounds in $O(1)$.
4. **Pass by reference:** Always pass `@ProgramArena`, `@mutable ProgramArena`, and `@EffectTable` by reference; never copy `EffectTable` by value.
5. **Zero CFG blowup:** `OP_CRASH` and `OP_PROCESS_EXIT` reuse M3's `blk_dead = 1` path with no extra CFG edges, synthetic unwind blocks, or join-state arrays.
