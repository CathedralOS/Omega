# MARK III Milestone 10 Blueprint: Termination & Ranking (`terminates` / `terminates by`, Mutual SCC Ranking)

**Builds on:** M3 (`08_m3_sums_patterns_contracts.md` — `INST_ERASED`, `erased_mode`, `param_entry_val`, `blk_dead`, sign-magnitude intervals), M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_DECLS = 512`, `decl_buckets`), M7 (`12_m7_traits_satisfies_boundaries.md` — `check_op_conformance`, `contract_decl`), M8 (`13_m8_effects_and_process_exit.md` — `EffectTable`, `OP_CRASH`, `OP_PROCESS_EXIT`), M9 (`14_m9_domains_and_cleanup.md` — `TOK_DOMAIN = 37`, `OP_DOMAIN_ASSERT = 56`, `CHK_DOMAIN_CLEANUP_FAIL = 52`).  
**Governing Spec:** `wiki/spec/language/termination.md`, `wiki/spec/language/state_contracts.md`, `wiki/spec/language/machines.md`, `wiki/spec/language/process_exit.md`, `wiki/spec/terminal-psi/control_flow.md`.

> **Spec alignment note:** Like all machine header clauses (`state_contracts.md#machine-header-delimiters`), `terminates` and `terminates by ...` take **no** trailing semicolon before another clause or `{ ... }`; only bodyless declarations end with `;` (`machine finish() terminates;`).

---

## 1. Spec Rules Summary

### 1.1 Syntax, Published Guarantees, & Private Witnesses
- **Spec:** `wiki/spec/language/termination.md#published-guarantees-and-private-witnesses`, `#ranking`; `wiki/spec/language/state_contracts.md#machine-header-delimiters`; `wiki/spec/language/machines.md#substitution`.
- **Header forms (top-level `machine`, nested `machine`, or `trait` / `boundary trait` requirement):**
  ```omega
  terminates                                                    // Promise (valid on acyclic or bodyless req)
  terminates by remaining                                       // Short form (canonical descending view)
  terminates by (outer, inner)                                  // Lexicographic tuple measure (arity 2..=4)
  terminates by remaining -> |nat|::Nat::Descending             // Explicit descending view
  terminates by index -> |nat|::Nat::IncreasingTo(limit) in 0..=limit
  terminates by (cursor, limit) -> |nat|::Nat::BoundedDistance  // Normalized to saturating_sub(limit, cursor)
  terminates by items -> Slice::Length                          // Normalized to items.len
  ```
- **Omission and inference:**
  - Public machines, exports, and bodyless trait/boundary requirements omitting `terminates` publish **no** termination guarantee, even if acyclic.
  - Private acyclic bodies derive a local `Terminates` summary automatically for direct local calls.
  - Cyclic terminating bodies **must** write `terminates by` (`CHK_TERM_MISSING_MEASURE`); the checker never guesses a measure.
  - `satisfies` implementations inherit `terminates` from their trait requirement (`machines.md#substitution`) and must prove it (with a measure if cyclic).

### 1.2 Well-Foundedness & Strict Decrease Obligations
- **Spec:** `wiki/spec/language/termination.md#ranking`; `wiki/spec/terminal-psi/control_flow.md#safety-and-progress`.
- **Entry well-foundedness:** Every rank component `m_k` (`k ∈ 0..arity`) must be well-defined under entry `requires` (all Exact ops proved safe at entry, never via later body guards) and proved `m_k >= floor_k` (`0` by default, or `lower` from `in lower..=upper`), else `CHK_TERM_NONNEGATIVE`. Unsigned types (`u8..u64`) satisfy `m_k >= 0` automatically; signed types (`i8..i64`) require `lo >= 0`.
- **View normalization:**
  - `Descending` (default): `rank = subject`.
  - `IncreasingTo(limit)`: `rank = limit - subject`; recursive edges must keep `next_limit == current_limit`.
  - `BoundedDistance` on `(cursor, limit)`: `rank = saturating_sub(limit, cursor)` (`0` when `cursor >= limit`).
  - `Slice::Length`: `rank = subject.length`.
- **Edge comparison (entry rank `a = (a_0, ..., a_{K-1})` vs. callee rank on actuals `b = (b_0, ..., b_{K-1})`):**
  - **Strict descent (`b <_{lex} a`):** `∃ k ∈ 0..K` with `(∀ j < k: b_j <= a_j) ∧ (b_k < a_k)` (for `K = 1`: `b_0 < a_0`).
  - **Preserving step (`b <=_{lex} a`):** `b <_{lex} a` or `∀ j < K: b_j <= a_j`.

### 1.3 Mutual Recursion & Multi-State SCC Ranking
- **Spec:** `wiki/spec/language/termination.md#mutual-ranking-source-contract`, `#calls-and-productive-loops`; `wiki/spec/terminal-psi/control_flow.md#graph-and-frontier`, `#safety-and-progress`.
- The call graph spans all `DECL_MACHINE` declarations (top-level and nested); lexical nesting is **not** a recursion boundary.
- In any terminating SCC (`scc_size > 1` or self-edge `d -> d`):
  1. Every member must write `terminates by` with the same `rank_arity` (`CHK_TERM_MISSING_MEASURE`).
  2. Every reachable internal call/tail-call edge `u -> v` (`scc_id[u] == scc_id[v]`) must prove `b <=_{lex} a` (`EDGE_STRICT` if `<_{lex}`, `EDGE_PRESERVE` if `<=_{lex}`, else `CHK_TERM_NO_DECREASE`). Self-edges `u -> u` must be `EDGE_STRICT`.
  3. **Every cycle decreases:** Removing `EDGE_STRICT` edges from the SCC must leave a **DAG**; any remaining `EDGE_PRESERVE` cycle rejects (`CHK_TERM_NO_DECREASE`).
- **Non-terminating callees:** A `terminates` machine calling any outside-SCC callee that neither publishes `terminates` nor derives local `Terminates` rejects (`CHK_TERM_CALLS_NONTERM`).
- **Runtime tail recursion:** Runtime cycles remain tail-only (`OP_TAIL_CALL`) and lower to constant-stack loops.

### 1.4 `ProcessExit::exit_process` and `crash` Interaction
- **Spec:** `wiki/spec/language/termination.md` (lines 10–29); `wiki/spec/language/process_exit.md#progress-and-conditional-calls`.
- A `terminates` machine may exit via normal `OP_RETURN`, covered `OP_CRASH`, or `ProcessExit::exit_process` (`OP_PROCESS_EXIT`, which publishes `terminates`).
- `terminates` authorizes neither crashes nor process exit; M8's `crashes` and `reaches ProcessExit` checks stay independent.
- `OP_CRASH` and `OP_PROCESS_EXIT` end their branch (`blk_dead = 1`) with no rank check, though prior expressions and calls still undergo termination checks. Exiting on one branch while returning or recursing with a smaller rank on another satisfies `terminates`.

---

## 2. Data Structures (SoA, Fixed-Capacity, M4–M9-Aligned)

### 2.1 `arena/program.omg` Additions
- **Constants:**
  ```omega
  public const MAX_RANK_ARITY: u8  = 4;    // Max lexicographic tuple components
  public const MAX_RANK_COMPS: u64 = 1024; // Total rank component spans across all decls
  public const MAX_CALL_EDGES: u64 = 2048; // Total static call edges across <=512 decls

  // has_terminates bitflags (u8):
  public const TERM_NONE: u8        = 0;
  public const TERM_PROMISED: u8    = 1; // Explicit `terminates` / `terminates by` (or inherited from trait)
  public const TERM_HAS_MEASURE: u8 = 2; // Explicit `terminates by <measure>`
  public const TERM_DERIVED_OK: u8  = 4; // Private acyclic body derived Terminates
  public const TERM_VERIFIED: u8    = 8; // Checked in Pass 3

  // Rank view kind (u8):
  public const RANK_VIEW_DESC: u8         = 0; // Canonical descending (default)
  public const RANK_VIEW_INC_TO: u8       = 1; // IncreasingTo(limit)
  public const RANK_VIEW_BOUNDED_DIST: u8 = 2; // BoundedDistance (cursor, limit)
  public const RANK_VIEW_SLICE_LEN: u8    = 3; // Slice::Length

  // Call-graph edge status (u8):
  public const EDGE_UNCHECKED: u8 = 0;
  public const EDGE_STRICT: u8    = 1; // Proved b <_{lex} a on all reachable call sites
  public const EDGE_PRESERVE: u8  = 2; // Proved b <=_{lex} a (at least one site not strict)
  public const EDGE_FAILED: u8    = 3;
  ```
- **Flat `TermTable` in `ProgramArena`:** Parallel arrays indexed by `DeclId` `1..=511` (slot `0` zero-initialized), keeping `Decl` small like M8's `EffectTable`:
  ```omega
  public data RankCompSpan [copy] {
      start: u64;       // Byte offset of component expr in src
      len: u64;         // Byte length of component expr
      aux_start: u64;   // `limit` expr for IncreasingTo / BoundedDistance (0 if none)
      aux_len: u64;
      floor_start: u64; // Optional `in lower..=upper` lower-bound expr (0 => default 0)
      floor_len: u64;
  }

  public data TermTable {
      // Per-Decl termination metadata (indexed by DeclId 1..=511):
      has_terminates: [u8; 512];    // TERM_* bitflags
      rank_start: [u64; 512];       // Raw `terminates by ...` clause byte offset
      rank_len: [u64; 512];         // Raw clause byte length
      rank_arity: [u8; 512];        // 0 = none; 1..=4 = single or tuple arity
      rank_view: [u8; 512];         // RANK_VIEW_*
      rank_comp_first: [u16; 512];  // First index in rank_comps[]
      scc_id: [u16; 512];           // 1-based SCC ID (0 = unassigned)
      in_cycle: [u8; 512];          // 1 if scc_size > 1 or self-edge d -> d

      // Rank component spans:
      rank_comps: [RankCompSpan; 1024];
      rank_comp_count: u16;

      // Static call graph (CSR adjacency via head/next for O(V+E) Tarjan & Kahn):
      cg_head: [u16; 512];          // First edge index for caller DeclId (0 = none)
      edge_from: [u16; 2048];
      edge_to: [u16; 2048];
      edge_next: [u16; 2048];       // Next outgoing edge for edge_from
      edge_status: [u8; 2048];      // EDGE_*
      edge_count: u16;

      // SCC summary & callees-first check order:
      scc_count: u16;
      scc_size: [u16; 512];         // Number of decls in scc_id
      topo_order: [u16; 512];       // Machine DeclIds in callees-first (reverse-topo) order
      topo_count: u16;
  }
  ```

### 2.2 `arena/flat_ir.omg` Additions
- **New `INST_ERASED` opcodes** (continuing after M9's `OP_DOMAIN_ASSERT = 56`):
  ```omega
  public const OP_RANK_CAPTURE: u8 = 57; // INST_ERASED: arg0 = rank ValId, arg1 = comp_idx (0..3), imm = floor ValId (0 => const 0)
  public const OP_RANK_CHECK: u8   = 58; // INST_ERASED: arg0 = callee_decl, arg1 = first call_args idx (next rank vals), imm = (edge_id << 8) | arity
  ```
- **`CheckState` additions (`pass3_check/check.omg`):**
  ```omega
  entry_rank_val: [u64; 4];   // Captured entry rank ValIds for components 0..entry_rank_arity
  entry_rank_floor: [u64; 4]; // Captured entry floor ValIds (0 => const 0)
  entry_rank_arity: u8;       // 0..=4
  ```

### 2.3 New Diagnostic Codes (`pass3_check/check.omg`, continuing after M9's `CHK_DOMAIN_CLEANUP_FAIL = 52`)
```omega
public const CHK_TERM_NONNEGATIVE: u8     = 53; // Entry/next rank not proved >= 0 (or >= floor), or undefined intermediate
public const CHK_TERM_NO_DECREASE: u8     = 54; // Recursive edge fails strict/lex decrease, or SCC has preserving-only cycle
public const CHK_TERM_CALLS_NONTERM: u8   = 55; // `terminates` machine calls non-terminating callee
public const CHK_TERM_MISSING_MEASURE: u8 = 56; // Cyclic `terminates` machine/SCC lacks `terminates by`, or arity mismatch
```

---

## 3. Pass-by-Pass Implementation Plan

### 3.1 `lex/lexer.omg`
- Add `public const TOK_TERMINATES: u16 = 38;` (after M9's `TOK_DOMAIN = 37`, before `TOK_LBRACE = 40`).
- Match `by` as contextual `TOK_IDENT` via `span_eq` (like M9's `dropped by`). Reuse `TOK_ARROW`, `TOK_IN (24)`, `TOK_LPAREN`, `TOK_RPAREN`, `TOK_COMMA`, `TOK_DOTDOT_EQ`.

### 3.2 `pass1_index/index.omg`
1. **Pre-seed `ProcessExit::exit_process`:** Set `term.has_terminates[d] = TERM_PROMISED`.
2. **Header scanning (`scan_machine_clauses` shared by `scan_machine` and `scan_trait`):**
   - On `TOK_TERMINATES`, set `term.has_terminates[d] |= TERM_PROMISED`.
   - If contextual `TOK_IDENT` `"by"` follows:
     - Set `term.has_terminates[d] |= TERM_HAS_MEASURE`; record `rank_start[d]`.
     - If `TOK_LPAREN`, split comma-separated expressions into `1..=4` `RankCompSpan` entries (fail closed if `> 4` or `0`), setting `rank_arity[d]`.
     - Else scan one expression into `RankCompSpan` (`rank_arity[d] = 1`), stopping at `TOK_ARROW`, `TOK_IN`, next clause keyword, `{`, or `;`.
     - Parse optional `-> <View>`: `Descending`, `IncreasingTo(<limit>)` (`limit` in `aux_start/aux_len`), `BoundedDistance` (2-tuple `(cursor, limit)` folded into 1 component with `aux = limit`), or `Slice::Length`.
     - Parse optional `in <lo>..=<hi>` (`<lo>` in `floor_start/floor_len`).
     - Record `rank_len[d]`; leave trailing `;` unless ending a bodyless declaration.
3. **Conformance inheritance (M7 `check_op_conformance`):**
   - If `(term.has_terminates[req_decl] & TERM_PROMISED) != 0`, set `term.has_terminates[impl_decl] |= TERM_PROMISED`.
4. **Call-graph construction (`build_call_graph`, post-scan):**
   - Scan each `DECL_MACHINE` with `body_len > 0` in a 2-state loop over `body_start..body_len`. When an identifier (or `Parent::ident`) precedes `(` or `::<...>(`, look up `callee` in `decl_buckets` in $O(1)$. If `callee` is a `DECL_MACHINE`, add deduplicated edge `(caller, callee)` to `cg_head`/`edge_from`/`edge_to`/`edge_next` (fail closed if `edge_count >= 2048`).
5. **Iterative Tarjan's SCC (`compute_sccs`, 2-state loop, no recursion):**
   - Scratch arrays (`ScratchArena` or local flat arrays): `disc[512]`, `low[512]`, `on_stack[512]`, `t_stack[512]`, `dfs_node[512]`, `dfs_edge[512]`.
   - Run `tarjan_walk` <-> `tarjan_step` guarded by `node < 512`, `edge < 2048`, `sp < 512`:
     - When `low[u] == disc[u]`, pop `t_stack` down to `u`, set `scc_id[v] = cur_scc`, increment `scc_size[cur_scc]`, and append `v` to `topo_order[]` (**callees-first** order).
   - Sweep `1..=decl_count`: set `in_cycle[d] = 1` if `scc_size[scc_id[d]] > 1` or any outgoing edge `e` has `edge_to[e] == d`.
   - Early check: if `(has_terminates[d] & TERM_PROMISED) != 0 && in_cycle[d] == 1 && (has_terminates[d] & TERM_HAS_MEASURE) == 0`, reject (`CHK_TERM_MISSING_MEASURE`).

### 3.3 `pass2_lower/lower.omg`
1. **Entry rank capture (`lower_machine`, after `param_entry_val` snapshots and `requires` `OP_ASSUME`s):**
   - If `(prog.term.has_terminates[d] & TERM_HAS_MEASURE) != 0`:
     - Set `ir.erased_mode = 1`.
     - For `k = 0..rank_arity[d]`:
       - Lower `rank_comps[first + k]` against `param_entry_val`:
         - `RANK_VIEW_DESC`: lower `start..len` to `r_val`.
         - `RANK_VIEW_INC_TO`: lower `aux` (`limit`) and `start..len` (`cursor`), emit `OP_SUB_TRAP(limit, cursor, ARITH_EXACT)` as `r_val`.
         - `RANK_VIEW_BOUNDED_DIST`: lower `aux` (`limit`) and `start..len` (`cursor`), emit `OP_SUB_TRAP(limit, cursor, ARITH_SAT)` as `r_val`.
         - `RANK_VIEW_SLICE_LEN`: lower `start..len`, project `.len` as `r_val`.
       - Lower `floor_start..floor_len` to `fl_val` (`0` if `floor_len == 0`).
       - Emit `OP_RANK_CAPTURE { arg0: r_val, arg1: k, imm: fl_val, flags: INST_ERASED }`.
     - Restore `ir.erased_mode = 0`.
2. **Internal SCC call/tail-call rank checks (`lower_call` / `lower_tail_call`):**
   - After `actual_vals[0..argc]` and M3's `OP_ASSERT_REQ`, if `(prog.term.has_terminates[cur_decl] & TERM_PROMISED) != 0 && prog.term.scc_id[callee] == prog.term.scc_id[cur_decl] && prog.term.in_cycle[cur_decl] == 1`:
     - Set `ir.erased_mode = 1`.
     - Bind `callee`'s formals to `actual_vals[0..argc]` (reusing M3's `OP_ASSERT_REQ` frame).
     - Find `edge_id` for `(cur_decl, callee)` in `cg_head[cur_decl]`.
     - Lower `callee`'s `rank_arity[callee]` components via `callee`'s `rank_view` (for `RANK_VIEW_INC_TO`, also emit erased `OP_ASSERT_REQ` checking `limit_next == limit_cur`) and append their `ValId`s to `ir.call_args[]` starting at `first_arg`.
     - Emit `OP_RANK_CHECK { arg0: callee, arg1: first_arg, imm: (edge_id << 8) | callee_arity, flags: INST_ERASED }`.
     - Restore `ir.erased_mode = 0`.

### 3.4 `pass3_check/check.omg`
1. **Driver order:** Walk `topo_order[0..topo_count]` (callees-first), grouping consecutive entries sharing `scc_id` so Pass 3 verifies each SCC before its callers.
2. **Prover helpers (reusing intervals, `rel_*`, `val_eq_val`):**
   - `prove_val_lt(cs, ir, a, b) -> u8`: true if `sm_lt(val_hi[a], val_lo[b])`, relational `a < b` holds, or `a` comes from `OP_SUB_TRAP(b, c)` (`c_lo >= 1`), `OP_DIV_TRAP(b, c)` (`b_lo >= 1 && c_lo >= 2`), or `OP_SHR(b, c)` (`b_lo >= 1 && c_lo >= 1`).
   - `prove_val_le(cs, ir, a, b) -> u8`: true if `a == b`, `val_eq_val[a] == b`, `sm_le(val_hi[a], val_lo[b])`, `prove_val_lt(cs, ir, a, b) == 1`, or relational `a <= b` holds.
3. **Instruction handlers (when `cs.blk_dead == 0`):**
   - **`OP_RANK_CAPTURE` (`arg0 = r_val, arg1 = k, imm = fl_val`):**
     - If `fl_val == 0`, require `val_lo_neg[r_val] == 0`; else require `prove_val_le(cs, ir, fl_val, r_val) == 1` (`CHK_TERM_NONNEGATIVE`).
     - Record `cs.entry_rank_val[k] = r_val`, `cs.entry_rank_floor[k] = fl_val`, `cs.entry_rank_arity = max(arity, k + 1)`.
   - **`OP_RANK_CHECK` (`arg0 = callee, arg1 = first_arg, imm = (edge_id << 8) | arity`):**
     - Require `arity == cs.entry_rank_arity` (`CHK_TERM_MISSING_MEASURE`).
     - Check each `next_v = ir.call_args[first_arg + k]` satisfies `next_v >= floor` (`CHK_TERM_NONNEGATIVE`).
     - Lexicographic loop (`k = 0..arity`, 2-state or unrolled `k < 4`):
       - If `prove_val_lt(cs, ir, next_v, cs.entry_rank_val[k]) == 1`, set `step = EDGE_STRICT` and break.
       - Else if `prove_val_le(cs, ir, next_v, cs.entry_rank_val[k]) == 1`, continue.
       - Else reject (`CHK_TERM_NO_DECREASE`).
     - If no component decreased strictly, reject (`CHK_TERM_NO_DECREASE`) when `callee == ir.decl_id`, else set `step = EDGE_PRESERVE`.
     - Merge into `prog.term.edge_status[edge_id]`: `UNCHECKED -> step`, `STRICT + PRESERVE -> PRESERVE` (conservative across sites on one edge).
   - **`OP_CALL` / `OP_TAIL_CALL` (caller has `TERM_PROMISED`):**
     - Let `c = (inst.contract_decl != 0) ? inst.contract_decl : inst.arg0`.
     - If `scc_id[c] != scc_id[cur_decl]`, require `(prog.term.has_terminates[c] & (TERM_PROMISED | TERM_DERIVED_OK)) != 0` (`CHK_TERM_CALLS_NONTERM`).
   - **`OP_CRASH` / `OP_PROCESS_EXIT`:** Already set `cs.blk_dead = 1` (M8); valid leaves for `terminates` with no rank check.
4. **Post-SCC verification (after checking all members of `scc`):**
   - If any member has `TERM_PROMISED` and `in_cycle == 1`:
     - Verify every member has `TERM_HAS_MEASURE` and equal `rank_arity` (`CHK_TERM_MISSING_MEASURE`).
     - Run **Kahn's acyclicity check on `EDGE_PRESERVE` edges in `scc`** (2-state `kahn_walk` <-> `kahn_step`, flat `in_deg[512]`, `queue[512]`): count in-degrees of internal `edge_status[e] == EDGE_PRESERVE` edges and peel zero-in-degree nodes. If `visited < scc_size[scc]`, reject (`CHK_TERM_NO_DECREASE`).
     - Mark all members `TERM_VERIFIED`.
   - For private acyclic machines (`in_cycle == 0`, not `FLAG_PUBLIC`, not `FLAG_BOUNDARY_OP`) whose reachable calls all terminate, set `has_terminates[d] |= TERM_DERIVED_OK`.

### 3.5 `pass4_emit/emit.omg`
- `OP_RANK_CAPTURE` and `OP_RANK_CHECK` carry `INST_ERASED`, so Pass 4 skips them (**0 bytes**, zero runtime cost).

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Self-recursion (`u64` descending) | `machine sum_down(n: u64, acc: u64) -> u64 terminates by n { if n == 0 { acc } else { sum_down(n - 1, acc + n) } }` | Calling `sum_down(n, acc)` (unchanged `n`) -> `CHK_TERM_NO_DECREASE` |
| **T2** | Signed measure non-negativity | `machine down(n: i64) -> i64 requires n >= 0 terminates by n { if n == 0 { 0 } else { down(n - 1) } }` | Omitting `requires n >= 0` (entry `n` may be negative) -> `CHK_TERM_NONNEGATIVE` |
| **T3** | 2-state mutual tail-call SCC (1 strict + 1 preserving edge) | `even(n)` `terminates by n` calls `odd(n - 1)` (`<`); `odd(n)` `terminates by n` calls `even(n)` (`<=`) | `odd(n)` calls `even(n)` and `even(n)` calls `odd(n)` (both `<=`, caught by Kahn) -> `CHK_TERM_NO_DECREASE` |
| **T4** | Lexicographic tuple `(outer, inner)` | `machine grid(r: u64, c: u64) -> u64 terminates by (r, c)`: `(r, c - 1)` when `c > 0`, `(r - 1, 10)` when `c == 0 && r > 0` | Calling `grid(r, c + 1)` with unchanged `r` -> `CHK_TERM_NO_DECREASE` |
| **T5** | `IncreasingTo(limit)` bounded upward loop | `machine scan(i: u64, lim: u64) -> u64 requires i <= lim terminates by i -> |nat|::Nat::IncreasingTo(lim)` calling `scan(i + 1, lim)` | Calling `scan(i + 1, lim + 1)` (`lim` not preserved) -> `CHK_TERM_NO_DECREASE` |
| **T6** | Calling non-terminating callee | `machine outer() -> u64 terminates { helper(5) }` where `public machine helper(n: u64) -> u64 terminates by n { ... }` (or private acyclic helper) | `machine outer() -> u64 terminates { spin(5) }` where `public machine spin(n: u64) -> u64 { spin(n) }` (no `terminates`) -> `CHK_TERM_CALLS_NONTERM` |
| **T7** | Missing measure on cyclic `terminates` | `machine loop_ok(n: u64) -> u64 terminates by n { ... }` | `machine loop_bad(n: u64) -> u64 terminates { if n == 0 { 0 } else { loop_bad(n - 1) } }` (cyclic without `by`) -> `CHK_TERM_MISSING_MEASURE` |
| **T8** | `ProcessExit` / `crash` + `terminates` | `machine run(n: u64) -> u64 reaches ProcessExit crashes Trap terminates by n`: `ProcessExit::exit_process(0)` on `n == 1`, `crash(Trap)` on `n == 2`, else `run(n - 1)` | `run(n)` on non-exit branch -> `CHK_TERM_NO_DECREASE` (omitting `reaches ProcessExit` -> M8 `CHK_EFFECT_REACHES`) |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA `TermTable`:** Per-decl arrays (`[u8; 512]`, `[u16; 512]`, `[u64; 512]`) and call-graph CSR arrays (`[u16; 2048]`) are flat 1D with sentinel `0` and no nested arrays, passed only as `@TermTable` / `@mutable TermTable`.
2. **Strict 2-state iterative graph algorithms:** Tarjan's SCC (`tarjan_walk` <-> `tarjan_step`) and Kahn's preserving-cycle check (`kahn_walk` <-> `kahn_step`) are iterative 2-state loops guarded by `u < 512`, `e < 2048`, `sp < 512`, `q_tail < 512`, running in $O(V + E)$ with no recursion and $O(1)$ bounds proofs in `source-rust`.
3. **Lowered-form erased ranking (`OP_RANK_CAPTURE` / `OP_RANK_CHECK`):** Pass 2 lowers rank expressions once in `erased_mode = 1` via M3's substitution path; Pass 3 never re-parses spans and checks lexicographic descent in at most `MAX_RANK_ARITY = 4` steps over existing tables.
4. **Acyclic helper discipline:** `prove_val_lt`, `prove_val_le`, and view normalization stay small, pure, and acyclic so `source-rust` checks each without proof-state blowup.
5. **Zero codegen / CFG cost:** `INST_ERASED` emits 0 bytes in Pass 4 and adds no CFG blocks or join-state arrays to `CfgStates`.
