# MARK III Milestone 10 Blueprint: Termination & Ranking (`terminates` / `terminates by`, Mutual SCC Ranking)

**Builds on:** M3 (`08_m3_sums_patterns_contracts.md` — `INST_ERASED`, `erased_mode`, `param_entry_val`, `blk_dead`, sign-magnitude intervals), M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_DECLS = 512`, `decl_buckets`), M7 (`12_m7_traits_satisfies_boundaries.md` — `check_op_conformance`, `contract_decl`), M8 (`13_m8_effects_and_process_exit.md` — `EffectTable`, `OP_CRASH`, `OP_PROCESS_EXIT`), M9 (`14_m9_domains_and_cleanup.md` — `TOK_DOMAIN = 37`, `OP_DOMAIN_ASSERT = 56`, `CHK_DOMAIN_CLEANUP_FAIL = 52`).  
**Governing Spec:** `wiki/spec/language/termination.md`, `wiki/spec/language/state_contracts.md`, `wiki/spec/language/machines.md`, `wiki/spec/language/process_exit.md`, `wiki/spec/terminal-psi/control_flow.md`.

> **Spec alignment note:** Like all Omega machine header clauses (`state_contracts.md#machine-header-delimiters`), `terminates` and `terminates by ...` have **no** clause-ending semicolon before another clause or `{ ... }`; a bodyless declaration/requirement has one final declaration `;` (`machine finish() terminates;`).

---

## 1. Spec Rules Summary

### 1.1 Syntax, Published Guarantees, & Private Witnesses
- **Spec:** `wiki/spec/language/termination.md#published-guarantees-and-private-witnesses`, `#ranking`; `wiki/spec/language/state_contracts.md#machine-header-delimiters`; `wiki/spec/language/machines.md#substitution`.
- **Header forms (on top-level `machine`, nested `machine`, or `trait` / `boundary trait` requirement):**
  ```omega
  terminates                                                    // Promise (valid on acyclic or bodyless req)
  terminates by remaining                                       // Short form (canonical descending view)
  terminates by (outer, inner)                                  // Lexicographic tuple measure (arity 2..=4)
  terminates by remaining -> |nat|::Nat::Descending             // Explicit descending view
  terminates by index -> |nat|::Nat::IncreasingTo(limit) in 0..=limit
  terminates by (cursor, limit) -> |nat|::Nat::BoundedDistance  // Normalized to saturating_sub(limit, cursor)
  terminates by items -> Slice::Length                          // Normalized to items.len
  ```
- **Omission & inference:**
  - Public machines, exports, and bodyless trait/boundary requirements that omit `terminates` publish **no** termination guarantee, even when acyclic.
  - Private acyclic checked bodies derive a local `Terminates` summary automatically for local direct calls.
  - Any cyclic terminating body **must** supply a `terminates by` witness (`CHK_TERM_MISSING_MEASURE`); the checker never guesses a measure.
  - A `satisfies` implementation inherits `terminates` from its trait requirement (`machines.md#substitution`) and must discharge it (with a witness if cyclic).

### 1.2 Well-Foundedness & Strict Decrease Obligations
- **Spec:** `wiki/spec/language/termination.md#ranking`; `wiki/spec/terminal-psi/control_flow.md#safety-and-progress`.
- **Entry well-foundedness:** Every rank component `m_k` (`k ∈ 0..arity`) must be well-defined under entry `requires` (all intermediate Exact ops proved safe at entry, never relying on later body guards) and proved `m_k >= floor_k` (`0` by default, or `lower` from `in lower..=upper`) -> else `CHK_TERM_NONNEGATIVE`. For unsigned carriers (`u8..u64`), `m_k >= 0` holds automatically; signed carriers (`i8..i64`) require proof `lo >= 0`.
- **View normalization:**
  - `Descending` (default): `r = subject`.
  - `IncreasingTo(limit)`: `r = limit - subject` (and every recursive edge must preserve `limit_next == limit_cur`).
  - `BoundedDistance` on `(cursor, limit)`: `r = saturating_sub(limit, cursor)` (`0` when `cursor >= limit`).
  - `Slice::Length`: `r = subject.len`.
- **Edge comparison (caller entry rank `a = (a_0, ..., a_{K-1})` vs. callee rank on actuals `b = (b_0, ..., b_{K-1})`):**
  - **Strict descent (`b <_{lex} a`):** `∃ k ∈ 0..K` with `(∀ j < k: b_j <= a_j) ∧ (b_k < a_k)`. (For `K = 1`: `b_0 < a_0`.)
  - **Preserving step (`b <=_{lex} a`):** `b <_{lex} a` or `∀ j < K: b_j <= a_j`.

### 1.3 Mutual Recursion & Multi-State SCC Ranking
- **Spec:** `wiki/spec/language/termination.md#mutual-ranking-source-contract`, `#calls-and-productive-loops`; `wiki/spec/terminal-psi/control_flow.md#graph-and-frontier`, `#safety-and-progress`.
- Call graph spans all `DECL_MACHINE` declarations (top-level and nested; lexical nesting is **not** a recursion boundary).
- In any terminating SCC (`scc_size > 1` or self-edge `d -> d`):
  1. Every member must supply `terminates by` with a compatible `rank_arity` (`CHK_TERM_MISSING_MEASURE`).
  2. Every reachable internal call / tail-call edge `u -> v` (`scc_id[u] == scc_id[v]`) must prove at least `b <=_{lex} a` (`EDGE_STRICT` if `<_{lex}`, `EDGE_PRESERVE` if `<=_{lex}`, else `CHK_TERM_NO_DECREASE`). A self-edge `u -> u` must be `EDGE_STRICT`.
  3. **Every-cycle descent:** Removing all `EDGE_STRICT` edges from the SCC must leave a **DAG** (no cycle composed solely of `EDGE_PRESERVE` edges -> else `CHK_TERM_NO_DECREASE`).
- **Non-terminating callees:** A `terminates` machine calling any callee outside its SCC that does not publish `terminates` (or derive local `Terminates` as a private acyclic helper) rejects with `CHK_TERM_CALLS_NONTERM`.
- **Runtime tail recursion:** Runtime recursive cycles remain tail-position only (`OP_TAIL_CALL`), lowering to constant-stack iteration.

### 1.4 `ProcessExit::exit_process` and `crash` Interaction
- **Spec:** `wiki/spec/language/termination.md` (lines 10–29); `wiki/spec/language/process_exit.md#progress-and-conditional-calls`.
- Permitted terminal outcomes for `terminates`: normal `OP_RETURN`, covered `OP_CRASH`, and canonical `ProcessExit::exit_process` (`OP_PROCESS_EXIT`, which publishes `terminates`).
- `terminates` authorizes neither crashes nor process exit (M8's `crashes` and `reaches ProcessExit` checks stay independent).
- `OP_CRASH` and `OP_PROCESS_EXIT` are terminal leaves (`blk_dead = 1`) needing no rank decrease, but operands and calls executed *before* them still owe termination/ranking checks. Conditional exit on one branch + decreasing recursion/return on another satisfies `terminates`.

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
- **Flat SoA `TermTable` in `ProgramArena`** (indexed by `DeclId` `1..=511`, sentinel `0` = ZII; keeps `Decl` compact like M8's `EffectTable`):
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
- Add `public const TOK_TERMINATES: u16 = 38;` (immediately after M9's `TOK_DOMAIN = 37`, before `TOK_LBRACE = 40`).
- Keep `by` as a contextual `TOK_IDENT` matched via `span_eq` (consistent with M9's `dropped by`). Reuse `TOK_ARROW`, `TOK_IN (24)`, `TOK_LPAREN`, `TOK_RPAREN`, `TOK_COMMA`, `TOK_DOTDOT_EQ`.

### 3.2 `pass1_index/index.omg`
1. **Pre-seed `ProcessExit::exit_process`:** Mark its canonical requirement `term.has_terminates[d] = TERM_PROMISED`.
2. **Header scanning (`scan_machine_clauses` shared by `scan_machine` and `scan_trait`):**
   - On `TOK_TERMINATES`: set `term.has_terminates[d] |= TERM_PROMISED`.
   - If next token is contextual `TOK_IDENT` `"by"`:
     - Set `term.has_terminates[d] |= TERM_HAS_MEASURE`, record `rank_start[d]`.
     - If `TOK_LPAREN`: split top-level comma-separated expressions into `1..=4` `RankCompSpan` entries (fail closed if `> 4` or `0`), setting `rank_arity[d]`.
     - Else: scan single expression into 1 `RankCompSpan` (`rank_arity[d] = 1`), stopping at `TOK_ARROW`, `TOK_IN`, next clause keyword, `{`, or `;`.
     - Optional `-> <View>`: recognize `Descending`, `IncreasingTo(<limit>)` (store `limit` in `aux_start/aux_len`), `BoundedDistance` (requires 2-tuple `(cursor, limit)`, fold into 1 component with `aux = limit`), `Slice::Length`.
     - Optional `in <lo>..=<hi>`: store `<lo>` in `floor_start/floor_len`.
     - Record `rank_len[d]`. Never consume a clause-ending `;` unless ending a bodyless declaration.
3. **Conformance inheritance (in M7's `check_op_conformance`):**
   - If `(term.has_terminates[req_decl] & TERM_PROMISED) != 0`, propagate `term.has_terminates[impl_decl] |= TERM_PROMISED`.
4. **Call-graph construction (`build_call_graph`, post-scan):**
   - Walk each `DECL_MACHINE` with `body_len > 0` in a 2-state token scan over `body_start..body_len`. Whenever an identifier (or `Parent::ident`) precedes `(` (or `::<...>(`), resolve `callee` via `decl_buckets` in $O(1)$. If `callee` is a `DECL_MACHINE`, insert deduplicated edge `(caller, callee)` into `cg_head`/`edge_from`/`edge_to`/`edge_next` (fail closed if `edge_count >= 2048`).
5. **Iterative Tarjan's SCC (`compute_sccs`, 2-state loop, zero recursion):**
   - Scratch arrays (in `ScratchArena` or local flat arrays): `disc[512]`, `low[512]`, `on_stack[512]`, `t_stack[512]`, `dfs_node[512]`, `dfs_edge[512]`.
   - Single 2-state loop (`tarjan_walk` <-> `tarjan_step`) bounded by `node < 512`, `edge < 2048`, `sp < 512`:
     - When a node finishes with `low[u] == disc[u]`, pop `t_stack` until `u`, assigning `scc_id[v] = cur_scc`, incrementing `scc_size[cur_scc]`, and appending `v` to `topo_order[]` (Tarjan naturally emits SCCs in **callees-first** order!).
   - Final linear sweep over `1..=decl_count`: set `in_cycle[d] = 1` if `scc_size[scc_id[d]] > 1` or if any outgoing edge `e` has `edge_to[e] == d`.
   - Early structural check: if `(has_terminates[d] & TERM_PROMISED) != 0 && in_cycle[d] == 1 && (has_terminates[d] & TERM_HAS_MEASURE) == 0` -> reject `CHK_TERM_MISSING_MEASURE`.

### 3.3 `pass2_lower/lower.omg`
1. **Entry rank capture (in `lower_machine`, right after entry `param_entry_val` snapshots and entry `requires` `OP_ASSUME`s):**
   - If `(prog.term.has_terminates[d] & TERM_HAS_MEASURE) != 0`:
     - Set `ir.erased_mode = 1`.
     - For `k = 0..rank_arity[d]`:
       - Lower `rank_comps[first + k]` using `param_entry_val` bindings:
         - `RANK_VIEW_DESC`: lower `start..len` -> `r_val`.
         - `RANK_VIEW_INC_TO`: lower `aux` (`limit`) and `start..len` (`cursor`), emit `OP_SUB_TRAP(limit, cursor, ARITH_EXACT)` -> `r_val`.
         - `RANK_VIEW_BOUNDED_DIST`: lower `aux` (`limit`) and `start..len` (`cursor`), emit `OP_SUB_TRAP(limit, cursor, ARITH_SAT)` -> `r_val`.
         - `RANK_VIEW_SLICE_LEN`: lower `start..len`, project `.len` -> `r_val`.
       - Lower `floor_start..floor_len` -> `fl_val` (or `0` if `floor_len == 0`).
       - Emit `OP_RANK_CAPTURE { arg0: r_val, arg1: k, imm: fl_val, flags: INST_ERASED }`.
     - Restore `ir.erased_mode = 0`.
2. **Internal SCC call / tail-call rank checks (in `lower_call` / `lower_tail_call`):**
   - After evaluating actual arguments `actual_vals[0..argc]` and emitting M3's `OP_ASSERT_REQ`, if `(prog.term.has_terminates[cur_decl] & TERM_PROMISED) != 0 && prog.term.scc_id[callee] == prog.term.scc_id[cur_decl] && prog.term.in_cycle[cur_decl] == 1`:
     - Set `ir.erased_mode = 1`.
     - Bind `callee`'s formal parameters to `actual_vals[0..argc]` (reusing M3's `OP_ASSERT_REQ` substitution frame).
     - Look up `edge_id` for `(cur_decl, callee)` in `cg_head[cur_decl]`.
     - Lower `callee`'s `rank_arity[callee]` rank components (applying `callee`'s `rank_view` normalization; for `RANK_VIEW_INC_TO`, also emit an erased `OP_ASSERT_REQ` that `limit_next == limit_cur`) and append the resulting `ValId`s contiguously to `ir.call_args[]` starting at `first_arg`.
     - Emit `OP_RANK_CHECK { arg0: callee, arg1: first_arg, imm: (edge_id << 8) | callee_arity, flags: INST_ERASED }`.
     - Restore `ir.erased_mode = 0`.

### 3.4 `pass3_check/check.omg`
1. **Driver order:** Iterate `topo_order[0..topo_count]` (callees-first). Group consecutive entries sharing the same `scc_id` so an entire SCC is verified before its callers.
2. **Prover helpers (reusing sign-magnitude intervals + `rel_*` / `val_eq_val`):**
   - `prove_val_lt(cs, ir, a, b) -> u8`: true if `sm_lt(val_hi[a], val_lo[b])`, or relational fact `a < b` exists, or `a` is defined by `OP_SUB_TRAP(b, c)` with `c_lo >= 1`, `OP_DIV_TRAP(b, c)` with `b_lo >= 1 && c_lo >= 2`, or `OP_SHR(b, c)` with `b_lo >= 1 && c_lo >= 1`.
   - `prove_val_le(cs, ir, a, b) -> u8`: true if `a == b`, `val_eq_val[a] == b`, `sm_le(val_hi[a], val_lo[b])`, `prove_val_lt(cs, ir, a, b) == 1`, or relational fact `a <= b`.
3. **Instruction handlers (only when `cs.blk_dead == 0`):**
   - **`OP_RANK_CAPTURE` (`arg0 = r_val, arg1 = k, imm = fl_val`):**
     - If `fl_val == 0`: require non-negative (`val_lo_neg[r_val] == 0`), else `CHK_TERM_NONNEGATIVE`.
     - Else: require `prove_val_le(cs, ir, fl_val, r_val) == 1`, else `CHK_TERM_NONNEGATIVE`.
     - Record `cs.entry_rank_val[k] = r_val`, `cs.entry_rank_floor[k] = fl_val`, `cs.entry_rank_arity = max(arity, k + 1)`.
   - **`OP_RANK_CHECK` (`arg0 = callee, arg1 = first_arg, imm = (edge_id << 8) | arity`):**
     - Require `arity == cs.entry_rank_arity` (`CHK_TERM_MISSING_MEASURE`).
     - Verify every `next_v = ir.call_args[first_arg + k]` satisfies `next_v >= floor` (`CHK_TERM_NONNEGATIVE`).
     - Lexicographic loop (`k = 0..arity`, 2-state or unrolled `k < 4`):
       - If `prove_val_lt(cs, ir, next_v, cs.entry_rank_val[k]) == 1`: `step = EDGE_STRICT`; break.
       - Else if `prove_val_le(cs, ir, next_v, cs.entry_rank_val[k]) == 1`: continue.
       - Else: reject `CHK_TERM_NO_DECREASE`.
     - If loop finishes with no strict component: if `callee == ir.decl_id` -> reject `CHK_TERM_NO_DECREASE`; else `step = EDGE_PRESERVE`.
     - Merge into `prog.term.edge_status[edge_id]`: `UNCHECKED -> step`; `STRICT + PRESERVE -> PRESERVE` (conservative across multiple call sites on the same edge).
   - **`OP_CALL` / `OP_TAIL_CALL` (when caller has `TERM_PROMISED`):**
     - Let `c = (inst.contract_decl != 0) ? inst.contract_decl : inst.arg0`.
     - If `scc_id[c] != scc_id[cur_decl]`: require `(prog.term.has_terminates[c] & (TERM_PROMISED | TERM_DERIVED_OK)) != 0`, else reject `CHK_TERM_CALLS_NONTERM`.
   - **`OP_CRASH` / `OP_PROCESS_EXIT`:** Already set `cs.blk_dead = 1` (M8); valid terminal leaves for `terminates` with no extra rank check.
4. **Post-SCC verification (after checking all members of `scc`):**
   - If any member has `TERM_PROMISED` and `in_cycle == 1`:
     - Verify all members have `TERM_HAS_MEASURE` and identical `rank_arity` (`CHK_TERM_MISSING_MEASURE`).
     - **Kahn's acyclicity check on `EDGE_PRESERVE` edges inside `scc`** (2-state loop `kahn_walk` <-> `kahn_step`, flat `in_deg[512]`, `queue[512]`): count in-degrees of internal edges where `edge_status[e] == EDGE_PRESERVE`, peel zero-in-degree nodes. If `visited < scc_size[scc]` -> a preserving-only cycle exists -> reject `CHK_TERM_NO_DECREASE`.
     - Mark all members `TERM_VERIFIED`.
   - For private acyclic machines (`in_cycle == 0`, not `FLAG_PUBLIC`, not `FLAG_BOUNDARY_OP`) whose every reachable call targets a terminating callee: set `has_terminates[d] |= TERM_DERIVED_OK`.

### 3.5 `pass4_emit/emit.omg`
- Both `OP_RANK_CAPTURE` and `OP_RANK_CHECK` carry `INST_ERASED`, so Pass 4 skips them and emits **0 bytes**. Zero runtime overhead.

---

## 4. Focused Positive + Negative Twin Test Matrix

| # | Axis / Rule | Positive Twin (Must Pass & Agree Native/Psi) | Negative Twin (Must Reject with Exact Code) |
| --- | --- | --- | --- |
| **T1** | Self-recursion (`u64` descending) | `machine sum_down(n: u64, acc: u64) -> u64 terminates by n { if n == 0 { acc } else { sum_down(n - 1, acc + n) } }` | Same machine calling `sum_down(n, acc)` (unchanged `n`) -> `CHK_TERM_NO_DECREASE` |
| **T2** | Signed measure non-negativity | `machine down(n: i64) -> i64 requires n >= 0 terminates by n { if n == 0 { 0 } else { down(n - 1) } }` | Same machine omitting `requires n >= 0` (entry `n` may be negative) -> `CHK_TERM_NONNEGATIVE` |
| **T3** | 2-state mutual tail-call SCC (1 strict + 1 preserving edge) | `even(n)` `terminates by n` calls `odd(n - 1)` (`<`); `odd(n)` `terminates by n` calls `even(n)` (`<=`) — cycle has strict edge | `odd(n)` calls `even(n)` AND `even(n)` calls `odd(n)` (both `<=`, preserving-only cycle caught by Kahn) -> `CHK_TERM_NO_DECREASE` |
| **T4** | Lexicographic tuple `(outer, inner)` | `machine grid(r: u64, c: u64) -> u64 terminates by (r, c)`: `(r, c - 1)` when `c > 0`, `(r - 1, 10)` when `c == 0 && r > 0` | Calling `grid(r, c + 1)` when `r` is unchanged -> `CHK_TERM_NO_DECREASE` |
| **T5** | `IncreasingTo(limit)` bounded upward loop | `machine scan(i: u64, lim: u64) -> u64 requires i <= lim terminates by i -> |nat|::Nat::IncreasingTo(lim)` calling `scan(i + 1, lim)` | Calling `scan(i + 1, lim + 1)` (does not preserve `lim`, distance fails to decrease) -> `CHK_TERM_NO_DECREASE` |
| **T6** | Calling non-terminating callee | `machine outer() -> u64 terminates { helper(5) }` where `public machine helper(n: u64) -> u64 terminates by n { ... }` (or private acyclic helper) | `machine outer() -> u64 terminates { spin(5) }` where `public machine spin(n: u64) -> u64 { spin(n) }` (no `terminates`) -> `CHK_TERM_CALLS_NONTERM` |
| **T7** | Missing measure on cyclic `terminates` | `machine loop_ok(n: u64) -> u64 terminates by n { ... }` | `machine loop_bad(n: u64) -> u64 terminates { if n == 0 { 0 } else { loop_bad(n - 1) } }` (cyclic without `by`) -> `CHK_TERM_MISSING_MEASURE` |
| **T8** | `ProcessExit` / `crash` + `terminates` | `machine run(n: u64) -> u64 reaches ProcessExit crashes Trap terminates by n`: exits via `ProcessExit::exit_process(0)` on `n == 1`, `crash(Trap)` on `n == 2`, recurses `run(n - 1)` otherwise | Same machine with `run(n)` on the non-exit branch -> `CHK_TERM_NO_DECREASE` (or omitting `reaches ProcessExit` -> M8 `CHK_EFFECT_REACHES`) |

---

## 5. Checker Performance Guardrails (for `source-rust` Psi 05/06)

1. **Flat 1D SoA `TermTable`:** All per-decl arrays (`[u8; 512]`, `[u16; 512]`, `[u64; 512]`) and call-graph CSR arrays (`[u16; 2048]`) are flat 1D with sentinel `0` and zero nested arrays, passed strictly by `@TermTable` / `@mutable TermTable`.
2. **Strict 2-state iterative graph algorithms:** Both Tarjan's SCC (`tarjan_walk` <-> `tarjan_step`) and Kahn's preserving-cycle detector (`kahn_walk` <-> `kahn_step`) are 100% iterative 2-state loops with explicit bounds (`u < 512`, `e < 2048`, `sp < 512`, `q_tail < 512`), running in $O(V + E)$ with zero recursion and $O(1)$ bounds proofs in `source-rust`.
3. **Lowered-form erased ranking (`OP_RANK_CAPTURE` / `OP_RANK_CHECK`):** Pass 2 lowers all rank expressions once in `erased_mode = 1` using M3's existing substitution path; Pass 3 never re-parses source spans and checks lexicographic descent in at most `MAX_RANK_ARITY = 4` iterations over existing interval/relational tables.
4. **Acyclic helper discipline:** `prove_val_lt`, `prove_val_le`, and view normalization are small, acyclic pure helpers so `source-rust` checks each in isolation with zero proof-state blowup.
5. **Zero codegen / CFG cost:** `INST_ERASED` emits 0 bytes in Pass 4 and adds 0 CFG blocks or join-state arrays to `CfgStates`.
