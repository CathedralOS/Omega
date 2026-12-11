# Acyclic E-Graph DP Extraction and NOLTIS DAG Reuse Audit

**Purpose:** Document intermediate-value reuse blind spots in the Stage 02 acyclic e-graph DP extractor (`aegraph/dp_extract.rs` and its Omega mirrors) relative to Koes & Goldstein's *Near-Optimal Instruction Selection on DAGs* (NOLTIS, CGO 2008), along with implementation requirements, expected payoff, and host validation notes.

**Recorded revision:** `3c07198fde2` (2026-12-11).

**Deletion condition:** Delete this draft once the tracked DAG-reuse improvements below are implemented and verified (or explicitly retired), and any surviving invariants live in the owning `aegraph` README/comments.

---

## Current behavior

The Stage 02 `aegraph` pass (`source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/src/aegraph/`) already handles two forms of sharing:

1. **Direct same-node sibling sharing:** `solve_ordered` deduplicates canonical child e-classes within a single e-node (`op(value, value)` counts `value` once for cycles and Ershov number).
2. **First-order multi-root sharing (`solve_roots`):** When a pure basic-block region has `roots.len() >= 2` and non-zero-cost e-classes reachable from multiple parents, `DpExtraction::solve_roots` runs a second bottom-up DP pass (`proposal`) treating those shared classes as zero incremental child cost, then compares deduplicated `forest_score` against the pure tree pass (`tree`). This already captures uniform sibling reuse such as 3 `madd`s sharing a single `mul` (`sibling_multiply_adds_share_one_product`).
3. **Deduplicated emission:** `schedule_roots` emits each canonical e-class at most once (`emitted[root]`), reusing materialized results across roots.

---

## Blind spots relative to NOLTIS (CGO 2008)

### 1. Single-root internal diamonds are bypassed

- **Where:** `dp_extract.rs` (`DpExtraction::solve_roots`: `if roots.len() < 2 { return Self::solve(eg, model); }`) and `source/.../aegraph-dp-extract/dp_extract.omg`.
- **Problem:** Any pure region that produces a single live-out value containing a depth-≥2 shared subexpression—for example, `product = lhs * rhs; result = (product + bias_a) ^ (product + bias_b)`—skips the sharing pass entirely. Pure tree DP bills `product` twice and emits two fused `madd`s (6 cycles on AArch64) instead of one `mul` + two `add`s (5 cycles; 6 vs 9 cycles for three uses).
- **Requires:** Small (~5–15 lines) — remove the `roots.len() < 2` early return in Rust and Omega so single-root DAGs run the shared-node analysis.
- **Payoff:** Low–moderate — eliminates redundant fused duplicates on single-root polynomial, hash, and stencil expressions with minimal risk.

### 2. Global all-or-nothing sharing toggle instead of NOLTIS per-node fix/unfix

- **Where:** `dp_extract.rs` (`solve_roots` comparing only `tree` with `shared = []` vs `proposal` with every `shared[index] = true`).
- **Problem:** NOLTIS decides **per shared node** whether to mark that node **fixed** (force a cut/materialization so consumers reuse it instead of overlapping tiles across it) or **non-fixed** (allow fused tiles to duplicate across it when `overlap_cost < cse_cost`). Our binary toggle either shares *nothing* or marks *every* shared candidate free simultaneously. In mixed regions—e.g. an expensive shared `mul` (used 3×, should be fixed) alongside a cheap shared `(base_sum) << 2` (used 2× in `AddShiftedLeft`/`lea`, where sharing `base_sum` and fusing the shift is cheaper than materializing the shifted value)—the global binary choice forces one suboptimal decision to veto or pollute the other.
- **Requires:** Medium (~150–250 lines) — implement a per-node fix/unfix decision pass over shared candidates: compare `overlap_cost` (consumers fusing across the candidate) against `cse_cost` (materializing the candidate once plus unfused consumers), mark only the winning candidates fixed, and run the final bottom-up DP pass.
- **Payoff:** Moderate — captures real NOLTIS gains across mixed pure basic blocks without letting one bad CSE decision cancel out a profitable one.

### 3. False sharing across mutually exclusive fused e-graph alternatives

- **Where:** `dp_extract.rs` (`solve_roots` reverse-topological walk over all `eg.class_nodes(class)`).
- **Problem:** The sharing walk marks `shared[child_index] = true` whenever an e-class is visited from two distinct parent e-classes across *any* alternative e-node. Whenever a fused rewrite (`Madd`, `AddShiftedLeft`, `ShiftedAlu`, `VecMulAdd`, `VecFma`, `VecSraNarrow`) bypasses an intermediate e-class (`product = Mul(lhs, rhs)`), `root` references `lhs` directly via the fused e-node and `product` references `lhs` via `Mul`. Because `root` and `product` are distinct e-classes, `last_parent[lhs]` sees both and marks `shared[lhs] = true` even when `lhs` is strictly single-use. Dead/dominated e-graph alternatives can trigger the same false positive, zeroing out child costs during `proposal` and distorting node selection above them.
- **Requires:** Small (~30–50 lines) — count true consumer multiplicity on the selected tree (or original DAG) rather than unioning edges across mutually exclusive e-graph alternatives, and never count an alternative and its bypassed intermediate as independent consumers of the same grandchild.
- **Payoff:** Low–moderate — removes silent cost distortion in multi-fusion blocks and is a prerequisite for a reliable per-node fix/unfix pass (#2).

### 4. DAG-aware register pressure and root scheduling

- **Where:** `dp_extract.rs` (`solve_ordered`, `forest_score`, `schedule_roots`) and `aegraph/mod.rs` (acceptance gate).
- **Problem:**
  1. When `shared[child_index]` is true, `solve_ordered` zeros the child's cycle cost but still propagates its full from-scratch Sethi-Ullman subtree register count (`gpr_regs_needed` / `vec_regs_needed`) rather than 1 live register.
  2. Holding a shared intermediate alive across consumers increases register pressure across the entire span between its first and last consumer. `forest_score` only takes `spill.max(cost.total_cost - cost.cycle_cost)` (max of per-node tree spill penalties), not the actual peak live registers of the scheduled DAG. Meanwhile, `aegraph/mod.rs` only inspects `schedule_peak_live_regs` as a final tie-breaker when cycles and instruction count both tie.
  3. `schedule_roots` emits roots sequentially in input order rather than ordering roots/subtrees to close shared live spans early.
- **Requires:** Medium (~150–250 lines) — treat fixed/shared children as 1 live register in the DP recurrence, incorporate actual DAG peak live register spill excess into `forest_score`, and order root emission to minimize overlapping live spans of shared intermediates.
- **Payoff:** Moderate–high on x86-64 (12 GPRs, 14 XMMs), low on AArch64 (24 GPRs, 24 Vec128). Prevents CSE from inducing stack spills in register-tight loops where rematerializing or fusing is faster.

### 5. Widen `AeGraph` across loads, stores, and addressing modes (major NOLTIS scope)

- **Where:** `aegraph/mod.rs` (`is_pure_aegraph_inst`) and Stage 01 (`01_abstract-operations-to-selected-instructions/instruction-selection`).
- **Problem:** NOLTIS's headline ~5.1% code-size win on x86 comes largely from deciding when to fold vs. share addressing modes, loads, stores, and CISC memory operands across an entire basic-block DAG. Today, Stage 01 does direct lowering (no DAG DP), and Stage 02 `aegraph` splits blocks at every memory access, call, implicit-def/flag producer, or trapping operation. Shared address/index arithmetic feeding multiple loads or stores is therefore partitioned into separate regions and never evaluated jointly for reuse vs. folding.
- **Requires:** Large (~1–2k+ lines plus memory-effect/aliasing barriers) — admit read-only/effect-ordered memory operations and addressing-mode e-nodes into `AeGraph` (or move NOLTIS DAG tiling into Stage 01), strictly respecting load/store ordering and Omega's checked loan/aliasing facts.
- **Payoff:** High — unlocks the primary source of NOLTIS wins (`[base + index * scale + disp]` sharing vs. folding, x86 memory operands, cross-load CSE in hot loops).

### 6. Parity in the live Omega CLI (`aegraph_dp.omg`)

- **Where:** `source/subsystems/compiler/psi-to-native/pipeline/01_select/02_target-operations-to-target-operations/aegraph_dp.omg` vs. `source/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph-dp-extract/dp_extract.omg`.
- **Problem:** The standalone 1:1 Rust-mirrored package (`aegraph-dp-extract/dp_extract.omg`) mirrors `solve_roots`, but `aegraph_dp.omg` wired into the live self-hosted CLI still runs single-pass tree DP (`sethi_ullman_solve_with_model`) without multi-root/diamond DAG reuse.
- **Requires:** Small–medium — port the upgraded NOLTIS extractor to `aegraph_dp.omg` or cut the live driver over to `aegraph-dp-extract/`.
- **Payoff:** Keeps self-hosted Omega codegen at parity with the Rust reference compiler.

---

## Recommended implementation order & host validation notes

1. **Wave A (#1 + #3 + #2):** Remove the `roots.len() < 2` gate, fix grandchild false-sharing on fused e-nodes, and replace the global binary toggle with NOLTIS per-node fix/unfix (~250 lines total). Validate on both AArch64 and x86-64 unit/differential tests plus `runtime/v1` and 5-pillar benchmarks.
2. **Wave B (#4 + #6):** Add DAG-aware live-register scoring/root ordering and bring live Omega CLI parity (`aegraph_dp.omg` / `aegraph-dp-extract/`). **Host note:** x86-64 spill-budget tuning and native runtime verification for #4 (12 GPRs) should be executed on an `x86_64` host (Linux or Windows) rather than inferred solely from Apple M4 (`macos_arm64`, 24 GPRs).
3. **Wave C (#5):** Widen DAG extraction across loads/addressing modes with checked loan/effect barriers once Waves A–B are measured and settled.
