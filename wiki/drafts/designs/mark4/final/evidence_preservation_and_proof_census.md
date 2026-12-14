# Evidence Preservation, Mark IV Corpus Audit, and Exact-Role Proof Census

**Date:** 2026-12-13 (Updated 2026-12-14 post-Wave-5 review)  
**Scope:** Independent audit of `mark-iv.tgz` (extracted read-only), the `exact-roles/` proof census (`21,980` missing exact-operation occurrences), strict three-way separation of optimization guarantees across the experimental Omega compiler (`worker-92` baseline `cfa113d07ad` and post-Wave-5 state) and the Rust baseline (`fact_transport_inventory.md` at `280c23b9`), and an architectural feasibility analysis and concrete data-design proposal for direct proof-identity survival in `source/`.  
**Post-Wave-5 Verification State:** `PSIOEVD\0` in `canonical_publish.omg:1655–1685` remains **`0` seals** (verified directly in `worker-92`). Per the post-Wave-5 verification packet (`aa64f916-288c-460b-8648-1071872bebf6` / `review_6b_post_remediation.md`), `psi` (`19/19`), `interpreter` (`45/45`), and `mark4_adversarial_tests` (`41/41`, including Area 3 `a3_recast_place_val_collision` and `a3_simd_packed_pure_vs_exec_parity`) pass, while live `PSIOEVD\0` seal emission and Stage-06-to-native `ProofId` survival remain unimplemented (`0%` Guarantee 3 in emitted artifacts).  
**Preservation Guarantee:** Zero modifications were made to `mark-iv.tgz`, `exact-roles/`, `source-rust/`, or `source/`. Note: `mark_iv_corpus/README.md` does not exist in the extracted archive; `mark_iv_corpus/base/` holds only a 41-byte `base` file while the 91 clean captures reside in `combined/`.

---

## 1. Audit of the Independent Mark IV Corpus (`mark-iv.tgz`) & Replay Reader (`replay.patch`)

### 1.1 Archive Integrity and Trace Inventory

Every entry in `fixtures.sha256` verifies cleanly on disk (`116` SHA-256 entries checked: `116 ok`, `0 fail`):

- **`combined/` — `91` clean function captures** (all `arch = Aarch64`):
  - Exact record tag counts across the 91 files: `DAGPASS2 = 91`, `DAGFUNC1 = 91`, `DAGFINAL1 = 91` (`1` pre-pass / function / post-pass snapshot per file), `DAGVISITCALL1 = 574`, `DAGCALL1 = 574`, `DAGVISITCONTRACT1 = 574`, `DAGCONTRACT1 = 574`, `DAGREUSE1 = 118` (`118` literal-CSE reuse events), `DAGMAPREG1 = 95`, `DAGMAPINST1 = 143`, and `DAGBYTES4 = 7,880`.
- **`links.tsv` & `event-keys.txt` — `118` reuse events across all `91` machines**:
  - `links.tsv` contains `118` `LINK` rows matching the `118` 6-tuples `(machine, block, call, operand, removed, survivor)` in `event-keys.txt`, distributed across `91` unique machines:
    - **`Different = 100`**: distinct producer virtual registers merged by `MaterializeI64` literal CSE (`51` on `(19,15)`, `16` on `(17,6)`, `13` on `(23,12)`, `4` on `(13,5)`, `3` on `(4,1)`, `2` on `(9,6)`, `2` on `(8,5)`, `2` on `(14,11)`, `2` on `(5,6)`, and `1` each on `(8,6)`, `(1,16)`, `(1,71)`, `(8,2)`, `(21,15)`).
    - **`Transport = 16`**: `6` `{16}`, `5` `{7}`, `4` `{1}`, `1` `{17}`.
    - **`Scratch = 2`**: synthetic `InstructionScratch` survivors (`1` `{44}` on machine `155`, `1` `{6}` on machine `131`).
- **`mutations/` — `25` trace files (`clean.trace` + `24` single-invariant adversarial mutations)**:
  - **17 mutations target machine `597`** (diffed directly against `mutations/clean.trace`), while **7 mutations target 4 other base captures** in `combined/` (`5646`: `deleted`, `sibling`, `substitute`; `7937`: `hidden`; `131`: `pre_map`, `scratch_value`; `155`: `scratch_index`).

### 1.2 Adversarial Mutation Families & Enforced Reader Invariants (`replay.patch` / `visits/reuse.rs`)

`replay.patch` patches `visits.rs` (`mod reuse;`) and adds `visits/reuse.rs` (`633` lines), an independent strict ARM64 `MaterializeI64` literal-CSE checker operating over `DAGPASS2`, `DAGFUNC1`, `DAGFINAL1`, `DAGVISITCALL1`, `DAGCALL1`, `DAGVISITCONTRACT1`, `DAGCONTRACT1`, `DAGMAPREG1`, `DAGMAPINST1`, `DAGREUSE1`, and `DAGBYTES4`.

Before checking individual reuse events, `visits/reuse.rs` (`232–252`, `335–626`) enforces structural trace integrity: single-occurrence records (`only()`), monotonically increasing `before.serial < after.serial`, equal `machine`, equal pre/post `contracts.len()` and `scalars.len()`, strict ascending `DAGMAPREG1` (`pair[0] < pair[1]`), unambiguous `compact(map, id)` bijection, `DAGREUSE1` emitted before compaction (`assert!(active && maps.is_empty())`), `owner != removed != survivor`, and final completeness (`assert!(!outstanding.contains(&true), "missing reuse")` — every non-`Matching` scalar origin diff must be explained).

Every single one of the `24` adversarial mutation files (`19` families named in the review brief plus `5` additional files on disk) isolates exactly one reader check:

| # | Mutation File | Base Machine | Exact Trace Diff Observed | `visits/reuse.rs` Invariant Violated |
| --- | --- | --- | --- | --- |
| 1 | `absent.trace` | `clean` (`597`) | Deletes line 6 `DAGREUSE1 597 0 25 0 143 17` (`207 -> 206` lines) | `!outstanding.contains(&true)` (`"missing reuse"`): call scalar origin differs without an accounting `DAGREUSE1` event |
| 2 | `duplicate.trace` | `clean` (`597`) | Duplicates line 6 `DAGREUSE1 597 0 25 0 143 17` (`207 -> 208` lines) | Duplicate event key / already-reconciled `outstanding` call-operand slot rejection |
| 3 | `before_register.trace` | `clean` (`597`) | `DAGREUSE1 597 0 25 0 143 17` $\to$ `142` (`removed` changed) | Exact call-operand binding / `before.declarations[old_removed]` and `owner != removed != survivor` check |
| 4 | `constant.trace` | `clean` (`597`) | Inside `DAGREUSE1` row `6`: `MaterializeI64 { value: Unsigned(0) }` $\to$ `Unsigned(1)` | Literal equality between `removed` (`Unsigned(0)`) and `survivor` (`Unsigned(1)`) |
| 5 | `visit_kind.trace` | `clean` (`597`) | Inside `DAGPASS2`: pre-pass `MaterializeI64{value:Unsigned(0)}~~17` $\to$ `Unsigned(1)` | Consistency between `DAGPASS2` pre-pass snapshot and `DAGREUSE1` / `"changed literal"` |
| 6 | `final_kind.trace` | `clean` (`597`) | Inside `DAGFINAL1`: post-pass `MaterializeI64{value:Unsigned(0)}~~17` $\to$ `Signed(0)` | `after.rows[final_pos]` exact operation match (`"changed final operation"`) and literal signedness match |
| 7 | `type_change.trace` | `clean` (`597`) | Inside `DAGREUSE1`: `survivor` `IntegerType { Fixed(Bits(64)), sign: Unsigned }` $\to$ `Signed` | Exact `scalar_type` match between `removed` and `survivor` declarations |
| 8 | `prior_id.trace` | `clean` (`597`) | Inside `DAGREUSE1`: `removed` `source_value: ValueId(8)` $\to$ `ValueId(6)` | Pre-pass declaration verification (`before.declarations[old_removed]`) |
| 9 | `final_id.trace` | `clean` (`597`) | Inside `DAGREUSE1`: `survivor` `source_value: ValueId(6)` $\to$ `ValueId(8)` | Pre-pass `before.declarations[old_survivor]` + post-pass `after.declarations[register]` consistency |
| 10 | `false_match.trace` | `clean` (`597`) | Both `DAGFINAL1` & `DAGCALL1` forge `SelectedInstructionId(6)` `source_value: ValueId(6) -> ValueId(8)` while `DAGREUSE1` keeps `ValueId(6)` | `"forged final declaration"`: `after.declarations[register]` must match `before.declarations[old_survivor]` (`final_scalar`) |
| 11 | `move.trace` | `clean` (`597`) | Inside `DAGREUSE1` moves list: `[(15, 6)]` $\to$ `[(15, 7)]` | Move closure window & chain checks (`earlier < later && later < consumer && later - earlier <= 32`, `pair.0 != earlier && pair.1 != later && pair.1 < pair.0`) |
| 12 | `owner.trace` | `clean` (`597`) | Inside `DAGREUSE1` contract site: `MachineId(592)` $\to$ `MachineId(591)` | Exact call contract / operation site match between `DAGREUSE1`, `DAGCONTRACT1`, and `DAGVISITCONTRACT1` |
| 13 | `map_reg.trace` | `clean` (`597`) | Inside `DAGMAPREG1 597`: swaps `..., 16, 17, ...` $\to$ `..., 17, 16, ...` | Strict ascending sort order invariant on `DAGMAPREG1` (`pair[0] < pair[1]`) |
| 14 | `map_writer.trace` | `clean` (`597`) | Inside `DAGMAPINST1 597` (line 8): swaps `..., 5, 6, ...` $\to$ `..., 6, 5, ...` | Strict ascending order / unambiguous bijection in `DAGMAPINST1` compaction |
| 15 | `map_call.trace` | `clean` (`597`) | Inside `DAGMAPINST1 597` (line 8): swaps `..., 24, 25, ...` $\to$ `..., 25, 24, ...` | Same `DAGMAPINST1` bijection check applied to call instruction `25` (`CallAggregate`) |
| 16 | `region.trace` | `clean` (`597`) | `DAGBYTES4 Aarch64 210 0 14 ...` $\to$ `210 1 14 ...` (block/region index mutated `0 -> 1`) | `DAGBYTES4` region/block provenance check for retained producer `18~MaterializeI64` |
| 17 | `retained.trace` | `clean` (`597`) | `DAGBYTES4` block `14`: `18~MaterializeI64{value:Unsigned(0)}~143.0.Def` $\to$ `Unsigned(1)` | `DAGBYTES4` retained producer verification (`word == bits`, `"changed literal"`, and `"missing reuse"` when producer was replaced) |
| 18 | `deleted.trace` | `5646` | Inside `DAGREUSE1` move list: `(33, 4)` $\to$ `(33, 13)` | Valid non-deleted move/producer check in `before.rows` (`empty` / replaced producer mismatch) |
| 19 | `sibling.trace` | `5646` | Inside `DAGREUSE1` move list: `..., (33, 4)]` $\to$ `..., (13, 4)]` | Sibling duplicate/non-monotonic move check (`later` index `13` collides with prior `(13, 4)`) |
| 20 | `substitute.trace` | `5646` | `DAGREUSE1 5646 84 522 4 427 404` $\to$ `409 404` (`removed` substituted) | Call-operand origin and `before.declarations[old_removed]` / literal producer match |
| 21 | `hidden.trace` | `7937` | Drops `DAGREUSE1 7937 0 18 1 15 10` (`13 -> 12` lines); alters `DAGFINAL1` & `DAGCALL1` | Unexplained non-`Matching` tail-call scalar difference (`"missing reuse"`), masked against naive diffing |
| 22 | `pre_map.trace` | `131` | Drops `DAGMAPREG1 131 [...]` (`31 -> 30` lines) | Missing register-compaction map preventing `compact(map, id)` resolution of surviving registers |
| 23 | `scratch_value.trace` | `131` | Inside `DAGBYTES4`: `45~MaterializeI64{value:Unsigned(1)}~38.0.Def` $\to$ `Unsigned(0)` | `InstructionScratch` literal `bits` check (`word == bits`) inside `DAGBYTES4` |
| 24 | `scratch_index.trace` | `155` | Inside `DAGREUSE1`: `InstructionScratch { instruction: SelectedInstructionId(39), operand: 0 }` $\to$ `operand: 1` | Exact `InstructionScratch` operand index match (`after.declarations[register]`) for synthetic scratch reuse |

**Reviewer Takeaway on Mark IV:** `replay.patch` validates **strictly and exclusively a single local post-regalloc literal-CSE transformation** (`MaterializeI64` -> `MaterializeI64` on ARM64 with `obligations: []`, single-step non-chaining moves within `<= 32` instructions, unchanged contracts, exact 64-bit word equality). It requires instrumentation across 11 trace record families (`7,880` `DAGBYTES4` lines across 91 functions) just to audit those `118` literal-CSE occurrences, and its domain excludes *every* arithmetic, strength-reduction, fold, identity, and obligation-bearing transformation.

---

## 2. Audit of the 21,980 Historical Discrepancies & 968 Residual Live Transformations (`exact-roles/`)

The `exact-roles/` census audited `308,177` exact-operation occurrences across `64` trace captures (`20,338` affected regions; `286,197` retained including `885` commutations; `23,769` checked region input facts of which `1,789` were retained including `122` commuted, leaving **`21,980` missing exact-operation pairs**). Across the rewritten regions, `33,588` rows were retained, `26,683` were clobbered (`0` clobber conflicts), and `88` were select implicit reads.

### 2.1 Cohort, Target, Role, and Opcode Breakdowns

1. **Target split (`21,980` total):**
   - `X86_64`: **`16,781`** (`76.3%`)
   - `Aarch64`: **`5,199`** (`23.7%`)
2. **Capture cohort split (`64` files in `by-file.csv`):**
   - `windows-compiler.stderr` (ord `296`): **`21,171`** across `19,672` regions (`96.3%` of all discrepancies)
   - `windows-lexer.stderr` (ord `295`): **`61`** across `60` regions
   - Linux captures (`62` files, ord `< 295`): **`748`** across `606` regions
3. **Role split (`by-role.csv`):**
   - `dead` (no path to any demanded result): **`16,683`** (`75.9%`)
   - `output` (direct demanded region output): **`3,460`** (`15.7%`)
   - `internal` (live intermediate feeding a demanded output): **`1,837`** (`8.4%`)
4. **Opcode split (`by-kind.csv`):**

| Exact Operation Kind | Dead | Internal | Output | Total | Share |
| --- | ---: | ---: | ---: | ---: | ---: |
| `ExactAddI64Immediate` | 13,187 | 1,010 | 111 | **14,308** | 65.1% |
| `ExactSubtractI64Immediate` | 969 | 437 | 1,450 | **2,856** | 13.0% |
| `ExactSubtractI64` | 1,122 | 9 | 966 | **2,097** | 9.5% |
| `ExactMultiplyI64` | 1,396 | 300 | 152 | **1,848** | 8.4% |
| `ExactAddI64` | 9 | 81 | 781 | **871** | 4.0% |
| **Total** | **16,683** | **1,837** | **3,460** | **21,980** | **100%** |

5. **Word-level / Structural Classification Matrix (`absence-ledger.csv` & `output-shapes.csv`):**

| WordCase Class | Dead | Internal | Direct Output (Rewritten Output Shape) | Total | External-Path / Reference Notes |
| --- | ---: | ---: | --- | ---: | --- |
| `dead` | 16,683 | 0 | 0 | **16,683** | All `16,683` have `zero_reads`; `1,148` feed only other dead results; `7,879` are fully empty rewrites (per `README.md`) |
| `identity` | 0 | 70 | **2,178** (`2,082` `CopyI64`, `68` `ExactAddI64Immediate`, `28` `ExactAddI64`) | **2,248** | Add/sub by `0` or mul by `1` (`identity=single` for `2,236`; includes all `12` `subject` rows below) |
| `constant` | 0 | 1,232 | **837** (`788` `MaterializeI64`, `49` `CopyI64`) | **2,069** | Both operands reduce to concrete words; `1,780` involve external paths |
| `zero` | 0 | 0 | **12** (`12` `CopyI64`) | **12** | Multiply by `0` collapsed directly to zero copy |
| `other_live` | 0 | **535** | **433** (`240` `AddShiftedLeftI64`, `111` `ShiftLeftI64Immediate`, `55` `CopyI64`, `25` `WrappingAddI64Immediate`, `1` `MultiplyAddI64`, `1` `MaterializeI64`) | **968** | The true semantic/strength-reduction residual (`332` `reference=True`, `636` `reference=False`; all `identity=single`) |
| **Total** | **16,683** | **1,837** | **3,460** | **21,980** | Overall `reference`: `2,783 True` / `19,197 False`; `identity`: `21,968 single` / `12 subject` |

### 2.2 Explicit Explanation of the Four Special Residual Categories

1. **The `968` Residual Live Transformations (`other_live`):**
   - After accounting for DCE (`16,683`), constant folding (`2,069`), algebraic identities (`2,248`), and multiply-by-zero (`12`), **`968` live exact operations (`4.4%` of `21,980`)** remain non-trivial rewrites (`535` internal, `433` direct output).
   - The `433` direct-output cases show concrete instruction-selection rewrites that **strip exact-arithmetic proof metadata when rewritten to weaker/target machine opcodes**:
     - `240` $\to$ `AddShiftedLeftI64` (`add + (x << k)`)
     - `111` $\to$ `ShiftLeftI64Immediate` (`x * 2^k -> x << k`, exact multiply lowered to unchecked shift)
     - `55` $\to$ `CopyI64` (includes the `44` `same-computation.csv` CSE multiplicity drops)
     - `25` $\to$ **`WrappingAddI64Immediate`** (exact signed/unsigned add rewritten into explicitly *wrapping* instruction without retaining original non-overflow proof identity)
     - `1` $\to$ `MultiplyAddI64`, `1` $\to$ `MaterializeI64`.
   - `332` of the `968` carry `reference=True` (pointing to non-region inputs/values), and `636` carry `reference=False`.
2. **The `44` Same-Computation Multiplicity Drops (`same-computation.csv`):**
   - All `44` rows occur in `windows-compiler.stderr` (ord `296`). Each is a missing `ExactAddI64Immediate` whose surviving output is a `CopyI64` sourcing another surviving `ExactAddI64Immediate(1)` in the same region.
   - Because `ExactAdd` CSE collapsed two exact operations with distinct original obligation sites into **one** emitted instruction plus a `CopyI64`, naive 1:1 op-role counting loses the second proof's identity/multiplicity (`1` physical operation holds `2` semantic proof sites).
3. **The `12` Ambiguous Subject Deficits (`ambiguous.csv` & `duplicate-subjects.csv`):**
   - All `12` deficits occur in `windows-compiler.stderr` (ord `296`, `obligation = 4`, `ExactAddI64Immediate(0)`).
   - `duplicate-inputs.csv` / `duplicate-subjects.csv` record `72` duplicate-subject original occurrences across those `12` regions: `60` (`missing=False`) match uniquely via expression-tree replay, while **`12` (`missing=True`)** fail disambiguation (`identity = subject`) because duplicate operands make multiple candidate occurrences structurally indistinguishable without an explicit original ID carried in the IR.
4. **The `81` Unreachable Blocks (`reachability.csv`) & `69` Negative-Difference Rows (`negative-differences.csv`):**
   - `reachability.csv` flags **`81`** entries with `reachable = False`: on `X86_64` (`19` dead, `16` internal constant, `21` output identity = `56`) and on `Aarch64` (`10` internal constant, `5` output constant, `10` output identity = `25`). These occur in regions disconnected from entry reachability during CFG/replay traversal, meaning naive forward CFG replay misses them completely.
   - `negative-differences.csv` tracks **`69`** cases where subtraction/difference replay produces a negative integer intermediate: **`50` signed (`reachable = True`)** and **`19` unsigned (`reachable = False`)**. The `19` unsigned-negative cases represent wraparound/underflow artifacts in unreachable or dead subgraphs where naive arithmetic word evaluation without domain reachability breaks.

---

## 3. Strict Three-Way Guarantee Separation: Experimental Omega vs. Rust Baseline

Any valid architecture MUST separate three distinct guarantees rather than treating reconstruction or type preservation as proof-identity preservation:

- **Guarantee 1 — Behavioral Equivalence:** Value/trap/side-effect semantics remain identical under every rewrite (e.g., forbidding `OP_MUL_TRAP -> OP_SHL` unless non-overflow is proved; preserving signedness, wrap vs. trap, and memory/call clobbers).
- **Guarantee 2 — Reconstructed Provenance / Facts:** Downstream passes *re-derive* bounds, facts, or word behavior from surviving IR or trace logs (`recheck_opt_ir_prov`, `admit_value_ranges`, `ScopedValueRanges`, `exact-roles` backward word replay). This proves *a* valid justification exists for the surviving shape, **not** that the original checked obligation identity survived.
- **Guarantee 3 — Original Proof Preservation:** Original `ProofId` / `ObligationId`, proof digest/seal, operand identity, and N:1 proof multiplicity survive transformations intact across passes into emission/verification without loss, dropping, or reconstruction.

### 3.1 Explicit Three-Way Coverage Table

| System Layer / Component | Guarantee 1: Behavioral Equivalence | Guarantee 2: Reconstructed Provenance | Guarantee 3: Original Proof Preservation |
| --- | --- | --- | --- |
| **Rust Compiler Pipeline** (`fact_transport_inventory.md` at `280c23b9`; `21` `ObligationKind`, `12` `Justification`, `15` `Discharged`, `7` discard sites, R1–R10, J1–J9, G1–G6) | Enforces typed opcodes & ABI/DAG checks, but **no general translation validator** covers all `aegraph`/DP rewrites (`968` `other_live` transformations rewrite exact ops to target ops like `AddShiftedLeftI64` / `WrappingAddI64Immediate` without machine-checked semantic equivalence proofs across the rewrite). | **High for `G1–G6` / Replay:** `21,899` reachable occurrences audited via word/expression-tree replay in `exact-roles`, yet **81 unreachable**, **69 negative-difference**, **12 ambiguous**, and **44 CSE multiplicity drops** fail clean 1:1 provenance replay without external `DAGBYTES4` instrumentation (`mark-iv.tgz` covers only ARM64 `MaterializeI64`, `0` obligations). | **Partial / Severely Incomplete (`2 / 21` `ObligationKind` preserved):** Only `2/21` `ObligationKind` survive into `PSIOEVD\0` and downstream lowering; **`7` explicit discard sites** drop facts/obligations across Stage boundaries, causing **`21,980`** missing exact-op proof links (`16,683` DCE + `4,329` fold/id/zero + `968` live + `44` multiplicity drops + `12` ambiguous). |
| **Experimental Omega: Stage 06 (`check.omg`, `check_state.omg`)** (`worker-92` @ `cfa113d07ad`) | Checks all lowered `TerminalMachine` ops (`OP_ADD_TRAP`, `OP_MUL_TRAP`, `OP_CALL_INDIRECT`, etc.) at Stage 06; refuses unproved programs (`closed_verdict` in `check_state.omg:752`). | **Primary Prover:** Produces `CheckState` intervals (`val_lo`/`val_hi`/`val_known`), relational facts (`crel`), borrows, and `AssemblyProgress`/`LocalProgress` in `CheckState`. | **Exists only ephemerally in `CheckState` / `TerminalMachine.inst_contract`:** Stage 06 verifies `inst_contract[i]`, but `CheckState` is discarded by `publish.omg` at `06 -> 08` and is not serialized in `PSIOEVD\0`. |
| **Experimental Omega: `psi_opt.omg` (Stage 07)** + `recheck_opt_ir_prov` (`driver.omg:625`) | **Gaps in semantic equivalence:** (a) `try_pow2_strength_reduce` (`psi_opt.omg:1805–1835`, `1839–1879`) mutates `OP_MUL_TRAP` (`ARITH_EXACT`/`TRAP`) into `OP_SHL` (`ARITH_EXACT`) *without* verifying non-overflow in `try_rhs_const`/`try_lhs_const`; (b) `handle_cp` (`psi_opt.omg:2021–2024`) omits `OP_CALL_INDIRECT` from `clobbers_mem`; (c) CFG/SCCP/copy-prop mutate `ir.insts` directly. | **100% Reliant on Re-Check (`Firewall A`):** `driver.omg:625` calls `recheck_opt_ir_prov` (`check_machine` on optimized IR). By **Firewall A**, old Stage-06 verdicts MUST NOT be trusted across `psi_opt`; Stage 06 *re-proves* the rewritten IR from scratch. | **0% Preserved / Actively Corrupted on In-Place Edits:** `commit_fold` (`1921–1925`), `rewrite_to_copy` (`1901–1904`), and `chk_const_def` (`1879`) overwrite `ir.insts[idx]` *without* clearing or remapping `ir.inst_contract[idx]`, `src_tok`, or `ProofArena` references; CSE/copy-prop drops removed instruction identities without an origin list. |
| **Experimental Omega: `publish.omg` & `canonical_publish.omg` (Stage 08)** | N/A (serialization boundary only). | `PublishedBodyMeta` (`publish.omg`) drops `CheckState` tables entirely; downstream must re-extract ranges. | **`0` Seals in `PSIOEVD\0`:** `canonical_publish.omg:1655–1676` hardcodes a 48-byte `PSIOEVD\0` (`"PSIOEVD\0\x01\0\x8F\0"` + 32-byte `fp` + **`4` zero bytes = `0` evidence seals**). |
| **Experimental Omega: `psi-to-native` (`00_admit` + `aegraph_dp.omg` + `03_emit`)** | **Unchecked Post-Stage-06 Mutations:** `aegraph_dp.omg` (`2416–2501`), `range_strength_reduce.omg`, `range_ext_elision.omg`, and `if_convert_diamonds` mutate `TerminalMachine` *after* Stage 06 with **no Stage-06 re-verification**. `ae_rewrite_mul_to_shl` (`aegraph_ir_helpers.omg:130–189`) rewrites `OP_MUL_TRAP -> OP_SHL` (though range-guarded, no verified equivalence certificate). `verify_body.omg` checks structural well-formedness only, not rewrite soundness. | **Weak Ad-Hoc Reconstruction:** `value_ranges_extract.omg` reconstructs entry `MachineValueRanges` (`OP_READ` param + `OP_SIMD_SPLAT` + `VPMOVZXBW`, `aegraph_dp.omg:804–855`), per-block fresh `ae_init(g)` (`789`), discarding cross-block relations, borrows, linearity, and non-interval obligations. | **`0%` Preserved Across `aegraph_dp` & Emit:** `AeNode` (`aegraph_dp.omg:30–65`) stores only a single scalar `orig_val: u16; orig_inst: u16` (zeroed on synthetic `AE_OPAQUE`/`AE_CONST` nodes, `347`, `359`), keeps only `best_node` per `AeEClass`, and has **zero fields** for `ProofArena` conjunct IDs, `ObligationId`, digests, or multi-origin (`N:1`) lists across CSE/fusion/DCE. |

### 3.2 What the 968 Live Transformations + 19 Mutation Families Demand

1. **The `24` (`19` named + `5` extra) Mark IV mutations** prove that *post-hoc* provenance auditing fails silently whenever trace reconstruction omits: (a) **original declaration & value-id binding** (`false_match`, `final_id`, `prior_id`), (b) **signedness & literal bit-width** (`type_change`, `final_kind`, `visit_kind`, `constant`), (c) **completeness / zero-unaccounted diffs** (`absent`, `hidden`), (d) **1:1 vs synthetic-origin discrimination** (`scratch_index`, `scratch_value`), and (e) **acyclic bounded compaction maps** (`map_reg`, `map_writer`, `map_call`, `pre_map`, `move`, `duplicate`).
2. **The `968` live transformations, `44` same-computation drops, and `12` ambiguous deficits** demand that any proof-preserving IR carry **many-to-one (`N:1`) origin-to-proof bindings attached directly to IR operations**, invariant to operand commutation, CSE deduplication (`44` copies), expression duplication (`12` ambiguous subjects), DCE elimination (`16,683` dead proof-irrelevant ops vs live obligation-bearing ops), and target instruction selection (`AddShiftedLeftI64`, `WrappingAddI64Immediate`, `ShiftLeftI64Immediate`).

---

## 4. Can Original Proof Identities Survive Transformations Directly in `source/`?

### 4.1 Exact Loss Trace in Current Omega (`source/subsystems/compiler/`)

1. **`TerminalMachine` (`psi.omg`, `MAX_INSTS = 1024`, `MAX_VALS = 1024`):** Carries `inst_contract: [u64; 1024]` and `ProofArena` (`ContractConjunct`, `ContractFormation`, `ContractGroup`), but lacks an immutable, per-instance `OriginInstId` / `ProofRecord` ledger decoupled from mutable `ir.insts[i]` slots.
2. **Firewall A (`06 -> psi_opt.omg -> 06`):** `psi_opt.omg` mutates `ir.insts[idx]` in-place (`commit_fold` at `1921`, `rewrite_to_copy` at `1901`, `try_pow2_strength_reduce` at `1839`) while leaving `inst_contract[idx]` stale or orphaned, and `recheck_opt_ir_prov` (`driver.omg:625`) *must* re-verify from scratch because **Firewall A prohibits trusting pre-opt verdicts across arbitrary IR optimizations**.
   - **Rule for Firewall A:** Do **not** try to transport checked *verdicts* from pre-`psi_opt` Stage 06 across `psi_opt` to skip `recheck_opt_ir_prov`. Instead, `psi_opt` only needs (i) **Guarantee 1 fixes** (sound `OP_MUL_TRAP` range/shift legality, complete `OP_CALL_INDIRECT` clobber barrier in `handle_cp`) and (ii) **source-token / obligation-anchor remapping** so Stage-06 re-verification (`06_post`) generates authoritative checked identities *after* `psi_opt`.
3. **`publish.omg` (`06 -> 08`) & `canonical_publish.omg`:** Once `recheck_opt_ir_prov` passes, `06 -> 08` is the **semantic publication firewall**. Here:
   - `publish.omg` drops `CheckState` (`val_lo`/`val_hi`, obligations, proofs) cleanly.
   - `canonical_publish.omg:1655–1676` hardcodes `0` seals in `PSIOEVD\0`.
4. **`psi-to-native` (`00_admit -> 01_select (aegraph_dp.omg) -> 02_allocate -> 03_emit`):**
   - `ae_opt_block_core` (`aegraph_dp.omg:859–872`) builds a fresh `AeGraph` per block seeded only with `MachineValueRanges` (`804–855`).
   - `AeNode` (`30–65`) only tracks scalar `(orig_val: u16, orig_inst: u16)` (up to `MAX_INSTS=1024`). When `materialize_scalar_best` (`2416–2501`) commits `AE_OPAQUE`/`OP_CAST` (`2430`), `AE_CONST`/`OP_CONST_INT` (`2457`), `AE_SHL`/`OP_SHL` via `ae_rewrite_mul_to_shl` (`aegraph_ir_helpers.omg:130–189`), `AE_MADD`/`AE_MSUB` (`2479`), or `AE_ADD_SHIFTED_LEFT`/`AE_SHIFTED_ALU` (`2489`):
     - **Fused instructions (`MADD`, `AddShiftedLeft`):** multiple `OrigInst` nodes collapse into one winning `AeNode` (`best_node`), dropping the absorbed child `orig_inst`s and their `inst_contract`s.
     - **CSE / Equivalence-class merging (`44` `same-computation` / `12` `ambiguous`):** two identical operations merged into one `AeEClass` keep at most one `orig_inst` on the surviving `AeNode`; the second `orig_inst`'s identity vanishes.
     - **Strength reduction (`ExactMul -> SHL`, `ExactAdd -> WrappingAddI64Immediate`):** replacing `ir.insts[i]` changes the opcode to an unchecked/wrapping form (`ARITH_EXACT` / `OP_SHL` / `OP_ADD_WRAP`), silently severing the original checked `OP_MUL_TRAP`/`OP_ADD_TRAP` identity.
     - **Constant folding & DCE (`2,069` constants, `2,248` identities, `12` zeros, `16,683` dead):** deleting or folding an instruction leaves no disposition receipt (`Folded`, `IdentityElided`, `DeadZeroUse`), making it indistinguishable from an accidental proof drop (`absent` / `hidden`).

### 4.2 Architectural Proposal: Direct Proof-Identity Preservation Post-Stage-06 (`06 -> 08 -> Native 00..15`)

**Verdict:** Yes — original proof identities **can and should** survive directly across **`06_post -> 08 -> PSIOEVD\0 -> 00_admit -> 01_select (aegraph_dp.omg) -> 02_allocate -> 03_emit`** without reconstructing `ScopedValueRanges` or backward trace replay, while **Firewall A** (`06 -> psi_opt -> 06`) continues independent re-verification.

Because Omega compiles with bounded static/arena tables (`MAX_INSTS = 1024`, `MAX_BLOCKS = 512`), direct preservation fits cleanly into Omega's **additive zero-copy POD side-table discipline** (`AGENTS.md` / `compiler_pipeline_architecture.md`) using four minimal additions:

1. **Canonical Post-Stage-06 Proof Table & `PSIOEVD\0` Seals (Stage `06 -> 08`):**
   - Replace the hardcoded `0`-seal `PSIOEVD\0` stub in `canonical_publish.omg:1655–1676` with emitted `ProofSeal` records derived from `CheckState` / `TerminalMachine.inst_contract` after `recheck_opt_ir_prov`:
     - `ProofSeal [copy] { inst_idx: u16; obligation_kind: u8; arith_mode: u8; conjunct_id: u32; digest_lo: u64; subject_val0: u16; subject_val1: u16; }`
   - Every exact/checked op `i` in `[1..=ir.inst_count]` has a dense `1..N` immutable `ProofId` index in `[0..MAX_PROOFS]` (e.g., `MAX_PROOFS = 2048`) anchored by `digest_lo` (BLAKE3/SipHash of canonical semantic op + conjunct + type) and explicit `(subject_val0, subject_val1)` so even duplicate constants/subjects remain distinguishable (`ambiguous` `12` deficits eliminated).
2. **Additive `NativeProofLedger` Side-Table in `TargetProgram` (`00_admit -> 03_emit`):**
   - Instead of only `MachineValueRanges` + `admit_value_ranges` (`value_ranges_extract.omg`), `00_admit` populates a flat ZII-compatible ledger carried beside `TerminalMachine`. Crucially (per Challenger 6B, `review_6b_post_remediation.md` Area 6 §2), **provenance tags MUST NOT be conflated with behavioral-equivalence proofs**: live rewrites such as `ExactAdd -> WrappingAddI64Immediate` (`exact-roles/README.md:16, 40`) depend on Stage-06 non-overflow/non-trap side conditions, so recording a rewrite tag alone establishes **Guarantee 2 (Reconstructed Provenance)** rather than **Guarantee 1 (Behavioral Equivalence)** or **Guarantee 3 (Original Proof Preservation)** unless the lowered verifier discharges the original trap/overflow obligation on the rewritten form.
     - **Disposition codes (`PROOF_DISP_*`):**
       - `0 = UNACCOUNTED` (fail-closed!)
       - `1 = PRESERVED_1TO1` (surviving lowered op still directly executes the original checked semantics with matching trap/overflow domain)
       - `2 = REWRITTEN_PROVENANCE` (**Guarantee 2 only:** original `ProofId` + `rewrite_rule` tag attached to surviving `SelectedInstId` for provenance tracing—e.g., `ExactAdd -> AddShiftedLeftI64` or `WrappingAddI64Immediate`—without yet discharging the original trap/overflow side conditions on the lowered form)
       - `3 = REWRITTEN_DISCHARGED` (**Guarantee 1 + Guarantee 3:** original `ProofId` + `rewrite_rule` tag *plus* verified discharge of the Stage-06 non-trap/non-overflow side conditions and semantic equivalence on the rewritten form, e.g., `OP_MUL_TRAP -> OP_SHL` or `ExactAdd -> WrappingAddI64Immediate` verified by `verify_body.omg`)
       - `4 = FUSED_MULTI` (`N` original `ProofId`s attached via `(head, count)` / intrusive chain to one surviving fused op like `AE_MADD` / `AE_ADD_SHIFTED_LEFT`, closing the `44` same-computation multiplicity drops; promotes from Guarantee 2 to Guarantee 1+3 only when every absorbed obligation's non-trap condition is discharged on the fused sequence)
       - `5 = FOLDED_CONST_OR_IDENTITY` (`const`/`identity`/`zero` algebraic simplification with `const_word` / `copied_val` witness, closing all `2,069 + 2,248 + 12 = 4,329` fold/id cases cleanly)
       - `6 = DEAD_ELIMINATED` (verified `use_count == 0` and `is_pure_non_side_effecting`, accounting explicitly for all `16,683` DCE drops so `absent` / `hidden` cannot spoof DCE!).
   - Struct sketch (`~24` KiB fixed or arena-backed per function, zero `HashMap`/`BTreeMap`):
     ```omega
     public const MAX_PROOF_LINKS: u64 = 4096;

     public data ProofLink [copy] {
         proof_id: u16;        // 1..=proof_count from Stage 06 / PSIOEVD\0
         final_inst: u16;      // surviving Inst / SelectedInst slot (0 only if FOLDED/DEAD)
         disposition: u8;      // PROOF_DISP_* (0 fails verify_body!)
         rewrite_rule: u8;     // e.g., RULE_MUL_POW2_SHL, RULE_ADD_SHIFTED, RULE_CSE_MERGE
         next_for_inst: u16;   // intrusive linked list for N:1 multiplicity on final_inst!
     }
     ```
     With `inst_proof_head: [u16; 1024]` on `NativeProofLedger`, an instruction produced by CSE or fusion (`MADD`, `CopyI64`, `AddShiftedLeftI64`) holds a linked list of **all** original `proof_id`s (`N:1` multiplicity = `100%` preserved).
3. **`aegraph_dp.omg` (`AeNode` & `materialize_scalar_best`) Propagation Hook:**
   - Replace/augment `AeNode.orig_inst: u16` with `orig_inst_head: u16` indexing a `AeOriginNode { orig_inst: u16; next: u16; }` pool inside `AeGraph` (`ae_init` zeroes `AeGraph`):
     - **On ingestion (`ae_ingest`):** push `orig_inst = i` onto the node's origin list.
     - **On e-class union / CSE (`ae_merge` / duplicate e-node):** concatenate the absorbed `AeNode`'s `AeOriginNode` chain onto the canonical node's chain instead of discarding the duplicate `orig_inst`.
     - **On `materialize_scalar_best` (`2416–2501`):**
       - For `AE_OPAQUE`/`AE_CONST`/`AE_SHL`/`AE_MADD`/`AE_ADD_SHIFTED_LEFT`, transfer the winning node's `AeOriginNode` chain (plus absorbed child nodes on `AE_MADD`/`AE_ADD_SHIFTED_LEFT`) into `NativeProofLedger` with `PROOF_DISP_REWRITTEN_PROVENANCE` (upgradable to `PROOF_DISP_REWRITTEN_DISCHARGED` only once non-trap/non-overflow obligations are verified) or `PROOF_DISP_FUSED_MULTI` / `PROOF_DISP_FOLDED_CONST_OR_IDENTITY`.
       - For unreachable/eliminated nodes, run a single linear post-pass over `proof_id`s `[1..=proof_count]`: mark any remaining `UNACCOUNTED` pure unused proof `DEAD_ELIMINATED` iff `use_count == 0` and pure; **fail closed in `verify_body.omg` if any non-pure or still-referenced `ProofId` has `disposition == UNACCOUNTED`**.
4. **`verify_body.omg` & `regalloc_plan.omg` Closure Check (O(P + I), Zero Replay):**
   - `verify_body.omg` asserts:
     1. Every `proof_id in 1..=proof_count` has `disposition != 0` (`UNACCOUNTED`) — structurally impossible for `absent` or `hidden` to pass.
     2. Every `PRESERVED_1TO1` / `REWRITTEN_DISCHARGED` / `FUSED_MULTI` link points to a live non-erased instruction whose rewritten target form explicitly discharges the original Stage-06 trap/overflow obligations (while `REWRITTEN_PROVENANCE` is explicitly flagged as Guarantee-2 provenance only, never treated as Guarantee 1 equivalence or Guarantee 3 preservation).
     3. Register allocation (`regalloc_plan.omg`) only needs to remap `final_inst` across `DAGMAPINST1` compaction and verify any move/reload preserves operand identity (`final_scalar`).

### 4.3 Summary Comparison: Replay vs. Direct Proof-Identity Preservation

| Phenomenon in `exact-roles/` & `mark-iv.tgz` | Backward Word Replay (`exact-roles`) | Direct `NativeProofLedger` (`source/` Proposal) |
| --- | --- | --- |
| `16,683` dead exact ops | Marked `zero_reads`, `7,879` empty rewrites | Explicit `PROOF_DISP_DEAD_ELIMINATED` with `use_count == 0 && is_pure` check |
| `4,329` constant / identity / zero folds | External-path word evaluation fails on `81` unreachable & `19` unsigned neg | Explicit `PROOF_DISP_FOLDED_CONST_OR_IDENTITY` at exact rewrite site (CFG-reachability independent) |
| `968` live strength reductions & fusions | Missing from exact-op audit (`AddShiftedLeftI64`, `WrappingAddI64Immediate`, etc.) | Explicit `PROOF_DISP_REWRITTEN_PROVENANCE` (G2) / `REWRITTEN_DISCHARGED` (G1+G3 once trap/overflow obligation is discharged) / `FUSED_MULTI` |
| `44` same-computation CSE multiplicity drops | Lost by 1:1 survivor matching | Preserved `N:1` via `inst_proof_head[final_inst]` intrusive chain |
| `12` ambiguous duplicate-subject deficits | Unresolvable without disambiguating ID | Disambiguated natively by unique Stage-06 `proof_id` & `(subject_val0, subject_val1)` |
| `PSIOEVD\0` / `2/21` Rust vs `0` Omega seals | External instrumentation (`7,880` `DAGBYTES4` lines) | Native in-artifact `ProofSeal`s + `NativeProofLedger` (`verify_body.omg` O(P+I) closure) |
