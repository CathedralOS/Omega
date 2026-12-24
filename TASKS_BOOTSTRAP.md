# Bootstrap tasks

The owner's [bootstrap mandate](bootstrap/MINIMIZATION.md) governs this board.
Build competing peer variants until each builds the Omega compiler and
reproduces self-compilation; none is chosen during exploration. Architecture,
stage count, lifting arbitrary capacity limits, shrinking Stage-0 checker bloat,
and explicit acceleration are left to the agents. Product Omega's required
semantics remain binding in Stage 1+ (`omega0`, `omega`, and the Rust
comparator); state each result's trust assumptions.

The **bootstrap compiler** (Stage 0) first builds the **Omega compiler**
(Stage 1 `omega0`). The OMEGA-D/OMEGA-C task IDs and artifact filenames stay;
their letters name historical subjects, not public names. Stage 0 is
**check-light**: it performs sound parsing, resolution, layout, and Alpha
lowering for the frozen [self-host subset](bootstrap/omega/SUBSET.md) without
duplicating Omega's static proof, bounds, termination, or borrow checkers.
Stage 1 (`omega0`) enforces full Omega proof and safety rules when compiling
the unmodified product closure and running its negative rejection suites.
Formal correctness certificates are optional future work and do not block
construction.

**Stage-0 feature freeze:** Adding new Omega language features, proof checkers,
or `SUBSET.md` widenings to `bootstrap/omega/compiler/` is **design-blocked**
and requires an explicit owner ruling in
[OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md). Simplify
`source/` (especially keeping `source/application/alpha_main.omg` isolated from
hosted-only `PageStorage`/`PageBuffer`/generic declarations) instead of
widening Epsilon.

Keep each implementation under its language. Record which interpreter or
compiler a route uses at each step and where the resulting program runs.
Tie comparisons to the actual consuming compilers, source revisions,
resource profiles and observations. A one- or two-day cold run may be
acceptable; a timeout means the run did not finish, not that the program is
wrong. Document failed experiments and fixes tried before retiring them. Do not
stop at a prototype of a viable path.

Record real changes outside the mandate in
[OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md). Do not escalate
ordinary authorized engineering or reopen settled Omega semantics to avoid
implementing them. Keep working while a question is open.

## Active peer construction work

- **INTERPRETED-CONSTRUCTION.** (new-scope) Exercise the interpreted route, verify the
  stage identities against their consumers and complete one run on actual
  Omega compiler input. Carry missing coverage and
  shared execution-cost fixes through to the successor. Identity checks alone do
  not show the compiler runs.
- **COMPILED-CONSTRUCTION.** (new-scope) Take the compiled route to building
  the Omega compiler from its own source, with reproducible rebuilds. Measure
  total implementation, audit, cold and development costs against the same
  required behavior as the other peers.
- **OMEGA-COMPILER-CONSTRUCTION.** (new-scope) Finish the Omega-written compiler
  through source checking, portable lowering and target emission, judged by its
  own sources and end-to-end program behavior. The Rust compiler is a
  comparator, not a hidden construction stage. Extend the shared
  [Alpha target](source/subsystems/compiler/psi-to-code/targets/isa-alpha/) beyond
  standalone scalar applications to package builds, aggregate values and the
  runtime services used by the product compiler. Exercise the same
  accepted and rejected sources on Alpha and the hosted targets.
- **INDEPENDENT-CONSTRUCTION.** (new-scope) Develop the standalone route from the
  [native Gamma backend](bootstrap/gamma/compiler/linux_x86_64/native.gamma) and
  [Epsilon-to-Delta compiler](bootstrap/epsilon/compiler/), using an actual
  successor compiler as its first customer. Document its seed and compare
  implementation, review and execution costs with the other paths. If viable, carry it through the Omega
  compiler and its reproducible self-rebuild; stage count and native versus VM
  output are engineering choices.

The tasks below detail unfinished work on the interpreted variant and the
product. Listing them gives that variant no priority over the other routes.

<a id="p4---epsilon-to-omega-and-self-hosting"></a>

## Interpreted variant and Omega self-hosting

- **OMEGA-D.** Trim and finish the Epsilon sources listed in
  `bootstrap/omega/compiler/omega_compiler.epsilon.sources` as a compact,
  check-light Stage-0 bootstrap compiler following the frozen
  [self-host subset contract](bootstrap/omega/SUBSET.md) (clawing back
  redundant static proof/bounds/termination/borrow checkers in Epsilon, lifting
  arbitrary Stage-0 capacity limits, and keeping `source/application/alpha_main.omg`
  isolated from hosted-only full-Omega facilities). Any widening of
  `bootstrap/omega` language coverage requires an owner ruling in
  [OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md). Slow
  interpreted execution is fine when feasible.

  - Complete semantic admission for the [owner inputs](wiki/spec/build/compiler_request.md#subject-fieldtag-table)
    with **MODULE-NAMESPACE-RESOLUTION** in `TASKS.md`. Bind D's verified graph
    to the same admitted toolchain revisions and content digest as C before
    publishing a standalone product. Keep the coverage refusal until then.
  - Continue from the [source-to-executable gate](tests/bootstrap/interpreted/omega-executable/README.md)
    and `bootstrap/omega/compiler/scalar_compilation.epsilon`: extend parsed
    scalar operations and checked call and state sequencing through the existing
    Alpha emitter. Keep the changed-source, entry-selection, invalid-body and
    no-partial-output controls as the path grows; do not replace the gate with
    hand-built tapes or shape-specific source recognizers. Its diagnostic
    scalar entry adapter is neither package/Build admission nor the final
    ProgramEntry contract; replace it through the real request and target route,
    keeping execution of the emitted bytes as the outer acceptance check.
  Acceptance: interpreted D compiles the exact Omega C closure for its ordinary
  `alpha_bootstrap` target and produces `omega0_compiler_bytecode.tape`.
  Cover the application command domains and host providers outside the
  guarded subset. This depends on OMEGA-COMPILER-CONSTRUCTION above.
  Rust Alpha emission is not a dependency: the reference compiler may report
  that selected operation as not implemented, per the
  [bootstrap contract](bootstrap/CONTRACT.md#selected-execution-chain).

- **OMEGA-C.** Once the product source and bootstrap compiler are ready, compile
  the [hosted compiler](source/application/build.omg) selected by
  [product.omg](source/application/product.omg) with D, then with `omega0`.
  Both generations must use the same product sources and Alpha target.
  Acceptance: `D -> C/omega0 -> C/omega` is deterministic, `omega` recompiles
  C under the same source/target profile, and shared product suites pass.
  For the final optimized Omega-to-Omega rebuild, pin the selected optimization
  rules along with the source, target and providers. Have the resulting Omega
  compiler rebuild that same input and reproduce the optimized compiler bytes.
  Run the same accepted and rejected product cases through both compiler
  generations and compare observable results. A construction-tape fixed point
  without recorded rule selections establishes reproducibility for that
  construction profile only.

## P5 - Audited chain closure

- **CHAIN-MANIFEST.** Record the remaining self-hosted compiler tapes, stated
  trust assumptions and kept research certificates in edge-owned records and
  shared `tools/bootstrap/` scripts. Source sets, seed and evaluator
  artifacts, request entries and gate drivers already have exact bindings; keep
  their `*_env.sh` materializers and `tests/bootstrap/interpreted/*-identity.sh` refusal
  controls instead of adding another binding scheme.

  Missing: the `omega0` and `omega` tapes from OMEGA-C, and construction
  records as each variant closes. Each binding must tie together the
  exact source set, artifact, semantics, resource and observation profile,
  construction evidence and stated assumptions before the consuming gate runs.
  Identity-only tests are not execution or proof evidence.

  Acceptance: a reviewer can follow each dependency to the audited root without
  taking hashes, successful runs or producer assertions as proofs. Keep only
  plumbing that has an exact consumer under
  [whole-chain minimization](bootstrap/MINIMIZATION.md#retention-test).
  OFFLINE-REBUILD owns complete blank-host reconstruction.

- **OFFLINE-REBUILD.** Close `tests/bootstrap/interpreted/` reconstruction from the audited
  Alpha seed and repository-owned bytes on supported hosts. On this route,
  Rust/Python development compilers and network downloads are not semantic
  stages. Accelerated variants state those dependencies separately and do not
  claim this cold rebuild. State all assumptions and leave out retired rungs.

  Reuse the existing identity, source-set and hygiene gates and seed execution
  routes. Linux x86-64 has a selected native seed and runs the lower rungs.
  Windows PE runs under Wine do not validate a Windows host.

  Remaining:
  - Complete the chain beyond interpreted D once OMEGA-D, OMEGA-C and their
    executable construction obligations close, then reconstruct/check it on a blank supported
    host without unavailable-host success or a hidden substitute authority.

  Acceptance is the complete offline self-host chain, not another passing
  subset or a mix of incompatible source and profile pins. Formal proof
  certificates are not prerequisites for this construction milestone.

## Optional proof research: first complete encoding proof

This research is outside current construction acceptance; its proof claims
hold only once the checks below pass. Never schedule it as a prerequisite for a
runnable bootstrap chain.

- **GAMMA-DERIVATION-CHECKER.** Close the first artifact-specific encoding proof
  with the ordinary-Gamma [checker](tests/bootstrap/proofs/checker/CHECKING.md) and
  [Beta definitions](tests/bootstrap/proofs/beta_encoding/README.md). Follow the
  [full acceptance](tests/bootstrap/proofs/beta_encoding/ACCEPTANCE.md), not a smaller
  batch: the subject is the whole historical Gamma evaluator's raw Beta source
  and stored Alpha tape at
  `d19361fe4deae73e1b488a940a872fec1ed885cb`, with independently reconstructed proposition
  `encode_Beta(S, 0x4000000, 0xfffffc) = Success(T)`.
  It neither certifies the current evaluator nor gates bootstrap construction.

  Status: the full untrusted derivation and source-owned theory exist; full
  checking and mutation acceptance do not. The
  2026-09-27 macOS arm64 evaluator run hit the 43200 s host timeout without
  `Checked`; see `wiki/drafts/measurements/gamma_beta_encoding_check.md`.
  The 135,485,028-byte request fits the selected 136,314,880-byte admission
  bound; `implementation/comparison/session.gamma` uses the selected 2^26
  shared work bound. Exercise these limits; they are not new blockers.
  Reuse the joint evaluator and storage limits in
  [CHECKING.md](tests/bootstrap/proofs/checker/CHECKING.md#complete-generic-execution-provision)
  and [PROFILE.md](tests/bootstrap/proofs/beta_encoding/PROFILE.md); do not revive the
  retired small request limit or add a second work allowance.

  Remaining:
  - Produce the complete certificate through the selected evaluator chain from
    the source-owned definitions. `tests/bootstrap/proofs/beta-encoding-theory/run.sh
    --full-subject` only reproduces and measures host-stepper output.
  - Run `tests/bootstrap/proofs/beta-encoding-check/run.sh` against the current pinned
    checker on supported native seeds. Require the exact `Checked` observation
    for 3,182,974 rows within the selected provision, record actual time/storage,
    then execute the full-subject mutation controls. A timeout, reference-VM
    result or partial run does not count.
  - Preserve the retained-role census and justify every remaining checker rule,
    definition and admission against this subject. Remove unjustified helpers;
    totality cases and owner-fixed rules need not occur in this derivation. Reuse
    the existing census, not a new inventory task.

  The chosen route to admission is more native backing, not a new composition
  rule. The [encoder candidate continuation condition](tests/bootstrap/proofs/beta_encoding/ENCODER_CANDIDATE.md#continuation-condition)
  still governs that separate experiment. Use the provisioned macOS arm64
  seed's 128 GiB extent; other supported seeds are unaffected.

  Acceptance: full evidence checks under the exact
  [result/resource profile](tests/bootstrap/proofs/checker/FORMAT.md), with measured
  bytes, storage, depth and time. Malformed, cyclic, missing-premise,
  wrong-subject, wrong-rule and exhausted requests must not be accepted. State
  the limit: encoding equality does not prove evaluator semantics.
  No proof search, producer-selected root, trusted assembler primitive or
  general-purpose checker extension.
