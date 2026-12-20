# Drafts

Temporary investigations and implementation plans live here. Current language
rules belong in the specification; current stage ownership belongs in
[the compiler pipeline contract](../../source-rust/subsystems/compiler/README.md). Notes can explain those
rules but cannot override them. Proposals are not accepted contracts.

Keep useful constraints and unfinished dependencies, not another history of
rulings, old pass totals or completed migrations. Git retains previous versions.
Each draft states its purpose and deletion condition. Promote settled content
to its owner and delete redundant material. Execution status stays on
[TASKS.md](../../TASKS.md), not a second tracking system.

The groups below are not an exhaustive file inventory.

## Reference

- [Floating-point realization](reference/float_realization.md): selected plans,
  FMA admission, comparison custody and control-state envelopes; delete once
  each boundary has a permanent owner.
- [Bootstrap cost investigation](reference/bootstrap_cost_review.md): bounded
  construction feasibility and open decisions; delete when their owners hold
  the useful constraints.
- [Bootstrap-chain comparisons](reference/bootstrap_chain_alternatives.md):
  tradeoffs, not a replacement proposal; delete when no longer useful.
- [Cathedral alignment](reference/cathedral_alignment.md): cross-repository
  ownership and dependencies; delete when the owning tasks carry the map.
- [Learned optimization](reference/learned_optimization_policy.md): search
  hypotheses awaiting a measured customer, not product acceptance.
- [Proof-search reuse](reference/proof_search_cache.md): constraints on a measured
  in-memory experiment; no current instrumentation or hit rate is claimed.
- [Rust compiler completion](reference/rust_compiler_completion.md): six gates,
  existing test commands and four hosted runs; delete after closure, retaining
  maintained checks and the product's evidence with their owners.
- [Compiler parallelism](reference/compiler_parallelism.md): research hypotheses
  about work ownership and scheduling, not measured Omega speedups.

## Audits

An audit reports its recorded revision. Recheck a finding before treating it as
current. Retain unresolved evidence with its owning repair; completed history
belongs in Git rather than an enduring instruction to preserve old machinery.

- [Proposition surface retirement](audits/proposition_surface_retirement.md):
  drain the named surface and delete its inventory.

## Measurements

Compiler throughput and generated-code runtime benchmarks live in
[wiki/benchmarks/](../benchmarks/README.md), overwritten in place per host.
Only unpromoted optimizer evidence and historical qualification notes stay
under `wiki/drafts/measurements/`.

- [Optimizer promotion evidence](measurements/optimizer_promotion_evidence.md):
  incomplete candidate evidence, not approval or an automated gate.

## Designs

- [Compiler work ownership and bounded parallelism](designs/compiler_work_ownership.md)
  proposes stage-specific experiments and stopping conditions for the Rust
  compiler. Retire it when the measured decisions live with their owners.
- [Hot swap in an application](designs/component_hot_swap_authorship.md) follows an editor that owns its preview provider and keeps its ordinary Console calls on the Build-selected terminal.
- [Structured program entry](designs/structured_program_entry.md) shows the Build binding and startup code for a parameterless executable, a Linux/Windows CLI and a proposed Cathedral firmware entry. It also traces a typed IDE launch and mutable backing.
- [Build libraries and services](designs/build_library_and_service_inputs.md) compares parent-supplied imports, staged source, recorded inputs and live host delegation.
- [Required automatic discharge](designs/required_automatic_discharge.md):
  implement the proof floor and `--floor-only`, then delete the plan.
- [Translation coordinates](designs/translation_coordinate_space.md): interval
  projection and implementation limits; delete when its customer passes.
- [Named domain casts](designs/named_domain_casts.md): explicit accounting for
  qualifications; delete after the implementation and source migration.
- [Validation subjects](designs/validation_subjects.md): full subject checking and
  semantic dependency closure; delete after implementation.
- [Owning some packages](designs/owning_some_packages.md): hidden owned state,
  uniform representation and lifecycle; delete when the owning task closes.
- [Operation-record implementations](designs/operation_record_implementations.md):
  static selections and evidence in ordinary records; delete after migration.
- [Owned activations and typed replies](designs/owned_activations.md): retained
  execution custody, parking and replies; delete after delivery.
- [Check on the lowered form](designs/check_on_lowered_form.md): current checker
  architecture, obligation-coverage controls and lessons. There is no old-checker
  fallback or paused-work gate to revive.
- [Lowered type and value generics](designs/lowered_type_generics.md): rigid
  generic checking and evidence substitution; implementation stays with the
  checker task, not a superseded experiment pause.
- [Stage trust](designs/stage_trust.md): current distinctions between accepted
  judgments, seals, independent validation and receiving-host admission.
- [Operational markers and CLI](designs/operational_markers_and_cli.md): call-site
  markers and subsystem commands; delete on implementation closure.
- [Normalized call inventory](designs/normalized_call_inventory_unification.md):
  collapse duplicated forms without losing distinctions; delete after retirement.
- [SIMD architecture and enactment plan](designs/simd_architecture_plan.md):
  three-layer SIMD plan (checked ISA `asm`, safe per-architecture libraries, and `std::simd`-parity portable SIMD) with a Rust-parity win condition; delete once implemented and legacy pseudo-mnemonics are retired.
- [Codebase remediation and architecture plan](designs/codebase_remediation_plan.md):
  five-pillar plan covering `Psi 04`/Stage 05 `read/` and Rust additive side-table `Ast` rewrite, `place_transport`/`psi/semantics` compaction, `Native 07` spill scaling and Squalr codegen, `source/` monolith splits, and six-host ratchets; delete once exit criteria close.
- [Indexed erased linear custody and OS-decoupled core memory](designs/indexed_linear_custody_and_core_memory.md):
  architecture and migration plan for domain-parameterized `Each<Domain, Obligation>` over cancellative `Measure` algebras (`Quantity<Unit>`, `IntervalSet<Space>`), canonical protected `Region<AddressSpace, Access, Fill, base, length> in Backed` and `Resident<AddressSpace, Access, Value, addr>` with `ActiveAddressSpace`, generic `split_vacant` preservation, and pinned `initialize_in_place`/`borrow_pinned_mut`/`destroy_in_place`, single-seam acquisition/entry trust boundaries, moving library containers out of `omega::core`, and $O(1)$ interpreter windowed splits; delete once implementation and migration close.

Unresolved source choices belong in [OWNER_QUESTIONS.md](../../OWNER_QUESTIONS.md).
Missing implementation of a settled rule does not. A link from an active task
is not a reason to keep that draft's obsolete instructions authoritative.
