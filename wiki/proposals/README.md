# Proposals

Concrete proposed changes live here, separate from the ratified specification.
Each states the problem, proposed behavior, alternatives, and open questions.
Accepted proposals move into the spec; this directory never defines active
rules.

## Naming and lifecycle

Name files `NNNN_short_descriptive_name.md`, starting at `0000`. The ID is an
identifier, not priority or acceptance order; pre-release cleanup may renumber
IDs if all links update together. The next available ID is **0004**; increment
it when adding a proposal.

Each proposal lists its status, affected spec sections, concrete problem,
proposed behavior, considered alternatives, open questions, and acceptance
criteria. Code snippets are candidates, not documentation — keep uncertainty
explicit, since a detailed design or neat syntax is not approval. File owner
decisions in [OWNER_QUESTIONS.md](../../OWNER_QUESTIONS.md) linking back here
rather than duplicating the design.

Acceptance requires an explicit owner ruling. In the same sweep, update the
spec and guide, add scoped implementation tasks, update links, and delete the
proposal (Git keeps history). If acceptance is revoked, move it back here and
strip ratified examples and implementation mandates; no subset stays accepted
without an explicit ruling. Unaccepted proposals never block the task board.
Keep this process in-repo without a separate review tool or decision ledger.

## Open proposals

- [0000: Anonymous machines and captured environments](0000_anonymous_machines.md):
  compares simple explicit-capture lambdas against full generic, stateful,
  contract-bearing anonymous machines (draft, unaccepted).
- [0001: Initializer-based local type inference](0001_initializer_local_type_inference.md):
  infers local types already fixed by their initializer without numeric
  defaults, lookahead inference, or implicit mutable borrows (draft, unaccepted).
- [0002: Checked process-lifetime mutable static storage](0002_checked_static_mutable_storage.md):
  compares keeping mutable globals banned against `reaches`-gated static
  providers and checked `static mutable` declarations (draft, unaccepted).
- [0003: Chi structured pre-Psi IR for proof-checked code generation](0003_chi_pre_psi_ir.md):
  proposes a structured, typed pre-lowering ingress feeding shared Stage 05
  obligation generation and Stage 06 checking, decoupled from executable
  installation and bootstrap (draft, unaccepted).

Temporary working notes belong in [drafts/](../drafts/README.md).
