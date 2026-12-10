# Psi admission and interpreter preparation

Psi consumers reuse the checked judgments produced by a trusted compiler.
Interpretation keeps concrete operation checks, while native compilation
requires trusted input. The
[product decision](../../spec/terminal-psi/product.md#publication-and-separate-consumption)
replaces re-proving on the receiver with explicit host trust and a separately
audited path for untrusted interpretation. All five steps below, guest discard,
contained interpretation in the embedding, and standalone CLI directory grants
on Linux and Windows have landed; see the
[containment audit](psi_containment_audit.md#remaining) for the remaining macOS
mapped-filesystem adapter.

## Existing implementation and scope

Steps 1 through 5 have landed. A host can discard a faulted, stopped, or waiting
guest via the embedding's four-step sequence, or run an untrusted artifact
through `psi_authorization::admit_contained_interpretation` and
`TerminalProgram::admit_contained`. The
[containment audit](psi_containment_audit.md) reviews each binding and lists
what remains.

Decoding tags a closed module as received, and `TerminalProgram::borrow` and
`retain` refuse received code. Received Psi runs only through
`TerminalProgram::admit`, `retain_authorized`, or
`TerminalExecution::start_artifact`, each requiring the host's
`AuthorizedTerminalArtifact`. Only `psi_authorization::authorize_terminal_artifact`
creates an executable copy of received bytes; the old `TerminalProgram::load`
and `load_envelope` APIs are gone.

CLI inspection caps inputs at 64 MiB, and shared decoders bound item counts
against remaining bytes while capping nesting depth and string length.
`terminal_wire::PsiLoadLimits` holds the host's optional size cap and a single
work budget. `CanonicalTerminalArtifact::from_bytes_within` and
`ClosedTerminalModule::from_semantic_bytes_within` enforce the size cap before
reading and charge parsing, section re-encoding, structural validation, and
(at authorization) execution preparation to one `LoadAccount` before each phase
runs. Exceeding either limit returns `CodecError::InputTooLarge` or
`LoadWorkExhausted` — a resource refusal distinct from malformed input.
Canonical decoding still validates module foundations, identity shapes, and
theorem citations. The checker replays needed for execution (structural
memberships, external-completion providers, and dynamic view results) run once
in `terminal_wire::sealing::prepare_received_execution` during authorization, so
inspection skips them and every executed received module runs them.

Reference contracts and boundary normal qualifications no longer repeat
declaration-level checks during execution. An admitted program computes
`terminal_semantics::IntrinsicMemberships` once for its exact declaration view
(including layout and scalar-geometry replacements), and dispatch queries it via
indexed type and domain lookups. Likewise, each `WriteOnlyPrimitiveStore` uses a
precomputed plan of its destination's declared root, scalar restriction, and
UTF-8 check instead of recomputing them on every store — while still checking
each stored value against that restriction at runtime. Owned-value claim checks
use a precomputed `ClaimRoster` instead of sorting and classifying every type on
each owned argument, and shared path walks binary-search declarations. Other
dispatch paths still scan type and place tables repeatedly. Runtime checks of an
actual value against its predicate are separate from static lookup and must
remain intact.

Keep the local proof kernel, its source-checking and interpreter uses, and the
current proof evidence codec. Proof-term tags 5/6, indexed theorem rows, and
`PSICORE` remain canonically encoded, though they grant no admission authority.
This work does not retire the codec or add a receiver theorem prover, proof
sidecar, or guarded native backend. Remaining kernel integration for source
automation is separate from artifact admission.

## Implementation work

1. **Enforce host trust at execution entries.** Require host authorization tied
   to the exact artifact digest and producer at all public execution APIs,
   including embeddings and caller-supplied modules. Keep reuse of trusted
   immutable internal products. Inspection needs no authorization, and identity
   fields alone never grant trust. Native optimization and lowering require
   trusted input.

2. **Separate inspection from execution preparation.** Keep canonical decoding
   and structural validation usable without trust. Move execution-only
   descriptor and entailment checks into authorized preparation. Reuse computed
   results instead of redoing them at decode, preparation, and dispatch, while
   continuing to reject invalid references, counts, shapes, and encodings.

3. **Bound shared loading.** Enforce host input size limits in every shared
   external loader, including envelope paths, alongside length, count, nesting,
   and string caps. Charge decoding, re-encoding, validation, and preparation
   (including expensive descriptor and entailment work) to one aggregate budget.
   Keep work exhaustion distinct from malformed input and unsupported semantics.
   Do not charge producer-side proof search or rediscover source theorems.

4. **Prepare operation plans once.** Cache static restrictions, descriptor
   results, and dense indexed lookups on the immutable prepared program, keyed
   by exact operation, type, path, domain, qualification, layout, and
   installation inputs. Reuse decode results only when those keys match.
   Repeated dispatch must do no proof search or full-table declaration scans.
   Keep runtime predicate checks and operation safety checks under accounted
   work limits — a prepared restriction never validates a future stored value.

5. **Audit containment before enabling untrusted execution.** Cover CLI and
   embedding paths, forged facts/qualifications/handles, stale and
   cross-instance access, provider permissions and quotas, faults, budget
   exhaustion, pending I/O, and teardown. Host adapters must check their
   assumptions dynamically or deny the call. When discarding a guest, stop
   execution, request cancellation, reclaim only safe storage, drain late
   completions for settlement, and never resume the guest. Keep provider-held
   storage retained and charged until its obligations settle, even if the
   provider does not cooperate.

## Acceptance

Extend existing codec, interpreter, embedding, and performance test suites:

- Trusted exact artifacts run; missing, mismatched, or forged trust cannot
  authorize execution or native lowering. Inspection works without trust.
- Current proof-bearing encodings round-trip canonically without granting trust.
  Existing local kernel and source proof tests keep their behavior.
- Emit a valid artifact within the caller's output quota, load it under an
  admitting host budget, and verify a resource refusal under a smaller size cap.
  Shared loaders reject malformed and deeply nested inputs before allocating
  unsafely. Structurally valid adversarial inputs hit the aggregate work budget
  with a distinct exhaustion error.
- Inspection skips execution-only analysis while keeping structural checks.
  Execution preparation reuses applicable results once, and changing layout,
  domain, path, or installation invalidates the affected plan.
- A refinement-heavy loop does no declaration-level proof search or full-table
  scans per dispatch. Invalid stored values still fail runtime checks, and
  forged facts never bypass bounds, liveness, or permission checks.
- Benchmark both time to first instruction and steady-state throughput before
  and after on a refinement-heavy workload and a small script linked to a large
  declaration catalog. Report preparation and runtime costs separately; claim no
  speedup without numbers and add no product telemetry just for this check.
- Before turning on untrusted execution, test denied host access, forged and
  cross-instance handles, work exhaustion, and late completions after discard.
  Verify no premature buffer reuse, duplicate host effects, or resumed discarded
  guests, and confirm uncooperative providers keep their outstanding storage
  retained and charged.

The [inductive profile](../../spec/proofs/inductive_profile.md) governs mutual,
nested, and indexed families. Kernel checks already reject K/UIP, identity eta,
function extensionality, and equality reflection. Open-carrier transport needs
no separate rule because identity elimination already ranges over any type
variable, and polymorphic identity needs no storage receipt because the
receiving kernel checks the citation directly. Keep native and interpreted
tests passing for
`samples/cli/facts/{closed_integer_bound,negated_mathematical_order,source_indexed_*,erased_reference_contract}`
and `proofs/quotient_*`. This document does not mark those implementations done.

## Separate tooling work

The [named stage-validator options](../../spec/build/command_line.md#independent-stage-validators)
are verified under [Rust compiler completion](../reference/rust_compiler_completion.md#release-matrix).
They run compiler stages and report exact coverage, without granting producer
trust or proving full source-to-executable equivalence. They introduce no
assurance profile.
