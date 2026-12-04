# Producer/checker decision-sharing audit

Historical snapshot of the cited commit; superseded gates, formats, and checker
names below are not active tasks. See
[verification placement](../../../source-rust/subsystems/compiler/README.md#verification-placement)
and [current task board](../../../TASKS.md) for current rules.

This audit lists every boundary where a producer-written decision, annotation,
or record reaches a checker or consumer that must not trust it. It covers the
`PRODUCER-CHECKER-*` cluster (BOUNDARY-AUDIT, DECISION-SEPARATION,
DECISION-SHARING-AUDIT, SHARING-AUDIT). Delete this file once that cluster
closes and a permanent spec section owns the table.

Checked at `12dea522b2` (2026-09-20, Linux x86_64) by inspecting the code and
existing negative tests; every live seam already had a pinned rejection test.
Rows for deleted code are omitted. Verdicts:

- **Re-derived** — the checker recomputes the claim from raw inputs; the
  producer's row is advisory only.
- **Bound** — the consumer accepts the value only under an exact identity match
  the producer cannot widen (comparison digest, subject hash, or profile entry).
- **Informational** — stored for humans or audits; nothing turns it into
  authority.

## Surfaces

| Producer writes | Consumer | Mechanism | Verdict |
|---|---|---|---|
| Lock `decisions` section (`omega-policy-decisions` v2 document) | Later lock readers / resume | `HistoricalPackagePolicyDecisions` keys to `source_subject`; `PackageLockTarget::from_policies` rejects `DecisionSourceMismatch`; readers do only budget accounting and `inspect_packages` reporting, never granting authority | Informational + Bound |
| Review decision document (`decision ... pending` tokens) | `recover_package_policy_review` | Re-renders the template from *fresh* `changes`; every non-`decision` line must match byte-for-byte (`ChangedFindings`), `comparison` must match the fresh fingerprint, and `resolve_package_policy_decisions` binds each choice to a required subject (`WrongComparison`, `UnknownSubject`, `NonBlockingChange`, `DuplicateComparisonSubject`, `MissingDecision`, `TooManyDecisions`) | Bound |
| Component description (rosters, exports, realization rows, ownership) | `verify_component` | "The description is trusted for nothing": re-decodes and rebuilds the subject instead of trusting fields, runs terminal verification under the *consumer-supplied* admission profile, and re-derives every module-evident row | Re-derived |
| Admission evidence (site, evidence identity, profile decision id) | `verify_obligation` | Accepts only if the exact triple exists in the receiver's `AdmissionProfile` acceptances — receiver state, not producer claims | Bound |
| Retained-artifact replay parts (selected plans, digests, ownership) | `RetainedNativeArtifact::from_replayed_parts` and sibling rejoin checks | Fails closed on substituted or mismatched producer IDs ("native artifact nearest-FMA does not rejoin one exact selected provider plan"); every retained row must match one authority row | Re-derived |

## Findings

1. **No boundary turns a saved decision into authority.** Lock policy decisions
   are history only: capture checks exact subject and comparison, recovery
   checks framing and source binding, and resolution always checks the *fresh*
   comparison fingerprint. Stale documents fail (`review/decision/document.rs`:
   wrong-comparison and `ChangedFindings` tests).
2. **A recorded `reject` can never publish.** `capture_policy` logs rejections
   as history; "merely recording one cannot permit its publication"
   (`lock/decisions/mod.rs`).
3. **The receiver always picks the policy.** Package decisions, component
   verification profiles, and proof `AdmissionProfile` all come from the
   consumer; no producer annotation narrows checking.

## Residual notes (not defects)

- `HistoricalPackagePolicyDecisions.comparison` is informational only and not
  bound to sibling policy rows on recovery. That is safe for budget and
  inspection reads; any future authority consumer must bind it to
  `changes.fingerprint()` like `resolve`.
- A future proof cache (`proof_search_cache.md`) would add a new surface, and
  already requires independent re-checking before reusing any cached hit.

## Pinning tests

- `packages/package-manager` — `review/decision/{mod,document}.rs`
  (`WrongComparison`, `ChangedFindings`, `UnknownSubject`,
  `NonBlockingChange`), `lock/` (`DecisionSourceMismatch`).
