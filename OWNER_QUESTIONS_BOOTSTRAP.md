# Bootstrap Owner Questions

Only the owner answers, closes, removes or rewrites question entries. Agents may
add unresolved questions and report research without treating their recommendation
as a ruling. Use consecutive question numbers as queue positions and a stable
named decision for durable references, as in [OWNER_QUESTIONS.md](OWNER_QUESTIONS.md).

The [bootstrap mandate](bootstrap/MINIMIZATION.md) delegates architecture, stage
count, internal representations, execution targets, documented acceleration,
lifting arbitrary private capacity limits, shrinking Stage-0 proof-checker
bloat, and simplifying `source/` to stay within the self-host subset. These do
not require approval merely because they differ from the interpreted variant.
Formal bootstrap correctness certificates are outside current acceptance.
Product Omega semantics remain required in Stage 1+ (`omega0`, `omega`, and the
Rust comparator).

**Mandatory escalations (not delegated):**
- Any proposal to **widen `bootstrap/omega/SUBSET.md`**, add new Omega language
  features to `bootstrap/omega/compiler/`, or add static proof, bounds,
  termination, or borrow checking machinery in Epsilon.
- Unresolved changes to required product semantics, trust claims, or the
  bootstrap goal itself.

Each entry names the concrete compiler customer, contracts that
leave the issue unresolved, available evidence (distinguishing measurements from
hypotheses, including why refactoring `source/` within the frozen subset does
not suffice), alternatives, recommendation and work dependent on the answer.
Continue independent work while answers are pending. Do not convert a failed
experiment or private capacity limit into an owner question without first
investigating the mechanism and authorized remedies.

## Open questions

None currently recorded.
