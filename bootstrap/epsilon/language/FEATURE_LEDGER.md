# Epsilon feature ledger

Epsilon exists to provide the smallest solid language needed to write the full
Omega compiler closure `D` and run it in the Delta-written Epsilon evaluator.

[`../LANGUAGE.md`](../LANGUAGE.md) is the canonical Epsilon v1 specification.
This file records feature rationale and change control; it is neither a second
spec nor a vote by old samples. Add a feature to Epsilon only by explicitly
revising the spec when at least one of these holds:

1. the Epsilon-written Omega compiler closure `D` needs it;
2. implementing or compiling `D` cleanly needs it;
3. it substantially cuts total implementation or audit cost without weakening
   deterministic failure, resource, or safety guarantees.

## Retained baseline

- deterministic byte input and artifact/diagnostic output;
- explicit process exit and trap failure;
- finite nominal data, sums, records, fixed arrays, and bounded views, including
  zero-copy conversion from a place-valued fixed array to its full immutable
  view;
- zero-field records and positive fixed-array lengths, keeping target memory
  limits separate from language validity;
- profile-owned static-storage refusal with an exact or bounded test value
  instead of target-dependent type validity or arbitrary-precision source math;
- checked integer arithmetic sufficient for compiler indexing and layout;
- deterministic control flow, calls, and recursion with five locally checked
  block-exit effects, no reachability-dependent validity, and explicit resource
  limits;
- free machines and owner-qualified data methods whose required first parameter
  is the owning mutable instance; reserved `self` is that ordinary receiver
  binding, not a separate value model or static method mechanism;
- source handling sufficient to consume the package-resolved closure `D`;
- deterministic execution under the chosen evaluator profile.

## Not implied

Supporting an Omega feature in the compiler does not add that feature to
Epsilon. Helper techniques like paired-word math, layout records, checked
indexes, or provider tables can stay private implementation code. Epsilon does
not inherit Omega's proof language, dependent types, general boundary traits,
package system, optimizer, or runtime just because `D` compiles them for Omega.
Epsilon's closed `boundary trait Console` covers only the four fixed byte-I/O
operations in its spec.

## Decision method

For every proposed feature:

- cite the exact canonical compiler or `C` call site that needs it;
- compare adding an Epsilon language feature against a private helper;
- specify its resource limits and rejection errors;
- keep lower-stage semantics and mutation tests intact;
- remove the feature if its motivating code is removed.

The old Epsilon-to-Delta bridge and versioned native-publication matrix are
gone. Measure progress against the Delta-written Epsilon evaluator, exact
closure `D`, and Omega's `alpha_bootstrap` target—not private snapshot formats.
