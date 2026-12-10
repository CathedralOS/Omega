# Reusing proof search

Performance hypothesis, not a selected design or implementation claim. Caching
derivations only pays off when a measured workload repeats expensive proof
search and keeping the derivation is cheaper than re-searching it.

[Compiler storage](../../spec/build/compiler_storage.md) allows in-memory reuse
within one build, never a persistent on-disk cache. Published artifacts use a
separate admission contract.

## Constraints on an experiment

Store the full proposition, subjects, selected laws, assumptions, and
substitutions with any cached derivation — a cached pass flag or matching
display string is not proof. Every receiving obligation still goes through
normal proof admission with evidence proving that exact goal.

Canonical identity must never depend on search budget or which laws search
happens to find, and dependency changes must invalidate affected entries. Also
note that keying a cache by proof term identifies a stored derivation without
explaining how to look it up from a new goal.

Measure duplicate search, memory cost, lookup overhead, and re-verification
cost before picking data structures: sharing a large proof can save allocation
while rechecking it stays slow. This hypothesis dictates no container, artifact
format, or source change.

[Published judgments](../../spec/terminal-psi/product.md#publication-and-separate-consumption)
are separate: host authorization lets a consumer trust a producer's exact
judgment without re-proving or replaying proof evidence records, whereas an in-process
cache lookup grants no such trust. Evaluation reuse also preserves
[logical accounting](../../spec/language/evaluation.md).

This note claims no existing instrumentation, cache, or hit rate; old
measurements belong in Git. Delete it once a measured fix owns the work or the
idea is dropped.
