# Exploring learned optimization policy

These notes sketch possible future uses for Omega's discrete optimization
choices. For now, our only goal is keeping candidate generation, deterministic
selection, and independent validation separate. No ML model or training
framework is planned for the Rust compiler; any future work belongs to the
Omega-written compiler and needs its own measured justification. Delete this
note once a real workload justifies a proposal or the product compiler takes it
on.

Related spec: [optimization selection and validation](../../spec/build/optimizations.md).

## Motivation

Fixed heuristics can make poor choices on specific workloads. The open question
is whether learned ranking or bounded search improves generated code enough to
pay for training, evaluation, and compile time — without changing semantic rules
or making the baseline compiler depend on a model.

## Possible future investigation

One path is offline or opt-in build-time search over the validated candidate
interface, evaluated on a versioned corpus with separate training, evaluation,
and regression suites. Record a fixed, identity-bound decision rather than
calling a live oracle at runtime, and compare actual runtime speed, code size,
and compile time against the heuristic baseline (matching heuristic labels is
not a quality metric).

A learned cost model over typed operation/state graphs could rank candidates
before running expensive measurements. Whether graph features actually predict
cost better is an empirical question, not a consequence of semantic soundness.
Richer policy APIs, graph-model inputs, and workload specialization or
multiversioning are future ideas, not current compiler contracts; any design
must keep exact candidate admission, reproducibility, resource bounds, and
component publication intact.

## Alternatives and research questions

Keep deterministic heuristics unless measurements show real gains. Bounded
model-free search can test the workload and evaluation pipeline first, without
assuming one global oracle should replace every local pass decision.

Open questions include which workloads and metrics justify the effort, how much
checking candidates costs at search scale, and where to draw the line between
high-level and target-specific features. The cost model's role is fixed: it only
ranks valid choices and never replaces validation, and arbitrary model-invented
rewrites are out of bounds.

## Identity of specialized variants

The publication contract already defines how workload-specialized or
multiversioned bodies handle identity, deduplication, and live replacement:

- **Slot identity is unchanged.** Under
  [component publication](../../spec/build/component_publication.md), slot
  identity is the exact closed requirement application, never a build
  generation. Choosing a variant is a binding choice inside one slot, not a new
  slot: the specialized body satisfies the same requirement as the original.
- **Body identity is distinct.** Each variant is its own generated body with its
  own content hash, semantic identity, and byte-bound verification evidence — it
  cannot reuse the unspecialized body's receipts.
- **Deduplication is exact.** Only byte-identical bodies deduplicate. Folding
  two different variants together (or merging a variant with the unspecialized
  body) would swap semantic subjects and is forbidden; shared storage inside one
  variant is an implementation detail, not shared identity.
- **Replacement is ordinary.** A variant enters like any other candidate, inside
  the slot's frozen replacement envelope (imports, authority, compatibility and
  observation profile, target semantics, resource caps, execution modes, and
  continuity). Specialization never widens the envelope or grants extra rights.
- **The decision is identity-bound.** Reproducibility requires recording the
  specialization choice in the build inputs so rebuilding reproduces the same
  variant identity and exposes any substitution.
