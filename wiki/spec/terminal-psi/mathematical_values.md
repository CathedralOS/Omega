# Mathematical proof values

These are proof-only denotations — not runtime values or source syntax — that support [fact validity](fact_validity.md).

The bounded vocabularies below interpret into the shared [foundation](../proofs/foundation.md) and [native inductive profile](../proofs/inductive_profile.md) rather than forming a separate calculus. Keep exact declaration/encoding correspondence and assumed-law dependencies; a well-formed encoded term does not by itself prove it matches the artifact's required question.

Publication preserves these semantic values, types, definitions, and subjects. Reusing proved mathematical judgments follows [Psi admission](product.md#publication-and-separate-consumption). Existing certificate encodings remain canonical data that confer no truth or execution authority just by being present, and receipt needs neither theorem search nor kernel replay.

## Integer terms

```text
IntegerMathTerm =
    MathValue(source carrier, value identity)
  | IntegerLiteral
  | Add(left, right)
  | Subtract(left, right)
  | Multiply(left, right)
  | ShiftLeft(value, count)
```

`MathValue` keeps the exact source carrier and value identity, including an address carrier's model. Context validation checks that carrier; embedding an address for geometry proofs grants no count conversion or storage authority.

These terms represent unbounded mathematical integers and never overflow. Mathematical equality and order accept them in the first-order calculus. Because executable exact arithmetic is partial until its safety conditions pass, executable `ScalarTerm` arithmetic cannot substitute for this domain.

`Representable(expression, carrier)` is a schema constructor, not an atomic predicate. For a finite carrier it expands in order to:

```text
minimum(carrier) <= expression
AND expression <= maximum(carrier)
```

Unbounded `i` needs no finite range predicate, and `u` requires only nonnegativity with no upper bound; never invent finite endpoints to reuse this schema.

| Operation | Expression and carrier |
| --- | --- |
| Exact cast | Source mathematical value, target carrier. |
| Exact add/subtract/multiply | Corresponding mathematical expression, result carrier. |
| Exact left shift | Mathematical shifted value, result carrier; shift-count bounds are proved separately. |

Normalization evaluates closed terms, decides bare-carrier inclusion, and drops definitionally implied bounds. Zero surviving bounds simplify to `Truth`, one stands alone, and two stay in lower-before-upper order. Symbolic range propagation, aliases, and affine summaries are proof work, not normalization.

Closed products and embedded zero or one may fold. With a syntactic signed factor `-1`, carrier inclusion makes the product's mathematical lower bound vacuous. A runtime value separately proved equal to `-1` still keeps both canonical bounds because available evidence never chooses the question.

Unsigned subtraction omits its upper bound when the left operand matches the result carrier, keeping only the lower bound on the mathematical difference. Address-to-count distances keep both bounds because operands may exceed the count carrier even when their difference fits. That omission belongs to the operation schema, never to a producer's interval analysis.

The operation/site identity, `CanonicalScalarGoal`, and typed expression remain part of obligation identity even when different operations yield the same mathematical proposition.

## Computational and rational arithmetic

The [numeric settlement](../language/numeric_values.md#unbounded-computational-integers) distinguishes unbounded computational `i`/`u`, mathematical integers, and exact rational division. Preserve the source type, selected operation, operands, result type, and correspondence through lowering and receipt; a numeric integer payload alone cannot identify its source arithmetic.

Computational division and named mathematical integer quotient truncate toward zero. Mathematical `/` is rational division yielding `Rat` even when its value is integral, so quotient and rational division never share one semantic identity. Computational remainder follows its exact quotient convention. Every division or remainder carries its own nonzero-divisor obligation, which simplification cannot invent.

Anonymous rational inputs to mathematical division do not go through an implicit integer landing, and already typed operands never turn anonymous after folding or inlining. Fractional-origin evidence belongs to source admission at computational integer landing and adds no integer identity afterward. Never reduce unbounded arithmetic to producer or target word size.

The `Rat` interface's integer inclusions, arithmetic, and explicit narrowing must have checked links to their source declarations and mathematical types. Internal rational payloads do not confer that link on library `Rat` or `IntPair` by name or shape; this specifies meaning and correspondence, not a new trusted rational carrier or library layout.

The [proof bridge](../proofs/contracts.md#total-arithmetic) links computational division to integer quotient, not rational `/`. Migrate old quotient records and stale cached artifacts through publication and admission rules rather than reinterpreting an old operation identity as rational division. This adds no release-compatibility regime and gives mathematical data no runtime representation or executable conversion.

## FloatMeaning

Float meaning is a separate proof-value class accepted only by an Identity at the FloatMeaning carrier, with no integer ordering.

Each term binds its source, IEEE binary format, exact projection operation, and core declaration/catalog contract. Equal tuples share one canonical `ProofValueId`. Occurrence coordinates and source spans are separate provenance; dense producer IDs alone prove no correspondence.

### Source identity

| Source class | Required identity and validation |
| --- | --- |
| Exact-bit literal | Raw binary32/binary64 bits and matching format, not a producer ID. |
| Direct machine parameter | Unique owner machine, exact direct scalar parameter membership, value identity, and format. |
| Machine result | Unique owner, its exact declared scalar result identity, and format. |
| Non-call operation result | Owner, unique producing non-call operation, exact declared scalar result, and format. |
| Block parameter | Owner, unique block, exact direct scalar parameter membership, and format. |
| Call result | Owner, producing scalar-result call, exact declared result, and format. |
| Structural float leaf | Owner, direct structural-parameter root, canonical relevant path, and exact IEEE leaf format. |
| Semantic application | Catalog contract identity (row ordinal, catalog version, signature commitment), declared result format, and positional operands: each a sealed IEEE format, an earlier row's meaning ID, or an integer scalar with the catalog signature's exact carrier. |

These classes are disjoint: parameters cannot stand in for results, block parameters cannot stand in for machine parameters, and Unit or structural results cannot replace scalar results. Wrong owner, producer, membership, path, source class, or format rejects.

Scalar call-result sources cover ordinary, structural-argument, dynamic descriptor, dynamic-parameter, and boundary scalar calls; non-call operations use the operation-result class.

A semantic application has no runtime coordinate: it is a `FloatMeaning` value justified by one sealed `FloatSemantics` catalog row. The verifier independently joins the contract identity to that row. The row's result must be a meaning, the operands must match the row's full signature in order, and any format operand must match the declared result format. Every meaning operand must cite a strictly earlier row of the same table (of the declared format when the row takes no format parameter). An integer operand keeps its signed or unsigned carrier and scalar source, verified by ordinary source-owner and contract-substitution checks rather than IEEE projection. When every meaning operand reconstructs a literal and every integer operand is closed, the row's kernel discharges and must match the named contract. Rows returning Boolean, a class, or an integer cannot occupy this carrier.

A structural leaf path may traverse relevant record or mixed fields, fixed-array indexes, and sum-case payloads from a root in the owner's direct structural-parameter table. Owned, shared-borrowed, and mutable-borrowed roots are readable; write-only roots reject.

Nested states have arrival requirements rather than a separate result carrier; normal completion returns the owning machine's result. In a top-level machine `ensures`, reserved `result` names that result unless an entry parameter named `result` shadows it. Importing that `ensures` instantiates it under [contract import](../proofs/contracts.md) with matching result case and argument/result substitution, so the imported clause names that specific call's result rather than one shared value per declaration.

### Declaration and correspondence

The projection is the exact sealed toolchain operation from `float_operations.omg`, returning the exact toolchain `FloatMeaning` type from `float_meaning.omg`. Same-shaped local declarations confer no meaning.

The closed descriptor binds sealed owners, hermetic operation, private contract-free ordinary signature, source carrier, nominal result, and catalog version through a domain-separated commitment. The verifier reconstructs it, and both sides of a FloatMeaning Identity must share its exact format, operation, and contract carrier.

Source-to-Terminal lowering must establish each source coordinate's artifact-relative identity. Position-based parameter mapping requires the emitted owner's full parameter shape to match the checked shape; missing owners or correspondences cannot be filled in with invented IDs.

Direct-result reflexivity requires the authored `ensures` to match its checked equality row with both operands naming one canonical proof value of that owner. Checked source coordinates erase rather than serializing as proof of Terminal correspondence, and a proof-only clause never becomes a runtime `MachineContract` value.

### Equality and erasure

Equality is structural equality on the payload-erased `FloatMeaning` sum, not IEEE comparison: NaN equals itself, and positive and negative zero differ. Distinct terms need an explicit theorem.

### Float equality and source identity

Ratified 2026-11-06: keep these three relations distinct across propositions, evidence, and verification:

| Relation | NaN with itself | Different NaN payloads | Positive and negative zero |
| --- | --- | --- | --- |
| IEEE value `==` | False | False | Equal |
| `Identity<f32>` or `Identity<f64>` on raw values | Identical | Different | Different |
| Identity/equality of `FloatMeaning` projections | Identical | Equal | Different |

Raw float identity compares exact same-format bit patterns, preserving every bit observable by legal bit operations. It is not hardware IEEE comparison and cannot be inferred from the payload-erased projection. Any executable equality on `FloatMeaning` must check against that sum's meaning; naming the type provides no implementation or identity bridge.

IEEE equality implies neither raw identity nor its converse (signed zeros refute the first; NaN refutes the second), and equal meaning projections do not imply equal bits. Keep these distinctions across scalars, aggregate leaves, captured results, and cross-package evidence. Aggregate identity stays typed value identity, not equality of padding bytes or storage addresses. Existing opaque identity metadata alone does not establish this raw-carrier reading; carrier semantics, evidence, validation, and codec changes migrate together under the [explicit-identity plan](../../drafts/designs/explicit_identity.md).

Float meanings and their evidence are erased proof metadata, adding no runtime value, conversion, comparison, or native check.
