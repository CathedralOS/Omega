# Structural predicates

Structural predicates keep exact parameter roots, typed paths, and operation meanings; they are neither opaque aggregate hashes nor license to inspect arbitrary storage. [Structural access](structural_access.md) governs reads, and [fact validity](fact_validity.md) governs premise availability and substitution.

## Paths and call substitution

Path segments distinguish field IDs, fixed-array indices, and case IDs followed by payload-field IDs, preserving the full ordered path on nested selections. Checking walks declared types independently to verify relevance, intermediate types, bounds, case/payload ownership, and leaf type. Missing, erased, truncated, mistyped, out-of-bounds, or redirected paths reject even if a replacement reaches another same-typed leaf.

For a projected argument, prepend the caller's canonical argument path to every callee-relative leaf path. Substitute both sides of comparisons independently, including leaves inside arithmetic, bitwise, or logical terms. Required clauses keep their positional obligations and assumption citations. Encoding an index or case path does not establish executable projection or cleanup support.

## Equality expansion

Language-defined structural equality expands the selected `Equatable` structure rather than introducing an opaque aggregate term or allowing a user-written body.

| Shape | Retained equality |
| --- | --- |
| Record | Canonical conjunction of supported relevant field equalities. |
| Truly zero-member record | Boolean truth. An all-erased record is not this case. |
| Payload-less sum | Canonical conjunction of both case-membership implications for each declared case. |
| Payload-bearing sum | One case-ordered disjunction: both roots hold the same case and all selected payload leaves compare equal. |

Nested records and sums keep every enclosing field, case, and payload segment. Aggregate inequality negates the full equality predicate instead of inventing a reordered leaf expansion. Canonical conjunction and disjunction encoding rejects duplicate, nested noncanonical, or misordered rows.

Boolean and fixed-integer leaves use their typed comparisons. IEEE leaves keep their exact format and IEEE comparison rules (NaN is not reflexive; signed zeros compare equal) rather than mathematical equality. Direct IEEE `!=` keeps its complementary comparison, while aggregate negation uses the full equality predicate implying falsehood.

Byte-sequence equality compares live lengths and live byte prefixes; pointer identity, capacity, and bytes past the live prefix do not matter. The carrier still separates borrowed views from bounded owned storage and tracks capacity without fixing a native descriptor layout.

## Integer predicate terms

Each fixed-integer member or literal keeps its carrier and arithmetic policy. Bitwise terms are total; wrapping and saturating arithmetic keep their own meaning. Wrapping shifts preserve Euclidean count reduction and an independently typed count. Exact arithmetic and conversions keep their representability requirements; exact shifts also require legal counts, and exact left shifts require representable results.

Division and remainder require a nonzero divisor under every policy, and exact signed operations also exclude `MIN / -1`. Runtime operands carry their full reconstructed requirements, substituted at calls. [Integer proof evidence records](integer_proof_evidence.md) defines the canonical questions; a source sufficient-form matcher cannot replace them or waive an earlier operation's obligation.

Direct Trapping arithmetic neither forms predicate terms nor creates a proof-side crash effect. Explicit `embed` yields a mathematical integer with the source's carrier and range, while same-carrier `as` selects Exact arithmetic and keeps its proof obligations. Executable Trapping operations carry their primitive denotation and path-conditioned crash site, checked against the published same-cause ceiling.

This predicate vocabulary carries no ownership or content-transfer effect; see [content custody](../resources/content_custody.md).
