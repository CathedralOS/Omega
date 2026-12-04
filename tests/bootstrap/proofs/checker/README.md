# Gamma derivation checker implementation

[checker.gamma](implementation/checker.gamma) is the generic proof entry point:
it validates the ground terms, checks every proof row, and requires the final
equation to match the owner root. Helpers in `derivation/` handle indexed
premises, individual rules, and final-root checks. One comparison session tracks
all post-ground work for the request. `Checked` proves only the supplied ground
equality under the supplied theory, not artifact authenticity. The full Beta
definition package and encoding certificate remain unfinished; the separate
[Beta theory](../beta_encoding/README.md) provides the artifact-specific
definitions without extending the generic checker.

[ground.gamma](implementation/ground.gamma) is the ground-term entry point: it
forms the theory, validates owner terms and root sorts, and then checks witness
terms. Its helpers keep owner and witness IDs separate and check applications
without expanding terms. [formation.gamma](implementation/formation.gamma)
checks physical layout and conservative definitions; its helper files check
signatures, finite inhabitation, function cases, clause scopes, and structural
decrease. [layout.gamma](implementation/layout.gamma) combines
[outer admission](implementation/admission.gamma) with scanning of theory,
proposition, and certificate records. The manifest selects the exact source
bytes.

[`implementation.gamma.sources`](implementation/implementation.gamma.sources)
lists the canonical source order: packing it produces 1,365 lines / 62,357
bytes, SHA-256
`382531b910429c7111c2bc9e7dcce7e96394c45fa0a89b624debd061b69422b2`. The manifest
itself is 9,046 bytes, SHA-256
`21ba1a712dd68e3492abb46d435a906fab8bbc49b67557d13910512e2c975f5b`;
`tests/bootstrap/proofs/sources_env.sh` verifies both digests on every assembly.
The [archived identity tests](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/proofs-identity.sh)
record the refusal cases. A digest verifies member bytes, not the checker or any
certificate it accepts.

After ground checking, [comparison.gamma](implementation/comparison.gamma)
provides a session API for structural term comparison. Its helpers manage
explicit pending frames, completed-pair memoization, and cumulative work
accounting. Structural inequality does not mean two terms cannot be proved
equal. [substitution.gamma](implementation/substitution.gamma) verifies a stated
function clause using syntax-derived bindings, an explicit pending stack, and an
invocation-local template memo. It shares the work budget with ground comparison
without adding theory equalities to the structural memo. The proof checker calls
these operations only for explicit proof rules.

Outer framing returns `Framed`, `Rejected`, or `Incomplete`. Layout scanning
returns `Layout` only after checking every physical field; neither proves theory
validity, subject authenticity, or proof acceptance. Theory formation returns
`Formed` with constructor and function indexes, without checking ground terms,
proof rows, root equality, or Beta theory authenticity. Ground checking returns
`Grounded` after validating both term tables and the owner root's references and
sorts, without proving equality. No artifact-admitting production `main` exists.
The [outer](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-admission/README.md),
[layout](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-layout/README.md),
[formation](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-formation/README.md),
[ground](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-ground/README.md),
[comparison](../derivation-comparison/README.md),
[substitution](../derivation-substitution/README.md), and
[checking](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-checking/README.md)
gates supply separate diagnostic entry points and test the ordinary-Gamma
source directly.

The [inner format](FORMAT.md) defines theory, clause templates, owner-root
terms, witness terms, and proof rows. The [layout contract](LAYOUT.md) defines
physical scanning and error precedence. The [formation contract](FORMATION.md)
defines theory checks, indexed storage, error precedence, and resource bounds.
The [ground contract](GROUND.md) defines term validation and cumulative
allocation through that stage. The [comparison contract](COMPARISON.md) defines
syntax comparison and session threading. The
[substitution contract](SUBSTITUTION.md) defines clause matching, bindings, and
charged template traversal. The [checking contract](CHECKING.md) defines proof
rules, final-root checks, soundness under the formed theory, and the combined
resource budget. Artifact-specific measurements and acceptance remain open. The
[complete encoding contract](../beta_encoding/ACCEPTANCE.md) defines the first
artifact-specific target; small rule tests cannot replace it. This checker does
not search for proofs, discover obligations, run a compiler, or decide
deployment policy. It accepts only the finite ground rules that target needs;
quantifiers, induction, open lemma schemas, coinduction, and Alpha transition
rules are out of scope. Implementing it in Gamma neither proves nor removes the
trusted Gamma evaluator.
