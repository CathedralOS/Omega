# Gamma derivation checker implementation

[checker.gamma](implementation/checker.gamma) is the generic proof entrance:
admit the ground context, check every explicit proof row, then require the final
equation to match the owner root. Its `derivation/` helpers own indexed premise
custody, individual rules, and final-root checking. One comparison session carries
all post-admission work through the request. `Checked` establishes only that
supplied ground equality under the supplied theory, not artifact authority.
The full Beta definition package and encoding certificate remain unfinished;
the separate [Beta theory](../beta_encoding/README.md) supplies the initial
artifact-specific definitions without extending the generic checker.

[ground.gamma](implementation/ground.gamma) is the ground-term entrance:
form the theory, check owner terms and root sorts, then check witness terms.
Its helpers keep owner and witness identities separate and validate applications
without expanding terms. [formation.gamma](implementation/formation.gamma)
admits the physical layout and checks conservative definitions.
Its subordinate files own signature checks, finite inhabitation, function cases,
clause scopes, and decreasing recursion. [layout.gamma](implementation/layout.gamma)
composes [outer admission](implementation/admission.gamma) with traversal of
theory, proposition, and certificate records. The manifest selects the exact
implementation bytes.

[`implementation.gamma.sources`](implementation/implementation.gamma.sources)
is the ordered source authority: repacking it materializes 1,365 lines /
62,357 bytes, SHA-256
`382531b910429c7111c2bc9e7dcce7e96394c45fa0a89b624debd061b69422b2`.
The manifest itself is 9,046 bytes, SHA-256
`21ba1a712dd68e3492abb46d435a906fab8bbc49b67557d13910512e2c975f5b`;
`tests/bootstrap/proofs/sources_env.sh` checks both identities against every
materialization. The [archived identity tests](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/proofs-identity.sh) record the refusal cases.
A digest is an identity check on the member bytes, not a proof of the checker
or of any certificate it accepts.

After ground validation, [comparison.gamma](implementation/comparison.gamma)
exposes a session API for structural term comparisons. Its helpers own explicit
pending frames, completed-pair memoization, and cumulative work accounting.
Structural difference is not a rejection of a derivable equality.
[substitution.gamma](implementation/substitution.gamma) checks a stated function
clause using syntax-derived bindings, an explicit pending stack, and a separate
invocation-local template memo. It shares cumulative work with ground comparison
without inserting theory equalities into the structural memo. The proof
coordinator uses these operations only for the explicit supplied rules.

Outer admission returns `Framed`, `Rejected`, or `Incomplete`. Inner traversal
returns `Layout` only after checking all physical fields; neither success grants
theory validity, subject authority, or proof acceptance. Theory checking returns
`Formed` with retained constructor/function indexes, but does not check ground
terms, proof rows, root equality, or the authority of a Beta theory. Ground
checking returns `Grounded` only after validating both term tables and the
owner root's references/sorts; it does not establish the equality. There is
deliberately no artifact-admitting production `main`. The
[outer](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-admission/README.md),
[layout](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-layout/README.md),
[formation](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-formation/README.md),
[ground](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-ground/README.md),
[comparison](../derivation-comparison/README.md),
[substitution](../derivation-substitution/README.md), and
[checking](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/derivation-checking/README.md) gates supply
separate diagnostic entries and exercise the actual ordinary-Gamma source.

The [inner format](FORMAT.md) specifies the theory, clause-local templates,
owner-root terms, witness terms, and explicit proof rows. The
[layout contract](LAYOUT.md) defines the physical traversal and failure order;
the [formation contract](FORMATION.md) defines theory checks, indexed storage,
failure order, and the component's work/allocation bounds. The
[ground contract](GROUND.md) specifies term validation and cumulative allocation
through that stage. The [comparison contract](COMPARISON.md) specifies syntax
comparison and source-owned session threading. The
[substitution contract](SUBSTITUTION.md) specifies clause matching, binding custody,
and charged template traversal. The [checking contract](CHECKING.md) specifies
proof rules, final-root enforcement, soundness under the formed theory, and the
combined generic resource profile. Artifact-specific measurements and acceptance
remain unfinished.
The [complete encoding contract](../beta_encoding/ACCEPTANCE.md) owns the first
artifact-specific acceptance target. Small admission or rule tests cannot replace
it. This checker searches for no proofs, discovers no artifact obligation, runs
no compiler, and decides no deployment policy. It admits only the explicit finite
ground rules required by that customer; quantifiers, induction, open lemma
schemas, coinduction, and Alpha transition-system rules are outside this checker.
Moving it into Gamma does not prove or remove the trusted Gamma evaluator.
