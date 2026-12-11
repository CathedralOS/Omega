# Explicit identity and consistent equality

Ratified 2026-11-06: value `==` keeps its selected executable comparison in
contracts, while `core::Identity<Value>(left, right)` exposes kernel identity explicitly.
Contracts then express the same comparison the body runs, and separate checked
laws bridge the two without changing either's meaning.

Normative rules: [proof contracts](../../spec/proofs/contracts.md#data-identity-in-facts),
[core equality acquisition](../../spec/language/conformances.md#core-equality-acquisition),
[foundation](../../spec/proofs/foundation.md), and
[float relations](../../spec/terminal-psi/mathematical_values.md#float-equality-and-source-identity).

## Implementation sequence

1. Expose a sealed core declaration for `Identity<Value>(left, right)` using the existing
   proof-relevant `Id` formation and elimination rules, exact type and universe
   parameters, and toolchain source checks. Naming it does not prove it. Add no
   keyword, no `===`, no runtime Boolean identity function, and no arbitrary
   proposition-returning machines. Allow proof-only subjects without needing
   executable equality or copying linear resources.
2. Stop rewriting value `==` to identity based on context. Keep selected
   operator/implementation identities and normal proof-term admission,
   including preconditions. Missing equality reports the missing operation and
   suggests explicit identity where helpful; never fall back to identity or
   invent a comparison for generic data.
3. Implement the [two evidence traits that inherit `Equatable<Value>`](../../spec/proofs/contracts.md#equality-bridges-and-comparison-facts).
   Resolve inherited `equals` in theorems and via generic evidence parameters
   in caller contracts. Check proof eligibility for every conformance. Apply a
   law only to the exact equality row chosen at that use, matching its type
   arguments, premises, and assumptions. Match checked law structure, not
   names. Explicit theorem citations remain an equivalent route, not ambient
   discovery.
4. Extend compiler-generated equality with checked field-by-field transparency
   and each independently proved bridge. Keep tag/case guards, field operation
   selections, field preconditions, and totality checks. Never assume user
   comparisons are structural or give an empty conformance compiler privileges.
   IEEE float fields block unconditional bridge synthesis; padding is excluded
   from value identity.
5. Keep congruence for repeated pure comparisons on the same exact values so a
   precondition can prove an unchanged result without identity evidence. Track
   mutation versions and reject stale, observation-dependent, or mismatched
   call substitutions.
6. Define raw IEEE float identity as exact same-format bits, including NaN
   payloads, signs, and signed zero. Keep IEEE equality and payload-erased
   `FloatMeaning` identity separate. Update proposition building, kernel
   meaning, lowering, receiver checks, and wire schema together. An old opaque
   `StructuralIdentity` entry does not prove this rule exists, and meaning
   equality cannot recover erased bits.

## Migration and acceptance

List every contract equality formerly treated as identity, recording its site,
concrete or abstract type, new comparison, and available bridges. Mark a site
safe to migrate only when both equivalence directions and call admission hold.
A comparison-implies-identity law alone does not prove an old identity premise
implies the new Boolean premise. Abstract types need uniform evidence, not
facts for one instantiation. Review the rest manually.

Update identity-based algebra laws—including `source/library/core/proof/algebra.omg`
and its satisfiers—to explicit `core::Identity`, plus `core/int.omg`
integer-pair relations, proof wrappers, literal zero/one laws, and generic
normalization rules. Law recognizers must check actual identity evidence and
never treat arbitrary `equal(...) == true` as rewrite permission. Do not switch
bundled source before the compiler and core support it. Update guides and
notices at closure.

Reuse existing equality and proof fixtures, adding focused non-`facts/` tests
only where needed. Acceptance covers:

- A record precondition proves the same pure comparison in the body; mutation
  and changed-comparison tests reject fact reuse.
- Generated record equality yields field equalities; sum equality yields only
  guarded payload facts. User equality exposes no unproved fields.
- Structural equality on integer records supports both bridges. A pure, total
  comparison returning true always supports identity-implies-comparison, but
  never justifies substitution on a type with two distinct values.
- On a record with value and year fields, reject applying an identity law
  proved for comparing both fields to a comparison of value alone.
- Same-NaN identity reflexivity, IEEE nonreflexivity, distinct NaN payloads,
  and signed zeros preserve all three relations through scalars and aggregates.
  Projection equality never proves raw bit identity.
- Math laws without executable equality use explicit identity; `==` without a
  selected comparison rejects. Forged core identity, mismatched equality rows,
  missing laws, and circular proofs reject.
- The migration spans source, checked evidence, Terminal verification, and
  native execution. Run existing nine-place tests on both engines and preserve
  exact provenance across package boundaries.

Measure proof-checking and codegen impact; this ratification claims neither a
purely mechanical migration nor a speedup.
