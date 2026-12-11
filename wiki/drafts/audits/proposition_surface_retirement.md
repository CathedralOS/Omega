# NEW-PCM-PROPOSITION-SURFACE-INVENTORY — proposition declaration surface at 97be15c1b592

Historical snapshot of the cited commit; superseded gates, formats, and checker
names below are not active tasks. See
[verification placement](../../../source-rust/subsystems/compiler/README.md#verification-placement)
and [current task board](../../../TASKS.md) for current rules.

Retirement inventory for the `proposition` declaration under
**PROOF-KERNEL-CORE** (TASKS.md). The migration replaces it with ordinary
machine contracts and trait bundles that elaborate to PROOF-KERNEL-CORE terms,
matching `wiki/spec/proofs/mathematical_bindings.md:8` ("No `forall`, `exists`,
`claim`, `proposition`, or proposition-returning machines remain optional,
unaccepted naming proposals."). This lists every surface to remove, adding no
gate or constraint. Delete it once PROOF-CONTRACT-MIGRATION removes every
`proposition` declaration.

## 1. Source grammar

`01_tokens-to-syntax-trees/src/declarations/propositions.rs`
(`parse_proposition_definition`) parses two forms:

- `proposition Name(params) = expr;` — transparent formula
  (`PropositionBody` transparent arm);
- `proposition Name(params);` — primitive body (`PropositionBody::Primitive`).

Only static binders are allowed — parsing rejects lifetime parameters
("proposition binders are proof-static and cannot declare lifetime parameters").
`TypeParameterKind::Proposition { contract }` (in
`syntax-trees-to-symbol-resolved-trees`/`typed-trees` data declarations) holds
a proposition contract on a data type parameter, and
`SymbolKind::{Proposition, PropositionParameter}` resolve the declaration and
its parameters.

## 2. Library carriers

`proposition` declarations in the bundled core library:

- `source/library/core/hardware/assembly_model.omg` (3)
- `source/library/core/math/int.omg` (1)

## 3. Spec surface

- `wiki/language_guide/chapter_10_compile_time_proofs.md` — user-facing
  `proposition` rules (propositions can name linear values without owning them;
  a proposition cannot prove its own well-formedness; partial applications stay
  propositions).
- `wiki/spec/proofs/foundation.md` — kernel `Strict`/`Squash` vocabulary
  (`Proposition : Strict level`, proof irrelevance).
- `wiki/spec/proofs/mathematical_bindings.md` — settled removal: no
  `proposition` keyword remains after migration.
- `wiki/spec/proofs/inductive_profile.md:138` — propositional laws alter a
  contract and require proofs of their own.

## 4. Retirement edge

PROOF-KERNEL-CORE owns the replacement: move formula declarations and
hidden-witness calls to ordinary contracts and named witness/law bundles,
preserving substitution, result/path visibility, erasure, validity, and
transitive assumptions across trait calls and saved artifacts.
