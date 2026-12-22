# Source pipeline representations

Source stages pass seven forms down the pipeline: tokens, syntax trees, resolved trees, typed trees, prepared typed trees, the lowered program and the checked program. The checked program keeps the exact lowered program and its proof records; stage 07 publishes the [Psi artifact](../../psi/).

## Program forms along the pipeline

This table shows which stage produces each form and which stage consumes it.

| Program form | Producer | Next consumer |
| --- | --- | --- |
| [Tokens](tokens/token_stream.rs) | [Lexer](../pipeline/00_ingest/00_source-files-to-tokens/src/lexer.rs) | [Parser](../pipeline/00_ingest/01_tokens-to-syntax-trees/src/parser.rs) |
| [Syntax trees](syntax-trees/syntax_trees.rs) | [Parser](../pipeline/00_ingest/01_tokens-to-syntax-trees/src/parser.rs) | [Name resolution](../pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/resolve.rs) |
| [Resolved source](symbol-resolved-trees/symbol_resolved_trees.rs) and its [symbol table](symbol-resolved-trees/symbol-table/symbol_table.rs) | Name resolution | [Typing](../pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees/src/lowerer/lowerer.rs) |
| [Typed source](typed-trees/typed_trees.rs) | Typing | [Stage 04 preparation](../pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/preparation.rs) |
| [Prepared typed trees](prepared-source/lib.rs) | [Stage 04](../pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/src/preparation.rs) runs specialization and domain preparation while preserving typing's record-pattern identities | [Stage 05 lowering](../pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/compilation/compilation.rs) |
| [Lowered program](lowered-program/lowered_program.rs), bound to its source in a [lowered source publication](lowered-source-publication/lowered_source_publication.rs) | [Stage 05 lowering](../pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/compilation/compilation.rs) | [Stage 06 checking](../pipeline/03_check/06_lowered-program-to-checked-program/src/publication/publication.rs) reads the root closure, demanded forms and proof records without reading source |
| [Checked program](checked-program/checked_program.rs) | The [lowered-form checker](../pipeline/03_check/06_lowered-program-to-checked-program/src/publication/publication.rs) pairs its verdict with the lowering's source | The [accepted-source factory](../pipeline/03_check/07_checked-program-to-psi/src/production/accepted.rs) hands that verdict to [stage 07 publication](../pipeline/03_check/07_checked-program-to-psi/src/source/publication.rs) |
| [Published target providers](published-target-providers/publication.rs) | [Stage 07](../pipeline/03_check/07_checked-program-to-psi/src/provider_supply/demand.rs) binds checked provider demand and completed Build bindings to a Psi manifest and deployment | [Native provider demand](../../psi-to-code/representations/admitted-native-inputs/provider-demand/src/lib.rs) reads them for that manifest and target |

When a dependency's Build selects a provider or native binding, the package stores those [declarations and arguments](retained-product-selections/selections.rs). Build keeps [provider choices](../../build/inputs/package/provider_selections.rs) and [native bindings](../../build/inputs/package/native_bindings.rs) in the dependency's package handoff, and the source compiler checks them against the consumer.

The [Terminal interpreter](../../../interpreter/README.md) runs the published program, which includes operation, invocation, capability and reach summaries. [Optimization policy](../../psi/artifact/optimization-selections/src/lib.rs) defines pass selections and their identities.

The shared Psi representation has companion crates for [canonical encoding](../../psi/artifact/codec/), [operation semantics](../../psi/semantics/) and [logical work bounds](../../psi/semantics/work/). The source [lowered program](lowered-program/) owns the tables stage 06 reads.

## Who can build a product

Stages 04, 05 and 06 each hand the next stage a value proving a step ran: preparation finished, lowering produced this program from this source, or the checker accepted it. To stop another stage from forging that value and skipping the check, each type has private fields and a single constructor requiring a capability token:

| Product | Constructor | Capability | Only linked by |
| --- | --- | --- | --- |
| [Prepared typed trees](prepared-source/lib.rs) | `PreparedTypedTrees::new` | [`PreparationIssuer`](prepared-source/issuer/issuer.rs) | stage 04 |
| [Lowered source publication](lowered-source-publication/lowered_source_publication.rs) | `LoweredSourcePublication::from_lowering` | [`LoweringIssuer`](lowered-source-publication/issuer/issuer.rs) | stage 05 |
| [Checked program and its judgment](checked-program/checked_program.rs) | `CheckedProgram::from_judgment`, `CheckedPublication::from_judgment` | [`CheckerIssuer`](checked-program/issuer/issuer.rs) | stage 06 |

Each capability lives alone in its own crate. Because Rust restricts access to crates listed in `Cargo.toml`, any stage that omits the issuer crate cannot call the constructor. `./target/release/xtask check-boundary` rejects the issuer in any other manifest, even as a test dependency. The native pipeline uses the same pattern for [bound framed machine](../../psi-to-code/representations/bound-framed-machine/issuer/issuer.rs).

## Records and facts

| Subject | What the representation must keep |
| --- | --- |
| [Domains](../../../../../wiki/spec/language/domains.md) | Underlying type and index identity, predicate body, semantic roles, aliases and allowed construction routes as separate records; hybrids need no duplicate declaration. |
| [Machines](../../../../../wiki/spec/language/machines.md) | Normalized supply and the full public contract; consumption eligibility is derived rather than stored as a drifting Boolean. |
| [Conformances](../../../../../wiki/spec/language/conformances.md) | The exact closed selected-row map and full application; satisfying selected rows never produces whole-trait proof. |
| [Termination](../../../../../wiki/spec/language/termination.md) | Public guarantee and premises, separate from the checked local summary and private ranking proof. |
| [Ownership](../../../../../wiki/spec/language/ownership.md) | Exact places, initialization, access, multiplicity, loans, origin, unsettled payload requirements and ordered edge actions. |
| [Resources across suspension](../../../../../wiki/spec/resources/suspension.md) | Live places, loan origins and backing across suspending calls. (The compiler still encodes the retired carry policy.) |
| [Effects](../../../../../wiki/spec/language/effects.md) | Service identity, synchronous calls, suspension, blocking, crash routes and positive progress, kept separate even when computed in one graph walk. |

The [resolved domain](symbol-resolved-trees/nodes/declarations/domain.rs)
and [typed domain](typed-trees/definitions/declarations/domain.rs) store
predicate, role, route, alias, classification and semantic-identity records.
The [typed machine](typed-trees/callables/calls_and_control_flow.rs) stores
normalized supply, termination plan, service row and separate operational
clauses. Shared definitions live in
[semantic vocabulary](../../foundation/semantic-records/src/lib.rs). Storing
these records does not imply that every downstream proof, normalization or use
is implemented yet.

Flow-proven membership and a binding's declared qualification are distinct:
operator selection inspects declared qualifications across all operands, never
later flow facts. Normalization fixes published identity, and proofs verify
legality without altering it. Index equality keeps the exact algebra, normalized
public operation contract and canonical expression. Implementation versions and
compatibility records stay separate from semantic identity. Dropping a
qualification never clears a resource claim or carry requirement.

## Contracts versus implementation evidence

Keep public ceilings and guarantees separate from local inference, ranking,
proof artifacts, source markers and execution choices. An export without a
guarantee publishes none, even when private inference proves a tighter bound, so
changing the prover, private proof or provider cannot silently alter the public
interface. Proof records list every accepted premise a derived fact relies on;
one checked input cannot hide another dependency.

Cleanup plans and crash plans serve different roles. Cleanup orders transfers
and disposals on normal edges. A crash ends explicitly with no successor and no
cleanup, recording only a lower bound of known live claims—never that survivors
are safe.
[Terminal calls and outcomes](../../../../../wiki/spec/terminal-psi/calls_and_outcomes.md)
defines how both are published and replayed. A missing action or mapping means
lowering is incomplete, never permission to abandon a resource.

Target calling conventions, layouts, provider plans, trusted-base manifests,
installed entries and task activation plans belong to target planning and
installation. They satisfy normalized semantic demands via the bound companion
rather than becoming per-target Psi fields. A static demand or decoded report
never replaces installation checks or single-use invocation control.

## Validation and remaining work

Any representation change must keep the semantic records above separate across
every producer and consumer stage. Track unfinished source-to-Terminal and
native work in [TASKS.md](../../../../../TASKS.md) rather than copying
migration milestones or missing-field lists here.

Witness-bearing source propositions have no syntax, resolved, or typed variant.
The parser rejects that retired form and named `requires` evidence. Proposition
normalization retains primitive facts and transparent formulas; ordinary trait
conformance and named `ensures` selectors keep their existing representations.
