# Runtime callable dispatch and package evidence

Runtime calls dispatch through machine values stored in ordinary data, governed by callable contracts over explicit arguments and results. `some` packages link an unknown state type to operations that accept it.

Ratified 2026-11-06: the source `dyn` selector, captured `dyn Trait<_>` form, and mandatory artifact-wide derived-sum roster are retired. This page keeps the dispatch contract path so existing links stay valid. Source rules live in [machine values](../language/machine_values.md) and [some packages](../language/some_packages.md).

## Local selection and call shape

A callable descriptor identifies a closed machine application under an exact callable contract. It needs no whole-trait table, implicit receiver, or hidden state. Taking an explicitly named conformance member keeps its requirement and implementation application, while other fields of an operations record need not come from that conformance unless a stated law demands it.

Keep callable selection separate from ordinary arguments. The callable type owns the full call shape: argument order, representation, qualifications, access, lifetimes, effects, and result. No single target may dictate that shape for other values of the type. Forwarding and joins keep the actual descriptor rather than replacing it with a static callee or reconstructing it from source.

## Source eligibility and operational envelopes

An executable callable must have a closed signature; unrestricted local type, machine, or evidence binders cannot be called through an unknown runtime value. Bind static arguments before building the callable (the finite value-family rule below is separate). `some` witnesses in callable arguments stay abstract but tied to one package opening, not unrestricted runtime generics, and their physical arguments must have the admitted uniform shape.

The normalized callable contract covers service reach, synchronous invocation, mutation summary, capability demand, suspension, blocking, failure, termination, quantitative resources, and guarded crash routes. Calls check these obligations against current argument versions, never facts frozen at construction. A runtime callable type declares a finite service ceiling with `reaches` (using `reaches none` for empty), and an omitted `crashes` clause always means no crash routes. Resolve static callback and conformance-member reach dependencies before building the closed callable; an unresolved open row cannot serve as a runtime callable ceiling.

When selection is statically known, checking can narrow its operational envelope under [known-selection narrowing](../language/effects.md#known-dynamic-selections). Joins union possible demands and intersect guarantees. Unknown selections fall back to the declared ceiling; no caller set, code-address guess, or devirtualization prediction can strengthen a public contract. Callable-parameter dependencies keep checked inference, and storage respects its declared bound.

## Borrowed captures

Ordinary data with borrowed fields, machine values, and `some` binders replace captured `dyn`. There is no capture-map syntax or hidden receiver. This heading remains for existing links; the normative opening and no-escape rules live in [some packages](../language/some_packages.md#opening-by-stable-subject).

## Complete application identity

Constructing a machine value records the selected machine application, static arguments, originating conformance and requirement (if any), callable contract, and refinement evidence. Calling it names the current descriptor value, callable contract, and actual arguments. No complete trait table is synthesized for a structural callable. Separate record fields keep separate selections; cross-field laws need their own checked evidence.

### Finite generic method families

Explicitly finite value families work through callable contracts with a declared canonical family roster (not a roster of machine targets or package witness types). Each allowed tuple closes the remaining value parameters with a concrete argument/result shape and contract. Unrestricted local type and machine binders stay ineligible.

Construction must supply the whole declared family through an exact closed machine family; current callers cannot shrink it. The declaration fixes canonical tuple order and coverage, and each row keeps its tuple, callable, shape, and refinement evidence. Runtime selection proves the tuple belongs to the family, while `const` arguments stay statically selected. Mixed-row coverage, missing tuples, or a shape/result from another tuple reject.

Tuples with different result types need a common concrete result or an explicit authored sum or package with valid custody; membership in a finite family does not make an unknown-layout result uniform. Changing a declared family affects its contract and dependents, whereas adding another machine for an unchanged callable contract does not.

### Selection retention

Reassignment records the new descriptor and its storage version. Call checking reads that version; an old initializer cannot prove the current selection. Moves, fields, arrays, joins, and containers keep selection and custody intact, while orphaned, duplicated, retargeted, or static-call-substituted evidence rejects.

For `some` data, record a package construction witness and each stable opening's subject and version identity so every dependent projection points to that opening. Reassignment retires old links, and canonical indexed subjects include their captured index. Relocation and overlapping writes must respect live loans. Matching field sizes never substitute for a shared witness.

## Call and forwarding roles

Lowering builds explicit callable construction and call plans, package construction, opening, and projection identities, argument and reborrow maps, postconditions, and custody transfers directly from the typed program. It neither re-searches source ASTs nor teaches the backend a special `record.operation(record.state)` pattern. The [lowered-form checker](../../drafts/designs/check_on_lowered_form.md) judges these on the lowered program; no earlier checker supplies them pre-checked.

Every indirect call keeps its callable contract and actual descriptor. Never expand a receiver or drop an argument just because the callable came from a field. Argument and result evidence uses canonical places and exact relative paths, and inherited or overloaded requirement identity stays intact when the selected machine comes from a named conformance.

Owned disposal frontiers keep every guarded structural argument path, with independent evidence for inactive cases. Each transferred identity is consumed once. Mutable references reborrow normally; a reusable call does not consume its stored reference. Unit results invent no value home. Scalar results keep their exact type; structural results keep qualification, multiplicity, claim frontiers, and public input-relative borrow origins. Every call publishes its own result storage and custody, never a private target's formal place.

## Native tables and replay

The baseline dispatches through indirect descriptors under the callable's common contract. Operations tables are ordinary authored records that a package may store separately and borrow, with no required generated trait vtable, target roster, witness tag, or fixed word count. Borrowed `some` environments share a uniform physical layout, and logical witnesses never become source-visible RTTI.

Replay binds descriptor construction, callable target, contract identity, argument/result shape, package pairing evidence, relocations, and realized code; function addresses alone prove neither type nor authority. Independent checks reject forged descriptors, stale openings, mismatched witnesses, wrong contracts, and missing custody transfers. The interpreter and native code must agree, including on mutable referent writes and returned loans.

The [encoding contract](../../../source-rust/subsystems/compiler/psi/artifact/wire/encoding.md) tracks current wire forms separately from this ratified target. Implement producer, codec, interpreter, verifier, and native consumers together; never silently reinterpret legacy selector-table bytes as machine values or invent unsupported operation tags in documentation.

## Mutation-bearing realizations

An indirect target's ordered stores keep exact explicit argument paths, values, and source order, visible to later reads through the caller's referents. Reconstruct field offsets from concrete declarations at realization; `some` never authorizes field access through an unknown abstract type. The [structural store contract](structural_access.md#store-vocabulary) and ordinary reference identity still govern aliases and visibility.

## Resource and component boundary

Account for descriptor and environment storage, indirect dispatch, argument adaptation, suspension frames, and selected callee demand. Devirtualization may replace a proved selection with a direct call or finite dispatch while keeping its costs and dependencies. Closed target-set analysis is neither a mandatory global source roster nor a promise that indirect calls disappear.

Local machine descriptors and packages holding them cannot cross an independently replaceable component boundary unchanged; use the admitted boundary plan and a local proxy when needed. Callable code and borrowed state publish their code, layout, and custody dependencies into [replacement closure](../build/component_publication.md#replacement-granularity). Adding a target never alters an unchanged uniform package layout, but quiescing calls does not release stored borrows or code: drain, keep the old era, or consume and rebuild packages around explicit state migration. A descriptor must never reinterpret an old state layout through a new target.
