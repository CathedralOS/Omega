# Terminal Psi boundary calls and realization

[Portable product](product.md) | [Byte views](byte_views.md)

Unsupported routes reject at their owning consumer. Boundary [content conservation](../resources/measure.md#call-conservation) and [installed component publication](../build/component_publication.md) have separate contracts; selecting a provider satisfies neither by itself.

## Call and requirement identity

A static bodyless call keeps its boundary-machine identity; provider selection does not rewrite it into a chosen implementation. Declarations keep ordered scalar parameter types, and calls keep matching ordered value identities alongside an independent structural argument lane. An optional primitive scalar result uses a separate lane. The wire encoding binds those orders, and the verifier checks arity, definition, dominance, and exact types. The interpreter evaluates scalar inputs before invoking the effect handler, and lowering must preserve both lanes.

Each declaration also records the runtime interleave as scalar and structural parameter tags. Reading a tag consumes the next parameter from that lane, and the tag counts must match both lanes exactly. Scalar contract IDs and structural custody positions stay lane-local; erased formals get no tags. A boundary call separately records its static provider-slot application and selected-plan demand, with no source routing argument or hidden service-receiver lane. Private callback parameters enter only through the evaluated calling plan. Native placement and independent replay join both semantic lanes to that plan in the recorded runtime order, never scalar-first by convention.

Borrowed arguments keep the caller's referent across completion. Only owned arguments transfer custody; owner cleanup stays separate even when the call consumes another argument.

A mutable byte-view parameter lends the exact writable range the caller selects. [Bounded line input](../resources/bounded_input.md) returns a count and stopping reason without resizing that range or replacing its owner's live length. Source access, initialization, disjointness, and completion checks still apply. A fixed array may supply its range without changing its fixed length, and a slice of a variable-fill owner does not expose unused capacity.

A bounded-field replacement carrier does not authorize resizing through an ordinary slice or satisfy the `read_line` contract. Whole-field stores specified separately keep their explicit destination and immutable source under [structural access](structural_access.md).

Boundary calls name exact boundary-trait requirements, preserving the trait application, requirement, static telescope, signature, contract, and visibility. A bodyless implementation, bounded effect row, or provider selection cannot synthesize a requirement identity.

Executable trait requirements record their owning service application as a declaration field for provider selection and audit. Invoking the requirement contributes its declared reach after substitution and normalization, regardless of the selected provider's body. Invoking it does not also contribute the owning service application ([effects](../language/effects.md#boundary-services-with-parameters)). Consumers must not recover this link by parsing callable names or reopening checked source. Non-trait requirements carry no owning service, and keeping a non-executable borrow-contract row does not introduce an invocation.

## Boundary crash contracts

A boundary declaration keeps its published crash routes independently of any selected provider. A scalar route uses declaration-local formal value IDs: the scalar argument ordinal plus one, typed by the declaration's scalar signature. These IDs are not executable caller values, even when their numbers match. In mixed structural and scalar signatures, structural arguments do not consume scalar formal positions.

When a generic boundary declaration writes explicit [static-callback delegation](../language/effects.md#boundary-static-callback-delegation) (`from Binder` or `from Binder(args...)`), specializing the declaration substitutes the selected callback's published contract into the boundary's published `suspends`, `blocks`, `termination`, and `crash_routes`, unioned with any independent fixed boundary routes. Unmapped `from Binder` stays conservatively `true` whenever the selected callback publishes any route for that cause, and omits the cause when it publishes none; mapped `from Binder(args...)` substitutes the declared scalar arguments into the selected callback's guards and falls back conservatively to `true` when a guard cannot be represented as a declaration-local scalar predicate.

At each `BoundaryCall`, the verifier simultaneously substitutes the exact scalar actuals into those routes and checks same-cause caller coverage. The declaration and executable arguments suffice to reconstruct the obligation; no second encoded continuation roster is needed. Neither provider selection nor a narrower provider body changes the published requirement, and every checked provider must refine that specialized requirement. This is the boundary counterpart of [call crash composition](calls_and_outcomes.md#call-contracts).

The interpreter permits a host-reported crash only when a same-cause route evaluates to true for that call's already evaluated scalar inputs. Mathematical integer predicates keep their unbounded meaning after substitution instead of the input carrier's wrapping arithmetic. Unsupported, undefined, or resource-exhausted evaluation cannot authorize a crash or be treated as a false guard. Consumer evaluation limits are service limits, not integer widths or a language rule. A true guard still permits normal completion; checking a reported crash produces no normal result, disposition, or staged writeback.

A declared crash route describes a permitted failure, not an operation-safety check. The interpreter enforces operation safety on its own and faults on an invalid operation even when the guest declares no crash route. A malformed provider outcome cannot authorize an unchecked result or staged writeback.

## Structural domain requirements

A boundary structural requirement names an argument position and an exact domain identity. Admission checks that identity against the argument's carried qualification roster. In a trusted checked program, that qualification was already proved or introduced by the domain's sealed route, so the boundary call may reuse that judgment.

Under [untrusted interpretation](product.md#publication-and-separate-consumption), a guest-supplied roster establishes no qualification or capability. A host adapter must enforce the permissions, resource limits, custody, and value conditions it relies on; if no adapter can enforce a requirement, that crossing is unavailable. Arbitrary mathematical contracts are not executable tests, and the interpreter needs no runtime theorem-search fallback. Installed bindings and host grants bound reach independently of guest declarations.

A structural domain requirement is not a proposition term or conclusion and creates no `ObligationId`. Boundary calls have no positional proof-obligation vector for these requirements, and a trivially true proposition cannot stand in for the carried identity.

## Scalar requires

A requirement's scalar `requires` clauses and integer parameter ranges belong to the declaration's contract. Each proposition may name the declaration's scalar inputs and scalar observations of its readable structural inputs, such as a record field or a view's length. Only inputs are in scope before the call. The rows appear in canonical order, with one `ObligationId` per row in the `BoundaryCall`, matching an ordinary call's `requires` lane. The verifier substitutes the actual arguments and proves each row from the caller's facts. A purely structural membership clause stays a structural domain requirement and gets no scalar row.

Selecting a provider does not remove or weaken these obligations. A checked candidate may be installed only when its own requirements follow from the declaration's rows. A scalar normal-return guarantee may name the declared result: scalar results follow scalar inputs in value order, and structural results follow structural inputs in place order, so a guarantee like `ensures result.length > 0u64` can observe a returned view. Only normal completion binds that place. When importing a guarantee, the verifier substitutes the exact result and actual inputs of that invocation. Checked provider admission requires every declared guarantee to appear in the provider's verified ensures roster after substitution; a stronger provider contract never silently strengthens the caller's assumptions. The declaration carries only supported scalar consequences of its authored contract. A sealed mathematical meaning equation may provide a weaker runtime predicate, but policy flags and provider identity provide no guarantee.

A proof condition can restrict a permitted use, but it cannot replace a domain's sealed introduction or routed provenance. Qualification transfer must keep the exact argument path, identity, and establishment lineage under [optimization](../build/optimizations.md#evidence-and-control-flow).

## Checked providers

Checked satisfiers are ordinary Terminal machines listed in canonical implementation rows. Each row binds the exact boundary-trait requirement, nominal provider, canonical adapter, artifact-local machine, signature, and checked service refinement. Consumers resolve selected adapters by exact overload, provider implementation, and adapter identity against the verified catalog, then admit only those machine identities for the exact artifact. A cataloged boundary without that installation rejects; it must not fall through to a generic host effect handler.

Provider conformance joins existing parameter and result declarations instead of carrying a second signature copy. Structural results keep their exact type, multiplicity, and qualifications, while candidate result places and caller operation-result places stay distinct. Admitting a conformance does not widen the supported candidate-body, claim, content, or crash-contract vocabulary.

A requirement's authorized root qualifications belong to that selected crossing, not to the adapter's direct-call result declaration. Descendant memberships still come from the returned carrier. Linear results and linear children of an affine result match returning-edge claims by typed path; neither catalog admission nor result multiplicity invents claims.

Execution transfers actual input custody through the ordinary structural-call continuation and establishes the caller's result only after the selected provider's work-charged normal return. Suspension does not repeat the call or invoke a host result fabricator. Projected consumers keep the same residual complement and cleanup obligations as ordinary calls.

The canonical [process-exit requirement](../language/process_exit.md) keeps a closed external completion with no normal result. Conformance must preserve its terminal identity, arguments, and progress contract; a returning, divergent, or aborting provider cannot substitute just because its signature or reach matches. Exit issues no disposal receipt for abandoned obligations. A simulator terminates only the bound simulated domain, not its embedding host, and ordinary helpers that exit conditionally still keep their return paths.

For projected claim transfer, the checker replays the exact record or fixed-array argument path, completion receipt, and complete caller claim-source catalog. The provider's whole-root claim must match the leaf type and rebase to that caller path without dropping sibling sources. The checker replays access attenuation and linear multiplicity separately, and rejects path, receipt, provider, type, or qualification drift. Claim transfer alone does not prove residual content geometry.

A boundary call inside an expression uses the same ordered operands and caller-local completion receipts as a statement call. Finishing operand evaluation does not mint replacement claims. The computation graph contributes its boundary dependencies to provider discovery, including calls inside scalar helpers and constructed values; provider installation still joins the exact requirement and candidate identities.

## Provider contract checking

Keep the selected requirement and its checked conformance; never admit an assumed relationship without verified conformance evidence. Carry the exact reach of [native borrow operations](../resources/native_borrows.md) through wrappers and provider dispatch. Interpreted execution rejects native address-to-borrow calls before touching storage.

## Host result validation

An embedding handler distinguishes Unit, typed scalar, and opaque structural responses. For a structural response, the interpreter binds the exact declared type, ordered qualifications, and whole-root path before installing result custody. It rejects unsupported result capabilities before invoking the handler. A malformed response commits no receipts or ownership changes, though the interpreter cannot roll back effects the host already performed.

The host must return a legitimate owned value. An opaque identity number does not prove global allocation freshness against interpreter-created values or suspended callers, and shape validation alone does not prove external ownership.

The interpreter admits a host-returned `address` as an opaque host-provenance value, like a claim ticket: it may store, copy, compare it with other host-returned addresses, and pass it back to native imports. It never dereferences or offsets that address, and it refuses any comparison or arithmetic that mixes it with an interpreter-created address.

## Reachability and attachments

An installation-bound requirement may carry an upper-bound reachability row keyed by that requirement, its normalized service union bound, and all internal call-graph dependencies. Equal service sets do not merge distinct requirements. Do not replace the row with Boolean formulas or a caller-selected implementation.

A boundary declaration keeps its explicitly declared fixed services and synchronous-invocation contributions separate from that bound. Its published ceiling is their normalized union. Installation substitutes only the bound: an explicitly declared service stays concrete even when the selected provider is quiet or the same service also appears in the bound. Widening the bound or subtracting it from the flattened ceiling cannot recover that distinction. The requirement and trait identities serve as selection and call-identity keys; they enter service reach only when explicitly named in a reach clause.

Installation checks that the selected concrete operation row fits inside the bound and substitutes it across the root closure. Preselection manifests keep the unresolved identity and bound; selected manifests add the provider and operation; final admission rejects unresolved rows. Unresolved rows cannot cross an ordinary callable package or component boundary.

The verifier reconstructs reachable fixed boundary rows, primitive service uses, and exact installation dependencies from executable operations. That closure must equal the root declaration: missing, padded, stale, or unused rows reject. A primitive service use does not vanish just because the same service also appears in an abstract row's bound.

Each boundary declaration records its authored owner kind: machine, trait signature, or operator. Missing a nominal attachment does not make an operator a trait call. That kind participates in canonical identity. Because machine declarations cover both token-bearing machines and top-level requirements, this classification does not replace closed-application or physical-child custody.

An explicit context parameter keeps its exact record type, access, and multiplicity. A boundary call keeps the exact closed requirement application selected by source and the matching static provider-slot demand, whether the call is a statement or an expression operand. It gains no implicit `self` value or declaration-attachment authority. Ordinary callees keep their own direct requirements and receive contexts explicitly; their signatures do not construct storage. Generated native entry provisioning must establish and lend that context under the selected [entry shape](../build/entry_roots.md#entry-shape-and-arrival-bridge); an erased field's zero-payload layout proves no authority, and a carrier-qualified machine name provides neither a parameter nor permission to provision one.

For a target-selected entry, provider-demand evidence binds each source boundary call occurrence, closed requirement application, target slot, schema, and selected Fused plan. Derive rows after exact selection and replay their sorted roster at native settlement. Targetless checking and entries whose executable closure omits the call produce no such row. Omission, duplication, reordering, or requirement/plan substitution rejects. This evidence is not source data, a publication event, or a protocol instance handle.

## Consumer-owned settlement

Join each demanded evaluated import to one exact selected plan. Provider-execution evidence and same-stack contributions need independently supplied admission; callers cannot pick a replacement plan, index, locator, target, builtin, or checked-source receipt at this join. Replay the complete plan, external row, atomic locator, target, and strong stack commitment, and reject missing, extra, duplicate, or builtin-substituted settlements. Selected but unreachable imports keep their identity without needing execution inputs. [Callback use](../build/private_callbacks.md) additionally needs both callback custody and checked-scope custody; neither half authorizes the other.

Native provider executions must match the exact canonical requirement before projection into numeric execution records; matching Unit signatures do not make two boundaries interchangeable. Catalog selection binds exact requirement and realization symbols, accepted package and toolchain custody, normalized signatures, conformance, and target profile. A targetless plan cannot infer a physical target from the compiler host.

Compiler-builtin settlement uses the representation-level `CompilerBuiltinExecution` catalog, not the planner's classification identity. Convert it through one exhaustive checked mapping returning an optional catalog entry, not a guard paired with a separately built payload. Unclassified roles reject. Keep the complete admitted settlement content for replay; a commitment alone cannot reconstruct it.

Physical nonreturning behavior does not prove source-semantic external termination. That observation requires the canonical ProcessExit requirement's explicit boundary/Terminal completion and effect identity, not a separate provider-selected name. A containment trap after an unexpectedly returning native exit contains a violated provider premise rather than authorizing a source crash. Semantic exit arguments stay separate from the target's physical status presentation, and image bytes or provider selection alone do not establish executable publication.

## Operator applications and physical children

Generic demand is not coverage. A symbolic row binds the producer package, callable, exact operator coordinate, requirement, and declared-binder mapping, and only final closed substitution yields coverage. Const identity is the evaluated value in its declared carrier, not its spelling. Applications preserve their binder categories and closed substitutions; unsupported forms reject explicitly.

Within a compilation, ordinary machine and selected-provider specialization reach a fixed point over immutable authored templates. Saved ordinary calls rejoin by exact callee template and complete canonical tuple; another instantiation cannot donate call choices. Specialized concrete uses get the same checks as direct uses, while open template occurrences stay symbolic. This is not cross-artifact completeness evidence.

Specialization rechecks substituted semantics, target, admission, selected plan, and realization. Bodyless and external supply stay exact-only; bootstrap lowering cannot publish authoritative coverage.

A cross-artifact substitution must independently join producer and operator-owner reviews, complete producer specialization, and the consumer's reviewed closed selected plan. Every producer binder must appear once and every substitution must be used by the reviewed mapping. Replay rejoins requirement, coordinate, application, selected artifact, and nonzero strong plan identity, keeping the original mapping and specialization; deduplication follows that join. Checking supplied requests does not prove they exhaust reachable specializations or grant realization, admission, Terminal/native, or installation authority. Complete-set composition stays an independent obligation, not an install or update prerequisite.

### Closed application and physical occurrence

A boundary operator's checked application must be closed after specialization. The source-free demand records exact occurrence, requirement coordinate, and ordered tagged type and constant application. The bound companion holds the strong selected-plan identity, semantic realization, and authority role (specialized body, nongeneric body, builtin, or external). Replay joins both; source spelling, arity, optional fields, compact fingerprints, or zero commitments cannot substitute.

An operator with a zero-length telescope has one canonical empty application. A boundary-trait machine has no such telescope construct; absence is not an empty operator application. Open applications and unsupported binder categories reject authoritative publication.

Each surviving executable boundary occurrence has one physical child. Its parent is a role-tagged choice between a reconstructible operator-application coverage reference and a replayable boundary-trait settlement. The latter reuses `BoundaryExecutionBinding`, and its builtin commitment uses `CompilerBuiltinExecution`. Role discriminants participate in identity.

Equal applications may share a semantic parent, but surviving optimized occurrences and their children stay distinct. Each child binds the parent, surviving operation, target, selection, assignment, relocation, and emitted-span identities. Replay derives the surviving occurrence set from the validated published projection and rejects missing, duplicate, stale, substituted, padded, or role-swapped children. A checked eliminated occurrence needs no child. A byte digest, plan fingerprint, application string, or dispatch rewrite alone establishes no semantic-to-physical correspondence.

For foreign calls, replay also joins exact Terminal scalar values and types to retained source, placement, home, and materialization rows. A direct callback joins its registrar occurrence, context, and private function identity. The child spans the full semantic-code attribution interval and all unresolved import and callback relocations through object/image bytes and final image-symbol identity. Partial structural, ranked, port, or callback custody cannot publish as complete coverage.

For [function-table bindings](../build/foreign_bindings.md#function-table-bindings), record the exact requirement application, selected formal and its table application, field declaration/schema correspondence, and dispatch-only or passed role alongside the normalized argument mapping. Target realization derives the field offset from validated layout evidence. Independent artifact validation checks the same correspondence without source; an offset, arity, or binding-kind tag cannot replace it. No consumer reconstructs a first-argument or dispatch-prefix rule. The field read and its obligations stay part of the call even when the table formal has no native argument location. Supported interpreter execution uses the same correspondence; unsupported binding execution is refused, never silently redirected to native execution. Target-specific layouts and ABI plans stay realization inputs, not target-specific policy inside portable Psi.
