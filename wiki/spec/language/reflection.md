# Semantic reflection and typed visitation

Reflection describes an explicitly selected type and specializes ordinary
checked machines over its members. Libraries own inspection, encoding, editing,
ordering, and migration policy. Reflection adds no format-specific compiler
operation, expansion keyword, AST quotation, mandatory object header, or
implicit runtime registry.

## Semantic descriptions

`|reflect|::schema::<Target>()` builds an owned `|reflect|::TypeSchema` graph for
the chosen type application. Graph nodes describe declarations, fields, cases,
and their relationships; handles index only that owned graph, and field or case
descriptions borrow from its storage. Recursive references are graph edges with
their substitutions, not instructions to recursively expand every instance.

Each field description records its exact declaring owner, type application,
member identity, complete declared type, relevance, case ownership, name, and
optional stable number. Complete type includes domain atoms, arithmetic policy,
routed requirements, indices, reference access, and lifetime relationships.
Transparent aliases normalize normally; physical shape never defines type
identity. Retired numbers stay descriptive history rather than live fields or
cases, and source order stays separate from stable-number order.

A schema describes qualification requirements, never whether an instance
satisfies them: describing `Granted` grants nothing, and reflecting an erased
proof field supplies no proof. Projected values carry their own facts, loans,
and provenance under [domains](domains.md) and
[dependent values](dependent_values.md).

Schemas have no language-level 32-field or 4096-byte cutoff. Storage and
evaluation limits apply explicitly: if the compiler cannot build a complete
description, it reports exhaustion or unsupported production instead of
returning a truncated schema. Fixed capacities inside an implementation of
`|layout|::Schema` do not define the semantic reflection contract.

`|reflect|::type_key::<Target>()` returns a comparable descriptive key for a fully
static type application under canonical type equality. It is not a source type,
address, cast, or conformance. Runtime-dependent applications instead keep a
schema recipe with explicit subject and parameter references. Matching
declaration names or symbolic descriptors never yield guessed Boolean type
equality. Typed visitation of dependent values still works using their actual
subject and equality evidence, without needing a fully static TypeKey on every
field.

Numeric descriptions record exact semantic carrier kind — integer width and
signedness, or IEEE format identity — never a width guessed from storage or a
display name.
[Core integer and float APIs](numeric_values.md#core-integer-and-float-apis)
may use that authoritative metadata or ordinary exact type-equality refinement
to compute library results, without their names gaining compiler-owned meaning.
Knowing a carrier's extrema neither solves an arbitrary domain predicate nor
establishes a routed qualification, and adds no integer-width constructor or
automatic primitive-member namespace.

Closed descriptions and retained symbolic references use deterministic
encodings: versioned descriptor roles, exact owner/declaration/application
correspondence, and exact member identity. Graph-local indices relocate and
reconstruct within their graph rather than acting as cross-artifact identities.
Replay verifies the bound declaration, schema revision, and every referenced
application. Fingerprints index these records, but a digest, offset, numeric
key, or matching bytes alone authorizes nothing. Display names and schema
numbers are never alternative type identities.

### Field enumeration

`|reflect|::fields(Account)` takes a type and returns descriptions of the
fields declared on `Account` in declaration order. A library holding that
type's schema can enumerate the same fields from it; both routes return
`FieldInfo` elements. Looking up an index past the end reports absence, and a
type with no fields — such as `u32` — returns an empty collection.

The `balance` entry in `|reflect|::fields(Account)` and the result of
`|reflect|::field(Account::balance)` identify the exact same field, type
application, and schema revision, so any consumer expecting `FieldInfo` accepts
either. Enumeration obeys the schema's structural visibility rules; reading or
writing a field on a value still requires actual access.

## Typed declaration selectors

`|reflect|::field(Type::field)` selects a semantic field declaration and
returns `FieldInfo`. Under
[fixed layout placement and overlays](../layouts/plans.md#tagged-and-untagged-overlays),
`|reflect|::case_of(Type::Case)` selects a declared case and returns
`CaseInfo`, and `|reflect|::field(Type::Case::field)` selects a field of that
case payload. All three keep the owner and type application and obey the same
visibility and schema-correspondence rules as enumeration. Selecting a case
declaration never proves that an instance currently holds that case.

`|reflect|::callable(Path::machine)` selects an exact concrete machine or trait
machine requirement and returns `CallableInfo`. These compiler-known core
queries add no keyword and obey ordinary lexical resolution, dependency, and
visibility rules. They evaluate no instance, take no borrow, invoke no machine,
and grant no authority. A symbolic declaration operand is not a first-class
executable value; it must be a declaration path the author can name directly.
Passing a parameter, field, or other value holding a selection rejects, so code
cannot re-describe a handed selection it could not otherwise name. Describing a
declared conformer describes that conformer without exposing direct entry.

```omega
|reflect|::field(Controller::status)
|reflect|::field(Buffer::<u32>::used)
|reflect|::callable(|controller|::update)
|reflect|::callable(ControllerWriter::write)
```

`FieldInfo` records exact owner, type application, member identity, complete
field type, relevance, case ownership, and schema revision, matching
enumeration. It is neither an address nor an offset. The compiler rejects
wrong-owner, wrong-application, wrong-revision, or non-field selectors;
physical placement still requires the checked layout correspondence below. A
nested region preserves its full checked semantic path rather than just the
leaf field declaration shared across containing instances.

`CallableInfo` is an ordinary descriptive carrier with separate concrete-machine
and trait-requirement cases. It records exact declaration, application, and
contract identity — not a function pointer, callable value, selected provider,
or conformance witness. It serves as the type of an identity-only
[static parameter](generics.md#declaration-identity) and as a canonical static
argument. Used in a domain policy, a requirement descriptor authorizes calls
only through that requirement and its selected implementation; it cannot be
turned back into a callable or recover a binding. A bare trait never stands for
all of its current or future requirements.

Mixed arrays of concrete and requirement callable descriptors are homogeneous.
`FieldInfo` cannot enter those arrays or a caller-list parameter, and no
untyped symbol handle or string comparison substitutes for either type.
Ambiguous overloads reject rather than picking a signature from a caller-list
context. Generic selectors preserve exact applications and substitutions under
ordinary generic identity rules, and unresolved applications cannot be
relabeled as concrete identities.

Constructing, copying, or serializing descriptors grants no authorization;
consumers verify exact identities, scope, and correspondence. Private issuer,
reader, writer, consumer, and cleanup descriptors keep only the existing domain
route-metadata exception, and reflection never exposes them as callable APIs.

### Formal-parameter selectors

`|reflect|::parameter(Requirement::formal)` selects an exact declared formal of
a boundary machine requirement and returns `ParameterInfo`. This is descriptive
core vocabulary — not a keyword or general access to machine locals. Its
operand must be a qualified formal declaration, not a parameter value holding
another selection.

`ParameterInfo` records the owning requirement and application, exact formal
identity, complete declared type and lifetime relationships, and signature
revision. It is neither an argument value, a borrow, a native argument slot,
nor authority to call the requirement. Missing, ambiguous, inaccessible, or
wrong-kind operands reject; matching names or types never substitute for
identity. `FieldInfo`, `CallableInfo`, and `ParameterInfo` are distinct types,
not interchangeable handles.

In a
[Build-owned table binding](../build/foreign_bindings.md#function-table-bindings),
formal and field selectors follow product-reference rules so Build can keep
them for product resolution without executing product code. The binding
consumer checks that the formal belongs to its exact requirement and borrows
the exact table application containing the selected field. Ordinary visibility
and admission rules still apply; reflection grants neither table access nor
trust in the stored function.

## Schema and layout

`|reflect|::TypeSchema` describes semantic structure, whereas
`|layout|::Schema` is the target-resolved input to a layout policy. A checked
correspondence maps each semantic member to its physical field key and
validated plan, rejecting mismatched owners, applications, revisions,
relevance, or cases. There is no second offset calculator, and semantic member
indices are never byte offsets.

Semantic data stays layout-neutral. A selected representation application joins
that exact schema to its policy and physical geometry, and transparent aliases
change neither semantic identity nor representation. Fixed-memory families and
variable-length encoded carriers keep their distinct projection and conversion
capabilities under the
[representation contract](../layouts/plans.md#representation-applications).

Code can query geometry only after validating the selected
[layout plan](../layouts/plans.md). Core `size_of::<Target>()` and
`align_of::<Target>()` read that same plan instead of re-interpreting semantic
schema fields. A layout cannot inspect its own unfinished result; dependency
cycles reject. Erased fields have no physical field key or access decision.
Target-independent descriptions do not quietly pick up target geometry
dependencies; consumers that query geometry record those dependencies
explicitly.

## Access owner and delegation

A reflection query elaborates under its lexical author's dependency and
visibility authority for an explicitly selected authorized `Target`, without lending
the caller's access context to generic library code. Merely carrying a foreign
`Target` never authorizes selecting its fields, even if its owner publishes structural
data. [Package selection](../packages/boundaries.md) stays separate from
carrying a type.

An authorized owner can write a visitor or checked projection operation and
pass it through a callable requirement or explicit conformance. The receiving
library invokes that operation without gaining permission to enumerate `Target` or
inspect field types recursively; recursive descent uses each field type's own
explicitly selected operation. Metadata keys and editable flags are never
delegated accessors.

Structural visibility never overrides
[domain-owned access policy](domains.md#domain-owned-read-and-write-authority).
Enumerating field descriptions grants neither reader nor writer authority over
a value. Runtime visitors and generated codecs need the same authorized,
subject-bound access as handwritten code; compile-time execution and reflective
projection cannot bypass the policy.

An initial schema query requires complete authorized structural visibility: it
never hides inaccessible members while claiming full coverage. Fields and cases
inherit their semantic owner's visibility, with no new per-field privacy
syntax. Public wrappers obey ordinary public-signature exposure rules, and
private realization identities in a selected conformance never become
consumer-nameable declarations.

Semantic opacity beats equal layout: a quotient never exposes its
representative through reflection, and only an observer licensed by its checked
[quotient contract](../proofs/quotients.md#formation-and-representation) may
inspect it. Routed authority, private storage, and BindingPrivate operations
keep their own access rules.

## Typed runtime visitation

`|reflect|::visit_runtime_fields<Target, Visitor>` specializes the chosen callback
for each immediate non-erased field of a record, taking the borrowed value and
the callback's explicit context. Calls use standard exact requirement and
generic-family matching, needing no anonymous expression or generated capture
environment. The elaboration below shows the semantics, not a new runtime
interpreter:

```text
Player { health: u32; speed: f32; }

visit_runtime_fields::<Player>(player, visitor):
    visit_field::<u32>(visitor, health_description, @player.health)
    visit_field::<f32>(visitor, speed_description, @player.speed)
```

The compiler resolves each member, exact owning application, complete field
type, callback selection, and typed projection, checks every call, and emits
ordinary calls before Terminal Psi. Per-member specialization is required
semantics, not an optional optimization: looping at runtime over homogeneous
FieldInfo records cannot turn a runtime record or TypeKey into a generic type
argument.

Runtime visitation visits every non-erased field, including zero-sized linear
or authority-bearing fields. Declaration inspection also sees erased fields,
which receive no runtime borrow. An empty record invokes no callbacks. Default
order is source declaration order, not physical placement or stable-number
order; recursive descent and alternate orders require explicit library policy.
An unsupported included field rejects with its path and failed obligation.

Each callback gets a valid field subloan and a fresh reborrow of the context.
Those call-scoped loans can close before the next field call, while loans
stored inside the context keep their own lifetimes. Shared inspection neither
consumes nor copies the record or its linear fields, and references are not
silently dereferenced for recursive traversal. Retaining a loan needs a valid
declared relationship; ordinary escape rejection needs no general
outlives-bound syntax.

Field type binding preserves all domain qualifications, keeping exact type
equality separate from argument compatibility. A selected adapter may write an
allowed [domain cast](domains.md#domain-casts), naming every removed predicate
or routed domain; the visitor never strips qualifications to find a callback.
Owned claims still need transfer or disposition. A descriptive encoder may
borrow an owned claim without consuming it, and encoding its bits neither
transfers custody nor lets a reader reconstruct its authority.

## Sum coverage

A sum visitor reports the active semantic case once, then visits that case's
runtime payload fields in declaration order. It still invokes the case callback
for payloadless cases so consumers can distinguish them.

Under [record or sum data](data_and_literals.md#records-sums-and-nested-declarations),
a record can hold a sum in a field alongside other fields; apply a sum visitor
to that field and compose both visits explicitly when needed.

The compiler compiles callback applications for every admitted case, skipping
cases whose payload is
[proved uninhabited](patterns.md#coverage-and-domain-tests). Execution tests
the discriminator and projects only the active payload. Semantic case identity,
wire numbers, and runtime discriminators stay separate, leaving wire tags to
the encoding library. Active-case evidence stays valid while payload loans are
live. Retired cases remain metadata, never executable cases.

Partial consumers can use an explicit ordinary return value to stop early or
skip members. Early stop follows ordinary return and loan rules, never a
nonlocal return from the callback's author. A full-coverage operation cannot
report success after silently skipping fields or cases.

## Explicit operation selection

An encoding or inspection policy is an explicit ordinary machine specialized
per discovered member. Type rules supply reusable defaults while exact member
rules override specific fields, so a 40-field record across five types needs
only five type rules rather than 40 entries. Generic adapter families can cover
parameterized applications without enumerating every capacity or qualification
combination.

An encoding library policy has this shape:

```text
encoding_policy::<Value>(field: FieldInfo,
                       selection: @mutable EncodingSelection<Value>)

    if field is the special timestamp member:
        EncodingSelection::select::<UnixTimestampEncoding>(selection)
        return
    apply the explicitly selected type rules
```

FieldInfo identifies the member while the compiler supplies Value statically.
EncodingSelection is a library-defined scoped selection context passed
explicitly, not a runtime conformance lookup table. `select` names an exact
conformance application or machine matching its requirement; naming an encoder
data type alone never triggers conformance search. Generic conformance
arguments follow ordinary explicit-selection rules.

The selection context pins the member, qualified field type, and required
operation. Every included field must get exactly one valid selection on every
successful policy run: missing or duplicate selections reject (no
last-write-wins). Explicit policy failure need not produce a selection, and a
partial-coverage contract may allow explicit exclusion while tracking coverage.
Skipping a callback due to failure is never a successful omission.

Contracts or linear selection obligations can express these rules, whereas a
mutable context parameter alone does not. The compiler independently verifies
the finalized selection set for coverage and full requirement refinement, not
just operation names or signatures.

Authored control flow sets member-override precedence and type-rule order. A
table helper must reject duplicate member overrides and define its type-rule
ordering or disjointness explicitly. There is no ambient default, most-specific
search, import-order precedence, or arbitrary tie-breaker, and different
members of the same carrier can pick different encodings.

Member keys come from the authorized schema. An ordinary static name lookup can
find a member or report failure, after which selection keeps the resolved exact
key instead of the string. No field-declaration generic binder such as
`member::<Player::health>()` is needed. Display labels and policy flags remain
ordinary data, and forged or stale key/type pairs reject before projection.

## Selection evaluation and retained results

Selection uses the same staged per-member machinery as encoding, with different
arguments and evaluation eligibility. The policy sees descriptions and its
static environment, never a runtime object's contents; it picks an encoder
without running runtime output or device I/O.

The typed selection operation is compiler-recognized behavior, not reused
provider selection. It records an exact static declaration or application
choice inside the evaluation-local selection context, without mutating global
compiler state, acquiring Build authority, adding provider-plan rows, or
bypassing visibility and conformance checks.

The evaluation root owns the selection context, lends it explicitly to the
policy, and freezes completed choices into an owned symbolic result snapshot,
so policies need not return first-class conformance evidence. Hermetic
evaluation returns that snapshot with no escaping mutable argument, evaluator
reference, host address, or out-of-band compiler mutation. Recorded choices are
descriptions, not self-proving: validation resolves their exact declarations
and rechecks member, type, requirement, and scope before emitting calls.
Building a snapshot never grants selection authority.

Policy code, static inputs, selections, consulted target dependencies, and
schema revision all enter retained derivation dependencies; runtime context
values cannot influence compile-time selection. Reflection adds no facility for
returning runtime machine symbols or treating conformance evidence as ordinary
generic value atoms. Runtime [machine values](machine_values.md) still require
closed selection and callable-contract refinement; metadata alone is never an
executable descriptor.

## Contracts, recursion, and resources

Every generated call obeys ordinary preconditions, post-state, effects,
suspension/blocking acknowledgements, failures, crashes, and custody. Having
finitely many fields does not prove callback termination. Static callback reach
follows [automatic propagation](effects.md#static-callback-reach-dependencies)
without new effect-forwarding syntax, while suspension and blocking stay fixed
by the requirement. Empty specialized reach does not waive other hermetic
evaluation rules.

Recursive derivation keys on exact type application, selected operation
contract and realization, and static policy dependencies. Re-entering an active
derivation reuses its pending identity instead of generating another encoder,
though every obligation in the dependency component must still be proved — a
pending entry is never an assumed proof. Infinitely growing specializations do
not collapse into a finite graph by dropping arguments, and exhaustion or
unsupported production fails rather than emitting partial coverage.

Runtime recursion obeys ordinary
[tail-position rules](termination.md#calls-and-productive-loops). Nested
serialization that returns to visit siblings must use explicitly provisioned
work storage or a valid tail-recursive form, with libraries owning work-item
representation, capacity, exhaustion, progress, and reference custody — never a
hidden recursive stack. Cyclic or shared object graphs separately decide
whether to follow, identify, or skip references; a recursive schema alone sets
no traversal policy.

A `some` declaration exposes its abstract binder and field schema. Opening a
value never reveals its concrete witness to generic reflection or creates a
downcast. Dependent projections obey the usual stable-subject and scope rules,
requiring available operations or evidence to inspect the abstract referent
(see [some packages](some_packages.md)).

## Runtime descriptions and access views

An explicit `|reflect|::metadata::<Target>()` call materializes owned, copy-eligible
descriptive data under ordinary constant rules; it may be a library projection
from TypeSchema rather than a separate primitive. Direct visitation keeps no
complete runtime table, though names actually used by generated code still
occupy data. Runtime lookup picks only from already-retained checked
operations, never arbitrary addresses or new type arguments. Independently
compiled tools inspecting saved Psi with no source use the standard verified
[read-only export inspection](../build/embedding.md#read-only-export-inspection)
projection (`{psi}/inspect.omg`), which reuses `|reflect|::TypeSchema` only when
the producer's Build opted in via `Build::retain_export_schemas` and marks
unretained, private, opaque, erased, or target-dependent schemas explicitly
unavailable. Typed dispatch adapters, dynamic invocation, registries, UI hints,
and adapter inventories remain explicit library or build products with ordinary
storage and lifecycle contracts.

Runtime interfaces expose descriptions, getters, setters, factories,
serialization, and invocation separately — supporting one implies none of the
others. Runtime machine values keep selected code separate from explicit state
arguments, and `some` packages keep checked relations between them. Explicit
data arguments keep their ordinary borrowed lifetimes rather than forcing a
static lifetime on every inspectable value. Recursive adapter retention tracks
exact dependencies rather than keeping a global table of every known type.

Ordinary RAM borrows remain ordinary field projections. Packed or fragmented
fields without an addressable reference reject borrowing unless an explicitly
selected copied-read operation supplies the value and contract; the compiler
never invents a temporary referent or alters backing/lifetime identity.

[Access-view inspection](../resources/access.md) shares semantic member
identities while calling its exact authorized access operations. Enumerating a
schema never reads devices, and a general inspector cannot silently issue Take,
atomic loads, or MMIO transfers. Explicitly selected device operations keep
their ordering, effects, supply, residency, extent, and loan evidence.
BindingPrivate rules allow delegation through an authorized public accessor
contract, but names, metadata, and recasts cannot manufacture that access.

## Construction and editing

Decoded documents are not valid instances of the described type. Library
migration and parsing build candidates, while owner-authorized construction
establishes predicates, erased terms, routed evidence, and resources. Selecting
an encoder neither proves decoding is its inverse nor reconstructs grants from
bytes. Stable format numbers, defaults, version migration, and reference
identity belong to codec and library contracts.

Mutable reflection does not automatically accompany borrowing inspection.
Owners expose checked setters or whole-object updates declaring failure,
partial-update, and invariant rules. UI clamps and editable flags are policy,
not proof. Processing metadata never runs a getter, constructor, setter, or
external call just to describe it. Logical collections expose chosen element
operations instead of walking allocator bookkeeping.

## Embedded inspection and edits

[Embedding](../build/embedding.md#reflection-and-debugging) exposes chosen
descriptions and checked callable operations, not a backdoor mutation path.
Even an invariant-preserving setter requires valid access at the call, because
an edit can invalidate stronger live flow facts while keeping the type's domain
true. A work-budget pause keeps the activation's loans, invariant windows, and
restoration debts intact and forbids an editor from borrowing or writing
affected storage. Editors can modify detached candidates, then submit them
through an operation that acquires access and checks the full contract.

Code bodies are not mutable reflection values. Source edits go through normal
compilation, and any other Psi-producing transform must submit a new checked
artifact. Authorized component replacement never transplants old continuations
into edited code. Debug snapshots may describe unestablished storage, but
cannot return it as an established typed value or callable authority.

## Compiler ownership

Psi owns authorized schema queries, semantic member correspondence, typed
policy selection, and per-member elaboration into ordinary checked data and
calls before Terminal Psi. Selection and execution share callable-family
checking while keeping separate evaluation and evidence obligations. Replay
binds declaration, member, application, access scope, policy selection, and
operation together; corrupted descriptions or lookalike user APIs gain no
compiler privileges.

Omega and targets own layout realization, native adapters, ABI, and emission.
Being compiler-known creates no new boundary trait or opaque admission. Logical
schemas, library plans, and runtime tables authorize no source splicing, new
types, arbitrary method invocation, or second layout system.
