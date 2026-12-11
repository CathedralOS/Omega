# Places foundation lane

Staging plan (2026-11-10) for the first lane after route one of
[check on the lowered form](check_on_lowered_form.md). That document records
[what landed](check_on_lowered_form.md#started-before-the-gate-paused-and-resumed).

Right now, the new checker handles only plain integers and Booleans and refuses
any program that builds a record, reads a field, matches a case, or uses a
constant. That blocks almost every real program. This lane teaches the checker
to track storage: each exact place a program touches (`packet.count`, the
payload of `Outcome::Ok`), the root that place belongs to, and a log of every
write in program order. Every later lane needs those three tables, so building
them once here avoids duplicating them later.

This lane excludes references, loans, windows, and ownership transfer — those
belong to the first parallel group. It adds no new proving method either. Field
bounds, data `requires`, and payload access become obligations or structural
checks over the tables, and the existing route-one prover discharges them
through `proof/admission`.

## Scope

### In

Each row names the source construct, the Terminal Psi form elaboration
emits, and the sentence it implements. Quotations are verbatim.

| Source construct | Terminal Psi form | Specification |
| --- | --- | --- |
| A `data` type with fields, as a formal, local or result | Structural root (`StructuralPlaceDeclaration`), `ScalarType` leaves under `Segment::Field` | [ownership](../../spec/terminal-psi/ownership.md#roots-continuations-and-order): "Parameter, named-local, and call-result roots retain distinct establishment identities. A result ordinal is not a parameter index." |
| Record literal `Record { first: first_value, second: second_value }` | Operands in authored order, then `EstablishRecord { fields }` with `RecordFieldValue::Scalar { range_obligation }` | [structural access](../../spec/terminal-psi/structural_access.md#complete-record-construction): "`EstablishRecord` produces one exact `OperationResult` record from a complete roster of declaration-identified field operands." and "Each operand is evaluated in authored order before this operation. Establishment is atomic after all operands are available". [Expressions](../../spec/language/expressions.md#evaluation-schedule): "Record or case literal \| Authored field-expression order." |
| Case literal `Choice::Branch { payload: payload_value }`, payload-less `Choice::Branch` | `EstablishScalarCase` / `EstablishStructuralCase { result_case, fields }` | [data and literals](../../spec/language/data_and_literals.md): "Case values always use their carrier-qualified member path." and "No raw integer silently establishes a sum value." |
| Field read `record.first`, nested `record.first.second` | `PrimitiveScalarRead { source, path }`; one `ExactPlaceId` per projection | [expressions](../../spec/language/expressions.md#calls-places-and-temporaries): "Dot access remains data-field projection; it does not select or invoke a machine." [Ownership](../../spec/terminal-psi/ownership.md#claim-paths): "Record segments use the exact field identity". |
| Field write `record.first = next_value` on an owned local | `StructuralScalarFieldStore { destination, path, field, value, range_obligation }` | [structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary): "A bounded integer field store additionally retains its own `range_obligation`; unbounded fields must not carry one. ... using only pre-write facts. The completed write's new field equality cannot prove its own validity." |
| Whole assignment `record = Record { ... }`, `choice = Choice::Branch { ... }` | Construction, then `StoreStructuralField` with no path (whole replacement) | [structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary): "A whole record assignment constructs its operands before replacing the destination through the ordinary structural replacement operation." and "Root, field, and indexed destinations do not change construction semantics or decompose the assignment into member stores." |
| Case test `choice in Choice::Branch` | `StructuralCaseMembership { source, path, case }`, a Boolean value | [structural access](../../spec/terminal-psi/structural_access.md#case-observation): "Its case identity must belong to the exact selected sum type; matching case spellings in another type supply no authority. The source must be readable and established on every incoming path." |
| `match` and `transition` over a sum, with payload bindings and `_` | `StructuralCase { source, path, cases }` terminator; payload reads on the selected edge | [patterns](../../spec/language/patterns.md): "A dispatch evaluates its subject once, tests alternatives in authored order, and executes only the selected arm." and "Every dispatch must cover the admitted subject. Missing runtime coverage is a compile error, not an implicit trap or fallthrough." |
| Value-position `match` | The same terminator; arms join with the result as a block parameter | [expressions](../../spec/language/expressions.md#evaluation-schedule): "Value-position `match` \| Subject once; first matching arm only." |
| Payload field read or write `choice.payload` under a case fact | `PrimitiveScalarRead` / `StructuralScalarFieldStore` with a final `Segment::Case` step | [structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary): "Each `Case` step requires source admission to establish the selected case for the same root and prefix at the read's observation epoch. A dominating membership test or dispatch supplies that fact. Otherwise the case holds when every other declared case of that sum is refuted." and "A write to the sum or any prefix retires these facts". |
| Record pattern `let Record { first, second } = record;`, arm payload bindings | Field reads of the subject; each binding is the read's value | [patterns](../../spec/language/patterns.md#irrefutable-data-bindings): "A pattern that can fail rejects; a binding introduces no hidden branch, trap, fallback or runtime assertion." |
| Data `requires` (default domain) on construction and on writes | Obligation `DataDomain` (below) at `EstablishRecord`, `Establish*Case`, field store and whole store | [data and literals](../../spec/language/data_and_literals.md): "Construction and every restoring write prove the owning default-domain clauses." [Structural access](../../spec/terminal-psi/structural_access.md#complete-record-construction): "Record and case construction and scalar-field replacement use the same declaration-owned requirement. The obligation binds the initializer or replacement SSA value, never the old field contents." |
| Field-domain premises at a read | Knowledge row on the read's value | [structural access](../../spec/terminal-psi/structural_access.md#complete-record-construction): "A validated field read or selected-case payload copy instantiates that invariant on its fresh scalar snapshot; other fields and unselected cases provide no premise. The snapshot survives later writes". |
| A primitive local declared without an initializer, assigned later | A root zero-constructed at `EstablishPrimitiveLocal`: its home holds the zero constant, an established value because every builtin scalar admits zero (`local-without-initializer`). A scalar type that zero does not satisfy would be gated, but a constrained scalar type is outside this subset | [dependent values](../../spec/language/dependent_values.md#default-domains-and-zero-initialization): "If zero satisfies the default domain, the value is zero-constructible. Otherwise the type is gated: construction or checked qualification must establish the domain before observation." The sentence "An unestablished local cannot be read" in [structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary) governs declared shared view locals, which stay refused here (references lane), not a plain scalar. |
| A `data` local declared without an initializer (`let value: Stored;`) | `EstablishZeroedStructural`, then a `DataDomain` obligation on the zero value before first use | [dependent values](../../spec/language/dependent_values.md#default-domains-and-zero-initialization): "A zeroed storage representation can be accessed as an established value only after its default-domain obligations hold." [Data and literals](../../spec/language/data_and_literals.md): "The ordinary case-bearing zero representation selects the first declared case and recursively zeroed common fields/payload." `pass/data/prefix_case_pure_sum_retirement` reads such a local and expects its zero. The lane confirms against `state_contracts.md` that the two rows do not conflict, and asks in `OWNER_QUESTIONS.md` if they do. |
| Named `const` of scalar, record or copy-eligible case type | The constant's `materialized_initializer` elaborated in place, at each use, as literal operands and construction | [constants](../../spec/language/constants.md): "`const` names an immutable compile-time value, not runtime storage." and "A constant has no stable address and grants no authority." |
| `requires` / `ensures` clauses that project a formal or `result` (`packet.first == 7`, `result in Choice::Branch`) | Clause terms over the entry content of the formal's place, or over the result root | [fact validity](../../spec/terminal-psi/fact_validity.md#restored-scalar-values): "a valid initialized ordinary storage place at entry may supply its exact reaching value version; it need not have a store inside the current body." |
| Copying a record or case value (`let copy = original;`, passing it by value) | `StructuralLeafCopy` / `StructuralCaseLeafCopy` into a fresh root | [ownership](../../spec/terminal-psi/ownership.md#roots-continuations-and-order): "Plain unrestricted primitive-array, scalar-case, and plain record payloads have no disposal obligation." |

Only `[copy]`-eligible plain data is in: data with no disposal obligation, no
linear or affine field, no reference field and no attached `Drop`. A data type
outside that set is refused as `Unsupported` with detail `type data with
custody`, and the ownership lane serves it.

### Out

| Construct | Why | Owner |
| --- | --- | --- |
| References to a record or a field, `@mutable record.first`, `@write`, borrowed payloads | Needs a loan. [Structural access](../../spec/terminal-psi/structural_access.md#write-only-authority): "`@write Value` borrows an existing valid `Value`; it is not uninitialized output storage." | references and loans |
| A machine whose formal is `@mutable Record` (including `machine Record::update(record: @mutable Record)`) | The write goes through a loan, and a domain repair needs an invariant window: [dependent values](../../spec/language/dependent_values.md#invariant-windows) "Otherwise the write opens a window on the place ... The domain must be proved again at the next consumption point" | references and loans |
| Moving a non-copy field out, partial moves, residual roots | [Ownership](../../spec/terminal-psi/ownership.md#partial-ownership-and-residuals): "Moving a projection makes its ancestor unavailable for whole-value calls, returns, or disposal." | ownership and cleanup |
| Fixed arrays, `RuntimeIndex`, `AllElements`, slices and text | Runtime elements need a bound per write and a may-overlap answer over selector values. [Structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary): "A field or primitive store whose path crosses a runtime element names no canonical leaf". | slices, collections, indices and text |
| Named domains on fields, casts, `qualified` fields | Domain lane: "Attached domains are part of the declared type and change only at a named cast" ([check on the lowered form](check_on_lowered_form.md#the-model-the-checker-holds)) | integers, floats, casts and domains |
| Generic data, `Indexed<const VALUE: Bounded>`, conformances | | generics and traits |
| Loops and recursion, so block parameters on back-edges | | loops, recursion and termination |
| Byte views, representation views, wire schemas, layouts | | second group (`layouts`) |
| Structural `==` between records or payload-bearing cases | The equality expansion needs synthesized structural comparison evidence ([structural predicates](../../spec/terminal-psi/structural_predicates.md)). Payload-less case `==` is in: it is a membership test. | proofs, evidence and quotients |

The checker refuses everything out of scope with `RefusalReason::Unsupported`
and a detail naming the construct. It skips nothing.

## Table design

`terminal-check-tables` already defines the three tables (`bindings.rs`:
`PlaceRow`, `PlaceOrigin`, `Segment`, `WriteRow`, `Content`), which are empty
in the scalar spine. This lane populates them without adding new tables or maps;
every needed lookup uses the existing derived columns (`roots`,
`PlaceRow::children`, `PlaceRow::writes`).

### Places and roots

- **Root.** Elaboration allocates one Terminal `PlaceId` per structural formal,
  local, call result, and constant use, appends a `PlaceRow` with
  `PlaceOrigin::Root`, and records it in `MachineTables::roots`. A scalar local
  remains an SSA value, as in route one, becoming a root only when declared
  without an initializer (below) or lent by a later lane.
- **Projection.** The first operation to name a place interns it by binary
  searching the parent's `children` by `Segment` and inserting it if missing.
  Thus `record.first` maps to one `ExactPlaceId` no matter how many times code writes it.
  Each field resolves once to `StructuralFieldId` against the type reached by
  the prior segment ([ownership](../../spec/terminal-psi/ownership.md#claim-paths):
  "Resolve every segment against the type reached by the previous segment").
  `StructuralPathSegment::Field(TerminalIdentityIndex)` uses the same
  resolution, so the two forms always agree.
- **Payload namespace.** A payload field uses `Segment::Case(case_id)` followed by
  `Segment::Field(field_id)`. The case segment "adds neither physical storage nor an
  independent claim" ([ownership](../../spec/terminal-psi/ownership.md#claim-paths)).
  Different cases under one parent overlap: "Variant payloads overlay, so
  different case identities do not prove disjoint storage"
  ([structural access](../../spec/terminal-psi/structural_access.md)).

One overlap function over parent links serves every lane: two places overlap if
one is an ancestor of the other, or if they share a parent and their segments
are equal or both `Case`. Distinct `Field` siblings never overlap. Later lanes
extend this single function for runtime indices and referents instead of adding
a second relation. This replaces the unused relation `validation/src/places.rs`
was meant to provide.

### The forward write log

Every store, root construction, whole replacement, and entry state appends a
`WriteRow { place, at, content }` with `at` set to
`ProgramPoint::AfterOperation`. A formal's entry content is not a write; it is
already represented by `ValueOrigin::EntryContent { place }`.

To resolve a read, gather the reaching writes to its place or any overlapping
place along every path from entry. Three outcomes are possible:

- **One `Content::Value(stored_value)` or the entry content reaches.** Record a knowledge
  row `read == stored_value` justified by `OperationSemantics(read)`
  ([Fact validity](../../spec/terminal-psi/fact_validity.md): "A primitive read
  may introduce an equality between its copied SSA result and an exact reaching
  stored SSA value. Every actual predecessor must supply that same value").
- **Different values reach on different paths.** Add no equality; the read is
  still valid. Joins in this lane come from short-circuits and value `match`,
  and elaboration does not turn place contents into block parameters:
  "A fact from one arm does not survive the join."
- **No write and no entry content reaches on some path.** Reject the program as
  uninitialized rather than unsupported (see [initialization](#initialization)).

A write never mutates earlier rows. Facts about the old value stay true; the
write only updates which value the place holds from `at` onward. That implements
the fact-transport fix from
[check on the lowered form](check_on_lowered_form.md#corrections-to-fact-transport).

Before a write, facts can capture a live equality between a field and an
immutable value ([Structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary):
"Before a write or mutating/consuming call invalidates current field facts, a
live exact equality between a scalar field and an immutable SSA value may
capture the affected scalar occurrences in those facts."). Because facts here
always refer to values rather than places, this works automatically with no
extra step.

### Initialization

A root declared without an initializer is zero-constructed
(`local-without-initializer`). It starts established whenever zero satisfies its
type's default domain (true for every built-in scalar) and starts gated
otherwise. An unestablished root here is therefore a gated type (or a view
local, which this lane rejects), never a plain scalar. A whole write to the
place — or writes to every leaf beneath it — must dominate every read, whole
copy, call argument, or return of that root on every path. That check runs over
the write log and dominance graph
(`06_terminal-psi-to-terminal-psi/src/graph.rs`); because it is structural, it
produces no proof evidence. Violations return a new closed refusal reason,
`RefusalReason::Unestablished`, reported as a compile error (neither unsupported
nor unproved). Report this addition to `terminal-check-tables` as a refusal
reason, not a new table.

### Obligations

This lane adds one obligation kind and reuses one existing kind.

| Kind | Family | Where | Goal | Discharged by |
| --- | --- | --- | --- | --- |
| `OperationSafety` (existing) | question | each `range_obligation` on `EstablishRecord`, `Establish*Case`, `StructuralScalarFieldStore`, `EstablishPrimitiveLocal`, `WriteOnlyPrimitiveStore` | the field's or local's declared integer range, on the operand value. Terminal semantics states the goal for the operation, as it does for exact arithmetic. | the route-one prover, one proof evidence, `verify_obligation` |
| `DataDomain { operation, clause }` (new) | question | each clause of the owning data type's `requires`, at each construction and each field or whole store into a place of that type, and at each enclosing type on the path for a nested store | the clause with `self` replaced by the constructed or post-write field values. For a field store, the values of the other fields come from the write log at the store point. The goal never names the old value of the written field. | the same prover and proof evidence route |

`DataDomain`'s doc comment quotes [data and literals](../../spec/language/data_and_literals.md)
("Construction and every restoring write prove the owning default-domain
clauses") and [structural access](../../spec/terminal-psi/structural_access.md#complete-record-construction)
("The obligation binds the initializer or replacement SSA value, never the old
field contents."). A clause that tests a case (`self in Choice::Branch && self.payload <= 9`)
uses the `StructuralCaseMembership` value and payload values, keeping every
proposition purely over values.

**Payload access is not an obligation.** It is the structural check in
[structural access](../../spec/terminal-psi/structural_access.md#store-vocabulary)
("A dominating membership test or dispatch supplies that fact."). Elaboration
emits a payload read or write only when one of three conditions holds:

- a `StructuralCase` edge for that case dominates the access with no intervening
  overlapping write;
- the true edge of a `Conditional` on a `StructuralCaseMembership` value for
  that place dominates it;
- a construction established that case and every reaching write is that
  construction.

Otherwise the checker refuses the access as `RefusalReason::Unestablished`.
Checking "Otherwise the case holds when every other declared case of that sum is
refuted" requires refutation proofs, so this lane refuses it instead of
guessing. Dead-arm discharge in [patterns](../../spec/language/patterns.md)
("an explicit proof discharging the dead arm") likewise belongs to the proofs
lane.

**Exhaustiveness is structural.** A `StructuralCase` terminator lists every
declared case or a default edge. Because elaboration builds it from the
declaration's case table, any missing case fails immediately as `Unestablished`
at the terminator.

**Knowledge this lane adds** (using existing `knowledge` rows and
justifications):

- the read equality above (`OperationSemantics(read)`);
- the owning data type's `requires` instantiated on a read's fresh value
  (`OperationSemantics(read)`) when the root holds an established value of that
  type ("A validated field read ... instantiates that invariant on its fresh
  scalar snapshot");
- the membership value on each `StructuralCase` edge, using `#2305`'s
  `BranchCondition` row so case facts and branch facts share one path.

### One route, no second carrier

AGENTS.md stop rule 6 applies to every row above:

- Field bounds reuse `OperationSafety`. Terminal Psi already provides
  `range_obligation`, so a separate "field range" kind would duplicate the same
  check.
- `DataDomain` covers record construction, case construction, field stores, and
  whole stores with one kind instead of one per site.
- `prove.rs` decides everything through `verify_obligation`. The prover stays
  field-unaware, seeing only values and propositions after the write log
  resolves places to values.
- **Values-only propositions.** `semantic_vocabulary::Proposition` includes
  structural variants naming `PlaceId` plus a canonical path alongside
  `ExactPlaceId` (`terminal-check-tables` README, "Open"). This lane commits to
  **values only**: knowledge never names a place, storage reads enter as their
  resulting values, and the checker refuses any contract clause that requires a
  structural `Proposition` variant. That keeps a single form and settles the
  open question for later lanes.

## Measures and acceptance

This lane finishes when all five criteria hold:

1. **Kernel-checked evidence.** `verify_obligation` accepts a proof evidence record for
   every discharged `OperationSafety` and `DataDomain` obligation. Report counts
   per kind with denominators and the core's `Judged` / `Refused` split.
2. **Decisions keyed on text: 0.** Field and case identities come strictly from
   `StructuralFieldId` / `StructuralCaseId`, resolved once. If typed trees carry
   only a spelling, refuse with `Unserved::Spelling` and fix the upstream stage
   (identity must be fixed before elaboration). For constants, read
   `materialized_initializer` rather than the text in
   `EvaluatedConstant::Encoded(String)`.
3. **Silent drops: 0.** Every refusal path returns `Checked`. Extend
   `every_obligation_has_exactly_one_verdict` to `DataDomain`, and add a test
   verifying that every `PlaceRow` read either has reaching write/entry content
   or produces a refusal.
4. **Routes per obligation kind: 1.** One prover and one `verify_obligation` path;
   one structural check each for initialization and payload access.
5. **Lines added per construct.** Report lines added to
   `typed-trees-to-terminal-psi`, `terminal-psi-to-terminal-psi`, and
   `terminal-check-tables` for each row of the [in-scope table](#in). This
   tracks the design's stop rule: later constructs should cost less code than
   earlier ones. Route one's baseline is 7,618 lines across those three crates,
   including tests (`#2305`); no target is fixed until this first lane measures
   one.

### The split of `typed-trees-to-terminal-psi`

The design calls for per-family modules once route one passes. At `#2307`,
`read.rs` is 2,110 lines and `lower.rs` is 1,051, each mixing every family. The
lane's first commit splits them with no behavior change, verified by running the
existing test suite untouched.

| Module | From | Holds |
| --- | --- | --- |
| `read/machine.rs` | `read.rs` | declaration and signature admission, formals, the subset gate |
| `read/types.rs` | `read.rs` | `scalar_type`, the `builtin_type_atom` route, literal landing; gains nominal data |
| `read/contracts.rs` | `read.rs` | `requires`, `ensures`, `crashes`, `result` identity |
| `read/statements.rs` | `read.rs` | locals, assignment, crash statements |
| `read/expressions.rs` | `read.rs` | scalar operators, short-circuit, slots |
| `read/calls.rs` | `read.rs` | callee resolution, applications, selections |
| `read/transitions.rs` | `read.rs` | arms, guards, dispatch subjects |
| `read/places.rs` (new) | | data types, field and case resolution to dense identities, record and case literals, member paths, patterns, constants |
| `lower/control.rs` | `lower.rs` | blocks, edges, short-circuit joins, returns |
| `lower/operations.rs` | `lower.rs` | scalar operations and their obligations |
| `lower/calls.rs` | `lower.rs` | invocations, crash continuations |
| `lower/places.rs` (new) | | roots, interning, the write log, construction, stores, `StructuralCase` |
| `outcome.rs`, `canonical.rs`, `body.rs` | unchanged | `body.rs` gains the place statement and expression kinds |

`terminal-psi-to-terminal-psi` adds `places.rs` for the read equality, case
membership rows, and the initialization and payload-access checks. Leave
`prove.rs` untouched unless a kernel rule is missing, and report any missing
rule instead of working around it.

