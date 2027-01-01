# Check tables

The lowered-form checker reads and writes these tables, and every lane adding a
construct family builds against them. They store facts about one machine's
unsealed Terminal Psi module as rows keyed by dense IDs, so no check needs a
name, printed expression or path string. This crate defines types only—no
elaboration, checking or prover—and implements the design in
[check on the lowered form](../../../../../../wiki/drafts/designs/check_on_lowered_form.md).

[The lowered program](lowered_program.rs) is stage 05's output.
[`program`](program.rs) owns the unsealed module and its checking rows.
[Formation and witness records](compilation.rs) record the IDs of demanded
generic forms and conformance implementations. [`names`](names.rs) and source
spans exist solely to map diagnostics back to source. Typed source records and
Build operands stay in the producer/driver publication envelope outside this
source-free crate.

## What each table holds

Every table is an `IdTable`: a flat `Vec` indexed by ID. Elaboration allocates
each ID via `IdTable::push`, so IDs are dense from 1 and lookup is direct
indexing.

| Table | Indexed by | Holds |
| --- | --- | --- |
| `values` | `ValueId` | One evaluated scalar: its type and single origin. Writes never mutate it. |
| `knowledge` | `KnowledgeId` | A proposition over value IDs, where it becomes available, its justification and its premises. It never becomes false. |
| `propositions` | `PropositionId` | The proposition stated by each knowledge row. Machine-local and minted by `push`: Terminal Psi stores contract propositions inline with no table. |
| `places` | `ExactPlaceId` | A root place, or a parent place plus one typed segment (field, case, fixed index, runtime index named by its captured selector value, or descriptor extent metadata), with sorted children. |
| `roots` | `PlaceId` | The `ExactPlaceId` of each root place. |
| `obligations` | `ObligationId` | Claims, loans, windows and debts (conserved across edges) and proof questions (proved at one site). |
| `edges` | `EdgeId` | Source, destination, and the fate of every conserved requirement crossing the edge. |
| `invocations` | `InvocationId` | Entry operation for ordinary and terminal calls: callee, ordered actuals, and one requirement per callee clause. |

During construction a machine can add projections to its place table. After
lowering, [place rows](tables/place_rows.rs) share repeated path segments and
store each parent's ordered children in a contiguous range. [Storage
observations](tables/machine_values.rs) share descriptors while retaining each
exact place and value ID. Both tables check every index before narrowing it.
A later edit opens the affected table in its original ID order.

The mutable omission tables name the literal constructor, generated structural
defaults placed in its fields, and the store when the literal directly
initializes a mutable destination. The checker follows those operation IDs to
actual field paths when checking pending predicates and vacancies against later
reads and writes. A block's normal exit also lists locally bound homes ending
scope there, letting the checker enforce the same predicate on copyable locals
even when the edge needs no runtime cleanup.

`ValueId`, `EdgeId`, `ObligationId`, `MachineId`, `BlockId`, `OperationId` and
root `PlaceId` come from the lowered form itself so the checker and emitted
product share IDs. `ExactPlaceId`, `KnowledgeId` and `InvocationId` belong to
this crate because the lowered form has no IDs for them (`PlaceId` names roots
only). `PropositionId` is reused from the vocabulary, but here it is
machine-local and indexes `MachineTables::propositions` rather than named module
proposition declarations.

## The mathematical signature

Data containing itself by value has no runtime storage, so it and machines over
it live outside machine tables in one compilation-wide table,
[`MathematicalSignature`](mathematics.rs), stored in
`PreparedCompilation::mathematics`:

- **Declarations**, in dependency order as kernel terms: each data declaration
  as the entries `PlainData` produces (canonical trees, one definition per case,
  and an induction principle), and each value-returning machine as a definition.
  A machine dispatching on a formal lowers to induction over that formal's data,
  recording the motive and each case branch in `FunctionCases` so stage 06 can
  evaluate it on a case without inspecting term structure.
- **Records**: a caseless record whose fields are all mathematical data lowers
  to one definition—the product of its field types (`Record`). It has no
  constructor entry; values are field tuples and fields are projections.
- **Quotients**: when a program declares a quotient of mathematical data, the
  table begins with the kernel's quotient declarations (`Scheme`) at fixed
  positions. Each quotient adds two entries: its relation over two base-type
  values, and the quotient type (`Quotient`, naming both entries). Quotient
  operations (`Quotient::lift`, `Quotient::define`) add no entries; they add the
  statements their theorems must prove.
- **Data indexed by values**: when declared, the table begins with the kernel's
  indexed-family declarations and an integer vocabulary (`Scheme`; `integers`
  gives its position). Each declaration holds the five functions built by the
  kernel (`families`). A theorem over one is a law over the index formals with
  proof `LawProof::Family`: per case, what the declaration requires, each
  child's index, which children cite the theorem, what the step requires, and
  strict rank decrease at each cited child (`descent`, using `natural`: no
  unsigned value is negative). A runtime machine building such data adds one
  `LawProof::Integers` law per case requirement, quantified over the machine's
  value parameters.
- **Laws**: one per `ensures` equality of a machine over mathematical data. Its
  proof lists body citations—per case on formal dispatch (induction), and per
  nested split (`LawSplit`) on a name or computed value. Laws over fuel-defined
  machines induct on fuel (`LawProof::Fuel`). A call's owed premise is also a
  law over all in-scope variables. Value-returning machines also have a
  definition entry the statement may reference. `requires` equalities become
  premises supplied after the formals. A law's statement has no body and can
  cite only earlier entries, preventing circularity and enforcing citation
  order. A law required by something else (a trait requirement, quotient, or
  quotient operation) stores that expected statement in `DeclaredLaw` with its
  premises, equality, and mismatch reason.
- **A law's script**: the calls in its body, per case on dispatch. Calling
  another law cites its statement entry; calling itself on a field of the
  dispatched case is the induction hypothesis (stage 05 rejects any other
  recursive argument).
- **Licenses**: laws allowing proofs to regroup or reorder an operation's
  operands, or distribute one operation over another, without explicit citation.
  A law qualifies when it satisfies a trait-application requirement and states
  associativity or commutativity of a sibling operation, or distributivity of
  one over another; `operand_law` is the single reader of these shapes. Stage 05
  reads one-operation licenses before distributivity laws and before other
  machines so any law can use them regardless of source order. Matching shapes
  that satisfy no requirement license nothing.
- **Identity tables**: one per generic check form with const record parameters
  (`IdentityTable`, keyed by declaration and form position). It holds everything
  shared across the form's Identity goals: base types, trait operations applied
  through record parameters (`StaticRecordBinding::applied`), and laws stated by
  those traits. Each law is the `ensures` equality of the record's law
  requirement written over its formals (`ClauseOperand::Formal`), structural
  formals first; laws with premises or partial-formal references are excluded,
  and citing them fails. Stage 06 checks the table once per form and starts each
  check from it, adding only local inputs (`extend_signature`). Missing trait
  operations, missing laws, or a rejected table cause the goal to fail.

Stage 05 builds the table
([`signature.rs`](../../pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/read/typing/signature/signature.rs);
Identity tables in
[`identity_tables.rs`](../../pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/compilation/identity_tables.rs)).
Stage 06 checks each declaration once with the kernel and checks each law
([`laws.rs`](../../pipeline/03_check/06_lowered-program-to-checked-program/src/proofs/laws/laws.rs)).
On acceptance, stage 06 writes each data declaration (including quotients) into
the root module's Psi mathematical carrier table under stage 05's type identity
text. Law proof evidence records are not published (owner decision, 2026-11-23): a Psi
receiver trusts its producer and does not replay proof evidence records
([publication and separate consumption](../../../../../../wiki/spec/terminal-psi/product.md#publication-and-separate-consumption)),
so published law proof evidence records would go unchecked. Psi theorem root and Id
formation rows also have no field for plain-data laws; add one when a consumer
needs it. Other names and source positions in the table serve diagnostics only.

## Rules every lane relies on

A lane is one piece of work teaching the checker a construct family.

- **Identities never cross `MachineTables`.** They are untagged machine-local
  integers. `row()` rejects out-of-range IDs, but an in-range ID from another
  machine silently indexes the wrong row. Every checking API therefore takes one
  `MachineTables` and only IDs from it; cross-machine calls go through
  `InvocationRow` (`MachineId` plus clause positions).
- **Equal place IDs mean the same place; unequal IDs do not mean disjoint
  places.** A root overlaps every projection beneath it, and `FixedIndex(3)`
  overlaps `RuntimeIndex { selector }` when `selector` is known to be 3. The
  checker decides overlap from parent links and known selector values; never
  treat unequal IDs as disjoint.
- **Lookups are derived columns, not maps.** Roots look up by `PlaceId`
  (`MachineTables::roots`) and children by segment (`PlaceRow::children`, sorted
  for binary search), populated during elaboration. If a lane needs another
  lookup, stop and report it—never add a map.

## Descriptor extent observations

`Segment::Extent` projects the current `u64` length of an exact borrowed byte
descriptor using existing place interning and reaching-write walks. Replacing
the descriptor or calling an overlapping mutable operation invalidates earlier
contents; a previously read count stays an immutable scalar snapshot.
[Byte views](../../../../../../wiki/spec/terminal-psi/byte_views.md#values-and-observations)
require observing that exact descriptor, and input requirements name its
`ViewExtent`. An observed formal's extent uses `EntryContent` like a scalar
field; a fresh read equals that entry snapshot only while the write history
still holds it. This projection stays within the descriptor's ownership and adds
no physical field, storage or ownership requirement.

## What a lane may add

Lanes add proof questions through existing requirement kinds:

- **An obligation kind:** a variant of `obligations::ObligationKind` whose doc
  comment quotes the specification sentence creating it, plus a row in the table
  below.

Closed refusal reasons and typed metadata projections extend their existing
enums with the same spec citation, as `Extent` does above.

A justification (`values::Justification`) is different: lanes never add or
repurpose one. Adding a new reason a knowledge row can hold changes this
contract and requires its own PR quoting the governing spec sentence.

Lanes never add a table, a second ID for an existing concept, a map keyed by an
ID, or a field storing names, printed expressions, path strings or formatted
handles. Text belongs only in `Refusal::detail`. If a lane seems to need one,
stop and report why.

Every checking step returns `Checked<Value>`: a row or a `Refusal` with a closed
`RefusalReason`, the machine and the lowered `Construct`. Steps cannot return
"nothing", and unhandled constructs must refuse as `Unsupported`, never accept
by default.

Four refusal reasons judge the program; the rest describe the checker:
- `Unproved`: a proof requirement's evidence failed to check.
- `Unestablished`: a place is read, copied, passed or returned on a path where
  nothing initialized it. Locals without initializers are zero-constructed
  (`local-without-initializer`), so for plain storage this flags zeroed storage
  of a gated type
  ([dependent values](../../../../../../wiki/spec/language/dependent_values.md#default-domains-and-zero-initialization):
  "Otherwise the type is gated: construction or checked qualification must
  establish the domain before observation."). This structural check reads the
  write log and CFG without creating a table row or proof evidence. Two sum checks
  share this reason: naming a case payload where the case is not proved on every
  path (structural_access.md: "Each `Case` step requires source admission to
  establish the selected case for the same root and prefix at the read's
  observation epoch"), and a dispatch missing an edge for a declared case
  ([patterns](../../../../../../wiki/spec/language/patterns.md):
  "Missing runtime coverage is a compile error, not an implicit trap or
  fallthrough").
- `Conflict`: two live loans collide (overlapping places with exclusive access,
  or an exclusive reborrow of shared storage)—a resource check with no
  proof evidence.
- `Unsupported`: the checker does not handle the construct yet; this makes no
  claim about the program.

## Logical applications

A supplied theorem can establish a fact without running a machine.
`TheoremApplication` records fixed subjects and each `TheoremRequirement` on an
ordinary edge. `Justification::TheoremGuarantee` exposes the substituted
conclusion only at that edge's unique successor, so the source edge cannot use
the conclusion to prove its own premise. These rows reuse existing value, edge,
obligation and knowledge IDs and create no invocation, runtime operand, storage
access or effect permission.

## What the tables cannot say yet

Lanes hit each limit below, reported it, and read the fact directly from the
lowered form instead.

- **Where a copy's contents came from.** `Content` cannot say "what that other
  place held". Whole copies log `Overwritten`, and the checker reads the source
  from that row's operation.
- **Which case a construction established.** No `Content` variant names a case,
  so case literals log `Overwritten` on the root and the checker reads
  `result_case` from the establishing operation.
- **That a sum holds a case on an edge.** `StructuralCase` has no Boolean
  value and knowledge names only values, so the selected case lives in
  `terminal-psi-to-terminal-psi`'s structural payload check. What the edge
  *binds* is value-level (each payload parameter equals its payload leaf), so it
  becomes a `Justification::DispatchBinding` knowledge row.
- **A domain debt on a data type's `requires`.** `ObligationKind::DomainDebt`
  uses a `DomainSemanticId`, which data `requires` clauses lack (they live on
  the type declaration by position). An invariant window over one is therefore
  tracked from the opening write's `DataDomain` row to its consumption points in
  `terminal-psi-to-terminal-psi`, not as a conserved row here.
- **What a call supplies for an erased formal.** `Actual` holds only values or
  places. An `[erased]` scalar formal takes an unevaluated term
  ([proof contracts](../../../../../../wiki/spec/proofs/contracts.md#explicit-erased-bindings):
  "Construction supplies the erased term"), so `InvocationRow::actuals` holds
  only runtime actuals and the checker reads erased terms from
  `erased_arguments` aligned with `erased_scalar_formals`.

## Obligation kinds

| Kind | Family | Created by |
| --- | --- | --- |
| `Claim` | conserved | [ownership](../../../../../../wiki/spec/terminal-psi/ownership.md): "Structural ownership is an exact live set of roots, projected claims, and remaining subtrees" |
| `Loan` | conserved | [loans](../../../../../../wiki/spec/terminal-psi/loans.md): "Loan resource \| Exact occurrence, owner lineage, captured place, access, parent lifetime, and restoration obligation." The lender is the owner, a parent loan of the machine, or the incoming loan at a borrowed formal (`Lender::Incoming`: "A direct reborrow names its immediate parent resource"). |
| `RestorationWindow` | conserved | [language ownership](../../../../../../wiki/spec/language/ownership.md#borrowed-storage-invariant-windows): "records a restoration obligation on the original place and loan" |
| `DomainDebt` | conserved | [dependent values](../../../../../../wiki/spec/language/dependent_values.md#invariant-windows): "The domain must be proved again at the next consumption point" |
| `EstablishmentDebt` | conserved | [dependent values](../../../../../../wiki/spec/language/dependent_values.md#invariant-windows): "may open initial target-establishment debt before a valid target value exists" |
| `TheoremRequirement` | question | [logical hypotheses](../../../../../../wiki/spec/proofs/mathematical_bindings.md#logical-hypotheses-and-machine-use): "application supplies their proof at the exact substitution." One per aliased premise on the application's edge, before its unique successor uses the conclusion. |
| `CallRequirement` | question | [fact validity](../../../../../../wiki/spec/terminal-psi/fact_validity.md): "one exact obligation for every callee `requires` clause" |
| `IntegerWidthPositive` | question | [width-indexed integers](../../../../../../wiki/spec/language/numeric_values.md#width-indexed-integers): "Generic formation proves positivity under the declaration's static requirements." One per static width input used by the machine's declared types at entry, including unread borrowed storage and zero-length array elements. |
| `OperationSafety` | question | [control flow](../../../../../../wiki/spec/terminal-psi/control_flow.md): "Each partial operation still proves its own safety" |
| `AssemblyInstructionContract` | question | [privilege and trap-frame instructions](../../../../../../wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions): architectural obligations for `mov cr3`, `iretq`, `sysret`/`sysretq`, and `fxsave64`/`fxrstor64` (page-aligned canonical CR3 root, canonical RIP/RSP, valid Ring-0/3 selectors, safe RFLAGS, valid STAR/LSTAR MSRs, 16-byte FXSAVE buffer alignment). |
| `DataDomain` | question | [data and literals](../../../../../../wiki/spec/language/data_and_literals.md): "Construction and every restoring write prove the owning default-domain clauses." One per (operation, data `requires` clause) at construction, zero-init, or field store into that type or a container; [structural access](../../../../../../wiki/spec/terminal-psi/structural_access.md#complete-record-construction): "The obligation binds the initializer or replacement SSA value, never the old field contents." |
| `RecordIndexCompatibility` | question | [exact matching and evidence transport](../../../../../../wiki/spec/proofs/contracts.md#exact-matching-and-evidence-transport): "An explicitly supplied record value ... may satisfy a destination of the same originating declaration when their non-index type arguments agree, their representations and member contracts agree, and each differing const or value index is proved equal from the facts available at that point." One per differing const/value index on same-family record or requirement-bound selection transport, pointing into `MachineTables::record_index_equalities` and proved from dominating premises before specialization. |
| `ExecutableMembership` | question | [Routed executable tests](../../../../../../wiki/spec/language/domains.md#refinement-and-tests) require a retained approved origin for the exact scalar value or captured storage place. |
| `IrrefutableCase` | question | [Irrefutable data bindings](../../../../../../wiki/spec/language/patterns.md#irrefutable-data-bindings): live facts must prove a case-headed `let` pattern irrefutable without adding a runtime branch. |
| `ArrivalInvariant` | question | control flow: "one obligation for every actual incoming edge" |
| `NormalGuarantee` | question | control flow: "All normal returns ... must establish the published guarantees." One per (normal return edge, clause); names its `PublishedGuarantee`. |
| `PublishedGuarantee` | question | the same sentence: per-clause ID in `ContractClause`, holding when every return edge's `NormalGuarantee` holds (vacuously if no return exists). |
| `CrashCoverage` | question | [calls and outcomes](../../../../../../wiki/spec/terminal-psi/calls_and_outcomes.md#crash): "proves every site guard ... and checks same-cause coverage". `CrashSite` is a block with a no-successor terminator ("closed causes on distinct no-successor terminators") or a call that may return and crash ("Surviving crash routes are derived from the pinned callee contract using exact actuals"). |
| `WellFoundedness` | question | control flow: "a shared well-foundedness question" |
| `RankComparison` | question | control flow: "comparison obligations for every internal edge" |

## The four numbers every later PR reports

1. **Obligations with kernel-checked evidence:** how many rebuilt requirements
   are proved by kernel-checked evidence, as a count over its denominator per
   kind.
2. **Decisions keyed on text:** branches or lookups comparing names, spellings,
   printed expressions or path strings. Target is zero (the 2026-11-10 atlas
   counted 2,004).
3. **Silent drops:** places discarding an input, requirement or failed lookup
   without refusing (`unwrap_or_default`, `filter_map` over failures, accepting
   `_ =>` arms). Target is zero (the atlas counted 930).
4. **Routes per obligation kind:** distinct code paths creating or proving each
   kind. Target is one; anything higher is duplication this design eliminates.

## Open

- **Text inside propositions.** Knowledge rows point into `propositions`
  (`PropositionId`). `semantic_vocabulary::Proposition` is reused unchanged, and
  `ContentConservation` still holds text keys (`ContentAlgebra::parameter`,
  `ContentPlaceSegment::{Case, Field}`, `ContentProjectionScalar` hold
  `String`s). Route one (scalars) uses none of them; the lane adding content
  knowledge must replace them with typed IDs first rather than wrapping or
  copying them here.
- **A second place form inside propositions: decided, values only.**
  `Proposition`'s structural variants (Identity input,
  `StructuralCaseMembership`, IEEE and byte-sequence fields) name storage via
  `PlaceId` plus `Vec<CanonicalStructuralPathSegment>` alongside `ExactPlaceId`.
  The places foundation lane settled on one form
  (`wiki/drafts/designs/places_foundation_lane.md`, "One route, no second
  carrier"): knowledge never names places. Storage reads produce values, and
  equations between values come from lowered stores
  (`terminal-psi-to-terminal-psi`, `places.rs`). No lane puts a structural
  `Proposition` variant in a knowledge row; clauses requiring one are refused.
- **Contract propositions have no table.** Terminal Psi keeps `requires` and
  `ensures` inline in `MachineContract`; its only `PropositionId` table stores
  named proposition declarations. Callee clauses are identified by machine and
  position, while knowledge rows index this crate's machine-local `propositions`
  table.
