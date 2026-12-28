# 05 - Prepared typed trees to lowered program

Body lowering produces a table indexed by machine identity. [Program lowering](src/elaboration/program.rs) uses that table to form the call graph. Each worker reuses its scratch while lowering up to 256 machines per wave. A body shared by a recursive component stays live until its last reader finishes. The output module and checking tables still span the selected program.

For explicit core bundle emission, [declaration lowering](src/side_table_lowering/declarations/declarations.rs) seeds the call graph with concrete runtime machines from the selected toolchain modules. The existing proof-only data analysis runs first. Consumer Products still lower their selected machines to produce live storage, control flow and checking tables.

[Storage planning](src/elaboration/storage.rs) retains callee edges and completed summaries across waves. A changed provider receipt can change a write effect, so [claim installation](src/publication/claims.rs) invalidates the affected caller summaries before the next wave.

[Body lowering](src/side_table_lowering/bodies/bodies.rs) collects [borrowed names](src/side_table_lowering/bodies/control/borrowed_names.rs) before translating statements. It builds [ranking expressions](src/side_table_lowering/bodies/control/rankings.rs) for termination checks and records [binding spans](src/side_table_lowering/bodies/control/binding_spans.rs) for diagnostics. [Collection lowering](src/side_table_lowering/bodies/values/collections.rs) owns the default index and range contracts. [Literal conversion](src/side_table_lowering/bodies/values/literals.rs) supplies values for expressions and coercions.

Lifecycle plans select base and length by resolved extent ordinals. Access issuers use resolved sibling imports, and assembly services and SIMD rounds use the selected declaration symbols.

Lowering uses typed operands for scalar layout and contract checks. Each nominal record retains its declaration identity separately from its specialized storage identity.

Structural law lowering selects quotient relations and conformances by their Stage 02 symbols. Boundary operator families retain all overloads declared by the selected owner.

Access views bind prepared layout and policy rows to lowered field geometry before admission. Mathematical terms read exact decimal operands from their typed slots.

When [record lowering](src/side_table_lowering/context/records.rs) specializes a run, it checks the element type for borrowed storage. The run retains those loans through an erased lifetime because its inline fields hold only the backing extent and count. [Boundary declarations](src/declare/boundaries.rs) use that lifetime to connect initialization and extraction to their inputs.

Casts and width queries consume typed references and applied call arguments. Domain diagnostics receive the integer width separately from its display label.

The [Build lowering pass](src/side_table_lowering/build_ops.rs) carries the
resolved readiness service and the authenticated native binding author on the
selection. A readiness call alone can require a service declaration, even in
an untaken arm. [Native services](src/side_table_lowering/native_services.rs)
retain calling-parent spans and resolved symbols on lowered policy requests.
Layout storage uses the declaration of its schema and the schema's field order.
The checker receives these facts with the lowered program.

Package construction matches the canonical arguments of nominal record instances. Existential arguments carry witness record IDs and scalar arguments retain their Stage 03 types.

Direct entry contracts use the ordered scalar and structural parameters of the typed machine signature. Structural parameters retain their access mode.

## Entry and result

Start at [`lower_from_side_tables`](src/side_table_lowering/side_table_lowering.rs),
exported by [the Stage 05 crate](src/lib.rs). Its `SideTableLoweringInput`
borrows the frozen syntax trees, their dense index and the resolved, typed
and prepared side tables. The optional entry specialization selects a root.

The result is `Checked<Elaboration>`. On success, Stage 06 checks the
lowered program and its obligations. A lowering error propagates to the
caller before an elaboration can be handed off. Callers that need additional
options or metadata (call sites, mathematics, extra roots, provider selections,
publication modes, or scratch watermarks) use `lower_side_table_compilation`
with `SideTableLoweringRequest`.

The [Omega batch driver](../../../../../../../source/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/README.md#stage-05-entry-and-result)
loads these inputs one file at a time and returns a module result.

## Lowering rules

Static callback checking uses Stage 04’s `record_visitors` to check each record visitor against the field types of its own visit. Other applications of the same machine keep their own obligations.

[Window lowering](src/lower/places/locate.rs) captures the descriptor before evaluating range endpoints. Subslice and fixed-array operations use the same extent projection and immediately preceding length measurement.

Stage 05 reads the trait relationships and resolved domain qualifications from Stage 03. It selects carrier-dependent domains during specialization. Calls and inlined predicates compare formal domains through the same check, preserving the distinction between an unknown argument and a known unqualified value. Stage 06 still discharges the lowered obligations.

All machine states receive executable plans. Only authored state names
participate in sibling-state lookup, so a call to an outer declaration
named `entry` keeps the target selected by resolution.

[Checked assembly](src/side_table_lowering/authored_assembly.rs) uses the same service identity for `popfq` and a reach bound to the built-in `MachineControl`. A block contract reads an integer record field through the formal’s current place, its canonical field path and the declared integer type. Lowering rejects payload projections without an active case.

For a symbolic array length, [lowering](src/side_table_lowering/context.rs) reads the prepared value for that symbol or the argument at the matching parameter position. Boundary method arguments follow the receiver arguments. An unbound extent stops lowering.

An executable layout query checks the stored fields of its subject for extent calls that Stage 04 marked as lacking a unique provider. References and views do not store their referents by value. Entryless declarations keep pending calls until a consumer demands their layout.

Nested helpers use the enclosing method selected in Stage 04 to resolve
sibling calls. Their local type parameters occupy the end of the argument
list. A default with no method binders publishes an empty method tuple
independently of the enclosing trait arguments.

When a reachable machine uses a constant whose value still needs lowering,
the reachability walk follows that initializer's resolved dependencies.
Each call in the initializer uses its own Stage 04 specialization. The walk
retains the callees of those applications, including ones inside aggregates,
independently of the machine reading the constant.

Settled initializers contribute values without adding runtime calls.
Primary-file helpers still undergo checking. When a retained helper takes a
callback, its descriptor uses the original selected target and formal contract.
For an evaluated aggregate, interpret each Build integer carrier using the
field's checked signedness and validate its range. A set high bit in a
`u64` field remains part of that value.

For CPU feature queries, each deployment supplies a normalized Build policy. Lowering folds guaranteed and disabled queries in both executable expressions and contracts. Runtime queries retain the ISA and feature in Psi. Packed operations carry their non-guaranteed catalog requirements into the checking tables with a Trap coverage obligation at the instruction.

This stage accepts frozen `SyntaxTrees` plus the Stage 02–04 additive side tables (`ResolvedSideTable`, `TypedSideTable`, and `PreparedSideTable` issued by [stage 04](../../01_analyze/04_typed-trees-to-prepared-typed-trees/src/side_table_preparation.rs)). It lowers those inputs through [side_table_lowering](src/side_table_lowering/side_table_lowering.rs) and fills the [check tables](../../../representations/lowered-program/README.md) that stage 06 reads. For simultaneous domain casts (`CastForm::Entry`), [bodies/casts.rs](src/side_table_lowering/bodies/casts.rs) reads the Stage 02/03 resolved domain symbols instead of walking nested `Cast` nodes or inverting `result_type`. It covers scalar code and plain data:
records (literals, field reads, stores, whole copies) and sums (case literals,
case tests, dispatch and `match` with payload bindings). It is the second
piece of [check on the lowered form](../../../../../../../wiki/drafts/designs/check_on_lowered_form.md):
it proves nothing and reads no checker fact. It records every proof
obligation the lowered form implies and leaves all of them for stage 06 to
discharge. The product driver runs this stage before stage 06; source outside
what it supports is refused. To check a source program without running its
Build, see
[Running the checker on a source program](../../03_check/06_lowered-program-to-checked-program/README.md#running-the-checker-on-a-source-program).

For [fixed layout storage](../../../../../../../wiki/spec/layouts/plans.md#representation-applications),
[record lowering](src/side_table_lowering/context.rs) keeps the identity of each
`LayoutStorage<Value, Policy>` application and derives its multiplicity from
`Value`. Stage 02 identifies the core constructor by symbol, so a user declaration
with the same name keeps its own permissions.

For a call through a generic implementation parameter, [machine planning](src/side_table_lowering/declarations.rs)
follows the concrete member selected for each reachable specialization. The
written trait requirement alone cannot identify the implementation body.
For a finite service ceiling, lowering checks the forwarded descriptor against
the resolved trait and requires a planned method of the selected implementation.

A mathematical proof parameter may take dependent arguments. Lowering binds the resolved arrow symbol while reading the codomain and applies a relation to the authored terms in order. The kernel checks each premise against that relation at those exact arguments.

A conformance witness can call a mutable helper whose body also belongs to the
Product root. When the helper has fixed entry conditions and ordinary
loan-free writable storage, lowering can keep its body in the root alone.
The witness receives a bodyless requirement that permits writes to the entire
mutable argument. If the root body has a narrower write frame, lowering
records the original declaration and root machine for stage 06 to check.

For `@mutable T in Domain`, lowering puts the domain predicates in both
the entry requirements and the normal guarantees. Both refer to current
storage, so the same predicate can hold for different field values before
and after the call.

An integer `Identity<T>(x, y)` in a contract retains its declared type and both operands in Psi. Naming that proposition with a `let` produces the same clause as writing it directly. The checker can then verify where a proof moves between typed identity and integer comparison.

For an executable contract comparing two exact conversions to core `Nat`,
the clause reader first establishes nonnegativity from unsigned embeddings,
nonnegative literals, addition and multiplication. The conversions preserve
the integer values, so the checker receives their mathematical equality.
A possibly negative operand still needs an independent formation proof.

For a fixed array, lowering names the literal element paths that the machine or its contracts use. Dynamic indices retain the identity of their selector. Zero initialization and restoration still owe the requirements of the element type and any separately qualified index.

Each emitted Psi machine carries the instruction catalog target required by its source body. When recursive transitions share a machine, their bodies must admit a common target.

For a supplier export, this stage records which checked implementation supplies each member of the exported requirement. A target's private provider selection is separate, even when the two records satisfy the same requirement. For synchronization checking, this stage also records the exact body when the fused Build selections agree on a provider.

A named mathematical function can return a value of the carrier its author
declared. Stage 05 adds its parameter types, result type and body to the
mathematical signature. The kernel checks the definition even if no caller
uses it. Applying the first arguments of a function leaves a term of the
remaining function type. For ordinary parameters of a transparent definition,
proof clauses and erased machine bodies use the same remaining callable
signature and retain the supplied arguments for kernel application. This
creates no runtime closure. The reader preserves nested maxima and successors in
universe sorts. When multiple arguments instantiate the same level, the kernel
checks each against the level inferred from the first. An `Identity` observing a value of an inductive
or bound carrier uses these same kernel terms even when the observation
returns `bool`. The bare `bool` argument of `Identity` denotes the Boolean
type used by the observation's result and its literals. [Named mathematical definitions](../../../../../../../wiki/spec/proofs/mathematical_bindings.md#named-mathematical-definitions)

A mathematical function can construct a generic sum and match its cases.
Stage 05 uses the same inductive declaration for open type parameters and
closed types. Each constructor takes those types in declaration order. A
match supplies one branch per case and binds its declared payload fields.
The kernel checks the branch results at the function's declared type.
For each recursive field the branch also binds the result of recursion on
that field. A named definition matching a parameter can use that result when
it calls itself on the field at the same universe, type and remaining arguments.
Recursion follows the fields of the original data declaration. Instantiating
a payload with the same sum at a smaller type argument, as in
`Option<Option<T>>`, preserves each layer’s constructor and payload type.

When a match returns a proof of a strict proposition, its constructor branches
produce boxed proofs at the proposition's declared level. A recursive branch
opens the boxed hypothesis to obtain the proof for its child. The match opens
the final box to return the original strict result. [Strict elimination](../../../../../../../wiki/spec/proofs/inductive_profile.md#primitive-rules)

A theorem can inspect an erased sum to prove that two inductive values are
equal or to prove a proposition about arbitrary mathematical functions.
Stage 05 reads its ordinary transition
arms and records the goal at each constructor. The statement binds the
declared universe levels, carrier types and erased value. Executable machines
still require an available value for a dispatch.

Data that contains itself by value has no storage, so a machine over it never
runs. Such declarations take a second route: [mathematics.rs](src/compilation/mathematics.rs)
reads them with the same reader, in a reader of its own so none of them is
lowered, and [read/typing/signature/signature.rs](src/read/typing/signature/signature.rs) turns what was read
into the compilation's
[mathematical signature](../../../representations/lowered-program/README.md#the-mathematical-signature).
[read/clauses/proof_stratum.rs](src/read/clauses/proof_stratum.rs) decides which declarations
those are. A recursive proof family can use a static machine parameter. An
ordinary field or case declaration cannot use that parameter to select a
finite layout. An opaque boundary declaration can use it to identify the
worker whose execution the provider owns. A result that contains such an
owner remains executable. See [machine parameters](../../../../../../../wiki/spec/language/generics.md)
and [boundary data](../../../../../../../wiki/spec/resources/authority.md).

A law whose requirement states associativity or commutativity of
an operation is read first, and the signature records it as a license for
the proofs of the laws after it. A machine that satisfies a requirement of a
trait brings in every other machine over such data that satisfies a
requirement of the same trait at the same data, so a program that calls the
library's `add` on `Nat` gets `core/nat.omg`'s whole `CommutativeSemiring`
conformance. A `satisfies` clause may name its conformance
(`satisfies Join<T>::combine as Nand`): machines under different names are
different conformances of the same trait, and a law proved in one licenses
nothing in another. A machine that returns a value and states an equality is read
as a definition and as a law. Data with a field of mathematical data is
mathematical too. Its fields form a dependent pair when a later field uses a
type stored earlier in the record. For example, a sequence can store a type
`S : Type<0>`, a sampler whose first parameter has type `S`, and a value of
type `S`. Stage 05 retains those domains in field order and computes the
universe of the record and its quotient from them. Field access and record
literals elaborate to projections and tuples.
Conformances are read in the order of the data they are about, so a record's
laws come after the laws of its fields' type. A case of a law may call a nested machine that
dispatches on another of its formals: its cases are read as a split inside
that case (`LawSplit`), to any depth. A machine that returns a value and
states a law is read as a definition only where a term applies it or its
statement names its result. A body read for its value may also dispatch on a
computed value: the dispatch becomes a definition by cases of its own, over
its subject and every variable in scope. A machine that calls itself anywhere
but at a field of the case it dispatches on is defined by recursion on fuel
taken from the formal it is ranked on (`by_fuel` in `read/typing/signature/signature.rs`), and
a law about its own result is read as an induction on that fuel. A call of a
machine that has a `requires` owes it there: a premise of the defining
machine is in hand, any other becomes a statement of its own, proved from
what the body has cited. A mathematical machine may be generic over other
machines (`cauchy_at<machine Sequence, machine Modulus>`). Nothing
instantiates it: it is read once, each machine parameter becomes one more
formal of the definition or law, of that machine's function type, and a call
of the parameter is an application of that formal (`read/typing/generics/templates.rs`). Its
body is not lowered. A body of `let`s, citations and one value is read with
the machine's contract, through the clause reader, each `let` standing for
its value; any other body is refused. A clause that calls a machine with a
`requires` must have that premise among the stating machine's own. A clause
may pass such a machine a concrete mathematical machine for a machine
parameter: one with exactly the parameter's formals and result and no
premise, which is then the definition the signature gives it
(`machine_argument`). A generic machine may cite another generic machine,
passing it its own machine parameters or concrete machines; the cited law's
premises are then owed at those machines. A generic machine whose body
dispatches is lowered instead, with every machine declared inside it: a call
of a machine parameter, or of a generic machine at some machines, is an
`ExpressionKind::Applied` the signature reader applies to the parameter's
variable or to the passed definitions (`read/typing/generics/templates.rs`,
`mathematical_application`). So is a generic machine that states nothing,
which a law reads in place, and any other generic body the clause reader
cannot read as terms. A generic machine's machine parameters are arguments
of every definition the signature makes for it: its definition by cases,
its definition over fuel and each dispatch on a computed value, so a call
of itself may pass other machines. A body that is not generic calls or cites
a generic machine at concrete machines through the same form, and a call
owes the callee's premises at the machines and arguments it passes. Named formulas use mathematical `let` definitions. The reader checks each
body under its own formals before instantiating its arguments; caller premises
cannot justify an ill-formed definition. Record formals are scoped quantified
inputs. Definitions over mathematical data also enter the kernel signature as
checked functions. Stage 04 specializes type applications through the common
callable copier, retaining the template and exact type arguments. Quotient
relations and trait relation arguments select those same definitions.

The parser rejects transparent, formula-less and evidence-bearing authored
`proposition` declarations. Only compiler-known assembly effects retain the
primitive declaration form.
See [mathematical bindings](../../../../../../../wiki/spec/proofs/mathematical_bindings.md#scope).

A quotient of mathematical data
(`data Sign = Representative % same_sign requires same_sign satisfies
MereEquivalence<Representative, same_sign> as SameSign;`) is mathematical data
too. The signature defines the relation on two representatives and forms the
kernel quotient by that relation. In a clause, `value as Sign` denotes the
class of `value`. Reading the quotient also reads its four selected laws,
even when a product uses an imported quotient only in a type annotation.
Stage 06 checks reflexivity, symmetry, transitivity and agreement of proofs
against that exact relation. A conformance whose every row is proved by a
machine over mathematical data states laws only, and the ordinary reader
skips it. A stored quotient selects the same four laws. The mathematical
reader supplies their statements to the kernel, and the ordinary reader
checks that its representative is copyable and free of custody before
assigning storage. A contract's class of such data, `value as Quotient`, is the
quotient's declaration applied to `value`; an Identity of two classes also
records the quotient's relation read at their representatives
(`QuotientSoundness`), from which stage 06 may prove it by soundness.
A generic quotient (`data Counted<T> = Tagged<T> % same_count<T> requires
same_count<T> satisfies MereEquivalence<Tagged<T>, same_count<T>> as
SameCount<T>;`) is read only at a closed application, as
[quotient formation](../../../../../../../wiki/spec/proofs/quotients.md#formation-and-representation)
asks. Typed preparation
closes the application's relation and named conformance at its arguments
(`specialization/quotients.rs` in stage 04), and the reader takes them
like a closed quotient's. An application whose relation or conformance
does not close, or whose conformance proves its laws for another carrier
or relation, is refused by name; the template itself is not a declaration
of the signature. For a stored carrier, the signature also includes the
implementation’s own laws under its type binders. Each closed quotient keeps
the carrier and relation at its exact type arguments.

An operation on a quotient is a machine whose whole body is
`Quotient::lift::<op, respects>(..)`, `Quotient::lift::<op, respects,
transports>(..)` or `Quotient::define::<op, respects>(..)`, with the
machine's formals, or values computed from them, as arguments. Its body is
not lowered (`lifted_operation` in `read/typing/quotients.rs`). Where the kernel's
`lift` gives a definition (one class in, a class or plain data out, and an
operation on representatives that requires nothing) the signature defines
the machine as that `lift`, so a clause may apply it; any other application
is refused by name. The signature also states what makes the operation well
defined and records each statement on the law that must have proved it
(`lifted` in `read/typing/signature/signature.rs`):

- **Congruence.** The theorem's formals are two representatives of every
  argument that is a class and one value of every other argument, in the
  order `op` takes them. From the relation between each pair and what `op`
  requires of each side, the results of the two calls are related, or equal
  when the result is not a class.
- **Transport.** From what the operation's machine requires, stated of the
  class of each side, each thing `op` requires of that side, one law per
  clause. With no transport theorem the same statement is owed as a law of
  the operation's machine, for one representative of each class and with no
  citation; `Quotient::define` owes the converse as well.

`Quotient::define` passes its formals in order. `Quotient::lift` may reorder
them, leave one out, pass one twice or pass a value it computes. Only a formal
is a class, and a lift that does not pass each formal once as it is selects
no transport theorem: it owes that statement itself, over its formals.

Data that contains itself may hold other values beside itself, and may take
types (`data Seq<Element> { case Empty; case Cons(head: Element, tail: Seq<Element>); }`). The
signature declares each such type as a native inductive declaration
(`read/typing/signature/signature.rs`, `PlainData`): a field of the data itself is a recursive
child with an induction hypothesis, and any other field is a payload of its own
kernel type. A fixed-width payload or formal is the integer it holds, read in
the integer vocabulary; a definition only passes such a value along, so a
result of that type is still refused. When a machine over recursive data takes
type parameters, the compiler checks its body with a fresh opaque type for each
source binder. An application in a contract uses the selected machine and its
exact types, including types supplied by another generic proof. Generic data is declared once, from its
template, as one block whose former takes a uniform `Type 0` parameter per type
parameter (`GenericPlainData`). An application such as `Seq<u64>` is that block
at the argument types: definitions laid out as plain data, so laws over the
application read and judge as over any plain data. When the template has no
such form, because a field applies a parameter inside another type (a field
`Seq<Element>` of `Tagged<Element>`) or the data holds itself at other arguments than its
own parameters, each application is declared as written instead: `Tagged<u64>`
is plain data with a `Seq<u64>` payload.

Data that reaches itself only through another data type that reaches it back
(`data Even { case Zero; case Next(odd: Odd); }` with `data Odd { case
Next(even: Even); }`) is one mutual block: the records of such data that reach
each other through their fields (`signature::record_block`), declared together
as one native inductive declaration with a former, constructors and a
recursor per member (`PlainData::block`). The block is found among the
records the program uses, so a closed application of generic data is a
member as written. `Tree<u64>` and `Forest<u64>`, applications of a generic
`Tree<Element>` and `Forest<Element>` that hold each other, are one block. A `Rose` with a
field `children: Seq<Rose>` is a nested inductive: `proof_stratum` reaches
`Rose` through the type argument of `Seq<Rose>`, and `Rose` and `Seq<Rose>`
are one block, while `Seq<u64>` elsewhere in the program stays the generic
declaration at `u64`. A case a law writes (`Seq::Empty`) is read at the
application its value is of, since every application of `Seq` has the same
case symbols. A machine by cases over one member
that calls machines over the others is read with every machine of its group
(`mutual_group`, one per member) as one application of its member's recursor,
whose motives are the group's results; a call must be at a field of the
callee's member. Each machine of a group dispatches on a value of its member
at any position among its formals (`mutual_member`); its motive is a
function of its other formals, as for one data type, so a call may pass them
other values, and each branch has the machine's premises at its values,
which every call there owes. Laws by induction over members are proved the
same way: a law over one member and the laws it cites at fields of other
members, which cite it back, are one group (`mutual_laws`), each one equality
of its own. Its motive binds its other formals and a proof of each premise
again, so a citation of a law of the group at a field names the other
formals' values and owes its premises there. A generic machine in a group is
refused. A member no machine or law of the group is about gets a motive into
`Two` whose branches ignore their fields. A dispatch inside a value, and a
law's split of a field, is a case analysis of one member: the block's
recursor with motives into `Two` at the others (`analysis_motives`). A
recursive call at a computed value of a block is refused, since only data
shaped like `Nat` has the natural order its fuel descends in.

A field may hold a callable whose result is the data (`data Branch =
machine(index: u64) -> Tree ..`, a field `children: Branch` of `Tree`): a
child for each argument, a strictly positive occurrence. `proof_stratum`
reaches the data through the callable's parameters and result, and such a
callable is mathematical like the data, so the ordinary reader skips its
alias. The field is `PlainField::Function`, the kernel's `Π (index). Tree`,
and its induction hypothesis is the motive at every child. Calling the field
(`children(0)`) applies it, a recursive call at that child is the hypothesis
applied to the argument, and a law cites itself there the same way
(`Evidence::Hypothesis`'s `at`). A machine named as a value is its
definition. A field whose callable takes the data as a parameter is a
negative occurrence and is refused at the declaration, as is a callable of
other than one plain parameter to the data, or one whose result holds the
data inside another type.

Data whose parameters are values and that holds itself at other values
(`data Vector<Length: u64, Total: u64> requires .. { case Nil; case
Cons(previous: u64, previous_total: u64, head: u64, tail [erased]:
Vector<previous, previous_total>); }`) is a family of types, one per choice of
its parameters, and mathematical data like any that contains itself
(`read/typing/families.rs`). The signature declares the integer vocabulary first, then
the family as a native inductive declaration (`IndexedData::declare`): its
indices and payload values are integers, each case's constructor carries a
proof of what the declaration's `requires` say of that case, and each recursive
child sits at the index its field's type names. The `requires` must be one
clause per case, each naming its case with `self in ..`. A program with a
quotient as well holds the quotient's declarations first and then the native
inductive family.

The data may also take types: `data Vector<T [copy], Length: u64, Total: u64>`
with a field `marker: T`. No clause can say anything of a value of such a
type and no index depends on one, so the signature's family leaves the type
parameters and those fields out. Forgetting them maps every value of the
declared data to a value of that family at the same index, so a theorem about
the indices holds whatever the types are. That the types agree where evidence
is built or passed is typed preparation's check, as for any generic data.

An index or payload value may also be mathematical data that is not itself a
family: `data Lookup<C: Ctx, T: Ty> requires ((self in Lookup::Here) &&
|proof|::Identity::<Ctx>(C, Ctx::Extend { ty: T, rest: self.rest })) || ..`
is a derivation that `T` is in the context `C`, and `data Even<N: Nat>` is
evidence that a natural is even. The family's binder for such a value has the
data's own type, and its clauses relate values by Identities over data. A
clause names a data index as the input at its index place
(`families::index_place`, after `self`) and a data payload value as the input
at `self`'s case and field, which the signature maps to the family's binders
(`Converter::family_inputs`). A theorem over such a family takes the data as
value parameters (`machine lookup_extended<C: Ctx, T: Ty>(evidence [erased]:
Lookup<C, T>)`). Those parameters are no inputs of the machine, so its own
signature states no contract; the signature reads the theorem's `ensures`
from the theorem as for integers. Only an unsigned integer index can rank a
theorem; a theorem over data is ranked on its evidence. Data that contains
itself has no storage, so no machine that runs holds a value an index of such
a family needs: its evidence is built and cited only inside theorems.

A theorem over such data returns nothing and takes one erased value of it:
`machine vector_bound<Length: u64, Total: u64>(evidence [erased]:
Vector<Length, Total>) ensures embed(Total) <= 10 * embed(Length)`. Its body
is not lowered. `family_theorem` reads the one shape it serves: a dispatch on
the evidence with one arm per case, each arm ending or calling a machine
declared inside the theorem with the case's own payload, and that machine's
body a list of calls of the theorem at a child, each at the index the case
declares for that child. The signature states the theorem for every index and
every value of the family at it (`family_laws` in `read/typing/signature/signature.rs`), and
records per case what the data requires, what the step requires, and which
children the step cites. A clause over indexed data is read as equalities and
orders of integers, or as an Identity over data: an integer index or payload
value is the integer it holds, and arithmetic is written on `embed`. A theorem that cites itself is ranked on
its evidence (`terminates by evidence`) or on one of its indices
(`terminates by Length`), of an unsigned type. Ranked on the evidence, it
owes nothing more: a step cites the theorem only at a child of its case,
which is a part of the evidence. Ranked on an index, for each
child a case's step cites the theorem at, the signature records that the
child's value of that index plus one is at most the theorem's own, and, as
hypotheses for that alone, that each unsigned index and payload value is not
negative: the family's values are integers and do not say so. Stage 06 proves
each from what the data requires of the case. The induction itself is over
the evidence and does not rest on the rank; the rank is the source's own
claim, and it is checked as the
[citation rule](../../../../../../../wiki/spec/proofs/contracts.md#citation-and-induction)
requires.

A machine that runs may hold such evidence in `[erased]` formals and locals,
build it, pass it on and use a theorem about it. The evidence has no layout
and nothing reads it, so the two readers split the work:

- The ordinary reader lowers each erased formal or local of the family's type
  as an erased Boolean nothing reads (`families::evidence_witness`) and does
  not read its initializer. A citation `vector_bound::<Length, Total>(evidence);`
  emits no call. The caller imports the theorem's `ensures` at the call's
  values from there on, as the
  [citation rule](../../../../../../../wiki/spec/proofs/contracts.md#citation-and-induction)
  says, and the citing machine's `requires` stays as its author wrote it.
  The theorem itself is read as a machine with its formals, its contract and
  no statements: its body is an induction over evidence, which nothing runs,
  and stage 06 takes the signature's proof of the theorem as the proof of
  its guarantee (`Discharged::Law`). Because that machine does no work, the
  reader turns the call into a theorem application that names it
  (`cite_theorem` in `read/bodies/statements.rs`), and lowering emits a jump that
  owes the theorem's `requires` on its edge and has its `ensures` after it,
  as for a proof formal. The rule calls this erasing a fact-only call.
- The mathematical reader checks every use of the evidence
  (`evidence_uses`). A value is built only by a case literal in an erased
  local, each child of the literal must be evidence the machine holds at the
  index the case declares for it, and evidence is passed only to a formal
  that takes it at the same index. The index is compared as
  written: a number or one of the machine's own value parameters. What each
  literal's case requires of its values becomes a law of the signature
  (`evidence_laws`), for every value of the machine's value parameters that
  meets the machine's own `requires`. A definition that returns its one
  argument (`let retain<Length: u64, Total: u64>(value: Vector<Length,
  Total>): Vector<Length, Total> = value;`) hands evidence on unchanged.

Refused by name: evidence in a formal or local that is not erased, a literal
anywhere but an erased local's initializer, a payload value or an index that
is neither a number nor a value parameter of the machine. The ordinary reader refuses the same data and machines when a
runtime machine reaches them. A field of any other type in such data, a
premise on such a machine and a result together with a guarantee are refused
as not supported yet.

Start at [lib.rs](src/lib.rs) and [side_table_lowering.rs](src/side_table_lowering/side_table_lowering.rs): before
the checker runs, it prepares the root machines, the generic forms they need
and the conformance witnesses through [elaboration/elaboration.rs](src/elaboration/elaboration.rs). The semantic data it produces is defined in
`terminal-check-tables`; the mapping back to source records and Build
operands stays in the driver's publication envelope.
[side_table_lowering](src/side_table_lowering/side_table_lowering.rs) resolves
frozen syntax and side-tables into the closed body of [body.rs](src/body/body.rs);
[body/outcome.rs](src/body/outcome.rs) then works out, callees first, whether each
machine can complete normally and which crash routes it publishes;
[lower.rs](src/lower/lower.rs) turns each body into blocks, values, operations,
edges and invocations. [canonical.rs](src/canonical.rs) holds the one route to
Terminal Psi's canonical form for every proposition the crate builds.

A generic machine's universal check can prove the entry conditions of a
private nested helper from all calls to it. A helper whose static parameters
all come from that machine keeps its own template contract for specialization.
When every form of the owner checks the helper with its complete set of
callers, those forms also discharge the helper's body. A use as a callable,
an explicit entry requirement, or a helper missing from an owner's form keeps
the independent body check.

Find declaration and provider rows under [`declare/`](src/declare), and
callable headers and formation checks under [`callables/`](src/callables).
[`components/`](src/components) owns the call graph and ranking propagation.
[`references/`](src/references) preserves reference ends, returned origins and
borrowed defaults. [`publication/`](src/publication) assembles calling policies,
claims, proof scope, service reach and the source's remaining questions for the
next stage to judge.

Both steps are split by construct family. `read/read.rs` holds the shared `Program`
and `Slot`, and each family is a module beside it:
[machine](src/read/bodies/machine/machine.rs) (admission, signatures, the body driver),
[types](src/read/typing/types.rs), [contracts](src/read/clauses/contracts/contracts.rs),
[clause terms](src/read/clauses/clause_terms.rs),
[statements](src/read/bodies/statements.rs), [expressions](src/read/bodies/expressions/expressions.rs),
[calls](src/read/invocations/calls/calls.rs), [transitions](src/read/bodies/transitions.rs),
[places](src/read/storage/places.rs) (data declarations, record and case literals,
member paths, case tests, case patterns and record patterns) and [subjects](src/read/supply/subjects.rs)
(which declarations a compilation must judge besides those its entries call). `lower.rs` holds the `Lowering` state, the per-machine entry point and
`finish`, beside [control](src/lower/control/control.rs) (blocks, edges, arms, crashes,
returns), [operations](src/lower/operations.rs), [calls](src/lower/calls.rs)
and [places](src/lower/places.rs) (roots, projections, the write log, record
and case construction, field and payload reads, whole copies, the dispatch
terminator).

Every term a clause writes is read by one function, `clause_term` in
[read/clauses/clause_terms.rs](src/read/clauses/clause_terms.rs): an operand of a comparison
in a `requires` or `ensures`, a data or domain predicate, the body of a
transparent `let` definition, a logical invocation input, an argument of a
clause call and an operand of Identity. The caller says which sort of term it
needs (`ClauseUse`: a carrier value, a mathematical integer, an operand of
Identity or of a clause application, a proposition, a proof-relevant type),
and the clause's `ClauseScope` says what each name denotes where the clause
stands: a formal's input value, a logical input (`LogicalScope::input`), a
value parameter bound to its argument, `result`, or a field of the value a
data clause is about. So a term form read once is read in every clause; `!b`,
for example, is a Boolean operand (`a == !b`) as well as a whole clause, and
so is a comparison (`flag == (a < b)`): it is the Boolean value it computes,
with `>` and `>=` read as `<` and `<=` of the exchanged operands and `!=` as
the negation of `==`. For a negated integer order, the reader publishes the bound that
holds when the comparison is false. For example, `!(value > limit)` gives
`value <= limit`. The reader makes this choice after resolving the comparison.
An IEEE float can be unordered, so its negation keeps the IEEE comparison.
A comparison under an arithmetic policy is refused as
an operand by name. A case test `x in S::C` is read in a machine clause as
well as in a data clause, of a formal or of the result (`requires outcome in
Outcome::Good`, `ensures result in Result::Ok`), beside an alternative
(`(outcome in Outcome::Good) || flag`) and as an operand of `==` or `!=`
(`flag == (outcome in Outcome::Good)`). It has no carrier value, so as an
operand it is the proposition it states, and `L == R` is read as `(L && R)
|| (!L && !R)` (`read_clause`); anywhere else a carrier value is needed it is
refused by name. Stage 06 decides each test, or states it over the Boolean
that names the sum's case at entry or after a call, which lowering names
for every sum of an input or a call result (`ValueOrigin::StorageCase`).
A comparison of two payload-free sums tests whether both operands hold the
same declared case by comparing their Boolean membership in each case.
When a clause compares fields, lowering records the case
names at each field's exact path, including fields the body never reads.
A comparison `a == b` or `a != b` over data whose selected comparison is a
user row (`CoinByValue satisfies Equatable<Coin> { machine equals ... }`)
reaches the clause reader as stage 03's call `CoinByValue::equals(@a, @b)`,
optionally compared with `false`. It is read as that implementation's
operation applied to the two lent values, stated true or false as an
Identity at `bool` (`closed_conformance_requirement`,
`applied_boolean_comparison`): never as the row's body, so a user comparison
supplies no field fact. Another implementation of the same requirement is
another operation. The row must itself be written `reaches none crashes none
terminates`, since `Equatable::equals` promises none of them. A lent operand
is a by-value formal or a shared borrowed one; a `@mutable` formal is
refused, because the machine may write its referent before the clause is
used. `result == (a == b)` states the operation equal to another truth value.
A closed clause application publishes the supplier, public requirement and
realization selected during typing. A symbolic use requests the same conformance
record as an ordinary selected call. The module therefore carries the
implementation's checked signature even if the operation appears only in an
`Identity`. Lowering also infers its write frame so a receiver can check that
the operation leaves all arguments unchanged, including scalar inputs.

A clause that names a selected row's operation also records, for the
machine, what any call of that row returns: the operation applied to the
call's own arguments (`record_applied_operation`,
`MachineTables::applied_operations`). Stage 06 states it after each such
call, so `requires a == b` proves a body's `a == b` true by call congruence
([contracts](../../../../../../../wiki/spec/proofs/contracts.md#equality-bridges-and-comparison-facts):
"Repeated admitted pure comparisons with the same selected operation and
exact unchanged arguments have the same Boolean denotation").
The core equality evidence traits `EqualImpliesIdentity<T>` and
`IdentityImpliesEqual<T>` inherit `Equatable<T>`, and each law names the
inherited `equals` ([contracts](../../../../../../../wiki/spec/proofs/contracts.md#equality-bridges-and-comparison-facts):
"Each law refers to the final selected implementation of that member").
Read in the trait, that `equals` is `Equatable`'s requirement at the
arguments the inheriting trait gives it, and it needs no envelope of its own
there: "Either evidence bound guarantees that its inherited `equals` is
admissible in a proof clause". Only a trait the sealed catalog marks as
equality evidence (`SealedIntrinsic::EqualityEvidence`) gets that, and only
for `Equatable`'s `equals`; any other trait law over its own abstract
operation is still refused. Read anywhere for an implementation, `equals`
is that implementation's row, exactly as `CoinByBoth::equals(@a, @b)`
would be: in a member's own clauses, where typing calls the member but the
selection names the requirement (`sibling_row`), and in the requirement's
clauses at the implementation's arguments (`witness_conformance`, set while
the member's routed contract, its witness, the applied implementation and a
selected call read them), where `Identity::<T>` is the type the
implementation supplies for `T`. So the row's own envelope is checked for
every conformance, and a law about one comparison names no other. A member's
own `ensures` beyond its requirement's is kept before its caller-facing
contract becomes the requirement's (`realized_ensures`), and lowering hands
it to the other members of the same implementation as
`MachineTables::realized_guarantees`, so a law's body can use what its
comparison ensures of itself. In the copy of a machine generic over
`E satisfies EqualImpliesIdentity<T>`, a clause's `E::equals` keeps the row
specialization selected (`StaticRequirementDispatch`) and is read as that
implementation's row (`dispatched_row`); `Identity::<T>` there is the type
the copy's specialization binds `T` to; and a law cited as
`E::identity_of_equal` has the requirement's header at the implementation's
own arguments. A row the compiler synthesized for an implementation that
authors no `equals` is instead read as its checked body, however a clause
names it: `CoinEq::equals(@a, @b)`, the requirement's `equals(@left,
@right)` read for a member, or `E::equals` in a copy
(`synthesized_comparison`, `unfold_synthesized_comparison`). That body is
stage 03's field-by-field expansion, so the clause states the field
comparisons `a == b` does ([contracts](../../../../../../../wiki/spec/proofs/contracts.md#equality-bridges-and-comparison-facts):
"Compiler-synthesized structural equality is proof-transparent through its
ordinary checked body"). Each operand must lend a formal in scope, as
`@a` of a by-value formal or a shared borrowed formal. A copied
requirement's `Identity::<T>` names the implementation's type at the
implementation's header, where stage 02 wrote it (`copied_requirement`).
What an operation ensures does not stop a clause naming it; a precondition
does.
`tools/ratchets/clause_term_readers.txt` counts the functions in `read/` that
return a clause term, so the number can only fall.

Evaluating an expression gives either a value or an explicit outcome saying
the path ended (for example, at a call that never returns). Calls,
projections and constructors pass that outcome on in evaluation order; a
branch keeps whichever paths still reach its join. A real refusal stays an
error, whatever its diagnostic text says.

The reader also knows each supplied value's type. The shared
[receiving-type diagnostics](src/read/bodies/rejections.rs) reject, at the supplied
expression, a different scalar carrier, an incompatible declared domain or an
unrelated declared result lifetime. Match arms use the same code, so a known
carrier mismatch is not reported as an unsupported construct. When exactly
one side of a machine's result is Unit, the rejection names the machine whose
header lacks the result type: a value arm or final value in a machine that
declares no result, or a terminal call that forwards such a machine's Unit
completion into a machine that declares one. A type or
region relationship the reader cannot decide is still refused by name. There
is no second typing pass and no classification of diagnostics by their text.

## The subset

Data declarations do not own machines or provide code namespaces. The
reader rejects retained data-attachment metadata, even with explicit
arguments, under [static declarations and explicit state](../../../../../../../wiki/spec/language/machines.md#static-declarations-and-explicit-state).
Module and trait qualification still identify ordinary static declarations;
they supply no implicit arguments.

Machines with one state and a complete body whose formals, locals and result
are builtin integers (`i8` to `u64`) or `bool`, using: scalar locals and
assignment to them; integer and Boolean literals; wholly anonymous `+`, `-`,
`*` and `/` trees over unsuffixed literals, evaluated as exact rationals (so
`7 / 2` is `7/2`, not 3) and lowered as one literal when the completed value
is an integer of the context's type reached with no fractional intermediate,
any other such tree (fractional anywhere, out of range, or under an operator
with no anonymous meaning) being refused; builtin `Exact` integer
arithmetic, bitwise operations, shifts and comparisons; integers of type
`T in Wrapping` and `T in Saturating` with their arithmetic
([Arithmetic policies](#arithmetic-policies)); `!`, `~`, `&&` and
`||`; `as` between two integer carriers ([Casts](#casts)); direct calls of other such machines with `requires` clauses over their
formals and `ensures` clauses over their formals and `result`; `crashes Trap`
and `crashes Abort` clauses with or without route guards over the formals;
`crashes none`; an integer `!=` in a clause, read as `a < b or b < a`, the
form the kernel denotes a false integer equality by; a `requires` or
`ensures` clause that compares mathematical integers
([Mathematical integers in a clause](#mathematical-integers-in-a-clause));
`crash Trap;` and `crash Abort;`; guarded transition arms (named targets carry only bare unqualified machine names from stage 01, while qualified, module, conformance and receiver arm calls arrive through the expression route); and returns. A call
of a machine that may return is an operation wherever it stands, and carries
the callee's crash routes when it publishes any. A call of a machine with no
normal completion becomes the block's no-normal invocation wherever it occurs.
The surrounding evaluation stops on that path; other branch arrivals remain.
Everything else is refused with `RefusalReason::Unsupported` and a detail
naming the construct. Unsupported references, suspension, assembly and other
unserved forms are refused explicitly. Callable values and boundary calls keep
their complete declared contracts; retaining one does not supply an executable
implementation or prove its obligations. A
refusal anywhere in the compilation refuses the whole compilation.
For an [assembly-bodied machine](../../../../../../../wiki/spec/language/assembly.md#explicit-control-flow),
[the instruction reader](src/read/bodies/assembly.rs) tracks which working-register
slots a reached move has initialized. An explicit `transition -> finish;`
carries those values as scalar parameters of the next Psi block. A local
`requires` becomes an ordinary block invariant. Every incoming edge must prove
it. `ret;` identifies the returned scalar and its register view for the
selected calling plan. The current body reader serves a straight-line chain
with one initialized result register. Conditional branches, register entry
bindings, and hardware flag restoration still require additional lowering.

An inline x86 `out port, byte` contributes the core `PortIo` service to the
enclosing machine and its callers. Literal operands preserve the exact port
and byte in Psi for physical authority review. Other operands carry their
evaluated `u16` port and `u8` byte. Execution resumes after the assembly region
on normal fallthrough.

Package review currently refuses these instructions. The package policy needs
a record of the target's physical mechanism, tied to its callable and
instruction site, alongside the checked service reach. For immediate writes
the target can classify the exact port. Computed ports require the receiving
provider's scope. The existing terminal permission rows describe grants to
service requirements. Direct instruction effects need their own review
evidence. See [package review](../../../../../../../wiki/spec/packages/review.md#distinct-evidence-roles).

A public trait requirement keeps its review metadata (`review_requirements`)
whether or not it has a default body: the default is checked against the same
contract, and the record states only that it exists. A boundary requirement's
default is still refused. A result whose lifetime frontier depends on the
template, such as `forward(value: Value) -> Value`, is unresolved. Returned
borrows can name only place parameters, so a requirement with none records no
returned borrow for every instantiation. A result that is exactly one of the
requirement's own type parameters, such as `last<T>(bytes: @[T; Count]) -> T`,
records none either when the requirement names no lifetime: every place region
is then elided, and no type argument can name it. A closed application such as
`last<3, @'a Ticket>` keeps its template's record. Any other template result
with a place parameter is refused. Each closed use still forms its own frontier.

For a trait such as `Reading<const Tag: u64>`, a requirement can promise
`result >= Tag` before any caller chooses a tag. The requirement's own
check form reads the trait constant after its method binders. Package review
can then report the public contract even when a Build selects several
implementations with different results.

The base subset is machines with one state and a complete body whose
formals, locals and result are builtin integers (`i8` to `u64`) or `bool`.
Such a body may use:

- scalar locals and assignment to them; integer and Boolean literals;
- `+`, `-`, `*` and `/` trees made only of unsuffixed literals. These are
  evaluated as exact rationals (`7 / 2` is `7/2`, not 3) and lowered as one
  literal when the result is an integer of the context's type with no
  fractional step on the way. Any other such tree (fractional anywhere, out
  of range, or under an operator with no anonymous meaning) is refused;
- builtin `Exact` integer arithmetic, bitwise operations, shifts and
  comparisons; integers of type `T in Wrapping` and `T in Saturating` with
  their arithmetic ([Arithmetic policies](#arithmetic-policies)); `!`, `~`,
  `&&` and `||`; `as` between two integer carriers ([Casts](#casts));
- direct calls of other such machines, with `requires` clauses over their
  formals and `ensures` clauses over their formals and `result`;
- `crashes Trap` and `crashes Abort` clauses, with or without route guards
  over the formals, and `crashes none`;
- an integer `!=` in a clause, read as `a < b or b < a`, the form the kernel
  uses for a false integer equality; a `requires` or `ensures` clause that
  compares mathematical integers
  ([Mathematical integers in a clause](#mathematical-integers-in-a-clause));
- `crash Trap;` and `crash Abort;`, guarded transition arms, and returns.

A call of a machine that may return is an operation wherever it stands, and
carries the callee's crash routes if it publishes any. A call of a machine
that never completes normally ends its block as a no-normal invocation,
wherever it occurs. Evaluation stops on that path; other paths into the
branch's join remain. Everything else is refused with
`RefusalReason::Unsupported` and a detail naming the construct
(`type reference`, ...). A reference outside [References](#references), a slice, a
generic, a callable value, a suspension, assembly, a float, a domain, a cast
that names a domain, or service reach is never skipped, approximated or
passed through. A refusal anywhere refuses the whole compilation.

### Service reach

A machine header may write `reaches A + B` or `reaches none`. The reader
retains authored ceilings and derives private effects over the complete call
closure. Named calls, calls through stored machines and boundary calls
contribute their retained envelopes. Blocking and suspension are independent,
and source acknowledgements are checked after those effects are complete.

`reach.rs` publishes canonical service declarations and the completed machine
and callable rows. The authored-versus-inferred distinction also remains in the
neutral checking input. Stage 06 checks that calls fit the caller's ceiling;
source preparation does not prove that judgment. Open static bounds remain
explicit in static schema questions and never become an empty runtime promise.
See [effects](../../../../../../../wiki/spec/language/effects.md).

A boundary method that declares `invokes callback` records the position of
`callback` among runtime parameters. Erased parameters occupy no slot. The
provider schema and conformance check consume the same callable envelope.
When a callable's `requires` clause splits into several proof obligations,
lowering keeps the source clause number alongside each canonical requirement
for diagnostics.

When a generic machine calls a boundary such as `Sensor::<K>::read()`, the
requirement header records which enclosing const parameters it takes, in
formal order. The call passes each value from the caller slot for that
parameter. Record members and callback requirements use the same bindings.

### Template requirements

A trait requirement with binders of its own that a trait schema cannot state
is checked once in its own generic check form. These are its own lifetime
parameters, as in `open<'scope>(attributes: @WindowsNativeObjectAttributes<'scope>)`,
and an array formal sized by its own `const` binder, as in
`send_string<const Count: u64>(text: @[u8; Count])`. That form reads the
requirement as a bodyless machine whose `const` binders are inputs, so
`[u8; Count]` has a symbolic extent owned by that machine, and judges its
contract for every argument and region. A program that reads the trait
records the requirement as a template row (`StaticRequirementSchema::signature`
is `None`) and carries only its uses, which are requirement instances at
their actual arguments and regions; a published module never holds an open
size. The template's clauses are read, and their operators captured, only by
its own form; a program's source capture leaves them to it. See
[generics](../../../../../../../wiki/spec/language/generics.md#publication-and-assumptions).

Calls through a static implementation parameter use its declared trait
application. Forwarding that parameter keeps the same requirement header.
When the call supplies the method's own arguments, such as
`E::keep::<u8, 4>(value, n)`, the call uses the checked header for those
arguments. Lowering records that header on the selected implementation call
so the checker can match its proof to the same method application.

### What one compilation elaborates

Every machine the check covers is lowered, not only those the entry calls. A
machine nothing calls can still overflow, break its own `ensures` or call
another machine without its `requires`; if it were left out, it would be
accepted unchecked.
[Validation subjects](../../../../../../../wiki/spec/build/validation_subjects.md)
sets the scope: "every declaration of the subject packages is valid, and
every declaration they depend on is valid", and the closure "starts from
every declaration of every subject, including unused ones".

`elaborate` therefore takes a `Compilation`: the Build's bound entries, the
declarations its selections name, and the subject package of the request.
The typed trees cannot supply the subject, because they hold declarations of
other packages too (the bundled library's among them) and the subject "is
decided by the request, not by where source lives". The roots are, in
`MachineId` order:

1. the entries, the first being the module's entry;
2. every machine the Build's selections name (a layout scope's entry),
   whichever package declares it: the closure includes "the obligations of
   the Build's selections";
3. the machine each chosen provider gives each requirement of the slot it
   supplies (`Compilation::supplies`), whichever package declares it;
4. every machine declared in a subject source file, in declaration order,
   including a specialization instance, whose symbol derives from its
   template's declaration;
5. every machine those call, in discovery order, whichever package declares
   it. A machine takes its identity, and reserves its row in every machine
   table, before its signature is read (`read::machine::reserve_row`), so a
   machine that signature reads, such as one a clause applies, comes after
   it and a call keeps the machine it names.

For a Product roster with registered tests, the driver supplies the machines
in the test closure that it deferred from the subject inventory. Their bodies
still enter through ordinary calls or explicit roots, including test roots.
Full package review supplies the complete subject inventory.

A selected data type is read as a record. A native binding also selects its
exact boundary requirement and declaring trait: the reader checks the
requirement's signature and contracts and keeps the trait's service identity.
Checking the declaration neither installs a provider nor permits calls to
another package's private requirement. Actual calls keep their visibility and
operational checks; providers are judged separately as supplies. Other
selected declarations, including ordinary traits and operator families, are
refused.

A closed caller-controlled park names its sealed core declaration, the
selected reply type and the call's suspension crossing. Lowering obtains
that declaration through the generated machine's source template. A
similarly named package declaration does not acquire its execution meaning.

A caller preparing a worker selects its body and storage plan as static
arguments. Lowering keeps that exact body, checks the callback's effect
bounds, and records its reachable frames and the values held at each park.
It cannot substitute a scheduler provider or count an unknown callee as an
empty frame. Native compilation supplies the target's frame sizes.

A supply (`Supply { slot, provider }`) names a boundary trait or one of its
requirements and the provider chosen for it, by a Build selection or by
supply settlement for a requirement the compilation reaches. The provider
must give exactly one machine per requirement of the slot. That machine is a
root with its declared input contract. The claim that it refines the
requirement is a conformance witness, like those of the subject's
implementations, so the checker proves the refinement (signature, `requires`
and `ensures`, service reach, callback entries, crash routes) before
accepting the compilation. A slot that is not a boundary trait or
requirement, and a provider with no machine or several for a requirement,
are refused by name.

For a body that calls a field of a parameter, its inferred `invokes` row
names that field. Passing the enclosing record into a helper substitutes the
actual record at the helper's parameter path; it does not charge its siblings.

A machine that states `satisfies Trait::requirement` owes the same witness
wherever it is judged, as a supply, a subject declaration or a callee
(`read/bodies/machine/machine.rs`, `satisfied_requirements`). A clause of a trait with
parameters, of an operator or a top-level requirement, or one that carries a
native binding or an alias, refuses the machine by name.

`read/supply/subjects.rs` decides which package a declaration belongs to from the
source file of its symbol. A toolchain file or a file of another admitted
package is a dependency, judged only when something reaches it; any other
Product-scope file belongs to the subject. A declaration with no source file
is refused.

Subject declarations that are not machines are also roots. A `data`
declaration is read as a record, so one outside the record subset refuses
the compilation even when no machine names it. A trait that only lists
requirements has each requirement's contract read. An eligible generic trait
with only type parameters gets its own rigid header form, with real
requirements that have no body and no executable entry. Each exact row of an
implementation is set aside (`Elaboration::conformance_witnesses`): its
actual body must refine the requirement. When a call or conformance selects a
record for a refinement-bounded parameter, each affected member must also
prove the clauses of that applied refinement, even if the member is unused.
A generic map that owns its rows
uses the same source parameter list for that universal witness; its
concrete captures also keep their own witnesses. Schema clauses,
refinements, unsupported parameter lists and witnesses for generic
reference rows are still refused by name. Every other kind (`const`,
`domain`, `operator`, a proposition, a measure, a mathematical definition, a
type alias, a wire schema, a machine token binding) is refused as
`declaration <kind>`: the route judges none of them yet.

For a call such as `Selected::<u32>::apply(7)`, the reader verifies the
complete map tuple, the actual caller, the unique owned row, the captured
instance and the entry correspondence. Callers see the public requirement
contract; the owning body is checked separately under its written and
inherited clauses. A compilation of entries only also queues the original
generic source form it reaches. One immutable capture index serves the
compilation's root, forms and witnesses.

Proof forms keep their actual static source binders, unused ones included,
in `Elaboration::generic_binders`, beside the static-value counts and rigid
value rows. Publication refuses those forms. A declared call may pass on a
rigid result, whose value row keeps its exact rigid identity; the physical
stand-in grants no bounds or other scalar facts. Closed runtime instances
keep no list of open binders.

The specification's closure names two sets that are not roots here, so the
verdict does not cover them and a router must not treat it as if it did. The
closure includes "the Build and preparation entries the compile
executes":

- **The Build program in `build.omg`.** Build activation reads it under the
  Build's dependency scope and checks it with the lowered-form checker before
  running it.
- **The bound target's entry-contract source**
  (`source/library/system/entry/platforms/<os>/<arch>/entry.omg`), whose machines plan how
  the program is entered. It is a toolchain file, so its machines are judged
  only if something reaches them; acceptance does not cover the helpers
  nothing reaches.

### Generic machines

As an experiment for
[the checker's generic bodies](../../03_check/06_lowered-program-to-checked-program/README.md#generic-bodies-experiment),
three kinds of generic parameter are read: an implementation parameter
(`Selected satisfies Step`), through which the body calls members
(`Selected::apply(x)`); a value parameter (`const Units: u64`), which the
body and its contract name like a formal; and an opaque type parameter
(`T`), whose values the body can pass on. A machine whose generic parameters
are all of these kinds is read in two forms.

- **Its specializations**, by `elaborate`. Stage 04 generates one closed
  machine for each static application such as `advance::<Double>`. A call of
  `advance::<Double>` is read as a direct call of that machine; inside it, the
  call through the parameter is read as a direct call of the selected
  member. Each such call is recorded in `Elaboration::selections` with the
  parameter, trait, requirement and member, all as symbols. A machine
  generated for a value argument (`clamp<7>`) has an integer literal
  wherever its declaration named the binder, so it reads as any closed
  machine. Generated machines are read only when every generic parameter of
  the declaration is an implementation or value parameter; an application
  with a type argument is still `call static application arguments`, and a
  member named through the implementation itself (`Double::apply(x)`) is
  still `call static requirement dispatch`.
  For record index equalities, the lowered machine also identifies the scalar
  arguments by their generic binders and the operations selected from each
  closed named implementation by their requirement. The checker needs these
  bindings even when specialization folds all the calls that formed an index.
- **The generic check form**, by `elaborate_generic`. The declared machine
  is read with its parameters rigid. A call through an implementation
  parameter names the requirement, which becomes a machine with a
  signature, a contract and no body (`Elaboration::requirements`,
  `lower_generic`), lowered with no block. A value parameter becomes an
  undefined scalar formal of the binder's carrier, after the authored ones
  (`Elaboration::value_parameters`): a name in the body or a clause
  resolves to it by the binder's symbol, and only its `requires` say
  anything about it. Only an integer carrier is served. A computed array length in a formal, result or applied record field
  gets a `u64` input in the generic check form. Arrays with the same
  canonical type share that input. The reader checks the length expression
  at its declared integer width. If the signature supplies every const
  operand, it records the arithmetic conditions that make the length fit
  and relates the input to the resulting value. For example, the field
  length in `Matrix<R, C>` equals `R * C`, and the product must fit its
  declared integer width. Each closed use evaluates the expression at its
  actual arguments. A generic form is never sealed, encoded or run. The
  implementation's conformance witness reads the requirement at the same
  supplied type with the same extra inputs (`read_callable_signature`), so
  it forwards them positionally. A default member copied into the
  implementation (`Selected::forward`) has its own copy of the requirement's
  binder; the requirement already reads that binder by name, so it is not a
  second input.
  A named call to such a copy with its own static arguments targets the
  closed copy stage 04 recorded (`captured_member_closure`), and its
  selection carries the requirement's value arguments at those arguments.
  In a closed machine, a computed length whose expression evaluates to an
  unsigned integer of at most 64 bits is a literal extent
  (`closed_integer_value_in`), so an array literal checks against it. A
  literal whose length differs from that extent is a rejection, not a
  refusal. Template contracts are gathered along the whole chain of copy
  templates, so a closed copy of a copy finds its prepared contract.

**A requirement with value parameters** (`trait Bounded { machine
value<const Units: u64>(input: u64) -> u64 requires input <= Units ...; }`)
is read at the literals a call binds them to: `Implementation::value::<7>(x)`
is held to the contract with 7 wherever the clauses name `Units`
(`requirement_signature`, `ClauseScope::bound`). Each literal is one of the
call site's static arguments and must be exactly one integer literal
(`StaticMachineArgument::const_literal`); the requirement becomes one machine
per tuple of them (`Elaboration::value_arguments`). In a generated machine
the same call targets the machine stage 04 generated from the selected
member for those arguments, and its selection records the literals
(`Selected::value_arguments`). The reader states the requirement's contract
from its declaration and those literals; dispatch carries the exact
requirement and selected realization, not a second prepared signature.

A closed trait requirement owns the operators in its substituted clauses.
Selection capture visits those clauses when the current check reads that
signature. Traversing a trait can also encounter requirements instantiated for
other checks.

**A type parameter** of the generic check form's entry is rigid: a formal
or result of type `T` has `ValueType::Rigid`, which is neither a scalar nor a
record, so every operator, comparison, field and literal rule refuses it.
What each type parameter in scope stands for is kept beside the machine
being read (`Program::scope`), looked up by the binder's symbol. A call of
another generic machine at the entry's own type parameters,
`forward::<T>(item, limit)`, is read from the bindings of the call's static
application: the callee becomes one bodiless machine per tuple of type
arguments, with its signature and contract at those types
(`Program::application`, `Elaboration::applications`). A body may name a
value of `T` only once unless `T` is declared `[copy]`; a `[linear]`
parameter, a local of type `T` and a call that returns a `T` are refused. A
machine stage 04 generated for a type argument is closed and reads like any
closed machine, as far as its clauses and body are in the subset.

**A generated machine of a finite type family** keeps its type equations.
Stage 04 does not fold them: the machine generated from `threshold<T>
requires T == u32 || T == u64 { transition T == u32 { true -> (37u32), _ ->
(73u64) } }` for `u32` still holds `requires u32 == u32 || u32 == u64`, a
local bound to `u32 == u32`, both arms, and an arm that returns a `u64`
from a machine whose result is `u32`. Such an equation is static
([generics.md](../../../../../../../wiki/spec/language/generics.md#static-type-equality):
"a branch with established `T == u32` may use that equality to check its
operations and values as u32. On leaving the branch, only facts common to
its surviving predecessors remain"), so the reader decides it
(`static_truth`). Two closed builtin types are equal exactly when their
symbols name the same compiler-installed atom; a local bound to such a
truth, and `==`, `&&`, `||` and `!` over those, are decided the same way. A
`requires` or `ensures` clause decided true adds no clause; one decided
false is refused. An arm whose guard is decided false belongs to another
type and is not read, because it is typed under an equation that is false
here. An arm decided true is taken unconditionally, and the arms after it
are not read. A lone Boolean literal decides nothing this way: only a type
equation makes a condition static. An equation with a rigid type parameter,
a data type or an application on either side is not decided, so the opaque
generic form of such a machine is refused (`expression type expression`).

**The family itself** is read once per alternative it lists, by
`elaborate_alternatives`: `family_alternatives` finds the one `requires`
clause that is a disjunction of `T == X` with `X` a builtin scalar type,
and each check reads the declaration as its entry with `T` fixed to one `X`
(`Reading::Alternative`). A type equation naming `T` is then decided as if
stage 04 had substituted it. Inside a machine contract clause a type
equation guards what follows it (generics.md: "Conjuncts are read left to
right; a disjunct whose type equation is false for the instantiation holds
vacuously"): a conjunct decided true is dropped, and a disjunct that a type
equation decides false (`guarded_false`) is not read, so a conjunct typed
only under another alternative is never typed. What remains must be a
clause the reader serves; a clause decided false outright is refused.

`elaborate_witness` builds the claim that an implementation refines a
requirement: the requirement's contract, at the given value arguments, on a
body that is one call of the implementation. `template_of` gives the
declaration a generated machine came from. A callable parameter, a value
binder that may hold a runtime value (`Count: u32` without `const`), a value
parameter of a non-integer carrier, and a type parameter with a declared
type equation are still refused, either by the rule they break and the
declaration's name (`machine linear type parameter: \`relay\``) or by the
parameter's own refusal (findings 29 to 32).

A contract clause that is the literal `true` adds no clause: like an absent
`requires` or `ensures`, it asks and promises nothing.

### Casts

`operand as T` is read when both the operand's type and `T` are builtin
integers and neither carries a domain
([domains](../../../../../../../wiki/spec/language/domains.md#carrier-casts): "The
operand of a carrier cast must carry no domain."). Lowering emits the one
exact conversion the two carriers determine: `IntegerWiden` when every
operand value is representable in `T` (a wider carrier of the same sign, or
unsigned to a wider signed one), and otherwise `IntegerExactCast` with an
`OperationSafety` obligation ("exact widening, or narrowing with
representability proved"). A cast to the operand's own carrier converts
nothing and is its operand. When a cast involves a floating-point carrier, the
reader attaches the cast expression and its lexical owner to the call of the
sealed Core conversion. The checker still requires exact representability.

The reader decides from what the typed trees record, never from the cast's
spelling: a recast (`CastForm::Recast`), a cast with a domain symbol, a cast
into `Trapping`, a cast that changes the carrier of a policy-qualified
integer ([Arithmetic policies](#arithmetic-policies) serves the one that
keeps it), and an operand with no carrier of its own (an anonymous
literal or rational expression, which the
[numeric landing rules](../../../../../../../wiki/spec/language/numeric_values.md#fractional-intermediate-diagnostics)
land) are each refused as `Unsupported`.

### Arithmetic policies

An integer formal, local, result or field may be of type `T in Wrapping` or
`T in Saturating`, for a builtin integer `T`. Such a type is a different
type from `T` (`ValueType::Qualified`), stored and compared as `T`
([numeric values](../../../../../../../wiki/spec/language/numeric_values.md#overflow-policies):
"Adding and removing a policy domain ... change future operations, not
existing payloads"). Every typing rule compares the whole type, so a
destination takes only a value whose type carries exactly its policy
([domains](../../../../../../../wiki/spec/language/domains.md#literals-and-expected-types):
"the supplied expression's static type must carry exactly the domains the
destination declares").

- **Operators.** `+`, `-`, `*`, `/`, `%`, `<<` and `>>` over two operands of
  one policy, or over one such operand and a literal, are that policy's
  operation and their result carries the policy
  ([policy domains](../../../../../../../wiki/spec/language/numeric_values.md#policy-domains)).
  Lowering names the operation, `WrappingIntegerAdd`, `SaturatingIntegerAdd`
  and so on. A Wrapping or Saturating add, subtract and multiply is total
  and owes nothing; a divide and a remainder owe their divisor under either
  policy ("An overflow policy does not invent a result for undefined
  operands such as an integer zero divisor"); a Wrapping shift reduces its
  count and is total. A shift's count keeps its own plain type. The
  comparisons compare the stored values and return `bool`.
- **Casts.** `x as T in Wrapping` and `w as T` add and remove the policy.
  The cast is its operand (`ExpressionKind::Requalify`): no operation is
  emitted, and the operand keeps whatever operations its own type chose.
  When `x` is a plain integer of another carrier, the carrier is converted
  first by the one exact conversion of [Casts](#casts), with its
  `OperationSafety` obligation when it narrows: a policy never makes `as`
  truncate or clamp
  ([domains](../../../../../../../wiki/spec/language/domains.md#domain-casts):
  "`as` never calls user code, rounds, saturates, traps"). A literal operand
  lands in the carrier the cast names, so `5 as u32 in Wrapping` is the
  Wrapping constant.
- **Suffixed operators.** An operator suffix (`%` Wrapping, `|` Saturating,
  `!` Trapping, as in `a +! b`) selects the policy for that one operation.
  It takes only unqualified integer operands and returns the bare carrier;
  the operation carries the policy, not the values. It converts no operand
  and changes no inner expression's policy.
  A `!` form lowers to one `TrappingInteger` operation, which is its own
  `Trap` site. Its `CrashCoverage` obligation needs either the Exact
  operation to be defined or a published route of the machine for the same
  cause. The checker knows the Exact result only on its normal successor.
  A `Trapping`-qualified value selects the same trap route for arithmetic
  and shifts. Bitwise operations preserve its type and need no crash route.
- **Core word signatures.** A shift takes an independently typed integer
  count. The shifted value alone selects the shift behavior and result type.
  Saturating left shift checks the original count and clamps the shifted
  result against the carrier bounds.
- **Contracts.** A clause names a policy-qualified formal, field or result
  as its stored value. Bitwise operations keep their total denotation.

The checker takes each operation's obligation and result equation from
Terminal semantics, so a policy operation is judged as itself: nothing here
tells it that a Wrapping sum is the mathematical sum, and it has no rule that
bounds one.

Refused by name:

| Construct | Refusal detail |
| --- | --- |
| a type constrained by a declared domain, alone or beside a policy | `type constrained by a domain that is not one arithmetic policy` |
| a policy on `bool` or a float | `type arithmetic policy on a type that is not an integer` |
| non-shift operands under two different policies | `typing operands under two arithmetic policies` |
| Saturating left shift as a contract term | `contract selected arithmetic operator has no canonical contract term` |
| a cast that changes the carrier of an integer that already carries a policy ("Rejected: each of these changes the carrier of a qualified value") | `expression cast that changes the carrier of a policy-qualified integer` |
| a literal or other plain value where a policy-qualified one is declared: `let x: u32 in Wrapping = 5;`, an argument, a field initializer, a result ("An expected type selects the carrier in which an anonymous literal lands. It never inserts a domain cast") | `typing local initializer without the arithmetic policy of its local`, `typing argument types`, `typing record literal field type`, `typing arm value type`, `typing final value type`, `typing assigned value type` |

### Mathematical integers in a clause

A machine's `requires`, `ensures` or crash guard may compare mathematical integers:
`requires embed(rest) + embed(count) * 10 <= 99`. `embed` takes a runtime
integer into the unbounded integers
([proof contracts](../../../../../../../wiki/spec/proofs/contracts.md#mathematical-values-and-quantification):
"Runtime integer/address values enter mathematical integer arithmetic through
the total `embed` projection, retaining exact carrier range"), where `+`, `-`
and `*` cannot overflow
([mathematical values](../../../../../../../wiki/spec/terminal-psi/mathematical_values.md#integer-terms):
"These terms denote unbounded mathematical integers and cannot overflow"). So
such a clause computes nothing in a carrier and owes no formation condition
(a proof that the term can be computed at all). Carrier arithmetic in a
clause is different (`requires a + b <= 99`, which "discharge[s]
representability before formation"): the reader keeps the selected operation
as a canonical scalar term, and stage 06 proves its formation from other,
already-formed clauses before the clause containing it can supply facts. The
same rule applies to fields, nested terms, result contracts and domains. Wrapping and saturating
division still require a nonzero divisor; trapping arithmetic is refused in
clauses because its operation may crash.

A comparison is mathematical when an `embed` stands on either side beneath
binary operators only (`mathematical`). `embed` is the builtin by the symbol
stage 02 resolved the call to, never by its spelling. Each side is read by
`clause_term` as a mathematical integer (`ClauseUse::Integer`), the same way
in a machine contract, a data or domain predicate and the body of a
transparent `let` definition:

- `embed(t)`, where `t` is any term a clause of that kind may already name:
  a formal, a field of a record formal or a borrowed formal in an entry
  `requires`, `result` in an `ensures`, a bound value parameter, a typed
  literal. The embedding keeps `t`'s carrier (`IntegerMathTerm::MathValue`
  for a value, `Embed` for a field of a place).
- an anonymous integer literal, or a wholly anonymous tree whose exact value
  is integral ("An anonymous integral final value can land in mathematical
  `Int` or `Nat` without fractional-history acknowledgment");
- `+`, `-` and `*` of those.

`<=`, `<`, `==`, `>=`, `>` become `IntegerMathLessOrEqual`,
`IntegerMathLessThan` and `IntegerMathEqual` (operands in the vocabulary's
order, as the codec requires); `!=` is `a < b or b < a`, as for carrier
integers. Selected operator calls keep their authored spelling when printed in
a clause, including comparisons over domain-qualified operands. A clause's
text for diagnostics keeps each embedded formal open, so
a call's statement reads `embed(a) + embed(b) * 10 <= 99` over its own
arguments.

| Construct | Refusal detail |
| --- | --- |
| trapping arithmetic in a clause term, `a +! b` | `a trapping operator ... in a contract clause: an operation that can crash forms no proof term` |
| a cast, or a call other than `embed`, in a clause term | `contract cast in a clause term`, `contract call in a clause term` |
| `embed` that is not a side of a comparison or beneath its arithmetic, `embed(embed(a))` | `contract embed where a carrier value is needed: it is a mathematical integer` |
| `embed` of a Boolean, or with other than one argument | `contract embed of a value that is not an integer`, `contract embed of other than one value` |
| `/` or `%` between mathematical integers (rational division, or the named quotient and remainder) | `contract mathematical division in a clause` |
| a shift or bitwise operator, or a suffixed operator, between mathematical integers | `contract mathematical operator other than add, subtract and multiply`, `contract policy operator in a mathematical term` |
| a runtime value or typed literal that is not embedded, `embed(a) + b` or `embed(a) <= 99u8` | `contract runtime value in a mathematical term without embed`, `contract typed literal in a mathematical term without embed` |
| a cast or a call inside a mathematical term, `embed(a) as Nat`, `integer::quotient(..)` | `contract cast in a mathematical term`, `contract call in a mathematical term` |
| a literal past 64 bits, or an anonymous tree whose value is fractional | `contract mathematical literal beyond 64 bits`, `contract fractional anonymous value in a mathematical term` |
| the comparison in a data `requires`, whose establishment goals do not yet serve mathematical comparisons | `contract mathematical comparison in a data requires` |

Crash guards and loop-head requirements replace formals with actual values
the same checked way call requirements and guarantees do. The substitution
keeps mathematical arithmetic and total policy operations and replaces each
exact formal identity; a name with no binding is refused, never left to be
mistaken for a value of the caller. A crash guard is read in the scope of an
entry `requires`, so it may read a formal's field or element
(`crashes Trap items[index] == 0`). Lowering names the leaves it reads in the
callee and at each call, and a call's crash continuations name the storage
each structural actual stands for: its place, followed by the path a
projected actual lends, so `items[index]` over `@pair.items` becomes
`pair.items[index]`, and over an element chosen at run time (`@rows[row]`)
it becomes `rows[row][index]`, with the selector as an index over the
caller's value (`contract_forms::call_storage`). A guard over an actual
whose path has no canonical form is refused (`contract clause names a
structural formal whose actual has no canonical path`).

### Erased scalar bindings

A scalar formal or local may be `[erased]`
([proof contracts](../../../../../../../wiki/spec/proofs/contracts.md#explicit-erased-bindings):
"The binding remains in checking and semantic identity but contributes no
runtime field, address, read, or cleanup. It may supply proof computation or
static authorization; it cannot determine runtime data or control."). This is
the first slice of the
[proofs, evidence and quotients lane](../../../../../../../wiki/drafts/designs/proofs_evidence_lane.md).

- **An erased scalar formal** has a value identity, so `requires` and `ensures`
  clauses name it like any formal, and no runtime lane: Terminal Psi declares
  it in `MachineContract::erased_scalar_formals`, not in `parameters` or
  `parameter_order`
  ([encoding](../../../../psi/artifact/wire/encoding.md): "Erased
  formals occupy no tag."). Its identity comes after the result
  pseudo-value; `Signature::formal_values` is the one numbering the reader
  and lowering share.
- **An erased record or fixed-array parameter** carries its declared type in
  `erased_proof_formals`. A call supplies the field or element terms in
  `erased_proof_arguments`. Forwarding an erased parameter names its proof
  position. Lowering currently supports plain constructors with Boolean or
  integer literals and rejects constructors with outstanding data requirements.
- **The argument for an erased scalar formal** is a term, not an operand
  (contracts.md: "Construction supplies the erased term"). It goes into the
  call's `erased_arguments` as a `ScalarTerm` and no operation computes it.
- **An erased local**, `let w [erased]: T = term;`, names its term
  (`Statement::Witness`) and emits nothing.

A term is a literal or a scalar binding, relevant or erased: the forms with
no formation condition. Anything that computes has one (contracts.md, "Total
arithmetic": "Exact operations discharge representability before formation"),
and no operation of the lowered form would own it, so it is refused.

| Construct | Refusal detail |
| --- | --- |
| an erased local of a data type | `statement erased local of a data type`, `expression erased term of a data type` |
| a term that computes, or reads a local declared without an initializer | `expression erased term other than a literal or a binding`, `expression erased term that reads storage` |
| an erased local with no initializer | `statement erased local without an initializer` |
| a runtime expression that reads an erased binding | `expression runtime use of an erased binding` (finding 34) |
| a crash route guard that names an erased formal | `contract route guard names a value that is not a formal` |

### Loops

A loop in Omega is a machine whose transition arm calls it again, directly
or through other machines. The subset serves such a call cycle between
scalar machines when every call between its members stands in terminal
position (an arm's target, or the body's final value): `machine spin(n: u32)
-> u32 { transition n > 0 { true -> spin(n - 1), false -> 0 } }`, and the
same through two or more machines.
[termination](../../../../../../../wiki/spec/language/termination.md#calls-and-productive-loops):
"A productive terminal-transfer cycle without a termination promise may run
forever and owes no rank". [Call cycles as loops](#call-cycles-as-loops)
gives the lowered form.

A loop can name its decreasing measure with `terminates by remaining`,
`terminates by bytes -> Slice::Length` or `terminates by (cursor, limit) ->
Nat::BoundedDistance`. A cursor approaching a fixed bound can use
`terminates by cursor -> Nat::IncreasingTo(limit)`. Each recursive transfer
must prove that its successor has the same limit. The reader uses the resolved typed expressions and
checks explicit natural views against their sealed catalog headers. Short
forms use the carrier's canonical default; a pair is not a carrier and
has none, so the author names its view. A user-written lookalike grants
no ranking rules. Measures may use scalar formals, integer constants,
exact subtraction and the length of a borrowed byte-view formal. Bounded
distance uses ordinary unsigned saturating subtraction to keep zero at
and beyond the limit. In a ranked group of mutually recursive machines, every member keeps
a private measure. A recursive call group may declare
its decreasing measure in one machine and pass the values it needs through
helpers. The compiler follows each call's actual argument bindings to express
that measure using the helper's own inputs. It refuses an expression that
would depend on a local, field read or call result at helper entry. Every
internal edge still proves its comparison, and every complete cycle still
contains strict descent. This adds no public termination promise to a helper.

A `match` at the end of a machine can return its chosen arm directly. Recursive
calls in those arms participate in the same call group. Calls used to evaluate
the subject, patterns or other operands still have work after they return, so
they keep their continuations. A match whose value is used by another expression
keeps its shared result continuation instead.
[Rankings](#rankings) describes their lowering. A bare `terminates` can rely
on such loops only when every reachable cycle is ranked.

When a member declares a rank range, its entry checks the normalized rank
against the two typed endpoints. The resulting block invariant carries
these inequalities through an ordinary checked arrival. This includes the
first invocation and recursive re-entry. The member’s public preconditions
retain their authored meaning.

The rest of the loops lane
(`wiki/drafts/designs/loops_recursion_termination_lane.md`) is refused by
name until the slice that serves it:

| Construct | Refusal detail |
| --- | --- |
| a call of a member whose result the caller goes on to use, `1 + f(n)` (runtime lowering; ranked non-tail recursion is admitted during compile-time evaluation) | `call recursion outside a terminal position` |
| a view with no admitted resolved selection, including an authored lookalike | `contract ranking view has no admitted resolved selection`, `contract selected ranking view is not an admitted compiler ranking declaration` |
| view arguments | `contract ranking view arguments` |
| several subjects under a single-subject view | `contract selected ranking view requires exactly one subject` |
| a signed subject under `Nat::Descending` | `contract natural ranking needs an unsigned integer subject` |
| an address or width-generic rank carrier | `contract ranking needs a closed finite integer carrier` |
| a length measure whose base is not a formal | `contract length ranking subject is not a resolved formal` |
| another computed form outside constants, exact subtraction and descriptor length | `contract ranking expression has no pure integer normalization` |
| a witness without resolved typed subjects | `contract ranking subjects have no resolved expressions` |
| a termination promise that reaches a cycle with a member lacking a measure | `recursive machine-call cycle has no ordinary termination proof` (Violation) |
| `terminates` under a published progress premise that neither an authored nor an inherited `requires x in Profile` clause names | `contract termination under an unread progress premise` |
| a `crashes Cause` clause with a route guard on a member | `contract guarded crash route on a call cycle` |
| a formal, result or local of a type parameter in a member | `machine value of a type parameter on a call cycle` |

A bare `terminates` on a machine that reaches no cycle is served: every
machine it can reach is acyclic and inside the subset, which is the
specification's "A private acyclic body needs no annotation and derives a
local `Terminates` summary".

### Records

The `fields` query consumes the prepared type operand and constructs the same
immutable schema graph as `schema`. Both operations check the lexical
author's authority for the selected type. The core library reads the graph's
field descriptions in declaration order. [Reflection lowering](src/read/typing/reflection.rs)

A formal, a local, a result, a field and an argument may also be a
plain record whose fields are builtin integers, `bool` or other such records.
A `[copy]` declaration permits copying; ordinary data remains affine. On such values the subset
serves:

- the record literal `Record { first: first_value, second: second_value }`, the field read `record.first` and `record.first.second`,
  and copying a record value (`let copy = original;`, passing it by value, returning
  it, moving it into a field of a literal);
- a store into a field of a `mutable` local, `record.first = next_value` and `record.first.second = next_value`, and the
  replacement of a record field by a record, `segment.from = point`;
- whole assignment to a `mutable` local, `record = Record { ... }` and `record = other;`;
- a local declared without an initializer: `mutable record: Record;` holds the zero
  value of `Record`, and `mutable count: u32;` holds zero;
- the record pattern `let { first, second as renamed, third as _ } = record;` over a place: each
  bound field is the ordinary local that follows the pattern's marker, a
  field read of the subject, and the marker itself lowers to nothing. The
  pattern is served when its roster names every field of the subject's
  record ([patterns](../../../../../../../wiki/spec/language/patterns.md#irrefutable-data-bindings):
  "A pattern that can fail rejects; a binding introduces no hidden branch,
  trap, fallback or runtime assertion."). One that omits a field is refused
  as `statement record pattern that omits a field`. The positional pattern
  `let (first_value, _) = record;`, a final `..` and the headed `let Record { first, second as _ } = record;`
  reach this stage as the same marker and field reads, because typing gave
  each place and each waived field its name;
- a dispatch arm whose pattern decomposes a record, `Record { first, second as _ } -> ...`
  or `(first_value, ..) -> ...`, in a `match` and in a `transition`. A record has one
  shape, so the arm takes every value as `_` does and the dispatch has no
  case terminator: lowering jumps to the arm's block with the subject saved
  for the field reads its bindings became. The pattern must name each field
  at most once, and all of them unless it ends in `..`. A domain head such as
  `Header::Selected` tests the resolved membership predicate on that saved
  subject. The wildcard receives values for which the predicate is false;
- a `requires` on the declaration, over `self` and its fields
  ([Data `requires`](#data-requires)).

Data with no field and no case, `data Token {}`, is a record whose roster is
empty. A value of it is established by `Token {}` or by a local declared
without an initializer, copied or moved by the same rule as any record, and
is a field, an argument and the referent of a reference like one. It has no
leaf, so nothing reads from it and no write log row speaks of it; that a
value which is not `[copy]` moves once is the custody replay's judgment
(`terminal_semantics::plain_affine`), which works on places, not leaves.

`[copy]` is required, not inferred
([ownership](../../../../../../../wiki/spec/language/ownership.md): "A record still
requires an explicit `[copy]` declaration; copyable fields do not change the
affine default."). Plain data without it moves at most once. The exact
parts moved out become unavailable, and disjoint sibling fields stay
readable. Moving a whole owned value consumes the storage it came from.
Moving out one field leaves its owner allocated; on normal paths the
remaining parts are disposed of before that storage is retired. A named
affine local gets its own storage, separate from its initializer or call
result. This first ownership slice handles only data whose cleanup runs no
code and that carries no conserved claim: cleanup hooks, linear data, fields
holding references, moving out of borrowed storage, and joins where the
arriving paths disagree on what has been moved are refused.

A read through a moved-from reference, or a payload borrowed in a case arm
the subject does not select, has no descriptor origin, because the value it
would come from was transferred. When publishing reference results or the
storage plan refuses such a read as not supported, `references::results::moved_use_behind`
asks the custody replay for the use after move in that machine and refuses
the program for it instead, at its own site.

A declaration may state lifetime parameters, `data Outer<'a>`, and a field
may apply such data at them, `inner: Inner<'a>`. A lifetime argument selects
nothing a value is made of
([lifetimes](../../../../../../../wiki/spec/language/lifetimes.md#binders-and-source-applications):
"Lifetime arguments are erased regions, separate from runtime generic arity,
layout and monomorphization."), so the declaration is one record type
whatever lifetimes a use applies it at, and a formal, local or result may
name it bare. What a lifetime relates is a stored view ("A lifetime relates a
borrowed result or stored view to storage that remains valid for its use").
View values retain their complete lifetime tuples separately from their storage
rows. Erasing lifetimes in the lowered form never permits storing a view of an
incompatible region. Shared byte views use the inline byte-field representation
(`StructuralFieldType::ByteSequence`, with the view type as its inline carrier).
Replacing that descriptor uses `StructuralByteViewFieldStore`; zero initialization
supplies the empty shared view, which borrows no backing.

Unqualified exclusive byte views and typed views remain ordinary structural
fields. They transport affine permission descriptors, not backing contents.
Keeping an incoming mutable view in a local aggregate establishes a child
reborrow; it preserves the incoming descriptor and keeps its backing loan live.
Qualified mutable, write-only and access-unspecified byte-view fields remain
unsupported. Primitive and plain-record reference fields likewise use structural
descriptor types, with their own loan and restoration checks.

The source-record mapping belongs to the declaration, while each value carries
its actual lifetime arguments. It retains the source type occurrence, bare or
applied, so source correspondence can check the declared field and carrier types.
The reader checks the declaration and each application itself, because the
stage that did so was removed ("They must match the declaration's lifetime
arity and use binders declared in the lexical owner. Duplicate binders and
undeclared tags reject."). The typed trees decide which declaration owns the
lifetimes an application names: the declaration they retained for that
occurrence of the type (as stage 03 does for the type of a literal nested in
another literal), or else the declaration being read, meaning the data
declaration the member belongs to or the machine whose signature or body it
is in. A tag that owner has no
binder for, in a data application or on a reference such as `@'a [u8]`, is
the program's error and is rejected, not refused as an unserved type
(`read/storage/places.rs`, `reference_lifetime_declared`).

A call instantiates the callee's lifetime parameters once for that invocation.
A named result type or static argument can fix the required lifetime before
the runtime arguments are read. The lifetime of a view stored inside a
writable referent is also fixed because the callee can replace that view.
When another argument supplies an unrelated declared lifetime, the reader
reports the mismatch at that argument. For example, a helper cannot install
a source view at `'input` into a caller's writable holder at `'slot` unless
the caller can establish that relationship. [Lifetime rules](../../../../../../../wiki/spec/language/lifetimes.md#returned-views)

The reader currently still refuses a shared-only call with independent view
lifetimes (`CALL-SHARED-VIEW-LIFETIME-INTERSECTION`); under the ratified
[call-site shared-view lifetime intersection](../../../../../../../wiki/spec/language/lifetimes.md#call-site-shared-view-lifetime-intersection)
rule, covariant read-only arguments infer their common shorter lifetime while
keeping every contributing loan active.

### Parameter storage and writable locals

An owned parameter keeps its supplied value throughout the invocation. Source
that changes an owned value first binds it to a writable local, for example
`mutable updated: Pair = input;`. The body can assign to the local, write its
fields, or lend it with `@mutable`. The parameter name in a contract still
denotes the original argument. A reference parameter grants the access written
in its type. [Contract inputs and working values](../../../../../../../wiki/spec/language/state_contracts.md#contract-inputs-and-working-values)

### References

The first slice of the references and loans lane: a formal passed by `@T`
or `@mutable T`, for a builtin scalar or plain record `T`, and the loans a direct
call forms for it.

- **A borrowed formal** is read as its referent type with the reference
  beside it (`Signature::borrowed`). It is a place whatever its referent: a
  root `Parameter` place declared with the reference's access
  (`SharedBorrow`, `MutableBorrow`), holding the caller's storage for the
  activation ([ownership](../../../../../../../wiki/spec/language/ownership.md#borrows-and-aliases):
  "Borrowed arguments continue to denote the original storage, not a
  caller-side snapshot chosen because the referent is small."). A scalar
  referent is a place of its primitive type, read with
  `PrimitiveScalarRead` and stored with `WriteOnlyPrimitiveStore`, as a
  home is; a record referent is read and stored by field, as a record
  formal is. Only `@mutable` lets the body store into it. The formals that are
  places, record formals and borrowed formals in position order, are the
  machine's first places, so a clause names the `k`-th of them as place
  `k + 1`. An entry `requires` may read a borrowed scalar formal's referent
  (`$x < 10`) or a field of a borrowed record (`cell.value > 0`): what the
  storage holds at entry. A bare `x < 10` is refused as it is in a body,
  since Omega never inserts a dereference
  ([explicit dereference](../../../../../../../wiki/spec/language/expressions.md#explicit-dereference)).
- **A loan** is the argument for a borrowed formal: `@place` or `@mutable
  place` with the formal's access, the place a slot or a field path beneath
  one (`ExpressionKind::Borrow`), or a borrowed formal of the caller named
  whole, which reborrows its referent (`set(value)`). A shared value parameter
  also borrows an owned place of the same type for the duration of the call.
  The call passes the
  lent place itself as a structural argument with the loan's access, the
  invocation row names that exact place, and one `Loan` obligation is
  minted at the point before the call: captured place, access, and lender
  (`Lender::Owner` for owned storage, `Lender::Incoming` beneath a borrowed
  formal). [loans](../../../../../../../wiki/spec/terminal-psi/loans.md): "Loan
  formation captures a place, not a live selector expression." A scalar
  local that is an SSA value gets a home holding its current value first
  (`EstablishPrimitiveLocal`), and the slot names that home from then on.
  A whole borrowed loop parameter supplies one incoming lender on each
  arrival. When a back edge swaps parameters, lowering checks the type and
  access of every possible original input before recording that lender.
- **Data predicates stay owed through a loan.** Shared and exclusive formals
  may both refer to established data with `requires`, nested data included.
  A store through an exclusive reference owes the same data obligations as a
  store into owned storage. The checker's invariant windows require the
  predicate to hold again when the loan is handed back on a normal path. This
  check uses the incoming data predicate and the fields the callee writes.
  A write-only formal can replace a field without loading its previous value.
  Reading a scalar or a stored descriptor through that formal is refused.
- **When the call returns**, the loan has ended: each is formed for one call
  and returns with it, so no loan is live on any edge. An exclusive loan
  logs `Overwritten` on the lent place at the call's normal continuation:
  the callee may have stored anything beneath it, and nothing else changes,
  so a sibling field keeps what it held
  ([exact projected-path scoping](../../../../../../../AGENTS.md)). A shared loan
  logs nothing.

A borrow of a case payload uses the saved match subject and the selected field path. When a call produced the subject, the arm borrows that call's result in place. The subject's cleanup on the outgoing edge bounds the loan.

Whether two loans of one call may both be formed, and whether a reborrow
asks for more than its parent holds, is the checker's judgment
([terminal-psi-to-terminal-psi](../../03_check/06_lowered-program-to-checked-program/README.md#loans)). The reader
refuses, by name, what the slice does not serve:

| Construct | Refusal detail |
| --- | --- |
| A reference with a named lifetime, an `[erased]` reference, `mutable` on a shared reference, a reference of a requirement, a referent of a type parameter | `parameter reference parameter with a named lifetime`, `parameter erased reference parameter`, `parameter mutable binding of a shared reference`, `parameter reference parameter of a requirement`, `parameter reference to a value of a type parameter` |
| a reference local, a reference result or field, a reference anywhere but a formal | `type reference` |
| a borrow anywhere but the argument for a borrowed formal | `expression borrow` |
| an owned argument that requires an explicit loan, a borrow with another access than its formal's, or a borrow of a value that is not a place | `call argument for a borrowed formal that is not a borrow`, `call borrow whose access differs from its formal's`, `call borrow of a value that is not a place` |
| `@mutable` of a binding that is not `mutable` (an exclusive reborrow of a shared reference is the checker's conflict) | `call exclusive loan of an immutable binding` |
| another argument of the same call that names a lent slot (`update(@mutable target, target)`): Lowering evaluates an earlier scalar to a value or transfers an owned record into its own home before the next loan forms. An overlapping read after an exclusive loan still refuses. A shared loan beside a shared loan is not refused: a nested call's `@target` in `combine(inspect(@target), @target)` reborrows and moves nothing | `argument that names storage another argument lends` |
| a loan that would give an SSA local a home inside the right of `&&` or `||` or a value `match` arm, so on some paths only | `call loan of a value local on some paths only` |
| `mutable binding = reference;` without a declared type | `statement mutable local bound to a reference without a declared type` |
| whole assignment to a slice formal | `statement whole assignment through a reference` |
| an `ensures` that names a borrowed formal: what it holds at the return is a version no slice states yet | `contract clause that names a borrowed formal outside requires`, `contract clause that projects a formal or result` |

### Sums

A `data` declaration whose members are all cases is a sum,
served wherever a record is: as a formal, a local, a result, a field or
payload field, and an argument. A payload field is a builtin integer,
`bool` or other such data. On sums the subset serves:

- the case literal `Choice::Branch { payload: value }`, `Choice::Branch {}` and `Choice::Branch`, and copying a
  `[copy]` sum value;
- membership `choice in Choice::Branch`, including on a sum with payload fields;
- ordinary `==` and `!=` between the same complete, unqualified payload-free
  sum types, through observed value expressions. Equality compares retained
  case identities and observes the left operand before evaluating the right.
  A selected user comparison remains a call; a named-case operand is only a
  lowering optimization. Payload-bearing equality keeps its selected
  comparison or conformance call;
- `transition choice { Choice::First { payload } -> .., Choice::Second -> .., _ -> .. }`, with payload
  bindings, renames (`payload as renamed`), waived fields (`payload as _`), field-value tests
  (`payload: value`), guards and `..`, with repeated alternatives and an ordered fallback;
- `match` and `transition` over a record, including field equality tests and guards
  that read bindings from the saved subject;
- value-position `match` over a sum expression, with scalar arms;
- a local of sum type declared without an initializer, which holds the
  first declared case with a zeroed payload.

Whether a payload may be named where it is named is not decided here. It is
the checker's payload judgment
([terminal-psi-to-terminal-psi](../../03_check/06_lowered-program-to-checked-program/README.md#payload-access)), and so
is the completeness of every dispatch it is handed.

An `[erased]` field or payload field is a plain scalar or plain data
([proof contracts](../../../../../../../wiki/spec/proofs/contracts.md#explicit-erased-bindings)).
A scalar one keeps the term its literal supplies, for clauses. One of data
keeps no term: the literal names a constructor without fields
(`proof: Evidence::Only`), which is checked and dropped, or omits the field
when its type has exactly one constructor, that constructor takes no fields
and owes no `requires`, and the type is public or declared in the literal's
package (`erased_field_determined`). Such a field asks nothing of `..`
either. Any other omission is rejected as a rule violation. Zeroed storage
(`let sealed: Sealed;`) is not a literal and is still refused by name.

The rest of the places foundation lane
(`wiki/drafts/designs/places_foundation_lane.md`) is refused by name until
the slice that serves it:

| Construct | Refusal detail |
| --- | --- |
| a `requires` on a case | `type data requires` |
| a data `requires` clause that calls a machine, compares Booleans with `!=`, or names something other than `self`, its fields and literals | `contract clause that is not a comparison or conjunction`, `contract ordering of Booleans`, `contract name other than the clause's subject, a field of it or a literal` |
| a field type constrained by a declared domain or by `Trapping` | `type constrained by a domain that is not one arithmetic policy`, `type constrained by Trapping` |
| linear data, or data with a cleanup selection | `type data with custody` |
| data with common fields beside its cases | `type mixed data` |
| a lifetime binder stated twice, a lifetime application with another count of arguments than its declaration's binders, a field that names lifetime-parameterised data without its arguments | `typing data that declares a lifetime twice`, `typing lifetime argument count differs from the data declaration's`, `data field that elides a lifetime argument` |
| data with type, const or machine parameters, an instance of such data, quotient or opaque data, or data with a carry policy | `type generic data`, `type quotient data`, `type data without a checked shape`, `type data with a carry policy` |
| an erased field of a qualified, borrowed or generic type, a term for an erased field of data other than a constructor without fields, a read of an erased field (by a clause, a data `requires` or a pattern binding), a zero value or `..` where an erased field needs a term | `type data with an erased field of a qualified, borrowed or generic type`, `type data with an erased field of data indexed by values`, `expression erased field of data supplied by a term other than a constructor without fields`, `expression read of an erased field of data`, `statement zero value of data with an erased field`, ``expression record literal that leaves an erased field to `..` `` |
| a store into a field of a value that is not a local, or into an indexed place | `statement store into a value that is not a local`, `statement assignment to a projected place` |
| `let x;` with neither a type nor an initializer | `statement uninitialized local without a declared type` |
| a record pattern that omits a field, or whose subject is not a place | `statement record pattern that omits a field`, `statement record pattern over a value that is not a place` |
| a payload member whose spelling two cases share | `spelling member without a field symbol` (finding 19) |
| a field of a data payload binding, `inner.x` | `expression field read beneath a case payload` |
| a pattern that binds its case | `transition pattern that binds its case` |
| `match` on a scalar or with value patterns, on a subject that is not a place, with a data result | `expression match on a scalar subject`, `expression match arm on a value pattern`, `expression match on a subject that is not a place`, `expression match with a data result` |
| `s in S::C` whose right side names no case | `expression case membership` |
| a pattern that names fewer than all payload fields without `..` | `typing pattern misses a payload field` |
| a clause that names a record formal whole, an `ensures` that projects a formal, and any clause that projects `result` | `contract record formal named whole in a clause`, `contract clause that projects a formal or result`, `contract result of a record machine` |
| `==` and `!=` between records or between two sum values | `expression operator on a record` |
| a field, literal type or pattern roster the typed trees hold only as a spelling | `spelling member without a field symbol`, `spelling record literal without a type symbol`, `spelling record literal field without a symbol`, `spelling field without a symbol`, `spelling record pattern without a resolved subject`, `spelling record pattern field without a symbol` |

A use of a named constant arrives with the symbol selected in its source scope.
Lowering reads the materialized initializer on that declaration and keeps the
use's source location. A target-dependent constant whose evaluation is pending
retains its target observation.
A data constant's evaluated value names its declaration. For an applied
generic declaration the name carries the arguments, as in `Choice<u64>`, and
`constant_aggregate_agrees` accepts it because the materialized initializer
already has the declared carrier.

A scalar reference identifies the complete type of its referent's storage.
For example, retaining `Small` on a mutable borrow of `u32 in Small` publishes
the qualifier on the primitive storage row. The reference keeps its own lifetime.
A domain on a record referent is carried at the path through the reference.

A predicate can read a field from a complete record literal returned by a
checked call. Lowering selects the field by declaration and retains formation
of its siblings in the same predicate. The called body still has to establish
the record invariant. Nested record literals and forwarding calls use the same
field selection.

## How identity is fixed

When a domain names a requirement as an establishment route, lowering uses the
typed declaration to identify its implementation. This covers both a machine
with a written conformance and a member defined inside an implementation.
The cast check and the published route use the same declaration lookup.

- **Types** are scalar only through `SymbolTable::builtin_type_atom` on the
  resolved symbol of a `Named` type, using the shared builtin classification
  in `symbols`. A `Named` type with an invalid symbol is refused as a spelling; a
  declaration spelled `u32` is a different symbol and is refused as nominal.
  Integer literals take their type from the landing stage 04 recorded.
- **Record types** are the `StructuralTypeId` minted for a `SymbolKind::Data`
  symbol's declaration the first time a type names it, a nested record before
  its owner. Nothing here reads a type's name, so data declared in another
  package would take the same route through its symbol and declaration; no
  program with such a type has been run through it yet.
- **Fields** are a position in that declaration and a `StructuralFieldId`
  minted with it, unique in the module. A literal's field and a member are
  matched to the declaration by the field symbol stage 02 recorded
  (`TableStructLiteralField::field_symbol`,
  `TableMemberExpression::selection`'s `Field` variant); an unresolved member
  is refused as a spelling. A selected collection observation carries its
  operation instead of a field symbol.
- **Cases** are a position among the declaration's cases and a
  `StructuralCaseId` minted with it, unique in the module. A case literal, a
  pattern head and the right operand of a case test are matched to the
  declaration by the case symbol; a payload field by its field symbol, as a
  field is. A case of another type than its subject's is refused
  ([structural access](../../../../../../../wiki/spec/terminal-psi/structural_access.md#case-observation):
  "Its case identity must belong to the exact selected sum type; matching
  case spellings in another type supply no authority."). A member's
  `case_variant` is a spelling and is never read.
- **Record patterns** are covered by the roster on the pattern's marker
  local (`TableLocalData::pattern_fields`, `pattern_subject`), which typed
  preparation resolves against the subject's declared record: the marker's
  record symbol must be the declaration of the subject's own record type, and
  each row's field symbol one of its fields. A row without a symbol, or a
  roster resolved against another record, is refused; no row's spelling is
  read.
- **Text identities** exist in one place only. Terminal Psi's own type and
  field declarations carry an interned text
  (`StructuralTypeDeclaration::identity`), and `StructuralLeafCopy` names a
  path segment by that interned index. The reader takes the texts from the
  typed trees' own renderers (`normalized_nominal_type_identity`,
  `DataField::member_identity`), lowering copies them into the module, and
  nothing in this crate or the checker compares one.
- **Names** are slots only when the path has one member and a valid symbol
  equal to a formal's or local's symbol. A name without a symbol is refused.
- **`result`** in a contract is the result pseudo-value only through the name
  path's `reserved_result_of`, the contract owner that stage 02 records where
  it decides the name is the reserved result (`symbols.rs`,
  `assign_contract_call_symbols`). The owner must be the machine's one state,
  the clause an `ensures`, and the machine scalar. A name spelled `result`
  with no recorded owner is refused as a spelling. The pseudo-value is the
  value right after the scalar formals, with `ValueOrigin::MachineResult`, so
  the module's `TerminalMachineResult::Scalar`, its `ensures` propositions
  and the value table name one identity.
- **Formals** travel in Terminal Psi's two lanes. The `k`-th relevant scalar
  formal is value `k + 1`, skipping record and erased formals, and that is
  how a clause names it; a record formal is a root place and has no value
  identity. An erased scalar formal is a value after the result pseudo-value
  and travels in neither lane.
- **Callees** are `MachineId`s reached from a `SymbolKind::Machine` symbol.
  `read/bodies/machine/machine.rs` `reserve_row` gives each one a row in every machine table
  at once, and only the row's owner answers for it: `machine_symbol`,
  `machine_signature` and `machine_names` refuse an identity that holds no
  row, such as a diagnostic identity from `next_identity` or a row
  `abandon_row` removed. Readers call those accessors rather than refusing a
  missing row with a message of their own. When a selection requires a typed
  machine declaration, `required_machine` looks up its exact symbol.
  In `read/storage/places.rs`, `push_record_row` gives each storage type and its
  source the same record ID. The reader retrieves them with `record_type`
  and `record_source`. The signature reader retrieves bodies through
  `read/typing/signature/signature.rs` `Converter::body`.
- No table here is keyed by text; text appears only in `Refusal::detail`.

## Evaluation order and control

From [the evaluation schedule](../../../../../../../wiki/spec/language/expressions.md#evaluation-schedule):
strict binary operands left then right, call arguments left to right, each
operation emitted after its operands, so block order is evaluation order.
`a > b` lowers to `IntegerLessThan(b, a)` over already evaluated operands;
`a != b` is `BooleanNot(IntegerEqual(a, b))`.

`left && right` ends the current block in a `Conditional` on the left value.
The true edge enters a block that evaluates `right` and jumps to a join with
it; the false edge goes straight to the join carrying the left value, which
is the result there. The join's one Boolean block parameter is the result.
`||` swaps the two edges.

A crash is a `Crash` terminator with its cause and its site guard: the exact
incoming conjunction of branch decisions on the path to it, each the branch
value equal to the Boolean its edge took ([crash](../../../../../../../wiki/spec/terminal-psi/calls_and_outcomes.md#crash):
"The guard retains the exact incoming conjunction"). Canonical consequences
used as route witnesses are proof information and are not added here. A call
of a machine with no normal completion is an `InvokeNoNormal` terminator whose
crash continuations are the callee's published routes with each formal
replaced by the actual at its position, a structural formal by the place and
static path its actual stands for (`contract_forms::substituted_routes`);
nothing is dropped or simplified, and a route over an actual with no static
path is refused.
A loop header and a record cast restate their requirements through the same
binding (`contract_forms::substitute_formals`); they also keep the byte
predicates and float meaning sources the lowered value table traces, because
each arriving edge still proves the restated clause. Both edges go to `Destination::NoNormal`. A call of a machine that may return
and also publishes crash routes stays a `Call` or `CallUnit` operation and
carries the same substituted routes as its crash continuations: the block
goes on after it, so the crash site is the operation
(`CrashSite::Operation`), not the block. Their dispositions are empty: the
subset mints no conserved obligation, and if one existed the edge is refused
rather than given a guessed fate (a crash abandons; `Fate::Abandoned`).

What a machine publishes ([guarded crashes](../../../../../../../wiki/spec/language/effects.md#guarded-crashes)):
an authored `crashes` clause is its ceiling; a public body with none publishes
no route; a private body with none publishes each cause its body may reach,
from a `crash` statement or a callee's route, as the alternative `Truth`.
`Truth` is the widest route of that cause, so inference never hides a crash a
caller must cover; a narrower guard needs proof.

An authored `crashes none` is not an omitted clause. It leaves no contract
row, so the reader takes it from `Machine::declares_no_crash_route`, the fact
stage 01 records where it parses the clause and stages 02 and 03 copy. Such a
machine publishes no route and nothing is inferred for it, whether or not its
body can reach a crash by structure. effects.md says an explicit empty value
"promises the empty value and rejects any body or selection that violates
it": each crash site the body reaches owes coverage by no route, which
[terminal-psi-to-terminal-psi](../../03_check/06_lowered-program-to-checked-program/README.md) proves only where the
site is unreachable (`requires d != 0` against a `d == 0` guard) and rejects
everywhere else.

Stage 01 desugars `transition subject { arms }` into a `DispatchSubject`
local, evaluated once, followed by one `Transition` statement per arm
(`01_tokens-to-syntax-trees/src/transitions/guards.rs`,
`parse_transition_block_handles`). Each guarded arm ends the current block in
a `Conditional`: true enters the arm, which completes the machine; false
continues with the next statement. An unguarded arm completes the machine and
must be last. An arm's target is a value, a terminal call (a call whose
result completes the machine, [state contracts](../../../../../../../wiki/spec/language/state_contracts.md#terminal-calls-in-transition-arms):
lowered as a call followed by a return) or Unit.

Stage 01 writes dispatch over a sum the same way: a local holds the
subject, and each transition retains its tag and projected field comparisons.
The reader keeps repeated alternatives for one case in authored order. A
field-value comparison uses its ordinary selected equality declaration; the
source-selection question remains attached when stage 02 creates the comparison.
The selected field's type comes from its exact retained declaration and data
application, including through the saved subject.

Both `transition` and value-position `match` use one decision lowerer. It emits
one `StructuralCase` with an edge for each declared tag, then tests only that
tag's field comparisons in source order. A failed comparison reaches the next
alternative for that case, or the one shared wildcard block. Untested tags
also reach that block. A tested field does not cover the complete case: a
case without an unconditional alternative or a wildcard is refused as
`Unestablished`, rather than gaining an implicit trap or fallthrough
([patterns](../../../../../../../wiki/spec/language/patterns.md)).

An earlier unconditional case alternative or wildcard shadows later matching
alternatives. The reader still checks those alternatives for well-formedness,
and source advisories identify the earlier and later patterns
([state contracts](../../../../../../../wiki/spec/language/state_contracts.md#unreachable-branches)).
A redundant wildcard with no incoming path is also advisory.

Scalar payload fields arrive as parameters on the tag edge. They can serve
reads only until a write or exclusive loan touches their storage. Guard paths
and normal value arrivals merge those invalidations, so a shared fallback or
later expression reloads changed payloads. Logical call-write rows use the
retained storage address when available; a conservative alias bound does not
turn an exact payload write into a whole-sum replacement. A deliberately
widened write keeps that conservative bound. The checker separately requires
the active case at every payload access.

Value-position `match` is the same terminator on the place the subject
names, with no copy: each arm evaluates its value in its own block and jumps
to a join whose one parameter is the result. An arm is an expression, so it
rebinds no slot and stores nothing, and the result is the only thing that
differs across the arrivals.

Scalar locals are SSA values: a binding or assignment names the value the
slot holds from then on. Every transition arm completes the machine, so the
only joins are the short-circuit joins and the join of a `match`. A machine with no record has no structural
place, and its place, root and write tables are empty because the form
implies none.

## Call cycles as loops

[components/components.rs](src/components/components.rs) finds the call components of the bodies
read: the strongly connected sets of the call graph. Nesting plays no part
([control flow](../../../../../../../wiki/spec/terminal-psi/control_flow.md):
"Source nesting does not bound the component or justify any edge."). Each
machine still has its own callable entry. A machine that implements the loop
holds its whole component in its own graph
(control flow: "Constant-stack terminal cycles may become block backedges"):

- **The entry** holds the machine's formals as machine parameters and jumps
  to the machine's own head with them.
- **One head block per member**, whose scalar and structural block parameters
  carry that member's formals with their declared access. Its body is lowered once with its
  slots bound to those parameters, so nothing in a loop names a machine
  formal.
- **A terminal call of a member** captures its scalar and structural arguments
  through ordinary call evaluation, then jumps to that member's head. Staged
  homes retire after capture, and borrowed descriptors retain their backing.
  It is no call operation and gets no
  invocation row: the lowered form has no call there.

Each member has its own entry and its own graph. When two entries produce
identical checking tables for places or scalar values, the compiler stores
one copy of that table. Updating one entry leaves the other entry's rows intact.

For a ranked group returning an owned record, a single member called from
outside the group can hold the loop. Another entry can execute its own body
and call toward that member when the calls form a finite chain. Lowering
checks each internal call's actual rank against the immutable integer its
caller received at entry. If they differ, that caller keeps its full loop
and the checker judges the transfer under the caller's own contract. An
outer entry can reach a helper with a narrower range than that helper admits.

**`requires` at a head.** A member's `requires` clauses, each formal
replaced by the head's parameter, are the head's one row in the module's
`scalar_block_invariants`, a canonical conjunction when there are several
(control flow: "A scalar block invariant is a semantic row identifying a
machine, destination block, scalar predicate, and one obligation for every
actual incoming edge."). Every edge into the head mints one
`ArrivalInvariant` obligation at that edge and one arrival in the row: the
entry's jump, and each jump back. That is
[state contracts](../../../../../../../wiki/spec/language/state_contracts.md#bindings-and-arrivals)
on the lowered form: "Machine `requires` applies at every invocation,
including terminal and recursive calls." A member with no `requires` has no
row and its head owes nothing. The predicate is the authored one; nothing
here infers a loop invariant.

The entry is never a head (control flow: "The machine entry cannot carry a
row: invocation supplies the machine's declared preconditions rather than an
explicit control-flow edge"), so a machine's own `requires` reach its loop
only by being proved on the entry's jump.

**Outcomes.** Whether a machine completes normally and which causes it may
crash with is the least fixed point over the call graph
([body/outcome.rs](src/body/outcome.rs)): every machine starts as never completing,
and the bodies are walked until nothing changes. A machine whose every path
calls it again never completes, and a call of it is an `InvokeNoNormal`
terminator (control flow: "An infinite path has no normal return").

**Calls that do not return.** One fact decides whether a call has a
continuation: a machine's derived outcome, or a boundary requirement's
declared completion, which the typed trees own
(`boundary_completions::boundary_requirement_completion`) and the reader
records beside the requirement's signature (`Signatures::completions`). The
canonical process-exit requirement is the one requirement that completes
externally ([process exit](../../../../../../../wiki/spec/language/process_exit.md):
"It produces no normal result or continuation and permits no source crash").
It is the leaf of the same fixed point: a machine whose every path ends in an
exit never completes, and its callers end in `InvokeNoNormal`.

Lowering has one path for a call with no continuation
(`lower/calls.rs`, `invoke_no_normal`), as it has one for a call that
returns: arguments left to right, the invocation row and its
`CallRequirement` obligations at the point before, then the terminator, an
`InvokeNoNormal` for a machine and an `ExternalCompletion` naming the
requirement and its completion kind for a boundary
([calls and outcomes](../../../../../../../wiki/spec/terminal-psi/calls_and_outcomes.md#external-process-exit):
"a terminal transfer retaining the exact requirement and ordered arguments,
with no normal successor, return postconditions, or implicit cleanup"). Its
edge goes to `Destination::NoNormal`. Nothing of the machine runs after it,
so no home is retired and no cleanup is emitted there. A loan the call
carries is formed at the point before it like any call's and is handed to
the transfer: the edge's one kind of disposition is `Fate::Consumed` for each
such loan ([state contracts](../../../../../../../wiki/spec/language/state_contracts.md#terminal-calls-in-transition-arms):
"A caller-local loan carried into a terminal machine call closes at the last
use of that loan and of every loan derived from it, even when that use is
inside the callee's terminal chain"). An external completion whose
declaration states a crash route is refused (`call external completion that
declares a crash route`). A call with no continuation anywhere but terminal
position, and any statement after one, is refused, not dropped.

## Rankings

The reader keeps the body's private measure in `Signature.ranking`, separate
from its published termination promise. [read/clauses/rankings.rs](src/read/clauses/rankings.rs)
checks the selected view and its subject using ordinary expression and
collection formation. A measure is evaluated even in an acyclic body: an
expression such as `n - 1` still owes its arithmetic safety proof.

[lower/ranking.rs](src/lower/ranking.rs) observes each member's measure in
its own head bindings and again on the exact scalar and structural arguments
of a terminal transfer. Length measurements retain the actual descriptor path.
Each reconstructed cyclic component receives one rank tuple per block, a
successor tuple for every internal edge, one `WellFoundedness` obligation,
and one `RankComparison` per edge. Body edges preserve their member's rank;
transfers record the target measure and claim strict descent when it changes.

Lowering proves none of these claims. The
[checker](../../03_check/06_lowered-program-to-checked-program/README.md#rankings) verifies the
actual graph, substitutions and comparisons. A promise that reaches an unranked
cycle is refused. An acyclic witness emits its formation obligations without
empty cycle metadata; its private measure does not become a caller guarantee.

## Places, roots and the write log

A record value is storage, so lowering a record fills the `places` and
`roots` tables and lowering's own write log in step with the Terminal Psi
operations that create the storage ([lower/places.rs](src/lower/places.rs)).

**Roots.** One Terminal `PlaceId`, one `PlaceRow { origin: Root }` and one
`roots` entry for each record formal (`StructuralPlaceKind::Parameter`), each
operation that produces a record (`OperationResult`: a literal, a whole copy,
a call with a record result) and a record machine's result place (`Result`).
An affine named local reserves its own home and receives its initializer
through a checked whole store; a continuation retires the consumed initializer.
Copy locals may retain their initializer's unrestricted root. A local declared
without an initializer has the home its zero-establishing operation produces. `PlaceId`s are dense per
machine, like every identity here.

**Projections.** `record.first` is the row `(record, Segment::Field(first))`, found by binary
search of the parent's sorted `children` and pushed only when absent, so a
path is one `ExactPlaceId` however often it is used.

`Segment::Extent` names a byte view's current length metadata, interned the
same way. A selected `CollectionMeasure::Length` evaluates its actual base
and emits `ByteSequenceLength` on that descriptor and path. Input
requirements name its `ViewExtent`; the checker binds that to the formal's
value at entry, and follows descriptor stores and mutable calls before
equating any new measurement with it. Saved scalar values keep their
original meaning. Whole descriptor reads and copies name the same entry
metadata through the ordinary leaf mechanism; only formal roots get entry
values. See [byte observations](../../../../../../../wiki/spec/terminal-psi/byte_views.md#values-and-observations).
Measuring fixed arrays, lowering ranges and indexes, and call requirements
that need the length substituted each still need their own operations.
Loops over source storage are still refused; the storage checker's backedge
test exercises its control-flow walk without claiming such loops are accepted.

**Writes.** Each row says what one operation stored and where, at
`ProgramPoint::AfterOperation` of that operation. Lowering never asks what a
place holds: answering that needs the graph, and the checker is the one that
walks it. The log is lowering scratch (`Lowering::writes`, rows of
`lower::places::WriteRow`): join reads and the naming of call-overwritten
contents read it while the machine is lowered, and it is dropped with the
machine. It is not part of `MachineTables`; the checker derives its own log
from the operations.

| Operation | What is logged |
| --- | --- |
| `EstablishRecord` | `Content::Value(operand)` for a scalar, `Content::Overwritten` for a supplied record, or `Content::Vacated` for a field left uninitialized by mutable omission |
| `EstablishScalarCase`, `EstablishStructuralCase` | one `Content::Overwritten` on the root, then each scalar payload field `Content::Value(operand)` and each data payload field one `Content::Overwritten`, on the place `Case` then `Field`. An omitted payload with no zero value gets `Content::Vacated` |
| `StructuralScalarFieldStore`, `WriteOnlyPrimitiveStore` | `Content::Value(stored)` on exactly the leaf it names |
| `StoreStructuralField` (a record into a field) | one `Content::Overwritten` on that field's place |
| `StructuralLeafCopy` | one `Content::Overwritten` on its fresh root |
| a call with a record result | one `Content::Overwritten` on the root: the callee's values have no identity here |
| `EstablishZeroedStructural`, `EstablishPrimitiveLocal` of a local with no initializer | nothing |

No row says which case a root was established as: `Content` has no such
form. The root's row says it has new contents, and the checker reads the
case from the establishing operation at that row.

`Content` has no variant for "what that other place held". So a whole copy,
a record operand and a record stored into a field log only that the
destination has new contents; the operation at the row's point names the
source, and the checker resolves each leaf through it with the same walk it
uses for a read. A sibling of a stored leaf gets no row and keeps its
contents, and no row is ever edited, so what was known about an old value
stays known.

What a formal holds at entry is not a write. It is one value per scalar leaf
with `ValueOrigin::EntryContent { place }`, minted the first time an
operation names the leaf or a place above it and shared by every later use.
No value is invented.

**Stores.** `record.first.second = next_value` evaluates `next_value` and emits one
`StructuralScalarFieldStore` whose path is the carrier `first` and whose field is
the leaf `second`; a plain field has no declared range, so `range_obligation` is
`None`. `segment.from = point` constructs the value first (a literal is its own root, a
local is copied whole) and replaces the field with one
`StoreStructuralField`, never with member stores
([structural access](../../../../../../../wiki/spec/terminal-psi/structural_access.md#store-vocabulary):
"A whole record assignment constructs its operands before replacing the
destination through the ordinary structural replacement operation ... Root,
field, and indexed destinations do not change construction semantics or
decompose the assignment into member stores"). Whole assignment to a local,
`record = Record { ... }`, constructs the value and then the local names that root,
the same rebinding a scalar assignment does. Stores go straight into the
root a local names ("A whole, unqualified, claim-free owned record home
(entry, block parameter, or completed establishment/call result) supplies
write authority directly").

**Locals with no initializer.** `mutable record: Record;` emits
`EstablishZeroedStructural` and `mutable count: u32;` a zero constant and
`EstablishPrimitiveLocal`, which the interpreter runs.

A data local is zero-established. Its declaration logs one row for the
root's new contents and, on each scalar leaf of the zero value, a constant
zero of the leaf's type, emitted just before the establishment. The zero
value of a sum is its first declared case with a zeroed payload
([data and literals](../../../../../../../wiki/spec/language/data_and_literals.md):
"The ordinary zero representation of a sum selects the first declared case
and a recursively zeroed payload."), so only that case's payload leaves get a
row. The constants give each leaf's content a value identity inside the
module, as a scalar home's constant does. The establishment owes the
`requires` clauses of the type and of every data-typed place of the zero
value, and the checker decides from them whether the storage is an
established value or the type is gated
([terminal-psi-to-terminal-psi](../../03_check/06_lowered-program-to-checked-program/README.md#zero-establishment)).

A scalar local is zero-constructed by the same rule
(`local-without-initializer`): `mutable count: u32; consume(count)` reads zero.
Lowering logs `Content::Value(zero)` on the scalar
home at its `EstablishPrimitiveLocal`, naming the zero constant emitted just
before it
([dependent values](../../../../../../../wiki/spec/language/dependent_values.md#default-domains-and-zero-initialization):
"If zero satisfies the default domain, the value is zero-constructible.
Otherwise the type is gated: construction or checked qualification must
establish the domain before observation."). Every scalar type the reader
accepts (`i8`..`u64`, `bool`) admits zero, a scalar type under a declared
domain is refused, and a policy-qualified local without an initializer is
refused, so a scalar home owes no domain
clause and no gated scalar occurs in this subset. The sentence "An
unestablished local cannot be read"
([structural access](../../../../../../../wiki/spec/terminal-psi/structural_access.md))
governs declared shared view locals, which this route does not serve. Such a
scalar local is a storage home, written by `WriteOnlyPrimitiveStore` and read
by `PrimitiveScalarRead`; every other scalar local stays an SSA value.

<a id="data-requires"></a>
**Data `requires`.** A declaration's `requires` is the type's default domain
([dependent values](../../../../../../../wiki/spec/language/dependent_values.md#default-domains-and-zero-initialization):
"A data declaration's field qualifications and `requires` clauses define its
default domain"). The reader reads each clause with the clause reader the
machine contracts use (`read/clauses/contracts/contracts.rs`, whose terms `clause_term` reads), with `self`, its fields named
bare, and member paths beneath them in scope, and with two forms a machine
contract does not have: `self in S::C` and `||`. A clause is kept in
`RecordType::requires` in the form Terminal Psi gives a clause over storage:
a field is a field term over one root that stands for `self` and the dense
field and case identities down to the field, and a case test is a
case-membership proposition on such a path. Nothing proves or knows a clause
in that form. Each type's declaration in the module states its clauses
(`StructuralTypeDeclaration::requires`), so they are encoded with the module
and part of its identity; the published module proves those clauses outside
the module text, and its declarations state none. The checker reads them
from the unsealed module's declarations.

**Domain predicates.** A named domain's `requires`
([domains](../../../../../../../wiki/spec/language/domains.md#declaration-and-membership))
is not a kind of fact of its own. `read/clauses/predicates.rs` states each clause as
the contract the place declared in the domain already has, with the domain's
`self` standing for that place:

| Where `T in D` is written | What the predicates of `D` become |
| --- | --- |
| a formal | entry `requires` clauses of the callable, so a caller owes them as a `CallRequirement` and the body is given them |
| a result | `ensures` clauses of the callable |
| a field of a data type | `requires` clauses of that data type over `self.field`, owed by its constructions, stores and zero establishment and kept by its invariant windows |
| the result of `value as +D` | the invariant of the block the cast continues in (`ExpressionKind::Establish`, `lower/control/control.rs` `prove_membership`): the jump into it owes the clauses as an `ArrivalInvariant` at the cast, and the block's one parameter is the result |

On a data carrier the clauses name fields beneath `self`, so a field
`player: Player in Alive` of `domain Player::Alive requires self.health > 0`
owes `self.player.health > 0` at that field. When a mutable literal omits
`player`, lowering attaches `Alive` to the zeroed field's storage. The
checker follows the predicate into the owner until a write establishes it.
A literal fixed array with a qualified element type owes its element
predicate at each index.

Lowering mints one `DataDomain` obligation per owed clause, at the point
before the operation that owes it
([data and literals](../../../../../../../wiki/spec/language/data_and_literals.md):
"Construction and every restoring write prove the owning default-domain
clauses."):

| Operation | Clauses owed, in the order `DataDomain::clause` numbers them |
| --- | --- |
| `EstablishRecord`, `EstablishScalarCase`, `EstablishStructuralCase` | the constructed type's |
| `EstablishZeroedStructural` | the type's and its declared domain predicates, then those of its fields, active case payload or fixed-array elements, parent first |
| `StructuralScalarFieldStore`, `StoreStructuralField` | those of the type that declares the written field, then of each type that contains it, outward to the root |

An ordinary whole-field store consumes a record established at its constructor.
When a mutable destination receives a literal with `..`, lowering identifies
the constructor, the direct assignment that installs it, and any structural
defaults the compiler supplied for omitted fields. The checker follows each
unfinished predicate and each absent field to its destination. A nested literal
written by the programmer still owes immediate establishment.

**The Terminal Psi forms.** Operands of a literal are evaluated in authored
order and the one `EstablishRecord` follows them with its roster in
declaration order. A scalar field read is `ScalarStructuralField` (integers)
or `BooleanStructuralField` (`bool`), naming the whole root, the carrier path
by `StructuralFieldId` and the final field; neither holds text. A record used
as a value is a root nothing else names: a literal or call is its own root, a
local, formal or member path is copied whole by `StructuralLeafCopy`. A call
takes each record argument whole and owned
(`CallStructuralScalar`, `CallStructuralWithScalarArguments`, `CallUnit`) and
is followed by a `Jump` into a continuation block whose `cleanup_actions`
retire the consumed homes. A record result returns through
`ReturnStructural`.

**Cases.** A case literal evaluates its payload operands in authored order
and then establishes once: `EstablishScalarCase` with no field for a case
without payload, `EstablishStructuralCase` with the payload roster in
declaration order otherwise. `s in S::C` is one `StructuralCaseMembership` on the sum in place. A
scalar payload member outside a dispatch on its place is a
`ScalarStructuralField` whose carrier ends in the one `Case` step.

**Module declarations.** A module that names a record declares, once for the
module, what the codec and the interpreter require: `structural_types` (one
`Record` per record type, `copyable`, `Packed`, each field `Scalar` or
`Structural`; one `Sum` per sum type with its cases and their payload
fields), `identities` (the interned type, field and case texts), and
`native_layouts` (one natural row per record and none per sum, with no
policy, no realization and absent nominal identities). Each scalar type some local is homed in is
declared after the records as a `PrimitiveScalar` type, with the identity the
typed trees render for it. A scalar module with no such local declares none
of them.

The record flags (`copyable`, `no_code_affine_cleanup`, `descriptor_cleanup`,
no linear claim) retain authored copy permission and the admitted plain
storage's no-code disposal authority. Copyable fields never promote an affine
declaration to `[copy]`. This route leaves `inline_carrier` `None` on each
scalar field; the interpreter runs the module without it.

## Obligations

| Kind | Where | Created at |
| --- | --- | --- |
| `OperationSafety` | each `Exact` add, subtract, multiply, divide, remainder, shift, each Wrapping or Saturating divide and remainder (every primitive whose `integer_policy_bridge` has formation conditions), and each cast that is not a widening | the point before the operation |
| `CallRequirement` | one per callee `requires` clause per call, clause = position in the callee's canonical `requires` | the point before the call |
| `PublishedGuarantee` | one per `ensures` clause, the identity `ContractClause` carries | the entry block |
| `NormalGuarantee` | one per `ensures` clause per normal exit edge, naming its `PublishedGuarantee` | that edge |
| `ArrivalInvariant` | one per edge into a block with parameters: a short-circuit join, whose predicate the checker infers, or a loop head, whose predicate is its member's `requires` | that edge |
| `WellFoundedness` | one per ranked cycle ([Rankings](#rankings)) | the entry of the cycle's first block |
| `RankComparison` | one per edge inside a ranked cycle | that edge |
| `CrashCoverage` | one per crash site and cause. `CrashSite::Block`: a `Crash` terminator (its one cause), or an `InvokeNoNormal` terminator (each cause among its continuations). `CrashSite::Operation`: a `Call` or `CallUnit` whose callee may return and publishes crash routes (each cause among its continuations) | the point before the terminator or the call |

## Source correspondence

`MachineSources` holds one `SourceOrigin` per block, operation, edge and
obligation, indexed by the same identity and minted in lockstep with it.
An origin is the authored span, or `Unpositioned` with the reason
(`MachineEntry`, `ShortCircuitRight`, `ShortCircuitJoin`,
`DispatchContinuation`, `ImplicitReturn`, `ArgumentRetirement`, or
`SpanAbsent` when the typed tree's span is empty). It never borrows a neighbour's position.
`LoweredSourceCustody` was not used: it records call occurrences only and
depended on a removed representation.

`Elaboration::names` ([names.rs](../../../representations/lowered-program/names.rs)) is what diagnostics call
those constructs, because the lowered form carries identities and spans but
no binder names. The reader records, per machine, its name (a template's for
a generated specialization) and its state's, its formals' names, the
authored text of each `requires` clause (in canonical position) and
`ensures` clause with each formal left open, the binder each value
expression's nodes land in (a local's name, or the return value) keyed by
their spans, each call's argument text keyed by the call's span, and each
exit's statement position keyed by its span (with the position of a unit
body's fall-off exit). All of
it comes from the typed trees' `Identifier`s and
`ExpressionTable::display_name`, never from source text, and nothing in
lowering or the checker decides anything from it. `lower_bodies` leaves it
empty.

## What is reused from other crates

Pure helpers only: `numerics::integer_policy::integer_policy_bridge` (which
operations are partial), the Terminal Psi data types,
`terminal_codec::canonical_proposition_order_key` and
`canonical_scalar_term_order_key` (Terminal Psi's canonical order). This
crate uses no code from Psi 06.

## Findings

Each is a gap between this route and the contract it builds against; none was
worked around by adding to `terminal-check-tables`.

1. **Inferred routes are `Truth` per cause.** A narrower guard would be over
   body values, not formals, and stating it over formals is proof work.
2. **One `ensures` identity per clause, one obligation per exit.**
   `MachineContract::ensures` holds a `ContractClause` with one `ObligationId`
   per clause (`terminal-psi/src/proof.rs`), while control flow requires every
   normal return to establish each guarantee. Lowering mints one
   `PublishedGuarantee` per clause, which the `ContractClause` carries, and one
   `NormalGuarantee` per (normal return edge, clause), which names it through
   its `published` field. The published clause holds when every return
   edge's guarantee holds.
3. **Published crash routes live on the machine contract.** Terminal Psi
   keeps contract propositions inline in `MachineContract`, and its only
   `PropositionId` table (`proposition_declarations`) is named propositions
   with a `String` name. Published crash routes live in
   `MachineContract::crash_routes` only.
4. **`requires` is a canonical set in Terminal Psi.** The codec requires
   `MachineContract::requires` to strictly increase in canonical byte order,
   so clauses are sorted and a duplicate clause is refused. Clause positions
   in `CallRequirement` are canonical positions, not authored ones.
5. **The machine declaration is left `None`.** `CheckedMachineDeclaration`
   holds identity-table text; producing it is identity work this route does
   not do. The codec and the interpreter accept the module without it.
6. **A value arm's test is stored twice.** For `true -> X` on a captured
   subject, stage 03 keeps a `When(subject == true)` guard and, as a separate
   expression copy, a non-structural pattern whose `guard` and `condition` are
   one handle. The reader evaluates the guard once and refuses the arm unless
   the copy reads to the same computation (`same_computation`, over slots,
   literal values, operators and callee identities).
7. **Calls name the callee's entry state.** `target_symbol` and transition
   paths hold the `State` symbol; the machine is that symbol's parent, and the
   reader checks that the machine's one state is exactly that symbol. Every
   authored call also carries an authored selection occurrence and a static
   application whose registered operation is that state; both are accepted
   only when they resolve to exactly the callee and apply nothing.
8. **Stage 04 leaves some literals unlanded.** An integer literal with no
   landing takes the type its context expects (initializer, assignment,
   argument, return, arm result, or the other operand), per
    [literals and expected types](../../../../../../../wiki/spec/language/domains.md#literals-and-expected-types);
    with no expected type it is refused.
9. **Every machine carries a reach row.** A machine with no reach holds
    `ServiceReachRowTable::EMPTY_ROW`, not `NULL`, and the row alone does not
    say whether the header wrote `reaches none`: that is read from
    `authored_service_reach_rows` ([Service reach](#service-reach)).
10. **A field read is `ScalarStructuralField`, not `PrimitiveScalarRead`.**
    The lane plan's table names `PrimitiveScalarRead`; the specification
    gives a static field path the other form
    ([structural access](../../../../../../../wiki/spec/terminal-psi/structural_access.md#store-vocabulary):
    "A carrier with neither a runtime element nor a reference crossing keeps
    the canonical `ScalarStructuralField` or `BooleanStructuralField` read.").
    It is also the form with no text in it: its path is `CanonicalStructuralPathSegment::Field(StructuralFieldId)`.
11. **`StructuralLeafCopy` of a member path needs the interned text index.**
    Its path is `StructuralPathSegment::Field(TerminalIdentityIndex)`.
    Lowering fills it from the field's own declaration row and compares
    nothing. The checker needs the copy's source place, which no table row
    can hold, and gets it by asking the lowered form to resolve the path
    (`terminal_semantics::runtime_structural_field`); it compares no
    identity itself.
12. **The decoder requires a native layout row per record.** A module with a
    record type and an empty `native_layouts` encodes and then fails to load
    ("native layout catalog differs from the complete ordered record
    inventory"). Lowering adds the natural row. Its nominal native identities
    are absent: producing them is the native layout review's identity work,
    which this route does not do.
13. **The write log cannot say "copied from that place".** `Content` holds a
    value, a reference, unknown contents or a hole, and `WriteRow` has no
    source column. A whole copy therefore logs `Overwritten` and the checker
    reads the source from the operation. A `Content` variant naming the
    source `ExactPlaceId` would let the log stand alone; this lane adds no
    such variant and reports the gap instead.
14. **A return does not write the result place.** A record machine's result
    place is a root with no log entry. The slice that states `result.field`
    clauses logs the returned leaves on the return edge.
15. **A record constant uses the record literal reader.** The selected
    declaration supplies the record and its fields.
16. **A transition's payload bindings are block parameters, not reads.** The
    lane plan's table gives "payload reads on the selected edge". The
    specification gives a root sum's payload the other form
    ([control flow](../../../../../../../wiki/spec/terminal-psi/control_flow.md):
    "Selected payload fields become scalar parameters on that case's edge
    before cleanup."; structural access: "producers read a root sum's
    payload as parameters of its dispatch block").
17. **Value `match` uses the dispatch terminator.** This route emits one
    `StructuralCase`, as the lane plan asks ("The same terminator; arms join
    with the result as a block parameter"), not a chain of
    `StructuralCaseMembership` tests and conditionals with payload reads
    whose carrier ends in the case. Both forms run in the interpreter.
18. **Where coverage is rejected today.** A `transition` over a sum that
    misses a case never reaches this crate: stage 03 rejects it
    (`equality_and_exhaustiveness.rs`, "match over `S` does not cover").
    This route itself decides a `match` that misses a case, a pattern that
    names fewer than all payload fields, and a partial record pattern; the
    later validation pass that also rejected them has been removed.
19. **A directly authored payload member carries its field symbol.** `s.at`
    and `s.at = x` on a sum used to reach the typed trees as a member with a
    name and an invalid `member_symbol`, and so did a field of a data payload
    binding, `inner.x`. Stage 03 now records the payload field's symbol (a
    `SymbolKind::Field` under the case's `SymbolKind::Variant`) where it
    completes a member against its receiver's declared type, when no common
    field and exactly one case declares that spelling, and types a field of
    a payload binding through the binding's own field symbol. So this route
    reads `s.at` as the payload member it is, and the lowered form's payload
    access judgment decides whether the sum holds that case there. A spelling
    two cases share still arrives without a symbol and is refused as one;
    the member's `case_variant` stays unset and is not needed.
20. **A record pattern carries its field roster as symbols.**
    `let { x, y as _ } = p;` reaches the typed trees as a marker local
    followed by one ordinary field-read local per bound field. The marker
    carries a roster (`TableLocalData::pattern_fields`, one row per named
    field, bound or waived) that typed preparation resolves against the subject's declared
    record (`pattern_subject`), and this reader decides coverage from those
    symbols.
    [Patterns](../../../../../../../wiki/spec/language/patterns.md#irrefutable-data-bindings)
    requires the pattern to name every field, so a roster that omits one is
    refused.
21. **A crash inside a case arm has no exact site guard.** The guard is the
    conjunction of the branch decisions before the crash, each a value equal
    to a Boolean. Which case a dispatch selected is not a value, so the arm
    is refused instead of given a wider guard.
22. **Mixed data is refused.** A case literal of a type with common fields
    beside its cases names none of them (`Token::Mark { kind: 2 }`), so what
    they hold after construction is a rule no slice of this lane lowers yet.
23. **`ValueType::Record` and `RecordType` name records and sums.** A sum is
    the same row with `cases` instead of `fields`; the names were kept so
    the slices before this one read unchanged.
24. **Terminal Psi carries no data `requires`.** For
    `data R requires low <= high`, the published module holds the
    construction and the store with `range_obligation: None` and no clause
    anywhere: it proves the domain outside the module text. The checker
    reads the clauses from the unsealed module's type declarations, which
    state them before publication.
25. **No field in this subset has a `range_obligation`.** The slot is set
    for a field of bounded or refined type (`StructuralFieldType::BoundedInteger`,
    `RefinedScalar`), which a constrained field type or a named domain
    produces. A plain integer field under a data `requires`, one-sided or
    two-sided, lowers with `range_obligation: None`, so this slice mints no `OperationSafety` for a field.
26. **Invariant windows mint nothing new here.**
    [Dependent values](../../../../../../../wiki/spec/language/dependent_values.md#invariant-windows):
    "A write known to preserve the default domain keeps it established.
    Otherwise the write opens a window on the place ... The domain must be
    proved again at the next consumption point". The store's or zero
    establishment's own `DataDomain` row is the window's identity, and
    discharge finds the consumption points from the lowered form
    ([terminal-psi-to-terminal-psi](../../03_check/06_lowered-program-to-checked-program/README.md#invariant-windows)).
    `ObligationKind::DomainDebt` is not minted: it names a
    `DomainSemanticId`, which a data `requires` clause does not have, and a
    conserved row would need a disposition on every edge, which
    `no_successor_dispositions` refuses today.
27. **An entry `requires` or crash guard may project a record formal;
    nothing may project `result` yet.** `requires p.first == 7` and
    `crashes Trap p.first == 0` are read as field terms rooted at the
    formal's place (the `k`-th record formal is place `k + 1`), the form the
    module's contract carries; the checker states them over the formal's
    entry content inside the machine and over the actual's leaf at each
    call. `ensures result.x <= 9`, `ensures result in S::C` and a formal's
    field in an `ensures` are still refused as `contract clause that
    projects a formal or result`: they need the returned leaves logged on
    the return edge (finding 14) and a result leaf stated as a value in the
    caller, which this slice does not do.
29. **A machine generated for a static application keeps its declaration's
    identities.** Stage 04 generates one machine per application of a
    generic machine; its retained application records the template, the
    bound arguments and which entry state corresponds to which. The call's
    authored selection and binding still name the declaration, and the
    generated machine's `ensures` clause still ties `result` to the
    declaration, because copied clauses keep their declaration as owner. The
    reader accepts each where the symbol is the declaration retained by the
    callee's application, and refuses a missing or ambiguous entry
    correspondence and any other mismatch. Where a symbol came from does not
    count as a second record of the application. Nothing is matched by name.
30. **A trait requirement is a bare signature.** The typed trees hold a
    requirement as a `StateSignature`, not as a machine, so the reader has a
    second entry to the one contract reader. An authored `crashes none`
    leaves no contract row on either; stages 01 to 03 record both the `reaches`
    and `crashes` axes on `StateSignature::contract_axes` (and `crashes none`
    on `Machine::declares_no_crash_route`), and the reader takes `crashes none`
    as `DeclaredNone`.
    [Generics](../../../../../../../wiki/spec/language/generics.md#requirements-and-conformance-evidence)
    gives the two spellings different meanings ("omitted `crashes` defers to
    its published routes"; "`crashes none` admitting only crash-free
    members"). Both publish no route in the generic form, so the generic
    check decides nothing about crashes through the call either way. The
    selected member must satisfy an explicit `crashes none` ceiling;
    an omitted ceiling instead uses that member's published routes. A
    requirement description alone does not prove either obligation.
31. **The declared machine's call through a parameter names a child of the
    parameter.** In the generic declaration `Selected::apply(x)` targets a
    state symbol under the parameter's symbol, with no requirement recorded
    on the call. Which requirement it stands for is the typed trees' own
    relation, `TypedTrees::evidence_requirement_declaration` (position among
    the parameter's children against the trait's requirements); the reader
    calls it and compares no name.
32. **Terminal Psi cannot name an unselected requirement.** A call operation
    holds a `MachineId`, and a `TerminalMachine` is blocks. The generic form
    gives the requirement a `MachineId` and a machine with an empty block
    list, which no validator, codec or interpreter may be handed. That keeps
    the caller's obligations on the ordinary call rows; a later lane that
    wants requirements out of `module.machines` needs a callee row for one.

33. **A resolved call is not a permitted call.** The typed trees hold a call
    into a dependency's private machine fully resolved. Resolution grants
    no visibility, so the reader checks that separately: a callee that is not
    public must be declared in the caller's package, by the source file each symbol was
    declared in, with a generated machine placed where its declaration is
    (`visible_to`). Any other call is refused as `call private machine of
    another package`; it cannot produce an accepted closure.
34. **A runtime read of an erased binding is not served.** An erased
    binding has no runtime value. The reader refuses this use as
    `Unsupported`, so no artifact is accepted. Classifying that invalid
    source as a rule violation remains separate from supporting the read.
35. **An erased local supplied as an erased term needs its term identity.**
    Lowering an erased local does not create executable storage for it.
    Forwarding it must retain the proof term; a scalar storage read cannot
    stand in for that correspondence.
36. **A recursive call records its selection as the entry state.** A call of
    another machine carries an authored selection that resolves to the
    symbol the call names. A call of the machine being read names the
    machine and its selection resolves to that machine's one state. The
    reader accepts a selection when both symbols enter the same machine
    (`entered_machine`: a machine, or the one state of one), comparing
    symbols only.
37. **A ranking witness retains its selected meaning.** The reader uses the
    typed subjects and selected view in `RankingExpressionCustody`, never the
    rendered subject text or a familiar view name. Its private expressions
    remain in `Signature.ranking`. Even without a cycle, forming and evaluating
    those expressions must satisfy their ordinary safety obligations.
38. **A final value counts as terminal position.** Stage 01 leaves a body's
    final expression as an expression, and the reader makes it the
    unguarded arm that completes the machine, so `machine f(n: u32) -> u32
    { f(n) }` is a jump back like `transition { _ -> f(n) }`. A Unit
    machine whose last statement calls a named Unit machine ends the same
    way (`complete_with_final_unit_call`): in `machine step(v: u64)
    { countdown(v - 1); }` nothing runs after the call, so it is the arm
    `-> countdown(v - 1)`. A statement after the call, or a discarded
    non-Unit result, leaves it an ordinary call.

Atomic fetch lowering reads the selected atomic member and its operand from
the typed event. A fetch requires exactly one member that agrees with its
read-modify-write ordering.
