# Per-value type packages with some

A `some State` binder in a data declaration lets each value pick its own concrete
type while keeping the relationships between fields that mention `State`. Unlike an
ordinary generic parameter, that choice is not part of the external type, so
values with different witnesses can live in the same array or growable
container.

`some` binds a package witness alongside
[runtime machine values](machine_values.md) — it is not a visibility modifier,
an inference hole, a universal type, or a runtime type object.

## Declaration and construction

```omega
data ReadInto<State> = machine(state: @mutable State, output: @mutable [u8]) -> u64
    ensures result <= output.length
    reaches none;

data Reader<'source, some State> {
    state: @'source mutable State;
    read: ReadInto<State>;
}
```

The external type is `Reader<'source>`: callers pass ordinary type, lifetime, and
const arguments, never `some` arguments. `Reader<File>` does not choose this
declaration's packaged `State`. An ordinary `Reader<State>` without `some` still
produces distinct types for distinct `State` arguments, and type aliases preserve
that distinction without adding another binder. Ordinary lifetime elision
works as usual; packaging never invents a lifetime bound. Multiple `some`
binders select separate witnesses, with any relationships stated and checked in
the declaration. A
[nested data declaration](data_and_literals.md#records-sums-and-nested-declarations)
does not inherit an enclosing `some` binder; pass the witness explicitly to a
parameter the nested type declares.

An ordinary record literal constructs a package:

```omega
let reader: Reader = Reader { state: @mutable file, read: read_file };
```

Construction infers one concrete witness per `some` binder from the field
initializers and checks every related field — including callable contracts and
the data invariant — against that single choice. The compiler rejects
unresolved or conflicting witnesses: a machine taking `Socket` cannot pair with
`@mutable File`. Witnesses exist only as checking evidence, not runtime
source-level type values. A generic helper can use its static type parameter as
a witness, and an
[opened abstract witness](#owned-state-through-uniform-carriers) can construct
another package within its scope.

Every concrete witness must be sized. Each field mentioning `State` must have a
uniform representation that does not depend on the witness: references to sized
referents, callable descriptors over those references,
[uniform carriers](#owned-state-through-uniform-carriers) whose custody index
names the witness, or ordinary compositions of those uniform forms. Inline
owned `State`, witness-sized arrays, witness-dependent field offsets, and unsized
referents are rejected. A stored callable cannot take an unknown-layout `State` by
value. Unrelated concrete owned fields remain ordinary data with their own
cleanup.

## Opening by stable subject

Projecting or decomposing a package opens its witness to a fresh abstract type
bound to that exact subject and storage version. Every dependent projection
within the same stable opening shares that abstract type. The rule depends on
subject identity, not expression spelling — there is no special-cased
`invoke reader.read(reader.state)` idiom.

```omega
machine read_one(reader: @mutable Reader, output: @mutable [u8]) -> u64
ensures result <= output.length
{
    invoke reader.read(reader.state, output)
}
```

Here the callable and state share the same abstract type from one opening. The
call takes an ordinary fresh reborrow of the stored mutable reference rather
than duplicating or consuming it. The callable's full contract governs
preconditions, results, effects, suspension, and custody; opening the package
supplies neither those premises nor private facts about the concrete witness.

Openings are identified by canonical places, storage versions, and captured
index values. Repeated indexing shares an opening only when the checker proves
it refers to the same stable element and index value; the checker must never
equate two `items[index]` expressions across an update to `index`, a collection
relocation, or an overlapping write. Borrow one element into a local to make
the stable subject explicit.

Reassigning the whole package starts a new witness association. Live dependent
projections block invalid replacement under ordinary loan rules; otherwise the
old opening and its facts expire. Updating a field in an open package must
preserve both the existing witness and the invariant. Changing the witness
requires constructing and assigning a complete new package coherently, not
mixing old and new fields inside an invariant window.

Moves transfer the package's witness association and custody. Permitted copies
preserve their shared witness origin, whereas unrelated packages never gain
type equality just because they happen to wrap the same concrete type. Joins
keep correlated fields paired while dropping unproved concrete choices. An
explicit checked type equality can justify transport; matching sizes, erased
addresses, or runtime tags cannot. Declaring a `some` binder adds no runtime
cross-package type comparison or synthesized structural comparison.

### Naming an opened witness

A parameter or local annotation can name the witness at the matching `some`
position of the package declaration. In `reader: @mutable Reader<some State>`, `State`
names the abstract type of that reader's state inside the machine; callers
still pass the same `Reader` as in `read_one` above. A local opening makes the
same pairing explicit for one element of a heterogeneous array:

```omega
machine read_at(readers: @mutable [Reader], index: u64, output: @mutable [u8]) -> u64
requires index < readers.length
ensures result <= output.length
{
    let reader: @mutable Reader<some State> = @mutable readers[index];
    let read: ReadInto<State> = reader.read;
    invoke read(reader.state, output)
}
```

The local introduces `State` for later declarations in its lexical scope while that
opening stays valid. In both forms, `State` names the existing witness of the bound
subject: the callable and state agree because they come from the same reader,
while another element may hold a different witness. `ReadInto<State>` uses the
name already in scope; writing `ReadInto<some State>` rejects because `ReadInto`
has no packaged parameter to open.

Naming a witness changes neither the external type nor its representation.
Named and unnamed openings obey the same stable-subject, replacement,
uniformity, and escape rules.

## Scope, escape and borrowing

An abstract witness is usable throughout its stable opening in local bindings,
checks, and calls whose published operations accept it. It exposes no concrete
fields, size-based allocation, or arbitrary runtime generic specialization.
Generic code still requires explicit operations and evidence; erasure never
synthesizes missing implementations or runtime dictionaries.

No result or stored field whose type mentions an opened witness may escape its
scope. A helper can return a complete `Reader` package or another validly
constructed package, but cannot expose `reader.state` as an unbound `@State`. A
concrete result such as `@[u8]` can escape under its checked input-relative
lifetime and custody contract. Borrowing, packing, and opening never extend
that lifetime. Existing access policies and reflection rules still apply;
`some` adds no private fields, privileged consumers, or dynamic downcasts.

Shared and exclusive access, suspension, moves, linear obligations, and cleanup
follow ordinary data rules. Dropping a borrowed package releases its loans when
permitted without destroying the borrowed state. Moving it into a container
keeps those loans alive, removing it transfers them to the extracted value, and
consumption releases access only after every dependent copy and result loan has
closed.

Runtime branches and generic helpers can push packages with different concrete
witnesses into one collection of `Reader` values without predicting their count, order, or
types at compile time. Every construction and use must type-check and satisfy
the container's capacity and allocation contract. Packaging never lets a
reference to a helper's local outlive that local.

## Owned state through uniform carriers

A field depending on a `some` witness can own its state
when its type is uniform: the witness appears only in custody or evidence
indices — such as `Backed & Resident<Provider, State>` — or behind admitted
references and callable descriptors, never in a layout-determining position.
The compiler checks uniformity structurally across every field type and across
every parameter and result of every stored callable. `Owner<State>` is admitted
where `Owner<State>` is uniform, while bare `State` by value remains rejected. Equal
sizes or authored uniformity assertions prove nothing.

The carrier is ordinary library data, not a privileged compiler type. A
qualified backing carrier already owns one complete live `State` under
[resident custody](../resources/access.md#establishment-and-retirement) and
returns to its provider; an allocator family wraps it with its return handle
when needed, so two owners of the same payload from different providers keep
distinct return paths. Packing allocates nothing — it moves an established
owner into the record. Stored operations take the owner by reference or by
value rather than taking `@mutable State`, so consumers never specialize over the
hidden type. Opening pairs `state` with its operations as usual, and
`@mutable package.state` remains an ordinary field borrow.

Each stored operation keeps its own
[callable contract](machine_values.md#callable-types-and-construction), which
construction checks against the chosen machine; one operation's reach or
suspension does not spill onto sibling fields. Any stored operation taking the
owner by value is a consumer — there is no terminal-consumer syntax, and a
package may expose several, such as `run` and `cancel`. Owning packages are
`[linear]`. Packing preserves resident custody, contained loans, zero-sized
obligations, storage claims, and code dependencies, and storing a consumer does
not by itself enable automatic cleanup. The package owner may attach an
ordinary cleanup machine through the package's `access` policy (`DroppedBy` or
`allow_consumers` with `auto_cleanup`) that destructures the package with a
consuming pattern, opens its witness, and invokes a stored consumer on the
hidden owner; the compiler checks cleanup eligibility against that consumer's
callable contract, and the package stays `[linear]`. A pending or failure
outcome returns the remaining ownership as a package exposing only the
operations valid in that state, under
[consumers and cleanup](ownership.md#consumers-and-cleanup).

An abstract witness from a valid opening can construct another package within
its scope under ordinary construction, lifetime, custody, and contract rules.
This supports repacking after an incomplete settlement without equating
witnesses across packages or extending contained loans.

## Representation, costs and replacement

Uniform borrowed or owning fields paired with indirect callable descriptors
give a single external layout without generating a sum over all possible
witnesses. Adding a construction with a new sized witness changes no global
roster, tag assignment, or type layout. Source-checked pairings need no
implicit box or runtime witness equality test. Descriptor storage and indirect
dispatch still carry runtime cost, and loan, effect, and external artifact
checks remain required.

Checked evidence must record type openings and pairings explicitly and carry
them through [Terminal dispatch](../terminal-psi/dynamic_dispatch.md). Lowering
consumes that established plan instead of re-deriving witness identity from
source expressions. External structural checks preserve those associations
under [Psi admission](../terminal-psi/product.md#publication-and-separate-consumption).
Trusted producer judgments can be reused, while interpretation still checks
actual pairings, custody, and call access. An untrusted asserted pairing grants
no authority.

Packaging does not allow arbitrary new code into a closed product; Build
admission, reachability, code retention, and replacement contracts still apply.
No Fused-only global roster is needed, but a package holding local machine
descriptors, borrows, or component-defined owned state cannot cross an
Independent boundary unchanged — use an admitted boundary representation or a
local proxy. Quiescence neither converts old state nor releases stored code
dependencies: retain the old era, drain the packages, or consume and rebuild
them around explicit state migration.
