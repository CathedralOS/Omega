# Expressions and evaluation order

Expressions preserve their selected operation identities and source evaluation
order across checking, semantic evaluation, and realization.

Comparison operators (`==`, `!=`, `<`, `<=`, `>`, `>=`) require parentheses
when either operand is itself a comparison. Write `low < value && value < high` to
test a range, or `(left < right) == expected` to compare the Boolean result. Explicit
generic calls use [`identity::<Value>(value)`](generics.md#source-spelling).

A [domain test](domains.md#membership-syntax) binds more tightly than
`&&` and `||`. The same grouping applies in contracts and standalone proof
facts. For example, `enabled && count in AtMost::<8>` tests `count`.
Parenthesize the subject explicitly to test a compound logical result.

## Evaluation schedule

| Form | Evaluation order |
| --- | --- |
| Named machine call | All authored arguments left to right. |
| Runtime machine-value call (`invoke callee(args)`) | Callee expression, then all authored arguments left to right. |
| Strict binary operator | Left operand, then right operand. |
| `left && right` | Left; right only when left is true. |
| `left || right` | Left; right only when left is false. |
| Index | Collection, then index. |
| Assignment `place = value` | Capture the destination place, then evaluate the value, then replace at the captured place. |
| Range | Present start, then present end. |
| Fixed-array literal | Increasing element index. |
| Record or case literal | Authored field-expression order. |
| [Terminal `transition`](patterns.md#local-work-and-terminal-dispatch) | Subject once; the selected arm completes the machine without rejoining. |
| [Local `match`](patterns.md#local-work-and-terminal-dispatch) | Subject once; the first matching arm yields to the surrounding code on normal completion. |

Every evaluated child runs once. Unary operators, borrows, value casts,
membership tests, and member access each have one runtime child. A
[machine-entry address query](counts_and_addresses.md#address-exposure) selects
a static declaration application instead; it evaluates no runtime operand and
does not call the machine. The short-circuit and dispatch rows above are the
complete list of selective forms; any future selective form needs an explicit
schedule rather than an implicit lazy exception.

The right operand of `&&` may assume the left operand's true-path facts; the
right operand of `||` may assume its false-path facts. Neither assumption
escapes the expression. Writes invalidate overlapping facts even within a
selected path, and an effectful guard cannot be replayed as a fact about
operands it may have modified. See
[live-fact identity](state_contracts.md#mutation-and-subject-identity).

Record and case literals evaluate named fields in written order and install
them at their declared positions. A trailing
[`..` omission marker](data_and_literals.md#explicit-field-omission) evaluates
nothing; it authorizes zero-initializing omitted runtime fields under their
validity and custody rules without reordering written expressions or adding a
constructor call. Canonical aggregate identity follows declaration order and
physical layout sets byte offsets; neither changes evaluation order.
[Construction and disposal](ownership.md#construction-and-disposal-order)
distinguishes reverse-establishment cleanup of partial staging from
reverse-declaration cleanup of completed aggregates. Crash routes skip cleanup.
Any compiler reordering must preserve results, effects, failures, moves, and
cleanup under the permitted observation contract.

## Calls, places, and temporaries

A call invokes a top-level or nested machine. Transition dispatch may pick a
final call whose result completes the current invocation, never an arbitrary
lexical ancestor. Named calls use a static path and pass every parameter
explicitly: call `Buffer::clear(buffer: @mutable Buffer)` as
`Buffer::clear(@mutable buffer)`, not `buffer.clear()`. Calling a
[runtime machine value](machine_values.md#invocation-storage-and-evidence)
requires explicit `invoke callee(arguments)` syntax (such as
`invoke operations.value(@counter)`). Qualification sets the namespace and
semantic home, not an implicit receiver; dot syntax accesses data fields and
never calls a machine.

Boundary requirements use the same qualified static call form,
`Requirement::operation(arguments)`: every parameter is explicit in source order, with no
receiver or extra binding argument. The closed requirement application forms a
static [provider slot](../build/component_publication.md#provider-slots-and-era-entry).
Checking records that demand, and realization rejects unless provider planning
selects one admitted backing—no ambient search, hidden value, or implicit
argument fills a missing or ambiguous supply. Calls obey
[suspension/blocking acknowledgement and position rules](effects.md#call-site-acknowledgements).

Machine calls require every ordinary argument. Applying a
[mathematical function term](../proofs/mathematical_bindings.md#named-mathematical-definitions)
instead consumes a prefix of its nested dependent-function parameters and may
yield another function term. That grants no implicit machine-to-function
conversion, runtime closure, pending execution, or obligation to finish
applying the term; expected-type and executable-demand checks still apply.

`address_of::<Selected<Arguments>>()` returns a selected executable entry, and
`address_of(reference)` returns the referenced storage address. These are
compiler-known core queries, not casts or bit reinterpretations, and qualifying
a machine name captures no data instance. See
[address exposure](counts_and_addresses.md#address-exposure). `size_of::<Value>()`
and `align_of::<Value>()` query data layout; `code_layout::<Selected<Arguments>>()`
queries late native code regions. Static arguments pick types or exact machine
applications without creating runtime type objects. None of these queries
constructs a [runtime machine value](machine_values.md); callable values are
formed separately by exact named selection and contract refinement.

Assignment requires writable storage, a compatible value type, and any
[invariant-window obligations](dependent_values.md#invariant-windows). It
evaluates the destination's collections and selectors once in order to capture
the storage location, then evaluates the right-hand side, then writes the new
value at the captured location. Mutating a selector or reference binding while
evaluating the right-hand side does not redirect the store, and destination
expressions are never reevaluated for cleanup or installation. Place validity
and bounds are proved when the place is captured. Ordinary loan and ownership
rules keep that backing valid through the store; capturing a place never allows
the right-hand side to invalidate it, and capturing identifies storage without
reading or moving the old value.

Right-hand-side effects invalidate overlapping facts as they run. After the
value finishes evaluating, the store invalidates and updates facts about the
captured destination under
[mutation and subject identity](state_contracts.md#mutation-and-subject-identity).
A block introduces local scope and cleanup edges, not a new machine. A terminal
value completes the invocation, and a call-shaped transition arm is a
[terminal call](state_contracts.md#terminal-calls-in-transition-arms) with
ordinary call, suspension, and completion rules.

By-value arguments require [explicit dereference](#explicit-dereference) to
read a referent. Temporaries must outlive every borrow taken from them and run
cleanup on every cleanup-bearing exit. Shared lending may be implicit at a
shared-reference parameter under normal argument rules, while named calls
require explicit `@mutable` and `@write` expressions for mutable and write-only
loans. Those loans require writable authority at the place; for owned locals,
[owned-local mutability](ownership.md#owned-local-mutability) requires a
`mutable` binding, and passing the local to a callee never bypasses that rule.
Using a reference's authorized referent is distinct from modifying the
reference binding itself. The token-specific collection adaptation for
[indexing](#indexing-and-ranges) does not change named-call argument rules.
Checked identity and published consumers record the access kind and match each
argument to its parameter type rather than relying on source spelling.

## Operator declarations

Numeric helpers like `min`, `max`, `abs`, `clamp`, and `sqrt` are
[ordinary standard-library machines](numeric_values.md#library-numeric-helpers),
not compiler-known call forms; they obey normal resolution and evaluation and
are never implicitly available by spelling.

Type equality in generic constraints and static branches uses
[static type equality](generics.md#static-type-equality), not runtime value
comparison or operator lookup. Role resolution separates types from values
before choosing the operation and creates no type object or runtime lookup;
value `==` keeps its selected value-comparison semantics.

Builtin comparisons across fixed integers of different widths or signedness use
[exact integer equality and order](numeric_values.md#integer-equality-and-order),
not common-carrier promotion, without altering operator selection or adding
implicit conversions to machine arguments.

An operator binding attaches to an ordinary named machine declaration
(package-private unless `public machine`). Data is not a code namespace; an
operator machine may be free or module/trait/implementation-qualified. Placing
an optional fixed token directly after `machine` binds operator syntax to it:

```omega
public machine + add(left: Vec2, right: Vec2) -> Vec2 {
    add_vectors(left, right)
}
```

Here `add_vectors` is an ordinary helper; delegation adds no special binding
rule. `machine +`, `machine ==`, `machine []`, and `machine [..]` share this
grammar with their fixed-token arities. Without a token, the declaration is a
normal named machine. Omega has no `operator` keyword and creates no second
executable identity for token-bearing machines.

The token set is closed and compiler-owned: spelling, precedence,
associativity, fixity, allowed arities, and operand mapping are fixed, with no
user-defined punctuation or string tokens. Canonical operation identity is the
declaration path plus normalized signature/overload. Checked and Terminal calls
keep that identity, and adding, removing, or changing a public token binding is
a breaking source revision. There is no `spelling` clause.

| Arithmetic tier, tightest first | Forms | Binary associativity |
| --- | --- | --- |
| Grouping and prefix | `(expression)` and prefix unary operators | Not applicable. |
| Multiplicative | `*`, `/`, `%` | Left. |
| Additive | `+`, `-` | Left. |

Each of `+`, `-`, `*`, `/`, `%`, `<<`, and `>>` also has three
[policy forms](numeric_values.md#policy-operators) suffixed `%` (Wrapping), `|`
(Saturating), and `!` (Trapping), with the base operator's precedence,
associativity, and arity. The lexer takes the longest operator, so `left +!right`
lexes as a trapping add; write `left + !right` (or parentheses) for logical negation
after `+`. Right shift stays two adjacent `>` tokens with `%`, `|`, or `!`
immediately after the second `>`; no `>>` token is added. Suffixed forms are
builtin integer operations only and cannot be bound by `machine` declarations.

`as` and its [cast entries](domains.md#grouping) form one postfix cast. In
`samples as [-Km]`, the closing bracket ends the entries applied to the
[slice elements](domains.md#slice-element-domain-casts). Without brackets, the
optional carrier type and every following `=Domain`, `+Domain`, or `-Domain` entry belong to
the cast; write `(left as -Km) + right` or `(left as u32) + right` for arithmetic on the
result.

Grouping is independent of evaluation order. One declaration binds at most one
token. Distinct normalized operand/domain shapes may share a token, while
duplicate participating token/shape candidates reject. A second spelling needs
a separate declaration (which may forward to the same body). Tokenless machines
remain callable by name, including compiler-owned semantic operations without
punctuation.

Overload signatures are structural: renaming or reordering generic binders
without changing how they occur creates duplicates (`index<Element>(@[Element], u64) -> Element`
and `index<Item>(@[Item], u64) -> Item` duplicate, as do `combine<First, Second>(First, Second)` and
`combine<Left, Right>(Right, Left)`). Return carrier or predicate refinement alone never
distinguishes overloads. Operator syntax is operand-directed; named calls may
also use [result-domain selection](domains.md#result-domain-overloads).

Ordinary parameters fill operand positions in declaration order starting at
zero with their exact ownership and access modes—no hidden receiver operand.
Selection inspects the full operand tuple. Being an operator grants no
mutation; mutation needs an admitted mutable operand shape. Checked consumers
record the exact chosen declaration, not a guess from the leaf name.

Operand position zero confers neither receiver status nor an implicit loan.
Explicit operands obey normal argument rules plus the collection-view
adaptations specified below; operator syntax never searches for borrowed
variants, and an owned operand stays owned. If allowed adaptations leave
multiple candidates, the call rejects as ambiguous rather than preferring owned
or borrowed overloads.

Trait requirements may bind tokens; conformances supply bodies, never new token
bindings. Using a trait-backed token requires one exact conformance bound by an
explicit proof-static binder in scope. At specialization, that binder
substitutes its exact requirement row before lowering, and lowering performs no
search. Zero binders reject even if a conformance or Build provider is visible,
and multiple applicable binders reject as ambiguous. `Build::select_provider`
realizes an already-selected boundary requirement—it never supplies
proof-static evidence, activates a trait token, overrides a primitive/direct
family, or alters source resolution—so provider configuration cannot change
what an operator token means.

Use explicit named requirement calls for other meanings. A concrete type may
publish one canonical direct wrapper per token/operand shape; a second wrapper
for that shape rejects rather than becoming an alternative. Direct operators
need no conformance selection.

When an operator selects a machine, the caller must prove that machine's
`requires` in both executable and proof terms; resolution never discharges it,
and proof-only callers cannot skip it. Value `==` keeps its selected meaning in
facts; [core identity](../proofs/contracts.md#data-identity-in-facts) names the
proof relation separately, and lacking executable equality never silently picks
identity. `Nat - Nat` and `|nat|::subtract` require the same operand-order
proof, while saturating subtraction carries its own total contract. See
[call preconditions](machines.md#call-preconditions).

### Executable supply

Operand-directed resolution picks a declaration, and its context fixes its
supply; any conformance or provider selection is explicit, never an implicit
search among visible machines.

| Declaration context | Executable supply |
| --- | --- |
| Direct `machine + Name(...) -> Result = expression;` | Its checked equation under the [realization rules](../proofs/mathematical_bindings.md#executable-realization). |
| Ordinary direct `machine + Name(...) { ... }` | Its own checked machine body. |
| Bodyless token-bearing requirement inside an ordinary trait | The explicitly selected implementation, under existing requirement rules. |
| Bodyless machine requirement inside a boundary trait | An explicitly selected checked provider or direct Build-owned native binding under the complete requirement contract. |
| Exact compiler-owned bodyless machine, with or without a token | Its authorized closed-catalog realization. |

A nonboundary direct machine outside a required-body context or compiler
catalog must have a checked body; missing supply rejects at the declaration,
not only at call sites. A separate `satisfies` machine never supplies that
body—`satisfies` checks compatibility with a requirement, not implementation
selection. Omega has no direct-operator registry, package-wide body search, or
build-provider override for ordinary checked bodies.

On a token-bearing boundary-trait requirement, the token identifies the
required operator slot, and a realizing boundary machine uses `satisfies`
without redeclaring the token. A named bodyless executable boundary operation is likewise
a boundary-trait requirement (using a one-member trait when it needs
independent provider selection). Dropping operator punctuation must never turn
required supply into an admitted theorem or vice versa.

Braced operator bodies accept ordinary contracts, nested machines, and transitions,
and follow normal ownership, effect, termination, evaluation, and cleanup
rules. Public machines may call private helpers without exposing them. Token
and named calls share the exact declaration, body, and static arguments.
Operand order, once-only evaluation, conditional invocation, result
qualifications, and contracts survive lowering and Terminal replay—no separate
operator interpreter or producer-asserted body link is allowed.

Compiler ownership is exact declaration, signature, and catalog identity—never
a recognized name or package opt-in. Each declaration has one authorized supply
so catalog realizations and source bodies cannot compete. Primitives like
`Float::meaning32` are automatic with no build selection and keep their
proof/runtime limits. Canonical `f32 + f32` is also compiler-owned: the target
supplies it as a catalog intrinsic or checked machine with no build selection
or override under
[target-realized float arithmetic](numeric_values.md#target-realization-and-control-state),
and no realization can alter its contract. Naming a declaration
`Float::meaning32` grants neither primitive supply nor proof authority.

### Operator families

A qualified declaration like `Domain::operation` sets its semantic home. An
unqualified declaration may set the same home through one unique
declared-domain constraint across its operand tuple. Resolution inspects the
operand tuple's declared types and written casts—never flow facts. A
declaration matches only when its instantiated parameter types equal the
operands' complete qualified types, and builtin operators accept unqualified
operands only ([operands](domains.md#operands)). Association with a domain
grants no membership-establishment authority; the domain's access policy
controls that independently. Inactive same-carrier declarations may coexist,
while competing participating declarations at a use reject.
[Domain composition](domains.md#domain-composition-and-operators) never rejects
a type just because several qualifications own operators; pick one exact
operation at use, because declarations never compose into one meaning. Core
arithmetic-policy exclusion remains independent.

Operator families are closed by default. An open family names a dispatch-owner
operand position with one owner per implementation key. A third party owning
neither operand introduces an adapter domain instead of injecting operations
into unrelated carriers. Candidate lookup checks participating domains, their
owning packages, and the declared family—never an arbitrary scan of imports.

In a closed direct family, only its semantic-home owner may publish direct
token bindings. The compiler checks ownership and duplicate participating
token/operand shapes across that owner's full declaration set regardless of
downstream imports. An unauthorized declaration rejects where written instead
of waiting to collide at a call site; owning an operand never grants permission
to extend another owner's closed family. Overload ambiguity checks still apply
across legitimately participating families; declaration-owned supply removes
body-choice ambiguity, not overloads.

A qualified operator may live in any module of the package that owns its
semantic-home domain, not only in the domain's own file:

```omega
// units.omg
public domain u64::Distance;
```

```omega
// operators.omg, in the same package
use units.omg;

public machine + |units|::u64::Distance::add(
    left: u64 in |units|::u64::Distance,
    right: u64 in |units|::u64::Distance
) -> u64 in |units|::u64::Distance {
    let sum: u64 = (left as - |units|::u64::Distance) +% (right as - |units|::u64::Distance);
    sum as + |units|::u64::Distance
}
```

Another package may import the file declaring `Distance`, but declaring an
operator there rejects because only the owning package defines the family.

The compiler resolves the home at the operator declaration using normal name
resolution, visibility, and domain exposure. An unknown, inaccessible, or
ambiguous home rejects there—never falling back to a root-level operator or
another inferred home. The operator joins that domain's family, and callers
with operands of that exact domain find it through the domain and owning
package under normal dependency and visibility rules, without importing the
declaring module; import order never picks between competing declarations. A
non-public operator stays package-private even when its domain is public. The
operator body keeps its own lexical scope and visibility—joining the domain
imports neither the domain's scope nor its file's imports and grants no
establishment, read, or write authority. Duplicate participating shapes are
checked across the owning package's complete declaration set. Importing a
domain grants no right to extend its closed family; unauthorized declarations
reject where written.

Primitive identities are compiler-owned: the toolchain designates exact core
declaration/package owners, not any package named `core` or any authored
primitive-qualified path. Declaration authority and compiler-supplied execution
are separate—core code may own checked bodies, while bodyless primitive supply
requires a catalog entry. A package owning `Degrees` may define domain
operations over a foreign primitive carrier without extending the carrier's
unqualified family.

Adding an unrelated dependency never alters resolution, breaks typechecking, or
creates collisions. Resolution happens at compile time and is stored in the
checked artifact; runtime dispatch never repeats it. Across a replacement
boundary, a body may change only within its contract and laws, while a
declaration-surface change requires recompiling dependents rather than a silent
runtime rebind. Commutative operand flips require an explicit delegating
operator; commutativity never reverses candidates automatically.

## Indexing and ranges

Indexing and range slicing invoke ordinary core operators with visible bounds
contracts—neither is raw pointer syntax. Fixed arrays, vectors, and borrowed
slices may share syntax without sharing bounds evidence. Mutable forms also
need exclusive loans and write authority. Descriptor construction implements
the selected contract without proving it.

### Contract-gated core operations

Core indexing and ranges use directly selected, token-bearing
[compiler-supplied primitive declarations](machines.md#generic-sealed-primitives).
The selected declaration's complete instantiated contract governs admission.
Bracket syntax never falls back to declaration-free indexing, and no separate
indexing checker may substitute a recognized bounds pattern for that contract.

A by-copy read has this declaration shape in the authorized core package:

```omega
machine [] read<Element [copy]>(items: @[Element], index: u64) -> Element
requires index < items.length;
```

Its bodyless supply is the sealed compiler primitive—neither an unproved
boundary claim nor a user-selected foreign provider—with no mandatory
forwarding wrapper between bracket syntax and the primitive. Library helpers
may call it through its ordinary contract; they do not authorize it.

Selection captures the collection and selector once in evaluation order,
substitutes exact generic and runtime arguments, and submits every requirement
to ordinary call-contract checking. Caller preconditions, branch facts,
guarantees, and theorems supply evidence under the same lifetime and mutation
rules as named calls. Any additional well-formed requirement must be proved or
the call rejects; the checker never rejects a requirement just for sitting
outside a fixed bounds-clause grammar. Normal operator selection and ambiguity
rules still apply.

Specialized integer, length, range, and const-extent strategies may speed up
the shared prover, but their facts must describe the exact operands and work in
other contracts; a syntactic `index < collection.length` recognizer has no
independent admission authority. Collection metadata stays tied to the actual
descriptor and backing—same-spelled user fields or unrelated length reads
provide no substitute evidence.

Core indexing covers these obligations without adding result-type-directed
overload selection or changing explicit borrow syntax:

| Access | Required contract and custody |
| --- | --- |
| By-copy element read | Index bounds, readable backing and an unrestricted element; copying preserves the source loan. |
| Shared element borrow | Index bounds, readable backing and the result's origin/lifetime within the source loan. |
| Mutable element access and indexed writes | Index bounds, exclusive access and result-origin/restoration obligations; a valid index alone grants no write authority. |
| Shared or mutable range | Ordered nonnegative endpoints within the live extent, resulting length and backing identity; mutable ranges require explicit exclusive borrowing. |

Fixed arrays, borrowed slices, and bounded byte carriers use the same contract
model, and live length, fixed extent, and capacity are never interchangeable.
Inclusive-range normalization must prove its endpoint and successor arithmetic;
open endpoints use default bounds. The core read's unsigned index proves
nonnegativity through its type, not a special exemption.

Discharge records per-occurrence evidence linking the selected declaration and
instantiation to the exact collection, selector, extent, and storage versions.
Lowering consumes that checked plan, emits the primitive directly, and attaches
its evidence to each Terminal bounds obligation; a global pass flag, another
occurrence's proof, or a bound on another view cannot substitute. Loan/access
checks stay independent of numerical proofs, and the primitive must honor both.
The [Terminal access contract](../terminal-psi/structural_access.md) governs
the emitted read, borrow, or write.

### Collection arguments and results

For a static index machine such as `machine [] at(buffer: @Buffer, index: u64)`,
`buffer[index]` passes the collection at operand zero and forms the shared loan
that parameter requires. If the collection parameter is `@mutable Buffer`,
`buffer[index]` requires and forms an exclusive loan. This token-specific
collection adaptation applies only to `[]` and `[..]`, independent of receiver
identity—it is not method-call sugar, and authors need neither `(@buffer)[index]`
nor a separate `@[]` operator. Named calls stay explicit: `at(buffer, index)`
follows ordinary shared argument rules, and a mutable parameter requires
`@mutable buffer`. This adds neither write-only collection adaptation nor
automatic borrowing for other operators.

Collection borrowing neither copies nor moves the collection, weakens bounds or
loan checks, nor allows mutable access through shared authority. Collection and
index evaluate once (collection first), and the loan records the exact captured
place and lifetime. The index keeps its declared access and multiplicity—
borrowing the collection never borrows an owned index. Conformance selection
and provider requirements are unchanged.

Index results obey ordinary machine result rules (computed values or borrowed
views), with no universal reference-return rule or implicit dereference of
user-defined index results. Writing through an index requires the selected
operation to supply writable storage under its contract; returning a value
never makes it assignable, and this adds no result-type-directed operator
selection. Static range-slicing machines follow the same collection-parameter
rule, and existing core adaptations remain valid.

### Borrowed range access

For core collections, bare `items[start..end]` forms a shared view when
received as a reference; a mutable subrange requires explicit
`@mutable items[start..end]`. The source must already allow exclusive access—the
spelling cannot upgrade a shared ancestor. This rule applies uniformly to local
initializers, call arguments, state transfers, returns, and fields; an expected
`@mutable [Element]` type never inserts a mutable borrow, even on a local declaration.

```omega
let shared: @[u8] = view[2..4];
let writable: @mutable [u8] = @mutable view[2..4];
// Rejected: let writable: @mutable [u8] = view[2..4];
```

These examples show alternative borrows; simultaneous overlapping loans still
obey ordinary compatibility rules. The subrange keeps its exact backing,
extent, access, and lifetime. This adds no result-type-directed selection and
leaves ordinary machines' declared results unchanged; collection-parameter
adaptation above is distinct from creating a mutable result view.

Existing mutable references still forward normally under move and reborrow
rules: `process(writable)` needs no extra `@mutable` just because the parameter
expects `@mutable [u8]`. Requiring explicit new loans neither copies an
exclusive reference nor extends its lifetime, and bounds and loan checks apply
even to empty ranges.

#### Views of a fixed array

Borrowing a fixed array keeps its array type across every position: `@bytes`
and `@mutable bytes` on `[Element; COUNT]` have types `@[Element; COUNT]` and `@mutable [Element; COUNT]`
regardless of expected type. Form an element view explicitly via range access, a
[checked cast](../layouts/recasts.md#slices-and-fixed-array-references), or a
named adapter like `ArrayAccess::as_slice` or `as_mut_slice`.

```omega
machine set_first(buffer: @mutable [u8], value: u8)
requires buffer.length > 0
{
    buffer[0] = value;
}

mutable bytes: [u8; 38];
set_first(@mutable bytes[..], 7); // A view of all 38 elements.
set_first(@mutable bytes, 7);     // Rejected: a reference to the array, not a view.
```

A full-array view covers all `COUNT` elements with no copy or allocation and proves its
length equals `COUNT`, discharging preconditions like `buffer.length > 0` above. It
keeps the backing, access, lifetime, and custody of any borrowed range. Form
mutable views directly under exclusive access, never by upgrading a shared
view. A zero-length array produces an empty view and no element reference.

This applies uniformly to local initializers, assignments, call arguments, state
transfers, returns, and fields. Because the compiler inserts no coercion,
overload selection and generic inference see the written type: for
`machine length<Element>(items: @[Element]) -> u64`, `length(@bytes[..])` infers `Element = u8`
with no extra rule. Existing views forward unchanged; only converting an array
to an element view is written.

### Range endpoints

Numeric range syntax is confined to slicing. The separators `..` and `..=`
belong inside a range subscript. Neither forms a standalone value, membership
predicate or ranking clause. The `[..]` operator declaration still names the
slicing operation. The standalone `..` markers for
[field omission](data_and_literals.md#explicit-field-omission) and
[partial patterns](patterns.md#pattern-subjects-and-bindings) have separate rules.

`items[start..end]` excludes `end` and `items[start..=end]` includes it.
`items[start..]`, `items[..end]` and `items[..]` default omitted endpoints
to zero and collection length. Inclusive slices normalize to
`items[start..(end + 1)]`, so exclusive end validity is `end <= length` and
inclusive end validity is `end < length` (matching index `end`). A valid inclusive
range is also proved nonempty. Invalid or overflowing endpoint math is a proof
error, not a runtime panic: `items[..=length - 1]` requires nonzero length, and an
inclusive maximum cannot silently wrap its exclusive successor.

Range formation also proves start/end ordering and the lower bounds in
[collection bounds](numeric_values.md#collection-bounds). Borrow conflicts
check normalized extents—a live `items[1..]` need not conflict with `items[0]`
but conflicts with overlapping access to `items[1]`, while dynamic extents stay
conservative without disjointness proof. Byte indexing of UTF-8 is not
character or grapheme indexing, which need separate named operations.

## Explicit dereference

Prefix `$` dereferences one reference: for `view: @u8`, `view` has type `@u8` and
`$view` is the referenced `u8` place. The operand evaluates once. Prefixes nest
right-to-left (`$$nested_view` follows two references), and field selection and indexing
bind tighter (`$record.view` dereferences the reference in the field). The
operand of `$` must be a reference.

Omega never inserts a dereference to satisfy an expected value type, even for
`[copy]` types—across bindings, assignments, field initializers, returns, call
arguments, operator operands, and value patterns. For `view: @u8` and
`take(byte: u8)`:

| Source | Result |
| --- | --- |
| `let byte: u8 = $view;` | Copies the referenced byte. |
| `let byte: u8 = view;` | Type error. |
| `take($view)` or `$view + 1u8` | Supplies the byte as an operand. |
| `take(view)` | Requires a candidate accepting the reference itself. A by-value candidate is inapplicable. |
| `match $view { 0 -> true, _ -> false }` | Compares the referenced byte with zero. |

How the place is used sets the required access. Reading `$view` follows
[ownership rules](ownership.md) for reads from borrowed storage. Writing
`$view = next_byte;` needs writable access and targets the referent; a write-only loan
allows replacement and forbids reading the old value. Every use preserves the
loan's lifetime, qualifications, and restoration obligations. Shared call
lending, field projection, and borrowed structural patterns keep their existing
place and access rules.
