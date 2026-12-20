# Counts, indices, and addresses

<a id="address-subject-lower-bound"></a>

## Separate roles

| Role | Contract |
| --- | --- |
| Count | A nonnegative magnitude. General lengths, sizes, and compiler-facing policy geometry use `u64`. |
| Index | Any integer operand whose use proves the collection's bounds; there is no privileged index carrier. |
| Address | `address`, interpreted under the selected target's address model. An address grants no storage or access authority. |

Zero is a valid numeric `address` on every target, so the proof checker knows
`0 <= location` for any `location: address` even before target selection; `location != 0` therefore
implies `location > 0`. The target's address model sets the upper bound. Numeric bounds
grant no memory access.

Omega has no `usize` or `isize` carriers, and `address` remains a distinct type
from integer counts with no implicit coercion. At compile time, the selected
compilation route supplies `address`'s concrete carrier width (`2^64` on 64-bit
targets, `2^32` on a 32-bit target, and so on), and ordinary `as` fit proofs
check directly against that route's carrier endpoints: `u64 as address` and
`address as u64` need no `requires address::Bound == ...` premise on 64-bit
targets, whereas narrowing (`address as u32`, signed sources, `u128`, or
`u64 as address` on a narrower target) still requires a site-specific fit proof
at the cast. Writing an explicit `requires address::Bound == ...` remains
permitted when a package wants to pin a specific address model. Unrelated
magnitudes need no address interpretation.

Compiler-facing nonnegative schema sizes, lengths, counts, and indices likewise
use `u64`, never signed integers or `address`; signed offsets and addends stay
signed. A future admitted integer-width family cannot change `.length`,
`Region` length indices, indexing, or conversion contracts through a package alias.

## Address exposure

The core query `address_of` returns the numeric address of a borrowed storage
referent or a selected executable machine application:

```omega
use transform.omg;

let storage_address: address = address_of(@sample_value);
let machine_address: address = address_of::<|transform|::identity<u32>>();
```

The storage form addresses the referent, not the temporary reference descriptor.
It follows ordinary borrow and addressable-storage rules and cannot form a loan
to inaccessible storage. Compatible views of the same live location return the
same address while that location stays in place. The returned `address` holds no
loan and grants no access authority. Nonaddressable projections cannot be passed
to `address_of`.

The machine form names a concrete declaration with all required static
arguments—including conformances and machine arguments—not just a signature.
Overloaded or unresolved families reject. No ordinary arguments are evaluated,
no body runs, and no context is captured. A file-qualified machine keeps its
explicit parameter contract; naming it through a file alias passes no context
or storage. A static machine binder works the same way.

`address_of` is a core representation query, not a reserved keyword, a value
conversion, or a size-compatible [representation recast](../layouts/recasts.md).
Its machine form neither turns a declaration into a runtime value nor captures
context arguments; ordinary calls still pass full argument lists. Writing
`as address` on a machine or reference is invalid—these queries authorize
neither arbitrary value-to-address casts nor address-to-borrow/callable casts.
Turning a native address into a reference requires a separately admitted
[native borrow operation](../resources/native_borrows.md).

The companion [data queries](../layouts/plans.md#size-and-alignment-queries) are
`size_of::<Value>()` and `align_of::<Value>()`, both returning `u64`. A result type
never selects which property to inspect: sizes and alignments are queries, not
casts to a count or alignment carrier.

### Executable demand and native realization

A retained machine-address expression creates an executable-entry dependency on
its selected application even when nothing calls it directly. Normal
specialization, retention, and realization follow that dependency without
separate registration. Native compilation keeps an addressable entry and
resolves its relocation at link or load time. Other calls may still inline,
specialize, or share code, provided optimizations preserve exposed address
observations.

An executable machine previously used only at compile time stays eligible:
taking its address creates the runtime demand. Taking the address of a
proof-only entity with no executable realization rejects in both native and
interpreted execution—the compiler never fabricates an empty body, a zero
result, or a dummy entry ID. Being cited in a proof does not make an executable
machine proof-only. Dead or erased address expressions need not trigger code
emission, though erasure never excuses an ill-formed query.

An exposed address belongs to one realization, not to a permanent declaration
identity. Code sharing may give distinct applications the same native entry, and
separate realizations need not preserve addresses. Unequal addresses prove only
that the exposed addresses differ, not that the signatures or mathematical
functions differ. An address neither bounds a contiguous body-sized byte range
nor forces calls through that entry nor makes code writable. It grants no
calling convention, indirect-call permission, installation authority, or code
lifetime extension; existing [callback](../build/private_callbacks.md),
[binding](../build/embedding.md), and
[installation](../build/executable_installation.md) contracts govern those.

Compiler support does not imply compile-time evaluation. Local storage addresses
depend on each runtime occurrence, and native entry relocations may remain
unresolved until loading. Address exposure never turns runtime addresses into
canonical [semantic evaluation](evaluation.md) inputs, turns interpreter IDs
into portable constants, or gives a `const` declaration its own storage.

### Interpreted address identities

Under interpreted execution, `address_of` returns a stable numeric identity for
the retained machine entry or runtime storage location, not a host pointer. A
valid interpreted machine never returns zero just because it lacks native code,
and the query creates no native trampoline. An `address` returned by a native
import is not one of these identities; it is an
[opaque host-provenance value](../terminal-psi/boundary_calls.md#host-result-validation).

Code-entry and storage-location encodings occupy disjoint namespaces. Reserved
high-order kind bits are one valid layout, though their exact bit placement is
not source ABI. Tag by address kind rather than source type so viewing the same
referent through a compatible type never changes its address. Repeated queries
on the same live entry or location return the same identity. Distinct live
locations must never collide by reusing compiler-local variable numbers, entry
numbers, or numbers from another loaded program whose addresses can meet.
Storage identity includes the runtime occurrence and selected subplace, not just
the containing record or declaring machine ID.

Interpreters should reuse existing entry and referent identities where they meet
these rules; the language requires no parallel registry. Full identities must
fit the encoding—never truncate, hash without collision handling, or mask off
significant bits to fit tags. If the encoding runs out of space, reject before
publishing an ambiguous value. Zero stays reserved for absence, never a live
interpreted entry or location.

These identities support address comparison, not a simulated byte-addressed
memory layout. Numeric order or differences between them imply neither byte
adjacency nor offsets inside Psi instructions, and supporting them requires
neither virtual byte-addressed memory nor running assembly against these IDs.
Interpreted [assembly](assembly.md#interpreted-execution) realizes supported
instructions separately; operations needing physical memory geometry require an
explicit admitted mapping, not arithmetic on these identities.

## Location alignment

`align_of(value)` is the value form of the core query, not a keyword or cast. It
returns a positive power-of-two `u64` alignment guaranteed for the observed
storage location. It may prove stricter alignment than the type's minimum, and
need not report the highest power-of-two divisor of a physical address.

```omega
const required_alignment: u64 = align_of::<u8>();
let packet_alignment: u64 = align_of(packet);
```

What `align_of(value)` observes depends on the operand:

- For an ordinary addressable place, it observes that place's storage.
- For `@Value` or `@mutable Value`, it observes the referent, not the reference
  descriptor.
- For a borrowed slice, it observes the first element's location, not the slice
  descriptor, and requires a nonempty slice. This does not imply every element
  shares that alignment; element offsets and stride still apply.
- For a numeric `address` place, it observes that place itself, not storage at
  that numeric address.

Inaccessible or nonaddressable subjects never acquire a location from the query.

The query inspects its operand once without moving it or reading element bytes,
leaving ordinary storage, borrow, and lifetime rules intact. It creates no loan,
initializes no storage, strengthens no permissions, and authorizes no memory
access. An empty slice cannot justify an implicit `@slice[0]`; guard it or use
an independently justified backing view first.

Machine contracts can write the same query as their bodies. Here the
postcondition ties the result to the storage lent for `word`:

```omega
machine word_alignment(word: @u64) -> u64
ensures result == align_of(word) {
    align_of(word)
}
```

The result describes the location at that program point. Mutating data bytes
does not move the location, but replacing the view, changing its offset, moving
its backing, or ending its lifetime invalidates any stale fact. Any well-formed
location alignment is at least 1, even in a contract with no preceding
executable query; the checker derives that lower bound after checking access and
index bounds. Stronger guarantees need evidence for that location.

Pointer arithmetic must re-prove alignment for the resulting location from the
prior guarantee and offset. A copied scalar alignment integer never identifies
the storage it once described.

Validated layout, placement, and allocator contracts can discharge alignment
goals statically. Otherwise a location query may compute at runtime and is not
automatically a semantic constant. A guard like `align_of(packet) >= 16` proves
the alignment obligation for that live location while leaving bounds and
authority checks intact. No spelling-based `aligned` predicate or
instruction-derived assumption is needed.

The interpreter reads selected-target alignment from the admitted storage
mapping—never from low bits of an opaque entry/storage ID or host object
alignment. Missing geometry rejects rather than fabricating a number. The type
form `align_of::<Value>()` still returns the layout's minimum independent of any
allocation; see [layout queries](../layouts/plans.md#size-and-alignment-queries).

## Native code layout queries

`code_layout::<SelectedMachine<Arguments>>()` inspects the exact selected native
realization. Like `address_of`, it is a core query—not a keyword or a call—and a
retained use creates the same executable demand. It returns an entry `address`
and a finite sequence of code regions, each carrying `base: address` and
`length: u64`. It grants no authority and extends no storage lifetime.

Regions cover only the emitted instruction spans belonging to that realization,
including its retained entry and split blocks—never intervening bytes, padding,
data pools, or transitively called machines that happen to sit nearby. Shared
code can appear in multiple realizations' descriptions; a region does not mean
exclusive ownership. The final layout producer supplies the complete
description, never source-order subtraction or a guessed next-symbol address.
Missing realization metadata rejects rather than inventing a region.

Native lowering, layout, and any later size-changing pass finalize lengths,
while bases may remain link/load relocations. Because this is late artifact
metadata rather than hermetic evaluation, neither its sizes nor its addresses
may feed the same program's semantic constants, type arguments, layout policies,
or optimization decisions through a circular query. A separately built artifact
can be inspected as an explicit input.

`size_of::<Machine>()` and `align_of::<Machine>()` reject because machines are
not data carriers. Summing code-region lengths does not make the interval
`[entry, entry + sum)` valid. A purely interpreted body has no native regions;
its entry ID is not a bytecode address, and `code_layout` provides neither a
fake native size nor a Psi representation-size API.

These queries never block inlining at other call sites, forbid code sharing,
make pages writable, or guarantee that patching an exposed entry affects every
call. Patching requires valid writable backing and the authority of the relevant
boundaries; see [native borrows](../resources/native_borrows.md).

### Describing an address window

An ordinary address/length record can describe bytes starting at an entry:

```omega
let region: AddressWindow = AddressWindow {
    base: address_of::<Obstacle::check>(),
    length: 2048
};
```

This describes a 2 KiB window, not the machine's actual size or access
authority. Valid geometry proves
`embed(region.base) + embed(region.length) <= address::Bound` in unbounded proof
integers rather than computing a wrapping one-past address. Backing, read/write
rights, lifetime, and custody are separate [core memory](../resources/memory.md)
obligations. Interpreted address identities do not provide this byte geometry.

## Bounds and lowering

Scalar indexing requires `0 <= index < live_length`. Unsigned types prove the
lower bound automatically; signed indices need proof of nonnegativity. The upper
bound must refer to the current collection via enforced types, constants, live
guards, or a selected accessor's contract. Mutation invalidates stale facts
under [invocation contracts](state_contracts.md#mutation-and-subject-identity).
Range windows follow [numeric values](numeric_values.md#collection-bounds).

The built-in `.length` field reads an array's or view's element count as `u64`:

- For a fixed array `[Element; COUNT]`, `.length` is exactly `COUNT`. A reference to the array
  is not a slice view; [`@array[..]`](expressions.md#views-of-a-fixed-array)
  forms one with known length `COUNT`.
- For a growable collection, live length is nonnegative and at most capacity;
  indexing checks live length, not unused capacity.
- Domain qualification changes neither rule: `[Element; COUNT] in Domain` still has length `COUNT`,
  and `FixedVec<Element, COUNT> in Domain` and `Vec<Element> in Domain` keep their declared live-length
  rules.

Index proofs never create modular indices or alter arithmetic semantics, and
leave no runtime proof object once checked. Lowering may pick the narrowest
physical representation justified by the complete bound while preserving the
source carrier's meaning; `u64` is the default count carrier when no tighter
bound holds.

Stated bounds are inclusive. On a target with exclusive address bound `2^32`,
`no_wrap(base, length)` proves only `length <= 2^32`, not that `length` fits
`u32`: the whole-space case `base == 0, length == 2^32` is valid geometry that
cannot narrow to `u32`. An extra premise like `base > 0` can prove the tighter
bound. Lowering must never turn `<=` into `<`.

Exact narrowing requires positive proof that the value fits; failing to prove
overflow is not proof that it fits. Without proof, reject or use an explicit
conversion with its declared Wrapping, Saturating, or Trapping policy. Erasing a
refinement may require proving the bound again at a later use.

## Nominal index qualifications

A domain qualification can separate, say, a room index from an item index.
Introducing it obeys the domain's declared proof or sealed route; the mere
absence of a violated predicate proves no membership. Nominal identity and a
live collection bound are independent facts.

Shrinking storage can invalidate an earlier bound. An accessor must re-prove the
current bound, or a generational-handle abstraction must check its generation
and bounds; a nominal tag never authorizes a stale access. Domain qualification
adds neither a new indexing primitive nor an implicit runtime check.
