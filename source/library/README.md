# Source libraries and their consumers

`source/library` holds reusable Omega packages. They have ordinary Build
 declarations and contracts, with the same authority, review and trust rules as
other dependencies. See [using source packages](../../wiki/language_guide/packages.md).
A folder or catalog label neither admits a package nor claims it works on every
target. The specification defines the required behavior; owning tasks record
unfinished implementation.

The distribution lists ordinary packages in `packages.tsv`, one declared name
and relative directory per tab-separated row. A `Source::Bundled` registration
reads that catalog and the selected package from the same verified library
snapshot. The selected Build must return the listed package name.

Build programs can import the installed files under `build/` by their exact
logical paths. For example, `use {omega}/build/dependency.omg;` makes
`|dependency|::from_source` available in that file. Relative imports inside
the Build library start at its own `build/` root. Each helper runs under the
calling Build's authority. [Staged Build inputs](../../wiki/spec/packages/staged_inputs.md)

Find and run consumers with existing tooling:

```text
mbx xtask sample-gate --filter <consumer>
mbx xtask qualify --samples <consumer-path> --output <new-directory>
```

Consumers stay at their paths. `samples/programs/scientific/w100`, for example,
contains separate build roots and rejection controls; its directory is not one
program. See [running samples](../../samples/README.md#running-samples) to
select one project. Focused programs read by Rust tests live in `tests/fixtures/`.

Move a reusable sample helper into a library when real use establishes its
contract. Move the implementation and migrate consumers together, preserving
inputs, expected results and rejection reasons. Do not leave two permanent
implementations or claim a consumer is validated without running its checks.

The standard distribution ships the ordinary packages in this directory.
Build source selects them by declared package name. See
[selecting a bundled package](../../wiki/spec/packages/toolchain.md#selecting-a-bundled-package).

Import the mathematical foundation with
`use {omega}/language/core/proof/foundation.omg as proof;`.
[Mathematical declarations](../../wiki/spec/proofs/mathematical_bindings.md#importing-the-mathematical-foundation)

The specification gives core one `Real` type. A regular rational sequence may
store a state whose type belongs to `Type<0>`. A proof that samples data from
a higher universe can store its function from natural numbers to rationals.
[Cauchy sequences and the Real quotient](../../wiki/spec/proofs/quotients.md#cauchy-sequences-and-the-real-quotient)

## Find a public operation

The filenames in the public catalogs are import paths. Start with the
common definitions, then follow the operation or target you need.

| Request | Start here | Next decision |
| --- | --- | --- |
| Arithmetic | [Arithmetic guide](core/math/README.md) | [Naturals](core/math/nat.omg), [integers](core/math/int.omg), [rationals](core/math/rat.omg) or [reals](core/math/real.omg) |
| Host service | [System services](system/README.md) | [Package plan](system/build.omg) and each service’s `platforms/` directory |
| Audio streams and WAV playback | [Audio package](audio/README.md) | [Native bindings](system/audio/bindings.omg) and [Linux ALSA](audio/platforms/linux/alsa.omg) |
| Desktop window | [Window package](window/README.md) | [Portable host](window/window.omg) and [provider selection](window/build.omg) |
| Vector operation | [Lane and row types](hardware/simd/simd.omg) | Select a [lane type and width](hardware/simd/README.md), then follow [masks](hardware/simd/mask.omg) or [transposition](hardware/simd/transpose.omg) |
| Windows filesystem | [Filesystem API](system/filesystem/filesystem.omg) and [host interface](system/filesystem/filesystem_host.omg) | [Windows adapter](system/filesystem/platforms/windows/adapter) and [raw calls](system/filesystem/platforms/windows/raw/README.md) |

## Core organization

`core/` groups its files into `snake_case` domain folders (one level deep, no single-file `foo/foo.omg` wrappers):

- `authority/` — host capability tokens (`filesystem_authority`, `native_execution_authority`, `network_authority`, `presentation_authority`, `process_authority`, `time_authority`)
- `collections/` — contiguous views, indexing, iteration, vectors, dense tables, byte-key interning, and byte observations
- `concurrency/` — atomics, fences, wait/wake, tasks, scheduler, activations, replies, and generators
- `cryptography/` — BLAKE3, SHA-256, SHA-512, SHA-3/SHAKE (FIPS 202), ML-KEM-768 (FIPS 203), ML-DSA-65 (FIPS 204), and legacy Ed25519 signing/field arithmetic
- `defaults/build.omg` — fixed fallback Build entry; `main.omg` — validation-subject root
- `encoding/` — Base64 and Base64url
- `float/` — binary float carrier, formats, semantics, operations, total order, and accuracy tolerances
- `hardware/` — inline assembly, segments, code layout, devices, and interrupts
- `math/` — mathematical numbers (`nat`, `int`, `rat`, `cauchy`, `real`), sequences, scalar math, complex, linear algebra, and units
- `memory/` — pointers, extents, typed runs, allocator contracts, access plans, layout/ABI geometry, representations, and unsafe borrows
- `numeric/` — machine integer queries, numeric policies, and checked conversions
- `process/` — program image, launch, exit, UEFI handoff, and external bindings
- `proof/` — mathematical foundation, algebra, equality, and relations
- `sandbox/` — Build-companion sandbox streams and datagrams
- `types/` — `never`, `option`, `conversion`, `drop`, `provider`, and type-schema `reflect`
- `wire/` — wire schemas, format migrations, and `compact_binary`

## Signing and encoding

Import each module explicitly. For example, use the following imports for signing and encoding a message.

```omega
use {omega}/language/core/cryptography/ed25519.omg as ed;
use {omega}/language/core/encoding/base64.omg as b64;
```

`ed25519_pubkey` and `ed25519_sign` accept a 32-byte seed. Pure Ed25519 signing accepts messages up to 1 MiB and writes 64 bytes. For repeated signing, initialize an `Ed25519Keypair` with `ed25519_init_lazy` or `ed25519_expand_seed`, then call `ed25519_sign_expanded`. Keep expanded secret material private and preserve the derived public key. `ed25519.omg` is legacy/interop-only (256-bit ECC) and is not recommended for new long-term signing; prefer `ml_dsa.omg`. The implementation has no verification API or independent side-channel or memory erasure audit. The field operations in `cryptography/field25519.omg` require bounded limbs. The precomputed table is an implementation detail.

## Post-quantum cryptography

Import each module explicitly from `{omega}/language/core/cryptography/`:

```omega
use {omega}/language/core/cryptography/sha3.omg as sha3;
use {omega}/language/core/cryptography/ml_kem.omg as mlkem;
use {omega}/language/core/cryptography/ml_dsa.omg as mldsa;
```

- `cryptography/sha3.omg` implements FIPS 202 (`keccak_f1600`, streaming `Sponge` absorb/squeeze, and one-shot `sha3_256`, `sha3_512`, `shake128`, `shake256`).
- `cryptography/ml_kem.omg` implements FIPS 203 ML-KEM-768 (`keygen_internal`, `encaps_internal`, `decaps`) with encapsulation-key modulus validation, decapsulation-key hash validation, and implicit rejection.
- `cryptography/ml_dsa.omg` implements FIPS 204 ML-DSA-65 (`keygen_internal`, `sign`, `verify`, `sign_internal`, `verify_internal`) with strict hint-unpack validation and context-bound Pure ML-DSA signing.

Callers must supply cryptographically secure random bytes from an OS CSPRNG for key-generation seeds, encapsulation randomness, and hedged signing randomness. These implementations have not undergone an independent side-channel or memory-erasure audit.

`cryptography/sha512.omg` provides `digest` for up to 1 MiB and writes 64 bytes. The three-slice helper returns eight words. Base64 `encode` accepts up to 1,024 bytes, a 2,048-byte output buffer, and independent URL alphabet and padding flags. It returns the byte count. For `b64_encode` at an offset, reserve four bytes per three input bytes rounded up, including for an unpadded final group.

## Core integer and float APIs

Import the files that declare the carrier queries and bit conversions.

```omega
use {omega}/language/core/numeric/integer.omg;
use {omega}/language/core/float/float.omg;

machine word_max() -> u32 { |integer|::max::<u32>() }
machine bits(value: f32) -> u32 { |float|::to_bits(value) }
```

The integer file declares `min` and `max`. The float file also declares
`min`, `max`, `epsilon`, `min_positive_normal` and `min_positive_subnormal`.
For example, the source spelling of the single-precision epsilon query is
`|float|::epsilon::<f32>()`.

[Numeric values](../../wiki/spec/language/numeric_values.md#core-integer-and-float-apis)
owns the query, classification and bit-preservation contracts. Float `min` and
`max` are finite endpoints, not smallest-positive values. These are ordinary
checked declarations over authoritative carrier metadata, not compiler-recognized
names, proof shortcuts or implicit provider searches.

[Width-indexed integers](../../wiki/spec/language/numeric_values.md#width-indexed-integers)
include positive static widths beyond machine registers: `u32` abbreviates
`u<32>`. That accepted surface is distinct from implementation coverage. It grants
neither general aggregate bit casts nor a foreign ABI for every width. NaN
constructors taking a payload remain library conveniences.

Numeric implementation and qualification stay with the corresponding tasks in
[TASKS.md](../../TASKS.md). An API declaration is not evidence that every operation
executes on each host.

## Fixed-width SIMD

The [hardware package](hardware/README.md) exposes [x86-64](hardware/x86_64/README.md) and
[AArch64](hardware/aarch64/README.md) instruction wrappers without a dependency
on `system`. For portable vector arithmetic, it provides fixed-width lanes under
`{hardware}/simd/simd.omg` and a four-by-four transpose under
`{hardware}/simd/transpose.omg`.
Loads and stores borrow arrays or slices. For a slice, prove that the full
lane range fits at the requested offset.
[Fixed-width SIMD values](../../wiki/spec/language/simd.md)

## Interning byte keys and indexing dense rows

Import `{omega}/language/core/collections/interner.omg` and
`{omega}/language/core/collections/dense.omg`. Use a distinct marker type
for each ID space. The inline collections have fixed capacities and reach no services.

1. Call `initialize` on an `Interner<Tag, Capacity, Bytes>` with a caller-supplied
   `u64` seed. This clears the index in O(Capacity). Reset discards all IDs
   and may reuse their numbers. It does not erase old key bytes.
2. Feed `intern` byte slices in canonical input order. On `Inserted { id }` the
   pool has copied the bytes and assigned the next zero-based ID. On
   `Found { id }` reuse the existing row. On `Full` the pool
   remains unchanged because the slot or byte limit was reached. Existing keys remain available. Use `lookup`
   for a read-only search and `resolve` to borrow the bytes for a live ID.
3. Use a `Table<Tag, Value, Capacity>` for each column of values. For
   example, `Table<Symbol, u64, 32>` and `Table<Symbol, Metadata, 32>` share
   `Id<Symbol>` when populated in the same order. Rows must support `[copy]`.
   Start with zero live rows and initialized backing, using zero initialization
   when the row type allows it. Append once per new ID. Prove spare capacity
   for `append` and a live index for `get` and `set`. Each takes worst-case
   O(1) time in the row count plus the cost of copying a value.
   Tags distinguish domains. Callers must keep IDs with their originating
   pool and avoid changing the backing fields directly.

Seeded FNV-1a with linear probing suits trusted inputs. Hashing takes time
linear in key length. A search can visit every bucket and compare key bytes
at each occupied slot. Leave spare slots to reduce clustering. The seed
provides no protection against deliberately chosen collisions.

For untrusted input, call `initialize_with_policy` with
`Policy::Keyed { k0, k1 }` and two secret, independently random 64-bit words.
This selects SipHash-2-4. The caller supplies entropy. A public replay key
does not protect against chosen collisions. Neither policy guarantees
worst-case constant-time probing or protection against adaptive attacks.

To grow or rotate keys, call `rebuild_into` with the original interner, an
empty replacement and the desired policy. It checks both storage limits
before rebuilding in ID order. Switch to the replacement
on success and retire the original before appending. Growing two copies
independently can give the same ID different meanings.

To extend a full inline table, use `extend_inline` in
`{omega}/language/core/collections/growing.omg`. Keep the table as the
first page. The new page continues its ID sequence without copying rows.

For move-only rows, use `Page<'storage, Tag, Value>` from
`{omega}/language/core/collections/growing.omg`. Supply a mutable slice of
`Optional<Value>` slots initialized to `None`. Start with `start` and `count`
both zero. Use `append_row` on the last page. Once it fills, call `extend` exactly
once with a fresh slice and keep both pages. The new page starts at the
next ID. Page storage can come from an arena or local arrays. The caller
acquires and releases the backing and keeps track of the pages.

For equal nonzero page sizes, divide the ID index by the page size to
select a page. For variable sizes, find the page whose live range covers
the index. Within a page, `exchange_at` swaps one slot in constant time
and returns its previous contents. Pass `None` to take ownership, then
`Some` to put the row back. Taking a row reserves its ID. Page operations
reach no services. The fixture exercises affine records without `[copy]`.

The [replay tests](../../tests/fixtures/collections/run/interner/replay.omg)
stage worker results by source position before assigning IDs. Run them with
`omega build --compare-tests tests/fixtures/collections/run/interner/build.omg`.

## Allocation and growing collections

See [collection design](../../wiki/development/collections.md) for operation costs,
seed handling and stable ID assignment.

An allocator strategy manages actual backing; a selected allocation service
provides operations. Selecting a provider does not construct or capture a mutable
runtime allocator. Its state, backing, access and lifecycle must still be
established. Explicit arena/pool instances remain ordinary library choices.

A generic `Vec<Element>` owns a live typed run and adjacent vacant spare backing.
Within-capacity operations need not acquire fresh backing or borrow an allocator
instance. Growth accounts for its selected service, failure outcome, live elements
and old/replacement backing. Automatic reclamation must satisfy the ordinary
infallible, terminating, nonblocking and nonsuspending cleanup contract;
otherwise release is explicit.

Use `capacity_for::<Element>(bytes)` from `{system}/vec/vec.omg` to plan backing for
ordinary native elements. It counts whole array elements, including native
padding. Zero-byte elements have a logical limit of 2⁶⁴ − 1. Given a borrowed
`Vec<Element>`, `length` reads its live element count and `capacity` counts whole cells
across its live and spare backing.

Select the bundled `allocation` package for both strategies. Import
`{allocation}/bump/bump.omg` to call `|bump|::open(backing)`.
Import `{allocation}/vec/vec.omg` to call `|vec|::open(backing, capacity)`
for the concrete `u32` vector. Both require an extent carrying the core
`Granted` and `Vacant` domains. The vector takes four bytes per cell and
returns its backing through `|vec|::close(vector)`.
Reconcile the core placeholder and library implementation rather than creating
two meanings of `Vec`. The selected `Allocator` service and qualified
`Allocation` carrier live in `{omega}/language/core/memory/allocator.omg` (replacing
the removed provisional `Arena` file); `EXTENT-LIBRARY-TRANSFORMS` in
[TASKS.md](../../TASKS.md) owns container growth and generic `Vec` reconciliation.

[Collection design](../../wiki/development/collections.md#dense-and-sparse-collections-over-allocated-backing) requires linear elements,
zero-sized elements with cleanup, contained loans, failed growth and rejected
initialization. Complete borrowing, restoration and backing return as one
lifecycle. A scalar push demonstration is not generic acceptance.

## Core indexing

[Core indexing](../../wiki/spec/language/expressions.md#contract-gated-core-operations)
uses sealed primitives declared in `core/collections/indexing.omg` with ordinary
invocation contracts checked by the lowered-form checker (independent bounds-only
admission is retired). Both bracket syntax and direct named calls authenticate
against those catalog declarations and lower directly to Terminal Psi primitives.

The checked `core/collections/slice.omg` helpers (`slice_index` and `slice_range`) are
ordinary library functions that call the same checked bracket operations and
preserve backing loans and consumer contracts.

## Core slice iteration

Import the traversal from the core iteration file and supply a callback for the
element type.

```omega
use {omega}/language/core/collections/iteration.omg;

machine clear_one(command: @mutable Command)
satisfies |iteration|::ElementStep<Command>::apply {
    command.direction = -1;
    command.attack = false;
}

machine clear_commands(commands: @mutable [Command]) terminates {
    |iteration|::for_each::<Command, clear_one>(commands);
}
```

`Command` is the consumer's record. `for_each<Element, Step>` visits elements
front to back and lends each exclusively to the statically selected callback.
An empty view calls nothing. `Element` need not be copyable. The callback must
satisfy the helper's termination, blocking, suspension and crash requirements.
The helper provides no captured context, early stop or runtime dispatch.

The callback's omitted reach is a
[deferred requirement row](../../wiki/spec/language/effects.md#deferred-requirement-reach),
instantiated from the supplied implementation. A service-free requirement writes
`reaches none`, not a bare `reaches` clause. Broader callback behavior follows
[published operational dependencies](../../wiki/spec/language/effects.md#static-callback-operational-dependencies).

Hollow's [input routing](../../samples/programs/gui/dungeon_crawler/engine/control/routing/routing.omg)
is a consumer, not proof that every callback combination runs. Existing callback
and iteration tasks own remaining coverage. Wrappers may use the
[forwarded callback rule](../../wiki/spec/language/generics.md#forwarded-callback-requirements)
rather than repeating the selected helper's complete contract.

## Hosted service reach

A GUI interface selects operations, not their effects. Window management,
presentation, dispatch, global input observation, clocks and execution delay
remain distinct identities. Building an image buffer does not itself present a
surface; polling physical keys can observe global input even after a focus check.

Opaque native bindings retain their admitted behavior. Narrow OS queries and
unrestricted native messages or callbacks need not have the same reach. A row
does not prove that opaque code obeys it or grant physical authority.

A checked body's omitted reach is inferred. A written row is a ceiling and
`reaches none` excludes services. Boundary requirements explicitly state their
row. `Build::audit_service<Trait>(builder)` requests review under the consumer's
own delegated authority; a dependency cannot set that consumer's acceptance.
[Effects](../../wiki/spec/language/effects.md) owns these rules.

## Static interrupt-table validation

The kernel supplies the validator run before table publication. Its
`crashes none` contract makes refusal a Boolean satisfying the selected policy.
A justified `false` prevents publication and returns control; the caller decides
whether refusal is fatal. `true` does not replace materialization or root
admission. The [validation contract](../../wiki/spec/build/hardware_materialization.md#interrupt-table-validation)
keeps the scope's separate crash routes and the validator's termination promise
distinct.

## C record storage

`CLayout<Record> = LayoutStorage<Record, CAbiPolicy<Record>>` is an ordinary transparent alias
in [the core C layout file](core/memory/c_layout.omg). The policy computes offsets, alignment and
trailing padding. Geometry grants no storage, foreign, atomic or access authority.

The scoped consumers are the
[scalar record](../../samples/spec/layouts/c_layout_scalar_record/README.md) and
[explicit nested representation](../../samples/spec/layouts/c_layout_nested_representation/README.md)
examples. Use their actual execution evidence rather than treating the alias
as implementation support for every record or target. The full
[representation contract](../../wiki/spec/layouts/plans.md#representation-applications)
owns the accepted surface.
