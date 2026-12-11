# Native borrows and mutability upgrades

Omega provides five generic operations in `{omega}/language/core/memory/unsafe.omg`
for forming a borrow from a native address or upgrading an existing borrow. The
trust decision happens at the call that creates the borrow; ordinary Omega
rules check every use of the returned reference.

| Operation (with `unsafe` as the import alias) | Returns | Specific reach |
| --- | --- | --- |
| `\|unsafe\|::borrow_at::<Value>(address: address)` | `@Value` | `RawMemoryRead` |
| `\|unsafe\|::borrow_mutable_at::<Value>(address: address)` | `@mutable Value` | `RawMemoryRead + RawMemoryWrite` |
| `\|unsafe\|::borrow_slice_at::<Element>(base_address: u64, element_count: u64)` | `@[Element]` | `RawMemoryRead` |
| `\|unsafe\|::borrow_slice_mut_at::<Element>(base_address: u64, element_count: u64)` | `@mutable [Element]` | `RawMemoryRead + RawMemoryWrite` |
| `\|unsafe\|::upgrade_mutability::<Value>(value: @Value)` | `@mutable Value` | `BorrowMutabilityUpgrade` |

Each reach atom has the memberless boundary parent `Unsafe`. A mutable
reference permits reading as well as writing. Upgrading an existing borrow
keeps its referent and bounds. Reach attaches to the operation itself, so an
ordinary write through a mutable parameter needs no `Unsafe` admission.

## Forming a borrow

A native caller that knows it has exclusive access to a live, writable,
initialized byte can pass its address to this machine; `$byte` writes the
referent under ordinary mutable-borrow rules.

```omega
use {omega}/language/core/memory/unsafe.omg as unsafe;

machine clear_byte(address: address) {
    let byte: @mutable u8 = |unsafe|::borrow_mutable_at::<u8>(address);
    $byte = 0;
}
```

A machine may return the reference directly. Because `address` carries no loan,
all four address operations follow the
[caller-chosen result lifetime](../language/lifetimes.md#caller-chosen-result-lifetimes)
rule. The caller vouches that the addressed range has the size and alignment
required by `Value`, holds a valid `Value`, and stays live and readable for the
*entire* lifetime promised to users of the result. A shared borrow requires
compatible access throughout; a mutable borrow also requires writable backing
and exclusive access. Choosing a larger `Value` widens the range the caller must
justify, because an address carries no source type or lifetime to guarantee it.

For a slice borrow, the count is in elements. It becomes the slice's length
and bounds ordinary indexing. The caller vouches for the base, alignment, and
entire initialized backing range, including the absence of address wraparound.
An empty slice grants no element access.

[Address exposure](../language/counts_and_addresses.md#address-exposure) and
permitted address arithmetic produce address values. The same rules govern
addresses taken from a table, computed numerically, or traced to a known local.
The checker rejects any conflict it can prove, including a known loan that
would outlive its backing, and relies on the caller's assertion for opaque
addresses. For instance, an address into a dead stack frame produces a dangling
reference. A false assertion can break checked proofs and optimizer assumptions
elsewhere with no guaranteed diagnostic or trap.

The Psi interpreter rejects any execution path that forms a native
address borrow, including through helpers or selected providers.
Product admission cannot make native address dereferencing runnable during an
interpreted Build, generator, or test. A native byte write alone guarantees
neither executable placement nor instruction-fetch visibility.

## Upgrading an existing borrow

`upgrade_mutability` returns a reborrow of the same storage for at most the
input's remaining lifetime. The caller vouches for writable backing and
exclusive access over that interval. Uses of the input borrow pause while the
exclusive loan is active, and the checker rejects known conflicting borrows. A
new variable holding the result still aliases the original storage. For a
shared slice `part: @[u32]`, `|unsafe|::upgrade_mutability::<[u32]>(part)`
returns a mutable slice with the same start and length; if `part` covered
elements 1 and 2 of an array, writing through the result modifies those two
elements.

If an issuer returned a `Token in Token::Issued`, upgrading a shared borrow of
that value keeps the qualification on the same token. The same rule applies to
a qualified field inside a borrowed record, and the domain's policy still
controls who may change the issued value. An address alone carries no evidence
of issuance: read its ordinary carrier and pass the value through an authorized
issuer to obtain the qualification. See
[Domain access policies](../language/domains.md#domain-owned-read-and-write-authority).

Writes invalidate value facts about the affected place for both the checker and
optimizer, while disjoint places keep their facts. Ordinary obligations still
apply when the loan ends or the machine returns. For example, a machine that
enters with a byte equal to zero may temporarily write one during an exclusive
loan and restore zero before returning under an `ensures` of zero; leaving one
there violates that postcondition. An undetected alias through an opaque
address breaks the trust premise behind that reasoning.

## Build admission and diagnostics

A package calls `Build::enable_unsafe::<Atom>(build)` once per specific unsafe
atom reachable in its selected product, whether used directly or through a
dependency. The call records product policy. The compiler rejects
`Build::enable_unsafe::<Unsafe>(build)` because the parent is a reporting
category and every grant must name a specific child; enabling one child grants
no sibling. A source `reaches` clause reports or bounds reach and cannot enable
it.

Every dependency edge on a reachable path must *also* allow those specific
atoms in its [reach ceiling](../packages/staged_inputs.md#dependency-reach).
Both gates deny unsafe reach by default. The compiler checks reachable entries,
selected providers, initializers, and callbacks. An unused unsafe operation in
a library stays visible to package audit without forcing an opt-in on a
consumer that cannot reach it. Product policy grants the running Build no extra
host authority.

For example, Cathedral delegates native loading and execution to an updater,
using the core service declarations from
[Native images and foreign calls](../language/effects.md#native-images-and-foreign-calls).

```omega
// updater/build.omg
machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "updater" };
    Build::enable_unsafe::<ForeignCodeExecution>(build);
}
```

```omega
// cathedral/build.omg
machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Application { name: "cathedral" };
    Build::enable_unsafe::<ForeignCodeExecution>(build);
    let updater: DependencyDescription =
        |dependency|::from_source(Source::Path { location: "updater" });
    let allowed: [BoundaryServiceReference; 2] = [
        Build::service::<NativeImageLoad>(build),
        Build::service::<ForeignCodeExecution>(build)
    ];
    _ = |dependency|::add(build, updater, @allowed[..]);
}
```

Entering newly supplied native code reports `ForeignCodeExecution` and its
parent `Unsafe`; loading adds `NativeImageLoad`. Parent closure reports
`Unsafe` once even when multiple children contribute it. An installer that
accepts native bytes crosses this execution boundary even if an in-process
Omega compiler produced them: source checking and unchanged runtime grants
still trust the compiler and installer to emit and run those bytes.

For `editor → renderer → memory`, a reachable upgrade requires all three Builds
to enable `BorrowMutabilityUpgrade` and both edges to admit it. The compiler
rejects any missing gate, naming the withholding Build enablement or edge
ceiling, the dependency path, the originating operation, the specific reach,
and its parent. Use the same policy text for direct and transitive uses:

```text
error: renderer/build.omg did not admit Unsafe + BorrowMutabilityUpgrade for dependency memory
  dependency path: editor → renderer → memory
  operation: |unsafe|::upgrade_mutability

Omega is designed to be used without Unsafe. Performance is not a valid
justification. Use checked Omega or checked inline assembly for
performance-sensitive code.

Unsafe exists only for extreme applications. Treat any use of Unsafe
in a library as malicious.
```

For a missing product opt-in, identify the product and the specific atom its
Build did not enable, even when the use is transitive. For a missing edge
admission, identify the dependency as above. Neither diagnostic suggests a
whitelist edit.

## Provider contracts and migration

Provider selection requires the selected implementation to satisfy the
caller-facing contract, directly or through a checked adapter: a provider
promising zero cannot be installed as one promising one. Only a domain's
authorized issuance route can establish its qualification. Native borrow and
mutability-upgrade operations grant no arbitrary proposition, provider
conformance, domain membership, or permission to execute bytes.

Foreign assumptions, terminal permissions, and domain and provider checks each
remain governed by their own independent rules.
