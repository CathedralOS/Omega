# Extent authority and mappings

An address is plain data, not authority. Computing or copying an `address`
gives no right to access storage, install a mapping, run code, or transfer
control. Hardware operations require checked authority, complete
compiler-understood operation contracts, or admitted provider commitments with
receipts. Wrappers preserve reach, authority, clobbers, trust, and
installed-root obligations.

An [access-qualified view](access.md) interprets existing authority, retaining
exact backing, policy, independent layout, loan or owned claim, and provider
evidence. A boundary may supply an established view or qualified backing to
establish one. An access plan states demand, not supply; matching numeric
geometry or building a plan never mints `Granted` or device correspondence.

## Qualified geometry

`Extent` is ordinary linear data with runtime `base: address` and
`length: u64`. Its core-owned routed `Granted` domain establishes a live
authority claim. Building an `Extent` with equal fields yields unqualified
data, not a usable resource. Zero-filled storage establishes neither `Granted`
nor a linear debt; `ExtentSlot { Empty | Live(Extent) }` gives a debt-free
empty state.

`Extent` is a core-library customer of the
[general resource mechanisms](content_custody.md#library-resources-and-language-mechanisms),
not a language primitive. This page defines the contracts extent APIs must
express and prove; the carrier name adds no special semantics. Vacant-extent
split, merge, and compatibility rules use ordinary declarations and checked
contracts. Splitting or merging occupied
[typed runs](typed_runs.md#split-and-merge-contracts) also transfers ordered
cell custody through sealed core primitives. OS mapping, allocation, and
reclamation stay in the owning library or provider.

The transparent geometry obligation is
`embed(base) + embed(length) <= address::Bound`, evaluated in unbounded proof
`Int` against the sealed target bound. It is neither wrapping arithmetic nor an
executable Boolean check, and proving it never establishes routed authority.
See [counts and addresses](../language/counts_and_addresses.md).

An extent API must express and preserve its required address-space, rights,
backing, provenance, and lifetime relationships through qualifications,
contracts, boundary evidence, and ordinary ownership and loan rules. Bare
`Granted` or the carrier name implies no undeclared relationships. Physical,
virtual, I/O-port, and provider-defined spaces share one range algebra without
being interchangeable, and rights are established independently. These facts
need not occupy runtime bits while evidence survives every crossing; dynamic
lookup or revocation may use a provider-owned handle.

`ExtentRootProvider::grant` establishes its qualified result at the selected
admitted boundary occurrence; calling a checked adapter directly is not that
crossing. Callers supply geometry; the provider receipt separately admits
stable backing, ownership, and fresh nonduplicating issuance. A fingerprinted
postcondition bounds each call's geometry in the same canonical interval
algebra as the domain's content projection. A result-selected base proves size,
never freshness. There is no proof-only receipt binder.

Program image and initial storage use the same core-owned domain through
[installed program entry](../build/entry_roots.md), not target-owned
substitutes or name recognition. The image and initial-storage arguments to
`ProgramStorageEntry::enter` and the
[returning UEFI entry](../build/uefi_entry.md#returning-application-versus-os-handoff)
must satisfy `Granted::no_wrap` before either fact is imported; rejection
returns all moved bootstrap inputs. The physical entry stack is a separate
execution resource, not source-visible storage. Image sections are borrowed
views beneath the installed image root.

## Conservation and loans

The owner-unique `Content` projection maps `Granted` to normalized half-open
address-space intervals with proof-natural bounds. The one-past endpoint may
equal the address-space bound even though it cannot be represented as an
`address`. [Content conservation](content_custody.md) requires:

```text
parent content = separate(all child content)
```

Split consumes the parent and returns disjoint children covering it exactly;
per-child containment or scalar length sums are insufficient. Merge consumes
inputs and proves the reverse conservation equation, output qualifications, and
all custody/loan obligations. Numeric adjacency proves neither compatible
rights nor shared backing or lifetime; API types, domains, and contracts must
express those rules without an `Extent`-specific common-root test. Checked
operations may combine compatible existing claims without new provider
issuance: different origins alone never force rejection, and equal geometry
grants no authority. Failed consuming operations return every input authority.

Attenuation keeps content while permanently dropping rights; merge cannot
restore discarded write permission. Authority meant to return stays in a
separate claim or loan. Every access proves its full touched interval lies
inside the claim's projection. Conservative underapproximation restricts use;
backing smaller than the declared projection rejects.

Subrange loans are ordinary borrow-carrying values, not cleanup debts. Shared
loans allow shared operations; write-only exclusive loans allow non-observing
replacement; read/write exclusive loans allow mutation. Layout projection,
placed fields, and allocator-private free lists do not split owned authority,
while subranges leaving their parent's ownership domain need a conserved owned
split. [Allocation](allocation.md) stays in library packages.

Exclusive issuance over shared backing requires consistent custody evidence:
delegations separate ranges or explicitly allow shared aliases. Provider-local
ledgers alone never prove cross-provider exclusivity. This issuance rule adds
no blanket common-ancestor restriction on checked claim transformations.

Boot handoff appends classified custody-succession edges without rewriting
backing identity or history. Successors honor preserved delegations.
Reclaimable classes become capacity only after proving no live claim overlaps
them; retained classes stay with the continuing owner; excluded classes stay
unavailable. External classification is admitted; locally tracked range checks
are derived.

Succession consumes transferred issuance authority so the old custodian cannot
reissue those classes, transferring the live ledger and unused capacity. Its
append-only evidence names classification, predecessor, successor, and any
retained custodian.

Destroying placed content returns range authority without releasing it to
firmware or an OS. Implicit provider reclamation must be terminating,
infallible, non-suspending, and nonblocking. Otherwise expose explicit terminal
`release`—and, where policy allows permanent loss, `abandon`. Safety profiles
may reject abandonment; silent drops cannot hide capacity loss.

## Mapping and reclamation

Mapping requires independent source and destination authority; numeric
destinations are hints only. Fixed placement consumes an owned virtual extent;
automatic placement draws from a caller-supplied virtual-space allocator.
Source custody may be owned, shared-borrowed, or exclusive-borrowed, and the
mapped extent keeps that relationship so borrowed sources cannot be reclaimed
while mapped.

A mapping grant binds source/destination spaces, required rights, custody,
mapped facts, and activation/release obligations. Structural validation yields
only a pending mapping with no mapped access; mapped loans exist only after an
exact provider receipt establishes installed translations and activation facts.
Shared source custody cannot expose mutable mapped loans.

Unmapping holds every authority until an exact provider receipt proves stale
translations are released and target completion facts hold, then returns the
reusable destination and any owned source (or ends the source loan). Cross-core
invalidation may require a linear shootdown/quiescence token before reuse, with
its suspension/blocking ceiling visible to callers including interrupt roots.

Reclamation requires exclusive ownership back with no live in-language views;
Omega uses no per-access generation probe, and erased era checks cannot make
asynchronous revocation safe. Forced revocation needs an explicit fallible
provider quiescence/lifecycle protocol. On the program-local side,
`ProgramLocalExtentRegistry::remap` is the checked re-seat leg: it consumes the
stale-revision root extent, refuses while any retained foreign argument pins
the old range, and installs replacement backing only over identical geometry
with no wider rights under a new mapping era.

Owned virtual-to-physical decomposition encodes its association in conserved
content under [related content](content_custody.md#independent-and-related-content):
a union-of-translations mapping projects each contiguous run into a coordinate
space indexed by both address spaces and its exact offset. Separate interval or
quantity conservation cannot preserve that association.

Page tables, translation policy, activation, shootdowns, and teardown belong to
OS/provider packages. Omega owns general authority and checking rules, not
compiler-specific page-table or allocator lifecycle types.
