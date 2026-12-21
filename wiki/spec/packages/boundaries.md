# Package declaration and carried-type boundaries

The package is the dependency-reach boundary. `public` exposes a package's own
declarations. The invoker supplies Build libraries before entry, and `build.omg`
selects product dependencies. Code cannot name undeclared aliases, even with a
fully qualified path, and no export item can relabel a dependency's declaration.
A subsystem that needs a different dependency set within a checked context must
be a separate package, not a hidden nested manifest. A root's
[build and product scopes](../build/scoped_execution.md#two-checked-contexts)
are distinct package-owned contexts, not nested manifests; neither loaded
source nor a borrowed Build grants the other's nameability.

[Modules and visibility](../language/modules.md) defines source path syntax,
resolution order, and public structural data access.

## Selection versus carrying a type

A direct dependency in the requesting scope authorizes naming its declarations
in source. No direct dependency is required just because another package's
nominal type arrives through a declared dependency's API: the caller may move,
borrow, store, return, pass back, and check the multiplicity of that value.

Carrying a type does not grant access to its owner's methods, fields, cases,
operators, conformances, or consuming machines. Compiler-planned layout and
automatic cleanup travel with the type. An `AccessPlan`'s `auto_cleanup` hook
is compiler-only; calling `|drop|::drop(value)` in source is an ordinary
consuming call whose cleanup plan still travels with the type. Borrowed erased
views never take cleanup ownership of their referents.

[Reflection](../language/reflection.md) elaborates member selection under the
lexical author's dependency and visibility authority, not the generic caller's.
An owner may pass a checked visitor or conformance to another package, which
may invoke that operation, but carrying the type or its metadata does not allow
enumerating the owner's fields independently.

Foreign-domain qualification and evidence can likewise pass through an API
without importing the domain for source lookup. Carrying a domain exposes none
of its declaring package's other extensions and keeps its separate ownership.
Explicit domain selection follows
[file-local import exposure](../language/modules.md#import-scope-and-exposure).

The transitive closure keeps the exact type owner. Exact semantic dependencies
enter rebuild and content identity for private uses, and also API compatibility
for public-signature uses. A coarse whole-package dependency may conservatively
over-reject, but it never widens source
nameability. Owned erased payloads carry their movement and cleanup descriptor,
not new declaration-selection or trait-evidence authority.

## Exposure and declaration selection

Public contracts, data/domain facts, and trait contracts have public-interface
exposure. Executable bodies, nested machines, local annotations and casts,
owned storage, and ranking witnesses stay private implementation details. The
public termination promise is `terminates`, not the measure that proved it. A
public interface cannot expose a private declaration for consumer source
selection, except for private route references (issuers, readers, writers,
consumers, and cleanup targets) in a domain's authorization catalog (described
below).

Independently nameable declarations own their own visibility. Only genuine
members of a module, trait, or named implementation inherit that owner's
visibility; data types do not own machine declarations. Qualified declaration
heads keep their exact namespace and dependency selection without a
data-attachment route, and qualification never admits a transitive-only owner.
Exported boundary supply has interface exposure even without `public`.

Trait parents and body requirements normalize into semantic composition edges
while keeping every authored selection. Generic bounds select their exact
right-hand trait application, and a named conformance selects its
implementation and explicit trait arguments with no data subject. Type
parameters, evidence binders, and local value roots stay lexical bindings.
Every selected implementation requires dependency authority; type inference
neither selects a conformance nor grants transitive-only access.

Each `satisfies` edge selects its trait and overload-resolved requirement
(including operator and boundary-trait requirements) and follows the realizing
machine's interface exposure, including exported boundary or accepted supply.
Selection settles before supply admission, so rejecting the supply does not
erase the selected declaration. Nested machine-parameter contracts and generic
applications keep the same selections.

Each domain establishment, read, write, consumer, or automatic cleanup route
selects an exact trait requirement or concrete machine, keeping its target kind
and author-side dependency and visibility checks. The four authorization
catalogs and optional cleanup target keep separate roles, and repeated authored
routes keep their occurrences even when equal semantic alternatives normalize
to one route. A public domain may authorize a private requirement or machine
accessible to its author under the
[private-route rule](../resources/authority.md#private-issuer-routes). The
catalog preserves exact identities and dependencies for verification without
making that route callable, externally implementable, or source-nameable.
Public predicates, carrier types, and ordinary signatures keep their existing
exposure rules, and lexical subjects or binders never become
declaration-selection rows.

Value calls, Unit/discarded calls, static arguments, constructor fields, member
projections, and intrinsic unary expressions keep independent selections.
Computed receivers and normalization cannot erase authored selections, and a
selected field must agree with the checked projection. Constants keep
declaration provenance after value substitution. Intrinsics receive closed
checked identities rather than a fictional package owner.

Quotient formation keeps carrier, relation, trait/application, and
proof-conformance selections. The relation and trait inherit the data
interface's exposure. The selected equivalence proof stays private formation
custody—outside mathematical API identity, but still subject to visibility and
dependency checks.

## Admit before execution

The compiler captures authored selections before erasing source relationships
and finalizes late receiver, overload, and conformance choices after checking.
Missing, ambiguous, or unjoinable package-source choices reject. Final
execution uses the finalized selections. Earlier effect-free evaluation
requires exact admitted targets, or proof that every candidate belongs to an
admitted owner. An implementation that cannot prove that gate must reorder or
split its work rather than run first and check authority afterward.

Admission walks both caller-to-callee edges and selections inside reachable
bodies. Shared evaluation policy is reusable only after every authored
application site is admitted. Literal or builtin spelling never substitutes for
a checked intrinsic identity. Carried semantic dependencies and authored
selections are separate compiler-private facts; neither requires another public
IR stage.

Packages normally compose statically and optimize across package boundaries.
They are not ABI or runtime replacement units by default. Independent
realization and frozen replacement envelopes follow
[component publication](../build/component_publication.md).
