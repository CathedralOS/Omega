# Core, ordinary libraries, and semantic bindings

The file-import root `{omega}/language/core/` ships with the language. The
checker depends on it, its version matches the language version, and two core
versions cannot coexist in one graph. This is explicit semantic coupling, not
an implicit package default.

System has no such privilege: it is an ordinary fetchable package that projects
may replace, split, omit, or retire. Its name, repository, lineage, path,
filenames, and same-spelled declarations grant no compiler authority.
Freestanding programs need no system, and the Build protocol works without it.
Package-aware compilation gives a magic toolchain mount only to core; ordinary
libraries use declared dependency edges and package-local imports.

Ownership comes from the resolved graph, not from running a library's build
file. Repeated selection of the same system instance keeps one package owner,
and core keeps its toolchain owner. Neither may collapse onto an anonymous
root's owner or gain authority because a default build supplied it.
[Default builds](../build/declarations.md#default-builds-and-anonymous-owner-identity)
preserve supplied provenance and fall back to content identity only when none
exists.

Core is available in both build and product contexts. Using system in build
code needs a build dependency, product code needs an ordinary dependency, and
using both needs both edges. Neither edge grants ambient host services or makes
host and target type instances interchangeable. See
[dependency scopes](../build/scoped_execution.md#two-checked-contexts).

## Selecting a bundled package

The standard Omega distribution ships core, Build, and the ordinary source
packages `system`, `allocation`, and `allocation_bump` (which supplies the bump
strategy independently of the vector). A project can build offline against any
bundled package by selecting its declared name in Build:

```omega
let system: DependencyDescription =
    |dependency|::from_source(Source::Bundled { name: "system" });
_ = |dependency|::add(build, system, @allowed[..]);
```

The Build driver looks up that exact name in the distribution's verified
library bundle. If absent, the driver reports the name and fails; lookup never
fetches from the network or searches project directories.

Registration gives the immediate product its package binding and reach ceiling;
the initial Build still starts with core and Build. Switching later to a pinned
Git source can keep the same import alias and ceiling, with the new source
going through ordinary dependency review.

## Semantic bindings in a staged Build

Each compiler role takes its identity from the owning selection: the target
profile designates the entry contract, a selected provider plan fixes the
provider and requirement it satisfies, an installed host service identifies the
declaration it backs, and native imports use the requirement, target, and
locator from `Build::bind_native`.

The compiler checks the package instance, declaration, and normalized schema in
the frozen occurrence, plus the selected provider plan when required. Derived
identities travel with that occurrence, and reuse requires all inputs to match.
Missing, stale, ambiguous, or mismatched selections reject; a same-named
declaration in another package cannot fill the role. The staged workflow has no
separate binding table or per-project entry-contract override. The
[version 4 lock](locks.md) records the earlier acceptance route.

Recognizing a host declaration grants no access to a clock, filesystem, or
other resource; execution uses the provider and backing installed for that
invocation.

Declaration visibility works the same inside core and ordinary libraries.
Source-facing float namespaces, formats, meanings, and operators are public
because their declarations mark them public. The two primitive-to-proof
projections stay private compiler-sealed operations; public float contracts may
cite only those exact toolchain declarations, never same-spelled user
replacements.

The compiler owns primitive identities, and the toolchain designates exact core
owners for their canonical operator families. That permits checked `machine +`
bodies in authorized core code without making every core machine a compiler
primitive. Bodyless supply needs a separate closed-catalog entry. Ordinary
packages may define domain-specific arithmetic over primitive carriers, never
inject operations into a primitive's unqualified closed family. See
[operator supply and ownership](../language/expressions.md#executable-supply).

Package-aware compilation never inherits standalone library provenance.
