# Core, ordinary libraries, and semantic bindings

The file-import root `{omega}/language/core/` ships with the language. The
checker depends on it, its version matches the language version, and two core
versions cannot coexist in one graph. This is explicit semantic coupling, not
an implicit package default.

System has no such privilege: it is an ordinary fetchable package that projects
may replace, split, omit, or retire. Its name, repository, lineage, path,
filenames, and same-spelled declarations grant no compiler authority.
Freestanding programs need no system, and the Build protocol works without it.
The toolchain supplies core, the Build protocol and the explicit
[compiler interfaces](#compiler-libraries) under `{omega}`. Ordinary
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

## Compiler libraries

The toolchain supplies the following version-matched library interfaces
offline in both Build and product contexts. An explicit import selects the
interface from the same verified toolchain as core. Missing or incompatible
interfaces fail selection. Resolution never fetches Git sources or searches
the project for replacements.

| Import | Purpose |
| --- | --- |
| `{omega}/compiler/chi.omg` | Construct and inspect [Chi](../chi/chi.md) in memory and exchange explicit Chi artifacts. |
| `{omega}/compiler/psi.omg` | Inspect [Psi](../terminal-psi/product.md) and exchange portable artifacts under the existing admission rules. |
| `{omega}/compiler/compiler.omg` | Pure (`reaches none`) target, session, diagnostic, and result vocabulary shared with the bundled `compiler` library. |

Pure Chi construction with caller-supplied storage is available under
`reaches none`. A builder-only consumer has no dependency on the compiler,
native backends or runtime loader. In-process compilation (`admit_chi_bytes`,
`compile_chi_to_psi`, `compile_chi_to_psiart`, `compile_chi_to_native`,
`compile_chi_to_provider`) is provided by importing the bundled pure-Omega
`compiler` package (`Source::Bundled { name: "compiler" }`), which requires
only `OsPageMemory` reach and grants no ambient services, provider selections,
installation rights or exemption from Build review. The compiler owns admission
and verification. A builder, serializer or caller cannot mint trusted input by
virtue of its distribution.

## Selecting a bundled package

The standard Omega distribution ships core, Build, and the ordinary source
packages `system`, `hardware`, `allocation` (including the bump strategy and
vector), and `compiler` (the pure-Omega in-process compiler library). A project
can build offline against any bundled package by selecting its declared name in
Build:

```omega
let system: DependencyDescription =
    |dependency|::from_source(Source::Bundled { name: "system" });
_ = |dependency|::add(build, system, @allowed[..]);
```

The Build driver looks up that exact name in the distribution's verified
library bundle. If absent, the driver reports the name and fails; lookup never
fetches from the network or searches project directories.

Registration gives the immediate product its package binding and reach ceiling;
the initial Build starts with core and Build and can explicitly import
the compiler interfaces. A bundled package such as `system` can later
switch to a pinned Git source with the same import alias and ceiling.
The replacement goes through ordinary dependency review.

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
separate binding table or per-project entry-contract override.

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
