# Modules, imports, and visibility

A `use` declaration imports one logical source file under a file-local alias
(defaulting to the filename stem). Write `|alias|::name` to reference a
declaration from that file.

<a id="module-header-position"></a>
<a id="directory-namespaces"></a>

## File identity

Within its package, each declaration is identified by its full admitted logical
file path and its declaration identity inside that file. Two files in the same
directory may independently declare the same name. Moving a file between
checkouts leaves its identity unchanged, whereas moving a public declaration to
another logical file changes its public address—keep the public machine at its
published address when delegating to a helper. Files need no module header.

Generated and handwritten files share logical filenames in the package's
[frozen source view](../build/execution.md#generated-source-boundary). No two
source units may occupy the same logical filename in one package and source
context.

## Names and imports

```text
import_decl    := "use" ("{" ROOT "}" "/")? file_path ("as" IDENT)? ";"
file_path      := (component "/")* stem ".omg"
file_qualified := "|" IDENT "|" "::" declaration
```

The compiler resolves a relative `file_path` from the current package root,
even when the importing file lives in a subdirectory. In
`use {geometry}/math/vector.omg as vector;`, the active dependency scope supplies
the root `geometry`; local `geometry/point.omg` and rooted `{geometry}/point.omg` name
different sources. The toolchain provides `{omega}/language/core/` and
the [compiler interfaces](../packages/toolchain.md#compiler-libraries)
in both checked Build and product contexts. For example,
`use {omega}/language/core/proof/foundation.omg as proof;` exposes
`|proof|::Identity` and `|proof|::Type` through an ordinary file-local alias.
The [mathematical foundation declarations](../proofs/mathematical_bindings.md#importing-the-mathematical-foundation)
use the same lookup rule.

Paths must match the slash-separated logical filename exactly. Components may
contain hyphens; empty components, `.`, `..`, absolute host paths, and
directory spellings reject. The filename must end with literal `.omg`, with no
basename search or implied index file. A stem that is not a legal namespace
identifier requires an explicit alias, such as
`use math/asdf-whatever.omg as whatever;`; the compiler never turns hyphens into
underscores. Duplicate aliases in one file reject at the imports and report
both sites. Two distinct aliases for the same file select the same declarations.

Outside `use`, `| IDENT | ::` introduces an imported declaration path in
expressions, types, patterns, contracts, and declaration selectors. Further
static selections such as `|wire|::Packet::Header` follow the chosen
declaration; `@|wire|::Packet` borrows that type. Generic machine calls keep
their ordinary `::<...>` spelling, and fields use dot selection. Existing
compound tokens keep their lexical meaning: write `flags | |wire|::MASK` for
bitwise OR with an imported constant, because `flags||wire|::MASK` lexes as
logical OR and rejects. Likewise, `offset + |limits|::BASE` keeps `+` separate
from `+|`.

An import selects a file without running code or acquiring dependencies. Each
stage resolves only the aliases it needs against its own frozen files and
package bindings. A required target that is missing or names a directory rejects
that stage; a well-formed import unused in a stage may stay unresolved there,
though syntax and duplicate-alias checks still run on every parsed file.

At the end of the build, the compiler warns once for every import unused by any
stage compiled in that invocation, even if its target is missing. A use by a
successor compiling the same declaration counts as used, and issuing the warning
needs no final lookup of the unused target.
[Checked Build stages](../build/scoped_execution.md#checked-build-stages)

At the end of the build, the compiler also warns once for every package-private
top-level declaration (`machine`, `const`, `data`, `domain`) in a
[validation subject](../build/validation_subjects.md) that cannot be reached
from any root declared by the Build—including entries for any declared target,
selected providers, registered tests, Build helpers, contracts, proofs, and
lemmas—even for generic declarations with zero uses. Never warn on `public`
declarations or unselected provider candidates. This warning is advisory only
and never narrows checking or changes a verdict.

Dependency authority depends on context. Build entry and local-helper imports
use build dependencies; product and generated-product imports use product
dependencies. One alias can mean different things in those scopes, with no
fallback. A host library uses its own ordinary edges for implementation code.
[Scoped build execution](../build/scoped_execution.md#two-checked-contexts)
defines these checked contexts; acquiring source alone grants neither scope.
Only designated toolchain
[product-reference operands](../build/scoped_execution.md#selecting-product-declarations-without-executing-them)
resolve product declarations during build execution; host imports, ordinary
calls, and generic helpers do not share that exception.

The [package boundary](../packages/boundaries.md) distinguishes authored
selection from carrying a foreign nominal type through a declared dependency's
API. Carrying a type adds no direct dependency and grants no selection
authority.

### Import scope and exposure

Same-file declarations are directly in scope; every other file, including a
sibling, needs its own `use` and qualifier. A file alias exposes the target
file’s top-level declarations under ordinary visibility: package-private
declarations are visible within their package, while external callers need a
direct dependency and a `public` declaration. Nested declarations keep their own
scope, and a file's imports never become its exports. Importing a file adds no
bare names—not even bare foreign domains. Bare-directory imports, item imports,
and backslash-qualified paths reject.

### Foreign attached declaration paths

Select a foreign domain through the file that declares the attachment:

```omega
use {ui_policy}/screen/rules.omg as screen;
```

Here `|screen|::Point::OnScreen` selects the domain on the carrier resolved in
that declaration's context. Importing only the carrier's file does not expose
domains defined elsewhere. Public visibility and direct-dependency rules apply
to both owners. Naming a domain grants no membership, minting authority, or
representation access, though foreign qualifications may travel across an
interface under [package boundary rules](../packages/boundaries.md).

## Resolution

The compiler resolves an explicit file prefix only against the current file's
import aliases. It resolves a bare name in its lexical role—local and arm
bindings, parameters, same-file declarations, and language-supplied names—and
never searches imported files. Static call position (`name(arguments)`) resolves
only to static machines and `const` callable binders, while runtime
machine-value calls require `invoke`
([invocation](machine_values.md#invocation-storage-and-evidence)); runtime
bindings of callable type cannot share a spelling with a visible same-file or
nested machine ([bindings and arrivals](state_contracts.md#bindings-and-arrivals)).
An import alias may share its spelling with a value, data type, or operation
record: `|math|::clamp`, `math.clamp`, and `math::Member` pick their respective
owners before member lookup, then apply ordinary overload rules within that
owner.

Case members are never found by bare-name lookup. Value position always requires
the carrier-qualified `Type::Case` path, even when an expected type or visible
carrier makes one case obvious. Lexical bindings keep their normal meaning; the
compiler never reinterprets an unresolved single-segment name as a case.

Ambiguous eligible members reject, and diagnostics name the selected owner and
the competing declarations.

### Builtin type names

Builtin type names—the [Boolean family](numeric_values.md#width-indexed-booleans)
(bare `bool` is unsized, and `bool` followed by decimal digits is a family spelling),
`f32`, `f64`, `address`, and the open-ended integer
family (`i`, `u`, and any `i` or `u` followed by decimal digits, valid width or
not, so `u0` is a family spelling and an invalid type)—exist only in the type
role. A value binding with the same spelling never shadows a builtin type, and
no declaration may redefine one. Eligibility depends on the role of the name
being introduced, not its spelling: type declarations cannot use a builtin type
spelling, while value binders, universe-level binders, and file import aliases
may.

| Introduced name | May use a builtin type spelling |
| --- | --- |
| A value: local, machine parameter, field, pattern binding, value constant, generic value binder, machine, named implementation | Yes. It does not affect type lookup. |
| A universe level: a binder declared with `\|proof\|::Level` | Yes. It introduces a name in level expressions. |
| A type: data declaration, trait schema, type alias, generic type binder | No. It would compete with the builtin type, and rejects where it is introduced. |
| A namespace: file import alias | Yes. File prefixes use `\|alias\|::`, so they never compete with bare type names. |

Each use resolves in its syntactic role before any operation is chosen:

- Type annotations, cast targets, and type-qualified paths read the builtin
  type. A literal suffix like `7u32` is lexical and ignores bindings.
- Expression operands read value bindings; a builtin type never stands in for a
  missing value.
- Generic arguments take their role from the declaration's binder: a type binder
  reads a type, `const COUNT: u64` reads a value, and a universe-level argument
  reads a level expression (in `<level: |proof|::Level, Subject: |proof|::Type<level>>`, the
  argument to `|proof|::Type` reads the bound level). Lookup never tries another
  role to make an expression check, and type lookup still enforces integer-family
  spelling and width rules.
- Where an operand could be either (such as a type equality), a value binding
  claims the value role and a type/value mismatch rejects. With a parameter
  named `i32` in scope, `requires Carrier == i32` rejects; the diagnostic names both
  meanings and suggests renaming the parameter or using a type alias.
- A domain head like `domain u32::NonZero` selects the carrier type, whereas a
  static machine call like `u32::play()` can select a supplied operation record
  named `u32` (a scalar type cannot own a machine).
  [Static qualification](#module-and-operation-record-names) defines how
  syntactic role chooses eligible owners.

```omega
machine scaled(i: u32, u8: u16) -> u32 {
    let i1: u64 = 1;          // A value named i1; the type i1 is unaffected.
    let wide: u32 = u8 as u32; // The value u8, cast to the type u32.
    i + wide
}

data u7 { value: u32; }        // Rejected: redefines a builtin type.
trait u32 { }                  // Rejected: introduces a competing type name.
machine i(value: u32) -> u32 { value } // Accepted: a callable value.
```

### Module and operation-record names

File imports use pipes (`|alias|::name`), so an import alias never collides with
a local type, domain, or operation-record parameter of the same name. With
`use audio/play.omg as Audio;`, `|Audio|::play(...)` calls the imported machine,
while `Audio::play(...)` calls the operation on a supplied record named `Audio`.

For `::` without pipes, the compiler filters visible meanings of the prefix by
the syntactic role before looking up the member. In a named machine call, only
owners that can supply a machine are eligible (a data type cannot own a
machine). In a domain test or qualification, the carrier and domain are eligible
in their respective positions.

```omega
use audio/play.omg as Audio;

data Audio { volume: u8; }
domain Audio::Audible requires self.volume > 0;
trait Player { machine play(volume: u8); }

machine preview<const Audio: Player>(track: Audio)
requires track in Audio::Audible
{
    Audio::play(track.volume);   // selects the operation record `const Audio: Player`
    |Audio|::play(track.volume); // selects `play` from the imported file `audio/play.omg`
}
```

Here, `track: Audio` selects the data type, `Audio::Audible` selects its domain,
`Audio::play(...)` selects the operation record, and `|Audio|::play(...)`
selects the imported file. Declared
[domain operators](domains.md#domain-composition-and-operators) stay callable by
name, such as `Small::greater`.

If one owner is eligible, the compiler looks up the member there and reports a
missing member against that owner. If none is eligible, it rejects the use. If
several are eligible, it reports the ambiguous prefix before inspecting member
names, argument types, or result types. Ordinary overload resolution applies to
the selected owner's machines.
[Cases, nested types and attached domains](data_and_literals.md#records-sums-and-nested-declarations)
share their carrier's member namespace.

## Visibility

Independently nameable data, domains, traits, machines, wire schemas, operators,
constants, and complete named conformances are package-private unless marked
`public`. Carrier qualification does not inherit visibility. Fields, cases,
[nested data declarations](data_and_literals.md#records-sums-and-nested-declarations),
and trait requirements instead inherit their semantic owner's visibility. A
data-attached domain head selects its carrier independently and needs authority
to name it. A machine head cannot attach to a data carrier; its argument types
and code-owning namespace resolve independently.

Nested machines are lexical helpers and cannot be exported separately: exporting
an enclosing machine does not export its nested helpers, and qualification
cannot bypass lexical scope. Nesting restricts visibility without affecting data
ownership or adding implicit runtime arguments. See
[nested machines](machines.md#nested-machines-and-identity).

Ranking measures are private proof machinery, so `public measure` rejects; a
public termination guarantee never publishes its implementation's ranking
witness. Requirement-local `as Name` labels have no standalone package
visibility. Public interfaces cannot expose private declarations as
consumer-nameable API. Two limited exceptions exist: an authorized public
conformance may reference private implementation identities without letting
consumers select them directly, and a public domain's
[issuer catalog](../resources/authority.md#private-issuer-routes) (and exact
reader/writer descriptors in its access policy) may reference private trait
requirements or machines visible to the domain's author. That metadata grants
consumers no call, conformance, or private-type selection permission; all other
public signatures and predicates follow ordinary exposure rules.

Omega has no `export` item for re-exporting dependency-owned declarations, and
`export` is not reserved. Use ordinary public wrappers to expose behavior under
the wrapper owner's API. Public lookalikes cannot create compiler intrinsics or
inherit their availability. Publishing proof vocabulary or contracts neither
proves every application nor accepts the assumptions of a bodyless claim.

## Public structural data

Making structural data `public` publishes its field names and shape. Authorized
consumers may read, construct, and update values subject to field types,
invariants, borrowing, and qualification rules, including
[domain-owned read/write policy](domains.md#domain-owned-read-and-write-authority).
Knowing a field name grants no access its qualified type withholds. Those
restrictions are opt-in domain clauses—not field visibility or ambient
privileges for every machine in a file, namespace, or package—and omitting them
adds no restriction beyond ordinary validity, ownership, and authority rules.

Visibility is not confidentiality, unforgeable authority, or an ABI policy.
Omega has no private fields by design: access plans already authorize exact
operations on governed values, so field visibility would duplicate that
machinery while enforcing nothing, and a type's shape is part of its API. A
consumer calling only a type's operations rebuilds without edits when the shape
changes; a consumer selecting a field opts into that dependency. Denying
selection itself is a package-boundary rule: selecting a type's fields, cases,
or conformances requires a direct dependency on the owning package, while
carrying its values does not
([declaration selection](../packages/boundaries.md#exposure-and-declaration-selection)).

Constructing geometry or handle bits creates neither routed authority nor
provider provenance. Confidential state stays in custody outside the observer's
reach. Changing a public shape changes source and API identity; independent
binary compatibility and replacement follow explicit
[component contracts](../build/component_publication.md).
