# Validation subjects

Named decision: `validation-subjects`, ratified 2026-11-08.
Registration-handle and explicit package-root rules completed 2026-11-12.

A check validates every declaration in its subject packages plus the full
semantic dependency closure those declarations require, either freshly or by
[exact-key reuse of a dependency slice](#what-this-rule-does-not-do). Anything
outside that set is not covered. A passing check therefore guarantees that every
subject declaration and every declaration it depends on is valid.

## Subjects

The request decides the subject set, not where source lives:

| Request | Subjects |
| --- | --- |
| Check or build an application or package | That package |
| Check a workspace with no member named | Every declared member |
| Build or check one workspace member | That member |
| Admit, update or audit a package revision | That revision |
| Any of the above with `Build::validate` rows | The product plus each selected dependency in its checking context |

Being toolchain-bundled, vendored, in-workspace, or editable never makes a
package a subject. A dependency stays a dependency.

## Closure

The closure starts from every declaration of every subject (including unused
ones), the Build and preparation entries executed, the product entries, and the
obligations of Build selections. From there it follows calls, callable values,
callbacks, initialization and cleanup, types and invariants, contracts, proofs
and lemmas, selected conformances with their operations and laws, layouts, and
target bindings. An unused subject declaration depending on an invalid
dependency declaration fails the check.

Target obligations match what Build selections commit to: every declared target
row demands its selected closure—including helpers and callbacks—under
[provider selection](provider_selection.md#build-owned-target-selection).
Sharing a target directory creates no dependency.

## Orchestration

The subject set is request data and survives internal re-rooting. Running a
dependency's Build demands only that Build's closure and never promotes the
dependency to a subject. Generated source belongs to its owning package and
enters checking the same way.

The compiler saves work through scheduling: build the declaration environment
needed for name resolution first, then check demanded declarations and add
dependencies as checking discovers them. Deferred bodies stay in name
resolution, so deferral cannot hide overloads, mask ambiguities, or change what
a name means. Demanded declarations receive every normal check—generic bodies
under their requirements, selected conformances with their laws, lemmas with
valid evidence. Closure completeness is mandatory: no fact used to accept a
product may come from an unchecked declaration.

## Build::validate

`Build::validate(builder: @mutable BuildPlan, dependency: @DependencyRegistration)`
borrows an exact dependency registration and requests a full-package check. It
does no alias-string lookup and adds no dependency-identifier syntax. Both
directly registered product libraries and incoming Build libraries are eligible
in their own checking contexts.

For a caller-supplied Build library, pass the `PackageBinding` returned by
`|dependency|::input` in this activation:

```omega
let generator: PackageBinding = |dependency|::input(builder, "layout");
Build::validate(builder, @generator);
```

This requests a full check of the incoming library in its Build-host context,
keeping its reach ceiling and adding no Product dependency or import. A binding
from another or expired activation is invalid. For a library registered by this
Build, pass its registration:

```omega
use {omega}/build/dependency.omg;

machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    let mutable description: DependencyDescription = |dependency|::from_source(Source::Path { location: "producer" });
    |dependency|::with_alias(@mutable description, "producer");
    let registered: DependencyRegistration = Build::dependency(builder, description);
    Build::validate(builder, @registered);
    Build::bind(builder, linux_x86_64::ProgramEntry, main);
}
```

A registration is an immutable handle to one coordinator registration in its
owning Build activation, including its Build/Product purpose scope. It carries
real registration identity through the opaque Build-handle mechanism rather than
variable names, empty records, or an independently constructed `{}`. Matching
aliases across purpose scopes do not merge registrations. The
[dependency registration](scoped_execution.md#dependency-declarations-and-binding)
identifies the validation subject, and copies keep that identity. Handles from
another or expired activation are invalid, and holding a handle grants no host
authority.

A root helper may borrow the root's `Build` and registration to add a request;
a dependency's activation cannot widen its consumer's set. `Build::validate`
only widens the subject set—it neither prepares or runs the dependency
immediately nor launches a nested compile inside Build. Ordinary preparation and
checking satisfy the request before completion. A registration names what to
check; possessing it records no result and grants no provider, filesystem, or
trust authority.

Repeated requests are idempotent for the same resolved immutable dependency
instance and checking context (including purpose and execution profile/target),
not just the same alias, path, or source revision. When Build finishes, retain
the resolved subject identity rather than a transient coordinator handle.
Transitive dependencies still enter only through their demanded semantic
closure; validating one dependency never promotes every transitive dependency to
a full-package subject. Select a directly registered dependency or incoming
Build binding to check it in full. Check reports list their subjects and
contexts.

## Explicit package roots

An explicit check request can target a bundled package directly:

```bash
omega --check source/library/core/main.omg
omega --check source/library/system/main.omg
omega --check source/library/allocation/main.omg
```

Recognize the package's existing owner, immutable source revision, and
dependencies without reimporting its files into a new application, minting a
second core identity, or inferring toolchain privilege from a directory name.
`system` and `allocation` use ordinary package-root checking even when shipped
with the compiler.

For core, narrowly admit the explicitly selected toolchain package as the
validation subject while keeping its toolchain owner and compiler-owned
declaration rules. Other root/source isolation checks stay active; checking core
neither installs, approves, nor selects replacement toolchain primitives. The
current overlap guard receives only the core subtree, not the whole library
bundle—do not generalize this into special bundled-package kinds or unsupported
claims about `system`/`allocation` overlap.

`Build::validate` has no magic `"core"` alias: Builds request checks via exact
registrations or incoming bindings, while direct package checks select the
package as their root. The
[ordinary-library boundary](declarations.md#ordinary-library-packages) separates
distribution from package ownership and compiler custody.

## Admission and release

A package revision is checked in full whenever it is a subject: during its own
development, in a workspace check, and during project admission, update, or
audit. Full-package validation covers every declaration in the revision and its
obligations, including unused ones; an invalid declaration is a validation
failure, not an acceptance option. Admission checks only the revision being
admitted—editing a consumer never promotes unchanged dependencies to subjects.
A sample corpus is not a full-package check. Release validation checks each
bundled library as a subject through the ordinary package-root route (with the
narrow core rule above). This validates declarations and obligations without
running every declaration or treating compiler-realized primitives as ordinary
source bodies; primitive realization rules still apply.

## What this rule does not do

Consumers check every dependency declaration they need; full-package checks are
a claim about the library, not a substitute for consumer checking. One reuse is
permitted: a dependency slice's checked result may be cached on local disk and
reloaded when its key matches exactly. The key binds the exact dependency
sources and declarations in and required by the slice, the producing compiler's
identity, and the target. Any key mismatch, unreadable entry, or invalid entry
forces a fresh check—partial matches never reuse results, and the consumer's own
package is never reused. Editing a dependency file invalidates only slices that
contain or depend on it; changing compiler identity invalidates every entry.
Obligations tied to Build provider or target selections stay outside cached
slices and are re-checked on every compile. `--verify` withholds trust
acceptance and re-verifies under pinned sources without widening subjects.
Optimizations alter realization, never which declarations a check covers. No
option narrows a subject below its full declaration set.
