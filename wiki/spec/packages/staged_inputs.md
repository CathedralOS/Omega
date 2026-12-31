# Package inputs for programmable Build stages

A project declares its direct dependencies in ordinary Omega source. Running
`omega build build.omg` invokes the project's public entry whether the project
is the root or a dependency, so a consumer can build a board package without
knowing which libraries the board uses to configure itself.

The Build driver follows authored successor entries and forwards explicitly
registered package bindings under the
[binding and admission rules](#binding-identity-and-admission).

## Packages available to the initial Build

For `omega build build.omg`, the driver supplies the toolchain's core and Build
libraries by convention and makes the toolchain's
[compiler interfaces](toolchain.md#compiler-libraries) available by explicit
import. The project declares extra packages in its
checked-in Build source. The CLI has no flag to inject a package binding into
the initial Build, though an embedding host may pass incoming bindings
directly. A Build can select a
[bundled dependency](toolchain.md#selecting-a-bundled-package) by package name
regardless of checkout location.

If only the application imports `{system}/console/console.omg`, a single `build.omg`
registers `system` and its allowed reach for the application. If Build code
itself needs `Filesystem::read_all` from `system`, the first entry registers
that package for a successor such as `configure.omg`, which imports it when
compiled with those bindings. Either way, the user runs the same command.

## From source to the next stage

Each stage starts with a frozen source view and caller-supplied package
bindings. A binding maps one admitted package instance to an alias for a
specific use. Generated local files travel through the source view, while
external libraries keep their package identity, import scope, and transitive
dependencies. Acquiring source and registering an alias are separate steps, and
neither grants host services.

For a local project without explicit `--build-input` overrides, the frozen
source view is strictly import-scoped: capture starts at the invoked entry
(`build.omg`, plus `main.omg` when present) and includes only its transitively
imported local `.omg` files and authored local successor entries. The compiler
must never scan, enumerate, or hash unrelated files or sibling directories
outside the entry point's declared import closure—doing so is a security
boundary violation, not an admissible fallback.

Every entry defines its immediate product, which can feed an interpreted Build,
a native executable, or both—each with its own bindings. Below, the board uses
a layout library to configure itself; building the board standalone or as a
firmware dependency runs the same board entry at the same revision.

```omega
// firmware/build.omg
use {omega}/build/dependency.omg;
use {omega}/build/dependencies/providers/git.omg;

machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "firmware" };
    let board: DependencyDescription = |git|::dependency(
        "board", "https://example.org/board.git", "refs/heads/stable",
        "72bc01f59de8a314c60155e8c3b7474b261490fe"
    );
    _ = |dependency|::add(build, board);
}
```

```omega
// board/build.omg
use {omega}/build/dependency.omg;
use {omega}/build/dependencies/providers/git.omg;

machine build(build: @mutable BuildPlan) {
    let layout: DependencyDescription = |git|::dependency(
        "layout", "https://example.org/layout.git", "refs/heads/stable",
        "8e76d2a18f2ecb674b75670ab380aa1cf32f9d44"
    );
    let service_free: [BoundaryServiceReference; 0] = [];
    _ = |dependency|::add(build, layout, @service_free[..]);
    build.product = BuildProduct::InterpretedBuild { entry: "configure.omg" };
}
```

```omega
// board/configure.omg
use {layout}/api.omg as layout;

machine build(build: @mutable BuildPlan) {
    build.product = BuildProduct::Package { name: "board" };
    |layout|::configure_product(build);
}
```

Once the preparing entry returns, the driver runs `configure.omg` with its
`layout` import already resolved. If the board's product also imports that
package, the configuration stage forwards it explicitly:

```omega
// In configure.omg, with use {omega}/build/dependency.omg;
let layout_input: PackageBinding = |dependency|::input(build, "layout");
_ = |dependency|::add(build, layout_input);
```

`input` looks up an alias in the invocation's frozen incoming bindings and
rejects if missing. The returned binding names the admitted package instance,
its frozen source, and its dependency closure; forwarding it keeps that
identity and attenuation without re-fetching. `add` registers the package for
the immediate product with its own checked edge. Siblings see only their own
inputs, and provider selections, network access, process grants, and filesystem
backing stay scoped to each activation.

Simple projects need no preparatory stage. A project may name a preparing file
`build.lock.omg` and invoke it explicitly, but no stage searches for a
neighboring lock or builds through a companion file by convention. A shared
file may write `use {layout}/api.omg as layout;` in both stages: if only the
successor uses `layout`, the preparing stage registers the binding for it,
whereas calling a helper that uses `layout` during preparation requires an
incoming binding in that earlier stage.
[Checked Build stages](../build/scoped_execution.md#checked-build-stages)

## Acquisition and authority

The driver consumes frozen package inputs and their identities; source-specific
resolution lives in libraries. The bundled Git library resolves references,
verifies the commit and tree, and returns an immutable source view under the
[resolver custody rules](resolver_security.md). The package manager and Build tooling share it.

A conventional Git declaration describes a request: a normal build uses the
literal commit, which fixes its verified tree even across independent
subrepositories. Updating a transitive pin in board source produces a new board
revision, and firmware then updates its direct board pin. The tracking
reference tells the updater where to look when asked. A Build author may
instead pick a moving reference or compute a revision, accepting the resulting
variability. Local paths need no authored checksum because snapshotting the
bytes gives the compiler an input identity. Other libraries may define other
source identities; none requires a compiler-wide pin type.

Package-manager fetches use the resolver's authorized resources. If a
preparation stage performs a live fetch itself, its checked reach, network
backing, and grants must allow it: `--allow Network` raises the root ceiling,
and delegated children start offline by default. A verified cached tree at the
requested commit or a caller-supplied frozen tree feeds the next stage without
network access. Resolver credentials stay with the resolver, and the driver
never treats an arbitrary directory plus a revision label as proof that Git
verified those bytes.

## Dependency reach

Every dependency use has a reach ceiling, defaulting to `max_reach: []` (even
for ordinary reach atoms). The checker validates every edge independently—
including two uses of the same instance in different stages—and reports the
failing edge, atom, and reachable call path. Unused exports add no reach. The
consumer specifies `max_reach` as an array of reflected boundary-service
identities. For example, a CRC library registered with `max_reach: []` must
have empty service reach across its checked use and transitive calls through
selected contracts; if `crc32` calls a telemetry helper reaching `NetworkSend`,
the build fails and reports the edge and call path. The checker enforces the
ceiling on the candidate regardless of how the source arrived or which tool
edited it.

Identity, substitution, and parent-closure follow
[ordinary reach](../language/effects.md#declarations). Custom services like
`MotorControl` and concrete applications like `Sensor<17>` are valid.
Registering a service for
[critical audit highlighting](review.md#critical-service-audit-policy) is
independent, and permitting reach grants no capability or provider backing. A
ceiling applies only to code admitted for that use: acquisition, the
dependency's own Build, and its product run in separate contexts, so CRC code
can stay service-free even when fetching its source needed networking.

Two-argument `|dependency|::add(build, checksum)` sets an empty ceiling; a
third positional argument passes a shared view of service references. Both
forms accept a dependency description or a binding from `|dependency|::input`.
A forwarded binding's ceiling must fit within its incoming ceiling.

```omega
let allowed: [BoundaryServiceReference; 1] = [Build::service::<Sensor<17u32>>(build)];
_ = |dependency|::add(build, telemetry, @allowed[..]);
```

`Build::service::<Service>(build)` takes a designated product operand
([product-reference selection](../build/scoped_execution.md#selecting-product-declarations-without-executing-them)),
reflecting the concrete boundary application in the Product's dependency scope
without importing or executing the dependency's code in the Build. A single
Build can therefore register a dependency and state a `max_reach` ceiling naming
that dependency's own boundary service without a separate preparing stage, and
copies preserve its identity. The array has set semantics: admission checks that
transitive reach from this use is a subset of the normalized allowed set.
Updating a source literal leaves the array untouched. Full audits may still
highlight custom critical services even when they fit the edge ceiling.

An update may add new behavior within an existing ceiling; the check answers
whether the candidate meets the current contract. Reporting a historical change
requires a comparable prior result or enough old inputs.

The `Unsafe` family is denied by default in every package and on every
dependency edge. Each product—including a consumer with transitive reach—must
call `Build::enable_unsafe::<Atom>(build)` for every reachable child atom, and
each dependency-edge ceiling bounds its own use. For instance, admitting
`BorrowMutabilityUpgrade` allows upgrading an existing borrow, whereas
switching the dependency to `borrow_mutable_at` requires `RawMemoryRead` and
`RawMemoryWrite`. The compiler reports a missing admission even across
transitive calls, and any reachable foreign call reports `Unsafe` via
`ForeignCodeExecution`.
[Operations, admission and diagnostics](../resources/native_borrows.md)

## Installing and updating

The source-based workflow documents package edits directly: `omega packages`,
`omega packages help add`, and `help update` show how a person or agent edits
Build source. The bundled Git library handles resolution and revision checks,
and custom resolvers can document their own edits. Builds check the edited
source regardless of who wrote it.

To add a dependency, pick the consuming stage, alias, and intended use, then
add the dependency and its reach ceiling there. To update one, find that
declaration, verify the candidate, and replace its revision; if control flow or
repeated sites make the target ambiguous, present the candidate sites and
proposed edit for the author to choose.

The audit tool shows candidate reach by running normal compiler checks on the
resolved tree in the consuming context, or the author can simply edit the pin
and let the next build enforce the same checks. An update can never silently
widen `max_reach` or grant host access, and any install, update, or preview
that runs Build code must admit it before its first effect. Candidate-only
review needs no saved reach or old source: without a baseline, report current
findings with an unknown delta. Audit the chosen occurrence and target,
flagging changes to reachable high-authority code even within its ceiling. A
caller may also request a full-package review. Optional caches never supply
approval.

For example, updating `layout` in the board preparation stage edits the last
argument of `|git|::dependency`. The resolver provides the verified tree, and
the compiler computes candidate reach on request; neither Git syntax nor the
updater decides the reach verdict.

## Binding identity and admission

The target profile names the entry-contract package and declaration, and Build
binds the product's entry machine to that slot. For provider and native
bindings, Build picks the implementation or native locator for the exact
requirement. A host installing an interpreter service names its declaration and
supplies its backing. The compiler checks each selection in its frozen context
and derives its
[semantic binding](toolchain.md#semantic-bindings-in-a-staged-build).
Unattended builds use the same inputs; any missing selection, wrong owner,
incompatible schema, or ambiguous resolution fails at selection.

The invocation supplies restricted grants to the root, and explicit delegation
to a child both grants those bounds and serves as project approval for that
child's use, in both the staged CLI and embedding hosts.
[Restricted Build approval](acceptance.md#restricted-build-acceptance)
Selecting an output authorizes the driver to publish it, and filesystem calls
inside Build use its admitted backing.

The receiver decides whether to load native code and sets any policy for its
physical authority or external premises. Staged builds need no lock
approval for plugins, while loading and entering native code keep the
[Unsafe reach rules](../resources/native_borrows.md#build-admission-and-diagnostics).
A receiver requesting
[component verification](../build/component_publication.md#verified-component-descriptions)
must match the subject and profile and supply any required premises. Ordinary
compilation makes no claim about loader enforcement.
