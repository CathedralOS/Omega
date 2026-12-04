# Build staging, dependency scopes, and capabilities

Named decision: `staged-build-capability-attenuation`, settled 2026-10-28.

This page defines checked stages, dependency scopes, delegated execution
capabilities, and product handoff for ordinary Omega Builds without adding a
second build language. API role names and schematic examples here do not fix
wire formats.

## Contract summary

| Question | Required behavior |
| --- | --- |
| One builder or two? | One `Build`; individual operations enforce scope and authority. |
| Build-only code? | The caller supplies Build libraries before entry; the running Build registers libraries for its product. |
| Reference target code from a host build? | Designated product operands plus qualified non-callable product descriptions; no general host import of target code. |
| Filesystem? | Ordinary filesystem contracts with explicit backing; parents may delegate read-only, subtree, snapshot, or copy-on-write views. |
| Extra host access? | Explicit invocation grants and independently accepted authority—never a build-only input registry or import side effect. |
| Build failure? | Checked local errors, linear required outputs, sticky explicit failure, and no new result set after interruption or failed checks. |
| Artifact-only application? | One interpreted Build request, at least one completed artifact, and no executable root or provider selections. |
| May a Build use code it wrote for the Product? | The next compilation may import that file; the current activation cannot execute it or inspect its unfinished executable. |

The sections below give the full rules, and the comparison section explains why
the compiler owns these boundaries while packages own application-specific work.

## Problem and scope

A Build should import a third-party helper without exposing that package to
application source, compiling it for the application's target, or giving it
ambient host access. The helper reads explicit inputs, computes in ordinary
Omega, and returns data or writes private staged artifacts.

Runtime reachability never replaces a checked dependency boundary: a build-only
library must not become product-nameable just because acquisition fetched it. A
scoped real-host filesystem is not an isolated virtual snapshot, and
transitional implementations must distinguish the two.

One ordinary Build activation combines four mechanisms:

1. Separate library inputs for the Build program and dependency requests for its
   product.
2. Caller-installed filesystem and service providers under ordinary static or
   dynamic selection—being root grants no authority; the invocation supplies
   backing.
3. Explicit product-description selection without running target code.
4. Generic required-output publication (including artifact-only builds) with no
   compiler knowledge of package artifact formats or policy algorithms.

Generators write files into their supplied filesystem for the next stage to
import, and Build helpers may use reflection when their algorithms need it.

## Existing owners

Extend these existing contracts rather than adding parallel acquisition,
evaluation, or evidence systems:

- [Build declarations](declarations.md): root role, package ID, product
  dependency requests, and supplied Build libraries.
- [Build execution](execution.md): admission before effects, frozen Product
  source views, dependency build outputs, and observation custody.
- [Modules](../language/modules.md) and
  [package boundaries](../packages/boundaries.md): authored names, public
  visibility, and carrying foreign types.
- [Configuration](configuration.md): exact-target evaluation and result ID.
- [Package acceptance](../packages/acceptance.md): independently accepted
  policy, immutable dependencies, and separation from resolver authority.
- [Component publication](component_publication.md): complete component
  interfaces and installation rules.

## Dependency declarations and binding

The
[staged package input contract](../packages/staged_inputs.md#from-source-to-the-next-stage)
explains how a preparing stage supplies libraries to a successor Build and how
product registration differs. Stages obey the same fixed-import and filesystem
rules as other compilations.

The invoker supplies external package bindings for the root Build, and each
parent supplies bindings for its child Builds when configuring their requests.
Every child gets its own scope: supplying a library grants no host access and
adds nothing to the child's product. Local files use package-relative imports;
external files use the alias supplied for that Build. Given alias `layout`, a
helper can call that library immediately:

```omega
use {layout}/api.omg as layout;

machine configure(builder: @mutable BuildPlan) {
    |layout|::configure_product(builder);
}
```

Passing `builder` delegates plan access; a generator that only reads a template
and writes a file can take just those inputs and its writer.

`Build::dependency` registers a product library and may be called conditionally.
Registration fixes source, alias, and delegated context before scheduling. Its
`DependencyRegistration` is a copyable immutable handle to that request in this
activation, borrowable for [validation](validation_subjects.md#buildvalidate),
expiring with the activation. Creating a description or copying its receipt
grants no acquisition, host access, or execution authority. Duplicate aliases in
one purpose scope reject.

## Checked Build stages

The compiler resolves a file-scoped `use` when needed to check the selected
stage, checking the entry, called helpers, and their types and contracts against
that stage's frozen inputs. Any missing file or package binding fails before the
Build runs—even inside a conditional branch. Selecting a successor schedules a
separate compilation with its own inputs. Build and Product checking follow the
same rule on every engine.

For example, if a shared file writes `use parser.omg as parser;` and only the
successor calls `|parser|::parse`, the preparing Build can run while
`parser.omg` is absent and generate it. At handoff, the driver freezes the
successor's source view, where the successor resolves the alias even when
recompiling the shared file. Calling `|parser|::parse` in the preparing Build
would require `parser.omg` before any write. For the end-of-build warning, see
[module imports](../language/modules.md#names-and-imports).

A checked Build may suspend for ordinary work: resuming keeps its program, live
values, storage, borrows, and pending obligations and runs each initializer
once. Wake-up never adds imports or compiles more Build code. On return, the
driver joins outstanding product requests; failure blocks publication, while
earlier authorized external effects have no automatic rollback.

Authorized live replacement routes through an existing
[component requirement](component_publication.md#provider-slots-and-era-entry)
without adding imports or widening Build authority.

Builds may span multiple local source files, but only the selected root owns its
role and product dependencies—imported helpers neither become build roots nor
gain declaration authority. Importing another package's build entry stays
forbidden; share ordinary public library code, not another activation's root or
builder state.

## Two checked contexts

| Occurrence | Selectable dependency code | Execution context |
| --- | --- | --- |
| Build entry and transitive helpers | Package-local Build sources, core, and libraries supplied for this invocation | Admitted build evaluator on the host |
| Product source and its generated source | Package-local product sources, core, and ordinary dependencies | Selected product target |

Core's toolchain vocabulary is always available. System is an ordinary package:
build-only use needs a build dependency, product use needs an ordinary
dependency, and both need both edges—import spelling grants no exception or host
authority. A build dependency's ordinary dependencies enter the host/build graph
rather than the consuming product graph, while its own build dependencies belong
to its separate build activation. Cycle detection spans all role-specific build
and artifact prerequisites so splitting scopes cannot hide scheduling cycles.

Source bytes may be fetched once, but checked instances, aliases, target
choices, provider selections, generated bundles, and evaluation results never
share identity just because bytes match. Reuse and admission keys bind package
instance, purpose (build or product), host/evaluator and target facts,
dependencies, inputs, and policy—never reusing host configuration or provider
plans as target evidence. Helpers may receive the intended product target as
data without running as target-native code.

Here host means the admitted build execution profile, not the compiler process's
OS. Product targets form the compilation's realization set, none of which the
Build observes ([multi-target compilation](configuration.md#multi-target-compilation)).
Build helpers and their ordinary dependencies check against the execution
profile, and any build invocation a helper requires targets that profile rather
than the consuming application's target unless passed explicitly—so a macOS
generator for a Windows app never picks Windows filesystem implementations for
itself.

Model scheduling nodes as `(package instance, purpose, execution profile, requested product target, delegated execution context)`,
omitting inapplicable coordinates. The context includes selected providers,
granted backing/views, admitted source and filesystem observations,
configuration, and grant policy—never mutable object addresses or alias
spellings. Distinct delegated contexts may run the same package separately
without sharing a global input map or unioning grants. Product nodes wait for
their build output and product dependencies; build nodes wait for host helpers
and captured inputs. Helper libraries use their ordinary dependencies in the
host context rather than exposing build-only edges. Reject cycles in the known
prerequisite graph before running affected nodes, and because requests are
runtime effects, reject any newly closed cycle before installing a binding and
again at the final join. Build code cannot break a cycle via static alias
lookups, implicit compiler calls, or the current product's unfinished output.

Local files imported in both contexts check separately against each context's
dependencies and authority—filenames like `build_support.omg` grant no trust,
and a shared file importing a build-only alias fails in the product context.
Compiler-issued Build types stay nameable by authorized build helpers without
leaking build authority into product code or colliding with application types.

Build-only packages enter build provenance and reproducibility without becoming
runtime code, product imports, or runtime providers. Generated source referring
to one still needs an ordinary product dependency, and generated bytes keep
their build-library origin even when the final program drops that runtime
dependency.

Invokers supply Build libraries and Builds declare product libraries; locks
missing dependency purposes must be regenerated. Build and product edges may
reuse aliases, and acquisitions reuse only after exact identity checks. Missing
edges report the requesting site, scope, and supplying declaration.

## Selecting product declarations without executing them

Build code must bind product entries and providers even though product-only code
is not a host library. Ordinary imports, calls, and generics in build helpers
always resolve in the build context and never fall back to product names.
Instead, a small set of toolchain ops take designated product operands:

```omega
// Imports for the designated product operands in this example.
use {platform}/entry.omg as abi;
use main.omg as app;

Build::bind(builder, |abi|::ProgramEntry, |app|::start);
Build::bind_native::<WindowsAudioPlaybackIo::c_play_sound>(builder, windows_x86_64, native_locator);
Build::select_provider::<|abi|::Console, TestConsole>(builder);
_ = builder.tests.group::<Tests::memory>();
```

Only those declaration-reference operands resolve in the product context, using
the site's package authority, exact target, and expected slot/requirement
signature. `bind_native` and `select_provider` run as admitted Build ops without
running any product receiver, body, initializer, or provider. User-defined
same-named helpers get no special resolution. This extends the
"selection is not invocation" rule rather than adding syntax quotation or call
exceptions.

`Build::bind_native`'s requirement argument is a designated product reference,
while its target and locator are ordinary Build data with inferred byte lengths.
It records package-local intent against the finished checked product without
importing or running product code or installing a Build-host provider, replacing
source `via` and forwarding declarations under
[foreign bindings](foreign_bindings.md#build-owned-native-binding).

[Test-group registration](testing.md#registration-and-discovery) selects one
exact product requirement; test products choose providers via
`Build::select_provider`, and the runner discovers checked local satisfiers,
admits their execution authority, and invokes them—adding no private-symbol
enumeration API to build helpers.

For reusable helpers, the Build facet exposes typed owned descriptions—
`ProductEntryRef`, `ProductProviderRef`, and `ProductTypeSchema`—rather than one
untyped handle. Fallible queries like `builder.declarations.entry(path, slot)`
resolve a logical product path under the query author's visibility and product
dependency scope, binding one exact declaration/application and target or
reporting missing, inaccessible, ambiguous, or incompatible results. Strings are
locators, not authority or overload IDs; signature checking selects or rejects
rather than picking the first matching name. Reading a description runs nothing,
and callers should pass already selected descriptions instead of their whole
selection capability.

Descriptions hold exact semantic IDs and allowed ops—never raw compiler indices
or native pointers—and cannot be called, converted to host types, used to forge
service grants, or passed as static machine arguments. Product schemas can be
inspected as data without turning host reflection into accidental target-layout
evaluation: geometry requires an already validated target layout, rejecting as a
phase dependency if it depends on this build's unfinished choices. Matching
names never make product and host type IDs interchangeable.

Query authority is lexical, like reflection: passing Build to a foreign helper
delegates operational methods, not visibility into the caller's private items.
An owner can select its private entry and pass that restricted reference for
binding without letting helpers enumerate sibling privates. Provenance binds
author, purpose, source checkpoint, target, and role; final root/provider
admission rechecks compatibility against the completed product without
rediscovering by name.

These descriptions use ordinary data with compiler-established qualifications
and role ops, not three new language type kinds. Deserializing fields or copying
keys never mints a qualifier. Owned descriptions can be stored as data, while
applying them requires the matching live Build occurrence and target; durable
results keep selected IDs, never an escaping build capability.

Designated static product operands resolve file-import roots and logical names
in the product context—selecting a host item with the same spelling grants no
product access. Helper packages can select only product owners in their own
authorized dependency scope and the supplied product frontier; borrowing Build
never grants access to the consumer's aliases or private items (unbound helpers
receive the owner's selected reference instead). This keeps cross-stage lookup
explicit even when one alias names different host and product packages.

Queries see only the frozen authored product frontier and admitted dependency
artifacts—files generated by this activation cannot supply new code or
descriptions to the running Build, though handwritten Product files may import
them in the next compilation. Reject any query whose signature depends on its
own build result with the participating phases rather than an empty schema.
Final authority closure and admission still run post-generation, so early
descriptions never certify a complete component.

This boundary stays narrower than compiling all product code as a second host
library, adding a global `product::` namespace, or exposing mutable compiler
state. The compiler owns cross-stage identity and scope enforcement; libraries
own algorithms over returned data.

## Inputs and default filesystem

The CLI or embedding host starts each Build with a selected filesystem provider
and view—by default, the exact read-only package snapshot plus private bounded
writable storage. Parents may pass a different view when registering a child.
Children call their ordinary filesystem library through the installed provider,
and their Build entry takes only the mutable Build plan; helpers may still take
narrower views, readers, or writers.

The host binds backing before entry, so concurrent Builds calling the same op
can read different bytes at the same path. Real host directories require an
explicit caller grant—neither copied paths nor accepted package requests open
the host filesystem.

The public library covers reads/writes, streaming, directory listing/metadata,
namespace ops, restricted subtrees, read-only views/snapshots, private or
copy-on-write overlays, mounts, change inspection, and checked apply/export.
The selected contract fixes supported ops; unsupported ops return Unsupported
rather than falling back. These are library features, not compiler-injected I/O
object kinds or a second filesystem instruction language.

Parents attenuate and attach backing before child admission. A restricted
provider may declare the same abstract reach as a real one without gaining real
backing or host authority. Admission covers the full executable closure, so
children cannot escape by importing another filesystem package, picking an
unprovided raw host provider, forging handles, or grabbing the parent's builder.
Live networking obeys the same rule under
[Build network grants](#live-networking-in-a-build).

"Virtual filesystem" defines observable isolation, not mandatory RAM storage:
implementations may use memory or confined disk as long as paths, metadata, I/O,
and errors match the contract. Unsupported ops return checked errors—no-op
filesystems must never report successful writes or invent empty files. Path
traversal, implicit symlink following, and forged handles must never escape
delegated views, and disk-backed providers must stay inside their grant even if
host pathnames change mid-operation (with host isolation where needed).

Package inputs come from the captured source inventory with no implicit reads of
parent folders or live host files; secrets included in that inventory are
readable input, not hidden by name. Extra files are captured beforehand with
pinned bytes and metadata—reopening a modified host path cannot supply the same
immutable input.

Code generators take explicit bytes, views, or narrow writers as ordinary
arguments rather than configuring Build via a hidden input registry. The
compiler owns dependency admission, source ownership, checked stages, resource
accounting, and publication; libraries own filesystem logic and attenuation.

Copy-on-write overlays provide read-your-own-writes without mutating their base.
Changesets record additions, edits, and deletions relative to an exact base;
applying them is a separate destination-authorized op checking containment,
permissions, and conflicts, never an implicit host commit. Choosing the next
stage's source view, publishing artifacts, and exporting files are separate
actions; failure discards unpublished overlays while already-performed host
effects remain visible.

The profile below defines deterministic snapshot/staging libraries—other
backings need not mimic it and instead report their actual contract and
observations.

### Snapshot and staging protocol

Paths are exact UTF-8 relative paths with `/` separators, case-sensitive byte
comparison, and no Unicode normalization; empty interior segments, `.`, `..`,
absolute paths, backslashes, NULs, and drive prefixes reject. Capabilities pick
roots rather than path strings. Names that cannot be captured losslessly fail
capture instead of silently renaming or case-folding; disk-backed snapshots must
preserve logical distinctions regardless of host rules or refuse before
execution. Host checkout paths and directory iteration order are unobservable.

| Operation | Snapshot behavior | Private staging behavior |
| --- | --- | --- |
| `lookup` | Return exact entry kind or `NotFound`, without following a final symlink. | Same over the current private tree. |
| `list` | Immediate children sorted by unsigned UTF-8 name bytes, with kinds; no recursive walk. | Stable listing of the tree at that call. |
| `open` / read at byte offset | Regular files only; exact bytes, EOF at length, `InvalidRange` past length or on overflow. | Sealed files open as immutable views. |
| `metadata` | Kind and byte length for files; target byte length for links. No timestamps, inodes, uids, ACLs, host modes, or device IDs. | Same logical metadata; no host clock or allocator address. |
| `read_link` | Exact captured target bytes as inert data. | Link creation unsupported in v1 staging. |
| `create` / write / seal | `Denied`; no source mutation. | Exclusive fresh file, single writer, bounded append, then immutable bytes; existing paths and open-handle conflicts reject. |
| `mkdir` | `Denied`. | Explicit directory creation; existing directories succeed idempotently, file collisions error. |

Reads take unsigned offset and length, returning `min(requested, file_length - offset)`
bytes: offset at length yields EOF, past length yields `InvalidRange`, and zero
length yields empty bytes only at valid offsets—unaffected by host short reads
or timestamps. Directory metadata carries only kind; child counts come from
bounded listings, never fabricated byte lengths. Unsealed staging files appear
as files but reject `open` with `InvalidState`, not `NotFound`.

No operation traverses symlinks implicitly (including intermediate components);
helpers may inspect relative targets as data and issue new calls under the same
capability without escaping. Captured hard links appear as independent immutable
files with no shared host inode. Live special files (sockets, devices, FIFOs)
cannot be captured as readable source. This default protocol excludes cwd, env,
locale, wall clocks, host RNG seeds, file locks, mmap, process launch, and
networking—adapters must report unsupported ops rather than faking timestamps or
no-op I/O.

Core errors are `InvalidPath`, `NotFound`, `WrongKind`, `AlreadyExists`,
`Denied`, `SymlinkTraversal`, `InvalidRange`, `InvalidState`, and `Unsupported`
with operation and logical path (semantic cases, not wire numbers). Resource
exhaustion aborts the activation unsuccessfully so code cannot catch it and vary
outputs by host memory pressure. Backing-store failures are executor failures,
never `NotFound`, EOF, or cacheable observations. Denied reads need not reveal
whether outside host objects exist.

Limits cap input/output bytes, file count, path bytes, traversal work,
diagnostics, temp storage, and computation (re-reading immutable files still
spends sponsor work budget). Append overflow rejects before writing. Sealing
consumes the sole writer and freezes its bytes—sealed files cannot reopen for
write, rename, delete, or overwrite, and v1 staging has no hard links or
overwrites. Helpers can drop scratch custody, while completed outputs keep their
immutable blobs independently until disposition. Parallel helpers need disjoint
writer custody and deterministic publication; v1 needs no concurrent filesystem.

Source capture runs before authored Build code: immutable resolver inventories
feed dependencies, while local roots use an explicit invocation inventory
instead of exposing the whole working directory. Inventories keep
[project-control exclusions](../packages/locks.md#source-and-control-state), and
acceptance state loads separately. Selected subtrees include every admitted file
(including secrets—ignore files are not security boundaries). Required source
files must be included; extra assets list exact paths or subtrees rather than
running dependency scanners with host authority. Inventories commit directory
membership, missing declared inputs, link bytes, and file bytes: absent required
entries fail capture, optional entries record absence, and concurrent file edits
fail capture rather than producing a misattributed snapshot. Tools may assemble
capture requests under user authority, while downloaded build code cannot widen
them.

### Delegated files and configuration

Pass extra files or configuration as ordinary values or explicit filesystem
capabilities—no public BuildInputs/BuildSource registry is needed. Capture and
exact inventory retention stay internal to reproducible observations rather than
string-to-host-access APIs. Missing files and denied calls return the selected
filesystem's checked error with no broader fallback.

### Supplying a filesystem to a child Build

A parent attaches a child filesystem with `|dependency|::with_filesystem` before
calling `Build::dependency`. The registration stores the implementation and
backing, which the driver installs before entering the child's
[Build machine](declarations.md#project-role); missing or incompatible bindings
block entry, preserving `per-child-filesystem-grant`.

Without an override, children get the [default view](#inputs-and-default-filesystem);
an explicit view replaces that default completely, including writable mounts,
leaving siblings with their own views. The compiler can still read the child's
package source, and editing the child's mutable Build plan never changes its
filesystem grant.

Parents can move an owned view into registration so the child keeps it after the
registering helper returns, or borrow backing (live host directory or memory)
when the checker proves it outlives every child use under
[ordinary borrow rules](../language/ownership.md#borrows-and-aliases) and the
parent's grant. Because children may still run when the parent's Build entry
returns (where the driver joins pending work), returning from a helper cannot
end a child's borrow: helpers may move locally created memory filesystems, while
lending a local that the child can outlive rejects.

### Build sandbox bindings

The stock Build sandbox is an execution environment backed by `omega::build` for
Build ops and `{omega}/language/core/sandbox/streams.omg` for shared stream
contracts usable in both contexts. Only the interpreted activation backs sandbox
streams (for example, forwarding filesystem reads to the sandbox file service
and console writes to the bounded diagnostic sink), or hosts may bind required
services directly without the optional system library.

Each provider package selects its sandbox adapter via ordinary Build provider
selection when built for this environment, and the caller supplies backing at
run time.

Before entry, the driver installs required host bindings with admitted backing
and limits. Psi dispatches by exact requirement and contract—matching operation
names grant no binding, and missing adapters or grants reject before execution.
These adapters let the Build sandbox run on any supported host, while
OS-targeted programs keep their
[selected ABI](embedding.md#target-environments-and-execution-engines). A
Build's `Build::select_provider` configures its product and never installs a
host service into the running Build.

### Providers for an interpreted successor

When a plan picks a [successor Build entry](declarations.md#project-role),
`Build::select_provider::<R, Impl>(build, interpreter)` chooses the successor's
implementation of `R`, resolving both operands in the successor's product
declarations and registered packages (the preparing Build's own calls and
imports must already resolve in its own context).

Every call to that static requirement in one program uses the resolved provider,
including calls in generated files and imported helpers. Selections apply to the
immediate product and target: forwarding a package to a later stage preserves
package identity, while that later product resolves its own providers unless the
override is selected again. [Ordinary supply rules](provider_selection.md)
govern conflicts.

The first entry obeys the same admission rule: the CLI or embedding host
supplies inputs, and admitted packages may provide interpreter-target defaults.
Using the optional console package therefore requires a compatible provider and
admitted backing for reachable ops (only the bounded diagnostic sink is needed
for output-only code); picking an adapter grants no host authority. Report
stage, requirement, and missing provider, backing, or grant before running any
code in that stage.

Acceptance tests one generated `announce` helper calling `Console::write_line`
in both an interpreted configuration stage (observed in the diagnostic sink) and
the native editor (observed on stdout), plus negative cases removing all
interpreter supply or withholding the required sink/grant—each failing before
configuration entry runs
([complete example](../../language_guide/packages.md#using-the-same-console-in-a-build-and-an-application)).

### Live networking in a Build

`omega build` disables live networking by default. Callers raise the root
Build's ceiling with `omega build --allow Network root/build.omg` (or via an
embedding host), while the host must still supply a live provider within that
ceiling and downloaded code must pass
[project acceptance](../packages/acceptance.md#restricted-build-acceptance).
Resolver credentials and product runtime permissions stay separate.

The compiler checks ordinary [network reach atoms](platform_services.md#network-reach)
under [reach inference and ceilings](../language/effects.md#declarations).
Networking libraries implement transports and protocols; recorded providers can
satisfy the same typed ops offline (keeping logical reach visible while
admission inspects actual backing for live effects).

Dependency registration defaults to offline (`Build::dependency(build, source)`).
`Build::dependency(build, source, Networking::Inherit)` delegates the parent's
network grant (same backing and limits) to that child alone, and both forms
accept configured dependency descriptions to supply filesystem views too.
Inheriting from an offline parent leaves the child offline, delegating adds no
network reach to the parent, resolver authority stays separate, ordinary helpers
run in the current activation, and grandchildren need fresh delegation.

If selected code demands live networking without backing, grant, or acceptance,
the driver refuses entry and reports the requesting dependency and call path.
Callers can audit that request or fetch bytes in an earlier authorized stage and
hand the offline child a file without live sockets.

## Execution contexts and reuse

Two consumers may prepare one package under different backing, providers, or
configuration in distinct execution contexts—never sharing an input map or
unioning grants. Source acquisition and compiled code share only where checked
identities match; build results, generated code, and effects never share just
because package bytes or aliases match. Joining variants still requires
compatible exact product IDs (separate runs cannot merge conflicting generated
declarations). Build execution results are not cached across runs under
[compiler storage](compiler_storage.md); outputs follow ordinary publication and
later-input rules.

Before reusing an execution result, verify exact match on code, purpose,
execution profile, configuration, providers, backing grants, source inventory,
filesystem observations, and accepted policy. Conservatively commit the complete
delegated immutable view and logical metadata, including negative lookups and
directory membership. Content-identical immutable snapshots may share bytes
without sharing grants, writer custody, or activation IDs. Library changesets or
hashes are neither authority nor replay receipts; reuse never proves the Build
reran or allows skipping required observable effects, and materializing reused
files still demands destination authority and conflict checks.

Mutable/live backing is not an immutable reuse input: capture an adequate
immutable observation closure under its authority or decline reuse. Resource or
host errors never become NotFound/EOF observations, and scratch files never
become implicitly readable. Distinct contexts are normal, not an upfront
conflict; the driver admits each Build before its first effect, and earlier
authorized effects have no rollback.

The invoker grants real-host access to the root; in source Builds, a parent's
explicit delegation approves a child within those bounds, while downloaded
dependencies cannot self-authorize. Version 4 install/update review records
accepted requests in the project lock
([restricted-build acceptance](../packages/acceptance.md#restricted-build-acceptance)).

Grants specify operation, root/object scope, lifetime, and bounds—never a
blanket "trust this package" flag. Host grants never auto-propagate to child
Builds: [live networking](#live-networking-in-a-build) and
[program launches](program_launch.md#grant-and-delegation) each need explicit
delegation, and resolver credentials stay outside build code's authority.

The default portable profile favors captured read-only views. Admitted live
backing uses the same service traits while recording real observations, effects,
and scoped authority, never claiming snapshot isolation or snapshot reuse via a
flag. Provider selection never approves its own host grant, and network/process
APIs stay separate from filesystem access.

Calling a library inside the root build creates no new sandbox—it can use any
capability passed to it, so pass narrower values instead of the root builder
when limiting scope. Permitted reads can still flow to permitted logs or
artifacts: this contract provides confinement and explicit delegation, not
information-flow control after an intentionally broad grant.

## Staged products and failure

The plan supplies the [frozen source view](execution.md#generated-source-boundary)
for the next compilation, where handwritten and generated files obey identical
Product checking rules and handoff records producing package, purpose, and
target.

`Build::require_artifact(builder, name)` reserves a logical output name (using
staging path rules) under Build authority and returns a compiler-issued linear
`RequiredOutput` obligation or checked error. Duplicate names and file/directory
prefix collisions reject—no last writer wins. Registration may depend on build
computation like atomic dependency requests, so callers requiring a fixed output
roster must supply it as an invocation requirement rather than assuming a
branch that skipped `require` checked an artifact.

Delegation uses ordinary ownership backed by one executor-owned completion
record that cannot be forged, reset, or dropped:

| Transition | Result and custody |
| --- | --- |
| `require(name)` | Record `Pending` and return its unique obligation. |
| `complete(obligation, sealed_file)` | Consume the obligation, bind the exact immutable file from this staging run, record `Completed`, and return an output receipt. |
| Completion error | Return both obligation and file custody in state `Pending` so the caller may retry. |
| `fail(obligation, diagnostic)` | Consume the obligation and record `Failed`, blocking publication of a successful product set. |
| Undischarged obligation | Linear checking rejects source discard; interruption or pending state at finalization fails the activation with no implicit cancellation or drop rule. |
| Build return | Succeed only when all registered and invocation-required outputs are `Completed` with no sticky build failure. |
| Trap, cancellation, exhaustion, or executor failure | Abort the occurrence and its new product set without synthesizing receipts. |

`complete` rejects open writers, mutable host paths, files from other
activations, and prior-run receipts. Ordinary filesystem ops supply immutable
captured bytes without the retired BuildOutput writer kind; reusing a retained
immutable blob requires a fresh completion under the current obligation.
Completion never loads artifact-defined code. Required outputs are single files
in v1 (packages serialize manifests or archives for variable trees).

Output names stay separate from scratch paths: `complete` binds sealed bytes to
the reserved name rather than moving host files. Completion receipts are
provisional until final result-set commit and never let external readers observe
early output. No executable bit is inferred from content, name, or receipt—
executable admission is a separate operation.

Recoverable helper/I/O failures use checked errors so the root can retry or pick
an alternative before completion. Calling `fail` is sticky; logging is not
failure, and ignored errors cannot satisfy pending outputs. Compiler support is
necessary because the evaluator owns interruption, activation ID, and
publication—a library Boolean or destructor cannot enforce this, and there is no
validation-plugin registry or new effect kind.

Package code computes and serializes artifacts: completing an output binds exact
bytes and declared dependencies without making the compiler approve semantic
claims. Checked-result types can guard normal serializers, while consumers must
still verify artifact meaning and assumptions—a malicious writer can output
arbitrary bytes, never a valid proof, by marking completion.

On failure or incomplete obligations, publish no new successful product set and
keep prior outputs separate (diagnostics are not success artifacts). Scratch
writes may occur before failure, and live-host effects follow their own failure
contracts without magical rollback.

Publish an immutable output-set manifest only after Build execution and all
requested checks on complete Product inputs succeed. Publication commits one
result identity—not an atomic rename across arbitrary host paths—and failed
exports into user directories report their own error rather than admitting
partial copies. Consumers read the committed manifest and bound blobs rather
than leftover folder contents. Per-target children report independent outcomes
so one child's success never hides another's failure.

Applications may publish companion artifacts only by calling
`Build::artifact_only(builder)` once (valid for applications, invalid for
workspaces/packages; executable stays the default, with no fourth project role).
Artifact-only mode rejects executable root/provider selections rather than
ignoring them and must complete at least one required artifact; ordinary
packages may already publish companion files without this call.

Artifact-only builds keep an explicit invocation target/evaluation context
without implying cross-target equivalence or a new target profile. Generators
cannot inspect the realization target: generated source defines ordinary named
implementations for supplied targets while Build records target-keyed provider
rows, emitting neither target-prefixed declarations nor target-varying files. V1
does not merge outputs across target children, and executable builds still need
`ProgramEntry` and mandatory roots even when also publishing artifacts.

Formats, codecs, graph policies, evidence, and installers belong to packages;
Build records execution, inputs, dependencies, and outputs generically.
Publishing bytes proves no semantic validity, and separate installers receive
their own runtime authority to check artifacts before activation.

## Target inspection and reflection

Builds may inspect supplied
[verified component descriptions](component_publication.md#verified-component-descriptions)
without running them, using existing component and Terminal evidence owners to
expose closed imports/exports, authority completeness, and semantic identity as
owned data. Reading raw metadata never verifies it; missing completeness or
unaccepted assumptions fail to establish the claim rather than producing an
empty interface.

Accepted assumptions come from the consumer's acceptance policy, never from the
publishing component or dependency Build. Build policy may narrow the
consumer-approved ceiling (omission inherits, explicit empty forbids all in that
category, widening rejects) across the complete per-target closure including
init, callbacks, cleanup, helpers, and providers—never erasing runtime paths or
rewriting the verified inventory. Assumptions follow these same rules separately
from checked reach and authority under
[component acceptance](component_publication.md#consumer-acceptance-and-build-attenuation).
Retired `Build::accept_component_assumption` grants no consumer approval.

Type reflection helps build schemas for authorized types without revealing
arbitrary binaries, private code, installed endpoints, or full executable
authority; build-only aliases never authorize reflecting over all product
dependencies. Start with explicit component descriptors instead of a privileged
"reflect the whole application" API, scoping any missing verified-description
consumer in its owner with positive and mutation tests.

The exact sequence is:

```text
resolve imports needed to check this Build against supplied bindings, check and admit the Build
  -> one activation registers product libraries and configures their child Builds
  -> final dependency join and frozen product-selection frontier
  -> Product checking from the frozen source view and final target/component checks
  -> required-output completion check and committed result set
```

Already-built independent components can feed this sequence as immutable inputs,
while inspecting this invocation's own final component is a cycle. Projects
packaging independent products receive their artifacts from the
[release program coordinating the builds](declarations.md#releases-with-independent-products).
Builds cannot alter their own dependency or input frontier by writing a new
manifest.

## Implementation acceptance

| Case | Required result |
| --- | --- |
| A supplied helper is used on the first line of a Build | Resolve before entry and call through an ordinary import. |
| A Build imports a missing helper and would write a file before using it | Refuse before the write, even when conditional. |
| A Build conditionally registers a product library | Include it when registration runs; Build imports stay fixed. |
| A Build suspends with a live borrow | Resume the same program and storage, preserving borrow and pending obligations. |
| A Build tries to supply an import it needs to run or mutate a registered alias | Reject; callers supply Build libraries before entry. |
| Local multi-file build helper | Check in the build context with exact Build vocabulary and normal visibility. |
| Product-only entry/provider selected with no host import | Designated product operand resolves; no target code runs on host. |
| Same alias names different host and product packages | Ordinary calls hit host package; product operands hit product package, with no fallback. |
| User-defined lookalike of a product-selection op | Ordinary build resolution; no special product authority. |
| Helper queries caller-private product member or calls a description on host | Reject; delegated restricted entry references work only for their permitted binding. |
| Build queries its own generated entry or final component | Reject the phase cycle; use a staged build. |
| Product or generated source needs a build-only dependency | Reject, even if Build already loaded its source. |
| One source package used for host tools and a different product target | Shared acquisition allowed; checked contexts and outputs stay distinct. |
| Changed build-tool revision or input | Provenance and affected results change; no stale reuse. |
| Parent gives one child a read-only schema dir and registers a sibling with defaults | Only the first child reads that dir; neither can alter its grant via its plan. |
| Helper creates a memory filesystem and returns while child still needs it | Moving owned view succeeds; borrowing helper's local backing rejects. |
| Child borrows backing held through completion | Child uses view; conflicting parent access rejects during loan. |
| Generator writes `parser.omg` into selected Product view | Handwritten Product files can `use parser.omg;` using only delegated access. |
| Generator writes `parser.omg` only to scratch or outside export dir | Product import cannot resolve it. |
| Same snapshot with different host file order, mtime, uid, or checkout path | Identical logical observations; no fabricated metadata. |
| Missing input, negative lookup, or changed directory listing | Captured in input commitment; no stale watch-list reuse. |
| Reads home/consumer secrets, follows escaping link, fabricates handle | Explicit refusal before unauthorized host access. |
| Helper intentionally given wider input | May read it; no false confidentiality claim. |
| Alternative filesystem/network provider selected for build helper | Actual backing and full closure admission required; no host escape or auto-grant. |
| Two consumers prepare same package with different views | Distinct execution contexts; no grant union or inapplicable reuse. |
| Cow overlay changes inspected or exported | Preserve exact base/view and destination authority; no implicit commit. |
| Partial output, ignored error, unfinished required output | No new successful publication. |
| Failed completion followed by valid retry | Failed attempt returns custody; one valid completion succeeds. |
| Duplicate completion, reused obligation, or prior activation's receipt | Reject; equal bytes never replace activation custody. |
| One output complete and another failed, or invalid generated source | No committed successful product set. |
| Conditional branch skips registering invocation-required output | Final result rejects missing member. |
| Artifact-only build versus executable missing entry | Only explicit artifact-only builds may omit executable roots. |
| Validly published file contains forged installation claim | Verifier/installer rejects; publication is not semantic approval. |
| Sealed or completed output has surviving attempted writer | Reject mutation; receipt keeps immutable bytes. |

Run real acquisition, multi-file build execution, and generated-source checks
(not only dependency-parser tests), exercising snapshot/staging isolation and
failures on Windows and macOS—source inspection is not a host execution pass.
Test two packages sharing input/output names to catch cross-build leakage, and
test dual-purpose reuse of one package across different targets.

## Migration and retirement

There is no legacy mode or parallel filesystem API.

Retired surface: legacy dependency names, post-registration alias mutation,
self-registration of Build libraries, rechecking a running Build after
dependency prep, BuildInputs/BuildSource/BuildOutput filesystem ops, named
per-dependency input maps (including with_dependency_inputs), and global
incoming-map agreement. Compiler-private capture, exact provider installation,
linear artifact publication, accounting, and authority checks stay intact under
the new names.

Invokers supply Build libraries, the compiler checks imports, and admitted
Builds register product libraries; generators use ordinary filesystem
capabilities and pass frozen source views to the next compile. Helper signatures
and protocol encodings must preserve that flow, updating schema and review IDs
where meaning changes—reject or migrate old records rather than reinterpreting
bytes.

Demonstrate a generator reading a template via a narrowed snapshot and
completing a required file, a multi-file helper taking a restricted product
entry reference, and a packaging build consuming prebuilt components. Measure
retained I/O state and compare added compiler mechanisms against a separate
build-tool-package design; raise any semantic or trust change in
[owner questions](../../../OWNER_QUESTIONS.md) before relying on it.

Live-host grant extension, symbolic generated-root binding, concurrent
filesystems, import-driven dependency inference, and native plugin execution are
deferred.

## Comparison and mechanism choice

| Existing idea | Useful lesson | Omega-specific decision |
| --- | --- | --- |
| [Cargo build dependencies](https://doc.rust-lang.org/cargo/reference/specifying-dependencies.html#build-dependencies) | Separate build and product dependency sets; build deps follow the host. | Keep the purpose split, enforced via checked contexts and admitted execution. |
| [Cargo build scripts](https://doc.rust-lang.org/cargo/reference/build-scripts.html) | Host and target configs differ; scripts generate files before product compile, with persistent `OUT_DIR` and watched paths. | Keep realization targets separate from execution profile and hidden from Build, use private staging and conservative input commitments, and never treat output folders as sandboxes. |
| [Bazel rules/actions](https://bazel.build/extending/rules) and [execution platforms](https://bazel.build/extending/platforms) | Separate tool/target configs and explicit input/output DAGs make scheduling checkable. | Use typed dependency-purpose edges and explicit output custody without adding a second rule language or arbitrary plugin graph in v1. |
| [Nix derivations](https://nix.dev/manual/nix/stable/store/derivation/) and [sandboxing](https://nix.dev/manual/nix/stable/command-ref/conf-file.html#conf-sandbox) | Explicit input closures and named outputs avoid accidental host dependencies, sensitive to sandbox settings. | Specify logical snapshot observations and fail closed when unsupported, with no sandbox fallback or fixed-output network exception. |

These comparisons note architectural inspiration, not matching security or
performance claims: Cargo's split gives no confinement, Nix store IDs give no
Omega proof, and Bazel providers are not Omega authority receipts.

Direct compiler support is justified for dependency scope, product-reference
identity, root capability issuance, observation enforcement, interrupted-build
failure, and result publication—boundaries the compiler/executor owns and no
library can enforce on itself. Surround that boundary with ordinary qualified
values, loans, checked results, and bounded storage while keeping file
transforms, graph policies, codecs, and semantic verifiers in packages. Generic
mechanisms should remove duplicated ownership rather than wrap small compiler
ops in unneeded plugin frameworks.

One Build argument with scoped ops is the baseline—two arguments alone never
enforce scope or authority separation. Separate build-tool packages remain an
alternative if context complexity grows, at the cost of extra entries and
explicit handoff. Pure byte-in/byte-out generators are a viable first step
without waiting for every virtual filesystem op. No-op I/O and relying on linker
stripping to enforce build-only access are rejected, and missing support must
never weaken this contract.
