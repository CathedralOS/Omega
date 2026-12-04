# Which inputs belong to a Build?

A release program, its interpreted Build, its product, and each dependency
Build hold separate authority. The [program launch contract](../../spec/build/program_launch.md)
defines host tool access, and the [staged package input contract](../../spec/packages/staged_inputs.md)
defines the library handoff and who supplies each binding.

## Public Build vocabulary

The [project role](../../spec/build/declarations.md#project-role) gives the
entry one mutable `BuildPlan` holding the product. A `BoundaryServiceReference`
names a service a dependency may reach. The system package declares the
portable `Filesystem` requirement, and console and filesystem providers follow
the same selection rules. Qualify the interpreter target so its role is obvious
at the call site; `BuildTarget::Interpreter` shows the intent. The final target
representation and a replacement name for `DependencyDescription` are still
open.

The [interpreted Product CLI](../../spec/build/command_line.md#runtime-directory-mappings)
accepts live disk mappings, while [Memory backing for interpreted runs](run_memory_filesystem.md)
remains a proposal. The [initial Build CLI](../../spec/build/command_line.md#initial-build-directory-mappings)
grants extra live directories to the preparing Build, and the
[successor package and directories](../../spec/build/declarations.md#successor-package-and-directories)
contract governs stage handoff. The filesystem examples below show how a future
Build interface controls access.

## A library for whom?

The root caller supplies the libraries its Build source imports, and a parent
supplies a child's bindings before the child starts. Local `use tables.omg;`
reads an existing local file; external `use {generator}/tables.omg;` reads a
file through a previously supplied package alias. Neither form fetches code. A
parent can also register a product dependency at runtime so the later product
build can use it. Having a `build.omg` in a child package does not say whether
the parent uses that package as a Build library or a product library.

`Build::add_library` was proposed as a clearer name for the product call now
spelled `Build::dependency`. A matching `add_build_library` would imply that
running code can expand its own imports, which the [fixed-import ruling](../../spec/build/scoped_execution.md#checked-build-stages)
forbids. Authors can still pick between two already-imported helpers at
runtime. Missing Build imports fail before any effect runs. Suspending preserves
the program, its storage and borrows, and its once-only initializers.

A generator writes ordinary files into a filesystem it holds. Stage A can write
`parser.omg`; once the driver freezes the chosen source view, stage B can
import it with an ordinary `use`. Stage A cannot gain new callable names by
writing or registering the file. [Generated-source handoff](../../spec/build/execution.md#generated-source-boundary)

## One firmware dependency

This **`parent/build.omg`** excerpt illustrates the intended service calls
(creation and read-only view names are illustrative). The child receives the
view passed at registration.

```omega
let bytes = |filesystem|::read(parent_files, "fixtures/expected.sha256");
let mutable child_files = |memory_filesystem|::create();
|filesystem|::write(@mutable child_files, "expected.sha256", bytes);
let view = |filesystem|::read_only_view(child_files);
let firmware = |dependency|::from_source(Source::Path { location: "deps/firmware" });
Build::dependency(plan, |dependency|::with_filesystem(firmware, view));
```

Give a child a filesystem by configuring its dependency description before
registering it. For a confined input, the parent reads a file it already holds,
creates an empty memory filesystem, writes the bytes under the path the child
expects, and passes that view. Keeping those steps separate matters: a helper
like “private tree with input” hid which file was read, which store owned the
bytes, and who could modify them. Editing a Build plan cannot widen a child's
host access, and sibling grants stay separate. [Filesystem delegation](../../spec/build/scoped_execution.md#supplying-a-filesystem-to-a-child-build)

For a pinned firmware blob, an authorized earlier stage can capture the bytes
and hand the child an offline filesystem view. A child that must fetch live
needs an admitted provider and explicit delegation from its parent. Either way,
the child can verify the expected digest.
[Build network grants](../../spec/build/scoped_execution.md#live-networking-in-a-build)

## Independent products and tools

A release program can run the compiler as a permitted subprocess, or import the
compiler library and request builds directly. It can build a kernel and
bootloader separately, pass their published artifacts to a vendor packer, and
ship the resulting disk image. Each producer describes its own product. Naming
a tool and passing arguments cannot by itself limit which files it opens or
whether it hits the network; the caller must instead bind the executable under
an enforceable [program grant](../../spec/build/program_launch.md). A release
program already keeps that authority outside dependency Build code.
[Release orchestration](../../spec/build/declarations.md#releases-with-independent-products)

The same boundary applies to updates. Building and publishing a component does
not authorize installing it anywhere; an editor's updater downloads and
installs it later under its own runtime authority. Selecting a runtime provider
must never silently hand that provider's capabilities to the Build code.
[Hot-swap authorship](component_hot_swap_authorship.md)

## Feedback requested

Show a real dependency where captured inputs are not enough: who supplies each
service, what does the project approve, and where can the executor enforce the
limits? Also show what the root caller or parent should write to supply
external Build libraries while keeping local imports simple and avoiding
self-registration or implicit fetches during `use`.
