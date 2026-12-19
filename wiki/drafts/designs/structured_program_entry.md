# Who supplies arguments to an Omega program?

Consider the command `editor "release notes.txt" --line 12`. A shell supplies
filenames and option strings. An IDE with an open document wants to lend that
file and pass typed options directly. A firmware entry receives a live system
table. Each caller makes different promises about the values, memory, and
authority it hands over.

This note asks reviewers to trace each argument from its real supplier through
the [installed entry contract](../../spec/build/entry_roots.md#entry-shape-and-arrival-bridge).
Delete it once an authored hosted example and a typed embedding example exercise
that contract without adding extra privileges to a parameter.

## One binding, three programs

An executable's Build picks a startup machine for each supported target. The
target's calling policy specifies where the CPU gets inputs and returns a
result, while the installed entry contract specifies what the caller supplies —
including which memory and operations it delegates. Build can bind one machine
for two targets or bind separate startup machines that call shared app code, and
resolves the target machine at build time.
[Entry binding](../../spec/build/entry_roots.md#source-selection-is-not-invocation) ·
[Calling policies](../../spec/build/calling_plans.md#authorship-and-evaluation)

### A program that ignores startup arguments

These bindings match the [existing hosted sample](../../../samples/cli/probes/direct_file_imports/build.omg).
Both targets can enter a parameterless machine. Libraries with no executable
entry omit the binding.

```omega
// heartbeat/build.omg
use main.omg as application;

machine build(plan: @mutable Build) {
    Build::application(plan, "heartbeat");
    Build::bind(plan, linux_x86_64::ProgramEntry, |application|::main);
    Build::bind(plan, windows_x86_64::ProgramEntry, |application|::main);
}

// heartbeat/main.omg
public machine main() {}
```

### A CLI with two startup machines

This proposal uses the same binding with two illustrative target profiles, each
requiring a `ProgramEntry`. The profile and argument APIs below are proposals;
`system` would ship the platform adapters as an ordinary dependency, and any
project could supply its own.
[Library responsibilities](../../spec/build/declarations.md#library-responsibilities-and-names)

```omega
// tool/build.omg
use startup.omg as startup;

machine build(plan: @mutable Build) {
    Build::application(plan, "tool");
    Build::bind(plan, linux_cli::ProgramEntry, |startup|::linux);
    Build::bind(plan, windows_cli::ProgramEntry, |startup|::windows);
}

// tool/startup.omg
use main.omg as application;

// linux_args denotes the library helper module for Linux arguments.
public machine linux(arguments: @[@[u8]]) {
    let help = |linux_args|::contains_user_argument(arguments, "--help");
    |application|::main(help);
}

public machine windows() {
    let line: @[u16] = WindowsProcess::command_line();
    let help = WindowsCommandLine::contains_user_argument(line, utf16"--help");
    |application|::main(help);
}

// tool/main.omg
use {omega}/language/core/process/process_exit.omg as process;

public machine main(help: bool) {
    // An observable result for the example. The hosted profile supplies ProcessExit.
    transition help {
        true -> |process|::ProcessExit::exit_process(0),
        false -> |process|::ProcessExit::exit_process(1)
    }
}
```

On Linux, `contains_user_argument` is a library helper that skips slot 0, reads
each user argument from the
[installed argument view](#how-linux-supplies-the-editors-pathname), and
compares its bytes. The parameterless program above needs none of this.

On Windows x86-64, the OS passes no command-line parameter to the entry point.
The proposed `command_line` calls `GetCommandLineW`, scans the OS-owned UTF-16
buffer up to its first zero code unit, and returns a borrowed read-only slice.
The portable reader applies Microsoft’s wide C rules, preserves empty arguments,
and reports the index of an argument containing an unpaired surrogate. A decoded
pathname still needs a separate filesystem grant.
[Hosted argument boundaries and encoding](../../spec/build/program_launch.md#hosted-argument-boundaries-and-encoding) ·
[Windows physical entry](../../../source/library/system/entry/platforms/windows/x86_64/entry.omg) ·
[Windows command-line buffer](https://learn.microsoft.com/en-us/windows/win32/api/processenv/nf-processenv-getcommandlinew) ·
[Microsoft argument quoting](https://learn.microsoft.com/en-us/cpp/c-language/parsing-c-command-line-arguments)

| Invocation | Expected exit | What the matcher observes |
| --- | --- | --- |
| `tool --help` | 0 | One user argument equals `--help`. |
| `tool "--help me"` | 1 | One argument contains a space. |
| `tool "" --help` | 0 | First argument is empty; second matches. |

### How Linux supplies the editor's pathname

For `./editor notes.txt`, the shell passes two arguments and the kernel starts
the static x86-64 ELF binary. The Linux target package describes the entry
stack, the native compiler emits the stub at the ELF entry point, and Build
selects the startup machine. The [Linux CLI entry](../../spec/build/program_launch.md#linux-cli-entry) lends that machine
the argument slices. The compiler adapter can use the checked Linux argument
view below while preparing them.
[Linux x86-64 process ABI](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/master/x86-64-ABI/low-level-sys-info.tex) ·
[Current Linux entry and calling policy](../../../source/library/system/entry/platforms/linux/x86_64/entry.omg)

```omega
// Indexed access to the Linux backing used by the adapter
use {omega}/language/core/collections/byte_observation.omg as bytes;

public boundary data Arguments;

public boundary trait ProcessArguments {
    machine count(arguments: @Arguments) -> u64;

    machine argument<'a>(arguments: @'a Arguments, index: u64) -> @'a [u8]
        requires index < ProcessArguments::count(arguments)
        ensures |bytes|::no_nul(result);
}
```

| What the installed contract binds | What the implementation does |
| --- | --- |
| Static Linux x86-64 process entry | Captures initial `rsp` before the first push. Reads the argument count at `[rsp]`, with the first pointer slot at `rsp + 8`. |
| One argument view for this invocation | Keeps the count and table pointer private. The loader contract guarantees stable shared access to those slots and each NUL-terminated string during startup. The stub uses this view to prepare the slices it lends to the startup machine. |
| Slot `entry_index` of that same view | Given a proved in-range index, reads the pointer at `table_base + 8 * entry_index`, scans to the first NUL, and returns a shared slice (without the NUL) tied to `arguments`'s lifetime. Empty arguments return a zero-length slice. |
| Completion of this proposed CLI profile | Passes the startup machine's `i32` result to `exit_group`, since Linux processes have no caller to return to. |

Trust stays limited to the installed entry and the selected `argument`
implementation, whose foreign contract vouches for the pointees. The checker
enforces the bounds precondition, shared access, and returned lifetime. Ordinary
code cannot construct an `Arguments` from a raw count and pointer, and
`argument` takes no address from the caller. The adapter obtains each slice before calling the entry.
[Foreign storage and returned borrows](../../spec/build/foreign_storage.md#provider-owned-views-and-completion)

```omega
// editor/build.omg
use startup.omg as startup;

machine build(plan: @mutable Build) {
    Build::application(plan, "editor");
    Build::bind(plan, linux_cli::ProgramEntry, |startup|::start);
}

// editor/startup.omg
// paths and filesystem denote the system modules used below.
use editor.omg as editor;

public machine start(arguments: @[@[u8]]) -> i32 blocks {
    transition arguments.length {
        2 -> block open_argument(arguments[1]),
        _ -> 64
    }
    machine open_argument(path: @[u8] in |paths|::Path) -> i32 blocks {
        transition path.length {
            0 -> 64,
            _ -> block |editor|::main(|editor|::OpenDocument { path: path })
        }
    }
}

// editor/editor.omg
public data OpenDocument<'a> { path: @'a [u8] in |paths|::Path; }

public machine main(document: OpenDocument) -> i32 blocks {
    let opened = block |filesystem|::Filesystem::open(document.path);
    transition opened {
        |filesystem|::OpenResult::Ok { file } -> block finish(file),
        _ -> 66
    }
    machine finish(file: |filesystem|::File) -> i32 blocks {
        let closed = block |filesystem|::Filesystem::close(file);
        transition closed { |filesystem|::UnitResult::Ok -> 0, _ -> 74 }
    }
}
```

With two arguments, slot 1 sits at `[initial_rsp + 16]` and points to the bytes of
`notes.txt`, which satisfy `Path`. The app opens and closes the file through its
separately admitted filesystem provider, returning 0 on success, 66 on open
failure, 74 on close failure, and 64 for a missing, empty, or extra argument.
This proposed entry still needs compiler support.
[Path predicate](../../../source/library/system/filesystem/filesystem_host.omg) ·
[Filesystem service](../../../source/library/system/filesystem/filesystem.omg)

Two counterexamples pin down the contract: given genuine `arguments`, an in-range
index, and an unrelated address, the caller can read only the kernel's pointer
in that slot — a forged count and table address cannot satisfy the opaque type.
An out-of-range index fails the precondition before reading any slot, and the
returned slice cannot outlive `arguments` or be written through.

### A Cathedral entry that receives a live firmware table

The current UEFI x64 physical entry receives the image handle in `RCX` and the
system-table pointer in `RDX`, passing two storage grants to the app
continuation. This *alternative Cathedral profile* would pass the live table
under a proposed `LiveFirmwareTable` domain instead.
[UEFI physical declaration and calling plan](../../../source/library/system/uefi_x86_64_entry.omg) ·
[Current UEFI continuation](../../spec/build/uefi_entry.md#physical-arrival-and-semantic-roots)

```omega
// cathedral/build.omg
use boot.omg as boot;

machine build(plan: @mutable Build) {
    Build::application(plan, "cathedral");
    Build::bind(plan, cathedral_uefi::ProgramEntry, |boot|::start);
}

// cathedral/boot.omg
use kernel.omg as kernel;

public machine start(
    image: EfiImageHandle,
    table: @EfiSystemTable in LiveFirmwareTable
) -> EfiStatus {
    |kernel|::boot(image, table)
}
```

Firmware supplies this image handle and table on launch, and the physical
contract establishes their provenance and lifetime. The domain's access plan
restricts issuance with `Issuance::Only`. The adapter validates what it can
inspect and lends that table to `start`, and `boot` must use qualified handles
for any firmware calls. Errors return under the calling policy, and OS handoff
consumes Boot Services and ends boot-scoped handles.
[Firmware authority and grants](../../spec/build/uefi_entry.md#firmware-api-authority-and-storage-grants) ·
[OS handoff](../../spec/build/uefi_entry.md#returning-application-versus-os-handoff)

| Input to the same `start` | Expected result |
| --- | --- |
| Qualified borrow established at the installed firmware entry | Adapter forwards it to `boot`. |
| Ordinary Omega caller already holding that qualification | Forwards its borrow within the active lifetime and firmware phase. |
| Writable scratch holding a byte-for-byte copy of the real table | Rejected. Layout checks can validate fields, but cannot prove firmware supplied this copy or delegated its operations. |

## What the compiler and UEFI show

Build already selects a product entry via `Build::bind(plan, Target::Slot, Product::entry)`.
That declaration reference tells the compiler which code to check, emit to Psi,
and lower; the Build interpreter never runs the entry or invents its runtime
arguments.

At revision `e500217a3254`,
[the source entry checker](../../../source-rust/subsystems/compiler/source-to-psi/driver/compile_product/entry_shapes.rs)
and the
[native signature checker](../../../source-rust/subsystems/compiler/psi-to-code/representations/program-entry-contracts/entry_signature.rs)
only distinguish parameterless entries from image-plus-storage entries. To
generalize, derive visible parameters from the selected entry declaration and
supply each at launch while preserving the parameterless hosted entry. Changing
a function's signature alone never changes the platform contract.

UEFI illustrates the trust boundary: firmware hands an image handle and
system-table borrow to the physical entry, and the adapter delegates only the
qualified operations valid for that phase. Core's
[semantic entry](../../../source/library/core/memory/extent.omg) receives image and
initial-storage extents that require real image mappings, separate storage,
disjointness, and stack exclusion — none of which parameter layouts or matching
addresses can prove. See the
[UEFI contract](../../spec/build/uefi_entry.md#firmware-api-authority-and-storage-grants)
and [implementation board](../../../TASKS.md) for what remains.

## A launcher that already has a serialized message

An IDE or launcher holding a framed message can lend one byte slice directly
and let the editor decode it. Packing shell arguments this way would need an
explicit framing step that preserves empty arguments and boundaries.

```omega
// editor/startup.omg
use options.omg as options;

machine start(payload: @[u8]) {
    |options|::open_from_message(payload);
}
```

## Follow a typed launch

**`editor/document.omg`**, a proposed shared entry shape. Both sides share these
declarations; the IDE provides the borrow and controls its lifetime.

```omega
public data EditorOptions {
    first_line: u32;
    read_only: bool;
}

public boundary trait OpenDocument {
    machine open(document: @ReadableFile, options: EditorOptions)
        reaches FilesystemContentRead crashes none;
}
```

Here `ReadableFile` represents the agreed file capability, while `read_only` is
just an option flag; only the capability and its access rules govern what the
receiver can actually do.

An embedded IDE can invoke an exported entry taking `EditorOptions` and a
borrowed file for a checked lifetime. Across processes, the platform must build
a local handle or mediated equivalent — copying an integer or serializing a
pointer never transfers ownership.
[Embedding imports and entry contracts](../../spec/build/embedding.md#imports-exports-and-provider-slots)

| Caller intent | Suitable input | What must hold |
| --- | --- | --- |
| Read a message | `@[u8]` | Backing and lifetime stay valid; typed views require valid layout and geometry. Decoding may produce an owned editable copy. |
| Edit the caller's scratch buffer | `@mutable [u8]` | Caller exclusively owns or lends the exact writable range; writes stay inside it and satisfy handback rules. |
| Delegate operations on a protected live object | Qualified value or borrow under its domain | Respects authorized issuers, writer rules, and lifetime. A raw writable view over a restricted field fails to compile. |

Read the [recast](../../spec/layouts/recasts.md#shared-and-mutable-views),
[access-plan](../../spec/resources/access.md#access-rule-subjects), and
[initial authority](../../spec/resources/authority.md#initial-call-authority)
rules together: decoding data never mints an authority grant.

## Feedback requested

Check the Linux view against a caller with genuine arguments, an in-range index,
and an unrelated address: can any operation use that address or keep the slice
past startup? For an entry granting mutable access, verify the caller's
exclusive backing and handback, and show how the project rejects a missing
capability before app code runs. The
[Console example](component_hot_swap_authorship.md) uses a plain zero-argument
entry where the editor owns the loaded provider in a local and lends its
operation record to callers.
