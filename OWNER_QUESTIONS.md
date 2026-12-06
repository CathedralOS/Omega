# Owner Questions

Only the two owners, Zac and Jarod, answer an entry. An owner's word in a
session is the ruling. To close an answered question at the owner's direction,
update the governing documentation or specification, point existing references
there, and remove the question from this queue in the same PR. Track any
remaining implementation work in the owning task.

Only unresolved owner-level language or architecture decisions belong here.
Settled decisions live in the specification and language guide; implementation
and deliberately deferred research live in `TASKS.md`. Questions are numbered
consecutively; pruning or adding one requires updating every repository
reference in the same change.

Question numbers are mutable queue positions, not permanent decision identities.
Code, canaries, and settled documentation must cite a stable named decision or
the governing guide section rather than an owner-question number. A settled
decision's durable identity does not change when this queue is pruned.

Psi representation and encoding design is delegated; human review is deferred
under [the current policy](source-rust/subsystems/compiler/psi/README.md#changes-to-psi).
Missing IR operations or a schema change needed for accepted behavior are
implementation work, not owner questions.

Before a proposed surface becomes an owner question, audit whether it is
implemented, whether any authored source uses it, and whether ordinary Omega
already expresses the customer. An unimplemented, unused spelling that adds no
capability beyond existing checked machines is retired rather than redesigned.
Hypothetical future utility does not by itself preserve syntax; a concrete
customer requiring a distinct capability may propose a new surface later.

Every `OWNER-BLOCKED` escalation must name an independently motivated product
requirement or credible external use case. Existing corpus use is not required.
A test, experiment, benchmark, or implementation task cannot be the sole
motivation, and machinery introduced only to support such work is removed or
kept non-authoritative rather than promoted into an owner decision.

Application ports, including Squalr, are implementation customers, not a separate
class of owner questions. Port shape, API adaptation, missing library operations,
and compiler rejections stay with the implementer under the existing contracts.
Escalate only a specific unresolved language, architecture, or trust rule, citing
the contracts that leave it open. The application may motivate that question;
its name or a workaround does not establish one. Do not ask the owner to approve
ordinary port choices or treat a workaround as permission to reduce acceptance.

Apply the same test to security machinery. Omega owns only claims it can
enforce at its actual compiler, package, and artifact boundaries. A proposal
that merely restates host operating-system, credential, transport, or operator
trust must be deleted or delegated to that owner rather than dressed as an
Omega guarantee. If the boundary or enforceable claim is genuinely ambiguous,
promote that narrow ambiguity here before adding machinery.

Bootstrap construction follows the owner's [variant mandate](bootstrap/MINIMIZATION.md).
Architecture exploration and implementation within that mandate are delegated.
Unresolved changes outside it belong in [OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md).
This file continues to own product-language questions.

Name the contracts checked and found silent. A question that cannot cite them
has not shown its decision is open. Specifications are organized by mechanism
while questions arrive by symptom, so the answering clause is routinely in a
document whose subject is not the question's: a containment rule sits with
activation inputs rather than with the vocabulary it confines, and an
instantiation rule sits with contract import rather than with the value class
it instantiates. A reviewer verifies those citations before the framing.

## Open questions

### May a call infer a common shorter lifetime for independent shared views?

The Git dependency helper takes an alias, repository and revision at one
lifetime. A build helper can receive the alias and repository from independently
borrowed inputs, construct a description and inspect it while both inputs are
live. May that call choose a lifetime within both inputs? Requiring their
declared lifetimes to match would refuse the call even when the description
never escapes. [Git dependency helper](source/library/build/dependencies/providers/git.omg)

An elided mutable local can hold the intersection of independent inputs.
Returned views preserve all possible backing sources, and reborrowing
preserves each loan's parent. These rules leave open how an ordinary call
infers one binder shared by multiple read-only arguments. A sequence with
an outer shared view and shared views inside its elements reaches the same
question within one argument. [Carried-loan transport](wiki/spec/language/lifetimes.md#carried-loan-transport)
· [Returned views](wiki/spec/language/lifetimes.md#returned-views)
· [Reborrow lineage](wiki/spec/terminal-psi/loans.md#reborrow-lineage-and-access)
· [Sequence call test](source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/tests/storage/collections/sequence_regions.rs)

**Recommend yes.** Keep both original loans and bound the result by every
contributing input. A caller returning that description under the alias's
lifetime must also establish that the repository lives that long. A writable
destination or explicit static argument that fixes a lifetime still requires
that exact lifetime.

### How does a freestanding kernel enter Ring 3 and switch user trap frames?

Cathedral’s pure-Omega UEFI kernel now boots through GOP framebuffer discovery,
full-RAM reclaiming frame allocation, live PE32+ W^X section validation, GDT/TSS
reload, and hardware timer wakes ([Cathedral PR #145](https://github.com/CathedralOS/Cathedral/pull/145)),
and all shipping F5 userspace programs already run as standalone Omega ELFs.
Retiring the remaining Rust kernel (`source-rs/kernel/`) requires entering
Ring-3 user tasks, switching `CR3` between the kernel root and a restricted user
page-table root on trap entry and exit, inspecting and updating the saved user
register/FXSAVE/IRET frame on syscalls (`int 0x80`), faults, and timer
preemption, and returning via `iretq` to a scheduler-selected context
([Rust reference entry](https://github.com/CathedralOS/Cathedral/blob/main/source-rs/kernel/arch/isa/x86_64/interrupts/entry.S)).

The governing contracts currently leave this transition unspecified:
[hardware materialization](wiki/spec/build/hardware_materialization.md#checked-instructions)
makes `iretq` and `sysret` deriver-only so source cannot synthesize control
exits; [checked assembly](wiki/spec/language/assembly.md) excludes `iretq`,
`sysret`, and `fxsave64`/`fxrstor64` trap-frame returns; and
[interrupt entry obligations](wiki/spec/build/interrupt_obligations.md) covers
only fatal non-returning handlers and returning handlers that resume the same
interrupted kernel activation on the same stack and address space.

Should Omega define a compiler-derived, provider-admitted trap-frame
context-switching boundary (extending static interrupt installation so an
admitted x86-64 dispatcher receives a typed saved-context/CR3 view and selects
the next validated Ring-0 or Ring-3 context + `CR3` for deriver-emitted
`iretq`), rather than admitting raw `iretq`/`sysret` in source `asm` or
requiring a prebuilt foreign assembly blob per kernel? **Recommend the
deriver-owned trap-frame boundary.** Keeping `iretq` and register/FXSAVE
restoration deriver-owned preserves Omega’s checked exit invariants (valid
selectors, canonical user RIP/RSP, safe RFLAGS mask, and kernel-root restore on
re-entry) while letting freestanding kernels stay 100% Omega source without
hand-written `.S` entry stubs.


### How should a Linux tool obtain its arguments when a Build launches it?

An Omega Build can launch an editor or packer with a single pathname containing
spaces, or with an empty argument. The [launch contract](wiki/spec/build/program_launch.md#hosted-argument-boundaries-and-encoding)
preserves those boundaries. The [Linux private root](source-rust/foundation/bounded-process/src/private_root/private_root.rs)
contains the tool's granted files and private scratch. It has no procfs.
The [indexed reader](https://github.com/CathedralOS/Omega/pull/9275) read the
expected bytes from a normal Linux launch. Through `launch_program`, the same
native executable received `ArgumentRead::Error` for index 1. An Omega child
that required that exact error and a child that ignored arguments both
completed through the same grant.

The kernel already supplies argc and argv on the initial stack. The
[installed entry contract](wiki/spec/build/entry_roots.md#entry-shape-and-arrival-bridge)
can lend arguments or install a scoped provider. The ordinary hosted entry
supplies image and initial-storage extents. [Neither identifies the kernel's
argument table or strings](source/library/system/entry_shapes.omg#L12).
The [checked Linux view](source/library/system/linux_arguments.omg) takes an
explicit borrow. The [CLI entry design](wiki/drafts/designs/structured_program_entry.md#how-linux-supplies-the-editors-pathname)
proposes lending that view at startup. The launch spec settles the byte
semantics and leaves the stock library interface open.

Should a Linux tool select an argument-bearing entry and pass that view to
code that needs it, or should the ordinary hosted entry also install a reader
that a parameterless machine can call under `ProcessArguments`?
**Recommend the explicit CLI entry.** The startup machine can lend individual
byte slices to existing application code. A parameterless service would also
need a specified lifetime and scope for its retained backing. Both choices
can preserve the launcher's private filesystem.
