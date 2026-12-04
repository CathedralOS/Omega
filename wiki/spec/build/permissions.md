# Service permission and terminal authority

Four independent axes govern boundary safety:

- [Service reach](../language/effects.md) names which abstract boundaries code
  may reach.
- [Authority values](../resources/authority.md) carry permission for a call.
- [Provider trust](provider_selection.md#executable-trust-and-containment)
  records realization evidence.
- Receiving policy checks the physical authority exercised by selected leaves at
  an ecosystem admission boundary.

None of these axes replaces another.

A boundary requirement contributes only its declared service row, never its
enclosing provider interface name. Core-critical and root-registered services
always surface under
[package audit policy](../packages/review.md#critical-service-audit-policy),
which neither replaces physical-mechanism classification nor grants receiver
permission. An empty abstract row cannot hide filesystem or hardware authority
in a selected leaf; classification and admitted trust stay independently
visible.

<a id="compiler-owned-os-classification-tables"></a>

The compiler propagates
[authored boundary reach](../language/effects.md#declarations) and records the
exact selected import or syscall without maintaining an internal table of OS API
meanings. An explicit physical exclusion checks selected mechanisms against
independent classification evidence; if any reachable leaf lacks classification,
the exclusion is unproved even when the boundary declares empty reach.

Receivers pick the policy's versioned package, exact dependency closure, and
configuration independently of the offered program, binding accepted commitments
into admission evidence. This authority-class policy neither replaces memory
safety nor confines which objects code may touch.

## Artifact production versus receiver admission

Ordinary compilation and retained-Terminal lowering build artifacts, not
permission to install or run them elsewhere, so they need no receiving policy.
Omitting it means no receiver-admission claim—neither deny-all nor implicit
approval. Never require a policy file, build declaration, or CLI switch just to
emit a binary.

The compiler still checks source contracts, project acceptance, provider
custody, lowering, and requested guarantees, recording the mechanism and
authority evidence needed for those claims. An explicit deployment compatibility
check applies the supplied policy and rejects mismatches; ordinary builds never
synthesize that check.

Each OS, loader, registry, or deployment system enforces its own admission
policy; no binary or build script can authorize itself, pick the receiver's
policy, or enforce host rules. `omega run` interprets source and saved Psi with
the same [default Product grants](command_line.md#runtime-directory-mappings),
requiring explicit caller grants for live networking and program launch.
Declared reach lists operations the Product may request, while the caller
separately authorizes [Build-time operations](execution.md#restricted-build-requests)
on the build host.

[Build-level exclusions](behavior_exclusions.md) can independently forbid exact
abstract services or physical terminal classes. Physical exclusions read the
classified selected-mechanism closure below, where missing classification fails
rather than proving absence. A class exclusion is a producer guarantee—not
receiver permission or authority—using the same classification rules without a
receiving-policy acceptance table. An empty physical class set never satisfies
an abstract service exclusion if that service is called.

## Two-axis containment

Package review inspects nominal reach before provider selection. Installed
authority review walks the selected provider closure down to imports, syscalls,
intrinsics, firmware/table ops, and checked physical instructions. The accepted
versioned receiving policy pairs two independently keyed tables:

| Table | Key and result |
| --- | --- |
| Service permission | Exact service identity, normalized schema commitment, and requirement identity map to permitted terminal classes. |
| Mechanism classification | Exact role-tagged normalized mechanism and checked/admitted contract map to exercised terminal classes. |

Receiver admission requires `exercised classes subset-of permitted classes` for
every demanded terminal leaf. Every admitted leaf needs one explicit
classification (including an explicit empty set); the policy may be partial over
the OS universe, but must be complete for admitted demand. Unknown, missing,
duplicate, cyclic, string-only, or substituted leaves reject. Names, filenames,
aliases, package roles, reviewer judgments, and risk labels are never authority
identities, and provider context or schema cannot narrow physical behavior.

Mechanism identity is a closed role-tagged sum:

- Structural compiler intrinsic.
- Exact target/ABI, syscall number, and compiler-checked argument contract.
- Complete normalized foreign locator and admitted contract.
- Exact firmware/table identity and receiver contract.
- Exact checked physical-operation catalog entry.

Each role includes only its meaningful coordinates, and its discriminant enters
identity. Foreign contracts use strong canonical boundary-entry-plan commitments
rather than provider report fingerprints. A syscall's checked argument contract
is distinct from that calling plan: it covers every runtime value permitted by
its carriers, or exact retained constants, ranges, handle provenance, and
constraints justifying a narrower union. Syscall 0 is valid when the target
allows it. Module-local IDs and readable service names cannot replace this
evidence.

Each row classifies the union of authority reachable across all permitted
arguments; narrowing requires checked constraint evidence in the mechanism key.
An empty row means no class in this vocabulary is exercised—not that the leaf is
pure, nonblocking, interference-free, trusted, custody-safe, or object-confined.
Exact service reach and demanded operation stay visible.

The closed classes are filesystem content read/write, metadata query/mutation,
directory enumeration, namespace mutation, process input, process output,
process termination, machine control, port I/O, interrupt control, interrupt
entry, root-memory access, host network stack access, and off-machine network
transmission. Legacy broad `Filesystem`/`Process` risk summaries grant no
terminal permission. Separate cross-platform realizations back one portable
requirement; `Linux + Windows` means reach union, not provider choice.

### Physical network authority

Report which [network service](platform_services.md#network-reach) a machine may
call, whether selected mechanisms can use the host network stack, and whether
they can transmit off-machine using two independent physical classes:

| Physical class | When it applies |
| --- | --- |
| `HostNetworkStack` | A selected mechanism can use the host OS networking facilities, including a loopback-only socket. |
| `OffMachineNetworkTransmit` | A selected mechanism can cause traffic to leave the machine, including name queries, handshakes, acknowledgments, or application data. |

An in-memory recording provider exercises neither class. A socket proved
confined to loopback exercises only `HostNetworkStack` if its entire selected
path stays local; a remote-capable socket can exercise both. A device-backed
application protocol stack can exercise `OffMachineNetworkTransmit` without
using the host stack, while still needing device-access and custody evidence.

Classify the full behavior permitted by the checked mechanism and backing. For
example, a host resolver that can fall back from cache to a live query may
transmit off-machine even when a lookup hits cache. Excluding transmission
requires evidence covering every selected path; excluding abstract `NetworkSend`
alone still permits other traffic-sending calls.

## Consumer acceptance and replay

Permissions are explicit consumer inputs, never self-approving findings. A
supplied service row joins its exact schema and requirement to one method.
Binding construction may keep a partial table; final closure admission enforces
demand-completeness. Familiarity of a service grants a candidate no permission.

[Package review](../packages/review.md) records each permission as a blocking
obligation with exact service/requirement source custody; broad risk approval
never authorizes a terminal class. Direct compiles and retained-Terminal
re-entry compare checked package rows against project acceptance without
requiring an ecosystem receiving permission set; missing, changed, or duplicate
package rows reject. Explicit receiver admission separately checks offered
artifacts against its independently chosen policy (allowing unrelated policy
rows) and never mirrors project acceptance into that policy to force a pass.

Accepted-permission transport comes only from obligations accepted by fresh
root-policy replay. Re-entry binds the retained production report to the
accepted root's dependency closure, consumed sources, selected build machine,
invocation-local evaluation usage, build observations, and target (aggregate
sponsor/session peaks stay orchestration custody, not invocation ID). No
constructed policy, reconstructed proposal, or Terminal module grants package
admission. When requested, receiver admission carries its exact policy version
and strong commitment through replay against the native artifact; ordinary
artifact evidence never fabricates that verdict. Classification alone grants no
execution, installation, or invocation authority.

## Portable filesystem control and lifecycle authority

The six filesystem facets distinguish operations, not confined objects—raw
integer descriptors establish no object confinement. The dispositions below
apply to exact mechanisms and accepted contracts (requirement names are examples,
not classification keys):

| Cohort | Disposition under the stated contract |
| --- | --- |
| `read_link` | Metadata query of the stored link target—neither content read nor directory enumeration just because it returns a path. |
| `sync`, `sync_data` | Explicit empty for durability-only completion of existing changes. |
| `lock_file`, `lock_file_ex`, `unlock_file` | Explicit empty for ordinary locking/unlocking; there is no coordination class. |
| `seek`, `get_osfhandle`, `duplicate` | Explicit empty for accepted position, handle-representation, and alias operations. |
| `get_last_error`, `errno` | Explicit empty for recognized error-state observation, regardless of declaring service. |
| `close`, `find_close`, `close_handle` | Explicit empty only with an established ordinary-release contract, never automatically for generic raw-handle close. |

Locks can block peers and aliases can share state without mutating content or
metadata; adding a coordination class needs a concrete policy customer, a new
policy version/commitment, and revalidation. The six facets do not require six
core traits. Services permit classes and mechanisms exercise them—placing a
broad mechanism inside a raw filesystem service never shrinks it to
filesystem-only classes.

### Requested mutation versus incidental completion

Requesting or arming namespace mutation exercises namespace-mutation authority.
Ordinary release does not exercise it just because release completes another
actor's pending deletion, and durability-only sync is not a new logical write.
This is attribution policy, not an assumption against concurrent deletion.

Keep Windows shared-delete behavior—dropping `FILE_SHARE_DELETE` to get an empty
row breaks the protocol—and do not invent a portable POSIX delete-on-close flag.
Ordinary-empty release must rule out deletion attached to that handle (at open
or via a later disposition change) and all non-release behavior. A generic Win32
closer can drop the last kill-on-close job handle and terminate processes;
filesystem placement never narrows that leaf.

A completely classified broad leaf can fail filesystem-only containment; an
unknown or incompletely classified leaf fails classification. Both reject
realization, not source requirement formation. Demand-completeness never allows
fabricating a broad union for an unsupported leaf.

### Bounded occurrence-specific release proof

Use one retained occurrence, one exact mechanism-plus-checked-contract key, and
one classification. Constrained and unconstrained uses carry distinct keys, not
competing rows, so an unsupported unconstrained call never blocks an
independently proved constrained use.

The derivation must prove:

1. Successful acquisition under the exact object/argument contract, excluding
   attached deferred deletion.
2. Handle identity across aliases and control flow, ruling out unproved escape,
   storage, duplication, substitution, or foreign intervention.
3. Preservation across every intervening handle-taking call (empty or query-only
   authority is not a preservation contract).
4. One release on returning paths, no subsequent use, and permitted release
   behavior under explicit external-environment assumptions.

Constants, asserted proof digests, and method-name exceptions never satisfy
these obligations. Bind the constraint ID to the derivation and exact
occurrence; changed arguments, flow, calls, or contracts require re-proving.
Failure falls back only to a justified unconstrained classification—otherwise
reject, never keeping an unsupported narrowed row.

In an open/query/close sequence, access zero, `OPEN_EXISTING`, and
`BACKUP_SEMANTICS` without `DELETE_ON_CLOSE` are useful inputs, not proof of
object kind or full lifecycle. Check acquisition success before query or close
and keep read/write/delete sharing; paths need not be constant. An
`i64 in FileHandle` qualification alone cannot prove lifecycle because copies
can survive release and hit recycled handles. Bounded flow proof may reason over
the integer without making it linear; general owned opaque handles are not a
prerequisite.

Failed acquisition, escape, alias reuse, double close, handle-changing calls,
and stale or substituted proofs must block narrowing. External pending deletion
completed by ordinary close fits empty classification; deferred deletion
attached to that handle does not.

<a id="freestanding-machine-owner-authority"></a>

## Privileged services

Each checked instruction adds its catalog contract's required services to its
containing machine's reach, propagating through callers. Consuming projects must
accept new or widened critical reach per package and target under
[ordinary package acceptance](../packages/review.md#critical-service-audit-policy):

| Hardware service | What the package can reach |
| --- | --- |
| `InterruptControl` | Changing the current processor's interrupt mask (disabling, enabling, or restoring it). |
| `InterruptEntry` | Entry into an installed interrupt handler; acknowledging a device via an I/O port also adds `PortIo`. |
| `PortIo` | Reading or writing hardware I/O ports, scoped by the provider to specific ports. |
| `RootMemoryAccess` | Accessing physical memory via system-root authority; ordinary reads and writes in a borrowed buffer add none. |
| `MachineControl` | Broad processor control, including halting a CPU, switching active page tables, and unrestricted system-register writes. |

For example, `cli` or a save-and-mask helper contributes `InterruptControl`; if
a later revision also switches active page tables, package review surfaces the
added `MachineControl` reach. Compound ops account for every effect their
contract allows, while ordinary arithmetic and memory fences add no hardware
reach. At receiver admission, the
[physical classification](#two-axis-containment) of a mask-only leaf is likewise
`InterruptControl`; providers using extra mechanisms account for their actual
authority.

### Where the operation can run

For every output, the compiler checks that the selected target supports the
instruction and selected provider contracts cover its authority. Freestanding is
a target environment, not proof of machine ownership—retiring
`Build.freestanding`. If one build binds both firmware and a hosted process, the
compiler must reject a direct interrupt-mask change in the hosted output lacking
that privilege, even when the firmware contract grants it.

A Linux host can check and emit firmware for a machine-control target without
permission to alter the build host's interrupt mask; at runtime the receiver
supplies scoped authority. Psi tests may mask interrupts on an explicit modeled
CPU. Live port I/O needs authority for those ports, and publishing an interrupt
table needs consumer authority for that CPU and table. Hosted tests use the same
target or model contracts with no separate check-only grant. See
[interpreted assembly](../language/assembly.md#interpreted-execution),
[checked instructions](hardware_materialization.md#checked-instructions), and
[device access](../resources/device_access.md).

An untrusted binary's manifest is only a claim—permitted CPU instructions can
bypass it. Source-derived contracts rely on the trusted compiler, and locally
interpreting or lowering portable Psi never admits supplied native bytes.
[Executable installation](executable_installation.md) requires exact admitted
artifact and placed-byte provenance. Lower-rooted bootstrap assurance and
hardware control-flow hardening are separate layers. Admitted call/state exits
make neither opaque in-process code memory-safe nor its executable inventory
complete.
