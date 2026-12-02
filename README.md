<p align="center">
  <img alt="Omega — Proof-Checked · Systems Language · High Performance" src="wiki/assets/readme/hero-dark.svg#gh-dark-mode-only" width="900"><img alt="Omega — Proof-Checked · Systems Language · High Performance" src="wiki/assets/readme/hero-light.svg#gh-light-mode-only" width="900">
</p>

<p align="center">
<a href="wiki/language_guide/language_guide.md#gh-dark-mode-only"><img alt="Language Guide" src="wiki/assets/readme/nav-guide-dark.svg" width="126"></a><a href="wiki/language_guide/language_guide.md#gh-light-mode-only"><img alt="Language Guide" src="wiki/assets/readme/nav-guide-light.svg" width="126"></a>&nbsp;<a href="wiki/README.md#gh-dark-mode-only"><img alt="Specification" src="wiki/assets/readme/nav-spec-dark.svg" width="126"></a><a href="wiki/README.md#gh-light-mode-only"><img alt="Specification" src="wiki/assets/readme/nav-spec-light.svg" width="126"></a>&nbsp;<a href="samples#gh-dark-mode-only"><img alt="Examples" src="wiki/assets/readme/nav-samples-dark.svg" width="126"></a><a href="samples#gh-light-mode-only"><img alt="Examples" src="wiki/assets/readme/nav-samples-light.svg" width="126"></a>&nbsp;<a href="https://cathedralos.github.io/Omega/status/#gh-dark-mode-only"><img alt="Compiler Status" src="wiki/assets/readme/nav-status-dark.svg" width="126"></a><a href="https://cathedralos.github.io/Omega/status/#gh-light-mode-only"><img alt="Compiler Status" src="wiki/assets/readme/nav-status-light.svg" width="126"></a>&nbsp;<a href="wiki/drafts/measurements/README.md#gh-dark-mode-only"><img alt="Measurements" src="wiki/assets/readme/nav-metrics-dark.svg" width="126"></a><a href="wiki/drafts/measurements/README.md#gh-light-mode-only"><img alt="Measurements" src="wiki/assets/readme/nav-metrics-light.svg" width="126"></a>&nbsp;<a href="tools/vscode-omega/README.md#gh-dark-mode-only"><img alt="IDE Extension" src="wiki/assets/readme/nav-vscode-dark.svg" width="126"></a><a href="tools/vscode-omega/README.md#gh-light-mode-only"><img alt="IDE Extension" src="wiki/assets/readme/nav-vscode-light.svg" width="126"></a>
</p>

Omega is a systems language built around explicit state machines, mathematical proofs, and ownership of memory and resources. Its design aims to rule out classes of bugs while delivering C-level performance.

A proof covers the property a program declares and depends on its assumptions, including contracts with the operating system. In Omega, there is no general language-approved `unsafe` escape hatch. Even high performance low-level code works without this, using checked inline assembly instead.

Because Omega programs are state machines, your codebase becomes a queryable graph that answers hard questions quickly:
- Does a library API access the filesystem, including through its dependencies?
- Does a library API call crash? Does it provably terminate? Under what conditions?
- Can a library do anything fundamentally unsafe, like loading a dynamic library? In most cases, `reaches Unsafe` is considered malicious.
- Does a program perform well under load?

Omega is built for software where performance matters, security is crucial, and failure is costly. This ranges from user-facing apps, to aircraft systems, to OS kernels.

Its first major application is **[Cathedral](https://github.com/CathedralOS/Cathedral)**, an operating system being developed alongside the language. Cathedral applies the design to kernel problems: managing memory, controlling hardware, and running untrusted software.

Additionally, Omega can serve as a native language, interpreted language, or embeded scripted language:
- `omega build <target.omg>` to build a native application
- `omega run <target.omg>` to lower the Product to Psi and interpret it, or `omega run <program.psi>` to interpret saved Psi under the [standalone contract](wiki/spec/build/embedding.md#standalone-interpretation) ([CLI implementation status](source-rust/application/README.md#command-surface))
- Pull in Omega as a package to embed it as a scripting language

**Pre-Alpha.** The Rust compiler is under active development. The language
design is ahead of its implementation; native support is not finished. ([Contributing](#development))

<a id="language-overview"></a>
<p align="center">
  <img alt="Part I — Language Overview" src="wiki/assets/readme/part-overview-dark.svg#gh-dark-mode-only" width="900"><img alt="Part I — Language Overview" src="wiki/assets/readme/part-overview-light.svg#gh-light-mode-only" width="900">
</p>

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Failures Omega addresses &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

These are design guarantees, within the stated trust boundaries:

| Failure | Guarantee | Mechanism |
| --- | --- | --- |
| Use-after-free / double-free / dangling references | ✅ Prevented | Ownership, lifetimes, borrow-checking |
| Out-of-bounds reads and writes | ✅ Prevented | Access validity proofs |
| Stack overflow | ✅ Prevented | Worst case stack calculations and tail-recursion only |
| Data races | ✅ Prevented| Borrow-checking and synchronization. |
| Hidden or unexpected service reach | ✅ Prevented | Queryable call reachability graphs with no circumvention. |
| Deadlocks / indefinite waits | ✅ Prevented | Protocol proofs for accounted participants and waits ([concurrency specification](wiki/spec/language/concurrency.md#default-admission-obligation)). |
| Integer overflow / division by zero | 🌟 Prevented by default | Compile-time checked by default. |
| Unintended infinite loops | 🌟 Prevented by default | Termination proofs. |
| Dependency supply-chain attacks | 🌟 Preventable | Reviewable reach graphs, package manager reports. |
| Compiler supply-chain attacks | 🌟 Preventable | Auditable bootstrap chain. |

These guarantees rely on the contracts of external code and hardware. Calling
from Omega does not make safe a foreign function that lies about its memory
access, or an OS that breaks its contract.

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Machines &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

A machine defines behavior, its inputs, and its contract. It can look like an
ordinary function, but its contract is checked across calls. Here division may
crash only when its denominator is zero:

```omega
// This machine is obligated to report that it can crash when denominator is 0!
machine divide(
    numerator: u32,
    denominator: u32
) -> u32
crashes? Trap denominator == 0
{
    transition denominator == 0 {
        true -> zero_divisor()
        false -> (numerator / denominator)
    }

    machine zero_divisor() -> u32
    crashes Trap
    {
        crash Trap;
    }
}

// This machine cannot crash: it omits `crashes?`, and handles the crashy 0 case.
machine distribute_damage_to_enemies(
    total_damage: u32,
    enemy_count: u32
) -> u32
{
    transition enemy_count == 0 {
        true -> 0
        false -> divide(total_damage, enemy_count)
    }
}
```

`divide` uses `crashes? Trap denominator == 0` because it may crash with `Trap`
only under that condition (`zero_divisor` uses bare `crashes Trap` because it
always crashes). `distribute_damage_to_enemies` omits `crashes?`, which promises
no crash by default. The zero-enemy branch returns directly. On the other branch
the checker knows `enemy_count != 0`, so it proves this call cannot crash.

Remove the branch and call `divide` directly, and the caller must prove
a nonzero count another way or add `crashes? Trap` to permit the crash. This is
not exception handling or an assertion asking the compiler to trust the
programmer.

Longer control flow uses nested machines and explicit transitions. Proved
tail loops carry values and ownership without growing the call stack.
[Machines](wiki/language_guide/chapter_3_machines.md)
[Nested machines and transitions](wiki/language_guide/chapter_4_nested_machines_transitions.md)

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Data &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

The `data` keyword is the only way to describe data in Omega. A declaration
holds fields or cases, never both. Common fields belong in a record holding
a sum:

```omega
data User {
    id: u64;
    active: bool;
}

data Command {
    command_id: u64;
    op: Operation;

    data Operation {
        case GetUser(user_id: u64);
        case CountUsers;
        case DeleteUser(user_id: u64);
    }
}

machine targets_one_user(command: @Command) -> bool {
    let Command { command_id as _, op as operation } = command;

    match operation {
        Command::Operation::GetUser { user_id as _ } -> true
        Command::Operation::CountUsers -> false
        Command::Operation::DeleteUser { user_id as _ } -> true
    }
}
```

`command_id` is present regardless of the operation and can be read as
`command.command_id` without matching first. `user_id` exists only in GetUser
and DeleteUser. The `let` pattern reads the common field once and binds the
operation held in `op`. This pattern cannot fail for a valid Command; an
equivalent one-arm match is also allowed. The match patterns name only
payload fields; `as _` explicitly ignores values this helper does not need.
Nesting `Operation` scopes its name; the `op` field stores its value. See
[records and sums](wiki/spec/language/data_and_literals.md#records-sums-and-nested-declarations),
[data decomposition](wiki/spec/language/patterns.md#data-and-case-decomposition)
and [irrefutable bindings](wiki/spec/language/patterns.md#irrefutable-data-bindings).

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Domains and invariants &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

The data declaration's `requires` keeps every valid player's health
between 0 and 100. Named domains describe further facts: a player may respawn only
when dead and outside a cutscene, and respawning must leave them alive:

```omega
data Player
    requires self.health <= 100
{
    health: u32;
    in_cutscene: bool;
}

domain Player::Respawnable
requires
    self.health == 0 && !self.in_cutscene;

domain Player::Alive
requires
    self.health > 0;

machine respawn(player: @mutable Player)
requires
    player in Player::Respawnable
ensures
    player in Player::Alive
{
    player.health = 100;
}

machine update(player: @mutable Player) {
    transition player in Player::Respawnable {
        true -> respawn(player)
        false -> {}
    }
}
```

`requires` is the caller's obligation; `ensures` is the implementation's
obligation. The branch in `update` proves both respawn conditions, and
`respawn` proves `Alive` by setting health to 100. Test only for zero health
and the call is rejected: the cutscene condition is still unproved.

The branch tests ordinary fields; a domain adds no runtime tag or wrapper. The
default domain must hold whenever the whole value is observed; exclusive
access may break it briefly and restore it. Setting health to
100 makes the player `Alive` and keeps the default domain.

Ordinary machines can also prove mathematical theorems, and suitable
computations can run at compile time or be used in proofs without a separate
implementation.
[Domains](wiki/language_guide/chapter_8_domains.md) ·
[Invariant windows](wiki/language_guide/chapter_11_invariant_windows.md) ·
[Mathematical proofs](wiki/language_guide/chapter_10_compile_time_proofs.md)

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Advanced Data &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Suppose commands are sent as data. GetUser should produce a User, CountUsers a u64, and DeleteUser a bool indicating whether a user was deleted. A more complex declaration adds common metadata, stable identities for serialization, and GADT (generalized algebraic data type) constraints tying each command to its result type:

```omega
data Command<T>
requires
    ((self.op in Operation::GetUser) && T == User)
    || ((self.op in Operation::CountUsers) && T == u64)
    || ((self.op in Operation::DeleteUser) && T == bool)
{
    #1 request_id: u64;
    #2 requested_at_ms: u64;
    #3 sequence: u32;
    #4 op: Operation;

    data Operation {
        #10 case GetUser(#1 user_id: u64);
        #11 case CountUsers;
        #12 case DeleteUser(#1 user_id: u64);
    }
}

let accepted: Command<User> = Command<User> {
    op: Command<User>::Operation::GetUser { user_id: 42 },
    ..
}; // Accepted.
let rejected: Command<bool> = Command<bool> {
    op: Command<bool>::Operation::GetUser { user_id: 42 },
    ..
}; // Rejected: GetUser requires T == User.

machine execute<T>(
    connection: @mutable Database,
    command: @Command<T>
) -> Result<T, DatabaseError>
{
    let (_, _, _, operation) = command;

    transition operation {
        Command<T>::Operation::GetUser { user_id } -> database::get_user(connection, user_id)
        Command<T>::Operation::CountUsers -> database::count_users(connection)
        Command<T>::Operation::DeleteUser { user_id } -> database::delete_user(connection, user_id)
    }
}
```

The positional binding follows declaration order: request_id, requested_at_ms, sequence, then the `op` field. `_` ignores each metadata field. The transition keeps the original Command's domain facts, so each case arm knows the matching equality for T.

`Database`, `DatabaseError`, and the `database::` helper machines are application-defined; their implementations are omitted here. The helpers return `Result<User, DatabaseError>`, `Result<u64, DatabaseError>`, and `Result<bool, DatabaseError>`, respectively. Every arm therefore returns `Result<T, DatabaseError>` without a cast.

GetUser carries only an ID, not a User: T describes what executing the command produces. The second construction is invalid on purpose: changing only its type argument breaks that relationship. The explicit `..` sets omitted metadata fields to zero; without it, every runtime field must be given. It does not bypass the case constraint. See [case constraints and GADT-style refinement](wiki/language_guide/chapter_1_data_values_literals.md#constraints-on-individual-cases).

The `#N` identities are neither offsets nor runtime tags, and each payload numbers its fields separately. The two Command declarations above are alternative examples, not declarations for one module.

The same data can be stored in different layouts. A custom layout policy uses compile-time reflection to choose a layout, and the compiler checks it. The declarations below illustrate storage types, not implicit conversions. The unnumbered `User` record above is eligible for C layout:

```omega
// Instantiate under the standard Omega layout.
let user: User;

// Select C layout, which may be mandated by foreign API calls.
let user_c: CLayout<User>;
```

The numbered Command schema with its nested sum is not automatically eligible for that C-record policy. A library can instead encode it as protobuf using explicit byte storage and checked encode and decode operations; variable-length encoding is not just a fixed C-style layout.
[Layouts](wiki/spec/layouts/plans.md) · [Codecs](wiki/spec/layouts/codecs.md)

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Reach Reporting &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

A save-game operation needs to write its supplied file. It does not need to
upload the save or launch another process:

```omega
machine save_game(
    save_file: File,
    bytes: @[u8]
) -> IoResult
blocks?
reaches FilesystemContentWrite
{
    blocks? Filesystem::write(save_file, bytes)
}
```

`reaches FilesystemContentWrite` limits what this operation and everything it
calls may do. Adding network, Console or process-launch access anywhere in that
call chain fails to compile.

`blocks?` on the header and call site states that the worker may stay busy while
the operation waits; `suspends?` instead allows pausing the call and returning
control to its executor. Dropping `?` (`blocks` or `suspends`) asserts the
operation always blocks or suspends on every normal path, while omitting them
promises neither happens. Neither grants extra service access.

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Trust Boundaries &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Omega can check calls into a foreign library, but it cannot prove that the
library obeys its declared contract.

The system package declares the Windows clock operations with their service
reach and operational ceilings. Omitting `crashes?`, `blocks?`, `suspends?`,
and `terminates?` promises the safe defaults (no crash, no waiting, and
termination); `sleep` writes `blocks?` because it may block the worker.

```omega
use time_host.omg as time_host;

// From targets/windows_x86_64/time_host_impl.omg
boundary trait WindowsTimeRead {
    machine system_time_as_file_time(file_time: @mutable u64)
        reaches |time_host|::TimeHost;
    machine sleep(milliseconds: u32)
        reaches |time_host|::TimeHost
        blocks?;
    // Other clock operations omitted.
}
```

Its Build selects the DLL export for each declaration. Here is the binding
for `system_time_as_file_time` from `build.omg`.

```omega
use targets/windows_x86_64/time_host_impl.omg as clock;
use {omega}/language/core/external_binding.omg as native;

machine build(plan: @mutable BuildPlan) {
    plan.product = BuildProduct::Package { name: "system" };
    Build::bind_native::<|clock|::WindowsTimeRead::system_time_as_file_time>(
        plan, windows_x86_64,
        |native|::ForeignBinding::DllImport { import: |native|::DllImport::PeByName {
            library: "kernel32.dll", export: "GetSystemTimePreciseAsFileTime"
        } }
    );
    // Other system bindings omitted.
}
```

The caller can rely on the declared contract only if the DLL honors it. Omega
checks the caller's reach and writable output. The host supplies the DLL and
controls what it can do. [Windows requirement](source/library/system/targets/windows_x86_64/time_host_impl.omg) · [System Build](source/library/system/build.omg)

See [foreign bindings](wiki/spec/build/foreign_bindings.md#build-owned-native-binding)
and [reach contracts](wiki/spec/language/effects.md).

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Checked Inline Assembly &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Omega supports checkable inline assembly. You may only write assembly that the
compiler can prove is safe.

Here, copying a packet's 16-byte header still needs bounds, alignment and access
proofs, even when the instructions are handwritten:

```omega
asm machine copy_header(
    packet: @[u8],
    destination: @mutable [u8; 16]
)
requires packet.length >= 16
registers
    r10 = address_of(@packet[0]),
    r11 = address_of(@mutable destination[0]),
    r9b = align_of(packet) >= 16 && align_of(destination) >= 16
{
    test r9b, r9b;
    jz unaligned;
    transition -> aligned;

    asm machine aligned
        requires align_of(packet) >= 16 && align_of(destination) >= 16
    {
        movdqa xmm0, [r10];
        movdqa [r11], xmm0;
        jmp done;
    }

    asm machine unaligned {
        movdqu xmm0, [r10];
        movdqu [r11], xmm0;
        transition -> done;
    }

    asm machine done {
        ret;
    }
}
```

The packet length and destination type prove the bounds; the borrows grant
access. **Addresses are not authority**. Removing the length requirement or moving the store one byte forward
leaves an unproved memory access.

`transition` names the block that follows directly, without emitting a jump;
`jmp` branches. Both targets of a conditional jump are explicit, and register
clobbers are inferred.

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Hardware access &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Memory of the same size does not always allow the same operations.
Assume the platform's `DeviceRegisters` domain selects a policy for a
write-only transmit register:
writing sends data to the device, but borrowing it as ordinary read/write RAM
is not permitted. This example fails on purpose at the final borrow:

```omega
data UartRegisters {
    transmit: u32;
}

machine broken_reset(
    uart: @mutable (UartRegisters in DeviceRegisters)
)
reaches DeviceIo
{
    let mutable ram_word: u32 = 42;

    clear(@mutable ram_word); // Valid: Ordinary RAM.
    write(@mutable uart.transmit, 0);

    clear(@mutable uart.transmit); // Rejected: cannot borrow MMIO as RAM.

    machine clear(word: @mutable u32) {
        word = 0;
    }
}
```

The RAM borrow and explicit device write are permitted. The rejected call tries
to pass a device accessor to a helper requiring an ordinary RAM reference.
Even exclusive access to `uart` cannot create the missing access mode.
Recasts and checked assembly must respect that difference too.

The platform supplies the domain's access policy, independent layout and
mapping to the actual device. Omega checks against those contracts; it does not infer a datasheet from
a field name.

The same model extends to
[memory authority without runtime domain tags](wiki/spec/resources/extents.md)
and [provider selection under build policy](wiki/language_guide/chapter_19_capabilities_effects_boundaries.md).
[Device loans](wiki/spec/resources/device_access.md) ·
[Concurrency](wiki/language_guide/chapter_18_concurrency.md)

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Omega's big bets &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

| The bet | How Omega helps |
| --- | --- |
| High assurance and high performance become the baseline. | Correctness without sacrificing speed. |
| Malicious and buggy code proliferate. | Verify claims about capabilities, performance, and stability instead of trusting assertions. |
| Software permeates areas where failure is intolerable. | Guarantees strong enough for transportation, medicine, and operating systems. |
| Systems become increasingly distributed. | Checkable contracts across services and binaries, not just within one program. |
| Teams Become Smaller | Guarantees that nothing is broken. Better to know up front than find out in production. |
| Coding intelligence becomes powerful and cheap. | Design around checking abundant generated code, not merely making it easier to write. |
| Waste becomes unacceptable. | Stop treating garbage collection, emulation, and layers of bloat as unavoidable costs. |

<a id="libraries-and-orchestration"></a>
<p align="center">
  <img alt="Part II — Libraries &amp; Orchestration" src="wiki/assets/readme/part-libraries-dark.svg#gh-dark-mode-only" width="900"><img alt="Part II — Libraries &amp; Orchestration" src="wiki/assets/readme/part-libraries-light.svg#gh-light-mode-only" width="900">
</p>

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Fleet orchestration &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Since an Omega Application can use the compiler as a library, a normal Omega app can orchestrate complex multi-binary build flows.

For instance, an orchestrator can build a fleet of services while checking how they fit together. Each service owns its build. The release application owns the connections between services and the rules those connections must satisfy.

Suppose the public API must be able to reach My Account, and every route there must pass through Authorization.

<p align="center">
  <img alt="Orchestration Reachability Proof: Public API to Authorization to My Account, with direct and Logging bypasses blocked" src="wiki/assets/readme/plate-fleet-dark.svg#gh-dark-mode-only" width="900"><img alt="Orchestration Reachability Proof: Public API to Authorization to My Account, with direct and Logging bypasses blocked" src="wiki/assets/readme/plate-fleet-light.svg#gh-light-mode-only" width="900">
</p>

The release application asks each checked build which outgoing operations its entry points can invoke, including calls through helpers, callbacks, and selected providers. It combines those answers with its endpoint bindings and checks two things: **a route to My Account exists**, and **removing Authorization leaves no route**. Disconnecting My Account entirely fails the first. Both illegal paths fail the second check.

Of course, the guarantee depends on what each service can actually reach. If the API receives an unrestricted socket that can connect to My Account, the release application cannot rule out a bypass. If the installed transport confines the API to its declared peers, the check can use that guarantee.

[Querying outgoing operations from a checked entry](wiki/spec/build/declarations.md#outgoing-operations-from-a-checked-entry)

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Compiler Pipeline &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Omega checks source and publishes **Psi** in memory. The same compilation can
pass that program directly to the native compiler or prepare it for the Psi
interpreter. Use `--emit-psi` to save a portable `.psi` file for a later invocation.

<p align="center">
  <img alt="Omega Compiler Pipeline: Omega Source to Checked Psi to Native Code (Native Execution) and Interpreter (Host Sandbox)" src="wiki/assets/readme/plate-pipeline-dark.svg#gh-dark-mode-only" width="900"><img alt="Omega Compiler Pipeline: Omega Source to Checked Psi to Native Code (Native Execution) and Interpreter (Host Sandbox)" src="wiki/assets/readme/plate-pipeline-light.svg#gh-light-mode-only" width="900">
</p>

Psi is the portable output of source checking. A consumer reuses the checks a
trusted compiler made on that exact artifact; the interpreter enforces
operation safety and installed host permissions. When an artifact may run, and
what future untrusted interpretation requires, are defined in the
[product contract](wiki/spec/terminal-psi/product.md#publication-and-separate-consumption).
The [Build test comparison contract](wiki/spec/build/testing.md#comparing-native-and-psi-tests)
covers termination, stdout, stderr and outputs declared by the test.
The compiler's transformations are still trusted; native/Psi agreement covers
only the tested inputs and observations.
[Follow the pipeline →](source-rust/subsystems/compiler/README.md)

The separate [bootstrap chain](bootstrap/README.md) aims to build the compiler
from a small auditable starting point. You do not need it to work on the Rust
implementation.

<a id="development"></a>
<p align="center">
  <img alt="Part III — Development" src="wiki/assets/readme/part-development-dark.svg#gh-dark-mode-only" width="900"><img alt="Part III — Development" src="wiki/assets/readme/part-development-light.svg#gh-light-mode-only" width="900">
</p>

Current work puts finishing the Rust compiler ahead of self-hosting and the
bootstrap. The [compiler board](TASKS.md),
[optimizer board](TASKS_OPTIMIZER.md), and
[completion criteria](wiki/drafts/reference/rust_compiler_completion.md) describe the work.

Read [repository conventions](AGENTS.md#conventions-and-workflow) before changing
code. [Local testing](wiki/development/testing.md) covers focused checks and supported
development hosts.

Code kept for reference or piecemeal migration lives in the repository-root
`_recycling/` directory, organized by its former owner. [Archive index](_recycling/README.md)

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Explore &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

| If you want to… | Start here |
| --- | --- |
| Learn the language | [Language guide](wiki/language_guide/language_guide.md) |
| Look up an exact rule | [Language and toolchain specification](wiki/README.md) |
| Explore programs and library code | [Samples](samples) · [Bundled library](source/library) |
| Work on the current compiler | [Rust implementation](source-rust/README.md) |
| Read the self-hosted compiler sources | [Product source](source/README.md) |
| Understand bootstrap and trust | [Bootstrap](bootstrap/README.md) |
| Discuss a language change | [Proposals](wiki/proposals/README.md) · [Open decisions](OWNER_QUESTIONS.md) |

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Installation &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Published experimental bundles do not require Rust or a native linker.
On Apple Silicon macOS or Linux with Homebrew:

```sh
brew install cathedralos/omega/omega
```

Windows and other archive installs: [download a prerelease](https://github.com/CathedralOS/Omega/releases).
See [installation, a first native program, and upgrades](wiki/installation.md)
for supported hosts and instructions. Initial releases are unsigned and experimental.

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; Building from source &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Install Rust with `rustup`, clone this repository, and run from its root.
The checked-in toolchain file selects the required Rust version.

Start with a small precondition-checking case:

```sh
cargo run -p omega -- --check tests/fixtures/pass/constraints/scalar_requires_satisfied_by_literal/main.omg
```

It should succeed: its call passes `5` to a machine requiring a positive value.
This only checks source: no native program is built or run, and no debug
dumps are written. Add `--timings` to print stage durations and total time on
stderr; no timing file is written.

To limit the files the root build may read, list them (same syntax in
PowerShell and a POSIX shell):

```text
omega --build-input build.omg --build-input main.omg --build-input templates --optional-build-input local.cfg main.omg
```

Paths are exact UTF-8 `/`-separated names relative to the root source directory,
not host paths. A directory includes everything under it. List every root source
file the build reads; missing required, duplicate or nested entries are
rejected. Missing optional entries stay absent. Package preparation copies
the editable project without changing its permissions; dependencies keep their
own inputs.
The options apply to compilation, `--check`, `omega packages audit`, and new
package install/update commands, not `run`. Pass the same list to review, audit,
and compilation. A pending review keeps its list; `--resume` uses it
without repeating or overriding the input flags. Audit never changes acceptance.
Without these options, package inputs behave as before. They grant no
extra host access and publish no companion outputs. A changed build policy
still needs ordinary package acceptance.

For a full application, start with the [CLI example](samples/cli/basics/cli_mvp/README.md).
Its instructions separate the intended result from current compiler
limitations. The [command-line contract](wiki/spec/build/command_line.md) defines
subsystem routing, optional source rewriting and independent validator selection.

### <img src="wiki/assets/readme/sec-sigil-dark.svg#gh-dark-mode-only" width="20" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-sigil-light.svg#gh-light-mode-only" width="20" align="absmiddle" alt="">&nbsp; License &nbsp;<img src="wiki/assets/readme/sec-streak-dark.svg#gh-dark-mode-only" width="112" align="absmiddle" alt=""><img src="wiki/assets/readme/sec-streak-light.svg#gh-light-mode-only" width="112" align="absmiddle" alt="">

Licensed under either of

- Apache License, Version 2.0 ([LICENSE-APACHE](LICENSE-APACHE))
- MIT license ([LICENSE-MIT](LICENSE-MIT))

at your option.

Unless you explicitly state otherwise, any contribution intentionally submitted
for inclusion in this repository shall be dual licensed as above, without any
additional terms or conditions.

<p align="center">
  <img alt="Omega Cathedral Steps Footer" src="wiki/assets/readme/footer-stairs-dark.svg#gh-dark-mode-only" width="900"><img alt="Omega Cathedral Steps Footer" src="wiki/assets/readme/footer-stairs-light.svg#gh-light-mode-only" width="900">
</p>

<p align="center">
  <img alt="Omega Cathedral Portal Base Footer" src="wiki/assets/readme/footer-portal-dark.svg#gh-dark-mode-only" width="900"><img alt="Omega Cathedral Portal Base Footer" src="wiki/assets/readme/footer-portal-light.svg#gh-light-mode-only" width="900">
</p>
