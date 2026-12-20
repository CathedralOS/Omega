# Chapter 20: Memory layout and ABI

Most Omega code never thinks about bytes: `data` says what a value means, and
the compiler decides how to store it. This chapter covers the places where
bytes matter: foreign APIs, device registers, files, and wire formats.

## Zeroed storage and establishment

All-zero bytes are safe storage for every type, and a zeroed sum starts in its
first case:

```omega
data Inventory {
    gold: u32;          // zero: 0 gold
    items: [Item; 8];   // zero: 8 zeroed items
    label: [u8; 64];    // zero: 64 zero bytes
}
```

Whether zero is a *valid value* is a separate question. If a type's invariant
excludes zero, zeroed storage cannot be used until code constructs a valid
value in it ([Chapter 12](chapter_12_dependent_types.md#between-fields)). If
callers need an explicit "empty" state, publish a domain or sum case that says
so rather than relying on zero.

## Default and stable layouts

```omega
data Player {
    health: i32;
    gold: u32;
}
```

By default, the compiler may reorder fields, pack sum tags into unused bit
patterns, or elide storage altogether. Never assume field order, size, or
offsets.

When bytes must match an external layout, wrap the type where it is stored or
passed:

```omega
data WinHandle {
    value: u64;
}

machine consume(handle: @CLayout<WinHandle>) {
    inspect_handle(handle);
}
```

`WinHandle` stays layout-neutral. `CLayout<Value>` is an ordinary library type;
layout families are libraries, not compiler built-ins. Converting between
representations is an explicit, fallible `TryFrom`, never a silent cast. Slices
are not an ABI either—bind the foreign shape (pointer plus count, or
NUL-terminated bytes) and convert in a checked adapter.

## Size, alignment, and addresses

```omega
const player_bytes: u64 = size_of::<Player>();
const player_alignment: u64 = align_of::<Player>();

machine header_is_aligned(packet: @[u8]) -> bool8
    requires packet.length >= 16
{
    align_of(packet) >= 16      // alignment of this actual location
}

let code_address: address = address_of::<identity<u32>>();
let storage_address: address = address_of(@value);
```

An address is just a number; holding one grants no right to read or write it.

## Calling conventions and function tables

Omega uses its own calling convention by default. When foreign code expects a
different ABI, declare the calling policy on the boundary trait and bind the
entry in `build.omg`:

```omega
boundary trait PosixFilesystemLinuxX86ByteViews: Calling<LinuxX86ByteViewCalling> {
    machine read(file_descriptor: i32, buffer: @mutable [u8]) -> i64
        reaches FilesystemContentRead;
}
```

```omega
// In system's build machine
Build::bind_native::<PosixFilesystemLinuxX86ByteViews::read>(
    builder, linux_x86_64, ForeignBinding::Syscall { number: 0 }
);
```

Calling policies are authored in Omega packages—covering registers, stack
layout, and kernel entry—so foreign ABIs need no special compiler magic
([calling plans](../spec/build/calling_plans.md#authorship-and-evaluation)).

When a foreign API or firmware supplies a table of function pointers, Build
connects a boundary requirement to the table's field with
`FunctionFieldBinding`. Omega still checks arguments, borrow lifetimes, reach,
and authority ([function-table bindings](../spec/build/foreign_bindings.md#function-table-bindings),
[UEFI entry authority](../spec/build/uefi_entry.md#firmware-api-authority-and-storage-grants)).

## Access policies and externally mutable memory

A device register can change underneath you, and reading or writing it has side
effects. Platform packages expose registers through a view that permits only
the operations the hardware supports:

```omega
machine send(uart: @mutable (UartRegisters in DeviceRegisters), byte: u32) -> u32 {
    write(@mutable uart.transmit, byte);
    read(@uart.status)
}
```

Each `read` and `write` performs exactly one device access. Reading `transmit`,
writing `status`, or borrowing either as ordinary memory is rejected.

| Memory | Meaning |
| --- | --- |
| Stable | Ordinary RAM; unchanged while borrowed. |
| External | A device; every access is an event performed once. |
| Atomic | Shared between threads through atomic operations. |

See [access plans](../spec/resources/access.md) and
[device protocols](../spec/resources/device_access.md).

## Recast views

A recast borrows existing storage as another type:

```omega
let word: @u32 = @storage.word as @u32;
let header: @mutable Header = @mutable storage.bytes[offset] as @mutable Header;
let words: @mutable [u16] = @mutable storage.bytes as @mutable [u16];
```

The compiler checks size, alignment, and value validity. A mutable recast must
also leave the storage valid for its original type. Every byte is valid for
an unqualified `bool8`: reading `0x80` gives true without changing the byte.
Assigning true through the Boolean view writes `0x01`; assigning false writes
`0x00`. Any additional domain constraints still apply
([recasts](../spec/layouts/recasts.md)).

## Relationship to serialized bytes

In-memory layout and serialized formats are separate. Numbered fields let wire
formats survive renames:

```omega
data CounterDiskV1 {
    #1 counter: i32;
}

data CounterDiskV2 {
    #1 counter: i64;
    #2 timestamp_seconds: u64;
}

data CounterDisk {}

machine counter_v1_to_v2(previous: CounterDiskV1, output: @mutable CounterDiskV2)
    satisfies FormatMigration<CounterDisk, CounterDiskV1, CounterDiskV2>::migrate
{
    output.counter = previous.counter as i64;
    output.timestamp_seconds = 0;
}
```

A published format never changes: new versions are new types with explicit
migration machines, and `retired #<id>;` reserves removed numbers. Decoding
establishes only what the decoder checked and grants no authority
([codecs](../spec/layouts/codecs.md)).

## Where next

[Chapter 21](chapter_21_reflection.md) covers reflection, which layout policies
build on. Complete rules live in [layout plans](../spec/layouts/plans.md),
[core memory](../spec/resources/memory.md), and
[indexed linear custody](../spec/resources/indexed_custody.md).
