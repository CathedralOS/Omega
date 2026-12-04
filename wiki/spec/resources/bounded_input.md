# Bounded byte input

This page specifies the library and boundary contract for bounded line input.
[Bounded growth](bounded_growth.md) owns container invariants;
[boundary calls](../terminal-psi/boundary_calls.md) own provider identity,
calls, and result custody.

## Destination and ownership

Input writes into a caller-supplied mutable byte slice. The slice's length sets
the maximum writable extent, not a request to grow storage. An ordinary fixed
array can lend its full range while keeping its fixed length. Reading neither
resizes an allocation nor updates slice extent or an owner's live-length
metadata. There is no new output descriptor, resizable-container primitive, or
implicit allocator selection.

The caller must supply valid writable storage and exclusive access for the
duration of the call. The provider must stay within that range and honor the
declared write and completion contract. OS memory-accessibility checks do not
establish an allocation's language-level extent. A selected external provider
still requires ordinary admission; caller bounds proofs do not prove that an
external implementation obeys them.

On normal return, the reported prefix holds the newly read bytes in order. The
operation writes only that prefix and leaves the rest of the destination
untouched. The returned count refers to the exact supplied slice, not another
buffer or hidden capacity. The caller may borrow that prefix or update its own
container length under the owner's contract. An ordinary slice exposes only
existing initialized elements, not spare capacity or uninitialized storage; any
owner-specific writable-window operation must independently prove its storage,
initialization, and lifetime rules.

## Line result and zero initialization

The library result in `source/library/system/console.omg` has this shape
(native provider and full caller support are still implementation obligations):

```omega
data LineReadResult {
    case Invalid;
    case LineComplete(count: u64);
    case EndOfInput(count: u64);
    case Full(count: u64);
    case Error(count: u64);
}
```

`Invalid` is the first, ZII-valid case. It means no read has completed—not EOF,
not an empty line, and not a recoverable OS error. Every normal return from
`read_line` produces one of the four counted cases, with
`count <= destination.length`, tying the written prefix to that call.
Constructing a matching value directly establishes no I/O observation. Non-Unit
results follow ordinary strict-use and case checks.

## Greedy stopping rules

`read_line` fills the destination from the logical byte stream until the first
matching condition below. It may wait for more input; it is not a nonblocking
poll for already-available bytes.

| Condition | Result and input consumption |
| --- | --- |
| Destination length is zero | `Full(0)`, without reading. |
| LF is read while room remains | Store LF and return `LineComplete(count)`, including LF in the positive count. |
| EOF is observed while room remains | `EndOfInput(count)`, keeping any partial final line; zero means EOF with no bytes read. |
| The next byte read fails | `Error(count)`, including every byte already stored. Failure before the first byte returns `Error(0)`. |
| Destination fills without LF | `Full(count)`, where count equals destination length; do not read another byte to check what follows. |

An LF in the last available slot produces `LineComplete`, not `Full`. Filling
the buffer before seeing EOF produces `Full`, even if the next observation would
be EOF. `Full` means only that the line has not finished yet, not that the line
is too long. The next call continues with the remaining input instead of
discarding or draining it, so repeated calls with larger or reused storage can
assemble a full line under ordinary length and resource checks.

Only byte `0x0A` ends a line. The reader preserves bytes verbatim, including
NUL, CR, and LF. It adds no terminator, performs no CRLF normalization, never
silently truncates, and never runs lossy character conversion. A full prefix
may stop mid-character in a multibyte encoding; text wrappers strip delimiters
or normalize explicitly.

`Console::read_byte` returns `ByteRead::Byte`, `ByteRead::Eof`, or
`ByteRead::Error`. Any input failure, including failing to prepare the stream
for byte reads, returns `Error`; the portable result carries no platform error
number. `Console::read_line` reports that failure with the count of bytes
already written. Untouched suffix bytes stay unchanged and already-consumed
bytes stay consumed, leaving the caller to decide how to handle the prefix or
retry. Both operations declare `reaches StandardInput`, `blocks?`, and
`terminates?`, with no crash routes.

## Library composition and target realization

Build line reading in shared checked library code over bounded byte input,
starting with the `read_byte` leaf. Target-specific implementations may satisfy
the line contract directly if they preserve its byte sequence, stopping reason,
logical input consumption, bounds, and operational envelope under ordinary
provider verification and admission. A richer target cannot change portable
semantics.

A provider backed by a captured finite byte sequence observes bytes and EOF.
The [Alpha tape reader](../../../bootstrap/alpha/SEMANTICS.md) provides that
interface, though its seed executable can report a host read failure with the
same word as EOF. Its byte/EOF interface therefore satisfies this contract only
for successfully captured finite input; adapting a live fallible stream must
preserve the host error before that distinction disappears.

POSIX `read(fd, buffer, count)` on Linux/macOS and Windows
`ReadFile(handle, buffer, count, ...)` take a maximum byte count and may return
fewer bytes than requested or less than a full line. A short read is not EOF;
the adapter must inspect the target's actual status and keep reading as needed.
Terminal modes and redirected input never justify assuming one OS call gives
portable line semantics. Native console encoding conversions belong to an
explicit text contract, not this raw-byte API.

Byte-at-a-time reading avoids read-ahead surplus, though it is not required for
performance. A buffered provider must retain any bytes read past a delimiter or
completed prefix for later logical reads, using explicit storage and stream
custody; it cannot discard surplus bytes or lose them when switching operations.
Hidden allocation and repeated external effects after suspension are forbidden.
Blocking, suspension, and progress rules compose as usual: a finite buffer
bounds successful appends, not how long input waits.

## Encoding and higher-level owners

UTF-8 is an imported library domain with checked recognition and preservation,
not a compiler-known predicate spelling or per-sample capacity declaration.
Predicate-only membership requires proof, never a privileged minter. Empty
bytes are valid UTF-8, but arbitrary writes do not preserve that property.
Validate the exact written prefix before qualifying it; neither the result tag
nor the rest of the destination proves its encoding. See
[encoding domains](../language/domains.md#byte-containers-and-encoding-domains).

Leave the raw destination unqualified when its contents do not need to stay
UTF-8. Higher-level text APIs may return validated views or explicit encoding
errors. Resizable containers, growth, owner-length updates, and allocator
authority belong to ordinary wrappers, not this low-level reader. A bounded
destination needs no advance proof that an entire input line fits: the checked
full-buffer outcome prevents out-of-range writes.

Size queries are optional source-specific protocols, not prerequisites for
reading. Available-byte counts are hints unless the source guarantees exact
item identity and stability. Finding a stream line's length can require reading
and explicit buffering. A stronger query-then-read guarantee requires a stable
item or reservation and cannot silently replace bounded-read outcomes.
