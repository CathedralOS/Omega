# Build observation custody

Rust implementation notes for the [observation contract](../../../../../wiki/spec/build/observations.md). The [Build host filesystem](../evaluation/host/filesystem/filesystem.rs) and its providers share a fixed catalog of 50 filesystem operations, keeping aliases and platform variants separate. Always resolve canonical toolchain requirements rather than user declarations with matching names.

## Preparation and authorization

Evaluate operands once, left to right, checking exact count and kinds (including unused ABI operands) before calling the provider. Prepared mutable operands keep their resolved place and capacity rather than copying bytes, since a later aliased operand may modify that storage before the call. Check transfers against prepared capacity and keep provider errors.

Each authorized path records operand position, access mode, Source or Output root, and relative UTF-8 path; resolving a root grants no access. Resolve symlinks and nested roots before recording a grant, and never store host paths. Path-like names, patterns, and link targets stay distinct from raw bytes and access grants.

Namespace changes authorize parent and leaf without following a leaf symlink; link-following opens authorize the resolved target. Hard links need write permission on both names. `open_at`/`unlink_at` accept one portable component; `read_link` returns link text without permission to follow it. Canonical or final path calls cannot expose package-absolute host paths—permitted rooted results must rebuild the same grant as a relative path. Unknown-handle failures keep their exact error without fabricating a path.

## Live operand validation and durable custody

The evaluator validates operands and provider outputs during each call without copying bulk data into the summary: read buffers, argument lists, returned paths, metadata, and before/after snapshots are never saved in build records. The summary records only operation, provider, outcome or error, authorized rooted paths, refusals, and logical-handle ownership. Selected input files and captured output trees hold the bytes.

The interpreter checks live handles at run time:

- Descriptor, native-handle, and find-handle operands carry logical IDs and, after typing, `Resolved`/`Null`/`Unknown` state; raw host tokens are not durable IDs.
- Lifetimes are monotonic. Duplicates and borrowed views stay linked to their origin, and closing one ends only its own lifetime. Unexpected success on an unknown handle traps; foreign-domain tokens fail before host access; recycled tokens never revive closed lifetimes.
- Virtual descriptor duplicates share file position. Source-read grants pass to duplicates and views, and mutating calls forbidden by a kept grant fail before host access or accounting changes.

Reads and directory ops write directly into checked prepared buffers; EOF and provider errors give ordinary results. Metadata encoding checks fields against `StatLayout` offsets, widths, and ABI layout (minimum 144 bytes). Buffer writes refuse truncation and leave untouched tails intact. No read-buffer, returned-path, or before/after copies are kept for transcripts.

## Deterministic provisions

These limits are compiler defaults, not language limits or OS memory/CPU isolation. The [package build session](../../../package-manager/review/build_session/build_session.rs) configures build work, BuildLog, attempt, live-resource, cell/Text, and result limits; standalone compilation receives no package-closure account from it. Check limits before allocating, copying, or mutating provider state, using checked arithmetic. Failed operations keep their partial usage rather than recording a successful observation.

| Account | Current default or rule |
| --- | --- |
| One byte input/transfer | 16 MiB. |
| Retained rooted paths | 16 MiB total; 4,096 bytes per path. |
| Kept rooted output locations | 256 MiB total. |
| Output namespace | 4,096 entries including root; 256 MiB logical bytes and max object size. |
| Package-closure build work | 100,000,000 logical evaluation units. |
| BuildLog | 16 MiB, including `write_line` newlines. |
| Filesystem attempts / live resources | 65,536 attempts / 4,096 live resources. |
| Live cells / Text | 1,048,576 cells / 64 MiB Text. |
| Successful result returned | 1,048,576 cells / 64 MiB Text, counted separately. |
| One invocation | 100,000 pure or 10,000,000 granted evaluation units per execution. |

The [filesystem sponsor](../evaluation/authority/filesystem/staging.rs) accounts for names per entry, file content once per object, symlink target bytes, and unlinked objects until their last handle closes. Reserve before host calls, commit on success, and release on failure; an operation cannot pay for its own reservation, and teardown reconciles the whole tree.

The [build sponsor](../model/accounting.rs) shares closure budgets and tracks invocation charges and peaks. Owned resources reserve before running the provider; borrowed views need no extra slot. Cell/Text aliases share one lease that the last alias frees. Completion requires releasing every live lease and separately validating the returned result transfer.

These limits exclude allocator overhead, non-Text scratch memory, and RSS. The synchronous transfer limit bounds its buffer, directory packing truncates kept names to 255 bytes, and an ambient find snapshot's 16 MiB cap is not a package budget. None of these bounds guarantee a general temporary-memory limit.

BuildLog is a separate checked operation—not Console stdout/stderr or a filesystem call—so keep it out of filesystem operation rows. Missing worker records stay explicitly unavailable rather than appearing as package-review or acceptance rows.
