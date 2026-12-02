# Alpha tape executor

Alpha is the execution floor: a small virtual machine with byte I/O,
fixed-width integer operations, bounded flat memory, branches, calls, halt, and
trap. [`SEMANTICS.md`](SEMANTICS.md) defines the exact tape machine.

AlphaBootstrapV5 selects 128 GiB of semantic memory while preserving the
initial stack offset `0x10000000`, all opcode transitions, and the 16 MiB
stamped hole (16,777,212 raw tape bytes). No container section can express the
extent — the V4 image already sat at the PE32+ image-size bound — so both
seeds obtain `M` at startup instead of in a loadable section: `VirtualAlloc`
on Windows (an added kernel32 import) and the `mmap` syscall on macOS arm64
(no new dylib; the syscall drops the 1.75 GiB `mem` zerofill entirely). Host
allocators deliver zeroed pages, so `M` remains a flat zeroed array.
Allocation refusal is a startup trap before any tape byte is copied. Upper
memory does not extend the downward-growing stack. The conformance gate checks
zeroed upper bytes, byte and final-word stores, and the unchanged first-call
return-address location without invoking bounds traps.

The macOS source rebuild uses the selected Xcode or `xcrun` CommandLineTools
clang and SDK with `-arch arm64 -isysroot SDK`. An `LC_UUID` load command is
mandatory — modern dyld refuses `-Wl,-no_uuid` images outright — but the
linker stamps a fresh UUID per build, so the committed container zeroes the
16 payload bytes (a nondeterministic stamp, not load-bearing) and is then
re-signed ad hoc. The Alpha/Beta edge gate reproduces that recipe: rebuild,
remove the OS signature from both containers, mask the signature-coupled
fields (UUID payload, `LC_CODE_SIGNATURE` file pointers, and the `__LINKEDIT`
sizes the signature blob inflates), then compare — everything else must
match byte-for-byte. The current container was re-forged with the available
CommandLineTools toolchain (Apple clang 17.0.0, build `clang-1700.6.4.2`,
macOS SDK 26.2, Darwin 27), not by patching the older native binary. Its
audited disassembly reflects that linker layout; the tape hole remains at
file offset 32,768.

The Windows PE listing keeps the same file offsets.
The semantic memory section is gone entirely: `.data` shrinks to the registers
and host scratch page (`VirtualSize` and `SizeOfUninitializedData` are
`0x1000`), the tape section returns to RVA `0x4000`, the loader's absolute tape
address is `0x140004000`, and `SizeOfImage` is `0x1004000`. The loader reserves
the 128 GiB extent with `kernel32!VirtualAlloc(NULL, 0x2000000000, MEM_RESERVE,
PAGE_NOACCESS)` without charging the system commit limit upfront, installs a
vectored exception handler via `kernel32!AddVectoredExceptionHandler` that
demand-commits touched 1 MiB chunks (`PAGE_READONLY` in a two-slot zero ring
released with `kernel32!VirtualFree(..., MEM_DECOMMIT)` for read-only scans, and
permanent `PAGE_READWRITE` on write), traps on any allocation or registration
failure, and keeps `MEMSIZE`/`MEMSIZE-8` in callee-saved `r13`/`r14` because
`imm32` cannot encode the extent. The tape hole still begins at file offset
`0x1400`.
Windows execution is measured: the container reconstructs exactly and executes,
and its divide/remainder handlers carry the same divisor pre-check as the other
seeds — this host would deliver a hardware `#DE` as `0xC0000094`/`0xC0000095`,
so both faulting divisor forms take the audited illegal-instruction routine
instead. See [bounds conformance](../../tests/bootstrap/interpreted/alpha/README.md#bounds-conformance)
for the measured record.

The Linux x86-64 realization is a static ELF64 built from
`alpha_x64_linux.s` with GNU `as` and `ld -s --build-id=none` (binutils
2.38, Ubuntu) — byte-exact reproducible, no imports, no dynamic loader. The
interpreter is the same audited machine as `alpha_x64_windows.hex`:
identical register convention, opcode dispatch, and bounds checks; the four
kernel32 calls become Linux syscalls (`mmap`/`read`/`write`/`exit`). `mmap`
carries `MAP_NORESERVE` so the 128 GiB extent is reserved without swap
accounting, matching the PE's reserve-now/lazy-commit model; a refusal is
still a startup Trap. Because Linux delivers a hardware `#DE` as SIGFPE —
not the semantic Trap — the divide/remainder handlers pre-check divisor zero
and `INT64_MIN / -1` exactly as the arm64 seed does. The tape hole is the
`.tape` section at file offset 12,288 (0x3000); the registers/scratch page
is `.data` at 0x402000 and text at 0x401000. Rebuild for provenance:
`as --64 -o a.o alpha_x64_linux.s && ld -s -o alpha_x64_linux --build-id=none -e _start a.o`,
then compare the committed bytes directly.
`tests/bootstrap/interpreted/alpha-beta-edge.sh` runs that clone-serialization check on
Linux x86-64 hosts wherever GNU `as`/`ld` are present.

The extent is a startup allocation, so the
[PE32+ image-size limit of 2 GiB](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
no longer bounds it; both containers stay small. The current capacity is not a
language-level restriction on Gamma programs.

Alpha has no textual source language, assembler grammar, type system, or proof
kernel. The selected bootstrap floor consists of an audited native Alpha seed
plus the admitted Beta compiler tape.
It contains no compiler framework or higher-language primitive. Host stamping
packages a raw tape; it does not compile a language.

## Ratified bounds-hardening contract

[SEMANTICS section 8](SEMANTICS.md#8-bounds-and-fixed-capacity) assigns failed
runtime range checks and oversized stamped input to the existing abnormal,
non-resumable Trap. Runtime failure preserves prior stdout; loader failure occurs
before execution and has empty stdout. Neither adds diagnostic bytes, a new
opcode, or a higher-rung resource result.

Both native implementations and the independent reference check complete fetch,
operand, data, and call/return stack ranges, and reject a stamped length above
16,777,212 before copying. Dispatch checks the unsigned Alpha offset before
fetch, then the full instruction width using a 21-byte table. Data and stack
guards use unsigned end-minus-width comparisons; no address can wrap into an
admitted range. The arm64 implementation keeps the fixed extent in a preserved
native register. Neither adds semantic memory, a stack partition, or a new
outcome. The reference also captures a call's target before an overlapping
return-address write, as both native implementations do.

The macOS source and refreshed disassembly retain the existing container
layout apart from the startup `mmap` sequence in `__text`, the dropped `mem`
zerofill (`__bss` shrinks to the registers page plus the I/O byte), and the
mechanically repacked linkedit tables. On Windows the occupied code extent
grows for the allocation call and register compares; the tape hole, file
offsets, and total container size are unchanged.

Resolved divergence: the prior committed `alpha_arm64_macos` (SHA-256
`3a9cc311…`) encoded its startup extent as `movz x1/x23, #0x2000, lsl #32` —
`0x200000000000` (32 TiB) rather than the specified `0x2000000000` (128 GiB).
The container has been re-forged from the corrected
`alpha_arm64_macos.s` on a macOS arm64 host and now carries `movz …, #0x20`
at both immediates; the refreshed disassembly, bound identity constants, and
inventory row below moved together. Re-forge also surfaced two host facts the
recipe above records: the retired container's ad-hoc signature no longer
validated (it could never execute unmodified), and Darwin 27's dyld refuses
images with no `LC_UUID` at all, which is why the shipped bytes now keep a
zeroed-UUID load command.
See [bounds conformance](../../tests/bootstrap/interpreted/alpha/README.md#bounds-conformance) for
tested behavior, observation limits, and the measured Windows execution
record. macOS execution and source rebuild are checked on a macOS host.

Windows host I/O scratch occupies RVAs `0x3800..0x381f`, immediately after
the 256 eight-byte Alpha registers at `0x3000..0x37ff`; semantic memory is
now the `VirtualAlloc` extent rather than the `.data` that followed it. The two handles use `0x3800` and `0x3808`, the byte buffer
uses `0x3810`, and the count slot uses `0x3818`. The eight-byte count slot is
initially zero; host I/O writes its low four bytes, leaving the high half zero
for the native word read. All storage fits the existing writable zeroed page.
This corrects the former alias with registers 16–19 by relocating eleven
address immediates (22 binary bytes), without adding instructions or capacity.
The [register fixture](../../tests/bootstrap/interpreted/alpha/io-registers.hex) checks initial zero
values, full-word preservation, and direct I/O operands. On Windows it
returns exit 0 with stdout `ABCDEF` for input `AB`, so the host's I/O
scratch no longer aliases registers 16–19 at runtime either.

## Owned files

```text
alpha_x64_windows.exe    audited Windows x86-64 VM container
alpha_x64_windows.hex    annotated x86-64 audit listing
alpha_arm64_macos        audited macOS arm64 VM container
alpha_arm64_macos.s      hand-authored arm64 implementation
alpha_arm64_macos.lst    committed arm64 disassembly
alpha_x64_linux          audited Linux x86-64 VM container
alpha_x64_linux.s        hand-authored x86-64 implementation
alpha_x64_linux.lst      committed x86-64 disassembly
SEMANTICS.md             AlphaBootstrapV5 execution and tape semantics
```

Host seed selection and tape stamping live under `tools/bootstrap/alpha/`.
`tests/bootstrap/interpreted/alpha/container.sh` validates all three containers' native structure and
the stamping-hole contract on any host. Conformance and the independent reference
VM live under `tests/bootstrap/interpreted/alpha/`.
`tests/bootstrap/interpreted/alpha-beta-edge.sh` checks behavior and optional native-source
provenance.

Trusted Beta lives under `bootstrap/beta/`. Its readable compiler source
reconstructs the admitted tape byte-identically and supplies the next language
edge to the Gamma evaluator.

## Retention inventory

The selected native container identities are SHA-256 commitments to the exact
repository bytes, separate from their realization/conformance obligations:

| Container | Bytes | SHA-256 |
| --- | ---: | --- |
| `alpha_arm64_macos` | 16,844,016 | `a8a198082d00458c2645ca388e07dc814166f4380f2a42104724e6185763624b` |
| `alpha_x64_windows.exe` | 16,782,336 | `4bf1f4ebc5d5daf4f4ad5636d8778650c88bc439940223f143e072f8d657fe60` |
| `alpha_x64_linux` | 16,789,856 | `39ccffa0303d07c0c1fee7dc40ded00e0e667b311836cdbced2768f868b775b1` |

| Retained files | Direct role | Deletion condition |
| --- | --- | --- |
| `SEMANTICS.md` | Authoritative Alpha execution and raw-tape relation. | Replace only atomically with a ruled Alpha revision and every consumer. |
| `alpha_arm64_macos`, `alpha_arm64_macos.s`, `alpha_arm64_macos.lst` | Audited macOS arm64 realization, source, and listing. | Delete only with platform retirement or an equally audited replacement. |
| `alpha_x64_windows.exe`, `alpha_x64_windows.hex` | Audited Windows x86-64 realization and listing. | Delete only with platform retirement or an equally audited replacement. |
| `alpha_x64_linux`, `alpha_x64_linux.s`, `alpha_x64_linux.lst` | Audited Linux x86-64 realization, source, and listing. | Delete only with platform retirement or an equally audited replacement. |
