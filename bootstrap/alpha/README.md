# Alpha tape executor

[Bootstrap stages](../README.md) · [Next — Beta](../beta/README.md)

Alpha is the execution floor: a small virtual machine with byte I/O,
fixed-width integer ops, bounded flat memory, branches, calls, halt, and trap.
[`SEMANTICS.md`](SEMANTICS.md) defines the tape machine.

AlphaBootstrapV5 provides 128 GiB of semantic memory while keeping the initial
stack offset `0x10000000`, all opcode behavior, and the 16 MiB stamped tape hole
(16,777,212 raw tape bytes). Executable sections cannot represent 128 GiB—the V4
image already hit the PE32+ image-size limit—so the seeds allocate `M` at
startup instead of using a static section: `VirtualAlloc` on Windows (an added
kernel32 import) and the `mmap` syscall on macOS arm64 (no new dylib; this
removes the 1.75 GiB `mem` zerofill). Host allocators return zeroed pages, so
`M` starts zeroed. Allocation failure traps at startup before copying any tape
bytes. Upper memory does not enlarge the downward-growing stack. The conformance
tests check zeroed upper bytes, byte and final-word stores, and the unchanged
first-call return-address slot without triggering bounds traps.

For large compiler tapes, count the four-byte length word separately from the
payload. The [compiled VM capacity test](../../tests/bootstrap/compiled_vm/test/main.omg)
calls code ending at the final payload byte and checks that emitting one more
byte fails. Increasing VM memory cannot enlarge the seed's tape section.

The [Gamma packed route](../../wiki/development/bootstrap/compiled-alpha.md)
fits its decoder, dictionary and token stream in that same payload. The decoder
expands ordinary Alpha instructions into the 128 MiB interval
`[0x28000000, 0x30000000)` between output and heap. It relocates the five jump
forms and `call`, leaving immediate data intact. Build and run
`tests/bootstrap/compiled_vm/source_test/build.omg` with `--compiler-only --large-alpha`
to exercise code larger than the raw payload and a late source refusal.

The macOS rebuild uses Xcode or `xcrun` CommandLineTools clang and SDK with
`-arch arm64 -isysroot SDK`. Modern dyld rejects `-Wl,-no_uuid` binaries, so an
`LC_UUID` load command is required. Because the linker generates a random UUID
each build, the committed binary zeroes those 16 payload bytes and re-signs ad
hoc. The Alpha/Beta test script verifies reproducibility by rebuilding, removing
the OS signature from both binaries, masking signature-coupled fields (UUID
payload, `LC_CODE_SIGNATURE` pointers, and `__LINKEDIT` sizes inflated by the
signature), and comparing every remaining byte. The committed binary was built
with CommandLineTools (Apple clang 17.0.0, build `clang-1700.6.4.2`, macOS SDK
26.2, Darwin 27), not patched from an older binary. Its disassembly reflects that
linker layout; the tape hole stays at file offset 32,768.

The Windows PE binary keeps the same file offsets. The static memory section is
gone: `.data` shrinks to registers and host scratch (`VirtualSize` and
`SizeOfUninitializedData` are `0x1000`), the tape section moves back to RVA
`0x4000`, the loader's absolute tape address is `0x140004000`, and `SizeOfImage`
is `0x1004000`. At startup, the loader reserves 128 GiB with
`kernel32!VirtualAlloc(NULL, 0x2000000000, MEM_RESERVE, PAGE_NOACCESS)` without
charging system commit upfront, installs a vectored exception handler via
`kernel32!AddVectoredExceptionHandler` that demand-commits 1 MiB chunks
(`PAGE_READONLY` in a two-slot zero ring released with
`kernel32!VirtualFree(..., MEM_DECOMMIT)` for read-only scans, and permanent
`PAGE_READWRITE` on write), traps on any allocation or handler-registration
failure, and stores `MEMSIZE`/`MEMSIZE-8` in callee-saved `r13`/`r14` because
`imm32` cannot encode 128 GiB. The tape hole stays at file offset `0x1400`.
Windows execution is tested: the binary rebuilds identically and runs, and its
divide/remainder handlers pre-check bad divisors just like the other seeds—Windows
would otherwise raise hardware `#DE` as `0xC0000094`/`0xC0000095`—routing both
cases to the audited illegal-instruction trap. See
[bounds conformance](../../tests/bootstrap/interpreted/alpha/README.md#bounds-conformance)
for the measured results.

The Linux x86-64 binary is a static ELF64 built from `alpha_x64_linux.s` with
GNU `as` and `ld -s --build-id=none` (binutils 2.38, Ubuntu)—byte-exact
reproducible with no imports or dynamic loader. It implements the same audited
VM as `alpha_x64_windows.hex` (same register layout, dispatch, and bounds
checks), replacing the four kernel32 calls with Linux syscalls
(`mmap`/`read`/`write`/`exit`). `mmap` uses `MAP_NORESERVE` to reserve 128 GiB
without swap accounting, matching the Windows lazy-commit design; failure traps
at startup. Because Linux turns hardware `#DE` into SIGFPE instead of Alpha's
Trap, divide and remainder pre-check divisor zero and `INT64_MIN / -1` just like
the arm64 seed. The `.tape` hole sits at file offset 12,288 (0x3000), `.data` at
0x402000, and text at 0x401000. Rebuild with:
`as --64 -o a.o alpha_x64_linux.s && ld -s -o alpha_x64_linux --build-id=none -e _start a.o`,
and compare directly against the committed file.
`tests/bootstrap/interpreted/alpha-beta-edge.sh` runs this check on Linux x86-64
when GNU `as`/`ld` are installed.

Because memory is allocated at startup, the
[PE32+ image-size limit of 2 GiB](https://learn.microsoft.com/en-us/windows/win32/debug/pe-format)
no longer caps it, and all containers stay small. The current memory size is not
a Gamma language limit.

Alpha has no text syntax, assembler grammar, type system, or proof kernel. The
bootstrap floor is one audited native Alpha seed plus the checked-in Beta
compiler tape, with no compiler framework or higher-level primitives. Host
stamping only embeds a raw tape; it does not compile code.

## Ratified bounds-hardening contract

[SEMANTICS section 8](SEMANTICS.md#8-bounds-and-fixed-capacity) maps failed
runtime range checks and oversized stamped tapes to the existing abnormal,
non-resumable Trap. A runtime trap keeps earlier stdout; a loader failure traps
before execution with empty stdout. Neither adds diagnostic bytes, new opcodes,
or higher-level resource errors.

All native implementations and the independent reference VM check fetch,
operand, data, and call/return stack ranges, and reject stamped lengths above
16,777,212 before copying. Dispatch checks the unsigned Alpha offset before
fetch, then checks the full instruction width via a 21-byte table. Data and
stack checks compare unsigned addresses against end-minus-width so arithmetic
cannot wrap into range. The arm64 seed keeps the memory size in a preserved
register. None adds extra semantic memory, a separate stack partition, or a new
exit outcome. The reference VM captures a call target before writing an
overlapping return address, matching the native seeds.

The macOS source and disassembly keep the same container layout except for the
startup `mmap` sequence in `__text`, the removed `mem` zerofill (`__bss` shrinks
to the registers page and I/O byte), and repacked linkedit tables. On Windows,
code grows slightly for allocation and register checks; the tape hole, file
offsets, and total file size stay identical.

Resolved bug: an earlier `alpha_arm64_macos` (SHA-256 `3a9cc311…`) encoded its
memory size as `movz x1/x23, #0x2000, lsl #32`—`0x200000000000` (32 TiB) instead
of `0x2000000000` (128 GiB). Rebuilding from the fixed `alpha_arm64_macos.s` on
macOS arm64 corrected both immediates to `movz …, #0x20`, updating the
disassembly, hash constants, and table below together. That rebuild also showed
that the old binary's ad-hoc signature was invalid (it could not run unmodified)
and that Darwin 27 dyld rejects binaries without `LC_UUID`, which is why the
committed binary keeps a zeroed-UUID load command. See
[bounds conformance](../../tests/bootstrap/interpreted/alpha/README.md#bounds-conformance)
for test coverage, limits, and Windows runs; macOS execution and rebuilds are
checked on a macOS host.

Windows host I/O scratch lives at RVAs `0x3800..0x381f`, right after the 256
eight-byte Alpha registers at `0x3000..0x37ff` (semantic memory is now the
`VirtualAlloc` block rather than `.data`). The two handles use `0x3800` and
`0x3808`, the byte buffer uses `0x3810`, and the count slot uses `0x3818`. The
8-byte count slot starts at zero; host I/O writes its low four bytes, leaving
the high half zero for word reads. Everything fits in the existing zeroed page.
Relocating eleven address immediates (22 bytes) fixed an earlier alias with
registers 16–19 without adding instructions or space. The
[register fixture](../../tests/bootstrap/interpreted/alpha/io-registers.hex)
verifies initial zeros, full-word preservation, and direct I/O operands; on
Windows it exits 0 with stdout `ABCDEF` for input `AB`, confirming registers
16–19 are untouched.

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

Seed selection and tape stamping live in `tools/bootstrap/alpha/`.
`tests/bootstrap/interpreted/alpha/container.sh` checks all three containers'
structure and stamping-hole layout on any host. Conformance tests and the
reference VM live in `tests/bootstrap/interpreted/alpha/`.
`tests/bootstrap/interpreted/alpha-beta-edge.sh` verifies behavior and optional
source rebuilds.

Trusted Beta lives in `bootstrap/beta/`. Its readable compiler source rebuilds
the checked-in tape byte-for-byte and supplies the next step to the Gamma
evaluator.

## Retention inventory

These SHA-256 hashes pin the exact committed container bytes (separate from
their conformance tests):

| Container | Bytes | SHA-256 |
| --- | ---: | --- |
| `alpha_arm64_macos` | 16,844,016 | `a8a198082d00458c2645ca388e07dc814166f4380f2a42104724e6185763624b` |
| `alpha_x64_windows.exe` | 16,782,336 | `4bf1f4ebc5d5daf4f4ad5636d8778650c88bc439940223f143e072f8d657fe60` |
| `alpha_x64_linux` | 16,789,856 | `39ccffa0303d07c0c1fee7dc40ded00e0e667b311836cdbced2768f868b775b1` |

| Retained files | Direct role | Deletion condition |
| --- | --- | --- |
| `SEMANTICS.md` | Canonical Alpha execution and raw-tape spec. | Replace only atomically with a new Alpha revision and all consumers. |
| `alpha_arm64_macos`, `alpha_arm64_macos.s`, `alpha_arm64_macos.lst` | Audited macOS arm64 VM, source, and disassembly. | Delete only if the platform is retired or replaced with an equally audited build. |
| `alpha_x64_windows.exe`, `alpha_x64_windows.hex` | Audited Windows x86-64 VM and listing. | Delete only if the platform is retired or replaced with an equally audited build. |
| `alpha_x64_linux`, `alpha_x64_linux.s`, `alpha_x64_linux.lst` | Audited Linux x86-64 VM, source, and disassembly. | Delete only if the platform is retired or replaced with an equally audited build. |
