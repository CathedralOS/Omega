# Alpha tape executor

[Bootstrap stages](../README.md) · [Next — Beta](../beta/README.md)

Alpha is the execution floor: a small virtual machine with byte I/O,
fixed-width integer ops, bounded flat memory, branches, calls, halt, and trap.
[`SEMANTICS.md`](SEMANTICS.md) defines the tape machine.

AlphaBootstrapV6 runs each raw tape on the same immutable host executable.
Write an eight-byte little-endian tape length, the exact tape bytes, and
the guest input to stdin. The loader lives in each VM. No helper executable,
temporary VM image, signature change or decoder is needed.

From the repository root, reproduce the Beta compiler with the selected seed.

```sh
OMEGA_REPO_ROOT=$PWD
. tools/bootstrap/paths.sh
. tools/bootstrap/alpha/seed_env.sh
run_alpha "$OMEGA_PATH_BETA_COMPILER_TAPE" < "$OMEGA_PATH_BETA_COMPILER_SOURCE" > /tmp/beta.tape
cmp /tmp/beta.tape "$OMEGA_PATH_BETA_COMPILER_TAPE"
```

## Ratified bounds-hardening contract

All three VMs reserve 128 GiB of zeroed memory using mmap or VirtualAlloc.
The loader checks the length before writing to memory, loops on short
reads, and traps on incomplete frames. The guest's return stack still
grows down from `0x10000000`. The VM checks instruction fetch, operands,
memory and call/return addresses against the full memory extent.
Programs own their layout within that extent. The
[Gamma backend](../gamma/compiler/README.md) places its value stack above
the sealed input so large programs can run in place.

Run `sh tests/bootstrap/interpreted/alpha-beta-edge.sh` to check the seed
identities, container structure, host behavior and available source rebuilds.
Use `--edge` to omit the toolchain-dependent rebuilds. Each rebuild compares
the complete executable. The Linux source uses GNU as and ld, the Windows
listing uses `xtask alpha-forge`, and macOS uses LLVM 19.1.7 (`llvm-mc` and
`ld64.lld`) with the checked-in libSystem link specification. That link uses
the original basename for the ad-hoc signature. The specification supplies
symbol names only. macOS supplies libSystem when the executable runs.

A byte match checks provenance. Run the behavior tests on each native host
to verify the host-specific calls, traps and process exit conventions.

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
SEMANTICS.md             AlphaBootstrapV6 execution and tape semantics
```

Seed selection and stream framing live in `tools/bootstrap/alpha/`.
`tests/bootstrap/interpreted/alpha/container.sh` checks all three containers'
structure and absence of embedded tape sections on any host. Conformance tests and the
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
| `alpha_arm64_macos` | 50,592 | `ce561026c470693ef5eb6b155b7ee343b5f1f5f078c9d76483989263ace2cb90` |
| `alpha_x64_windows.exe` | 5,120 | `18fac1182a2f86851a8b5fa5b2be159d42966c4f51806bc00384839535b06eba` |
| `alpha_x64_linux` | 10,528 | `f282d7ad00162eb9139256c496e45280ea4f9af39eaaab627b0aa0c67614be5c` |

| Retained files | Direct role | Deletion condition |
| --- | --- | --- |
| `SEMANTICS.md` | Canonical Alpha execution and raw-tape spec. | Replace only atomically with a new Alpha revision and all consumers. |
| `alpha_arm64_macos`, `alpha_arm64_macos.s`, `alpha_arm64_macos.lst` | Audited macOS arm64 VM, source, and disassembly. | Delete only if the platform is retired or replaced with an equally audited build. |
| `alpha_x64_windows.exe`, `alpha_x64_windows.hex` | Audited Windows x86-64 VM and listing. | Delete only if the platform is retired or replaced with an equally audited build. |
| `alpha_x64_linux`, `alpha_x64_linux.s`, `alpha_x64_linux.lst` | Audited Linux x86-64 VM, source, and disassembly. | Delete only if the platform is retired or replaced with an equally audited build. |
