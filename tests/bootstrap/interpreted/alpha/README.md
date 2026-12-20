# Alpha tests

These tests check the Alpha VM specification and its independent reference interpreter. The audited VM binaries and spec live in `bootstrap/alpha/`.

| Retained child/files | Role | Deletion condition |
| --- | --- | --- |
| `conformance.sh` | Tests every Alpha opcode and the selected seed profile. | Delete when a stronger executable suite covers every case. |
| `container.sh`, `container/` | Validates both audited seed containers on every host: checks expected hash/size (including the non-host seed), PE32+/Mach-O layout, tape hole offset matching section extent, and stamped output rules. | Delete when an identity or build check covers these container rules. |
| `bounds/` | Hand-encoded bounds tests shared by native and reference checks. | Delete when stronger tests cover these exact and off-by-one cases. |
| `native_exit/` | Runs a stamped seed in a native subprocess and maps its raw exit DWORD to a POSIX exit code, restoring byte-level checks on MSYS hosts that collapse other sign-bit-set codes to 127. | Delete when no host running the seed alters exit codes this way. |
| `io-registers.hex` | Shared raw-tape regression test for host scratch and register isolation. | Delete when stronger I/O tests cover its full-word and operand checks. |
| `parity.sh` | On Linux x86-64, runs the opcode suite and diamond edge cases on both `alpha_x64_linux` and the reference, failing on any exit-code or stdout mismatch. | Delete when the reference is removed or another check covers Linux parity. |
| `reference/` | Independent VM differential tests. | Delete when verified native equivalence replaces this diagnostic. |
| `tape-assembly/` | Off-chain assembler rebuild, differential, grammar, and example tests. | Delete with the tool or when stronger tests cover every rule. |

## Bounds conformance

`sh tests/bootstrap/interpreted/alpha/conformance.sh` runs the native bounds tests via `bounds/`; `sh tests/bootstrap/interpreted/alpha/reference/diamond-py.sh` runs the same short cases on the reference. Both work from the repository root on macOS arm64, Windows x64 (Git Bash), and Linux x86-64 using `omega` and the bootstrap tools. The native runner stamps copies directly to test invalid embedded lengths that the normal stamper rejects. It checks exact stdout (including empty output), empty stderr, and illegal-instruction termination instead of accepting arbitrary crashes. A 300-second timeout fails the test and never counts as a Trap.

Tests cover all 21 instruction widths at the end of memory, adjacent missing operands, invalid or wrapping jump targets and data addresses, unaligned and full-word round trips, untaken invalid jumps, mutable code, overlapping call operands and return storage, and loader limits. Because a non-control instruction at the exact end of memory can still trap on the next fetch, external output alone cannot prove its effect ran; review the native width tables and handlers alongside these tests.

Native-only full-profile loops test the last legal push at `sp = 8`, the next push at zero, the last legal return word, the next return at `MEMSIZE`, and a valid call after returning to `sp = MEMSIZE`. They run 33,554,432 calls or 201,326,592 returns directly, without a reduced profile or modified stack pointer. Run them alone with `build/bootstrap-tools/bounds/omega-program --stack-only` after building `tests/bootstrap/interpreted/alpha/bounds/build.omg`. The reference skips these large loops, though it still checks returning without a prior call, accessing above the stack origin, and overlapping call storage.

macOS arm64 and Linux x86-64 runs are verified for the binaries in the [seed inventory](../../../../bootstrap/alpha/README.md#retention-inventory). These tests do not prove native equivalence to the spec.

Windows x64 is measured under Git Bash with the selected seed: `bounds/` passes 78/78 native cases, the Beta rebuild reproduces its compiler byte for byte, `io-registers.hex` exits 0 with stdout `ABCDEF` for input `AB`, and all 34 `conformance.sh` cases pass. Previously, `div_zero_trap` and `div_ovf_trap` diverged because hardware divide faults (`0xC0000094`/`0xC0000095`) surfaced instead of the illegal-instruction handler. The PE seed now shares the divisor pre-check used by the Linux and arm64 seeds, so every trap reports `0xC000001D` (132 in the shell).

Git Bash still alters raw exit DWORDs: any sign-bit-set code besides `0xC000001D` appears as 127, so a halt whose register sign-extends (`div_neg` = 253, `mod_neg`/`read_eof` = 255, or the diamond's `jlt_signed`) loses its real byte in `$?`. The VM result was always right—PowerShell reads `$LASTEXITCODE = -3` for `-7/2`—only MSYS hid it. `conformance.sh` and `diamond-py.sh` therefore run the stamped binary via `native_exit/` on these hosts (`ALPHA_SEED_EXIT_COLLAPSED` in `seed_env.sh`): a Windows-native subprocess reads the real DWORD and returns 132 for `0xC000001D`, the raw DWORD for any unexpected exception (so a leaked `0xC0000094` never matches a valid exit), and the low byte otherwise.

## Register isolation

Both shell scripts run `io-registers.hex`, a 438-byte hand-written raw tape with comments. Given stdin `AB`, it must exit 0 with stdout `ABCDEF`. It checks that registers 16–19 start at zero, keep distinct 64-bit values across read, write, and EOF on another register, keep their values when used as write operands, and receive EOF when used as read operands. This catches an earlier bug where the Windows seed overlapped those registers with its host handles, byte buffer, and count slot. Both native and reference tests check the result, passing on macOS arm64, Windows x64, and the Omega reference VM.
