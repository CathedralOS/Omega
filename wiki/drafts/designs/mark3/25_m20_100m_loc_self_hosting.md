# M20 Engineering Blueprint — 100M LOC Scaling & Stage-2 == Stage-3 Self-Hosting

## 1. Measured Compiler Footprint (`source/`)
- 17 active compiler files (~38k lines, ~1.91 MiB, ~4,500 declarations) across 6 packages (`omega_source`, `compiler_foundation`, `compiler_source_to_psi`, `compiler_psi_to_code`, `omega_interpreter`, `omega`), plus `omega_package_manager` after M19.
- Largest single file: `lower.omg` (~7.5k lines, ~90k tokens, ~665 machines).

## 2. Extent-Backed Growable SoA Arenas (100M LOC Architecture)
- Add `source/subsystems/compiler/foundation/arena_slab.omg` backed by `Extent in Granted & Vacant`, `Allocator`, and `Bump` (`@mutable [Element]` slice views).
- **Dual-Mode Slice Views:** Keep stack-allocated structs (`TokenStream`, `ProgramArena`, `FlatIR`, `OutputBuffer`, `Pe64Image`) as the zero-syscall fast path for unit tests (~30 ms bar). CLI and workspace builds use extent-backed `TokenStreamView`, `ProgramView`, `FlatIRView`, `OutputView`, `ImageView` with 2× growth and linear extent conservation.
- Widen `decl_buckets` and `Fixup.target_id` to `u32` (>65,535 decls); compute PE64/ELF64/Mach-O section RVAs and `SizeOfImage` dynamically to lift the 64 KiB `.text` cap.

## 3. Modular `.psi` Section 6 Interface Summaries (`source/subsystems/interpreter/psi_wire.omg`)
- Emit public declaration, type, field, contract, effect, WCSU, and write-frame summaries with `abi_hash` and `content_sha256` into `.psi` Section 6 behind an optional compatibility flag byte.
- Dependent packages call `load_psi_interface_summary` in Pass 1 without re-lexing or re-checking upstream packages ($O(\text{package size})$ time, $O(\max_P |P|)$ peak RAM).
- Topological package linker streams Section 5 bodies into one `OutputView` and patches cross-package `FIXUP_CALL`s.

## 4. Real Host CLI I/O & Self-Hosting Gaps to Close
- Wire `{system}/filesystem/filesystem.omg` (`Filesystem::metadata_path`, `read_all`, `write_all`) and `{system}/filesystem/filesystem_host.omg` (`Path`) into `source/application/cli.omg` and `build.omg`.
- Close 7 self-hosting gaps: (G1) growable slice views, (G2) dynamic PE64/ELF64/Mach-O + KERNEL32 IAT (`GetCommandLineA`, `VirtualAlloc/Free`, `CreateFileA`, `ReadFile`, `WriteFile`, `CloseHandle`, `GetFileSizeEx`, `GetStdHandle`, `ExitProcess`), (G3) `.rdata` for >32B string literals, (G4) `{pkg}/file.omg` imports via `.psi` summaries, (G5) Win64 `__chkstk` 4 KiB stack-probe loop for frames >= 4096 B, (G6) 32-bit scaled array indexing and fat-pointer stack args, (G7) `TimeDateStamp = 0` and topological iteration order.

## 5. Stage-1 -> Stage-2 -> Stage-3 Fixed-Point Proof
1. Stage-0 (`.\target\release\omega.exe`) builds `source/application/build.omg` -> `omega_stage1.exe`.
2. `omega_stage1.exe --self-test` passes all built-in test layers.
3. `omega_stage1.exe build source/application/build.omg -o omega_stage2.exe`.
4. `omega_stage2.exe --self-test` passes with identical stdout.
5. `omega_stage2.exe build source/application/build.omg -o omega_stage3.exe`.
6. Assert `SHA-256(omega_stage2.exe) == SHA-256(omega_stage3.exe)` byte-for-byte.

## 6. Test Plan (`source/application/m20_test.omg`, 8 Positive/Negative Twin Groups)
- G1: Growable slab and conservation; G2: >4096 tokens / >512 decls scaling; G3: `.psi` Section 6 summary round-trip and ABI mismatch refusal; G4: cross-package check/link without re-lexing; G5: >64 KiB `.text` + `.rdata` PE64/ELF64; G6: multi-package `build.omg` Kahn DAG and cycle refusal; G7: host filesystem read/write; G8: deterministic SHA-256 fixed point.
