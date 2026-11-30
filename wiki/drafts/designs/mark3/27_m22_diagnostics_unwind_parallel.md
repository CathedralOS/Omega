# M22 Engineering Blueprint — Shipping Toolchain Polish (Target-Neutral Unwind & Debug Info, Diagnostics Renderer, Parallel Package Waves & Differential Sweep)

## 1. Target-Neutral Unwind & Debug Info (`source/subsystems/compiler/psi-to-native/unwind_debug.omg`)
- Flat SoA `UnwindTable` (~12.8 KiB, `dirty: u8`-gated, 512 entries) + `LineMapTable` (~24.5 KiB, `dirty: u8`-gated, 2048 sorted entries) + `LineCursor` (O(N) incremental byte->line:col).
- Single-point recording in `emit_x64_append_debug` (`emit.omg`) and `emit_arm64_append_debug` (`emit_arm64.omg`) preserving existing APIs for Layers 1–12.
- **Per-container lowering (zero duplicated frame math):**
  - `pe64.omg` (`emit_pe64_debug`): `.pdata` (12B `RUNTIME_FUNCTION`) + `.xdata` (`UNWIND_INFO` v1, descending `CodeOffset` opcodes) + CodeView `"RSDS"` / `DEBUG_S_LINES` (`DataDirectory[3]` & `[6]`, `SizeOfHeaders = 1024`).
  - `pe64_arm64.omg` (`emit_pe64_arm64_debug`): 8B `RUNTIME_FUNCTION` + ARM64 `.xdata` (`alloc_s`/`alloc_m`, `set_fp`, `save_fplr_x`, `end`).
  - `elf64.omg` / `elf64_arm64.omg` (`emit_elf64*_debug`): shared DWARF `.eh_frame` (1 CIE `"zR"` `0x1B` + N FDEs) + DWARF v4 `.debug_line` + 5-entry `Elf64_Shdr` (`.text`, `.eh_frame`, `.debug_line`, `.shstrtab`).
  - `macho64_arm64.omg` (`emit_macho64_arm64_debug`): `__TEXT,__eh_frame` (`nsects=2`) + `__DWARF,__debug_line` + updated `LC_CODE_SIGNATURE` hashing every active 4 KiB page.

## 2. Human-Readable Diagnostics Renderer (`RC-DIAGNOSTICS`, `source/application/diagnostics.omg`)
- Zero-allocation `resolve_line_col(src, byte_pos) -> LineSpan` (LF & CRLF), complete `chk_message(code: u8) -> @[u8]` table covering all `CHK_*` codes `0..=173+`, `format_diagnostic` producing `file.omg:line:col: error[E<num>]: <msg>` + source line + `^^^` caret, and `print_diagnostic` leaf printer wired into `cli.omg`.

## 3. Parallel Package Wave Scheduler (`source/application/cli.omg`)
- `dirty`-gated `PackageJobQueue` (64 jobs, 64-bit `dep_mask`) + `schedule_next_wave` (`WAVE_READY` / `WAVE_COMPLETE` / `WAVE_CYCLE_ERR`) + `WorkerExecutor` trait (`SequentialExecutor` today, zero-change `ThreadPoolExecutor` drop-in once `{system}` exposes OS threads).

## 4. Layer Test Suite (`source/application/m22_test.omg`, 8 Groups) & `samples/` Differential Sweep
- G1–G5: target-neutral tables + all 5 container formats (including Mach-O SHA-256 tamper negative twin); G6: diagnostics formatting & LF/CRLF; G7: 4-package diamond wave scheduling & cycle refusal; G8: end-to-end multi-function line + unwind pipeline.
- Differential sweep comparing our compiled `omega.exe` vs `.\target\release\omega.exe` (`source-rust`) on representative `samples/cli/facts/core/` programs.
