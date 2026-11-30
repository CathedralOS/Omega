# M21 Engineering Blueprint — Native Codegen Performance (Linear-Scan Register Allocator, Peephole/Tail-Loop Opts & Head-to-Head Runtime Benchmark)

## 1. Compact Stack-Local `RegAllocPlan` (`source/subsystems/compiler/psi-to-native/regalloc.omg`, ~4.9 KiB)
- Zero bloat in `FlatIR`, `CheckState`, `CfgStates`, `ProgramArena`, or `OutputBuffer`.
- Single-pass O(N) live-interval scan (`val_def[512]`, `val_last_use[512]`), CFG & self-tail-call backedge extension (<= 8 backedges), scalar `Place` promotion (`place_reg[128]`), fused `cmp + branch` detection (`VF_FUSED_CMP`), foldable immediate detection (`VF_CONST_IMM` / `VF_FOLDED_ALL`), and linear-scan allocation with furthest-end-point spilling.
- **x86-64 Pools:** `rax`/`rsp`/`rbp` reserved; Win64 caller-saved `[r10, r11, r8, r9, rcx, rdx]` + callee-saved `[rbx, r12, r13, r14, r15, rsi, rdi]`; SysV64 caller-saved `[r10, r11, r8, r9, rsi, rdi, rcx, rdx]` + callee-saved `[rbx, r12..r15]`; FP/SIMD `xmm0..xmm4` (Win64) / `xmm0..xmm6` (SysV64).
- **AArch64 Pools:** `x18` strictly forbidden, `x29`/`x30`/`sp` frame, `x16`/`x17` scratch; caller-saved `x9..x15`; callee-saved `x19..x28`; FP/SIMD `v0..v7` (`v8..v15` untouched).

## 2. Peephole & Hot-Loop Optimizations (`emit.omg` & `emit_arm64.omg`)
- Direct reg-to-reg ALU (`add/sub/imul/and/or/xor/cmp`), 3-address `lea`, `inc`/`dec`, immediate folding (`simm8`/`simm32`/`imm8` shifts, `xor r32, r32` for 0), elided `mov r, r`.
- Fused `cmp + jcc` with fallthrough jump elision (`t_blk == cur_blk + 1` or `f_blk == cur_blk + 1`).
- **Zero-overhead self-tail-call loop lowering:** Rideau-Serpette-Leroy O(K) parallel-copy directly into `place_reg[param_0..k]` + direct `jmp body_entry_off` (`0` stack loads/stores, `0` prologue/epilogue per iteration).
- **Frameless leaf machines (`is_leaf_frameless == 1`):** 0-byte prologue, 1-byte `ret` on x86-64 / 4-byte `ret` on AArch64.
- Update pre-M21 byte-length assertions in `emit_test.omg` to assert frameless leaf emission, smaller code size, and behavioral equivalence.

## 3. Head-to-Head Runtime Benchmark Suite (`mark3` vs `source-rust`)
- 3 compute kernels (`bench_int_loop.omg` 100M iters, `bench_fib_crc.omg` 10M iters with parallel-copy cycle, `bench_fp_dot.omg` 10M iters `f64`) + `omega_stage2.exe` vs `omega_stage1.exe`.
- 5× timed runs minus ~6.6 ms Windows launch baseline; assert 100% exit/stdout parity; target >= 5× speedup over pre-M21 `mark3` and 1.0×–1.5× vs `source-rust`.
