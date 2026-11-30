# MARK III Milestone 4 Blueprint: D11 (Win64 / SysV64 ABIs) + D13 (Scaled Arenas & O(1) Hash Lookups)

**Date:** 2026-11-29
**Governing Spec:** `wiki/spec/build/calling_plans.md`, `wiki/spec/terminal-psi/boundary_calls.md`.

---

## 1. D11 — Target-Aware Calling Convention (`emit.omg`, `pe64.omg`, `elf64.omg`)

### 1.1 ABI Constants & Parameterized Register Tables
- `ABI_WIN64: u8 = 1` (`rcx, rdx, r8, r9`, 32B shadow, >8B `sret` in `rcx`).
- `ABI_SYSV64: u8 = 2` (`rdi, rsi, rdx, rcx, r8, r9`, 0B shadow, >16B `sret` in `rdi`, 9..=16B return in `rax`+`rdx`).
- Pure helpers: `abi_reg_count(abi)`, `abi_shadow_bytes(abi)`, `arg_reg_rex(abi, k)` (`0x4C` for `r8`/`r9`, `0x48` otherwise), `arg_reg_modrm(abi, k)`, and `emit_rbp_rex_op(out, rex, op_byte, modrm, slot_index)`.

### 1.2 Static Outgoing Call Area & Stack Args (`k >= reg_cnt`)
- Scan `ir.insts[1..=ir.inst_count]` (2-state loop) for `has_call` and `max_phys_args`.
- Reserve `out_area = shadow_bytes + max(0, max_phys_args - reg_cnt) * 8` once in `emit_prologue`, aligning total `frame_bytes` to 16 bytes so `rsp % 16 == 0` before every `call`.
- Outgoing arg `k >= reg_cnt`: `[rsp + shadow_bytes + (k - reg_cnt) * 8]`.
- Incoming arg `k >= reg_cnt`: `[rbp + 16 + shadow_bytes + (k - reg_cnt) * 8]`.

### 1.3 `pe64.omg` Runtime Stubs & By-Value Aggregates / Tail Calls
- Switch `emit_io_call` and `pe64.omg` runtime stubs (`__rt_write_out`, `__rt_in_get`, `__rt_out_set`, `__rt_out_get`) from SysV `rdi`/`rsi` to Win64 `rcx`/`rdx`.
- `needs_sret(abi, ret_bytes)`: `ret_bytes > 8` (Win64) / `ret_bytes > 16` (SysV64). Reserve `sret_slot`, spill arg 0 to it, copy return words into `[sret]` and return `sret` in `rax`.
- By-value aggregate params (`field_count > 1`): Win64 passes pointer in 1 arg slot (callee copies); SysV64 passes 2-word in 2 consecutive regs (or both on stack), >2-word on stack.
- Tail calls (`jmp rel32`): only when `total_phys_args <= reg_cnt`, `!callee_needs_sret`, and no current-frame pointer arg; otherwise fall back to normal `call` + `ret`.

---

## 2. D13 — Scaled Arenas & O(1) Open-Addressed Hash Lookups

### 2.1 Scaled Capacities (Exported as `public const MAX_*`)
- `TokenStream.tokens`: `4096`
- `ProgramArena`: `files=32`, `imports=128`, `decls=512`, `params=1024`, `members=512`, `reqs=256`, `decl_buckets: [u16; 1024]`
- `FlatIR`: `places=128`, `vals=512`, `insts=512`, `blocks=32`, `call_args=128`, `place_buckets: [u16; 256]`
- `CheckState`: `place_*=128`, `val_*=512`, `rel_*=32` (with SoA `CfgStates`)
- `OutputBuffer`: `bytes=65536`, `fixups=2048`, `decl_*=512`, `block_*=32`
- `Pe64Image.bytes`: `66560` (64 KiB `.text`); `Elf64Image.bytes`: `65792` (64 KiB `.text`)
- Also fix `lower.omg` `lookup_qualified_decl` bound (`i < 64` -> `MAX_DECLS` / hash lookup).

### 2.2 FNV-1a + 2-State Linear-Probe Hash Tables
- `fnv1a_span(src, start, len)` (`u64 in Wrapping`, 2-state loop) + `fnv1a_mix_u64(h, parent_decl)`.
- Key `ProgramArena.decl_buckets[1024]` by `(name, parent_decl)` so nested `walk`/`step` machines across different outer machines never collide.
- Key `FlatIR.place_buckets[256]` by `name` (skipping anonymous temps with `name_len == 0`).
- Zero buckets in `reset_program` / `reset_flat_ir` via 2-state loops; probe with explicit `steps < cap` bound.
