# MARK III Milestone 14 Blueprint: Portable `.psi` (`PSITERM\0`) Wire Codec + AArch64 Hosted Targets (`linux_arm64`, `macos_arm64`, `windows_arm64`) + `build.omg` / CLI Driver

**Builds on:** M4 (`09_m4_abi_and_scaling.md` — scaled `MAX_*` arenas, `OutputBuffer`), M7 (`12_m7_traits_satisfies_boundaries.md` — `ProviderTable`, `ProgramEntry`), M13 (`18_m13_layouts_codecs_recasts.md` — `OP_ALIGN_OF_LOC = 82`, `CHK_WIRE_DECODE_TOTALITY = 76`).  
**Governing Specs:** `source-rust/subsystems/compiler/psi/artifact/wire/encoding.md`, `wiki/spec/build/embedding.md`, `wiki/spec/build/calling_plans.md`, `wiki/spec/build/entry_roots.md`, `wiki/spec/build/command_line.md`.

---

## 1. Portable `.psi` (`PSITERM\0`) Wire Codec & Interpreter (`pass4_psi/psi_wire.omg`)

### 1.1 Exact Wire Header, Framing, and Tag Tables (`encoding.md`)
`PSITERM\0` uses **fixed-width little-endian** counts (`u32`) and full-width integer payloads (with optional canonical minimal LEB128/zigzag helpers `put_uleb128` / `get_uleb128` shared with M13 `compact_binary` for variable-length auxiliary fields; canonical `PSITERM\0` rows follow `encoding.md` verbatim).

- **Header (12 bytes):**
  - `0..8`: Magic `PSITERM\0` (`[80, 83, 73, 84, 69, 82, 77, 0]`)
  - `8..10`: `FORMAT_MARKER: u16 = 311` (LE)
  - `10..12`: `VOCABULARY_MARKER: u16 = 143` (LE)
- **Ordered Top-Level Sections (matching `module_wire.rs` & `encoding.md`):**
  1. **Entry (`optional callable`):** `u8` (`0` absent; `1` + `u64` entry `machine_id`).
  2. **Identity Table:** `u32 count` + `count` UTF-8 strings (`u32 byte_len` + bytes), strictly ordered, no duplicates.
  3. **Type & Structural Catalog:** `u32 count` of `StructuralType` rows (`id: u64`, `kind: u8`, `flags: u8`, `byte_size: u64`, `align: u64`, `counted(fields)`).
  4. **Provider / Boundary Declarations:** `u32 count` of boundary slots + `u32 count` of provider selections (`slot_id`, `provider_id`, `target_tag`).
  5. **Machines Table:** `u32 count` of `Machine` rows, strictly increasing by `machine_id`:
     - `machine_id: u64`, `name_ident: u32`, `ret_type` (`scalar type` encoding), `counted(params)` (`value declaration`: `val_id: u64` + `scalar type` + `u64 qual_set = 0`), `counted(blocks)`.
  6. **Block Row:** `block_id: u64` + `counted(params)` + `counted(ops)` + `terminator`.
- **Closed-Sum `u8` Tag Tables (`encoding.md`):**
  - **Scalar Type:** `1` Boolean, `2` Integer (`kind: u8` [1 signed, 2 unsigned, 3 addr] + `width: u16`), `3` IEEE Float (`1` f32, `2` f64), `4` Callable (`u64` contract id).
  - **Operation Row:** `op_id: u64` + `static_reach: u8 (0|1)` + `result_tag: u8 (0 Unit, 1 Scalar + value_decl, 2 Structural)` + `op_tag: u8` + payload + `suspending: u8 (0|1)`.
  - **`FlatIR` -> `encoding.md` Operation Tag Mapping:**
    - `OP_CONST_INT` -> `1` (`IntegerConstant`: `u8(1=i128|2=u128)` + 16B LE), `OP_CONST_BOOL` -> `2` (`BooleanConstant`)
    - `OP_ADD_WRAP` -> `3`, `OP_SUB_WRAP` -> `5`, `OP_LOG_NOT` -> `9`, `OP_CMP_EQ` -> `11` (`IntegerEqual`), `OP_CMP_LT` -> `12`, `OP_CMP_LE` -> `13`
    - `OP_BIT_AND` -> `14`, `OP_BIT_OR` -> `15`, `OP_BIT_XOR` -> `16`, `OP_BIT_NOT` -> `19`, `OP_CAST` -> `20`/`21` (`IntegerWiden`/`IntegerExactCast`)
    - `OP_SHR` -> `22`, `OP_SHL` -> `23`, `OP_ADD_TRAP` -> `24`, `OP_SUB_TRAP` -> `25`, `OP_MUL_TRAP` -> `26`, `OP_DIV_TRAP` -> `27`, `OP_MOD_TRAP` -> `28`
    - `OP_CALL` -> `33` (`Call`) / `34` (`CallUnit`), Boundary call -> `35` (`BoundaryCall`)
    - `OP_READ` -> `62` (`PrimitiveScalarRead`), `OP_STORE` -> `43` (`WriteOnlyPrimitiveStore`), `OP_FIELD_READ` -> `47`, `OP_FIELD_WRITE` -> `46`
    - `OP_BORROW` -> `69` (`EstablishReference`), `OP_SLICE_READ` -> `56`, `OP_SLICE_WRITE` -> `63`, `OP_SLICE_LEN` -> `115`, `OP_MAKE_CASE` -> `42`/`83`, `OP_GET_TAG` -> `66`
    - Retired tags (`51`, `55`, `57`, `61`, `67`, `71`, `72`, `73`, `74`, `76`, `80`, `82`, `87`) **always reject**.
  - **Terminator Tags (`encoding.md`):**
    - `OP_RETURN` (scalar) -> `2` (`Return`: `edge_id` + `val_id` + `counted(cleanup)`)
    - `OP_RETURN` (unit) -> `13` (`ReturnUnit`: `edge_id` + `counted(cleanup)`)
    - `OP_JUMP` -> `14` (`Jump`: `edge_id` + `target_block_id` + args + cleanup)
    - `OP_BRANCH` -> `15` (`Conditional`: `cond_val_id` + `true_edge` + `false_edge`)
    - `ProcessExit` -> `17` (`ExternalCompletion`: `edge_id` + `boundary_id` + `u8(1)` + args)
    - `OP_UNREACHABLE` -> `4` (`Crash`: `edge_id` + `u8(1=Trap)`)
    - Retired terminator tags (`1`, `3`, `5`, `7`, `8`, `10`) **always reject**.

### 1.2 Data Structures & Fail-Closed Codec API (`pass4_psi/psi_wire.omg`)
```omega
public const PSI_MAX_BYTES: u64      = 65536;
public const PSI_FORMAT_MARKER: u16  = 311;
public const PSI_VOCAB_MARKER: u16   = 143;

public const PSI_ERR_NONE: u8        = 0;
public const PSI_ERR_MAGIC: u8       = 1; // Not "PSITERM\0"
public const PSI_ERR_VERSION: u8     = 2; // FORMAT_MARKER != 311 or VOCAB != 143
public const PSI_ERR_TRUNCATED: u8   = 3; // Unexpected EOF or count > remaining bytes
public const PSI_ERR_TRAILING: u8    = 4; // pos != len after final section
public const PSI_ERR_UNKNOWN_TAG: u8 = 5; // Unknown or retired closed-sum tag
public const PSI_ERR_ORDER: u8       = 6; // Non-strictly-increasing IDs or duplicate entry
public const PSI_ERR_LIMIT: u8       = 7; // Exceeds max_input_bytes / table capacity / work budget

public data PsiBuffer {
    bytes: [u8; 65536];
    len: u64;
    pos: u64;       // Read cursor during decode
    err_code: u8;   // PSI_ERR_*
    ok: bool;
}

// Flat decoded module (SoA, 1-based live entries, 0 = sentinel)
public data PsiModule {
    entry_machine_id: u64;
    machine_count: u64;          // <= 127
    machine_ids: [u64; 128];
    machine_ret_ty: [u16; 128];
    machine_first_blk: [u64; 128];
    machine_blk_count: [u64; 128];
    machine_first_param: [u64; 128];
    machine_param_count: [u64; 128];
    // Flat blocks, ops, and terminators across all machines:
    blk_count: u64;              // <= 512
    blk_first_op: [u64; 512];
    blk_op_count: [u64; 512];
    blk_term_tag: [u8; 512];
    blk_term_arg0: [u64; 512];   // val_id / target_blk / cond_val
    blk_term_arg1: [u64; 512];   // true_blk
    blk_term_arg2: [u64; 512];   // false_blk
    op_count: u64;               // <= 2048
    op_tag: [u8; 2048];
    op_res_ty: [u16; 2048];
    op_dst: [u64; 2048];
    op_arg0: [u64; 2048];
    op_arg1: [u64; 2048];
    op_imm: [u64; 2048];
    err_code: u8;
    ok: bool;
}
```
- **`encode_psi_module(prog: @ProgramArena, irs_mod: @PsiModule, out: @mutable PsiBuffer) -> bool`:** Emits header + sections in canonical sorted order. Refuses if `!prog.ok` or buffer overflows (`PSI_ERR_LIMIT`). Helper `append_checked_ir_to_psi(ir: @FlatIR, cs: @CheckState, m: @mutable PsiModule) -> bool` lowers each Pass-3-verified `FlatIR` into `PsiModule` (skipping `INST_ERASED` ops, mapping `OP_*` to canonical `encoding.md` tags).
- **`decode_psi_module(buf: @mutable PsiBuffer, max_input_bytes: u64, out: @mutable PsiModule) -> bool`:**
  1. Checks `buf.len <= max_input_bytes && buf.len >= 12`.
  2. Verifies `PSITERM\0`, `FORMAT_MARKER == 311`, `VOCABULARY_MARKER == 143`.
  3. Before every `counted(x)` loop, checks `count <= buf.len - buf.pos` (prevents OOM/DoS on corrupt counts).
  4. Validates every closed-sum tag (rejects unknown & retired tags with `PSI_ERR_UNKNOWN_TAG`), strictly increasing IDs (`PSI_ERR_ORDER`), and `buf.pos == buf.len` at end (`PSI_ERR_TRAILING`).
  5. **Lossless round-trip check:** `encode_psi_module` on a decoded `PsiModule` produces byte-for-byte identical output.

### 1.3 Portable Psi Interpreter (`run_psi_module`)
Implements `omega run` (`wiki/spec/build/embedding.md#standalone-execution-selection` & `#execution-and-interference`):
```omega
public const PSI_OUTCOME_RETURNED: u8 = 1;
public const PSI_OUTCOME_PAUSED: u8   = 2; // Work budget exhausted
public const PSI_OUTCOME_FAULTED: u8  = 3; // Trap / missing provider / bad op

public data PsiExecResult [copy] {
    outcome: u8;
    exit_code: u64;
    steps_used: u64;
}

public data PsiExecState {
    // Fixed call stack (max depth 32, max 128 value slots + 64 place slots per frame):
    frame_depth: u64;
    frame_mid: [u64; 32];
    frame_blk: [u64; 32];
    frame_pc: [u64; 32];
    vals: [u64; 4096];   // frame * 128 + val_id
    places: [u64; 2048]; // frame * 64 + place_id
    work_budget: u64;
    steps: u64;
}
```
- **`run_psi_module(m: @PsiModule, budget: u64, st: @mutable PsiExecState) -> PsiExecResult`:**
  - Two-state step loop (`step_check` -> `step_exec`) decrementing `budget`; returns `PSI_OUTCOME_PAUSED` when `steps >= budget`.
  - Executes every `encoding.md` op with exact carrier width masking/sign-extension and checked overflow/div-by-zero traps (`PSI_OUTCOME_FAULTED`), matching native execution semantics for **native/Psi agreement**.
  - Handles `ExternalCompletion` (`ProcessExit`, tag 17) as `PSI_OUTCOME_RETURNED` with the supplied exit code.

---

## 2. AArch64 Instruction Emitter (`pass4_emit/emit_arm64.omg`)

### 2.1 Fixed 32-Bit AArch64 Encoders (Little-Endian `u32` Words)
Every helper appends one 32-bit instruction via `push_u32_le(out, word)` using `u32 in Wrapping` for bit-packing. Register numbers: `0..=30` (`x0..x30`, `x29=FP`, `x30=LR`), `31` (`SP` or `XZR` per instruction).

| Mnemonic | Exact 32-bit Encoding (`u32`) |
| --- | --- |
| `add Xd, Xn, Xm` | `0x8B000000 \| (Rm << 16) \| (Rn << 5) \| Rd` |
| `add Xd, Xn, #uimm12` | `0x91000000 \| ((imm & 0xFFF) << 10) \| (Rn << 5) \| Rd` |
| `sub Xd, Xn, Xm` | `0xCB000000 \| (Rm << 16) \| (Rn << 5) \| Rd` |
| `sub Xd, Xn, #uimm12` | `0xD1000000 \| ((imm & 0xFFF) << 10) \| (Rn << 5) \| Rd` |
| `mul Xd, Xn, Xm` | `0x9B007C00 \| (Rm << 16) \| (Rn << 5) \| Rd` |
| `msub Xd, Xn, Xm, Xa` | `0x9B008000 \| (Rm << 16) \| (Ra << 10) \| (Rn << 5) \| Rd` |
| `sdiv` / `udiv Xd, Xn, Xm` | `0x9AC00C00` / `0x9AC00800` `\| (Rm << 16) \| (Rn << 5) \| Rd` |
| `and` / `orr` / `eor Xd, Xn, Xm` | `0x8A000000` / `0xAA000000` / `0xCA000000` `\| (Rm << 16) \| (Rn << 5) \| Rd` |
| `lsl` / `lsr` / `asr Xd, Xn, Xm` | `0x9AC02000` / `0x9AC02400` / `0x9AC02800` `\| (Rm << 16) \| (Rn << 5) \| Rd` |
| `neg Xd, Xm` (`sub Xd, XZR, Xm`) | `0xCB0003E0 \| (Rm << 16) \| Rd` |
| `mvn Xd, Xm` (`orn Xd, XZR, Xm`) | `0xAA2003E0 \| (Rm << 16) \| Rd` |
| `cmp Xn, Xm` (`subs XZR, Xn, Xm`) | `0xEB00001F \| (Rm << 16) \| (Rn << 5)` |
| `cset Xd, cond` | `0x9A9F07E0 \| (((cond ^ 1) & 0xF) << 12) \| Rd` (`EQ=0,NE=1,LO=3,LS=9,LT=11,LE=13`) |
| `b simm26` / `bl simm26` | `0x14000000` / `0x94000000` `\| (simm26 & 0x03FFFFFF)` (4B word delta) |
| `b.cond simm19` | `0x54000000 \| ((simm19 & 0x7FFFF) << 5) \| (cond & 0xF)` |
| `cbz` / `cbnz Xt, simm19` | `0xB4000000` / `0xB5000000` `\| ((simm19 & 0x7FFFF) << 5) \| Rt` |
| `blr Xn` / `ret` | `0xD63F0000 \| (Rn << 5)` / `0xD65F03C0` |
| `ldr` / `str Xt, [Xn, #uimm12*8]` | `0xF9400000` / `0xF9000000` `\| (((off >> 3) & 0xFFF) << 10) \| (Rn << 5) \| Rt` |
| `ldrb`/`ldrsb`/`ldrh`/`ldrsh`/`ldrsw` | `0x39400000`/`0x39800000`/`0x79400000`/`0x79800000`/`0xB9800000` (+ scaled `uimm12`) |
| `strb`/`strh`/`str Wt` | `0x39000000` / `0x79000000` / `0xB9000000` (+ scaled `uimm12`) |
| `stp x29, x30, [sp, #-16]!` | `0xA9BF7BFD` |
| `ldp x29, x30, [sp], #16` | `0xA8C17BFD` |
| `movz` / `movk Xd, #imm16, lsl #(hw*16)` | `0xD2800000` / `0xF2800000` `\| ((hw & 3) << 21) \| ((imm16 & 0xFFFF) << 5) \| Rd` |
| `adrp Xd, #page_delta` | `0x90000000 \| ((d & 3) << 29) \| (((d >> 2) & 0x7FFFF) << 5) \| Rd` |
| `svc #imm16` / `brk #imm16` | `0xD4000001 \| (imm << 5)` / `0xD4200000 \| (imm << 5)` |

### 2.2 AAPCS64 & Windows ARM64 Calling Convention
- **ABI Constants:** `ABI_AAPCS64: u8 = 3` (Linux/macOS ARM64), `ABI_WIN_ARM64: u8 = 4` (Windows ARM64).
- **Arguments & Returns:** First 8 integer/pointer args in `x0..x7`; arg `k >= 8` on stack at `[sp + (k - 8) * 8]` (caller) / `[x29 + 16 + (k - 8) * 8]` (callee). Return scalar in `x0` (9..16B in `x0, x1`; `>16B` indirect result pointer in `x8`).
- **Windows ARM64 Specifics:**
  - **`x18` is strictly reserved (TEB pointer)** — never read, written, or allocated as a scratch register.
  - Scratch registers used by `emit_arm64.omg`: `x9`, `x10`, `x11`, `x12` (caller-saved temporaries, disjoint from `x0..x7` args, `x8` sret, `x18` platform reg, `x29` FP, `x30` LR).
  - External IAT calls (`ExitProcess`, `GetStdHandle`, `WriteFile`): `adrp x16, page_delta` + `ldr x16, [x16, #page_off]` + `blr x16`.
- **Prologue / Epilogue & Frame Addressing:**
  - `frame_bytes = align_up(ir.frame_bytes + ir.val_count * 8 + out_stack_args, 16)` (guarantees 16-byte aligned `SP` at every `bl`/`blr`).
  - Prologue: `stp x29, x30, [sp, #-16]!`; `mov x29, sp` (`add x29, sp, #0`); `sub sp, sp, #frame_bytes` (or `movz x9, #frame_bytes; sub sp, sp, x9` if `> 4095`).
  - Slots addressed via **positive offset from `SP`** (or negative from `x29` via `sub x11, x29, #off`) using unsigned scaled `ldr`/`str` (range up to 32 KiB with zero unscaled-range failures).
  - Epilogue: `mov sp, x29` (`add sp, x29, #0`); `ldp x29, x30, [sp], #16`; `ret`.

### 2.3 Direct Lowering from `FlatIR` & Fixup Patching
- Parallel to `emit.omg`: `emit_arm64_append(ir: @FlatIR, cs: @CheckState, abi: u8, out: @mutable OutputBuffer) -> bool`.
- Refuses immediately if `!ir.ok || !cs.ok`. Skips `ir.inst_flags[i] == INST_ERASED`.
- **`Fixup` kinds:**
  - `FIXUP_A64_B26 = 3` (`b` / `bl` to `BlockId` or `DeclId`): patches `simm26 = (target_off - patch_pos) >> 2` into bits `0..26`.
  - `FIXUP_A64_B19 = 4` (`b.cond` / `cbz` / `cbnz` to `BlockId`): patches `simm19 = (target_off - patch_pos) >> 2` into bits `5..24`.
- `patch_arm64_fixups(out: @mutable OutputBuffer) -> bool` patches all pending fixups in a single 2-state loop, checking signed 19-bit / 26-bit range bounds and 4-byte alignment (fail-closed).

---

## 3. Remaining 3 Hosted Executable Emitters

All 3 wrap the verified, fixup-patched `OutputBuffer` from `emit_arm64.omg` with zero external assembler/linker.

### 3.1 `linux_arm64` (`pass4_emit/elf64_arm64.omg`)
- **Container:** `Elf64Arm64Image { bytes: [u8; 65792]; len: u64; ok: bool; }`.
- **Headers (120 bytes):**
  - ELF64 Header (`0x00..0x40`): `\x7FELF`, `ELFCLASS64 (2)`, `ELFDATA2LSB (1)`, `ET_EXEC (2)`, **`e_machine = EM_AARCH64 (183 / 0xB7)`**, `e_entry = 0x400078`, `e_phoff = 64`, `e_phnum = 1`.
  - `PT_LOAD` (`0x40..0x78`): `p_flags = PF_R | PF_X (5)`, `p_offset = 0`, `p_vaddr = p_paddr = 0x400000`, `p_filesz = p_memsz = total_len`, `p_align = 0x10000` (64 KiB page-safe for both 4K and 64K Linux ARM64 kernels).
- **`_start` Entry Stub (`0x78..0x88`, 16 bytes — 4 instructions):**
  1. `bl (16 + main_off) >> 2` — calls `ProgramEntry` (`x0` receives return/exit code)
  2. `movz x8, #94` (`0xD2800BC8`) — `SYS_exit_group` on Linux AArch64
  3. `svc #0` (`0xD4000001`) — kernel exit with `x0`
  4. `brk #0` (`0xD4200000`) — unreachable trap guard
- Followed verbatim at `0x88` by `OutputBuffer.bytes[0..out.len]` (4-byte aligned).

### 3.2 `macos_arm64` (`pass4_emit/macho64_arm64.omg`)
- **Container:** `MachO64Arm64Image { bytes: [u8; 81920]; len: u64; ok: bool; }` (16 KiB Apple Silicon page alignment `0x4000`).
- **Exact Layout (16 KiB-aligned segments):**
  - **`0x0000..0x0020` (32 B) `mach_header_64`:** `magic = 0xFEEDFACF`, `cputype = 0x0100000C` (`CPU_TYPE_ARM64`), `cpusubtype = 0`, `filetype = 2` (`MH_EXECUTE`), `ncmds = 7`, `sizeofcmds`, `flags = 0x00200085` (`MH_NOUNDEFS | MH_DYLDLINK | MH_TWOLEVEL | MH_PIE`).
  - **Load Commands (`ncmds = 7`):**
    1. `LC_SEGMENT_64` (`0x19`) `__PAGEZERO`: `vmaddr = 0`, `vmsize = 0x100000000`, `fileoff = 0`, `filesize = 0`, `prot = 0`.
    2. `LC_SEGMENT_64` (`0x19`) `__TEXT`: `vmaddr = 0x100000000`, `vmsize = 0x10000` (64 KiB), `fileoff = 0`, `filesize = 0x10000`, `maxprot = 7`, `initprot = 5` (`R|X`), 1 section `__text` (`addr = 0x100004000`, `offset = 0x4000`, `align = 2`).
    3. `LC_SEGMENT_64` (`0x19`) `__DATA`: `vmaddr = 0x100010000`, `vmsize = 0x4000`, `fileoff = 0x10000`, `filesize = 0`, `maxprot = 3`, `initprot = 3` (`R|W`).
    4. `LC_SEGMENT_64` (`0x19`) `__LINKEDIT`: `vmaddr = 0x100014000`, `vmsize = 0x4000`, `fileoff = 0x10000`, `filesize = sig_size`, `maxprot = 1`, `initprot = 1` (`R`).
    5. `LC_LOAD_DYLINKER` (`0x0E`): `/usr/lib/dyld`.
    6. `LC_LOAD_DYLIB` (`0x0C`): `/usr/lib/libSystem.B.dylib`.
    7. `LC_MAIN` (`0x80000028`): `entryoff = 0x4000`, `stacksize = 0`.
    *(Optional 8th command: `LC_CODE_SIGNATURE` (`0x1D`), `dataoff = 0x10000`, `datasize = sig_size`.)*
  - **`_main` Entry Stub at file offset `0x4000` (16 bytes):**
    1. `stp x29, x30, [sp, #-16]!`
    2. `bl (16 + main_off) >> 2`
    3. `ldp x29, x30, [sp], #16`
    4. `ret` (returns `w0` to `dyld`, which invokes `libSystem!exit(w0)`)
  - **Ad-Hoc `LC_CODE_SIGNATURE` Stub & Notes:**
    - Apple Silicon (`macos_arm64`) kernel requires a valid ad-hoc code signature (`CS_ADHOC = 0x2`) in `__LINKEDIT`.
    - Emit a structural `CS_SuperBlob` (`magic = 0xFADE0CC0`, `count = 1`) + `CS_CodeDirectory` (`magic = 0xFADE0C02`, `version = 0x20400`, `flags = 0x20002`, `hashType = 2` SHA-256, `pageSize = 12` [4 KiB], `nCodeSlots = code_limit / 4096`) filled via an internal pure-Omega SHA-256 helper (`sha256_page` in 2-state loop) so the emitted Mach-O executes directly on macOS ARM64 without requiring `codesign -s -` (with fallback note that `codesign --force --sign -` also refreshes it if needed).

### 3.3 `windows_arm64` (`pass4_emit/pe64_arm64.omg`)
- **Container:** `Pe64Arm64Image { bytes: [u8; 66560]; len: u64; ok: bool; }` (mirrors `pe64.omg` layout: 512B headers + 64 KiB `.text` at RVA `0x1000` / file `0x200` + 512B `.idata` at RVA `0x11000` / file `0x10200`).
- **Headers:**
  - DOS Header (`MZ`, `e_lfanew = 0x80`), `PE\0\0`, COFF Header **`Machine = 0xAA64 (43620)`** (`IMAGE_FILE_MACHINE_ARM64`), `NumberOfSections = 2`, `Characteristics = 0x0022`.
  - PE32+ Optional Header (`Magic = 0x20B`, `ImageBase = 0x140000000`, `AddressOfEntryPoint = 0x1000`, `Subsystem = 3` Console, `DllCharacteristics = 0x8160` — `HIGH_ENTROPY_VA | DYNAMIC_BASE | NX_COMPAT | TERMINAL_SERVER_AWARE`, `DataDirectory[1]` Import Table RVA `0x11000`, `DataDirectory[12]` IAT RVA `0x11058`).
- **`.idata` (RVA `0x11000`):** Imports from `KERNEL32.dll`:
  - `IAT[0]` (`0x11058`): `ExitProcess`
  - `IAT[1]` (`0x11060`): `GetStdHandle`
  - `IAT[2]` (`0x11068`): `WriteFile`
- **`_start` Entry Stub at RVA `0x1000` (file `0x200`, 24 bytes — 6 instructions):**
  1. `stp x29, x30, [sp, #-16]!`
  2. `bl (24 + main_off) >> 2` — calls `ProgramEntry`; exit code returned in `w0`/`x0`
  3. `adrp x16, 0x10` — page delta `(0x11000 - 0x1000) >> 12 = 16`
  4. `ldr x16, [x16, #0x058]` — loads `IAT[0]` (`KERNEL32.dll!ExitProcess`)
  5. `blr x16` — invokes `ExitProcess(w0)` (preserves `x18`)
  6. `brk #0`
- Followed verbatim at file `0x218` (4-byte aligned) by `OutputBuffer.bytes[0..out.len]`.

---

## 4. `build.omg` Parser & Standalone CLI Driver (`driver/cli.omg`)

### 4.1 `build.omg` Target & Provider Resolution (`driver/build_parse.omg`)
Parses `build.omg` using existing `lex/lexer.omg` into `ProviderTable` (from M7) and `BuildConfig`:
```omega
public const TGT_NONE: u8           = 0;
public const TGT_LINUX_X86_64: u8   = 1;
public const TGT_LINUX_ARM64: u8    = 2;
public const TGT_MACOS_ARM64: u8    = 3;
public const TGT_WINDOWS_X86_64: u8 = 4;
public const TGT_WINDOWS_ARM64: u8  = 5;

public data BuildConfig {
    product_name_start: u64;
    product_name_len: u64;
    entry_src_start: u64;      // `use main.omg as app;`
    entry_src_len: u64;
    bound_targets: u8;         // Bitmask (1 << TGT_*) of targets with `Build::bind(..., Target::ProgramEntry, ...)`
    target_entry_start: [u64; 6];
    target_entry_len: [u64; 6];
    err_pos: u64;
    ok: bool;
}
```
- Recognizes all 5 hosted targets (`linux_x86_64`, `linux_arm64`, `macos_arm64`, `windows_x86_64`, `windows_arm64`), `Build::bind(builder, <target>::ProgramEntry, <entry>)`, `Build::select_provider::<Slot, Provider>(builder, ...)`, and `Build::bind_native::<Req>(builder, target, locator)`.
- **Fail-closed rules (`wiki/spec/build/entry_roots.md`):**
  - Unknown target name or slot -> reject (`CHK_BUILD_UNKNOWN_TARGET = 77`).
  - Duplicate `ProgramEntry` binding for the same target -> reject (`CHK_BUILD_DUP_ENTRY = 78`).
  - Missing `ProgramEntry` binding for the selected `--target` -> reject (`CHK_BUILD_MISSING_ENTRY = 79`).
  - Inactive target rows still resolve target/slot names without requiring emission for that target.

### 4.2 Standalone CLI Driver (`driver/cli.omg`)
Matches `wiki/spec/build/embedding.md#standalone-execution-selection` and `wiki/spec/build/command_line.md#command-vocabulary`:
```omega
public const CMD_NONE: u8  = 0;
public const CMD_CHECK: u8 = 1; // `omega check <root.omg>` / `omega --check <root.omg>`
public const CMD_RUN: u8   = 2; // `omega run [--target <t>] [--max-psi-input-bytes <N>] <root.omg | app.psi>`
public const CMD_BUILD: u8 = 3; // `omega build [--target <t>] [--emit-psi <out.psi>] <root.omg>`

public data CliRequest [copy] {
    cmd: u8;
    target: u8;                // TGT_* (defaults to host target)
    input_is_psi: bool;        // True if input ends with `.psi`
    emit_psi: bool;            // True if `--emit-psi` requested
    max_psi_input_bytes: u64;  // Default PSI_MAX_BYTES (65536)
    input_start: u64;
    input_len: u64;
    out_start: u64;
    out_len: u64;
    ok: bool;
}
```
- **Dispatch Pipeline:**
  1. **`CMD_CHECK`:** `scan_file` -> `lower_machine` -> `check_machine` across all reachable machines; exit 0 on pass, exit 1 on any refusal.
  2. **`CMD_RUN`:**
     - If `.omg`: run Pass 1–3 -> `encode_psi_module` -> `decode_psi_module` (or direct `PsiModule`) -> `run_psi_module` with bounded work budget. `--target` selects target environment contracts/providers but **always interprets Psi** (never silently falls back to native execution).
     - If `.psi`: `decode_psi_module(buf, req.max_psi_input_bytes, m)` -> `run_psi_module`.
  3. **`CMD_BUILD`:**
     - Run Pass 1–3 -> if `emit_psi`, write `.psi` via `encode_psi_module`.
     - Dispatch native emission by `req.target`:
       - `TGT_WINDOWS_X86_64` -> `emit_x64(ABI_WIN64)` + `emit_pe64`
       - `TGT_LINUX_X86_64` -> `emit_x64(ABI_SYSV64)` + `emit_elf64`
       - `TGT_LINUX_ARM64` -> `emit_arm64(ABI_AAPCS64)` + `emit_elf64_arm64`
       - `TGT_MACOS_ARM64` -> `emit_arm64(ABI_AAPCS64)` + `emit_macho64_arm64`
       - `TGT_WINDOWS_ARM64` -> `emit_arm64(ABI_WIN_ARM64)` + `emit_pe64_arm64`

---

## 5. Focused Positive + Negative Twin Test Matrix (`driver/m14_test.omg`)

| # | Area | Positive Twin (Must Pass) | Negative Twin (Must Refuse) |
| --- | --- | --- | --- |
| 1 | **`.psi` Header & Round-Trip** | Encode checked `main() -> u8 { 40 + 2 }` to `PsiBuffer`, verify `PSITERM\0` + `311` + `143`, decode to `PsiModule`, re-encode byte-for-byte identical. | Corrupt magic byte (`PSITERX\0`) or stale `FORMAT_MARKER = 310` -> `decode_psi_module` returns `false` with `PSI_ERR_MAGIC` / `PSI_ERR_VERSION`. |
| 2 | **`.psi` Tag & Trailing Validation** | Multi-block `if`/`else` + `OP_CALL` encodes with tags `15`/`14`/`33`/`2` and decodes cleanly. | Inject retired op tag (`51` or `80`) or append 1 trailing byte -> rejects with `PSI_ERR_UNKNOWN_TAG` / `PSI_ERR_TRAILING`. |
| 3 | **`.psi` Limit & Truncation** | Valid `.psi` within `max_psi_input_bytes` decodes cleanly. | Truncate payload or set `count = 999999` or exceed `max_psi_input_bytes` -> rejects with `PSI_ERR_TRUNCATED` / `PSI_ERR_LIMIT` before allocation/loop. |
| 4 | **`run_psi_module` Agreement** | Interpret decoded `.psi` for `add(20, 22)` -> `PSI_OUTCOME_RETURNED`, `exit_code == 42` (matches native). | Exhaust work budget (`budget = 2` on 10-step loop) -> returns `PSI_OUTCOME_PAUSED` (never hangs or returns 0). |
| 5 | **AArch64 Instruction & Fixup** | Emit multi-block `FlatIR` (`add`, `sub`, `mul`, `cmp`/`cset`, `b.cond`, `bl`) -> `patch_arm64_fixups` succeeds, exact 32-bit LE words verified (`stp/ldp/ret`, `x18` untouched). | Emit with `!cs.ok` or out-of-range `b.cond` fixup -> `emit_arm64` / `patch_arm64_fixups` returns `false`. |
| 6 | **`linux_arm64` ELF64** | `emit_elf64_arm64` produces valid `\x7FELF`, `e_machine == 183`, `p_align == 0x10000`, `_start` has `movz x8, #94` + `svc #0`. | Unemitted `main_decl_id` or `out.len` not 4-byte aligned -> returns `false`, `img.ok == false`. |
| 7 | **`macos_arm64` Mach-O** | `emit_macho64_arm64` produces `0xFEEDFACF`, `CPU_TYPE_ARM64 (0x0100000C)`, `__PAGEZERO`/`__TEXT`/`__DATA`/`__LINKEDIT`, `LC_MAIN`, `LC_LOAD_DYLIB` (`/usr/lib/libSystem.B.dylib`), ad-hoc `LC_CODE_SIGNATURE` SuperBlob. | Oversized code buffer (`> 48 KiB`) or invalid entry offset -> returns `false`, `img.ok == false`. |
| 8 | **`windows_arm64` PE32+** | `emit_pe64_arm64` produces `MZ` + `PE\0\0`, `Machine == 0xAA64`, `.idata` with `KERNEL32.dll!ExitProcess`/`GetStdHandle`/`WriteFile`, `_start` `adrp`+`ldr`+`blr` targeting IAT `0x11058`. | Missing `main_decl_id` or code overflow -> returns `false`, `img.ok == false`. |
| 9 | **`build.omg` & CLI Dispatch** | Parse `build.omg` with all 5 targets; dispatch `check`, `run --target linux_arm64 app.omg`, `build --target windows_arm64 build.omg`. | Unknown `--target solaris_sparc`, duplicate `ProgramEntry` bind, or missing `ProgramEntry` for selected target -> rejects with `CHK_BUILD_*`. |

---

## 6. Checker Performance Guardrails

1. **Zero large struct copies:** Pass `PsiBuffer`, `PsiModule`, `PsiExecState`, `OutputBuffer`, `Elf64Arm64Image`, `MachO64Arm64Image`, `Pe64Arm64Image`, and `BuildConfig` exclusively by `@` / `@mutable` borrow. Never return large records by value.
2. **Strict 2-state bounded loops:** Every encoding, decoding, fixup-patching, SHA-256 hashing, and interpreter step loop uses the 2-state `walk`/`step` machine pattern with explicit upper bounds (`i < len && i < MAX_*`) so Pass 3's CFG state count stays `O(1)` per machine.
3. **SoA tables with ZII sentinel `0`:** `PsiModule` and `BuildConfig` use parallel flat primitive arrays (`[u64; N]`, `[u8; N]`) with slot `0` reserved, matching `ProgramArena` and `FlatIR`.
4. **Wrapping arithmetic for bit-packing & relocations:** Use `u32 in Wrapping` / `u64 in Wrapping` exclusively for AArch64 signed `simm19`/`simm26` masks, `adrp` page deltas, and SHA-256 rounds — zero spurious Pass 3 overflow obligations.
5. **Fail-closed pre-loop bounds checks:** In `decode_psi_module`, validate `count <= remaining_bytes && count <= MAX_CAP` before entering any `counted(x)` loop so malformed wire inputs reject in `O(1)` without unbounded work.
