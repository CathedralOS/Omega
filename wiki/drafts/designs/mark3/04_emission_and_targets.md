# Chapter 4: Emission & Targets (Pass 4)

**Purpose:** Define how Pass 4 turns a verified `FlatIR` (`Verdict::Ok`) into
actual output bytes — `.psi` wire format, Alpha bootstrap tape, or native
machine code (`x86_64` / `arm64` in ELF, Mach-O, or PE) — using flat arrays,
linear fixup patching, and zero external linkers.

**Status:** Draft (part of the [MARK III Architecture Plan](README.md)).

## Core Principle: Zero Checking Left

Pass 4 only runs when Pass 3 returns `Verdict::Ok`. Every bounds check,
overflow check, null/move check, and contract obligation has already been
discharged. Pass 4's only job is **mechanical byte emission**:

- No typechecking, no loan checking, no proof search.
- No hidden runtime overflow or bounds-check branches inserted behind the
  programmer's back (`Add[Trap]` emits a single bare `ADD` instruction!).
- Linear walk over `Block[1..B]` and `Inst[1..I]` → append bytes directly to
  `ProgramArena.OutputBuffer`.

## One `FlatIR` → Three Flat Emitters

```mermaid
flowchart LR
    IR["Checked FlatIR (ScratchArena)<br/>Verdict::Ok<br/>Blocks[], Insts[], Places[], Vals[]"]
    PA["Frozen ProgramArena<br/>Decl[], Type[] layouts"]

    subgraph Pass4["Pass 4: Target Emitter (linear scan)"]
        direction TB
        PSI["A. .psi Wire Emitter<br/>PSITERM\\0 canonical tables"]
        ALPHA["B. Alpha Tape Emitter<br/>22 opcodes, 256 regs, flat mem"]
        NATIVE["C. Native Emitter (x86-64 / ARM64)<br/>Frame Layout → Encode → Fixups → ELF/PE/Mach-O"]
    end

    OUT["OutputBuffer (ProgramArena)<br/>Contiguous final byte stream"]
    RESET["ScratchArena.pos = 0<br/>(next DeclId!)"]

    IR --> PSI
    IR --> ALPHA
    IR --> NATIVE
    PA -.->|"byte offsets & ABIs"| Pass4
    PSI --> OUT
    ALPHA --> OUT
    NATIVE --> OUT
    OUT --> RESET
```

## Exact POD Structs for Emission (in `ScratchArena` + `ProgramArena`)

```text
ValHome (8 bytes — indexed by ValId in ScratchArena):
  kind:   u8    // 0=None, 1=Reg, 2=StackSlot, 3=ConstImm
  reg:    u8    // physical register number (e.g. RAX=0, RCX=1, or Alpha r0..r255)
  _pad:   u16
  offset: i32   // frame-relative byte offset (if StackSlot) or imm32

BlockOffset (8 bytes — indexed by BlockId in ScratchArena):
  byte_pos: u32 // byte offset in OutputBuffer where this Block starts
  _pad:     u32

Fixup (16 bytes — flat array in ScratchArena for intra-machine branches,
       and in ProgramArena for cross-machine calls):
  kind:       u8    // 0=None, 1=Rel32Branch, 2=Rel32Call, 3=AlphaLabel24
  _pad:       u8
  _pad2:      u16
  patch_pos:  u32   // exact byte offset in OutputBuffer to overwrite
  target_id:  u32   // BlockId (intra-machine) or DeclId (cross-machine call)
  addend:     i32   // instruction-size adjustment (e.g. -4 for x86-64 rel32)
```

> **Why flat `Fixup[]` beats multi-pass assembly:** While walking `Insts[]`, a
> forward jump or call simply emits `00 00 00 00` and appends one 16-byte
> `Fixup`. At the end of the machine (for branches) and end of all machines
> (for calls), one tight linear loop patches every offset directly in
> `OutputBuffer` — no external assembler, no external linker.

## Primitive First, Optimize Only on Measurement (`/perfaware`)

1. **Alpha Bootstrap Emitter (v1):**
   - Assigns every `Place` and `Val` a fixed activation-frame offset relative to
     the frame pointer.
   - Each `Inst` loads operands into scratch registers `r1, r2`, runs 1 Alpha
     opcode, and stores the result.
   - Zero register allocator complexity. Keep it tiny and auditable; only add
     register homes if profiling `omega0 -> omega` proves load/store bandwidth
     is the binding limit.
2. **Native Emitter (`x86_64` / `arm64`):**
   - Straight linear-scan register assignment (or simple frame-slot fallback
     for spilled values) following the target's calling convention (`SysV`,
     `Win64`, `AAPCS64`).
   - Direct opcode byte encoding into `OutputBuffer`.
   - Fixed-size container header (`ELF64`, `PE32+`, or `Mach-O`) stamped at the
     front of `OutputBuffer`, pointing directly at the emitted `.text` and
     `.rodata` slices.
   - **Two real whole-image sync points (from [00_mark2_audit.md](00_mark2_audit.md)):**
     1. *Callee & dispatch-table closure:* Every reachable body and every
        populated dynamic-dispatch table slot must be emitted and relocated.
     2. *Bare-metal / UEFI handler stack bounds:* When emitting installed
        interrupt/exception handlers, verify the measured `MachineSummary.frame_bytes`
        across the handler's call closure fits its supplied stack view before
        publishing the image.

## Concrete Byte Output: `add_pair(p: @Pair) -> u32` (Proved Safe!)

Because Pass 3 proved `p.a + p.b <= u32::MAX`, Pass 4 emits **8 bytes** of
branchless x86-64 machine code:

```text
Inst[1]: Val[1] = Read(Place[2] p.a)        →  8B 07        mov eax, [rdi + 0]
Inst[2]: Val[2] = Read(Place[3] p.b)        →  8B 4F 04     mov ecx, [rdi + 4]
Inst[3]: Val[3] = Add[Trap](Val[1], Val[2]) →  01 C8        add eax, ecx     (0 overflow branch!)
Inst[4]: Return(Val[3])                     →  C3           ret
```

Total emitted bytes for `add_pair`: **8 bytes (`8B 07 8B 4F 04 01 C8 C3`)**.
Then `DeclOffset[2]` records its start byte in `OutputBuffer`,
`ScratchArena.pos = 0`, and the compiler loops straight to `Decl[3]` (`main`).

## Profiling & Testing Hook for Pass 4

- **Test (Native / Psi Agreement):** Run the emitted `.psi` on the Psi
  interpreter AND execute the emitted Alpha tape / native executable on the
  target host; assert identical exit code, stdout, stderr, and outputs.
- **Profile (`/perfaware`):** Repetition-test `emit_machine` over a checked
  `FlatIR`, measuring `cycles/inst`, emitted `bytes/sec`, and inspecting the
  disassembled native output (`The assembly is the ground truth`).
