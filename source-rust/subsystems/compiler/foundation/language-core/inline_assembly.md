# Checked instruction catalog

[Assembly](../../../../../wiki/spec/language/assembly.md) defines the language. [inline_assembly.rs](src/inline_assembly/inline_assembly.rs) is the closed catalog of source instructions: shape, availability, target, required permissions, ordered operand constraints, ordering, flag flow, and clobbers. Listing an instruction here does not imply every compiler stage supports it.

The [interpreted execution contract](../../../../../wiki/spec/language/assembly.md#interpreted-execution) requires real executable semantics, not just footprint metadata. Use ordinary value, place, and transition operations where exact, and explicit contracted environment effects otherwise. Scratch registers and flags are block-local; authorized memory and declared machine or device state persist. Unsupported execution profiles are rejectedâ€”an encoder or Unit-returning stub does not prove interpretation. Adding an instruction requires support across every consumer, with pause/resume, effect, and refusal tests for the claimed profile.

## Where to add a form

For [new instruction forms](../../../../../wiki/spec/language/assembly.md#adding-instruction-forms), start with the facts that survive lowering.

| Family | What the producer owns | What still needs separate evidence |
| --- | --- | --- |
| Word arithmetic | The form binds operation and operand layout. The register view names a physical parent, read width and write policy. | A flag consumer requires a producer on every incoming path. A verbatim body requires exact encoding evidence. |
| Packed operations | Typed places describe inputs, outputs, lanes and immediate constraints. Reuse a packed operation only when the entire result and all effects agree. | `ClmulStepU64x2` XORs two products. A single selected product needs distinct semantics. Test feature requirements and exact encodings independently of scalar GPR support. |
| Machine effects | The contract describes authority, clobbers and ordering. A processor event preserves observable effects through Psi. | Check the environment model and native implementation for each profile. Catalog recognition of a cache or serialization operation alone proves neither. |

In Omega, check both `lower/assembly/instructions.omg` (the checked graph) and `lower/authored_assembly_lower.omg` (direct emission). In Rust see `side_table_lowering/platform/authored_assembly.rs`. All three should consume the same roles. Keep a separate destination even when its register aliases a source. The semantic operation alone cannot prove verbatim encoding or secret timing.

## How to read coverage

The unit test `catalog_exposure_counts_distinguish_aliases_and_refused_forms` resolves a fixture of ordinary spellings and the complete register and packed tables. Its unit is a distinct source contract, before operand widths or target options. Each contract is counted once. `movq` and `sysretq` add spellings to existing contracts. The fixture covers 463 spellings and 461 contracts.

| Exposure | Distinct contracts | Required evidence |
| --- | ---: | --- |
| Generated only | 2 | `lidt` and `eret` require a compiler-owned derivation. |
| Explicit refusal | 5 | `serialize` and `isb` need instruction-stream events. `invd`, `wbinvd` and `wbnoinvd` need cache effects and an execution environment. |
| Semantic data and control | 21 | Check typed inputs, outputs, exits and live flags. Arithmetic and products have no exact instruction encoding in published Psi. |
| Typed packed operations | 377 | Check each operation's lane, immediate, feature and target contracts. A portable operation does not certify an ISA mnemonic. |
| Tested verbatim identity | 1 | `nop` survives verbatim emission and may disappear in a semantic body. |
| Other target operations | 55 | Fences, hints, ports, processor state and privileged exits each need their own authority and execution checks. |

Use `cargo test --release -p omega --test checked_assembly_machine` for executable coverage. The tests run register aliases and word operations through source, saved Psi and native compilation. Separate fixtures exercise a supplied port and register environment, deny unrelated service authority and check the verbatim NOP in the native image. The wire tests reject two simultaneous versions of one physical parent. These are independent samples within each class. The table does not count the unmodeled mnemonic refusal lists or claim every contract runs on every target.

Omega records the vocabulary entry when reading the instruction tokens. Name resolution, typing and preparation use `walks_expressions` so branch labels and fence options never become ordinary operands. Both lowering routes use that same entry. A recognized entry still needs a valid execution route. The graph handles word products and incoming flags. Direct embedded assembly refuses those operations until it can enforce their dependencies. In the Rust compiler one resolved contract per expression instruction drives register allocation and lowering.

## Catalog families

| Catalog family | Current structured operands and distinctions |
| --- | --- |
| x86 `add`, `sub`, `test`, `jz`, `jnz` | A 32-bit write clears the high half of the physical register. A narrow read projects the low word. Local branches consume the current zero flag. |
| AArch64 `adds`, `subs`, `adcs` | W and X views share one parent. The two sources precede the destination write. ADCS takes a register and consumes C. Subtraction sets C on no borrow. |
| x86 and AArch64 `cmp` | Comparison preserves both operands. AArch64 accepts W0–W28 and X0–X28. Reserved and partial registers stay refused. |
| x86 `adcx`, `adox` | ADX is required. Both compute unsigned carry. ADCX reads and writes CF only. ADOX reads and writes OF only. The other chain and ZF survive. |
| x86 `mulx` and AArch64 `umulh` | MULX requires BMI2. The first destination gets the high word, the second the low word. The implicit factor is EDX or RDX. UMULH writes only the high half of a 64-bit product. Capture both inputs before publishing either output. Both forms preserve flags. |
| `jmp`, `hlt` | State-target jump or halt with no local post-state. |
| `mov` / `movq` | Structured move from a readable value to a writable Omega place. Lowers to a checked assignment, inheriting its origin, permission, and exact-type checks. Bracketed `[address]` operands stay rejected as unmodeled memory access; authorized memory uses a typed view index. |
| AArch64 `ldr` / `str` | Unordered memory transfers on a typed Omega place: `ldr <dest>, <place>` means `<dest> = <place>` and `str <value>, <place>` means `<place> = <value>`, keeping the origin, permission, and type rules a raw address lacks. Width-suffixed (`ldrb`/`strh`/...), offset/unscaled, acquire/release, and multi-register forms have different contracts and stay rejected. |
| x86 `in` / `out` | Exact `u16` port in DX and `u8` value/destination in AL; only catalog-allowed literals fit. |
| x86 `lfence` / `sfence` / `mfence` | Zero operands; load, store, or full ordering; no service reach or GPR clobbers. |
| AArch64 `dmb ld` / `dmb st` / `dmb sy` | Full-system access masks: LD orders prior reads before later reads/writes, ST orders writes, SY orders reads and writes. No runtime operands, permissions, or clobbers. Other scopes, reserved/numeric options, and `dsb` are unsupported. |
| x86 `cli` / `sti` | Requires MachineOwner; immediate IF clear versus interrupt recognition after STI's following instruction. |
| x86 structured `pushfq` / `popfq` | Exact `u64` writable/saved place; snapshots or restores flags with balanced RSP. Restore requires MachineOwner; literals are not saved-flags places. |
| x86 `rdmsr` / `wrmsr` | Exact `u32` ECX selector and `u64` EDX:EAX value, explicit read destination; requires MachineOwner. |
| x86 `sgdt` / `lgdt` | Stores or reads ten plain bytes via `@write [u8; 10]` (or `@mutable`) / `@[u8; 10]` (or `@mutable`). Both require MachineOwner and clobber R10 scratch. Numeric addresses and arbitrary 10-byte records grant no operand permission. |
| x86 control-register access | Exact `u64` places/values; CR0/2/3/4 reads and CR0/3/4 writes (including `mov cr3, reg` / `mov reg, cr3` and `mov reg, cr2`); requires MachineControl, and CR3 writes prove a 4 KiB page-aligned canonical physical address. |
| x86 `swapgs` | Zero operands; exchanges active `GS.base` and `IA32_KERNEL_GS_BASE` on privilege-boundary transitions; requires MachineControl and is tracked as a persistent machine-state regime so ordinary code never runs with user `GS.base`. |
| x86 `iretq` / `sysret` / `sysretq` | Checked non-local privilege-transition block exits requiring MachineControl + InterruptControl; `iretq` checks a 5-qword hardware frame (`rip, cs, rflags, rsp, ss` or `@frame` of `[u64; 5]`, with an optional trailing `@regs` of `[u64; 15]` ordered `[rax, rbx, rcx, rdx, rsi, rdi, rbp, r8, r9, r10, r11, r12, r13, r14, r15]` for full-context atomic GPR restoration), canonical `RIP`/`RSP`, valid Ring-0/Ring-3 selectors, and safe `RFLAGS`; `sysret`/`sysretq` checks canonical user `RCX`, safe `R11`, valid `STAR`/`LSTAR` MSR configuration, and in the 4-operand full-context form (`rip, rflags, user_rsp, @regs`) checks canonical user `RSP` and atomically switches to `user_rsp` while restoring the 13 non-`RCX`/non-`R11` GPRs from `@regs`. |
| x86 `fxsave64` / `fxrstor64` | Unprivileged (`reaches none`) 16-byte-aligned 512-byte buffer (`@mutable [u8; 512]` for `fxsave64`, `@[u8; 512]` for `fxrstor64`) with FPU/SSE/MXCSR `StatePlan` accounting and canonical floating-point control restoration before ordinary checked code resumes. |
| AArch64 system-register access | Exact `u64` places/values via `read_<sysreg>`/`write_<sysreg>` (architecturally `mrs`/`msr`); EL1 control, translation, and thread registers (SCTLR/TCR/TTBR0/TTBR1/MAIR/VBAR/TPIDR) plus read-only ESR_EL1/FAR_EL1; requires MachineOwner. Deferred-effect writes synchronize via caller-sequenced `isb`. |
| x86 `serialize` / AArch64 `isb` | Zero operands; serializes the instruction stream (completing prior instructions and re-synchronizing fetch), not memory ordering; UserChecked, no permissions, no clobbers. |
| x86 `pause` / AArch64 `yield` / `wfe` / `wfi` / `sev` / `sevl` / `nop` | Zero operands; core-elidable scheduler/pipeline hints with no semantic or machine-state requirement; UserChecked, no permissions, no clobbers. `nop` is target-neutral; AArch64 `wfe`/`wfi`/`sev`/`sevl` complete the hint set and may execute as no-ops. |
| `lidt`, `eret` | Deriver-only; `lidt` uses the consumer-authorized descriptor contract rather than an arbitrary address operand. |
| x86 `serialize` / `pause`; aarch64 `isb` / `yield` / `wfe` / `wfi` / `sev` / `sevl`; `nop` | Zero-operand pipeline directives: instruction-stream serialization and scheduling hints with no operand, service reach, or clobber. |
| x86 `wbinvd` / `invd` / `wbnoinvd` | Zero-operand serializing cache maintenance requiring MachineOwner, with no modeled operand place. `invd` discards dirty lines without writeback; `wbnoinvd` writes back without invalidating. Memory-operand cache instructions (`invlpg`, `clflush`) stay rejected until a memory contract exists. |

The catalog's operand and clobber constants govern emitted code, including scratch loads and stores; never hardcode their register lists or bytes into a language rule.

The parser rejects these recognized spellings for their real reason instead of reporting unknown text:
- General return, call, and indirect-branch spellings fail as hidden exits: x86 near/far/operand-size returns (`retn`/`retw`/`iret*`), far calls/jumps (`lcall`/`callf`/`jmpf`/`ljmpl`), AArch64 branch-consistent heads, and pointer-authenticated branches and returns.
- Unmodeled loads and stores fail for lacking a memory contract (unordered AArch64 `ldr`/`str` above is the exception): width/signed/unscaled/unprivileged variants, non-temporal and signed pairs, RCpc/limited-ordering acquire-release forms, the exclusive/LSE ordering grid including store-only (`st*`) aliases, 64-byte block forms, NEON structure loads/stores, x86 string/port-string bare and dword forms, stack/flag-store forms, far-pointer loads, `xsave`/`fxsave`, other descriptor-table memory operands, non-temporal stores, and `bound`.

Mnemonics are classified whole, so spellings with register-only forms (`movzx`, `cmpxchg`-free `bt*`, `smsw`, SSE `movsd`/`cmpsd`) stay unrecognized instead of inheriting the memory refusal. Register-only `mov`/`movq` is the decoded exception and follows ordinary assignment rules. Unknown mnemonics fail separately. Service-call candidates (`svc`/`hvc`/`smc`/`brk`, `syscall`/`sysenter`/`sysexit`), address math (`lea`), ordering (`dsb`, unsupported `dmb` scopes), and cache/TLB ops (`cl*`/`tlbi`/`ic`/`dc`) stay unrecognized until each has a contract. Target gates never substitute another ISA's instruction.

[Parsing](../../source-to-psi/pipeline/00_ingest/01_tokens-to-syntax-trees/src/assembly/parse.rs) records spelling, operands, clauses, and labels and checks separators. [Instruction preparation](../../source-to-psi/pipeline/00_ingest/02_syntax-trees-to-symbol-resolved-trees/src/declarations/assembly/assembly.rs) looks up contracts, checks transfer positions and the exact clobber union, and builds the block graph. Requires/ensures clauses become assertions around the instructions, with a proof-neutral entry marker for ensures-only blocks. Assertions use exact block-point facts and reject stale postconditions on written places.

Each build output needs a target supporting its instructions and a selected provider permitted to touch that hardware. A build targeting both firmware and a hosted process checks those permissions independently (see [Build permissions](../../../../../wiki/spec/build/permissions.md#where-the-operation-can-run)).

The [implicit freestanding entry plan](../../psi-to-code/targets/calling-conventions/src/plans/plans.rs) adds instruction-pointer, stack-pointer, and control-state use to its volatile-state limit for the compiler-selected boot root only; it never widens an explicit source-selected boundary StatePlan and grants no missing permissions.

Adding atomics, cache/TLB operations, or mode transitions must extend this same contract and replay model rather than inventing a separate instruction language. Final lowering joins [machine-state footprint replay](../../../../../wiki/spec/build/machine_state_evidence.md).

Memory fences keep their exact kind through processor events, Terminal wire format, and native selected forms. Receiving roots must explicitly supply the interpreter's private sequential memory model, which has no pending, shared, or device accesses and grants no synchronization. The interpreter logs each completed fence event in order across helpers and work-budget pauses. Native encoders decode the exact x86 fence or full-system A64 DMB form; full atomic ordering cannot stand in for a partial fence. The `checked_asm_fence_contracts` sample tests source transport, target selection, missing supply, event traces, and pause progress without claiming hardware timing or multi-core/device correctness.

`sgdt` overwrites ten existing bytes with unknown valid `u8` values, granting no access to uninitialized storage and dropping prior facts about those bytes. `lgdt` reads them without mutating caller storage. Their ordinary borrow operands keep projection evaluation, temporary references, and cleanup, and Terminal validation re-checks size, access, and protected-content rules independently.

Loading GDTR does not reload segment registers, load a TSS, install interrupt roots, or grant pointer authority from the stored address. The MachineOwner caller owns processor state and backing-byte lifetime. The Terminal interpreter has no GDTR model and rejects these instructions. Provider-only `lidt` is unchanged.
