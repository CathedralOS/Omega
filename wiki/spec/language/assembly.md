# Checked assembly

Assembly machines use an explicit assembly body language under ordinary checked
machine contracts, with nested assembly machines naming the basic blocks of one
checked control-flow graph. Assembly has no weaker, asm-only proof system.

`asm machine` is the only form of checked assembly. Anonymous
`asm { ... }` statements, including those with contract clauses, and authored
`clobbers` clauses are retired. The compiler parses assembly for the selected
target. Every accepted
instruction has a compiler-owned contract; unknown instructions and raw emitted
bytes reject. Prebuilt blobs are admitted foreign provider artifacts, not inline
assembly.

Under [embedded interpretation](../build/embedding.md), supported instructions
run their catalog semantics against ordinary values, storage, and an explicit
target environment—needing neither alternate bodies nor per-block wrappers.
Unmodeled instructions still do not execute. See
[interpreted execution](#interpreted-execution).

## Machine bodies and checked entry

Every assembly-bodied declaration spells `asm machine`, even when nested inside
another assembly machine. An unmarked `machine` never switches body language
because of its parent. Executable Omega statements cannot appear in the
instruction stream; `transition` and machine contracts are checked control-flow
metadata.

An assembly machine can implement any ordinary machine requirement, including a
member of a named implementation. Its body must satisfy the full signature,
propositions, ownership, crash, reach, termination, and calling/state plan.
`asm` selects a body language, not an unchecked provider or distinct
satisfaction rule.

Inside an ordinary Omega machine, a nested `asm machine` is a
[lexical helper](machines.md#nested-machines-and-identity) with an assembly
body. Declare it after the executable statements and call it by name. It has
its own entry, signature, contract and checked exits. Pass runtime operands
explicitly, including writable destinations. Nesting captures no locals or
registers.

By default, an `asm machine` is semantic rather than byte-exact. The compiler
owns prologue, epilogue, register allocation, and instruction realization, may
optimize, coalesce, or eliminate dead instructions (including dead `nop`
instructions), and chooses whether to inline a direct call or emit an
out-of-line call under the same rules as an ordinary `machine`. Taking
`address_of` requires an addressable realization without preventing direct calls
from being inlined elsewhere. Inlining must preserve the observable effects,
order, proof obligations, and calling constraints of a separately checked call.
For exact 1:1 authored instruction emission, declare the [`verbatim`](#verbatim-assembly)
clause.

Within an assembly body, nested assembly machines are local continuations,
not fresh ABI entries. Entering one along a local edge neither allocates a frame
nor repeats argument setup, register initialization, or a prologue. Nesting
scopes names, not runtime storage or authority. Separately callable entries
still obey ordinary explicit-argument and calling-plan rules.

## Explicit control flow

Each assembly machine's executable body is one basic block. Control never enters
a nested declaration simply because the preceding source ends. Instructions use
`;` separators, ending with one of these terminating forms:

| Form | Meaning |
| --- | --- |
| `transition -> next;` | Checked fall-through to the physically adjacent local block, emitting no transfer instruction. |
| `jmp target;` | Direct branch to a visible local continuation, including sibling edges and backedges. |
| Conditional jump followed by `transition -> next;` | One conditional terminator: the instruction names the taken edge, and the transition names the adjacent not-taken edge. |
| Implicit normal completion at `}` | Checked normal completion of the enclosing machine on a straight-line body or terminal leaf block, with compiler-owned epilogue and return (or direct continuation when inlined). |
| A catalog-defined return or other exit | Explicit checked completion (`ret;`) under the enclosing entry/exit plan, or the contracted hardware/environment exit (`iretq;`, `sysretq;`, etc.). |

A conditional jump must be its block's final native instruction, immediately
followed by its `transition` with no intervening or trailing statements. An
unconditional transfer or explicit exit ends the block immediately. There is no
`else` suffix and no implicit fall-through into a nested or sibling block.

```omega
asm machine drain(count: u32)
registers ecx = count
{
    transition -> check;

    asm machine check
    terminates by ecx -> |nat|::Nat::Descending
    {
        test ecx, ecx;
        jz done;
        transition -> step;

        asm machine step
        requires ecx > 0
        terminates by ecx -> |nat|::Nat::Descending
        {
            sub ecx, 1;
            jmp check;
        }
    }

    asm machine done
    requires ecx == 0
    {
    }
}
```

The initial transition enters the instruction stream after one-time setup with
no trampoline; later jumps to `check` skip that setup. Transitions connect a
parent to its first nested block or a block to its next laid-out sibling.
Lexical nesting alone does not establish adjacency. Intervening instruction
ranges, incompatible adjacency constraints, or unrealizable layouts reject; the
compiler never silently turns `transition` into a jump or inserts register
moves, prologues, or hidden setup on that edge. The backend may relax or elide
an actual `jmp` where semantics allow without weakening `transition`'s
zero-instruction guarantee.

On an ordinary `asm machine` (and on a non-exact-control `verbatim`
`asm machine`), reaching the closing brace `}` of a block with no trailing
transfer is a checked normal return from the enclosing machine—provided the
block declares no nested local continuations that would require an explicit
control edge. Blocks that declare nested local continuations must end with an
explicit transfer (`transition -> next;`, `jmp target;`, or a conditional jump
with `transition -> next;`) or explicit exit; control never falls through
implicitly into a nested or sibling block. Exact-control entries reject implicit
`}` completion and must end in an explicit hardware exit (`ret;`, `iretq;`,
`sysretq;`, or a checked jump).

## Contracts and clobbers

Root and nested assembly machines may carry `requires`, `ensures` and
`terminates by` clauses. A callable machine keeps its
ordinary whole-invocation contract: the checker proves `ensures` at normal
completion, not at initial CFG entry. Local continuation contracts instead
govern block entry and exit:

- Each incoming edge proves the target's `requires` against exact register,
  flag, memory, place, value, authority, and ownership state.
- Each outgoing edge proves the block's `ensures` after its instructions and
  before entering its successor, without recursively executing the successor.
- When the enclosing machine guarantees termination (omits `terminates?`), each
  cyclic `asm machine` block carries its own `terminates by subject -> View`
  clause where registers are in scope (for example,
  `asm machine loop requires eax > 0 terminates by eax -> |nat|::Nat::Descending`),
  and every backedge proves strict decrease under that view. Enclosing ordinary
  Omega `machine` headers never name assembly registers.

The enclosing checked control point proves initial entry obligations. Lexical
nesting imports neither unproved parent predicates nor stale facts. Instruction
requirements generate proof goals; writing an instruction never establishes its
own premises. Flow facts inside the same body can discharge those goals, while
every machine's written `requires` is complete under
[explicit call contracts](state_contracts.md#explicit-call-contracts). An
instruction unsafe for any input allowed by the written contract rejects rather
than inferring extra conditions from callers.

Block propositions observe symbolic assembly state, emitting no instructions and
granting no runtime access. A modeled memory proposition like `[eax] == 1` is a
proof query; loads and stores separately prove access, provenance, alignment,
and authority. Ambiguous widths, address spaces, or backings reject.

The compiler derives clobbers for every block from the realized instruction
contracts up to its outgoing edges. The whole machine includes all its blocks
and one-time register initialization. Count implicit writes, changed flags,
overlapping register views and any scratch writes introduced by lowering.
A register written and then restored still counts as written. Inferred writes
supply no initial values or permission to destroy protected state. The
compiler must prove preservation at every applicable ABI and interrupt
boundary or reject the program.

## Register initialization and calling plans

An independently entered body may bind initial working registers via `registers`,
as in `registers ecx = count`. Right-hand sides are checked, pure entry
expressions over explicit inputs and authorized projections, not arbitrary Omega
bodies. All right-hand sides read incoming values; initialization preserves that
meaning across overlapping source and destination registers, never overwriting
an input needed by a later binding. Boolean conditions bind their target
register form while keeping their propositional link for branch checking.

Bindings are initialization, not declarations of caller argument placement. They
may emit moves or computations, contribute realized effects, and must prove
indexing, address formation, and other partial-expression obligations before the
body begins. Nested CFG continuations receive the exact incoming register state
with no automatic rebinding. Proof assertions may name explicit input identities
while their relationships remain live without capturing an enclosing Omega
activation.

The [calling plan](../build/calling_plans.md) owns interface placement. Ordinary
Omega entries use the internal convention; boundary requirements pick
`Calling<Policy>`, whose validated plan governs callers and checked assembly
alike. Typed symbols work as operands under ordinary value/place rules; naming
an input never promises that a physical register still holds it after a write.
Explicit working-register choices must obey instruction and state constraints.

There is no `outputs result = register` clause. The signature defines the
logical result, and the calling plan defines every physical result location. At
a checked `ret;` or implicit normal completion at `}`, the implementation proves
initialization and validity of every result component, plus postconditions,
ownership dispositions, stack state, and preserved registers. Results may use
zero or more registers or an indirect destination; a two-field record need not
return in two registers. Authorized writes through parameters stay separate
effects.

For example, Microsoft x64 returns a 16-byte C-layout record via a
caller-supplied buffer whose hidden pointer arrives in `rcx`, with writable
extent and alignment proved by the entry contract. Copying `rcx` to `r9` keeps
that storage relationship, so stores at `[r9]` and `[r9 + 8]` initialize two
`u64` fields without a fresh assertion on `r9`. The policy grants no access
authority, and an arbitrary integer in `r9` proves nothing. Initialization and
returning the destination pointer in `rax` must satisfy the same plan.

Whole-machine assembly does not promise zero generated entry/exit code.
Exact-control entries must account for their full validated entry, stack,
restoration, and exit contract; no uncontracted prologue, spill, or epilogue is
allowed. Using physical registers never grants control of a caller’s ABI.

<a id="verbatim-assembly"></a>

## Verbatim assembly

Declaring the `verbatim` clause on an `asm machine` instructs the compiler to
emit the exact authored instruction sequence 1:1 without instruction rewriting,
substitution, reordering, or dead-code elimination:

```omega
public asm machine padded_increment(value: u32) -> u32
    verbatim
    registers eax = value
{
    nop;
    add eax, 1;
}
```

- **Assembly-only clause:** `verbatim` is valid only on `asm machine`
  declarations and rejects on ordinary `machine` declarations.
- **Exact static emission:** Every authored instruction in a `verbatim` body
  survives optimization and lowers in source order under deterministic canonical
  encoding (for example, `nop;` emits a literal `0x90` byte on x86-64 rather
  than being eliminated as dead code). Published native code is verified after
  emission and linking to confirm that every `verbatim` body preserves its exact
  authored instruction sequence.
- **Orthogonal to inlining:** `verbatim` governs the authored instruction
  sequence, not call-versus-inline placement. A `verbatim` `asm machine` that
  completes normally at `}` may still be inlined or emitted out-of-line by the
  compiler: when inlined, the exact authored instructions are spliced intact at
  the call site; when called out-of-line, compiler-owned prologue, epilogue,
  and return code may surround the verbatim body without altering the authored
  instructions inside it.
- **Timing state:** A `verbatim` sequence that requires active timing
  protection must establish it with authored instructions before dependent
  use or enter with protection proved on every incoming edge. A legal
  surrounding caller or prologue may establish that entry condition.
  Never insert transitions or barriers inside the authored sequence.
  Reject missing protection or restoration, including at exact-control
  entries where a surrounding prologue or epilogue is forbidden.
- **Exact-control entries:** On an exact-control hardware or naked entry (such
  as an IDT, `SYSCALL`, or interrupt stub carrying an explicit `iretq;`,
  `sysretq;`, or naked `ret;` exit under an exact-control entry plan), no
  compiler-synthesized prologue, epilogue, spill, or hidden `registers`-binding
  move is permitted. Any calling-plan mismatch or `registers` initialization
  that would require unauthored instructions rejects, and implicit `}`
  completion is disallowed.
- **Full verification preserved:** `verbatim` disables instruction rewriting and
  elision inside the body, never Omega's instruction catalog, proof, ownership,
  CPU-feature, authority, or termination verification.
- **Separate from executable mutation:** `verbatim` promises exact static
  emission, not runtime self-modification. Callers and optimizers may continue
  to rely on an immutable `verbatim` machine's verified contract without
  deoptimization cost. Runtime executable mutation belongs to an explicit
  Build-admitted unsafe capability paired with an opaque boundary so callers
  never assume the target body remains immutable across mutations.

## Generics, slices and tracked storage

Assembly machines use ordinary type, value, const, static-machine, and named
implementation binders. Nested declarations inherit enclosing static
applications rather than forming runtime closures. Every specialization must
justify its instructions, operand widths, layouts, multiplicity, and target
features; equal byte size never authorizes copying or relocating arbitrary `Value`.
An assembly machine satisfies a generic machine parameter under the same
contract as an ordinary machine, so library iterators need no asm-only variants.
Composition neither injects source instructions nor guarantees inlining or
unrolling.

Ordinary `@[Element]` and `@mutable [Element]` parameters keep their length, backing,
lifetime, and access obligations in assembly. Native boundary policies must
explicitly admit their foreign shape or use a checked pointer/length adapter;
that ABI limit never forbids slices under Omega's internal convention.

Register dataflow preserves justified storage relationships across copies,
pointer adjustments, and joins. Every access still proves current extent,
offset, initialization, alignment, and permission. Clobbering a pointer, losing
the relation at a join, changing backing, or ending a loan invalidates that
evidence. Neither numeric address exposure nor tracking metadata creates or
extends a loan. See [address exposure](counts_and_addresses.md#address-exposure)
and [location alignment](counts_and_addresses.md#location-alignment).

## Assembly state and explicit communication

Bodies receive no implicit general-register or scratch-flag inputs from
surrounding compiled code; inputs come only from declared operands or
catalog-defined state observations. Within one body, register and flag versions
flow through explicit edges as part of each block contract; separate calls share no
hidden scratch state. Communicate through ordinary Omega parameters and
results, authorized memory effects or contracted environment state.
Register allocation and incidental preservation are never source contracts.
Interrupt-mask changes, device writes, and memory updates persist past label or
body exit. System registers and control flags read or written by catalog
operations belong to that persistent state, with lifetime and sharing governed
by the execution environment and held authority. Labels and bodies are not
transactions, isolation domains, or rollback points.

## Adding instruction forms

Every well-defined architectural instruction is eligible for checked
assembly. This standing decision covers ordinary arithmetic, memory,
control, vector, cryptographic, atomic, system and privileged operations.
Additions within the existing semantic and trust rules need no separate
owner ruling per mnemonic. A change to those rules still requires a
specification decision.

Admit an exact **form**. Its architectural identity includes its target,
operand roles and widths, addressing or immediate constraints, and any
implicit inputs and outputs. One spelling may select several forms.
Resolve one applicable contract or reject. A supported register form
grants no other width, memory operand, alias or control exit. A catalog
entry alone grants no execution rights.

Keep the form definitions declarative. Map them to existing Psi operations
where those express the exact result and effects. Preserve the selected
form for [verbatim emission](#verbatim-assembly). Share semantic rules
across equivalent forms while retaining differences such as implicit
carry input, flag preservation and upper-register writes. A new effect
needs an explicit model before use. No instruction may bypass the ordinary
checker, including through a helper, raw encoding or optimization.

This includes x86-64 AES, SHA, carry-less multiplication, `adcx`, `adox`
and `mulx`, and AArch64 AES, SHA-2, SHA-3, `pmull`, `adcs` and `umulh`.
Each form owes its own [feature obligations](#cpu-feature-obligations)
and exact operand, flag and lane semantics. An extension name cannot
authorize a whole family. Typed vector forms can be admitted independently
of scalar register and carry support.

For each supported profile, exercise acceptance and refusal through the
source checker, saved Psi, [interpreted execution](#interpreted-execution)
with its required environment, and native realization. Check results,
effects and exits against independent expectations, including exact bytes
where promised. Unsupported forms and environments must fail closed.

## Instruction obligations

An instruction's contract covers operand types/widths and target features;
address provenance, bounds, alignment, initialization, and permission; service
reach and authority; register, flag, memory, and machine-state updates;
ordering, atomicity, and cache/TLB effects; required and established regimes;
and all control exits. Exact operand constraints never silently narrow wider
integer places.

The checker discharges each requirement from checked facts, held authority, or
the permitted admission route. Moving an instruction into a helper never removes
its requirements. Direct assembly and a boundary operation for the same
mechanism create the same normalized reach and authority demand. Assembly never
makes its enclosing machine a provider.

The [secret execution guarantee](secret_data.md#execution-guarantee) applies
even to verbatim code. Track dependencies through explicit and implicit
operands, including flags, lanes, subregister writes and preserved bits,
memory, spills and reloads. Reject secret-driven control, addresses and
faults. An instruction can be available yet unsuitable for secret operands.
Require the actual target realization to meet its timing obligations.
No assembly operation implicitly releases a value. An explicit release
retains [Declassification reach](effects.md#declassification) across calls,
lowering and optimization.

A checked block may establish a conformance for callers when its instruction
model proves it. Admitted evidence stays recorded in receipts and reports, and
admission never leaves an emitted obligation open.

The same proof rules close ownership obligations. A checked machine implementing
a consuming boundary-trait requirement may dispose of a linear argument only
when its assembly CFG proves the required effect and every normal exit records
that ownership disposition. A `nop`, a write to the wrong modeled place, missing
ordering, or a path skipping the effect leaves the value live and rejects. No
native binding or assembly-specific trust assertion replaces this proof.

For an interrupt acknowledgement the [installed arrival case](../build/interrupt_obligations.md#completion-effects-by-arrival)
determines the required effect. Check any incoming evidence of earlier
effects against this invocation and prove the remaining steps on every
path to consumption.

Checked assembly enforces instruction catalog, ownership, and authority rules on
every block. Admitting a [native borrow](../resources/native_borrows.md) keeps
those checks intact.

<a id="cpu-feature-obligations"></a>

### Checked timing state

Assembly shares the [processor timing rules](secret_data.md#processor-timing-state)
with generated code. Model the following AArch64 forms as reads and writes
of persistent architectural state. They are available at EL0 where the
target permits the forms. They confer no authority over privileged registers.

| Form | Checked effect |
| --- | --- |
| `mrs Xt, DIT` | Read the architectural DIT register representation into `Xt`. A read alone neither establishes protection nor incurs a restoration obligation. |
| `msr DIT, #1` | Enable DIT against a live, matching save of the incoming state. Open a restoration obligation. Protected use must wait for the target's synchronization requirements. |
| `msr DIT, Xt` | Restore from the matching saved register value, consuming the innermost obligation exactly once. Preserve any enclosing protection. |
| `msr DIT, #0` | Reject inside an active interval, as a substitute for restoring a save, or when it would change the incoming state without a matching restoration. |

Preserve save identity through checked moves and spills. Overwriting the
last saved copy loses the ability to restore. Copies never duplicate the
right to restore. Track these effects through all register aliases,
helpers and control edges. A raw encoding cannot bypass them.

For example, the following instruction sequence assumes admitted DIT and
`sb` support, sensitive operands already in `w0` and `w1`, and a target
whose synchronization rule is satisfied by `sb`.

```asm
mrs x9, DIT;     // Save the incoming state, possibly enabled.
msr DIT, #1;     // This interval owns restoration.
sb;              // Protected use can now begin.
eor w0, w0, w1;
add w0, w0, #42;
msr DIT, x9;     // Restore the exact incoming value.
```

The calling plan must separately cover input and result handling outside
this sequence. The [feature checks](#cpu-feature-obligations) apply to
`Feature::Dit` for DIT accesses and independently to `Feature::Sb` for
`sb`. Where a different synchronization sequence is needed, prove that
sequence under the same target model. An ordinary guarded `Trap` declaration
cannot justify executing protected work with missing features.

### CPU-feature obligations

Every catalog instruction that requires an optional ISA extension beyond its
architecture's baseline carries a compiler-modeled guarded `Trap` route for the
hardware undefined-instruction fault (`#UD` on x86-64, undefined-instruction
exception on AArch64). CPU-feature unavailability uses ordinary guarded `Trap`
routes under [guarded crashes](effects.md#guarded-crashes) rather than adding
per-extension or separate crash causes.

Each supported ISA family owns a self-contained core module under
`{omega}/language/core/hardware/<isa>.omg` (such as `x86_64.omg` and
`aarch64.omg`; future ISAs such as `riscv64` or `wasm` add their own modules
without modifying existing ones). The [x86-64](../../../source/library/core/hardware/x86_64.omg) and
[AArch64](../../../source/library/core/hardware/aarch64.omg) modules each
define a closed `public data Feature [copy]` enum and one pure query machine.

```omega
public machine cpu_supports(feature: Feature) -> bool8
    reaches none;
```

An instruction requiring `|<isa>|::Feature::<Extension>` has site guard
`!|<isa>|::cpu_supports(|<isa>|::Feature::<Extension>)` on `Trap`. Callers
satisfy or carry that obligation through ordinary contracts with zero new
keywords and zero `Unsafe`:

```omega
use {omega}/language/core/hardware/x86_64.omg as x86_64;

// Caller-proved precondition (crash-free):
asm machine add_i32x8_avx2(left: @[i32; 8], right: @[i32; 8], output: @mutable [i32; 8])
requires |x86_64|::cpu_supports(|x86_64|::Feature::Avx2)
{
    vpaddd_i32x8 $output, left, right;
}

// Runtime dispatch in a default build (crash-free):
machine add_i32x8(left: @[i32; 8], right: @[i32; 8], output: @mutable [i32; 8]) {
    let available: bool8 = |x86_64|::cpu_supports(|x86_64|::Feature::Avx2);
    transition available {
        true -> add_i32x8_avx2(left, right, output),
        _ -> add_i32x8_scalar(left, right, output),
    }
}

// Or publish the hardware trap explicitly as a guarded crash route:
asm machine add_i32x8_or_trap(left: @[i32; 8], right: @[i32; 8], output: @mutable [i32; 8])
crashes? Trap !|x86_64|::cpu_supports(|x86_64|::Feature::Avx2)
{
    vpaddd_i32x8 $output, left, right;
}
```

- **Fail-closed checking:** An unguarded caller omitting `crashes? Trap` rejects
  unless `|<isa>|::cpu_supports(...)` is proved on the active path or guaranteed
  by the target's [Build CPU feature policy](../build/configuration.md#target-cpu-feature-policies).
  An unrelated `bool8` never discharges the obligation, and a narrow `crashes? Trap`
  guard for another condition (such as `divisor == 0`) does not cover
  `!|<isa>|::cpu_supports(...)`.
- **Implication closure:** The ISA catalog's feature implication graph applies
  automatically (for example, `Avx2` implies `Avx`, `Sse4_2`, `Sse4_1`, `Ssse3`,
  and `Sse2`), so proving or guaranteeing a stronger extension discharges every
  extension it implies.
- **Lowering and checked `asm` interop:** Where unprivileged hardware
  instructions observe both CPU and OS register-state support (x86-64 `cpuid`
  plus `xgetbv`, and freestanding AArch64 EL1 `mrs`), `|<isa>|::cpu_supports`
  lowers directly to checked hardware queries, and direct checked `asm`
  executing those catalog instructions may establish the same
  `|<isa>|::cpu_supports(...)` facts. On hosted user-mode targets whose feature
  ID registers are privileged (such as Linux, macOS, and Windows AArch64),
  `|<isa>|::cpu_supports` lowers through the target OS feature probe
  (`getauxval`, `sysctlbyname`, or `IsProcessorFeaturePresent`).
- **Fact stability:** Under hosted execution, `|<isa>|::cpu_supports(...)` is
  process-constant and survives unrelated memory writes and ordinary calls. In
  freestanding or kernel code, explicit control-register writes that alter
  vector-state enablement (such as x86-64 `CR0`/`CR4`/`XCR0` or AArch64
  `CPACR_EL1`) invalidate previously established vector feature facts.
- **Psi execution:** Under [embedded interpretation](#interpreted-execution),
  `Guaranteed` Build features fold to `true`, `Disabled` features fold to
  `false`, and `Runtime` features read the explicitly supplied Psi target
  environment's CPU-feature set (matching the host under
  `omega build --compare-tests` so Psi and native agree deterministically).

## Interpreted execution

The interpreter runs checked operations, never native instruction bytes or
reparsed source text. Where ordinary Terminal value, place, and transition
operations capture full semantics, reuse them; otherwise carry the exact catalog
operation, target features, inputs, outputs, authority, state effects, and exits
through the normal pipeline. No second asm-only interpreter pipeline or
per-mnemonic opcode is needed. A clobber/effect summary is not executable
semantics: each supported operation needs its real result and state transition,
including catalog-permitted nondeterminism and faults.

The block's observable transition is:

```text
explicit inputs + authorized storage + declared environment state
    -> outputs + storage updates + environment updates + checked exit
```

| Operation kind | Interpreted realization |
| --- | --- |
| Value moves and computation | Ordinary checked value/place operations with exact target semantics. |
| Scratch registers and flags | Block-local state only where needed to realize the operation. |
| Memory access | Existing authorized storage/views with the same bounds, layout, and custody. |
| Port I/O, system state, interrupts and ordering | Operations on the explicitly supplied target environment under the catalog contract. |
| Control transfer | Existing checked transitions or the exact modeled external-control exit, never arbitrary native jumps. |

The build proposes the target environment and providers; the host admits and
supplies their scoped state and authority. Use ordinary checked interfaces and
bindings for external mechanisms, never author callbacks that redefine
mnemonics. Ownership stays split: the compiler owns instruction meaning and
realization obligations; environment packages own device/state implementations;
Cathedral owns OS structures, drivers, scheduling, and boot/update policy. No
universal CPU/device object or full ISA emulator is required—provide only the
state needed by supported operations, with explicit sharing between execution
contexts where required.

Modeled state is never host machine state. Modeled processor authority cannot
disable host interrupts or claim host physical memory; live hardware access
needs a separately admitted provider and real host authority. Simulation proves
behavior under its stated model, not native timing or hardware correctness.
Ordinary provider trust policy applies; a working callback or matching signature
proves no correspondence.

Preserve persistent effects across blocks, helpers, normal code, and work-budget
pauses. Interrupt recognition delays, synchronization, ordering, and external
entries follow the target contract; one source statement or interpreter step is
not automatically one native instruction. Halt is the modeled processor
state/control effect, not work-budget exhaustion or a Unit return. Resume and
external entry follow their contracted routes while retaining installation,
loan, and acknowledgement custody. Mid-block work-budget pauses keep live
scratch state and progress so completed instructions/effects are not replayed.
External events fire only at model-admitted points, not whenever control returns
to the host. Blocks are not implicitly atomic.

Before starting a selected executable closure, validate operation coverage and
environment supply across all callees and providers, repeating admission for
dynamically installed components. Missing semantics or an unsupported
environment rejects explicitly—never fabricating zero, Unit success, skipped
effects, or implicit native/JIT fallback. A no-op is valid only where the
catalog permits it while preserving all remaining obligations. Native-only
support is not interpreted support. Authored provider alternatives remain
possible, not mandatory replacements for asm.

Interpreted address identities are not a byte-addressed physical memory model.
Operations needing address translation or physical geometry require an explicit
admitted mapping; never reinterpret an entry/storage ID as a host pointer, even
with scratch isolation.

Interpretability grants no compile-time execution permission. Pure operations
still obey [semantic-evaluation admission](evaluation.md), and build/test
environments keep their authority limits.

## Control flow and machine state

Catalog availability separates ordinary user-checked instructions, privileged
control-exit instructions admitted under explicit hardware obligations, and
deriver-owned stubs. Jumps inside a body target declared assembly machines;
jumps leaving a body map to explicit checked Omega terminal transfers to visible
machines. Nesting never grants a raw jump into another body or skips contracts
and acknowledgements. Both forms preserve arguments, invariants, and live
obligations. Undeclared targets, uncontracted returns, unwinds, and unmodeled
exits reject. An assembly machine's return requires its validated exit plan, and
return-from-interrupt cannot bypass an entry contract. Emission resolves every
direct transfer to its declared target. Indirect calls and tail calls require
sealed, requirement-compatible entry references.

Return and continuation state is compiler-owned, not addressable user data,
protected by memory safety and
[stack provisioning](../resources/storage.md#compiler-owned-stack-accesses).
Every stack/control mutation must be modeled; instructions unable to preserve a
modeled exit are deriver-only or rejected. Forward-edge entry identity is
checked independently.

Regime-changing instructions require their prior regime and establish the next;
a mode switch is not an exotic calling convention. The boundary `StatePlan`
constrains transitive use after optimization, allocation, and callees—source
text alone cannot prove SIMD absence. The backend must emit the exact return
control and restored-state set required by the
[machine-state contract](../build/machine_state_evidence.md). Opaque execution
requires admitted plan evidence or isolation under a root-reported receipt;
missing or plan-drifted evidence rejects.

Floating-point instructions require canonical semantic controls (excluding
sticky status flags). Assembly changing them must prove the matching state
transition and restore the
[canonical configuration](numeric_values.md#target-realization-and-control-state)
before ordinary checked code resumes. Independent checks of encoded control
transfers and hardware hardening (CET, PAC, shadow stacks) live under
[control-flow integrity](../build/executable_installation.md#control-flow-integrity).

### Privilege and trap-frame instructions

Freestanding kernels capture Ring-3 trap, fault, interrupt, and `SYSCALL`
frames, switch address spaces, and switch contexts using exact-control
`asm machine` entries and catalog-modeled x86/x86-64 machine-control
instructions rather than a compiler-hardcoded OS `TrapFrame`, `FXSAVE64`, or
`CR3`-switch protocol in `core`:

| Instruction(s) | Required reach | Checked obligations |
| --- | --- | --- |
| `mov cr3, reg` / `mov reg, cr3` | `MachineControl` | Page-aligned canonical physical page-table root address; accounts for the active address-space switch. |
| `mov reg, cr2` | `MachineControl` | Reads the faulting linear address (`CR2`) without granting memory authority over that address. |
| `swapgs` | `MachineControl` | Exchanges active and kernel `GS.base` on privilege-boundary transitions, tracked as persistent machine-state regime so ordinary code never runs with user `GS.base`. |
| `wrmsr` | `MachineControl` | Admitted target MSR and value constraints; for `IA32_LSTAR`, accepts a compiler-sealed symbolic entry-stub identity without exposing numeric code addresses. |
| `iretq` | `MachineControl + InterruptControl` | Non-local block exit (no fall-through); valid 5-qword hardware frame (`RIP`, `CS`, `RFLAGS`, `RSP`, `SS`) and restored register state, canonical `RIP` and `RSP`, valid Ring-0 or Ring-3 segment selectors, and safe `RFLAGS` mask, discharging or honoring any enclosing interrupt-entry and acknowledgement linear obligations. |
| `sysret` (`sysretq`) | `MachineControl + InterruptControl` | Non-local block exit (no fall-through); canonical user `RCX` (`RIP`), safe `R11` (`RFLAGS`), valid `STAR`/`LSTAR` privilege-transition configuration, and restored register/GS state, honoring any enclosing linear obligations. |
| `fxsave64` / `fxrstor64` | `none` | Authorized 16-byte-aligned 512-byte buffer (`@mutable` for `fxsave64`, `@` for `fxrstor64`) and FPU/SSE/MXCSR `StatePlan` accounting; restoring arbitrary MXCSR/x87 control state must re-establish canonical controls before ordinary checked code resumes. |

Every x86/x86-64 machine-control instruction is modeled in checked `asm` with
both its service reach (gating which code may use it) and its operand, state,
and linear obligations (including discharging innate interrupt-entry or
acknowledgement obligations). `iretq`, `sysret`, `mov cr3`, `mov cr2`,
`swapgs`, and `wrmsr` require the target to admit `MachineControl` (and
`InterruptControl` where `RFLAGS.IF` is restored) and reject on hosted targets
lacking that authority. `fxsave64` and `fxrstor64` are unprivileged
instructions and add no hardware service reach. Exact-control `asm machine`
hardware entries emit no uncontracted prologue or epilogue and account for the
hardware arrival frame (5/6-qword IDT frame or `SYSCALL` `RCX`/`R11` and user
`RSP`), register/FPU preservation, and non-returning context exit directly. The
compiler enforces each instruction's architectural and linear obligations; the
kernel or target package owns its trap-frame layout, `TSS.RSP0`, user-`CR3`
trampoline mapping, IDT `DPL`/IST policy, and scheduler policy.

## Hardware memory

An integer address grants no memory authority. Loads and stores need an
authorized extent, view, or specific provider grant, and plan-derived MMIO
follows the same rules. Cache maintenance, TLB invalidation/shootdown, DMA
completion, and cross-core instruction-fetch visibility require target-specific
contracted sequences. Executable mapping also requires admitted-artifact
provenance, scoped installation authority, and reach; ordinary bytes supply none
of them.

[Hardware materialization](../build/hardware_materialization.md) separates
checked writers, consumer validation, and publication. The instruction catalog
owns `lidt` requirements, not an OS's table carrier or lifecycle.
