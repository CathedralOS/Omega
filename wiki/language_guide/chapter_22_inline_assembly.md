# Chapter 22: Inline assembly

Use inline assembly when you need a specific machine instruction. Omega parses
and checks every instruction against a built-in contract—unknown instructions
and raw byte blobs are rejected.

## A block inside a machine

```omega
asm {
    out port, value
}
```

Operands are ordinary typed places (`port: u16`, `value: u8`); nothing narrows
implicitly. Separate instructions with `;`, and add `requires`, `clobbers`, or
`ensures` when needed:

```omega
asm
    requires ready
    clobbers none
    ensures ready
{
    lfence; sfence
}
```

A `clobbers` list must be exact. Registers and flags do not survive between
blocks—pass values through variables:

```omega
asm { mov saved, input }
asm { mov output, saved }
```

## A whole machine in assembly

`asm machine` gives a machine an assembly body, with nested `asm machine`
declarations as its basic blocks:

```omega
asm machine drain(count: u32)
    registers ecx = count
{
    transition -> check;

    asm machine check {
        test ecx, ecx;
        jz done;
        transition -> step;

        asm machine step
            requires ecx > 0
        {
            sub ecx, 1;
            jmp check;
        }
    }

    asm machine done
        requires ecx == 0
    {
        ret;
    }
}
```

`registers ecx = count` loads working registers once on entry, and
`transition -> step;` names the fall-through block after `jz done`. The
compiler tracks facts along every branch—`jz done` proves `ecx == 0` into
`done` and `ecx > 0` into `step`, which justifies `sub ecx, 1`. An assembly
machine can be used anywhere an ordinary machine can.

## Assembly has no extra privileges

- **Reach.** Privileged instructions still add service reach (for example,
  disabling interrupts reaches `InterruptControl`) and appear in package review
  ([privileged services](../spec/build/permissions.md#privileged-services)).
- **Authority.** Instructions like `wrmsr` still require authority to write
  that register.
- **Memory.** Memory operands need the same bounds, alignment, and access
  proofs as indexing; an integer in a register cannot be dereferenced.
- **Calling convention.** At `ret`, the compiler checks return placement and
  preserved registers against the
  [calling plan](../spec/build/calling_plans.md).

Under the Psi interpreter, supported instructions run their catalog semantics
against the host-supplied environment; unmodeled instructions cannot run there.

## Where next

[Chapter 23](chapter_23_testing.md) covers testing. See the
[instruction catalog](../../source-rust/subsystems/compiler/foundation/language-core/inline_assembly.md)
and [assembly](../spec/language/assembly.md) for complete rules.
