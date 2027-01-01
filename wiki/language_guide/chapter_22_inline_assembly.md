# Chapter 22: Checked assembly

Use `asm machine` for a whole machine or a helper scoped to its caller.
Call a nested helper at the point where its instructions are needed.
Pass arguments explicitly, just as for other nested machines.

```omega
machine synchronize() {
    fence()

    asm machine fence() {
        lfence;
        sfence;
        ret;
    }
}
```

The compiler checks each instruction, infers register and flag writes and
verifies preservation. Remove authored `clobbers` lists. When replacing an
anonymous assembly statement, pass any local operands through the signature
and use a checked exit. Keep shared register state within one assembly body.

## Assembly control flow

`asm machine` gives a machine an assembly body, with nested `asm machine`
declarations as its basic blocks:

```omega
asm machine drain(count: u32)
    registers ecx = count
{
    transition -> check;

    asm machine check terminates by ecx -> |nat|::Nat::Descending {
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
        ret;
    }
}
```

`registers ecx = count` loads working registers once on entry, and
`transition -> step;` names the fall-through block after `jz done`. The
compiler tracks facts along every branch—`jz done` proves `ecx == 0` into
`done` and `ecx > 0` into `step`, which justifies `sub ecx, 1`. An assembly
machine can be used anywhere an ordinary machine can.

## ARM64 index writeback

An index register counts elements of the borrowed array. The last operand
is a signed byte displacement. Use `.pre` to update the index before the
access or `.post` to update it afterward.

```omega
asm machine copy_pair(input: @[u64; 4], output: @mutable [u64; 4]) -> u64 {
    mov x3, 0;
    ldp.pre x1, x2, input[x3], 8;
    stp.post x2, x1, output[x3], 16;
    mov x0, x3;
    ret;
}
```

The load advances `x3` to 1 and reads elements 1 and 2. The store writes
them in reverse order at elements 1 and 2, then advances `x3` to 3.
Both bounds must hold. The displacement must specify a whole number of
elements and fit the instruction. Keep the 64-bit index distinct from
every data register, including its 32-bit view.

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
