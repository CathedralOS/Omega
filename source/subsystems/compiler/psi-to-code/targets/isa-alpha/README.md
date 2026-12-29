# Alpha instruction encoding

The Omega-written compiler builds raw Alpha tapes for `--target alpha_bootstrap`.
Alpha shares admission, instruction selection, control-flow cleanup, register
allocation and frame planning with x86-64 and AArch64. Its encoder starts
with a [bound program](../../representations/bound-framed-machine/bound_framed_machine_program.omg).
Each value already has a register or spill slot.

| Start here | Follow |
| --- | --- |
| [Application entry](../../../../../application/project_build/source_to_native/application_image.omg) | Verify a saved Psi manifest or publish checked source, then select the same compiler driver. |
| [Register driver](../../driver/canonical_native_pipeline/canonical_native_pipeline.omg) | Follow the shared stages from abstract operations to bound functions. |
| [Tape layout](encoding.omg) | Start at `encode`. Resolve machine entries and local jumps in a sizing pass, then emit the program. |
| [Calling convention](../target/alpha_abi.omg) | R0 carries results. R16 through R23 carry arguments. R24 through R31 survive calls. |
| [Frames and calls](lowering/frame.omg) | Address spills, preserve live registers and stage simultaneous arguments. |
| [Instruction forms](selection/operations.omg) | Emit wrapping, saturating and trapping integer arithmetic, shifts, width conversions, flag-free comparisons and console ops (with sibling selection modules `memory.omg`, `byte_sequences.omg`, `element_views.omg`, `structural.omg`, `references.omg`, `float.omg`, `wide_integer.omg` and `packed.omg`). |
| [Tape writer](tape.omg) | Encode little-endian operands and absolute offsets for the [Alpha VM](../../../../../../bootstrap/alpha/SEMANTICS.md). |

## Try it

From the repository root, use the Rust host to build the Omega-written CLI.
Then ask that CLI to build a small program for Alpha.

```sh
omega build --build-dir /tmp/omega-host source/application/build.omg
cat > /tmp/example.omg <<'EOF'
machine below(value: i8, limit: i16) -> bool8 {
    value < limit
}

machine main() crashes? Trap {
    mutable value: i8 = 127i8;
    value = value +% 1i8;
    let negative: bool8 = below(value, 0i16);
    transition negative {
        true -> {},
        false -> { crash Trap; }
    }
}
EOF
/tmp/omega-host/omega-program build --target alpha_bootstrap --build-dir /tmp/alpha-out /tmp/example.omg
omega build --build-dir /tmp/alpha-ref tests/bootstrap/interpreted/alpha/reference/build.omg
/tmp/alpha-ref/omega-program /tmp/alpha-out/omega-program.tape
```

The addition wraps to `-128`, so the program exits with status 0. Swap the
two branch bodies, rebuild and run again to observe Trap (status 132).
A build that requests both `--target linux_x86_64` and `--target alpha_bootstrap`
writes the products into separate target directories.

The VM starts at byte zero. The entry stub calls the selected unit entry,
halts with status zero on return and traps on an explicit Trap exit.
The linker places the program's literal bytes once after the entry stub.
All batches keep the same byte offsets through selection and allocation.
The stub and linked calls jump past the data to function addresses.
An `OP_LITERAL_ADDRESS` instruction addresses a span relative to the start
of this pool. Borrowed views remain valid after the callee returns.
The [seed tooling](../../../../../../tools/bootstrap/alpha/seed_env.sh) adds
the length when stamping a seed.

## Current limits

The hosted source path handles standalone files with a zero-argument unit
`main`, and `encoding.omg` also provides relocatable package emission
(`encode_package`, `encode_package_relocatable`, `patch_package_calls`,
`encode_with_imports`, `encode_entry_stub`) for linking multi-package or
batched Alpha tapes with forward and mutually-recursive cross-package calls. This backend accepts
verified scalar and aggregate blocks, local frame-slot addressing
(`SEL_OP_FRAME_ADDRESS`), indirect aggregate returns (`SEL_OP_RESULT_POINTER`
and caller-owned `result_storage_bytes` buffers via `R0`), direct two-word
aggregate returns (`R0`/`R9` via `high_result`), direct calls, and Alpha
runtime service calls (`SEL_OP_CALL_EXTERNAL` for console byte/slice I/O,
process exit, abort, and bump heap allocation; unknown service IDs fail closed).

On the 128 GiB AlphaBootstrapV5 seeds, frames grow from 256 MiB up to
64 GiB. The upper half holds the bump cursor and heap. The encoder checks
frame growth before saving registers, outgoing space before staging stack
arguments, and the aligned heap end before committing an allocation. An
exhausted region traps.

The encoder supports same-signedness comparisons, bit-test branches, wrapping arithmetic
(including negation, negated/shifted multiply, signed/wrapping/unsigned 64-bit
division and remainder, bitwise AND/OR/XOR, bitfield extraction, shifted/extended
ALU, 64-bit shifts and immediate right-rotates, and unsigned 8/16/32/64-bit
leading zeros, trailing zeros, and byte swap), saturating addition,
subtraction, multiplication, division and remainder, trapping integer
arithmetic, shifts and conversions on standard integer widths up to 64 bits,
and 1/2/4/8-byte little-endian memory loads and stores. Narrow saturating
products use the same minimum and maximum instructions as narrow sums, while
64-bit saturating and trapping products detect overflow via 32-bit half-word
splitting.

The encoder uses the bound program limits of 128 functions, 2,048 blocks
and 8,192 instructions. Each function can receive up to 64 arguments (the first
eight in R16 through R23, with overflow words passed in 8-byte stack slots
below the callee's entry `R1`). The source bridge has separate tables for 1,024
parameters and 1,024 argument references across the entire program. The
[bootstrap overview](../../../../../../bootstrap/README.md) tracks the remaining
compiler construction work.
