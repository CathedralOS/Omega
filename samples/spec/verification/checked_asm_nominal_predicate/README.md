# Checking a record field at an assembly block entry

The assembly moves a record field into `output` and enters a block that requires
`output == 7`. The record type guarantees that its length is seven. The program
takes the snapshot before resetting the cursor, so the field keeps that value
even after the cursor changes from two to zero. Both programs check the output
and the reset cursor at runtime. [Assembly contracts](../../../../wiki/spec/language/assembly.md#contracts-and-clobbers)

The `local` program performs the move in `main`. The `target_body` program
performs it inside a Build-selected implementation. Its provider also checks an
architecture-specific tag, 17 for x86-64 and 29 for ARM64.

Each invalid twin uses its partner’s Build and changes the block entry
requirement to `output == 9`. The sample gate requires a diagnostic at the entry
to `done`. Run all four with
`./target/release/xtask sample-gate --filter samples/spec/verification/checked_asm_nominal_predicate`.
