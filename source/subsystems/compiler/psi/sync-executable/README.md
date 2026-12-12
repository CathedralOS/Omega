# PSISYNC v1 producers

Saving ordinary Psi erases the lowered lock operations. A deadlock proof
over those operations needs an execution path that retains them. These
producers describe complete, closed workers for the dedicated
[PSISYNC interpreter](https://github.com/CathedralOS/omega-proofs/blob/557a3b0912c43dbac7d28b9edd99173f67d06b75/soundness/synchronization/PSISYNC.md).
A successful encode establishes representability only. The independent
Lean loader checks the exact translation, ownership and rank evidence
before interpreting any worker.

## Supplying a program

* In Rust use `terminal_semantics::synchronization::sync_executable::encode`
  with a slice of complete instruction slices and 15 proposed ranks.
  Keep the returned executable and certificate separate. Never derive a
  worker by filtering protocol events. That loses calls and control flow.
* In Omega call `begin_image` with the expected number of workers,
  `append_worker` once per one-block unit-returning `TerminalMachine` in
  order, then `finish_image`. Stop on any failure. Use exactly the returned
  length of `image.bytes` and all of `image.ranks`. Zero length means failure.
* The caller supplies a canonical reference independently. One line names
  one worker. The production drivers have no automatic route into this
  profile. There is no permission to substitute a regular interpreter,
  native executable or Wasm module after a successful check.

The following two workers are the shared fixture in both producer tests.

```text
acquire:1 acquire:2 release:2 release:1 return
acquire:2 release:2 complete:1 wait:1 return
```

In an omega-proofs checkout with its pinned Lean, run the fixture with

```sh
ex=soundness/synchronization/examples/two-workers
python3 -B verify_soundness.py --psi-sync "$ex.sync" "$ex.psisync" "$ex.ranks"
```

## Frozen binary interface

The image starts with seven ASCII bytes `PSISYNC`, version byte 1 and a
worker count byte from 1 to 16. Each worker begins with an instruction
count byte from 1 to 64 including the final return. Every instruction is
two bytes. The largest complete image occupies 2,073 bytes.

| Opcode | Operand | Step |
| --- | --- | --- |
| 170 | lock 1–15 | Acquire an exclusive lock |
| 171 | lock 1–15 | Release an owned lock |
| 172 | signal 1–15 | Publish a latched completion |
| 173 | signal 1–15 | Wait for completion |
| 6 | zero | End the worker with no locks held |

Each worker ends in exactly one return. No other operations or trailing
bytes are permitted. Byte `i - 1` of the separate 15-byte certificate
proposes a rank for lock `i`. Each potentially blocking acquisition needs a
smaller rank than every current hold. The fixture uses 2, 1 and thirteen
zeros. The checker conservatively requires a previous completion by the
same worker for each wait. It checks all workers even if the scheduler
could finish one before starting another.

The opcode values come from the lowered representation in
[psi.omg](../psi.omg). Saved Psi uses a different vocabulary. In
[psi_wire_codec.omg](../../../interpreter/psi_wire_codec.omg) the function
`is_erased_fir_op` removes the lowered synchronization operations, and
wire tags 170 and 171 describe record and subslice construction.
Neither an ordinary saved module nor a protocol summary can be used as
a PSISYNC executable.
