# PSISYNC v1 producers

Both producers preserve complete, closed workers for the dedicated
[PSISYNC interpreter](https://github.com/CathedralOS/omega-proofs/blob/c36cfddcacec7d2bfc13c86610d776d079fbdcb3/soundness/synchronization/PSISYNC.md).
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

## Ordinary self-host Psi

The self-host [publisher](../../../interpreter/psi_wire_eval.omg) checks
the entire live instruction span before appending a synchronization body.
The original tags 170–173 in [psi.omg](../psi.omg) map to saved operation
tags 188–191 in the same order. Saved tags 170 and 171 already represent
record and subslice construction. [The codec](../../../interpreter/psi_wire_codec.omg)
keeps format 321 and chooses vocabulary 144 for these modules. Unaffected
modules retain vocabulary 143. Readers reject an operation and vocabulary
mismatch, invalid resource IDs, erased effects and unsupported mixtures.

The independent saved validator accepts entry 1, one unit machine, one
block, 1–63 synchronization instructions and a unit return. It checks
canonical bytes including the absence of extra declarations and metadata.
It rejects callbacks, interrupt uses, try-locks, masked acquisitions,
resets and nonzero secondary operands. Raw decoding and execution alone
do not validate ranks or establish the theorem.

Build the Linux x86-64 [observer](../../../../application/psi-sync-runner/main.omg)
in this checkout. Set `PROOFS` to the companion omega-proofs checkout.

```sh
build=$(mktemp -d)
omega --no-opt --target linux_x86_64 --build-dir "$build" source/application/psi-sync-runner/build.omg
cd "$PROOFS"
python3 -B verify_soundness.py --psi-sync --interpreter "$build/omega-program"
ex=soundness/synchronization/examples/saved
python3 -B verify_soundness.py --psi-saved "$ex.sync" "$ex.psiterm" "$ex.ranks" "$build/omega-program"
```

For one worker, `--psi-publish REFERENCE PSISYNC RANKS NEW-PSITERM` can
produce the same ordinary image from either encoder. The Lean validator
passes the exact checked bytes over stdin to the observer. The observer
uses the regular decoder and host step API and reports every instruction
with the complete lock and signal tables. Lean checks the process exit
and every snapshot against its verified transition model. The observer,
its compilation and host I/O remain trusted. Rust portable artifacts use
a different envelope and have no verified production execution path yet.
