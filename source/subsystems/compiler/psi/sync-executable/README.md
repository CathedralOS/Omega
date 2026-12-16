# PSISYNC producers

The Omega examples below document the archived Mark 3 implementation.
For current code see [synchronization](../semantics/storage/synchronization/README.md)
and the [interpreter](../../../interpreter/README.md).

Both v1 producers preserve complete, closed workers for the dedicated
[PSISYNC interpreter](https://github.com/CathedralOS/omega-proofs/blob/23ee0e759ba1742975a203a3ed31e45ff9a4be1d/soundness/synchronization/PSISYNC.md).
A successful encode establishes representability only. The independent
Lean loader checks the exact translation, ownership and rank evidence
before interpreting any worker.

## Ordinary compiler compatibility reports

V6.1 collects obligations during ordinary compilation. Only the
independently admitted entry below carries the v6 theorem.

Rust computes a report when it seals an in-memory Psi module or decodes
received semantic bytes. The same immutable module backs interpreter
and native consumers. To compare fresh and saved publications, run the
following in the Omega checkout with the updated compiler.

```sh
work=$(mktemp -d)
omega --emit-psi "$work/main.psi" --report-file "$work/build.txt" samples/spec/language/atomic_boolean_store/main.omg
grep '^psisync-v6.1 ' "$work/build.txt"
omega psi inspect --artifact "$work/main.psi" | grep '^psisync-v6.1 '
```

The `map` field has two hex digits per row. Source compilation appends
a scope label. Each nonzero byte denotes an obligation category. The
first row is one-based. Zero first row and tag mean no projected effects.
The complete table includes dormant blocks and conservative host or
suspension obligations. A summary is diagnostic only.

Ordinary Rust-hosted Psi now checks the
[installed provider graph](../../../../../source-rust/subsystems/interpreter/host/README.md#serial-admission)
before dispatch. Direct and saved launches each need a fresh installation.
The serial profile rejects the atomic example above at invocation.
Publication is still useful for inspection and translation validation.

Self-host [report.omg (Mark 3)](../../../../../__recycling/mark3/source/subsystems/compiler/psi/sync-executable/report.omg) distinguishes compiler and saved
operation numbers. Progress capture stores a per-body summary, including
the local plain path. Psi assembly and decode rebuild the operation
summary in memory. It is absent from the wire encoding.

Before publishing a checked machine, the self-host Psi assembler
compares the entire instruction tape with the newly appended operations.
It rejects unknown rows, erased synchronization and any difference in
the ordered sequence of tracked effects. The comparison resolves both
operands of a relocated compare-and-exchange pair. It checks atomic
order fields and requires the result form used by the compiler.
An early exit cannot discard an unexamined fence.

Self-host native and Wasm admission screen the entire instruction
table, including erased rows. Raw Psi launch and resume screen each
operation and terminator again. No cached summary can override this.
The shared screen permits local computation, provider obligations,
atomic and activation operations with existing progress checks, and
carrier growth. Indirect calls, IRQ manipulation, callbacks and general
hardware operations fail even if the classifier recognizes them.

The x86-64 target also checks whole inline assembly audit sequences.
The source lowerer implements register updates and flag images in ordinary
Psi. The audit records their exact clobbers and carries the x86 fences.
Both admission and direct emission require an intact returning sequence
of local records. Erased records, hardware controls, unreviewed instructions
and mismatched clobbers fail. The checked verdict is still required.

For a checked x86-64 body, a shared borrow of an integer or Boolean can
be upgraded to a mutable borrow of the same element type. Publication
requires the specific Build permission, dependency ceiling, derived
effect and checked verdict. The emitter copies the pointer. The upgrade
cannot create a borrow from an address. This native check grants no
execution permission to saved Psi.

Saved opcode 126 is a register observation. The interpreter's evaluator
returns true immediately, so this exact opcode passes. A port write
has the same report tag and fails. The exception applies only to saved
instructions. These checks leave provider behavior, progress and
source-to-executable preservation as separate obligations.

See the [companion verification draft](https://github.com/CathedralOS/omega-proofs/pull/184)
for the Lean absence check, corpus measurements and runtime assumptions.

## Compile a closed Omega source with PSISYNC v6

The [source compiler](https://github.com/CathedralOS/omega-proofs/blob/45ffb90303cc051c8204842a60e82392fa703c5b/soundness/synchronization/PSISYNC-V6.md)
can independently extract a restricted local AtomicBool worker from
an entire Omega file. It accepts true publication, a private receive fence
and a final checked receive load. The Rust and self-host producer tests
use the same 16-byte proposal for the single-publication example. An
optional proposal must match every executable byte before issuance.

From the matching omega-proofs checkout with OMEGA set to this checkout,
run the following commands.

```sh
set -eu
work=$(mktemp -d)
printf '%s' 20261212-release > "$work/current"
src="$OMEGA/samples/spec/language/atomic_boolean_store/main.omg"
python3 -B verify_soundness.py --psi-build-compiler "$OMEGA" "$work/checked"
"$work/checked" compile "$work/current" "$src" "$work/file"
"$work/checked" run "$work/current" "$src" "$work/file"
```

Ordinary target admission and direct x86-64, ARM64 and Wasm body
publication reject all explicit worker instructions 170–176, including
erased rows. This check runs independently of the progress snapshot.
The saved Psi proposal path still preserves the supported effects.
Ordinary atomics and general compiler outputs remain outside v6.
The source compiler is a separate entry and requires the complete
source and deployment generation again at launch.

## Certified production entry

Use the [PSISYNC v3 host](https://github.com/CathedralOS/omega-proofs/blob/6d12b9e2b1f4649cae08212172648676c3630194/soundness/synchronization/PSISYNC-V3.md)
for a production claim. It accepts the unchanged v1 and v2 images from
both producers and the ordinary saved synchronization image. The 15
ranks are a proposal. Production requires the complete certificate and
independent inputs on each invocation.

Run in the companion proofs checkout with the pinned Lean toolchain.
Set `OMEGA` to this checkout. The example generation is for this demo.

```sh
python3 -B verify_soundness.py --synchronization "$OMEGA"
work=$(mktemp -d)
host="$work/omega-psi-production"
python3 -B verify_soundness.py --psi-build-production "$host"
ex=soundness/synchronization/examples/nested
printf '%s' '20261212-release' > "$work/current"
"$host" issue v2 "$work/current" "$ex.sync" "$ex.psisync" "$ex.ranks" "$work/cert"
"$host" deliver v2 "$work/current" "$ex.sync" "$ex.psisync" "$work/cert"
```

Use `v1` for straight workers or `saved` for PSITERM 321/144. Both
`deliver` and `skip` recheck the exact artifact, reference, 16-byte
generation and ranks before executing. Keep the current generation and
reference under deployment control. Rotate the generation to retire old
evidence. This is proof checking, with no signature or rollback service.
Issuance cannot launch a worker.

The general interpreter denies saved synchronization modules even on a
direct evaluator call, host access or resumed frame. The proofs check a
restricted projection of the guard expressions. The recognizer, faithful
compilation, host runtime and OS remain trusted. General Rust artifact
authorization, earlier standalone runners and native code do not confer
the v3 guarantee.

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

The self-host [publisher (Mark 3)](../../../../../__recycling/mark3/source/subsystems/interpreter/psi_wire_eval.omg) checks
the entire live instruction span before appending a synchronization body.
The original tags 170–173 in [psi.omg (Mark 3)](../../../../../__recycling/mark3/source/subsystems/compiler/psi/psi.omg) map to saved operation
tags 188–191 in the same order. Saved tags 170 and 171 already represent
record and subslice construction. [The codec (Mark 3)](../../../../../__recycling/mark3/source/subsystems/interpreter/psi_wire_codec.omg)
keeps format 321 and chooses vocabulary 144 for these modules. Unaffected
modules retain vocabulary 143. Readers reject an operation and vocabulary
mismatch, invalid resource IDs, erased effects and unsupported mixtures.

Wire tag 188 in vocabulary 143 denotes a scalar square root with a
floating-point destination. The reader maps it to internal tag 192.
A lock acquisition in vocabulary 144 has no destination and remains 188.
Both formats keep their original wire bytes. The reader rejects 192 on
the wire and checks the vocabulary against the complete decoded table.

The independent saved validator accepts entry 1, one unit machine, one
block, 1–63 synchronization instructions and a unit return. It checks
canonical bytes including the absence of extra declarations and metadata.
It rejects callbacks, interrupt uses, try-locks, masked acquisitions,
resets and nonzero secondary operands. The general interpreter refuses
these modules before starting, stepping or resuming. It has no local
implementation of the four synchronization effects.

## Execute an admitted worker

Build the standalone Lean kernel in the companion omega-proofs checkout.
The executable reads the independent reference, original image and ranks.
The kernel checks the complete saved image, fetches the actual instructions
from the validated bytes and runs the verified transition function. The
standalone path has no observer, subprocess or guest I/O.

```sh
build=$(mktemp -d)
python3 -B verify_soundness.py --psi-build "$build/omega-psi-kernel"
ex=soundness/synchronization/examples
"$build/omega-psi-kernel" psiterm "$ex/saved.sync" "$ex/saved.psiterm" "$ex/saved.ranks"
"$build/omega-psi-kernel" psisync "$ex/two-workers.sync" "$ex/two-workers.psisync" "$ex/two-workers.ranks"
```

For one worker, `--psi-publish REFERENCE PSISYNC RANKS NEW-PSITERM`
produces the ordinary image from either encoder. The theorem requires
no observed execution. Running the host trusts compilation of the Lean
kernel, the runtime, file I/O and host environment.

## Compare ordinary decoding

The optional Linux x86-64 [adapter (Mark 3)](../../../../../__recycling/mark3/source/application/psi-sync-runner/main.omg)
accepts a zero selector byte followed by the original saved image. It
submits a complete PSISYNC request without executing any guest step.
Lean rejects a failed decoder or any discrepancy with its verified fetch
before dispatching the worker. Build the adapter in the Omega checkout
and set `PROOFS` to the companion omega-proofs checkout.

```sh
build=$(mktemp -d)
omega --no-opt --target linux_x86_64 --build-dir "$build" source/application/psi-sync-runner/build.omg
cd "$PROOFS"
python3 -B verify_soundness.py --psi-sync --interpreter "$build/omega-program"
```

## Structured workers in PSISYNC v2

The [v2 specification and proofs](https://github.com/CathedralOS/omega-proofs/blob/5c8842d8f140db38945e0e87899de56b9244c5f8/soundness/synchronization/PSISYNC-V2.md)
extend the four v1 operations with conditional try-lock, inline callbacks
and optional interrupt delivery at declared sites. This is a separate
version. The saved PSITERM encoding above remains unchanged.

* In Rust use `terminal_semantics::synchronization::sync_executable_v2`.
  Build a `Worker` tree for each worker and call `encode` with the trees
  and 15 ranks.
* In Omega use [structured.omg (Mark 3)](../../../../../__recycling/mark3/source/subsystems/compiler/psi/sync-executable/structured.omg) with the v1 `Image` type.
  Use its `begin_image`, `append_worker` and `finish_image` functions.
  Supply one prefix-ordered slice of `Node` values per worker with zero
  flags. Stop on any failure.

Every worker has 1–64 nodes including every return. An ordinary effect
takes one continuation. Try-lock (176) takes success and failure trees.
Callback (174) and IRQ (175) take a body and a continuation. The handler
starts by acquiring the named lock. The independent checker validates
both branches, including skipped handlers. A nested activation cannot
release any suspended activation's locks.

Both producers test the following two workers with ranks 2, 1 and thirteen
zeros. Run either delivery policy in the companion proofs checkout.

```text
acquire:1 callback:3 try:2 release:2 return return irq:2 acquire:2 release:2 return release:1 return
acquire:2 complete:1 wait:1 release:2 return
```

```sh
ex=soundness/synchronization/examples/nested
python3 -B verify_soundness.py --psi-nested deliver "$ex.sync" "$ex.psisync" "$ex.ranks"
python3 -B verify_soundness.py --psi-nested skip "$ex.sync" "$ex.psisync" "$ex.ranks"
```

## Portable Rust artifacts

Run `mbx test -p source-compiler --test saved_sync_coverage -- --nocapture`
in Omega to inspect all eight tracked fixtures. A separate Lean reader
admits `unreached_default.psi` and `unreached_helper.psi` as closed graphs
of zero-argument unit calls and returns. The Rust test checks the same
graphs with the ordinary decoder. Four provider cases, one scalar program
and a retired format are rejected. The proof applies to execution of
the checked graph. General Omega launchers, hardware preemption, guest
native and Wasm execution remain outside the guarantee.
