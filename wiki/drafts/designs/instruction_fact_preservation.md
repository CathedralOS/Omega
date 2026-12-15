# Following an integer guard into the executable

A comparison bounds a value on one path. Instruction selection can prove that
the high bits vanish on that path, yet a later optimization can move both arms
above the branch. The bound then says nothing about the shared shift. The selector now uses the bound before moving instructions. Return
if-conversion can then eliminate the conditional move and its comparison.

## Where the fact belongs

| Phase | What to preserve or check |
| --- | --- |
| Ingest, resolve and type | Preserve integer width, signedness, shift semantics and the identities of both operands. |
| Lower and check | Keep the guard and both successor arguments. The checker owns safety and rechecks rewritten Psi. |
| Publish and admit Psi | The comparison and control flow suffice here. No new proof seal, execution authority or ABI assumption is needed. |
| Bind, lower and legalize | Preserve the source value and operation IDs, branch polarity and the meaning of the shift count. |
| Select instructions | `ScopedValueRanges` computes the interval at the use. The edge `word < 256` bounds a `u64` to [0, 255]. Its right shift by eight has range [0, 0]. |
| Optimize selected instructions | A single-definition register can carry a range while its identity and scope survive. A block refinement expires outside that block. After if-conversion the predecessor cannot use a successor's bound. |
| Allocate, resolve transfers and build frames | Check the reduced instruction stream and physical register moves. Virtual register numbers have no authority after reassignment. |
| Encode, lay out, link and publish | Inspect instructions and byte counts separately. Alignment may absorb a shorter body. Run the published program and compare registered tests with Psi. |

The [compiler-wide inventory](../../development/fact_transport_inventory.md)
covers other families, including storage versions, loans, cleanup and effect
ordering. A numeric interval cannot authorize a load across a write, discard a
trap or justify shortening a loan. The inventory and dashboard have their own
historical revisions. Their counts are not measurements of this experiment.

## Intervention and controls

For `word < 256`, the low arm returns `(word >> 8) ^ salt` and the high
arm returns `(word >> 8) | salt`. The low arm returns salt. The high arm's
expression also returns salt whenever the low arm runs. Evaluating the high
expression unconditionally therefore suffices. Change the limit to 257 and
that argument fails. At (256, 1) the guarded result must be zero, while the
unconditional OR gives one.

* The selector records which operand the bitwise operation preserves. Its
  demand walk still visits other uses and effectful or pinned producers.
* Return if-conversion already checks whether both arms can run unconditionally.
  Before emitting a conditional move, compare their results under one path's
  incoming bounds. When they coincide there, return the **other** expression,
  which was already correct on the remaining path. Restrict the walk to
  copies, OR, XOR and unsigned immediate right shifts of incoming values.
  Reject a range from a definition inside the moved arm. Drop a lone dead
  comparison only when its metadata can move to the return.
* Inlining, renumbering and earlier conversions can invalidate selected IDs.
  Ignore stale evidence. The walk uses the existing arm size limits and adds
  no graph search, register allocation trial or code layout pass.

An experiment moving graph optimization before if-conversion removed the XOR
but introduced a branch. On the original single-function probe, the optimized
fixture grew from 38 to 40 selected instructions. Using only the earlier
bitwise identity produced six x86-64 instructions in the function, retaining
the compare and conditional move. The committed fixture includes both limits.

## What reached the processor

The Linux x86-64 executable for the two-limit fixture uses the following
instructions for `split`, including the ABI return.

```asm
mov    %rdi,%rax
shr    $0x8,%rax
or     %rsi,%rax
ret
```

This matches a direct implementation of the unconditional expression for
the chosen ABI. It is a reference sequence, without a proof of minimal
latency across processors or instruction sets. The control retains the XOR,
comparison against 257 and conditional move.

| Linux x86-64 measurement | Parent | Change |
| --- | ---: | ---: |
| Target operations | 59 | 59 |
| Selected instructions | 87 | 87 |
| Optimized instructions | 63 | 59 |
| Framed instructions | 63 | 59 |
| Encoded object bytes | 288 | 272 |
| Executable bytes | 4,424 | 4,408 |
| `split` instructions through return | 8 | 4 |
| `split` bytes excluding padding | 28 | 11 |
| `wider` instructions through return | 8 | 8 |

The measurements compare the patch with `5cc8175f8d5`. Both compilers used the same dev profile
with `CARGO_PROFILE_DEV_OPT_LEVEL=0`. The numbers above come from
`--timings-tsv` and disassembly of the published binaries. Both stage
validators passed for the new Linux x86-64, Linux ARM64 and Windows x86-64
images. Only Linux x86-64 ran on this host. The existing masked search
(`masked_cut_9`) and `samples/programs/algorithms/record_range_search`
executables passed and were byte-identical to their parent builds.

## Local timing check

On the workstation's Xeon Platinum 8573C, 22 paired runs of 67,108,864
calls took a median 136 ms before and 130 ms after (4.4% lower). The two
11-pair batches measured 138 to 132 ms and 135 to 128 ms. The new image
won 17 pairs and tied one. This includes loop, call, launch and layout costs.
The loop moved by 16 bytes. The timing does not isolate any one instruction
or predict application latency. The desktop was shared and the intervals
overlap. No compiler default or cost weight is calibrated from these runs.

For this smoke check, keep `split` unchanged, remove the registered test
group from the Build root, and replace the rest of the source with the
following entry point. Use the same build command without validators for
both revisions. Alternate which executable runs first, reversing the starting
order for batch two. Time each with
`time timeout 5 taskset -c 1 /tmp/guarded-output/omega-program </dev/null`.
The checksum keeps the calls observable. The registered boundary tests
independently check the expected answers.

```omega
public machine main() crashes? Trap {
    transition { _ -> iterate(0, 67108864, 0) }
    machine iterate(cursor: u64, limit: u64, checksum: u64) crashes? Trap
    requires cursor <= limit
    terminates by (cursor, limit) -> Nat::BoundedDistance {
        transition cursor < limit {
            true -> step(cursor, limit, checksum),
            false -> finish(checksum)
        }
    }
    machine step(cursor: u64, limit: u64, checksum: u64) crashes? Trap
    requires cursor < limit
    terminates by (cursor, limit) -> Nat::BoundedDistance {
        let result: u64 = split(cursor & 65535, cursor >> 16);
        transition { _ -> iterate(cursor + 1, limit, checksum ^ result) }
    }
    machine finish(checksum: u64) crashes? Trap {
        transition checksum == 0 {
            true -> done(),
            false -> wrong()
        }
    }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
```

## Cost of compiling the fixture

For four pairs in each CPU configuration, sum Native 05 and 06 from
`--timings-tsv` per build, then take the median. Use a fresh build directory
for each run, omit validators and pin the compiler with `taskset -c 1,2` or
`taskset -c 1`. The order was parent/change, change/parent, change/parent,
parent/change. These are wall times for dev compilers on a shared machine.

| CPU affinity | Parent samples (ms) | Change samples (ms) | Median before → after |
| --- | --- | --- | --- |
| 1, 2 | 47.898, 40.426, 42.755, 49.085 | 74.492, 45.102, 58.448, 132.705 | 45.33 → 66.47 ms |
| 1 | 86.718, 36.553, 42.215, 59.009 | 55.754, 53.632, 45.951, 91.033 | 50.61 → 54.69 ms |

Both medians increased. The adjacent target-lowering stage also varied from
10 to 91 ms in the two-CPU runs. These observations leave the incremental
cost uncertain. A release build on a controlled host needs to measure it
before using these numbers for any planning policy.

## Reproduce

Run from a pooled checkout. For an A/B comparison use the same commands on
the parent revision with the fixture copied unchanged. Keep the host, target,
compiler profile and Build options fixed.

```sh
fixture=source-rust/subsystems/compiler/psi-to-native/pipeline/01_select/02_selected-instructions-to-selected-instructions/tests/fixtures/fact_preservation/positive/guarded_mask
timeout 600 mbx test -p target-operations-to-selected-instructions --lib </dev/null
timeout 600 mbx test -p selected-instructions-to-selected-instructions --lib if_convert </dev/null
timeout 1800 mbx build -p omega --bin omega </dev/null
export OMEGA_LIBRARY_ROOT=$PWD/source/library
compiler=${CARGO_TARGET_DIR:-target}/debug/omega
timeout 240 "$compiler" build --target linux_x86_64 --compare-tests "$fixture/build.omg" </dev/null
timeout 240 "$compiler" build --timings-tsv --target linux_x86_64 --validator TargetOperationCorrespondence --validator FixedFrameCorrespondence --build-dir /tmp/guarded-output "$fixture/build.omg" </dev/null
timeout 8 /tmp/guarded-output/omega-program </dev/null
objdump -D -b binary -m i386:x86-64 --start-address=4096 --stop-address=4416 /tmp/guarded-output/omega-program
```
