# Production F — Measuring a selection decision through layout

An encoding priced with low registers can grow after allocation. Even when the
instruction bytes shrink, the aligned function can stay the same size. The
opt-in trial records a graph proposal and lets a fresh compilation keep its
input or try the other complete sequence. Allocation, encoding, branch patching
and placement run on that choice. No trial feature is enabled by default.

See [bounded alternative comparison](frontier.md) for automatic selection
among the original and rewritten forms at named sites.

## Findings on 12f89d5baba

A Dungeon x86-64 rewrite saved 14 predicted bytes but added 32 bytes to
the executable text. Two Squalr ARM64 rewrites saved four predicted bytes
each but together added 12 bytes to placed functions. Keep the input as a
live alternative when comparing emitted size. These are new counterexamples.

The earlier Production E summary supplied with the research assignment
reported +128 and +16 bytes on x86-64 and −48 and −64 bytes on ARM64 for
Dungeon and Squalr respectively. The Windows archive, exact source revisions
and treatment were unavailable. The following Windows cross-builds from
Linux **do not reproduce those four deltas**. They cannot explain the
historical changes. No default policy, optimizer bound or proof changed.

### Reconstructed controls

The ordinary graph policy and the heuristic without exact search or revisits
gave identical image digests on all four inputs. Raising the search bounds
also matched. Lookback reduced encoded row counts by 2, 2, 2 and 8 respectively
in table order, with no change to placed sizes. Rows include elided copies.
Do not infer retired instructions or runtime from this count.

| Ordinary Windows build | Encoded rows | Function bytes | Padding | Placed | Native 12 | PE .text | File |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Dungeon x86-64 | 6229 | 24043 | 1541 | 25584 | 26160 | 26194 | 29696 |
| Dungeon ARM64 | 5417 | 20444 | 0 | 20444 | 21024 | 21080 | 24576 |
| Squalr x86-64 | 11673 | 53271 | 2937 | 56208 | 56416 | 56462 | 64000 |
| Squalr ARM64 | 10919 | 47160 | 0 | 47160 | 47376 | 47456 | 54784 |

Keeping every graph input is a stronger control. Ordinary minus keep-all
gave the following deltas. A whole-program saving can hide local regressions.

| Build | Rows | Function bytes | Padding | Placed | File |
| --- | ---: | ---: | ---: | ---: | ---: |
| Dungeon x86-64 | −161 | −183 | +7 | −176 | 0 |
| Dungeon ARM64 | −193 | −316 | 0 | −316 | 0 |
| Squalr x86-64 | −343 | −429 | +61 | −368 | 0 |
| Squalr ARM64 | −347 | −336 | 0 | −336 | −512 |

### Dungeon, machine 404

At `404.0.62.10.14864904675687951747`, selection removed two copies,
folded the constant 88 into the multiply and scheduled both additions
before either shift. The two additions carried obligations 22 and 24 in
both sequences. The selected operations in execution order were

```text
input   copy 69→70, add5 9→71, shr4 71→72, add5 11→73, shr4 73→74,
        copy 72→75, copy 74→76, copy 8→77, const88→79, mul 12,79→78
chosen  copy 69→70, add5 9→143, add5 11→144, shr4 143→75,
        shr4 144→76, copy 8→77, mul88 12→78
```

| Observation | Keep this input | Ordinary |
| --- | ---: | ---: |
| Region model | 46 | 32 |
| Program after selected rewrites | 5973 | 5971 |
| Program encoded rows | 6226 | 6229 |
| Admitted peak live virtual registers | 14 | 14 |
| Admitted live points / interference edges | 2665 / 1072 | 2729 / 1102 |
| Spill slots / stores / reloads | 5 / 5 / 9 | 5 / 7 / 11 |
| Spill traffic in bytes | 112 | 144 |
| Function bytes / padding | 754 / 14 | 786 / 14 |
| Body object text / PE .text | 26128 / 26162 | 26160 / 26194 |
| Executable file | 29696 | 29696 |

Disassembling both images at 0x140006917 shows why. Both use RAX for
the two adds and shifts. Keeping the input completes each shift before
starting the next add. Ordinary selection stores both unshifted values to
the stack and reloads each before shifting. Both paths still store the shifted
results and emit the same four-byte multiply (`49 6b c4 58`). The four
extra operations survive forwarding, final scheduling and PE publication.

| Offset in ordinary function | Admitted transfer ID | Physical encoding | Operation |
| ---: | ---: | --- | --- |
| 235 | 188 | 48 89 84 24 c8 00 00 00 | store RAX at RSP+200 |
| 247 | 186 | 48 89 84 24 d0 00 00 00 | store RAX at RSP+208 |
| 255 | 189 | 48 8b 84 24 c8 00 00 00 | reload RAX from RSP+200 |
| 275 | 187 | 48 8b 84 24 d0 00 00 00 | reload RAX from RSP+208 |

The 32-byte difference was already present before forwarding. No other
function changed size. Eight other non-identical accepted sequences in
this function were vetoed one at a time with no placed-size change.
Vetoing all nine saved the same 32 bytes. The two-by-two comparison for
block 0 offsets 51 and 62 gave placed sizes 25584, 25584, 25552 and
25552 respectively for ordinary, keep 51, keep 62 and keep both. The
interaction was zero. This intervention isolates the region, not the
individual effects of its copy removal, constant folding and reordering.
On ARM64 the five corresponding non-identical accepted regions in machine
404 were vetoed individually and together. All left it at 492 bytes.

A separate rejected tie at `102.0.0.2.12204687065339985011` replaced
two copies from register 0 with a chain through register 1. Forcing that
complete proposal changed the image digest but left the function at 188
bytes plus four bytes of padding. Repeating observe after it restored the
ordinary digest.

### Squalr, machines 98 and 242

Both ARM64 choices remove one copy of a zero literal. Decision A at
`98.3.27.6.16878524755875839595` materializes zero directly in virtual
register 43 instead of going through 42. Decision B at
`242.0.0.11.10586362179649023160` does so in 12 instead of going through
10 and reorders argument copies. A fell from 24 to 20 predicted bytes,
B from 44 to 40. The seven single-site probes across these functions
found just these two placed-size regressions.

* With A, the emitted function contains an additional `mov x0, #0`
  (word `d2800000`) at offset 208. Both runs peak at 16 live registers
  and have four spill stores and four reloads.
* With B, three of 25 copies coalesce. Keeping the input coalesces six
  of 26. The ordinary image contains two additional moves before the
  call, `mov x0, x10` and `mov x3, x12` (words `aa0a03e0` and
  `aa0c03e3`). Both runs peak at ten live registers without spills.
* On x86-64 vetoing `242.0.3.8.8724561955793817996` reduces that
  function from 170 to 167 bytes. Padding grows from six to nine bytes,
  leaving both extents at 176. Keys must be rediscovered on each target.

| ARM64 intervention | 98 | 242 | Placed | Object remainder | Native 12 | PE .text |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary | 296 | 172 | 47160 | 216 | 47376 | 47456 |
| Keep A | 292 | 172 | 47156 | 204 | 47360 | 47440 |
| Keep B | 296 | 164 | 47152 | 208 | 47360 | 47440 |
| Keep both | 292 | 164 | 47148 | 212 | 47360 | 47440 |

The two local savings add exactly at function placement. The object
[aligns the end of the literal pool](../../../../../03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/objects/body_object/byte_literals.rs)
to 16. Both single vetoes cross the same boundary. The interaction
in PE text is 47456 + 47440 − 47440 − 47440 = **16 bytes**.
All four executables occupy 54784 bytes.

### Implication for dominance

Keep both legal alternatives when the order of independent producer and
consumer pairs or the sources of argument copies differ. These examples
disprove dominance by modeled bytes and peak live count together. They
do not prove that preserving every tie will pay for itself.

A bounded experiment can score the original and proposed plans after
layout, retaining the ordinary plan on ties. For two interacting decisions
score the four combinations. Including the ordinary plan bounds regret
against that plan at zero for the **measured size objective**, since the
minimum of a set is no greater than any member. The bound applies only
when all compared outputs pass the same checks and the selected plan is
realized unchanged. It says nothing about the global optimum or speed.
Here the two-plan Dungeon comparison saves 32 PE text bytes and the
four-plan Squalr comparison saves 16. Summing the individual Squalr
savings would predict twice the observed improvement.

## Protocol

The study used the development profile for instrumentation. Use one target and one fresh build directory per process. Keep the manifest,
source revisions, CPU guarantees and compiler binary fixed. An environment
variable is not part of the build cache key. Never reuse a trial output as
a production build. From the checkout root on Linux run

```sh
export CARGO_PROFILE_DEV_OPT_LEVEL=0
timeout 1000 mbx build -p omega -p native-compiler -p selected-instructions-to-bound-framed-machine --features graph-probes,allocation-research < /dev/null
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
manifest=samples/programs/gui/dungeon_crawler_smoke/build.omg
trial=$(mktemp -d)
OMEGA_RECOVERY_TRACE=1 OMEGA_ALLOCATION_DIR="$trial" OMEGA_DAG_TRIAL=observe timeout 840 target/debug/omega build --timings --target windows_x86_64 --build-dir "$trial/out" "$manifest" < /dev/null > "$trial/stdout" 2> "$trial/trace"
```

The timing option supplies boundary counts. Discard durations. For Squalr
use the [scanner harness instructions](region_measurements.md#reproduce-the-application-traces)
with Squalr `9aab77fbc7d00cd18859728052115e8b112e8dc3` from the
[previous graph study](../noltis/README.md). The sample submodule revision
`33acfb3a` imports the old path for filesystem authority and failed before
selection. The harness and scanner source stayed unchanged.

A `decision` row contains the site, mode, ordinary preference, trial preference,
estimated input and output bytes, local or joined scope and both sequences.
Each instruction lists its ID, kind and virtual operands in order. `None`
means an unknown price. The `outcome` row shows the final regional choice
after any lookback comparison. Regions that exit before constructing a
proposal have only an outcome. An empty sequence deletes dead instructions.

A site consists of machine ID, block index, starting instruction index, width
and a digest of the selected input, separated by dots. Indices start at zero.
The digest uses Rust debug formatting and DefaultHasher within one compiler
build. It is a guard against stale offsets, not a proof of identity. Keep
the original trace and check the sequences and number of occurrences.
Identical repeated visits share a key. Reject a missing or repeated match
for single-decision attribution. Compare sorted records, since workers can
interleave. A later decision with changed input is a downstream effect.

Repeat the command with a new directory and change `OMEGA_DAG_TRIAL`.

| Mode | Intervention |
| --- | --- |
| `observe` | Record ordinary choices |
| `keep,KEY` | Veto the proposal before committing scratch registers or instruction IDs |
| `alternative,KEY` | Admit the complete local proposal at the profitability comparison, even if it loses there. Earlier feasibility checks still apply |
| `heuristic` | Disable both exact search and the placement revisit |
| `exact`, `revisit` | Enable just the named member of that pair |
| `extended`, `lookback` | Enable the corresponding additional search |

Supply multiple keys separated by commas for a joint intervention.
Omitting keys applies the mode to all regions except that `alternative`
requires a key. Verify that the requested outcome actually changed. Use
a second fresh ordinary build to verify reproducibility. For sites A and B
measure ordinary, keep A, keep B and keep both. The interaction is the sum
of ordinary and joint sizes minus the two single-intervention sizes.

## Holding the checked input fixed

For a cheaper comparison add `OMEGA_GRAPH_PROBES="observe heuristic keep lookback extended"`
to the build command. Omit `OMEGA_ALLOCATION_DIR` for this pass. Each mode
runs the native driver on the same retained Psi input with separate receipts,
in a scoped worker pool experiment. It records the complete executable length
and BLAKE3 digest, then drops that image. Only the subsequent requested build
publishes its image. That build uses `OMEGA_DAG_TRIAL` independently. The
spill comparison also uses this pool slot, so the two experiments cannot run
together. Use a fresh process per arm for allocation CSVs and independent
validation. The probes do not run the final publication validators.

Separate the stderr records between each `probe begin` and `probe end`.
After the last end marker the build produces the ordinary records. Compare
the observe probe with this last run to check for unintended state carryover.
When using the diagnostic features, verify that the trace includes both
`decision` and `placed` lines before attempting attribution.

## Reading the measurements

Join by machine within each build. Instruction identifiers can change after
rewriting. Compare the full function when the correspondence is ambiguous.

* `homes.csv` gives the peak simultaneously live virtual registers in the
  admitted assignment. `failures.csv` covers failed attempts separately.
* `traffic.csv` gives selected spill stores and reloads. Use the
  [recovery trace](../../../../../../../../../../wiki/drafts/designs/recovery_trace.md)
  to distinguish inserted accesses from those surviving forwarding.
* `span framed`, `span forwarded` and `span layout` contain physical bytes
  before final fixups. Validator runs can repeat these rows.
* `placed` gives machine, section offset, function bytes, trailing padding
  and placed size. Function bytes include frame code and internal padding.
  Check the offsets are contiguous and the sum of placed sizes agrees with
  the final placed extent. Native 12 also accounts for object data such as
  the [literal pool](../../../../../03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/objects/body_object/byte_literals.rs). Check the executable section independently. File
  alignment and other sections can mask a text change.

Static counts do not establish runtime profitability. An algorithmic change
can reduce the number of loop iterations, and a longer instruction sequence
can shorten a dependency chain. Neither effect follows from code size alone.

## Validation and reproduction

Use the same compiler and command as above. For each row use a fresh
directory, add `--validator TargetOperationCorrespondence --validator FixedFrameCorrespondence`,
and set `OMEGA_DAG_TRIAL` to the indicated value. For the Squalr singles
omit `OMEGA_ALLOCATION_DIR` and `OMEGA_RECOVERY_TRACE`. These six runs
passed both validators. Compare PE section sizes with `llvm-objdump -h`
and the instructions with `llvm-objdump -d`. The Linux host did not run the
Windows programs. This validates a static size comparison only.

| Target and manifest | Trial | SHA-256 of PE |
| --- | --- | --- |
| windows_x86_64 Dungeon | `observe` | `4cd0e8fd91828fc378b00c36ac2a24e7275c6e775bdb03188e0f94f8060522b3` |
| windows_x86_64 Dungeon | `keep,404.0.62.10.14864904675687951747` | `9260f796741188f27e354d468440160f2bda70837d9dee35a757265996ac9e4e` |
| windows_arm64 Squalr | `observe` | `c400e2d9b3c5e70d9c09be2293a51d87bd5b966f63e12efb565809fda71069d9` |
| windows_arm64 Squalr | `keep,98.3.27.6.16878524755875839595` | `269a28c79adddaee5212dd86e0d109364b808cdfeae89963df384ee028940561` |
| windows_arm64 Squalr | `keep,242.0.0.11.10586362179649023160` | `0ae903309a88285d24270150937ecc2bb61cdb77454c78e9e7161c7c3b0c596b` |
| windows_arm64 Squalr | `keep,98.3.27.6.16878524755875839595,242.0.0.11.10586362179649023160` | `9869c220d0131468ff5a291411e0e25fc9cbe2bb6ad95e1916094a41f424553b` |

Run the surrounding graph and placement tests with

```sh
CARGO_PROFILE_TEST_OPT_LEVEL=0 timeout 1200 mbx test -p selected-instructions-to-selected-instructions --features dag-trial,dag-bytes --lib aegraph:: -- --test-threads=1 < /dev/null
CARGO_PROFILE_TEST_OPT_LEVEL=0 timeout 850 mbx test -p selected-form-encoding-to-resolved-layout --features recovery-trace --lib text_placement < /dev/null
```
