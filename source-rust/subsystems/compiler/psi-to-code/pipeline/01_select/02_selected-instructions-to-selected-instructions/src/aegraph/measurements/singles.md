# Production F — A bounded search for smaller direct images

The [automatic screen](screen.md) compares eight masks for three sites,
plus discovery and publication. That makes ten native compilations of one
retained Psi input. The opt-in `OMEGA_GRAPH_FRONTIER=singles` mode needs at
most five. It measures each individual veto and omits joint requests.

## What can be trusted

Discovery runs ordinary selection and measures the direct image. For each
of up to three nominations, keep one input and let the other sites take
their ordinary rewrites. Require each site to occur exactly once and the
veto to block an improving proposal. Select only among observed images.
The ordinary image is always eligible. A change must reduce text length or
file length and may increase neither. Prefer smaller text, then smaller
files, then the lowest mask. Equal sizes retain ordinary selection.

Recompile the winner with the original publication request. Check both
sizes and the full BLAKE3 digest before release. A selected veto also has
to match its decision record again. A failed probe or mismatch is a
diagnostic. If discovery finds no eligible sites, publish ordinary code
and verify its digest. The comparison still needs an isolated worker pool
and a direct image. Existing graph or spill comparisons cannot be mixed.

For k nominations this costs k + 2 native compilations. The size guarantee
is relative to this build's measured ordinary image. Only the region input
or its normally selected replacement is used. The mode does not promote a
rejected proposal, change proof admission or change any default setting.

## Why exclude combinations?

[Alignment predictions](context.md) rely on placements remaining independent.
Two shortlisted sites in the sensor codec share the same function and even
the same block. A single veto can affect the other's allocation. A size
prediction for their union cannot substitute for a measurement.

The single-site policy deliberately gives up joint optimality. For example,
two vetoes can each add a byte yet save ten bytes together. The unit test
keeps this counterexample. Use `screen` to investigate interactions.

## Linux calibration

The original width tie rule favored smaller predicted savings. In Dungeon
on Linux four regions each had ten instructions. The rule picked a 42-byte
input priced to save ten bytes. An explicit trial at another tied site
(`404.0.61.10.10576270765422251442`) cut the executable by 32 bytes.
Its input was priced at 46 bytes and its replacement at 32. The current
screen therefore breaks equal instruction counts by larger estimated
input bytes, then smaller savings, then key. This gives expensive regions
priority without assuming they will win. The copy ranking is unchanged.
Both automatic modes share this ordering. This example informed the
change and counts as calibration.

## Verification on programs

The compiler at `42c2790b73b` (base `90bade57fe5`) ran the revised
heuristic. All nine bounded publications matched exhaustive references
byte for byte. All 36 common mask measurements matched on text and file
length and BLAKE3 digest. All publications passed both stage validators.
This confirms the result on these shortlists. It does not prove that
joint-only wins never occur or that the shortlist contains the global best.

| Target and program | Eligible | Ordinary text | Published text | File bytes, ordinary → published |
| --- | ---: | ---: | ---: | ---: |
| Linux x86-64 Dungeon smoke | 178 | 24792 | 24760 | 28888 → 28856 |
| Linux x86-64 Huffman codec | 61 | 6760 | 6760 | 10856 → 10856 |
| Linux x86-64 sensor compression | 58 | 5624 | 5624 | 9720 → 9720 |
| Linux x86-64 allocation replay | 175 | 33688 | 33688 | 37784 → 37784 |
| Linux x86-64 fact dashboard | 220 | 46216 | 46216 | 50312 → 50312 |
| Linux x86-64 fixed-limb arithmetic | 36 | 5240 | 5240 | 9336 → 9336 |
| Linux x86-64 wire protocol | 76 | 26808 | 26808 | 30904 → 30904 |
| Windows x86-64 Dungeon smoke | 177 | 26194 | 26162 | 29696 → 29696 |
| Windows ARM64 Squalr | 188 | 47456 | 47440 | 54784 → 54784 |

Five Linux controls used the same binary. The allocator used the earlier
`8b6484dd18b` build and the dashboard and Windows controls used the
[screen study](screen.md) binary at `018d2b08e49`. The Linux allocator
and dashboard are repository tools. Their exhaustive runs used the same
site keys as the later bounded runs. Other comparisons across compiler
revisions can be misleading. In particular, the earlier Huffman baseline
was 16 bytes larger. The table uses the revised compiler for both sides
of that row and attributes no savings to the heuristic.

We executed all seven Linux outputs. Dungeon passed campaign, collision,
combat and pixel checks and printed the same output as its ordinary image.
Huffman reconstructed the 16-byte message from 29 bits. The sensor codec
matched all 44 input fixtures. Allocation replay matched both reference
costs on 18 recorded instances. The dashboard rendered the same 5691 bytes
as the reference and rejected the same two boundaries in strict mode.
The remaining two samples were added after fixing the width rule.
Fixed-limb compare, add, subtract, multiply, division and formatting
checks passed. The wire sample round-tripped 13 bytes and exited 70 as
specified. Windows checks were cross-builds only.

The wins came from the calibration workloads. The six other Linux programs
showed no reduction. Treat this as a bounded candidate for explicit size
experiments. Five native passes still have a cost, and these measurements
establish neither runtime improvement nor a compilation time budget.
A default rollout would need more independent benefits and controlled
cost measurements.

## Reproduction

From the checkout root, set `manifest` to the program's `build.omg` and use
a fresh directory for each mode. The research environment variables are
outside the cache key. The commands below use the same development profile
as the observed builds. They do not measure compilation speed.

```sh
export CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_TEST_OPT_LEVEL=0
export OMEGA_LIBRARY_ROOT="$PWD/source/library"
timeout 980 mbx build -p omega -p native-compiler \
  -p selected-instructions-to-bound-framed-machine \
  --features graph-probes,allocation-research \
  --config 'profile.dev.package.terminal-semantics.opt-level=0' < /dev/null
trial=$(mktemp -d)
OMEGA_GRAPH_FRONTIER=singles timeout 820 target/debug/omega build \
  --validator FixedFrameCorrespondence --validator TargetOperationCorrespondence \
  --target linux_x86_64 --build-dir "$trial/out" "$manifest" \
  < /dev/null > "$trial/stdout" 2> "$trial/trace"
grep '^frontier' "$trial/trace"
timeout 20 "$trial/out/omega-program" < /dev/null
timeout 800 mbx test -p native-compiler -p selected-instructions-to-selected-instructions \
  --features graph-probes,dag-trial,dag-bytes --lib -- frontier aegraph::trial < /dev/null
```

For the exhaustive control replace `singles` with `screen` and compare the
published files with `cmp`. For Windows substitute the target in the table
and use the [Squalr harness revision](production_f.md#protocol). Check
the PE section with `llvm-objdump -h`. Only run each binary on its host.

The sample manifests under `samples/programs/` are `gui/dungeon_crawler_smoke`,
`text/huffman_codec`, `scientific/bounded_sensor_compression`,
`arithmetic/fixed_limb_bignum` and `systems/wire_protocol`. The two tool
manifests are in the directories below.

For Linux use these program-specific checks in place of the empty-input
command where applicable.

* In `samples/programs/scientific/bounded_sensor_compression/data/cases.json`
  feed each named input file through stdin. Check exit, exact stdout bytes
  and empty stderr including refusal cases.
* For `tools/allocation-replay` use the [recorded comparison](../../../../../../../../../../tools/allocation-replay/README.md)
  on columns 5–10 of the captured gap rows and check both output costs.
* Run `tools/fact_dashboard` with `tools/fact_dashboard/baseline_origin_main.tsv`
  as its first argument. Compare the rendered Markdown and repeat with
  `--strict --check-only`. The baseline includes two failing boundaries
  with 21983 unexplained losses and 13 silent substitutions in total.
  Strict rejection is expected.

## Measuring equal-size alternatives

Equal text and file lengths can hide changes in executed instructions.
Use the ordinary and alternative whole-image BLAKE3 digests from a
`singles` trace to request a specific pair. Run the same build in a fresh
directory with the following environment setting.

```sh
export OMEGA_GRAPH_FRONTIER="tie:$ordinary_digest:$alternative_digest"
```

The driver repeats discovery and the single-site probes. It requires
ordinary selection to win the size comparison, the ordinary digest to
match and a distinct alternative to match both sizes and the requested
digest. The first matching mask in ascending order supplies the veto.
Publication repeats that decision and verifies the image as in singles.
A stale pair, an empty shortlist or a better size winner fails the request.
A site key alone cannot establish that an intervention happened.

This mode lets an experiment measure a tie on the target host. It does
not run programs during compilation or infer speed from a hash. Check
the published digest and program outputs before comparing profiles.
Keep input sets, executable hashes and target details with the results.

## Breaking ties with occupied bytes

`OMEGA_GRAPH_FRONTIER=occupied` uses the same probes and size winner as
`singles`. Among rows matching that winner's text and file lengths, switch
only for a strictly smaller sum of framed function lengths before trailing
alignment. The layout stage reports the lengths of emitted function
fragments. Each probe sums them across its compiled bodies.
Prefer the lowest mask among equal improvements. Recheck this sum along
with the image digest, lengths and site outcomes during publication.

A shorter function can leave a larger gap before the next aligned entry.
For example, removing a three-byte register move can leave the executable
unchanged in size. Occupied bytes measure this difference. They cannot
establish how often a function runs, how many instructions it executes
or how long it takes. A smaller body can also require more instructions.
Use the paired comparison above to test both directions independently.

## Measuring all nominations together

With three nominations, testing each separately costs five native passes
and never observes their interaction. Set `OMEGA_GRAPH_FRONTIER=joint`
to compare ordinary code with one candidate that keeps the input at
every nominated site. Use the same fresh output directory protocol as
above. This mode has three passes at most.

1. Discover and measure the ordinary image.
2. If there are nominations, veto them together. Verify each decision
   exactly once and measure the resulting complete image.
3. Publish the winner and check the plan, image digest, both lengths
   and framed function byte count again.

The candidate must improve at least one of text and file length without
increasing either, or match both and reduce occupied bytes. Otherwise
ordinary selection wins. A missing or inconsistent veto fails the probe.
An empty shortlist skips the second pass.

This comparison can find savings that require two changes together.
It can also discard an individual win when another veto offsets it.
For example, if one veto saves three bytes and another costs four, the
combined change can lose a byte. Use `screen` to measure all subsets of
the same shortlist. Compare mask zero and the mask with every bit set
against the joint trace. Screen chooses by text and file size alone,
so its publication can differ on a tie.

## Reusing graph results outside the nominated machines

`OMEGA_GRAPH_FRONTIER=local` makes the same comparison as `joint`.
During discovery it keeps at most 4,096 function graph calls, including
inputs and results. This is a record limit. Memory also depends on
function size, shared blocks and proof ranges.

The candidate excludes every nominated machine from reuse, even if only
one of its blocks contains the site. Machine identity indexes the sorted
discovery rows. A hit also requires equality of the selected function
including contracts and provenance, register environment, constraint keys,
register class, complete cost model, checked and selected ranges and
entry normalization. A miss runs graph optimization normally. The result
includes the optimizer's change flag because it controls later cleanup.

The `frontier local` line reports eligible discovery rows and reused and
recomputed candidate calls. These are graph invocations. One machine
may have multiple calls. A reused invocation produces no new decision
trace. All named vetoes still require exactly one observed outcome each.

The local mode uses the cache for one probe. Allocation, encoding and image
layout run normally, and publication recomputes all graph results
without the cache. Compare local with joint in fresh output directories.
Require equal site lists, both measured rows, the verified row and
byte-identical published files. Counting avoided calls does not measure
the cost of capturing, comparing and copying functions.

## Retrying without the widest nomination

`OMEGA_GRAPH_FRONTIER=adaptive` first measures the same combined veto as
`homes`. If ordinary wins, including on a size tie, the
probe drops the widest nomination and tries keeping the other inputs.
Discovery identifies the widest site by rank. Its bit comes from the
sorted keys, so it can occur anywhere in the mask. With one site there
is no second candidate. A combined improvement also stops
the search.

At most two private candidates share the discovery graph and placement
snapshots. Each has fresh intervention observations and counters. Both
must observe every named outcome exactly once. The winner is rebuilt
without snapshots. This heuristic can miss better subsets after a win or
when a losing site belongs to the remaining copy nominations. Compare
with `screen` in a fresh build directory by matching the measured rows
for each mask, including digests. Apply the occupied-byte tiebreak to
those rows separately because screen only ranks text and file sizes.

## Diversifying the copy nominations

`OMEGA_GRAPH_FRONTIER=literal` keeps the widest site and the best distinct
copy reduction. For the last slot it prefers a copy reduction whose input and output
start by materializing the same integer. Such a region can lose a coalescing
opportunity even if it removes a virtual copy. Rank these regions by most
copies remaining, then smallest local saving, numeric machine ID and full
key. If the top literal nomination overlaps a prior choice or is absent,
use the next ordinary copy choice.

Compare the full veto and, for at least two sites, the veto excluding the
widest site. Measure both even if the first improves size. They share the
discovery snapshots and have separate observations. With discovery and
uncached publication the limit is four native passes. The ordinary image
remains eligible. This is a separate heuristic and may miss an improvement
found by adaptive. To check the shortlisted subsets independently, pass
the comma-separated sorted keys from the sites line as the frontier value
in a fresh build directory and compare measurements by mask.
