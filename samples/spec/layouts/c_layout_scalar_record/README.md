# C scalar-record layout

Fact: library C layout preserves scalar values with C ABI field offsets, trailing padding and transparent alias identity.

Parent: `library representation families` in [TASKS.md](../../../../../TASKS.md).

All nine transport places pass native Windows x86_64/Terminal execution with
exit 0, and all nine authored twins reject in
[pilot 41317050719](https://github.com/CathedralOS/Omega/actions/runs/41317050719).
The ordinary [core policy](../../../../../source/library/core/memory/c_layout.omg)
computes scalar placement from the target-resolved schema. It selects no compiler
format registration and grants no foreign or storage authority.

The root record has `u8`, `u64` and `u16` fields. Its C member offsets are 0, 8
and 16, with extent 24 and alignment 8. Values 17, 42 and 9 survive interchange
between `CLayout<Record>` and its complete `LayoutStorage` expansion. A shared
view of fully initialized, aligned `[u64; 3]` backing observes the same fields
at the independently authored offsets. We do not recast uninitialized record
padding to bytes. Size and alignment queries through the alias check the complete
extent and alignment. Every observed discrepancy traps.

`invalid/wrong_policy` substitutes a distinct named policy with identical geometry;
transparent aliases do not erase policy identity. The other controls reject a
nested native record, numbered fields and a sum. The policy now also composes scalar arrays and explicitly selected child
representations, covered by the [nested representation row](../../c_layout_nested_representation/README.md).
Bare native aggregates, empty records and sum cases still reject; their native
geometry is not evidence of a selected child representation. Ordinary scalar domains and access obligations remain
in force; policy geometry grants no atomic or concurrent access permission.

`controls/static_type_argument` independently passes an alias as an ordinary
generic call's static type argument. Its twin changes only an erased alias
argument from copyable `u64` to affine `Resource`; the alias still owes `[copy]`
when its expansion is simply `u64`. This checks ordinary formation rather than
introducing a layout-query exception.

`invalid/unused_initializer` keeps an unused declaration's target-dependent
constant-formation obligation: subtracting 17 from the 16-byte packet extent
must reject even when no executable body reads that constant.

## Nearest existing row

[Imported representation aliases](../../transparent_generic_aliases/imported_representation/README.md)
already prove alias/explicit identity with two `u64` fields placed at authored
constant offsets. This row adds reusable schema-driven C placement: mixed-width
`u8/u64/u16` fields require gaps at bytes 1–7 and 18–23, offsets 0/8/16 and a
24-byte extent. Independent initialized backing and size/alignment observations
establish that physical placement. The ordinary policy walks reflected fields
and computes padding; it does not contain a per-record placement table.

## Current evidence

Windows matching-host evidence comes from [pilot 41317050719](https://github.com/CathedralOS/Omega/actions/runs/41317050719)
on exact source `496aaf641bf2d6d5176030516d443e84432bda6d`. The actual runner is
`windows-2022`, Rust host `x86_64-pc-windows-msvc`, and target `windows_x86_64`.
Its authenticated `opt_level=1` CLI image is
`f338721b58882f10dabdd096abfc96b491f4ea4b04c92a7ed91e7016f794603d`.
Every positive invokes native and Terminal execution against its authored exit 0
oracle; every twin matches its intended checking refusal. The selected-provider
17/29 counterfactuals, initialized backing, values, geometry and alias operations
are unchanged.

Both C rows share one producer and 36 sample projects: nine positives and nine
twins per row. Preparation took 1401.078s, authentication 0.906s and all projects
172.016s. Samples-only preparation built no corpus runner or runner profile.
The raw emitted summary/sample JSON, actual job metadata and exportable source
bundle retain the measured source and Windows host. This is existing-row
execution evidence; complete platform ABI migration and parent acceptance remain
separate work.

Optimized Linux x86_64 producer `4e6a0f454c1c57634066be59be9d2a4c2a64fe05`,
image `651947e3b3ce37e7b2dce51abd43c5c1e35bc26a698a39af14087b07edf3d574`,
executes the complete root and the existing nominal size-query local with native
and Terminal exit 0. Pilot [41277462630](https://github.com/CathedralOS/Omega/actions/runs/41277462630)
reused the identical producer bytes: preparation 170.904 seconds, checking 16.822
seconds, and native/Terminal execution 13.959 seconds.

The same producer's [four-case observation](https://github.com/CathedralOS/Omega/actions/runs/41276586247)
checks both positives and rejects both arithmetic controls. The unused initializer
produces bounds `[-1, -1]`; the payloadless nominal sum uses a four-byte tag, so
its subtraction produces `[-4, -4]`. Both refuse values outside the `u64` bounds.
The nominal expected message initially assumed `-1`; it now matches the saved
exact `-4` refusal. Program sources and obligations are unchanged. That workflow
remains recorded as failed because of the old expectation; its actual refusals
are reused, not relabeled as a green workflow. Preparation was 570.377 seconds
and checking 24.038 seconds.

The ordinary static-alias generic positive/copy-bound twin and the four
schema/policy controls retain their passing observations from optimized producer
`47e16a76404460206b0a7382be7b93dd3d3de6db`, image
`46349017e1955bd3102a8ac99497818bd07e85fdc398520b63d286abb4aeb892`, in
[pilot 41274535924](https://github.com/CathedralOS/Omega/actions/runs/41274535924).
The later changes affect deferred scalar formation and evaluation ordering;
these unchanged cases contain no deferred layout-query arithmetic. Their alias
admission, policy geometry and incompatibility judgments are unchanged. That
first workflow's accepted arithmetic negative and internal initializer error
remain historical failures, repaired by the later producer.

Validation uses the focused runtime and refusal cases; no full Rust suite was run. Earlier query-free Mac ARM64
diagnostics are historical, not qualification of this complete root.

Complete nested C records/platform migration and the parent capability remain
open. The installed
SDK15.5 arm64 oracle confirms Darwin stat 144/8 and timespec 16/8, including
nanoseconds and reserved fields; no platform source migration is claimed here.

## Current integration

Main publishes calling-policy code with the shared Product and closes its
actual invocation under a distinct scalar receipt. This replaces the earlier
producer-scoping workaround; that redundant layer was removed. The remaining
compiler changes are ordinary static-alias normalization and early refusal of
independently ready scalar debts.

Integrated optimized Linux source `f2e527c568c2f1c685fdb40c0be45cdf8f57509d`
(on published main `fbd577583f3`), CLI image
`be4025835a8f589976a3d5223f71865bb0c8c0b35b48d301ba69a2ce80815d9a`,
passes the exact four affected cases in
[pilot 41285540003](https://github.com/CathedralOS/Omega/actions/runs/41285540003).
Both positives pass checking and native/Terminal execution with exit 0. Both
arithmetic controls reject with their exact expected bounds. Preparation took
1111.795 seconds, checking 22.970 seconds and native/Terminal execution 12.828
seconds. Historical observations above retain their actual producer identities;
the unchanged source alias and schema/policy controls are reused as described.
No further compiler build is required for documentation or queue revisions.

## Transport evidence

The local, owned-field and by-value parameter places preserve the same fact.
Their twins change only the receiving policy to a distinct named implementation
that delegates to the public C policy method and produces identical geometry.
Both native and Terminal execution exit 0 for all three positives, and all three
twins reject their policy mismatch in
[pilot 41294262072](https://github.com/CathedralOS/Omega/actions/runs/41294262072).
The optimized Linux producer is `c3f4afa6474b746e08b92358ba96ee24db40a614`, image
`916d7eb79e2479f18f957710b7963d724e8022b4e8f7282fa620234440f474e8`.
Preparation took 495.891 seconds and the six cases took 30.690 seconds.

The integration conflict retains main's new derived layout-dependency visits in
the shared data traversal; authored replay disables derived references. The
sample/library sources, member visibility lookup and constructor receiving check
retain their tested meaning. Incoming main changes are covered by normal queue
admission, without relabeling the earlier runtime observations as a new producer.

Call results, both arms of a match join, and a named constant materializing the
complete record also pass native/Terminal execution with exit 0. Their three
policy twins reject in [pilot 41300391077](https://github.com/CathedralOS/Omega/actions/runs/41300391077),
including the independently run corpus mirrors. The optimized producer is
`cb12b89db5655e90baf284096fa6cd6ac4461c69`, image
`0f71437986860cea454a86772caf1dbdeec1dd3f837fd968ce77b1c7b70bb7de`.
Preparation took 714.492 seconds; corpus checking took 29.051 seconds, corpus
native/Terminal execution 24.036 seconds, and samples 47.666 seconds. Native
execution was on Linux x86_64; the separate corpus checking leg records its
actual default `macos_arm64` check target. The six checking rows are copied from
the runner's raw observations with that source stamp. No other host was executed.

Constant preparation retains alias ownership, declared-type readiness, and
transparent alias expansions during canonical payload replay. Projected source
replay uses the same declaration visitors as current roots, retaining original
constant inputs independently from evaluated/materialized results. This restores
policy evidence without rooting a runtime constant or granting body authority.

The remaining nested-machine, other-machine and Build-selected implementation
places pass in [pilot 41303478559](https://github.com/CathedralOS/Omega/actions/runs/41303478559).
All three sample positives and their independent corpus mirrors execute with
Linux x86_64 native/Terminal exit 0; all three one-type policy twins reject.
Nested invocation receives the complete record explicitly and allocates its
independent backing in the child, so it relies on no runtime capture. Selected
providers carry distinct 17/29 markers independently of the identical record,
so the target-body oracle also checks the selected implementation.

The optimized source is `035d82f9f4c1559d694f5b0238f60c178a4ff0c6`, CLI image
`7bfe79bbaf3c6954d6b87cff5d298ff571e3b5541db2cd9b04e57a72ef96659c`, verified
`opt_level=1`. Preparation took 1096.214 seconds, authentication 1.824 seconds,
corpus checking 33.635 seconds, corpus native/Terminal execution 26.374 seconds,
and samples 52.310 seconds. Six canonical checking records retain the runner's
raw diagnostics, timings and actual default `macos_arm64` check target under
that source stamp; native observations remain Linux x86_64 evidence. The source
and raw JSON reports are retained with the pilot artifacts. This batch changes
no compiler or library mechanism and needs no further build for these records.

The complete nine-place transport row and policy twins now have focused
observations. Broader schema composition, complete platform ABI records,
and the parent acceptance remain open.
These observations do not qualify the full compiler.


## macOS ARM64 execution

The complete nine-place row and all nine policy-mismatch twins pass on native
macOS ARM64 in [pilot41313309277](https://github.com/CathedralOS/Omega/actions/runs/41313309277).
Source `3d5c5150f08151ca111b2e6b31545d1646085611` produced authenticated
opt-level 1 CLI `090ee60d87c91f8e13b23f0bd14c8f323ed4e3946f524ae7833557cfae419bee`
with Rust host `aarch64-apple-darwin`. Each positive runs native and Terminal
execution against its declared exit 0 oracle. Each twin rejects its distinct
receiving policy. The existing initialized backing, values 17/42/9, offsets 0/8/16,
24-byte extent and 8-byte alignment remain unchanged. This is execution on the
matching host, independently of earlier macos_arm64 checking-only records.

Preparation took 1109.644s, producer authentication 1.918s and all 18 sample projects
72.815s. The sample-only producer has no corpus runner or runner profile.
The [exact source](https://github.com/CathedralOS/Omega/tree/evidence/c-layout-macos-20261101-3d5c5150f081)
and emitted summary/sample JSON retain the actual producer and target.
The later prerequisite cleanup and evidence documentation change no Rust,
library, project, workflow or helper execution inputs; they need no new build.

The parent capability's other representation, complete platform ABI, conversion
and Product requirements remain open.
This observation does not qualify the new Darwin SDK records.

## Linux ARM64 execution

The complete nine-place row and all nine sole-type twins pass on native Linux
ARM64 in [pilot 41317826843](https://github.com/CathedralOS/Omega/actions/runs/41317826843).
The same producer observes both C-layout rows: 18 positives execute with native
and Terminal exit 0, and all 18 twins reject their authored policy obligations.
The source programs, four target bindings, values, backing observations and
geometry oracles are unchanged.

[Source `05bfe3d4b250f158f332757d02eb9670f3e0a7e7`](https://github.com/CathedralOS/Omega/tree/05bfe3d4b250f158f332757d02eb9670f3e0a7e7)
produced authenticated opt-level 1 CLI
`2ba88ac44acb292ff35f3bcebd70e7e2d39a236acf8caf04aa71acee019678f6`.
The actual Rust host is `aarch64-unknown-linux-gnu`, the runtime target is
`linux_arm64`, and the GitHub runner is `ubuntu-24.04-arm`. Preparation took
984.501s, authentication 0.789s and the 36 projects 145.549s. The sample-only
producer has no corpus runner or runner profile. Raw summary/sample JSON and an
exportable source bundle preserve that producer identity independently of later
documentation or queue commits. This is matching-host execution, not a cross
compile or another host's checking record.

Broader representation/conversion work, complete
platform ABI records and Product acceptance remain parent work. The native Mac
observation above retains its original producer identity.
