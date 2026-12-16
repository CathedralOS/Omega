# Static data and memory analysis

Developers can inspect what a checked program stores and which operations may repeat before deciding what to measure. The analyzer consumes Psi on request. It has no role in deciding whether to accept, optimize or execute the program.

## Usage

```sh
omega source analyze build.omg
omega source analyze build.omg --summary --wire findings.omanalysis
omega source analyze build.omg --finding 1
omega source analyze build.omg --padding --min-padding 8 --min-padding-percent 10
omega source analyze build.omg --sparse-access --allocations --details
omega source analyze --artifact program.psi --target linux_x86_64
```

The default view prints up to three examples per rule. Use the same inputs and options for a numbered finding. Numbers are one-based positions in this report. They can change when the program, target, thresholds or selected rules change. No global score compares byte savings with repeated execution. The first semantic ID represents equivalent findings. The tool groups identical layouts of one declaration and identical loop evidence at the same unambiguous source location. Without a unique source path, loop findings can still share a representative if their machines have the same body but different initial jumps. It keeps distinct geometry, locations, visit bounds and lifetimes separate.

| Rule and selection | Defaults | Order within the group |
| --- | --- | --- |
| [layout.padding](layout/layout.md) with `--padding` | `--min-padding 16` bytes saved and `--min-padding-percent 20` | Largest attainable byte reduction first |
| [access.sparse_fields](access/access.md) with `--sparse-access` | `--min-element-size 64` bytes and `--max-access-percent 25` | Largest difference between element and projected storage first |
| [allocation.in_loop](allocation/allocation.md) with `--allocations` | `--min-allocation 0` includes unknown requests | Location, then semantic subject |

Individual selections combine. Omit them or pass `--all` for all three. Thresholds alone do not change selection. Percentages are whole numbers from 0 through 100 and compared without rounding. These are screening thresholds, not performance guarantees. Project build files need no new settings. Keep project-specific flags in the command invoking the tool.

An established observation describes the checked representation. An opportunity describes an attainable local change whose value depends on use. A heuristic requires investigation even to establish its relevance. Each detailed finding labels its observation and advice separately.

Source input follows [ordinary planning and publication](origins.md). A successful analysis does not establish native admissibility. For example, the target may reject a layout-dependent constant during native admission. A saved artifact uses its existing semantic identities, skips planning and has no source locations. `--max-psi-input-bytes` bounds the artifact read. Select the intended hosted layout with `--target` (default host). Changing this option for a saved module cannot select different source branches. Use source input to recheck target-dependent declarations.

The [binary report](wire/wire.md) is created at a new path. Narrowing the text view leaves the full selected result in that file. Findings alone never produce a failure status. A failed source check, invalid report selection or unsuccessful output write does. See [validation](validation.md) for measurements and gaps, including [stage costs](validation.md#where-the-time-goes).

## Diagnosing a slow report

Run `omega source analyze build.omg --timings --details --wire result.omanalysis`
with a fresh output path. Progress goes to standard error. A matching
`analysis end` line gives wall time in nanoseconds. A start without an end
after a timeout identifies the active stage. A failed command can also
leave an unmatched start, so check the exit status and diagnostics.

| Stage | Included work |
| --- | --- |
| `build_plan` | Inspection workspace, Build evaluation, target selection and preparation of the Product stage |
| `publication` | Source checking, publication, portable admission and return from the inspection workspace |
| `artifact_read`, `artifact_decode` | Saved input and ordinary artifact admission in place of planning and publication |
| `inspect_psi` | Shared queries, rules and report assembly over the borrowed module |
| `release_input` | Dropping the inspected program and source correspondence |
| `wire_encode`, `wire_write` | Encoding and saving the complete report, only with `--wire` |
| `render` | Printing the requested text view |

The `analysis part` rows break down **only** `inspect_psi`. Adding them to
the outer times would double-count work. Layout runs once when requested.
Control flow runs once per machine and both loop rules use the resulting
regions. The padding rule runs once. Sparse access runs once per cyclic
region. Allocation includes one call to build the claim index plus one
call per region. Report assembly includes sorting, grouping, counts and
source line counting. Disabled rules are absent. A selected rule with
zero calls did no work. Dispatch, timing overhead and cleanup can leave
a difference between the parts and the enclosing measurement.

Each rule reports the largest simultaneous capacity in bytes of its
tracked working vectors. Padding tracks the constraint walk and field
order search, including the subset table. Sparse access tracks the access
list, transfers and induction search. Allocation tracks the direct claim
index. A zero does not rule out temporary allocations. Shared layouts,
graph internals, library temporaries, stack, evidence, source data and
allocator overhead are outside these counters. Never sum the peaks to
estimate process memory. Measure process peak RSS separately.

The total spans analysis command work after target profile resolution through
rendering. It excludes process startup, final timing output and shutdown.
The report schema, stdout and rule selection are independent of timing.
The timers measure a single traversal. Clock reads and writing the trace
can perturb short operations.

## Isolation and extension

The application owns argument parsing, product selection, text and file output. The optional `analysis` module in the existing `omega-source` tooling crate has no dependency on the source driver, optimizer, interpreter or build planner. It accepts a borrowed checked module, an optional origin provider (`&()` for a saved module), a target and a configuration. Only this command constructs the analysis context. Geometry is shared between the two storage rules. The two loop rules share the existing Psi control graph analysis once per machine. Allocation-only runs skip layout, and padding-only runs skip cycle analysis. There is no runtime registration or plugin discovery.

To add a rule, extend `Rule`, `Evidence` and the configuration in [model.rs](model.rs). Add a query over declared inputs to [analysis.rs](analysis.rs), its own ordering, presentation and positive and negative fixtures. Change the wire version when changing the byte contract. Cover both source and saved modules where the evidence exists in Psi.

## Capability matrix

| Question | Evidence in published Psi | Limits and additional context | Interface needed |
| --- | --- | --- | --- |
| Structure padding | Structural type and field IDs, storage descriptions and ordered fields | A target layout is needed. Compatibility with external data formats cannot be inferred from byte offsets. | Query the native target's existing geometry resolver. |
| Sparse field access | Storage uses, element views, runtime indices, projections, scalar block arguments and control edges | Calls, implicit aliasing and whole values obscure coverage. No dynamic path weights. | Reuse Psi storage visitors and control graph. |
| Repeated allocations | Cyclic regions, activation claims, bounds, invocation identities and contracts | Opaque allocators and actual heap effects are unknown. Activation storage has different lifetime rules. | Resolve direct calls and inspect operations in the same cyclic regions. |
| Large copies | Copy/move operations, place types, access modes and formal bindings | Physical traffic depends on home reuse, ABI and later copy elimination. | Start with logical volume, then correlate with native plans. |
| Redundant computation | SSA values, primitives, block parameters, dominance and contracts | A matching expression can trap or depend on changed storage. | Restrict value numbering to pure total operations with identical inputs. |
| Pointer traversal | Reference and view types, projected places, loan and restoration records | Physical locality, cache misses and runtime alias frequencies are absent. | Count dependent projections only, with separate measurements for locality. |

All six questions have a standalone Psi starting point. A checked source invocation additionally supplies transient declaration and operation origins. The tool owns its report schema, thresholds and scratch. It queries target layouts from outside the portable compiler and never writes analysis data into Psi. See the [fact-rediscovery audit inventory](../fact_rediscovery.md) for the complete map of locally derived facts across `analysis` and `complexity` and why each remains outside published Psi and the TCB. In particular a control cycle is a cyclic strongly connected component. Nested loops may share a component, and static membership implies neither a trip count nor unconditional execution.

## Next investigations

Keep candidate costs separate. For field groups, gather co-access sets first. Partitioning requires explicit weights for frequency, copying and separate storage, which static field counts cannot supply. For storage reuse, first establish escape, mutually feasible control paths, release points, alignment and capacity. Interval overlap alone cannot establish legal reuse of a loaned or escaping value. An external profiler could join observations on program and semantic identities without changing the compilation contract.
