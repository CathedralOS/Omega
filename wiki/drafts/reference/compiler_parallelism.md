# Compiler parallelism: primary-source research for Omega

Research date: 2026-10-28 (America/Los_Angeles).

What matters when studying parallel compilers is how they divide work and
ownership, not their headline thread counts. Measure Omega's existing parallel
pipeline first, then shorten its critical path, balance task sizes, and cap
total CPU and RAM use. Everything below is a hypothesis to test; this note
records no Omega benchmarks or implemented changes.

This focuses on compile latency for building an Omega binary — separate from
runtime speed of the emitted binary and from Rust build speed of the compiler
itself. The projects below were chosen for readable public internals, not ranked
by speed (their languages, optimizations, and benchmarks are not comparable).

## Reference map

| Reference | Useful engineering question | Transfer worth investigating |
| --- | --- | --- |
| rustc | How do queries share immutable results and coordinate with an outer build? | Precisely keyed reuse and a process-wide concurrency budget. |
| Go compiler | How does a function queue avoid a long tail and unsafe metadata mutation? | Expensive tasks first, sealed shared inputs, reusable worker scratch. |
| Zig | How do independent files and bodies overlap without unbounded queued IR? | File-local representations, bounded producer/consumer queues. |
| LLVM ThinLTO | How can whole-program knowledge coexist with parallel body optimization? | Small global summaries followed by independent realization jobs. |
| MLIR | What ownership restrictions make parallel passes safe and cache-friendly? | Explicit isolated units, local pass pipelines, controlled result publication. |
| Cranelift/Wasmtime | Where does interprocedural optimization conflict with per-function concurrency? | Separate immutable callee bodies from per-function transformations. |
| mold, an adjacent linker | How do parallel resolution and final output remain reproducible? | Canonical results, disjoint output regions, measured thread saturation. |

## Findings from the owning sources

### rustc: pure query results and coordinated parallelism

Rust's query system requires immutable keys and results and deterministic
providers, memoizing results in the query context to reuse work without hiding
dependencies. Its cycle detection is for illegal cycles, not intentional
dataflow fixed points.
[Query evaluation model](https://rustc-dev-guide.rust-lang.org/queries/query-evaluation-model-in-detail.html).

The current online rustc CLI docs list `--jobs` plus separate frontend, backend,
and linker limits, jobserver support, and a `sync` mode that keeps locking
overhead on one thread for controlled A/B tests (online docs only; Omega's
pinned toolchain may differ).
[rustc CLI reference](https://doc.rust-lang.org/rustc/command-line-arguments.html#-j--jobs---jobs-frontend---jobs-backend---jobs-linker-limit-parallelism).

rustc shares concurrency with an outer build via a GNU Make jobserver
(`MAKEFLAGS` / `CARGO_MAKEFLAGS`), avoiding a full-sized thread pool per
compiler process.
[Jobserver integration](https://doc.rust-lang.org/rustc/jobserver.html).

Note: the dev guide's parallel-rustc chapter warns it is largely outdated as of
November 2024, so treat its `-Z threads` notes as historical.
[Parallel-compilation caveat](https://rustc-dev-guide.rust-lang.org/parallel-rustc.html).

### Go: prepare shared metadata, schedule large functions early

At `430d19f07a57ee5ed4e3b1a04b0ab54dd5a24487`, `prepareFunc` computes symbols
and parameter sizes before spawning parallel work. `compileFunctions` sorts
functions by node count and pops the largest first to avoid stragglers (race
builds randomize order instead). Workers compile functions and drop finished IR,
with size computation disabled during parallel execution because it is not
thread-safe.
[Go function preparation and queue](https://github.com/golang/go/blob/430d19f07a57ee5ed4e3b1a04b0ab54dd5a24487/src/cmd/compile/internal/gc/compile.go).

In the same revision, the `go` build driver uses a token pool to prevent
`GOMAXPROCS` compiler processes from each spinning up `GOMAXPROCS` backend
threads, guaranteeing each compile a minimum while sharing spare slots.
[Go build/compiler concurrency allocation](https://github.com/golang/go/blob/430d19f07a57ee5ed4e3b1a04b0ab54dd5a24487/src/cmd/go/internal/work/gc.go#L220-L292).

**Omega hypothesis:** if traces show a long straggler machine or group, schedule
large ready units first while publishing results in original roster order. Check
whether the size proxy predicts real work, and never let scheduling order affect
diagnostics, symbols, or proofs.

### Zig: independent representations and bounded in-flight work

Matthew Lugg's July 2026 write-up describes parallel per-file parse/AstGen,
explicit semantic dependencies, and independent function codegen, warning that
queued AIR grows fast if codegen falls behind (the linker stays serial, and the
article's timings are Zig-specific).
[Inside Zig's incremental compilation](https://mlugg.co.uk/posts/incremental-compilation-internals/).

At Codeberg commit `fe6ee5d4b32d70e5ea14e74a66213910f8f8aea9` (the active repo,
not the archived GitHub mirror), `Zcu.CodegenTaskPool` caps both function count
and in-flight AIR bytes using observed AIR-to-MIR expansion — a count cap alone
misses memory spikes. Parallel semantic analysis is still noted as future work.
[Zcu source at the inspected revision](https://codeberg.org/ziglang/zig/src/commit/fe6ee5d4b32d70e5ea14e74a66213910f8f8aea9/src/Zcu.zig).

**Omega hypothesis:** if Omega overlaps checking, lowering, and native codegen,
cap queued bytes between stages and preserve cancellation and error propagation;
unbounded queues can trigger paging and hurt throughput.

### LLVM ThinLTO: global summaries, parallel transformation

ThinLTO emits compact module summaries, merges them for whole-program decisions,
then imports and optimizes in parallel backends — keeping global analysis away
from full mutable IR. Its docs expose backend job caps and warn defaults can
oversubscribe some machines (check the installed linker's own help, as the doc
page mixes old and new defaults).
[ThinLTO design and concurrency controls](https://clang.llvm.org/docs/ThinLTO.html).

**Omega hypothesis:** freeze a compact catalog of selected bodies, layouts,
ABIs, and effects, then parallelize body lowering only where every input is
explicit (never drop requirements just to make jobs look independent). This
borrows the pattern only — not LLVM or a new IR.

### MLIR: ownership creates the parallelization boundary

MLIR forbids operation passes from reading sibling ops, mutating outside their
anchor, or relying on execution order or shared mutable state; anchors must be
`IsolatedFromAbove`. Running consecutive passes locally per function improves
cache locality and cuts scheduling overhead compared to repeated whole-module
sweeps.
[MLIR pass restrictions and scheduling](https://mlir.llvm.org/docs/PassManagement/#operation-pass).

**Omega hypothesis:** audit each pass by listing its shared immutable reads,
owned writes, and merge step. Fuse adjacent body-local passes only when they
share the same dependency barrier — never reorder global admission, proof,
ownership, or realization steps for cache locality.

### Cranelift/Wasmtime: per-function compilation has interprocedural costs

Cranelift trades peak runtime optimization for fast compilation (a design
reference, not automatically Omega's tradeoff).
[Cranelift project goals](https://cranelift.dev/).

Wasmtime compiles functions in parallel on Cranelift, and its inliner article
notes the catch: inlining needs callee bodies, requiring locking or extra
read-only copies. Cranelift runs the transform while an embedder callback picks
what to inline and supplies the body (dated November 2025; current defaults may
differ).
[Wasmtime/Cranelift inliner design](https://bytecodealliance.org/articles/inliner).

**Omega hypothesis:** freeze selected-body data before starting workers so
parallel body jobs never re-derive or mutate each other's selection, layout,
effect, or calling-plan inputs.

### mold: output determinism and the cost of excessive threads

mold is a Unix/Linux linker. Its August 2026 paper separates parsing from
resolution, parallelizes loops across stages, writes disjoint output slices, and
keeps outputs deterministic via order-independent ops or canonical sorting. On
Firefox, going from 32 to 64 threads left wall time flat while doubling CPU time
from 21.1 to 38.2 seconds due to cache/DRAM contention — proving why thread
saturation must be measured rather than assumed.
[mold paper, sections 3–4 and 7.3](https://arxiv.org/html/2608.23228v1).

**Omega hypothesis:** assign deterministic IDs and final ordering separately from
worker finish order. Let workers fill disjoint output regions only once layout
and relocations allow partitioning; globally coupled branch relaxation does not
become parallel just by swapping in a parallel loop.

## What “maximum parallelism” should mean here

Pick the worker count that minimizes end-to-end compile latency within the
target RAM/CPU budget — or, for a build queue, optimize throughput and tail
latency separately. High CPU utilization by itself is not the goal.

As a rough diagnostic model (not a speedup promise): with total work `W`,
critical-path span `D`, and `P` workers, wall time is at least `max(W/P, D)`; a
serial fraction `s` caps speedup at `speedup(P) <= 1 / (s + (1-s)/P)`; and
moving `B` unavoidable bytes across sustained bandwidth `b` takes at least
`B/b`. Real builds also pay scheduling, locking, allocation, cache misses, and
I/O, all of which can shift with the design, so always profile.

Check four bottlenecks separately:

1. **Dependency span:** one slow group, serial source discovery, global merges,
   or final layout leaves workers idle; extra threads won't help without a valid
   new split.
2. **Task granularity:** tiny jobs waste time scheduling and allocating; huge
   jobs create stragglers. File count, byte count, and machine count are
   different cost proxies — don't treat them as interchangeable.
3. **Shared ownership:** workers contending on lazy indexes, allocators, or
   arenas burn extra CPU. Freeze immutable tables up front and give workers
   reusable scratch memory.
4. **Resource multiplication:** multiple compiler processes each spawning thread
   pools and big stacks can blow past CPU and RAM limits. Track reserved stack
   address space, committed memory, and RSS separately — stack size is not RSS.

## Priorities suggested by the references

Measure the current scaling curve first, then run one controlled experiment:

| Measured limit | Candidate | Evidence needed to retain it |
| --- | --- | --- |
| One long final task | Go-style largest-ready-task-first scheduling. | Lower wall time, roster-ordered publication, identical outputs. |
| Repeated builds or lock contention | Freeze one immutable table; reuse worker scratch. | Complete dependency keys, less CPU/contention, bounded RAM. |
| Serial body-local backend work | ThinLTO/MLIR-style frozen shared inputs and owned outputs. | Explicit layout/effect/callback deps, deterministic merge, engine agreement. |
| Repeated-edit cost | Precisely keyed reuse (rustc/Zig style). | No-op, body-edit, and dependency-edit builds match clean builds. |

Pin revision, compiler digest/profile, source, target, flags, cache state, and
oracle. Interleave A/B runs without discarding valid slow runs. Require a
passing exit code and expected artifact before recording timings, then verify
runtime results, negative tests, canonical evidence, and byte equality where
outputs are deterministic (investigating any hash diff).

## Search and reading log

Date for all batches: 2026-10-28 (America/Los_Angeles).

| Exact search queries or direct inspection | Read beyond snippets | Outcome |
| --- | --- | --- |
| `site.rustc-dev-guide.rust-lang.org parallel compiler threads jobserver` | Query-model page; parallel-rustc warning; current rustc CLI and jobserver pages. | Use query purity and resource coordination; note outdated dev-guide sections. |
| `site.go.dev compile concurrent backend gc compileFunctions` | Pinned `gc/compile.go` and `go/internal/work/gc.go` via GitHub connector. | Task balance, prep boundary, token allocation. |
| `site.ziglang.org multi threaded compiler incremental compilation`; `site.ziglang.org "multi-threaded" compiler`; `site.ziglang.org "parallel" "semantic analysis"`; `site.mlugg.co.uk zig incremental compilation multithread`; `site.codeberg.org/ziglang/zig "Compilation.zig" "Thread"` | Lugg's full post; 2026 devlog; Codeberg `Compilation.zig`/`Zcu.zig` task-pool code. | Bounded in-flight IR and incremental deps; excluded archived GitHub master. |
| `site.llvm.org docs ThinLTO parallel backend threads` | ThinLTO intro, concurrency controls, incremental section. | Compact summaries then parallel transforms; verify version-specific flags. |
| `site.mlir.llvm.org PassManagement multithreading isolated thread` | Operation-pass rules, isolation, local pipelines. | Ownership and locality patterns. |
| `site.bytecodealliance.org cranelift compilation parallel functions` | Cranelift goals; Wasmtime/Cranelift inliner article. | Per-function boundary and inlining tradeoff. |
| `site.github.com/rui314/mold parallel linking thread` | arXiv v1 paper: design, determinism, scaling, limits. | Disjoint emission and thread-saturation counterexample. |

Access notes: Codeberg's browser page could not be fetched directly and the
GitHub connector does not cover Codeberg, so pinned raw files came via
PowerShell HTTP requests to Codeberg's public API. Excluded Reddit, third-party
wikis, mirrors, and uncited benchmarks. Made no Jai/Odin recommendations due to
insufficient primary-source evidence, and ran no external compiler benchmarks.
