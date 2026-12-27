# Measure scalar register allocation on a VM

This kernel times the Omega Stage 03 allocator on a 32-instruction diamond.
Two 15-add paths end with copies to the same join register. The input is
fixed across builds. An untimed pass checks the two paths, the return home,
and the absence of spills before the clock starts. The timed region includes
allocation, frame planning, status checks and a rolling checksum. It excludes
input construction, process startup, final verification and output.

## Build a matched pair

Use one isolated worker per revision on each VM. Use the same installed
Omega release, library, target and build settings in both workers. The
baseline is the first parent of the merged CFG change. Copy this directory's
build.omg and main.omg into that revision at the same relative path. Leave
the baseline compiler sources untouched. The parent of PR 16957 answers a
different question and should be a separate comparison.

Run under the VM heavy-job lock from each worker root. The example uses
Linux and GNU timeout. Use the native target and host timeout equivalent
on each VM. On Windows use the published .exe path.

```sh
timeout 300 omega build --target linux_x86_64 tools/bench/runtime/scalar_allocation/build.omg </dev/null
timeout 10 tools/bench/runtime/scalar_allocation/build/bench_runtime_scalar_allocation 0 1 </dev/null
```

The arguments are iteration count and allocation ABI. Zero runs verification
only and prints `verified` without reading the clock. Accept a pair only if
both builds verify on that host and ABI.

| Host | Native target | ABI |
| --- | --- | ---: |
| Linux x86-64 | linux_x86_64 | 1 |
| Windows x86-64 | windows_x86_64 | 2 |
| macOS x86-64 | macos_x86_64 | 1 |
| macOS ARM64 | macos_arm64 | 4 |
| Linux ARM64 | linux_arm64 | 3 |

## Measure on the same machine

With the two published binary paths in BASE and CHANGE, use one core and
one process at a time. Warm up each binary once. Retain ten four-run blocks
alternating the order ABBA and BAAB. Example ABBA block for SysV AMD64:

```sh
timeout 90 "$BASE" 10000 1 </dev/null
timeout 90 "$CHANGE" 10000 1 </dev/null
timeout 90 "$CHANGE" 10000 1 </dev/null
timeout 90 "$BASE" 10000 1 </dev/null
```

Save stdout, exit status, both Git revisions, compiler version, host CPU,
OS, ABI and run order. Reject failed blocks. A checksum covers physical
placement and may change between revisions. It must be stable across runs
of one binary. Divide elapsed nanoseconds by iterations. Within each block,
divide the mean candidate cost by the mean baseline cost. Report the median
ratio and interquartile range separately for each host. Keep all raw samples.

This measures one component of compilation. A claim about application
runtime also needs separate matched runs of the executables produced by the
two compilers, with equal outputs on representative workloads.
