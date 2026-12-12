# Output placement and the generated scalar matrix

The [first comparison](byte_measurements.md) found unresolved placement costs even when the chosen graph reached the minimum. An external input can still occupy the register needed by a result. Reading that input first can avoid a temporary. The legal ordering depends on the particular values and on their original last uses.

## Workloads

Keep application builds and generated cases separate. Never count a generated case as a checked application. Each architecture has its own independent count of complete graph keys. Previously observed gaps stay visible until a cheaper legal schedule or a lower bound resolves them.

Use six independent arithmetic slots drawn from wrapping addition, subtraction, multiplication, bitwise AND, OR and XOR. Feed the result into a fork with shift or product alternatives, rejoin it and reuse an earlier value. Vary which intermediates escape and whether the result is needed in multiple destinations. Count each combination once before structural deduplication. Vary neither register names nor arbitrary literals to inflate the total.

Keep the existing million-graph, coverage, optimality and excess-byte thresholds for each architecture. Check the generated program's demanded results independently. Record the full input count, distinct keys, keys with alternatives, search skips, misses and semantic mismatches. No application-wide result follows from the generated cases alone.

## Qualification method

The selector had two avoidable costs. A subtraction by a small constant could keep a longer two-register sequence when the instruction count, latency and peak pressure tied. On x86-64 the selector now prefers the shorter immediate form for a tie when every other operation keeps its kind. A group of overlapping result moves could also save every input before attempting a single output. The scheduler now orders the reads and defers a conflicting write to a temporary when it cannot proceed. The ordinary compiler does no oracle search.

`DAGBYTES2` extends the [first trace format](byte_measurements.md) by appending a slash and a comma-prefixed list of cutoffs to the proposal. Each external alternative records the index of the first output that may reuse its home. A pure region with no live clobbers with no demanded outputs has an empty plan and graph, encoded as `empty/ empty`. Older records remain readable. Missing information cannot authorize a placement.

The independent solver charges shared computations once, accounts for every demanded output and retains the original sequence as a complete fallback. The relaxed number assumes freely placeable outputs. If neither observed sequence reaches that bound, the verifier looks for a legal order or proves a lower bound on unavoidable copies. For example, if two independent outputs each need a different input that could overlap either destination, at least one read must be saved before the first write. A proof of a mandatory copy only closes the comparison when a legal sequence attains the new bound. Other cases stay unresolved.

The same graph and fallback cost can occur with different lifetimes. Score each visit against its own minimum. Count the key once at the largest excess, using the smaller minimum for tied excesses. If any visit remains unresolved the entire key remains unresolved. Uncaptured visits each count as an additional unresolved key. This makes the coverage estimate conservative.

## Reproduction

Run the exhaustive test on a Linux test VM inside the heavy job wrapper. The test first checks the two targets separately. Setting `OMEGA_DAG_ENFORCE` requires the complete matrix, a million distinct graphs with alternatives per target and the coverage, optimality and excess gates on both unique keys and visits.

```bash
timeout 1800 env OMEGA_DAG_CASES=1492992 OMEGA_DAG_ENFORCE=1 mbx test -p selected-instructions-to-selected-instructions --features dag-bytes --lib aegraph::byte_replay::generated_scalar_matrix -- --nocapture < /dev/null
```

For application replay use the [capture and replay commands](byte_measurements.md) on the non-negative manifests declaring both Linux architectures under `samples/programs/algorithms` and `samples/programs/arithmetic`. Give each build its own directory, allow 230 seconds per sample build and set `OMEGA_DAG_TRACES` to all 66 trace paths separated by the host path separator. Leave the generated-matrix environment variables unset for this run. Compare the published Linux binaries against `omega run --target linux_x86_64` on the same manifests with closed stdin. Use QEMU user mode for Arm64 on an x86-64 host.

## Observed results

The matrix cleared the three percentage gates on both architectures. Every generated graph had at least two alternatives in at least one class. The production optimizer changed every generated region. The independent reference and selected instruction evaluator agreed on all 16 inputs per case, eight fixed and eight seeded, for 23,887,872 input checks per architecture. This exercises a deliberately bounded arithmetic family. It does not estimate the distribution of production workloads.

| Generated scalar regions | x86-64 | Arm64 |
| --- | ---: | ---: |
| Distinct keys | 1,492,992 | 1,492,992 |
| Independently solved | 1,492,992 | 1,492,992 |
| Retained at minimum | 1,492,992 | 1,492,992 |
| Input bytes | 90,699,264 | 65,691,648 |
| Retained and minimum bytes | 71,663,616 | 52,406,784 |
| Excess bytes | 0 | 0 |

All 33 sample manifests completed for both targets, including `dutch_flag`. These smaller counts stand separately from the million-graph gate. Of the 293 and 297 distinct proposal graphs, 31 and 29 respectively exposed more than one choice. A region key also includes the fallback cost. The figures therefore include simple cases.

| Algorithm and arithmetic applications | Linux x86-64 | Linux Arm64 |
| --- | ---: | ---: |
| Visits | 3,419 | 3,409 |
| Distinct region keys | 327 | 324 |
| Solved at minimum | 327 | 324 |
| Uncaptured or unproved | 0 | 0 |
| Minimum bytes across unique keys | 2,771 | 2,592 |
| Input bytes across visits | 20,412 | 22,272 |
| Retained bytes across visits | 17,401 | 19,060 |
| Excess bytes across visits | 0 | 0 |
| Summed traced build time | 156.523 s | 124.874 s |

`recursive_sum` exposed a shared internal literal that prevented a shorter subtraction. Matching all original producers reduced that region from 15 to 13 bytes. In `modular_exponentiation`, reconstructing an already known literal removed a preservation move. The x86-64 region fell from 17 to 16 bytes. The verifier charges the cheaper of preserving the input and constructing the literal when proving the minimum.

The final 66 binaries matched Psi on exit status, stdout and stderr. All eight manifests with stdout fixtures matched the expected text after newline normalization. No sampled region grew. The Windows host produced the traces and ran Psi. Linux x86-64 executed the binaries directly or via QEMU for Arm64. The timings include other host activity and cannot isolate instrumentation overhead. The [earlier paired measurement](byte_measurements.md) covers the preceding revision only.

The sample measurements used `677b2e296aac`. Repeating them with the later placement changes produced identical published images. The final matrix run used `a4501ada9ef1`. The subsequent copy tie check also admits subtraction identities. No generated region can reach this tie check because each includes a scaled arithmetic fork beyond copies, literals and subtraction. The full Omega compiler application exceeded 450 seconds on Linux x86-64 cross-compilation before a complete trace could be collected. The application pair remains unqualified and contributes no graphs to either workload. No standard library sweep, complete bootstrap sweep or six-host qualification is implied.

These are encoded costs for available alternatives under fixed low-register assignments. The results do not establish whole-binary minimality, instruction catalog completeness, lossless fact transport or exhaustive correctness. A zero excess score cannot detect alternatives that never reached the graph.

## Lexer stress test

The seven Windows x86-64 SIMD lexer tests exposed more placement hazards than the arithmetic samples. The first capture solved 331 of 367 region keys. Eight solved keys missed the minimum by 39 bytes in total. Those counts included 29 uncaptured regions, each charged as a distinct key. Capturing empty-demand regions with dead clobbers, using vector registers for packed costs and accounting for overlapping parallel assignments made the next measurement more precise. Forwarding repeated constants from an existing output avoided reloading them. A proved subtraction identity could also use a copy on an otherwise tied schedule.

The earlier replay solved 337 of 340 keys (99.12%). It reached the minimum on 337 of those 337, with 0 excess bytes. Three placements remained unproved over four of 2,645 visits. Repeated inputs and outputs can overlap in those cases. This is a separate Windows workload. It contributes no cases to the generated matrix or the 33 Linux application pairs.

To repeat on Windows, use the instrumented compiler in a fresh build directory and capture stderr. Use the resulting trace as the sole path in `OMEGA_DAG_TRACES` for the same replay test. Set `OMEGA_DAG_EXPLAIN=1` to include the original instruction kinds for unchanged regions.

```bash
timeout 450 target/debug/omega build --compare-tests --group pipeline::00_ingest::00_source-bytes-to-token-stream::SimdLexerTests::run --target windows_x86_64 --build-dir target/lexer-probe source/subsystems/compiler/source-to-psi/build.omg < /dev/null 2>target/lexer.trace
```

The compiler package now resolves its polynomial proof module from its declaring package. The lexer checks SSSE3 before using the hardware shuffle or alignment operation. Its fallback uses a bounded lookup and two complementary zero-filling shifts. Both Linux targets checked all 212 source files in the package. All seven lexer tests matched between native execution and Psi on Windows. A mixed-input and blank-chunk probe also passed in a separate copy with the fallback forced. Neither that probe nor a successful package check qualifies the full compiler application.

For a separate overhead check, alternate the ordinary and instrumented compilers in fresh directories for `bubble_sort`, `longest_run`, `modular_exponentiation`, `recursive_sum`, `popcount` and `xorshift_prng`. All 12 paired SHA-256 hashes matched. Summed x86-64 build time was 10.133 s ordinary and 9.575 s traced. Arm64 took 10.472 s ordinary and 10.492 s traced. These single paired runs under concurrent host load cannot establish a speedup or a precise overhead. The search ran offline.

## Forwarding live input copies

The first destination of an external input keeps the value live. Consumers before that copy can read the original source. Consumers after it can use the destination. Until the copy runs, the scheduler blocks every write that might overwrite the source. When overlapping destinations form a cycle, saving a late destination first leaves more early writes available.

The replay now checks those reads independently. For a cutoff of `k`, only `k` output positions precede it. At most one more mandatory input can be read by the first overlapping write itself. Every additional distinct input forced to an output needs a save. This bound still holds with other computations and duplicate outputs. For a cheaper candidate than the observed result, the replay tries up to 4,096 sets of saved inputs at the proved cost. Failure to construct a witness leaves the placement unproved.

Replaying the earlier lexer trace exposed three missed selections over four visits. The selector had retained 18,169 bytes. A fresh Windows x86-64 capture at `a324520fdf23` had the same 2,645 input records after sorting by architecture, original cost, cutoffs and graph, including multiplicities. All seven native and Psi comparisons agreed.

| Graph | Visits | Earlier bytes per visit | New bytes per visit | Proved minimum per visit |
| --- | ---: | ---: | ---: | ---: |
| Forwarded input and add | 1 | 10 | 7 | 7 |
| Repeated output and subtraction | 2 | 27 | 24 | 24 |
| Shift and OR with two copies | 1 | 33 | 27 | 27 |

The subtraction needs one three-byte save. Treating the relaxed 21-byte plan as feasible would overstate the savings. All 340 keys now reach their certified minimum, 4,267 bytes across distinct keys and 18,154 across visits. The generated matrix at the same revision retained the counts and costs above on both architectures.

Use the Windows command above and replay each trace separately. The permanent test `lexer_placements_need_live_copies_and_one_unavoidable_save` also checks the three graphs without needing the historical capture.

These results apply to the captured alternatives. Eight additional application builds per architecture exposed two x86-64 misses in `samples/programs/systems/wire_protocol`. A two-byte sequence became a three-byte copy. A twelve-byte multiply sequence became a sixteen-byte shifted add and shift. The cycle objective and the encoded byte objective can disagree. These applications are separate from the historical 33 pairs.
