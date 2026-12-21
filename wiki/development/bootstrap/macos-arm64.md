# macOS ARM64 standalone native Gamma route

`bootstrap/gamma/compiler/macos_arm64/native.gamma` emits standalone macOS ARM64 Mach-O executables directly from the shared Gamma compiler (`compiler.gamma` + `frontend.gamma`), with no Alpha VM, host C/Rust compiler, or linker in generated programs.

Each emitted Mach-O image writes a 640-byte header with 11 fixed load commands (`__PAGEZERO`, `__TEXT`/`__text`, `__LINKEDIT`, `LC_DYLD_INFO_ONLY`, `LC_SYMTAB`, `LC_DYSYMTAB`, `LC_LOAD_DYLINKER /usr/lib/dyld`, deterministic zero `LC_UUID`, `LC_BUILD_VERSION` macOS 14.0, `LC_MAIN` with entry offset `0x1000` and an 8 MiB stack, and `LC_LOAD_DYLIB /usr/lib/libSystem.B.dylib`) padded to `0x1000`, followed by an 80-byte startup stub (`n_start`), the emitted ARM64 code, and zero padding to a 16 KiB page boundary. Emitted images carry zero dynamic imports and issue BSD syscalls (`SYS_mmap`, `SYS_read`, `SYS_write`, `SYS_exit`) directly through `svc #0x80`.

Runtime register and memory layout:
- `x19` addresses a zero-initialized register file with 256 64-bit slots on the Mach-O stack (`sub sp, sp, #2048`).
- `x24` holds virtual register 246, the next free byte offset in the value stack. The entry code initializes it before reading input. Push, pop, frame changes and the collector all use this register directly. Slot 246 in the memory table stays unused.
- `x20` holds a 128 GiB private anonymous mapping from `mmap` (`MAP_PRIVATE | MAP_ANON`), exiting 3 on mapping or stdio error and retrying `EINTR` (4).
- Branch and call fields emit uniform 4-byte `BL` instructions (`+-128 MiB` reach); helpers that branch or call spill `x30` onto the 8 MiB Mach-O stack, and user functions pass `x30` in `x27` to `h62` with `x28` flagging tail calls (`h61`) so tail recursion stays O(1) stack and 131,072 recursive frames fit comfortably.
- Both `linux_x86_64/pairs/cumulative.gamma` (`macos`) and `linux_x86_64/pairs/live.gamma` (`macos-live`) work with the backend's generational pair collector.
- `i_limit` caps emitted code at `134,213,552` bytes (`(def i_limit () Int 134213553)`), keeping the 16 KiB-aligned image inside the 128 MiB buffered publication limit and returning exit 254 with no output on overflow.
- Because Apple Silicon requires a valid code signature to `exec` a Mach-O binary, the compiler emits deterministic unsigned `.macho` artifacts (used for byte-exact fixed-point comparison) and realization copies the artifact, sets executable permissions, and applies ad-hoc `codesign -f -s - -i gamma`.

## Wide integer literals

The packed construction input can contain millions of seven-byte words.
Loading each with four moves and a call costs 20 bytes of native code.
For an integer outside the range `-4294967296..4294967295`, the compiler
instead emits a call followed by the eight literal bytes. The helper
loads the value through the link register and advances it past the data
before entering the usual checked push. The assembler counts those eight
bytes in branch distances and the image limit.

Compile [wide_literals.gamma](../../../tests/bootstrap/independent/fixtures/wide_literals.gamma)
with both the Alpha and macOS backends. Input byte zero must yield one
byte `+` and input byte one must yield `*`. The program checks both ends
of the short range, their immediate neighbors and the signed 64-bit limits.

## Value stack boundary

The native push and pop helpers transfer each value and its tag together.
The push checks the new top against the exclusive 128 MiB end before writing.
The [stack fixture](../../../tests/bootstrap/independent/fixtures/stack_boundary.gamma)
uses 98,304 frames to reach the last available slot below the call-depth
limit. With input byte zero it prints `*`. Byte one requires another slot
and must exit 3 with empty output.

The pair constructor keeps both tagged slots on the stack until it has room
for a complete pair. After collection it reloads the nursery position and
copies both updated slots into the new pair. The [collector fixture](../../../tests/bootstrap/independent/fixtures/stack_roots.gamma)
fills the nursery as the two children reach the top of the stack. It forces
a collection and overwrites the nursery before checking each of the four
values in its original position. Both pair policies must print `*` with
empty input.

Local reads and writes copy a value and its tag together between the frame
and the operand stack. The [frame test](../../../tests/bootstrap/independent/fixtures/frame_slots.gamma)
swaps a pair and a scalar between parameter positions for 262,145 tail calls,
then reads the suspended caller's original locals. It prints `*` with empty
input under both pair policies.

Tail calls read the parent frame offset before moving the evaluated arguments
into the current frame. The destination starts below the source, so a forward
copy preserves unread slots even when the ranges overlap. The [tail call
test](../../../tests/bootstrap/independent/fixtures/tail_slots.gamma)
goes from one argument to zero and then to five. It prints `*` after reading
the caller's saved pair.

Arithmetic and comparisons consume two tagged slots and leave one integer
in the lower slot. Addition, subtraction, multiplication, equality and signed
less-than check both tags together. A conditional branch checks its own
operand before testing the value. The [scalar test](../../../tests/bootstrap/independent/fixtures/scalar_slots.gamma)
prints `*` with empty input after checking signed order and wraparound.
Input lengths one through six put a pair in each operation in turn and
must trap with empty output.

The native `first` and `second` helpers check the tag and replace the top
operand with both words of the selected child. The [projection test](../../../tests/bootstrap/independent/fixtures/pair_projection.gamma)
reads a shared pair through both children and prints `*` with empty input.
One and two bytes of input select a scalar equal to the first heap offset.
Each projection must trap before reading through it.

Run these commands from the repository root after the cold construction
test below. Use a fresh temporary directory for the signed program.

```sh
set -eu
work=$(mktemp -d)
build/independent-native-reference/compiler2 < tests/bootstrap/independent/fixtures/stack_boundary.gamma > "$work/bounds"
chmod +x "$work/bounds"
codesign -f -s - -i gamma "$work/bounds"
printf '\000' | "$work/bounds" > "$work/result"
printf '*' | cmp - "$work/result"
status=0
printf '\001' | "$work/bounds" > "$work/overflow" || status=$?
test "$status" = 3
test ! -s "$work/overflow"
```

## Hosted CLI Build planning

The seed-derived Epsilon route replayed the hosted CLI Builds for
`macos_arm64` and resolved `entry_start` in Product unit 40
(`source/application/main.omg`). After supplier replay, the
[plan check](../../../tests/bootstrap/independent/deployment_plan.epsilon)
verified the entry file and name, active dependency checks, the root
optimization position and count, and all 64 selection bits. The host
exited 0 with observation `00 2a 00 00 00` (guest exit 42, empty stdout).
Removing the last packet byte gave guest exit 3 with empty stdout.

This run ends before Product checking, platform effects, optimization
and executable publication. The [construction fixed point](#368-unit-construction-fixed-point)
below uses a different application.

Use compiler revision `9ce84d479cd1d5721145d1f6c722c7f75232ddb2` and the
[compiled route](#replaying-the-compiled-route) below. Prepare the complete
deployment with a separate source revision.

```sh
work=$(mktemp -d)/plan
revision=cffe9d4be6879ad0ab8a0ea636d2a0ffe7e3094c
python3.13 tests/bootstrap/independent/whole_request.py "$work" \
  --deployment-revision "$revision" --plan-target macos_arm64
```

Keep all 939 Product files and 36 Build files from 35 packages with 72
dependency edges. The source and guest packet together exceed 64 MiB.
Compile them in separate steps using the [deployment input profile](../../../tests/bootstrap/independent/WHOLE_REQUEST.md#compile-epsilon-on-the-deployment-input-profile).

1. Rebuild the live-pair Gamma compiler twice from the reconstructed
   `compiler2`. Use ordinary Delta for `compiler.dcreq`. Apply
   [deployment_input_gamma](../../../tests/bootstrap/independent/epsilon/deployment_evaluator.py)
   with `deployment_input_limit()` to that Gamma output before native
   compilation so the Epsilon compiler accepts `whole.epsilon`.
2. Link the Epsilon result and use the packed literal Delta variant
   with its selected support and profile 2. The linked program occupied
   66,222,399 bytes. Apply the same deployment input profile to the
   resulting Gamma before native compilation. Sign a copy of the image.
3. Supply `product.bin` to the signed planner on stdin. On this host,
   the complete invocation took 1,259.58 seconds. This excludes preparing
   the packet and compiling the planner.

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| `product.bin` | 31,864,674 | `dc3a1c72110db3172d5be44b7c1dbdae2e257239742d5589eef484527c7103d1` |
| `whole.epsilon` | 37,874,027 | `5996c62eeb4095cb8fd458c7f7b174b03300b3b797e8641f45f02ab38dd52ee3` |
| Planner Gamma before input profile | 104,507,293 | `0497b66feb2ec0946387704d2f313fc517881d90a1a96aecd5f5d087b038f714` |
| Unsigned planner Mach-O | 105,676,800 | `f602f955192da01ed507b3303f04011d0c867cb750905c19f4b944579a941b07` |

### Hosted Product file sizes

Eight files in the macOS CLI plan individually exceeded 16,384 expressions.
The largest, `lower_indexing.omg`, also exceeded 16,384 path members.
Streaming could parse them all, but it discarded the syntax needed to
check their bodies. The per-file constructor now reserves up to 32,768
rows for each of those two tables.

The measurement used revision `88f05e3356e8576616d4dc38de92390c699e798f`
for the compiler and deployment. Repeat the plan procedure above with
that revision. The packet held 961 Product files, 39 Build files, 38
packages and 79 edges. Its 32,643,667 bytes had SHA-256
`ba7be7e049d949d50f5848cb3a4aa50e071d95f9144f3b4d754dd930c619a120`.

For the diagnostic run, immediately after the final optimization count
assertion in `verify_plan`, call `admit_product_service_files` on the
remaining input, then `compile_process_entry` with that input and the
resolved entry unit. Inspect the outcome and the first `demand_tail`
entries of `construction.demand_queue`. For each selected unit use its
source span from `product.json` relative to the packet's source arena.
Run `parse_set_streaming` separately on each span and sum the expression
and member counts.

The plan retained all ten optimization selections and resolved
`entry_start` in unit 40. Service admission succeeded. The diagnostic
run took 2,964.53 seconds and selected 416 distinct Product files. Their
individual parses totaled 1,172,072 expressions. The old constructor
counted 1,019,527 before discarding the eight oversized files. Their
152,545 expressions account for the entire difference.

| Product file | Expressions | Path members |
| --- | ---: | ---: |
| `index_layouts.omg` | 16,484 | 11,072 |
| `lower_calls.omg` | 18,190 | 12,884 |
| `lower_casts_borrow.omg` | 18,619 | 13,239 |
| `lower_indexing.omg` | 24,709 | 17,244 |
| `lower_leaf_path.omg` | 16,514 | 11,467 |
| `lower_stmts.omg` | 17,329 | 12,316 |
| `check_domains_proofs.omg` | 21,845 | 15,675 |
| `check_places.omg` | 18,855 | 12,757 |

The frozen compiler reported `Incomplete` at source offset 3,807, the
static callback parameter of `with_emit_arenas` in unit 0. This was the
first unsupported declaration on that revision. No hosted executable
was published. The construction result below uses a smaller application.

### Hosted Product directory

The constructor at `9b7473e96f1ab03fda032f2a6cb00d1ebde43acd` replayed
the same frozen `88f05e3356e8` packet after the individual file limits
and the CLI header checks changed. The diagnostic run above took 2,968.83
seconds. It retained the same ten optimization choices, admitted the
service files and counted all 1,172,072 expressions. The first directory
failure moved to byte 19,065,566 at the start of unit 320,
`psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/wasm/codec.omg`.

To check the cutoff, sort the 416 selected unit IDs in source order and
sum their streaming state counts. The first 211 files held 16,309 states.
The next file added 85, bringing the total to 16,394 and exceeding the
old 16,384-state limit by ten. All 416 files together held 10,757
machines, 25,224 states, 6,470 constants and 117,475 parameter rows.
The directory now has 32,768 state slots. Parameters of nested states
reuse space between files. These counts measure declaration capacity.
They do not establish that the Product passes checking.

The directory prototype with packed compiler SHA-256
`03c3ad5a58987df8b3bf298e5c47a1ce87564632af503ee72d2919c9f3ca0d99`
ran the diagnostic above on the same frozen packet in 4,634.28 seconds.
The directory was active after compilation. It installed 10,766 machines
including inline members and all 25,224 states. The 38,734 root parameters
and peak 2,256 nested parameters required 40,990 simultaneous slots.
Service admission succeeded. The first `Incomplete` moved to source byte
438,787, unit 15, byte 9,984 of `source/application/cli/live_runner.omg`.
That is the declaration of `ProjectStorage`, a two-argument application
of `Run`. The diagnostic guest's exit 42 records completion of the probe.
It produced no CLI executable.

To isolate the declaration, use the `ProjectPages` domain and `ProjectStorage`
alias from that file in a two-file caller of the core memory library. Bind
`lr_stm` to a file declaring `public data ProjectWorkspace { value: u8; }`
and include the 91 core files. On this reduced input the constructor at
`f2837d9a3481` passed the alias and reported `Incomplete` at byte 421 of
`memory/run.omg`, the first type parameter of the linear record. Its
storage field requires an `Extent` qualified by `Granted`. A numeric
address by itself cannot establish that grant.

### Hosted package inventory

The CLI added a direct dependency on `source_acquisition_selection`
in [its Product Build](../../../source/application/product.omg).
At `c9aa24563cb7c6f2a8c67d95fe827f69dcbe0f2e` the adapter still
supplied 38 packages and 79 edges. The macOS ARM64 plan stopped with
`Incomplete` at byte 32,511,668, the start of the root `build.omg`.
The reference compiler found exactly one edge missing from the packet,
from `omega` to `source_acquisition_selection`. The refusal location
identifies the Build whose replay failed.

The [bootstrap input table](../../../tests/bootstrap/independent/construct.py)
now supplies the additional package, its independent Build and the edge
from the CLI. The source inventory reader checks nested package ownership
and compares the supplied files against Git. Pinned historical deployments
read their own package tables, so the older packet above remains reproducible.

The updated 39-package, 80-edge packet matched the Product and Build files
at `b760a329f4845e2791d775f6a12066ceb86c2be6`. Its 32,924,414 bytes hashed
to `aaaa8df033022e7000c9315e78c0bc9636da3960bb9070a5f9b48d25e3432be4`.
The directory probe above used packed compiler SHA-256
`310392064d0c023674c4fad93148b757d17adbcb5ced751786c576b5c1fb35c0`.
After 4,775.74 seconds the directory held all 421 requested files,
10,831 machines, 25,291 states and 6,503 constants. The first `Incomplete`
was at source byte 197,659, unit 8, byte 3,657 of
`source/application/cli/command_spec.omg`. The byte is the division
operator in `MAX_BUILD_INPUTS = ARG_CAP / 2`. The
[reduction](../../../tests/fixtures/bootstrap/compiler_cases/unsigned_constant_division/argv.omg)
checks that the capacity evaluates to 256 alongside the original array
fields. This probe ended before CLI emission.

The pipeline directory moves placed native compiler inputs below
independent Build files. At `71afa38bbefbc4dbd61cf3d278ec519082391ce2`,
the ordinary hosted planner selected 13 files missing from the 955-unit
packet. Supplying only those 13 left a `SourceImportInvalid` refusal for
`allocate_ipra_test.omg` while loading the native package Build. Adding
that test input reproduced all 750 reference rows on the frozen tree.
The [hosted import inventory](../../../tests/bootstrap/independent/hosted-imports.sources)
lists these individual files. Nested packages keep their own Build scopes.

### Native image package in the hosted graph

When the native compiler started using the PE unwind encoder, its
[Build](../../../source/subsystems/compiler/psi-to-code/build.omg)
registered `image_pe`. The frozen graph omitted the package. The Epsilon
probe at `edafc666a4d0` reached byte 33,395,188 in the deployment from
`b8cb0da05a5a`, the start of the application Build. The reference planner
reported the missing directory at dependency row 6 of
`compiler_psi_to_code`. Supplying just the package directory in a copy
of the frozen tree reproduced all 763 reference plan rows.

The [capture](../../../tests/bootstrap/independent/construct.py) now
includes the package, its nine Product files and its own
[Build](../../../source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-pe/build.omg).
That Build requests `backend_target` and `wire`. Both have independent
package entries. At `c0e6af55cfb0ceac4a657dee622d30f623a54ea5`, the complete
packet contained 988 Product and 43 Build files, 42 packages and 85 edges.
Its 33,921,955 bytes hashed to
`27896a1262f664b6e74689919f2a1750b23362579bc5ff880efad28e330320fb`.
The Epsilon plan check returned guest exit 42 with empty stdout after
1,287.04 seconds. A one-byte truncation returned guest exit 3.

The [native planner replay](../../../tests/bootstrap/independent/replay_hosted_build/cli/build.omg)
used the Omega source-row reader and planner executable with SHA-256
`2a11d31905c0cd460eb6abe3dcb9ec2c04ab898e2c48ca339620329817ee3d10`.
The reference and frozen trees produced identical bytes for all 765 plan
rows, 18 test-group requests and 104 dependency reach rows.

After the native compiler added `allocate_ipra`, repeat the same procedure
with revision `1b2331915c1217243a72efa140d75cf736286ecb`. The graph held
43 packages, 86 edges, 992 Product files and 44 Build files. Its
34,014,682-byte packet had SHA-256
`0f244e6dafb1d3c646044e62185c0f57d0fa65e4094257a04f67fbfde7d6a1f3`.
The reference and frozen trees agreed on all 768 plan rows, 18 test-group
requests and 105 dependency reach rows. The planner selected 591 Product
units. Compiling and running that Product is a separate check.

[#15913](https://github.com/CathedralOS/Omega/pull/15913) landed the
package on main alongside a direct dependency from the native compiler
to `wire`. At `d0acfcf64546d510ffa89927840636b4fe8fe426`, the graph had
87 edges. The same native comparison matched 774 plan rows, 18 test-group
requests and 106 dependency reach rows. It selected 596 Product units.
The 34,021,288-byte deployment hashed to
`cec15c8fe4fd927d81aa2364ed490d6357eced42b65720c113e93da91866f693`.

## 368-unit construction fixed point

These results describe the [retired application](https://github.com/CathedralOS/Omega/blob/6d865a5b499c24c066eb523bd908cedf7308b8f6/tests/bootstrap/independent/WHOLE_REQUEST.md#verify-the-omega-self-rebuild). Use the tooling at the recorded revisions for this section. The [hosted Build](#hosted-cli-build-planning) is a different input.

The Epsilon bootstrap compiler at `6d8767d89a5bc41483e8785d1e16ba953c207605`
built the Omega construction application from deployment
`c559b1858e1b2963423227df1f1beb922598dc01`. Both Omega generations then
compiled the same complete input on the macOS ARM64 Alpha seed. The second
and third tapes matched byte for byte. These are individual elapsed times.

| Producer | Alpha tape | Bytes | Seconds | SHA-256 |
| --- | --- | ---: | ---: | --- |
| Compiled Epsilon bootstrap compiler | `omega-1` | 350,073 | 775.54 | `915a10046d457bba1b417254b42584714f6375b5b6e84bcbe695b7d492654786` |
| `omega-1` | `omega-2` | 319,074 | 1.86 | `5506d04a5f4427c872d1db8a1c370672e0c4acb0e7916d3d3428f0db08edf6a2` |
| `omega-2` | `omega-3` | 319,074 | 1.97 | `5506d04a5f4427c872d1db8a1c370672e0c4acb0e7916d3d3428f0db08edf6a2` |

The version 2 packet contained 368 Product and three authored Build files
from the construction application, system and core. Its 3,945,642 bytes
hashed to `baaf625c8eb7c0c641ae4dc85b622c8ed60c4e1f718ed3f014f7eb5b647f1939`.
The independent source-row reader and Git blob comparison verified the
paths and contents. The native bootstrap compiler rejected a truncated
packet with guest status 3 and no tape.

Both generations compiled fresh programs that exited 42 and 43. Each
rejected a trailing byte with exit 253 and a boolean result for a byte
entry with exit 249, with no output on either failure. Each passed all 16
authored Build cases against Psi and six provider and process cases against
Psi, the Alpha reference and the host seed. A separate Rust-built native
construction application reached the same 319,074-byte fixed point.

### Rebuilding after the Boolean argument changes

The [compiled route](#replaying-the-compiled-route) also reproduced the
construction compiler after its Boolean argument checks changed. Use
`1b2331915c1217243a72efa140d75cf736286ecb` for both compiler and deployment.
It and the earlier hosted capture are on the test branch of
[#15897](https://github.com/CathedralOS/Omega/pull/15897). Fetch them
with `git fetch origin pull/15897/head` if the squash history omits them.

The 368 Product files and three Build files formed a 3,965,501-byte
packet with SHA-256
`e6ba5e229e2b673f73596f624e6d171affb2a98636a0677262da7851403864ea`.
The live-pair Gamma compiler image hashed to
`65853b3f4962e72e824573db4d7bcd26a51481b5147e79e3d3c71ea8e38aef0b`.
The compiled Epsilon constructor occupied 52,396,032 unsigned bytes
and hashed to
`fe02164e8bb4500060b6f3ee54c4838af38e7585b8bc7695946d0b0998166473`.

| Producer | Alpha tape | Bytes | Seconds | SHA-256 |
| --- | --- | ---: | ---: | --- |
| Compiled Epsilon bootstrap compiler | `omega-1` | 369,093 | 310.53 | `e5254c92fab63949ef3475ee915c06ded329ae9bf63dff80f55593af17c0c2aa` |
| `omega-1` | `omega-2` | 338,682 | 1.94 | `09f5533f11171d4a2bdda96b9cd51214af519e2d73096c3f63f241cc19411383` |
| `omega-2` | `omega-3` | 338,682 | 1.98 | `09f5533f11171d4a2bdda96b9cd51214af519e2d73096c3f63f241cc19411383` |

The first two generations agreed on 209 controls, including 72 programs
that compiled and ran. Both generations from deployment `edafc666a4d0`
also compiled the newer packet to the same 338,682 bytes. These checks
exercise the construction application. The hosted CLI has a different
entry and a larger language surface.

### Replaying the compiled route

Use the compiler revision above and a fresh output path. The host runs
Python 3.13 for framing, uses the repository source packer, and signs
native Mach-O copies with ad hoc `codesign`. The Rust-built comparison
executable and source reader do not produce any compiler in the seed chain.

```sh
revision=c559b1858e1b2963423227df1f1beb922598dc01
work=$(mktemp -d)/construction
python3.13 tests/bootstrap/independent/native/source_test.py --seconds 110
python3.13 tests/bootstrap/independent/whole_request.py "$work" --deployment-revision "$revision"
```

1. Use the reconstructed `build/independent-native-reference/compiler2` to
   compile `gamma_backend_source("macos-live")` from [compiled.py](../../../tests/bootstrap/compiled.py).
   Recompile the same source with its output. The live-pair compiler's
   unsigned image hashes to `9aa9dd1c34a94a49ba780d240fd0ad25bc77f6e78829205b2d2c4e559c4a2237`.
   Use `gamma_program` for each native compilation and signing step.
2. Compile the ordinary Delta compiler from `pack_delta_compiler`. Give
   it `compiler.dcreq` and compile the resulting Gamma into the Epsilon
   compiler. Run that compiler on `whole.epsilon` (7,569,062 bytes, SHA-256
   `df1d8c69a6cf189f5a5257642bd1944ba32005c03eacaf3bcb34bb2b077ab520`).
3. Link the output with [linked_program](../../../tests/bootstrap/independent/epsilon/composition.py).
   For this 37,646,325-byte Delta program use the packed literal variant.
   [select_source](../../../tests/bootstrap/independent/delta/delta_literal_compiler.py)
   takes the ordinary Delta compiler source and `support.bin`. Compile the
   selected compiler and pass it `delta_request` with the linked program,
   selected support and profile 2. Compile the resulting 59,920,111-byte
   Gamma program to `$work/omega.macho` (50,233,344 unsigned bytes, SHA-256
   `cdf6da99b908e6ab3003b6e7b9510c44e45b4031a3d35aca3fda6ffa5794c9ef`).
4. Give the signed executable the original packet and run the comparisons.
   Here `oracle` points to a Rust-built Omega executable for the Psi tests.

```sh
python3.13 tests/bootstrap/independent/whole_rebuild.py "$work/product.bin" \
  "$work/omega" "$work/rebuild" --deployment-revision "$revision"
cmp "$work/rebuild/omega-2.tape" "$work/rebuild/omega-3.tape"
for generation in omega-1 omega-2; do
  python3.13 tests/bootstrap/construction/authored_build_sources.py \
    --omega "$oracle" --binary "$work/rebuild/$generation"
  python3.13 tests/bootstrap/construction/alpha_self_rebuild.py \
    --omega "$oracle" --binary "$work/rebuild/$generation"
done
```

This run verifies the Alpha construction profile. The hosted CLI still
needs its ordinary Build, platform providers and selected optimizations.

## Cold construction and successor observations

Measured on macOS ARM64 (`Darwin` `arm64`, base `f62818a5664`, audited macOS ARM64 Alpha seed `alpha_arm64_macos` `a8a198082d00...`):

| Command | Observed result |
| --- | --- |
| `python3 tests/bootstrap/independent/native/source_test.py` | Cold `compiler0.macho` = `compiler1.macho` = `compiler2.macho` byte-exact (56,028 Gamma bytes `722d68b6d4a2...` -> 65,536 Mach-O bytes `5b72f3a3ef78...`, cold build **9.020s**, peak child RSS 35,472 KiB); 40/40 differential semantic controls, 33/33 source rejections, 131,072 call-depth controls, 4/4 macOS boundary controls (exact/adjacent image capacity + closed stdin/stdout -> exit 3); native Alpha-compiler customer (43,933 Gamma bytes -> 65,536 Mach-O bytes `28d18ee44420...`) emitted the byte-exact 211,137-byte Alpha compiler tape (`d494ba8914be...`), rebuilt identically on `alpha_arm64_macos`, and passed 40/40 + 33/33 controls |
| `python3 tests/bootstrap/independent/native/successor_test.py --reuse-constructed --literals` | Native Delta compiler (152,411 Gamma bytes -> 114,688 Mach-O bytes `4d130b3f9448...` in **0.263s**; 3,082-byte receipt `bbd8d7fa...` in **0.004s**); byte-literals + Epsilon source encoder (7 positive, 10 malformed, 3 role/type refusals); native Epsilon evaluator reconstructed canonical 709,282-byte Gamma receipt (`f32f34b45b3f...`) in **2.116s** -> 507,904 Mach-O bytes (`bef2a847cb1b...`) passing exit, stdin, trap, reject, and malformed-envelope controls (peak child RSS 35,504 KiB) |
| `macos-live` generational pair GC | Fixed point `live1.macho` = `live2.macho` byte-exact (65,536 bytes `12d14b371979...` in 0.40s); 500,000 tail-call + pair-churn program exited 0 with `b"*"` |
| Whole construction deployment (`whole_request.py --deployment-revision f62818a5664`) | 4,596,783-byte `whole.epsilon` -> 30,025,129-byte `omega.delta` -> 80,327,055-byte `omega.gamma` -> **101,482,496-byte** `omega.macho` (`e4bfcaef7e75...`, well below the 128 MiB limit); 1-byte-truncated negative control exited with status 3 (`0003000000`), and exact 2,464,080-byte `product.bin` ran to Product parse status 1 at byte 340,647 (`let \|filesystem\|::ReadDir { cursor } = move directory;`) in 139.893s |
| Whole construction deployment (`whole_request.py --deployment-revision 56f1236acb83`, full un-stubbed 4-Build closure) | 2,749,029-byte `product.bin` (`7f8865e0df51...`) -> 5,066,191-byte `whole.epsilon` (`fd69eadf6ffe...`) -> 32,681,928-byte `omega.delta` (`64a2bb073740...`, 197.7s) -> 88,561,196-byte `omega.gamma` (`61b12877babb...`, 174.1s) -> 112,574,464-byte unsigned / 112,794,608-byte ad-hoc signed `omega.macho` (`074471b3b180...`, 381.2s); 1-byte-truncated negative control returned guest status 3 (`0003000000`), and exact `product.bin` emitted a **284,673-byte** `omega0` Alpha bytecode tape (`32be71acca7367b8aa61f66511d58bcae939c4054f3c308572b58eaeebe20a27`) in **2,934.4s**. Stamped onto `alpha_arm64_macos`, `omega0` passed all 16 `authored_build_sources.py` cases (matching Psi), all 6 `alpha_bootstrap` provider/domain cases (matching Psi, `alpha_ref.py`, and `alpha_arm64_macos`), and bit-for-bit `Gen1 == Gen2 == Gen3` fixed-point self-rebuild of `alpha_compiler.omg` + `build.omg` (**229,529 bytes**, `29bf63687b9631d1d17a6726bb013f901109d789e58f98b38536e40779d9339b`) with repeat identity and fresh positive/negative Omega compilations |
| Full multi-unit self-rebuild (`whole_rebuild.py --deployment-revision 2e7be68b84d7bbcb42fd0db6b4cbc0078fb7dfb4`, all 7 authored construction units + full un-stubbed 4-Build closure) | 2,878,315-byte `product.bin` (`c2cc94dcda2d...`, 279 units, 4 Build files, verified byte-for-byte against Git by `deployment_origins.py`) -> 5,208,867-byte `whole.epsilon` (`c858888c6372...`) -> 32,757,509-byte `module.out` (`2559b214768b...`, ~212s) -> 32,868,403-byte `omega.delta` (`69215cc60232...`) -> 90,902,894-byte `omega.gamma` (`9042df59e3d6...`, ~170s) -> 116,768,768-byte unsigned (`dd6a6e39dede...`) / 116,997,104-byte ad-hoc signed `omega.macho` (`a9ab4e909966...`, ~444s); 1-byte-truncated negative control exited guest status 3 (`0003000000`). `whole_rebuild.py` passed end-to-end (`"verified": true`): `D (omega.macho) -> omega-1.tape` (**401,342 bytes**, `cb2bfb4a6a2b57be9123ed803a1a2dd28bf202626043b83b4a016fab5d51e9ad`, **3,459.61s**) -> stamped `omega-1` (`a18e5c5db72f...`) rebuilt the identical `product.bin` to `omega-2.tape` (**374,265 bytes**, `3248cc76a4c0caceb6a569f7cba9a526d84aa99732fe997d06ce7ae5a02a96f0`, **3.58s**) -> stamped `omega-2` (`2059dd0976d2...`) reproduced `omega-3.tape` byte-for-byte (**374,265 bytes**, `3248cc76a4c0caceb6a569f7cba9a526d84aa99732fe997d06ce7ae5a02a96f0`, **3.07s**). Both `omega-1` and `omega-2` passed all fresh controls (`return-42` -> 42, `return-43` -> 43, trailing byte -> 253 with 0 bytes, wrong return type -> 249 with 0 bytes); `omega-2` additionally passed all 16 `authored_build_sources.py` cases (matching Psi) and all 6 `alpha_self_rebuild.py` cases plus `Gen1 == Gen2 == Gen3` (291,313 B), `FullGen1 == FullGen2 == FullGen3` (374,265 B), and `ProductGen1 == ProductGen2 == ProductGen3` (374,265 B, matching `omega-2.tape` SHA-256 `3248cc76a4c0...` bit-for-bit). Scope limit: this is the accelerated native macOS ARM64 compiled route (with ad-hoc `codesign` and host Python framing) for the Alpha construction application (`source/application/construction/`); offline interpreted cold reconstruction and self-hosting the full hosted CLI (`source/application/build.omg`) remain separate open work |

Note on `RLIMIT_AS` boundary testing: macOS rejects lowering `RLIMIT_AS` to 1 GiB inside `preexec_fn` because a forked Python process already maps more than 1 GiB of virtual address space for the dyld shared cache. `source_test.py` therefore runs the exact/adjacent image-capacity and closed stdin/stdout boundary checks on macOS (4 boundary controls, matching Windows).
