# Standalone-language construction experiment

This route builds standalone Linux x86-64 compiler executables directly from Gamma
source. Generated binaries execute native x86-64 instructions and Linux syscalls
directly—no Alpha interpreter, seed container, bytecode loop, or host compiler
runs inside them. The first target built this way is the
[shared Gamma compiler](../../../bootstrap/gamma/compiler/) itself, compiled into
a native executable that emits the standard Alpha compiler tape.

`../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma` supplies the native assembler for the shared Gamma lowering. The
compiler source concatenates these files in order:

1. `../../../bootstrap/gamma/compiler/compiler.gamma` handles declaration validation, scoped expression
   lowering, tagged values, call frames, runtime checks, and label resolution.
2. `../../../bootstrap/gamma/compiler/frontend.gamma` implements the Gamma grammar and parser.
3. `../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma` emits ELF64 headers, startup code, and x86-64 instructions.
4. The selected [pair storage policy](../../../bootstrap/gamma/compiler/linux_x86_64/pairs/) controls collection and exhaustion. The default charges cumulative allocation. The live-storage profile bounds the pairs retained during evacuation. [Construct either profile](../../../tests/bootstrap/linux_x86_64/README.md#pair-storage)

No source text is rewritten or special-cased. The same frontend and lowering
drive both the Alpha and native backends. Each named operation appends its
target bytes, and labels mark code positions. The compiler validates every
function and branch before writing output. [Gamma semantics](../../../bootstrap/gamma/LANGUAGE.md)
and the compiler's accepted subset govern both backends.

## Delta syntax for the emitted Omega compiler

The Epsilon compiler emitted a complete 18,365,364-byte Delta program with
its storage runtime and entry (SHA-256
`f662e1a8007b819bd02fc1571d6314e49c1fac9785247ed58e278a16ca46dcab`),
containing 7,774 top-level forms, 468,044 lists, and 1,172,126 atoms.
The parser's allocation model charges 384,199,320 bytes for balanced parsing;
a diagnostic build measured 529,276,120 bytes total, including 145,076,800
bytes for grammar.
[Syntax representation and charges](../../../bootstrap/delta/compiler/implementation/checking/syntax/README.md)

The ConstructionBytesV1 Delta compiler now reserves 1 GiB for syntax and
completed grammar, resolution, type checking, and lowering on this program.
Under the older 16,777,212-byte Gamma output cap, emission preflight returned
code 12 and requested 26,398,215 bytes.
[Emission preflight](../../../bootstrap/delta/compiler/implementation/pipeline.gamma)

The frozen 4,107,257-byte Omega signature-checking program
(`3a726430d1e02a312dba9a8d68ec54331a474f1dab671c5e6ad3bc394ebebbc6`) needs
90,118,000 bytes to parse and 31,712,800 bytes for grammar. The older
114,294,752-byte syntax budget ran out during grammar at byte 3,132,226. With
the construction budget, the compiler emitted 5,819,889 bytes of Gamma (SHA-256
`5bfd4417a851ca411730364a88935511494847cd8a80392e110ec895273a1e11`). The
rebuilt Gamma interpreter ran that output and produced `002a000000010200`
(including guest exit 42), matching both direct Delta execution and the Epsilon
evaluator.
[Signature customer](../../../tests/bootstrap/independent/epsilon/values/signature_main.epsilon)

To test the last valid parser frame and the next frame in each profile,
build and run [`delta_syntax`](../../../tests/bootstrap/independent/delta/delta_syntax/cli/build.omg) (`omega build --build-dir build/delta-syntax tests/bootstrap/independent/delta/delta_syntax/cli/build.omg && ./build/delta-syntax/omega-program DELTA_EXECUTABLE PACKED_SUPPORT`).

## Construction and acceptance

On Linux x86-64, build the native Gamma compiler in a fresh output directory:

```sh
tests/bootstrap/linux_x86_64/bootstrap . /tmp/omega-gamma-native
```

The native run reads the Beta compiler, Gamma evaluator, shared Gamma lowering
and frontend, native backend and selected pair policy. [Linux construction guide](../../../tests/bootstrap/linux_x86_64/README.md)

## Host checks

The native test suite rebuilds the compiler, verifies self-rebuild identity,
and compiles the Alpha-targeting compiler with it:

```sh
omega build --build-dir build/source-test tests/bootstrap/independent/native/source_test/build.omg
./build/source-test/omega-program
```

The cold build starts from the audited Alpha seed and trusted Beta tape from
`interpreted.md`. It rebuilds Beta from source byte for byte, builds the Gamma
evaluator from Beta source byte for byte, and runs the native compiler source
on that evaluator to produce `compiler0.elf`. Two native self-rebuilds produce
byte-identical `compiler1.elf` and `compiler2.elf` without the evaluator or
Alpha.

The native compiler then compiles the Alpha-targeting Gamma compiler source
into a native ELF binary. That binary emits the Alpha compiler tape from source,
and stamping and running that tape reproduces the same tape byte for byte. Both
backends run all 32 semantic tests and 15 source-rejection tests (wrapping
arithmetic, signed division, scalar/pair separation, mixed-arity tail calls,
full validation, sealed input, and atomic output). Five extra native tests check
exact and off-by-one image size limits plus `mmap`, read, and write errors.
Running out of output space exits 254 with no file written, distinct from a
source error. A compiler fixed point is an intermediate milestone, not final
Omega acceptance.

Passing `--accelerated` runs the Python Gamma compiler as a development
comparator; the default command uses the Beta-built Gamma evaluator.

Outputs, requests, and `report.json` go to ignored
`build/independent-native-reference/` (or `-accelerated`). `--seconds N` sets a
process timeout (timeouts fail the test). Rejected source must exit 249 with
empty output. The harness saves output binaries only after a full successful
build.

## Runtime and audit boundary

Each ELF has a single read/execute `LOAD` segment and no dynamic linker or
shared libraries. Startup clears 256 word slots on the stack and reserves a
128 GiB private anonymous region via `mmap(MAP_NORESERVE)`. `r14` holds the
register slots and `r15` holds the memory base. Instructions load slots into
scratch registers, compute directly, and write results back. Native calls use
the process stack; tail calls jump directly. Decimal emission constants carry
their little-endian hex bytes in comments for review.

The shared compiler's disjoint frame, sealed-input, buffered-output, immutable
pair, and call-depth guards stay in force. Pair handles keep an unforgeable tag,
and the backend only receives memory ops through checked lowering. The 128 MiB
output cap includes the 128-byte ELF header and 88-byte startup code; the Alpha
backend keeps its 16 MiB seed-hole limit.

The Linux runtime reuses the first 8 MiB of its pair arena as a nursery. At
allocation, both operands remain on the tagged value stack. When the nursery
fills, the runtime scans the stack, copies reachable young pairs into the
promoted area, and scans their children using forwarding pointers to preserve
sharing. Because older pairs are immutable, they never point into newer batches.

When the promoted area grows by at least 64 MiB and doubles its live size since
the last full collection, the runtime runs a full copying collection: it copies
live pairs into the upper half of the arena and copies them back to the base.
In the default profile, once the promoted area passes the midpoint, the remaining space holds nursery
survivors. The lifetime allocation limit counts each full nursery once. The
seed-construction test keeps a shared tree live while discarding repeated
290,000-pair lists and checks the last allowed allocation against the next
refusal.

On the 25,733,081-byte Gamma source for the Epsilon-written Omega compiler at
`bcf71f0bbfc`, peak RSS for native code generation dropped from 4,660,772 to
1,690,456 KiB. Running the resulting compiler on an Omega package missing its
process provider dropped from 354,848 to 27,232 KiB, returning the same nine
bytes reporting the missing provider at source byte 904.
[Allocation code](../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma) ·
[Seed-construction tests](../../../tests/bootstrap/linux_seed_construction/build.omg)

Storage limits and program traps keep their distinct exit codes. `mmap`, read,
or write syscall errors exit 3. OS signals still terminate normally (for
example, a broken pipe triggers `SIGPIPE` instead of exiting 3). Physical RAM
and stack space remain host requirements because `MAP_NORESERVE` does not
guarantee physical pages. With the 131,072 call-depth limit, native return
addresses take at most 1,048,592 bytes plus the 2,048-byte register file and an
8-byte I/O scratch slot. Source bounds guard Gamma memory accesses; this
experiment does not claim a machine-checked implementation proof.

Each generated call site uses a five-byte native call for a Gamma primitive,
push, or pop. Frame-slot access passes the byte offset in register 11 to a
shared load or store helper. Tail calls pass their argument count to a shared
copy loop that preserves order. Shared helpers keep the same tag and bounds
checks. Because a primitive may call a stack helper or buffered writer, at most
two helper return addresses sit below a Gamma call. The call-depth test runs the
last allowed frame and verifies rejection on the next frame for both backends.
[Shared operations](../../../bootstrap/gamma/compiler/compiler.gamma) ·
[Native helpers](../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma)

The shared Gamma compiler indexes declarations in the same balanced tree used
for assembler labels, ordering keys by identifier length then exact bytes and
rejecting duplicates on insertion. It still checks and emits bodies in source
order, including unused functions and forward calls. The 26,398,215-byte
constructor source has 7,597 functions and 103,173 calls; the old linear scan
needed 733,309,253 name comparisons and allocated a list tail on every miss,
burning over 23 GB on Linux. Tree lookup avoids those allocations.
[Gamma source](../../../bootstrap/gamma/compiler/compiler.gamma)

The native assembler emits direct x86-64 branches and calls. For `i_jz`,
`test rax,rax` sets flags and `0f 84` jumps on zero with a four-byte signed
displacement from the end of the instruction, computed by subtracting the
target's distance from code end from the bytes remaining after the field. Zero
targets the next instruction; positive and negative values jump forward or
backward. Every offset inside a 128 MiB image fits in signed 32-bit range.
Calls and unconditional jumps use the same formula.
[Native assembler](../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma)

## Delivery continuation

No route is selected yet. The remaining work is to use native Gamma to build
the bootstrap compiler, compile the shared Omega product compiler outside this
directory, and reproduce its self-rebuild. Sizes, runtime/memory costs, and
failures must stay tied to exact source bundles. Intermediate self-hosting and
small tests do not finish this goal. New features must serve that compiler;
second parsers, prebuilt compiler binaries, and proof evidence systems are
out of scope.

## Construction evidence

Before the assembler refactor, a Linux x86-64 cold run built these artifacts.
Both native rebuilds matched byte for byte, the native Alpha compiler matched
its Alpha self-rebuild, and the Python-assisted route produced the same native
binary.

| Subject | Bytes | SHA-256 |
| --- | ---: | --- |
| Native compiler source closure | 40,173 | `c174cc8862efbfaf6279d77e0624f51b4f60b6a557a55a2c5b05a05b73e30f07` |
| Native compiler ELF | 1,635,203 | `15831075c8059252e707957e3880b66a42b3e1df240a30803bbe348333690961` |
| Alpha compiler source closure | 33,605 | `8cc6f6ce3d29ff38a7f94c48857ac6036f0fe09110a442087ebbbb98d48cee86` |
| Native Alpha compiler ELF | 1,453,814 | `c157f919ea2cc0b53f2826e817262ff8217233be77f114d5910facb108867a06` |
| Alpha compiler tape | 458,402 | `25b8c1875dd866f885654c5344a16153f3a434eff9555196657f5f0249ef1af1` |

All 32 semantic tests, 15 rejection tests, and five native capacity and syscall
error tests passed on each backend. Cold construction took 155.649 seconds with
a peak child RSS (`getrusage`) of 48,384 KiB (single largest child, not combined
memory or the 128 GiB virtual reservation). These are shared-host test runs, not
benchmarks or correctness proofs, and they do not build or self-host the Omega
compiler.

## Native successor customers

The next test builds the Delta compiler and Epsilon evaluator natively, and
optionally runs the bootstrap Omega compiler on its fixture:

```sh
omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg
build/successor-cli/omega-program --omega

# Explicitly reuse the retained source-constructed native compiler after
# checking its source and ELF identities against the construction report.
build/successor-cli/omega-program --reuse-constructed --omega
```

By default this repeats the cold build. `--reuse-constructed` verifies that the
saved reference compiler matches its source and ELF hashes instead of invoking
another compiler, and verifies the saved Gamma evaluator against a freshly
stamped image of the Alpha seed and Gamma tape. The test compiles Delta to
native ELF, compares its Bytes-transformer output with the Gamma evaluator, and
runs the native output on empty, ASCII, and all-byte inputs. Native Delta then
rebuilds the pinned Epsilon Gamma output, and native Gamma compiles it to ELF
and runs all Console exit, stdin, trap, refusal, and malformed-envelope tests.
Both routes share these inputs; the compiled VM route stamps Alpha tapes by
default.

This is a steppingstone: Epsilon still runs via the existing evaluator and its
[implementation profile](../../../bootstrap/epsilon/interpreter/README.md), and
the bootstrap compiler still runs inside that evaluator. These results do not
prove a compiled bootstrap compiler, full Epsilon support, or an Omega
self-rebuild.

A run reusing the source-built native compiler passed all stages and the Omega
fixture with these hashes:

| Subject | Bytes | SHA-256 |
| --- | ---: | --- |
| Delta compiler Gamma source | 147,840 | `fbcb9e17b7ce0c75849136086bc5a4b6df4264054be72b5aae6d70325f9d0929` |
| Delta compiler native ELF | 3,873,465 | `e465c0c4015ad9b3474689f18f3ad6b1324e3bc89c688dff378e73f9e353a6bb` |
| Bound Epsilon Gamma receipt | 729,060 | `bec9011e5216557a59ba701ac2a4112774e5f48240c729b95ffc8297f704c368` |
| Epsilon evaluator native ELF | 26,119,826 | `b1cc4441a52ec91feae60d958ada4c400122ce070a2ec66bdd8982c16bbfe2e0` |
| Exact Epsilon/Omega request | 734,042 | `326a8730e5aacf0880e638adaf16ecadbc5ae367c1318316d0885e001bba9e02` |
| Emitted Omega Alpha program | 50 | `7f22a6c26b9c2876da3ccba9c62fe1cc071cde61fb31399b0d35fb1fa7ca9cae` |

The Epsilon ELF exceeds Alpha's 16 MiB hole and relies on the native backend's
larger limit. The request packs the 714,400-byte bootstrap compiler
(`30e6ea13e8ccab73633af4887dfb3d5ef00d1c25a114f01496aa2290cd6c9511`) and the
OCREQ entry, producing a 55-byte result whose emitted program exited 42 with
empty output. That Omega step took 41.196 seconds; peak child RSS across the
run was 663,552 KiB (shared-host test run, not a benchmark).

Inputs, artifacts, and stage checkpoints go to ignored
`build/independent-successors/`. Each run writes a fresh preflight checkpoint
with its PID and start time, logs each completed stage, and marks the run passed
only when every requested check finishes. A leftover `running` checkpoint means
the run did not finish. `--seconds` bounds native Gamma compilation and the
optional Omega run; smaller checks keep 60-second timeouts.

The next compiler's source encoder now emits Delta byte literals instead of
packed numeric text templates. Build `tests/bootstrap/independent/native/successor_test/cli/build.omg` with `omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg` and run its tests with `build/successor-cli/omega-program --literals`
(optionally with `--omega`). The encoder reads existing semantic name/input
records and is used by the scalar lowering below. Its generated Delta function
compiles to native code and runs using only shared semantic types—no Epsilon
parser or dispatcher.

The updated Delta bundle is 151,525 bytes
(`de94946dd946c90c3311dba52aa4622a3c80a18866d5483531de1312cc62e0c6`). Its native
ELF is 3,984,546 bytes
(`fce5a6eb20973f6801309579b336b111e38d22d1cedb388b2fa35b4f86671a39`), and the
source-built Alpha tape is 1,219,139 bytes
(`6fde052af5b348f3b83f29635aaaedbd6959343352da3a3af1442000a102b1d0`), matching
the independent development compiler. An all-escape 1,024-byte literal and its
malformed twin matched byte for byte on the Gamma evaluator and Alpha Delta,
and the valid output ran on Alpha. Seven valid literals, ten malformed literals,
three role/type rejections, and all encoder tests passed, while the canonical
Epsilon output, native Epsilon binary, and Omega fixture stayed byte-identical.
These runs do not settle the auditability debt or whole-compiler arena-containment
requirements.

The [shared native correspondence record](compiled-alpha.md#native-epsilon-correspondence-for-the-same-storage-customer)
also covers the frozen SourceUnit storage suite on this same native Epsilon
evaluator: all 13 runnable tapes and 36 rejections matched the Alpha VM run.
That page records exact hashes, reused-binary details, allocation samples, and
timing limits; it is evaluator test coverage, not compiled-Epsilon or Omega
self-rebuild proof.

## Linux constructor for the full hosted CLI source inventory

The Linux seed toolchain published a 201,102,717-byte x86-64 constructor
for the ordinary CLI's complete pre-Build inventory. The capture at
`f1d28572a87dd935ff4bec9f2a8cb816bea8d5de` contains 643 candidate Product
units and 13 Build units for 12 packages. Its 20,566,032-byte deployment has
SHA-256 `a2c4cab491b30110e4c269a93b82f49b976d940e0cd9d9ebd774f1277a906c7c`.
The ordered package roots hash to
`c94d09fb52789dde8bdfeb76e3c874660c6bf11cf54437edfa3de120d81b9151`.

The constructor and its compiler library come from merged revision
`64f2adf2a19bf46602cd5cd2db906bf129451fa9`. The 2,666,470-byte Epsilon
library hashes to `16bfd51f0fd40580e6d3e4e970e98ea6eeaf21e138380647ac980ef7c246e736`.
Embedding the approved packet and roots produces 24,829,806 bytes of
Epsilon source, SHA-256 `82a22384afc51a982ffc28588b294560cf332fced7150b22f0a06586816b4b9c`.
The stock 8 MiB source adapter returned 253 on these bytes. The 64 MiB
deployment adapter compiled them.

| Publication stage | Input bytes | Output bytes | Output SHA-256 | CPU seconds | Wall seconds | Peak RSS, bytes |
| --- | ---: | ---: | --- | ---: | ---: | ---: |
| Epsilon source → Delta module | 24,829,806 | 62,220,477 | `6dd07f1fdbaca61c50af388d3fab879d774a44e627f5d7902710fa6c753938b1` | 289.40 | 572.36 | 17,586,995,200 |
| Framed Delta → Gamma | 62,336,143 | 129,548,518 | `2831e4ad4711dc15ec27f1b14cd6a5a112b93d5eaddd86d9bd5f711b94f143dd` | 278.69 | 849.77 | 8,808,693,760 |
| Deployment Gamma → Linux ELF | 129,548,519 | 201,102,717 | `403f5c099513d26fd953d1a30ef8cb856558f3f0c457afe690d903ec0b5d8abf` | 505.87 | 841.05 | 15,414,140,928 |

All three compilers exited zero. Timings cover each publication subprocess
on a shared Linux host. Linking the module produced 62,331,626 bytes of
Delta (`cd6caaf060450e01fd67a886502774265881a350cd6d0e316fea6e42b32b6f78`).
Framing it with profile 2 and the word decoder gave SHA-256
`f2e464eedbc58e786301da82088afa8e93dddc3f1d5aba06aa3062f23edb3d49`.
Selecting the 64 MiB guest-input allowance added one byte to the emitted
Gamma, producing SHA-256 `e771201e29b988f20e67912d07ed441f83577ee61c4b8f087d338e3405fdec65`.

### Replay the 643-unit publication

Run from the repository root at `64f2adf2a19b`, with both Git revisions
available locally. Set `work` to an absolute writable directory with fresh
output paths. The offline live-pair route supplies the source-built Linux
Gamma and Delta compilers. [Linux seed construction](../../../tests/bootstrap/linux_x86_64/README.md#pair-storage)

```sh
tools=tests/bootstrap/independent
omega build --build-dir "$work/bin/whole" "$tools/whole_request/cli/build.omg"
omega build --build-dir "$work/bin/deploy" "$tools/epsilon/deployment_compiler/cli/build.omg"
omega build --build-dir "$work/bin/delta-lit" "$tools/delta/delta_literal_compiler/cli/build.omg"
omega build --build-dir "$work/bin/linux-img" "$tools/native/linux_image_compiler/build.omg"
tests/bootstrap/linux_x86_64/bootstrap --live-pairs --delta . "$work/compiled"
"$work/bin/whole/omega-program" "$work/raw" \
  --deployment-revision f1d28572a87dd935ff4bec9f2a8cb816bea8d5de
"$work/bin/deploy/omega-program" "$work/compiled" "$work/epsilon" \
  --source "$work/raw/whole.epsilon"
"$work/bin/whole/omega-program" "$work/raw" --frame-result "$work/epsilon/module.out"
"$work/bin/delta-lit/omega-program" "$work/compiled" "$work/packed" \
  --request "$work/raw/omega.dcreq"
"$work/bin/linux-img/omega-program" "$work/compiled" "$work/image"
ln -s gamma-image-compiler "$work/image/gamma-compiler"
"$work/bin/deploy/omega-program" "$work/image" "$work/native" \
  --application "$work/packed/product.gamma"
```

The measured live-pair Gamma hashes to
`4791e75194d39340b85bb235e97ac2db4e5864241a2522f9ca2df017ebe9a08b`
and its stock Delta to `7a4e92d53f1c3bbfa61bf4089d7bf480dd16a8dbd291c9564aeb30ec1b3aab24`.
The three publisher executables, in table order, have SHA-256
`7f5ac833a08ba62349ae3c6f884746faeaed12efdb428845734c4582b0068f28`,
`acb2169df3bc6cd54f5f282157b759a01950d9bd15c31e6d759695b0f741ee0e`
and `c0d6a6b0ba7bc64a126c4306e1b031777a3741debbf4ef336f6d2baa9f7ae1e9`.

The resulting `native/deployed` is the Epsilon constructor. Running
`"$work/native/deployed" < "$work/raw/product.bin" > "$work/constructed.out"`
supplies the actual guest request and begins its independent Build and
Product checks. A first Omega compiler generation requires a successful
guest observation containing an executable Alpha tape. The 425-file
planner-selected comparison, the 357-unit construction fixed point and the
ordinary hosted CLI's optimized self-build have their own inputs and checks.
[Construction generations and hosted replay](../../../tests/bootstrap/independent/WHOLE_REQUEST.md)

## Checked Epsilon compilation

`omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg && build/successor-cli/omega-program --compile-epsilon --literals --omega` builds a Delta-written
Epsilon compiler using the source-built native tools, then compiles and runs
the unchanged production `source-to-tokens/byte_classes.epsilon` with its
`OmegaNumericBase` declaration. The generated binary contains direct functions
and lifted states, with no Epsilon parser, checker, expression tree, or AST
dispatcher. By default it runs a cold build; `--reuse-constructed` verifies and
reuses the saved predecessors.

The compiler runs the full Epsilon body checker first, including its
[legacy arm-return rules](../../../bootstrap/epsilon/interpreter/README.md),
then lowers every machine and state body (including unreachable ones). Pure
mode handles scalar and payload-free enum parameters, literals, checked scalar
ops, free calls, scalar returns, and scalar or exhaustive enum transitions,
using the checker's saved parameter and call records. Storage reads/writes,
receiver access, Console ops, payload sums, enum returns, enum wildcards,
arrays, views, and statements return `unsupported`. Invalid source returns
`rejected` with the reason and offset; internal contradictions return
`internal`. Success returns `compiled`, a newline, and a complete Delta module;
error responses emit no module. This is an experimental module compiler, not a
complete Epsilon or bootstrap compiler.

Pure functions take direct `Int` parameters and return a scalar, resultless,
trap, or internal outcome. Literals and parameter reads lower directly; trapping
ops preserve outcome propagation and short-circuit order. Shared Epsilon I32
helpers handle overflow, division, remainder, shifts, and bitwise ops (Delta
primitive failure is not an Epsilon trap). The storage runtime wraps these
scalar results when stored expressions call shared arithmetic leaves. Omega's
64-bit `Wrapping` operations are outside this I32 subset. Compiler cases
`EvaluateBoth`, `ShortOnTrue`, and `ShortOnFalse` express eager and
short-circuit evaluation.

Extracting shared binary operators and scalar outcomes kept the 617,354-byte
Epsilon source and its canonical Gamma and native evaluator outputs unchanged.
The [test source packer](../../../tests/bootstrap/independent/epsilon/composition_cli/build.omg)
concatenates whole files from the Epsilon manifest in order. The Epsilon-to-Delta
compiler includes the source view, representations, lexer, parser, checker, and
(for literals) the byte decoder in `execution/views/strings.delta`. The
reference evaluator adds the execution functions and entry; compiled programs
link the runtime files for their calling convention, and Delta checks every
assembled program.

The PR2737 scalar milestone first compiled four lexical machines. An early
prototype threaded generic values and stores through every scalar node (123,827
Delta bytes, 5,308,895 native bytes, 68,837-byte runtime). Direct scalar
lowering cut the generated functions to 11,105 bytes, the native ELF to 882,941
bytes, and the shared runtime to 5,429 bytes (size measurements only, not speed
benchmarks). Outputs stay under `build/independent-successors/compiled-epsilon/`.

The lexical test checks all 256 byte values against the Epsilon evaluator and
expected bytes. Twenty scalar tests check call/state arguments, I32 overflow,
division/remainder traps, shift bounds, logical guards and short-circuiting,
scalar transition fallthrough, comparisons, and bitwise ops. Invalid-name and
unsupported twins verify error output; empty input and byte 255 distinguish EOF.
These tests do not close native auditability debt or the remaining path to
storage/Console code, the full bootstrap compiler, and Omega self-rebuilds.

| PR2737 scalar artifact (historical) | Bytes | SHA-256 |
| --- | ---: | --- |
| Epsilon-to-Delta compiler source closure | 658,613 | `97631db8c1962aca6331e08e03cf18d0c5b3013f86e9795ada2d876f67b50c7e` |
| Compiler native ELF | 28,287,105 | `69cbea7eda03e57ec362e282daabcc1c542614d0f636d273e95944eee4fbea6a` |
| Target scalar runtime | 5,429 | `89f0634a158f6c7ae4ad3acc58347713ce385f38010335dc4f019b69f4d2db6a` |
| Generated lexical functions | 11,105 | `feb75abbca7ec4ad5d97a676f2e065edfab3c9f5e7bdcc03d5d10ade71b7a5ea` |
| Lexical native ELF | 882,941 | `d54ea84617373d07691ea6d8bf166e78d10ace940a39c3c1fce9c679ca43aac7` |

Validation included a full cold run (native/Alpha compiler checks and the Omega
fixture), followed by reused-predecessor runs for final file-separator and
control changes. The last focused run took 45.526 seconds with 716,928 KiB peak
child RSS; cold native compiler construction took 149.653 seconds and rebuilt
byte-identically twice (functional runs, not speed comparisons).

The next test adds all five production lexical machines (2,520 bytes) and the
100-byte `OmegaNumericBase` enum. It checks raw ASCII scalars: binary `48..49`,
octal `48..55`, decimal `48..57`, and hex adding `65..70` and `97..102`. The
source-Psi helper matches on `0..255`, though its `u32 in Trapping` domain
differs from Epsilon's `i32`. Test adapters keep their own output formats.

The compiler emits named Delta enums and direct matches. Callee parameter types
drive argument lowering across machine parameters, lifted states, and free
calls. Generated names keep source names plus offsets (such as
`ep_local_1407_base` and `ep_state_1655_binary`), and nominal declarations are
emitted before functions even when declared later in Epsilon. Composition joins
whole source files without host AST extraction.

All 256 bytes across four bases and 1,024 forwarded cases match across native,
Alpha, Epsilon evaluator, and expected bytes; empty input and byte 255 verify
EOF. Two negative cases fail with `TypeMismatch` (different enums with the same
case name, and enum equality under Epsilon's scalar-only rule). Three valid
sources return `unsupported` (payloads, enum returns, and enum wildcards) with
no partial output; exhaustive matches avoid duplicating continuations. This
test uses no storage or default initialization.

| Complete lexical customer artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Compiler source closure | 680,001 | `17b893307f4c98282e6364d50ce60cc0d4d1d58d9bd1b0b817d14a375e5805cc` |
| Compiler native ELF | 29,524,318 | `a6fa540c1f2253fc5076b35c791b62aa0bf5dbeddf4b68036ac2e1b8efe68d61` |
| Generated lexical functions/types | 22,431 | `61501a41c1d1fe445e1526a64749260dbb1ad0e587cc68c5d2d8f0f5bb452ceb` |
| Native ELF | 1,288,464 | `728acc958bfc6f2b17c23f238aab3957741dbec7927213ffe8806a72f5b3171c` |
| Alpha tape | 403,669 | `e92be2d814063d4e84e8f3a79f7c73f823f31a445eff80dec6027eefcccbf3f4` |
| Complete observation | 3,072 | `ff892de42bfed3f900a8adc303fa93a1f2cf91f6033986638e49ea36bc9d1597` |

The 5,429-byte arithmetic runtime stayed unchanged, and outputs remain in
`build/independent-successors/compiled-epsilon/`. The next step is receiver and
storage operations used by the bootstrap compiler; this module does not finish
Epsilon or Omega self-rebuilds.

That run used `--reuse-constructed --literals --compile-epsilon --omega` after
verifying saved cold predecessor hashes, passing all source-bundle, identity,
literal, scalar, nominal, canonical Epsilon, and Omega smoke checks in 166.949
seconds with 748,544 KiB peak child RSS. Earlier cold results stay tied to their
own sources.

Receiver methods and views now compile to direct Delta functions over the
Epsilon storage primitives. The full 23,678-byte production
`request_and_utf8.epsilon` (ten request framing, structure, and UTF-8 machines)
compiles to a standalone native binary whose six request and Unicode outputs
match the Epsilon evaluator byte for byte.

Parameters and locals get live storage homes, and lifted states keep machine
parameter homes plus the backing array roots of transferred views. Assignments
evaluate the destination before the value; call arguments preserve snapshots and
evaluation order. Record and array copies, indexing, slices, lengths,
short-circuiting, and the three Console byte/exit ops share the reference
runtime's leaf functions. Generated binaries include no parser or AST
dispatcher, though the runtime still includes syntax types needed for shared
metadata.

Each statement lowers to a named tail continuation carrying live homes and
effects, preventing code duplication and deep expression nesting within the
seed's expression-depth limit. A 300,000-transfer native stress test keeps a
local array live through a view and exits 42 with expected output in 14.968
seconds (1,058,456 KiB peak RSS). This verifies tail control, not bounded heap
use—the shared persistent store still allocates.

| Receiver construction artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Compiler source closure | 760,507 | `926a0d2f36860e0dcf13eb31943747e03cd0cb36d23560bd2a47978c8b96d42f` |
| Compiler native ELF | 35,684,546 | `328b1377ba2bb47c29fcd13e4465d0d46678cc34d95b2538a76b77dd777c1506` |
| Request/UTF8 test program source | 61,490 | `f3337980f94a8e0043de63d137ac4920983df537477c18540027562833067eb3` |
| Request/UTF8 native ELF | 61,440,709 | `db153206dad893ac51a2137a4bef9ee8620e4f2f0ea6de1b7ad426b2b4419c2a` |

The full run repeats all scalar and nominal checks (including the Alpha lexical
tape), then compares six production-module and three storage cases against the
evaluator—testing parameter mutation, argument snapshots, sibling fields,
record/array copies, live views, and preserved output on bounds traps and EOF.
Results live in `build/independent-storage-blocks/` alongside earlier failure
logs showing the duplication and depth bugs fixed by continuations. Final source
cleanup reproduced the same compiler and target binaries.

This run reuses verified cold Gamma, Delta, and Epsilon binaries; extracting
shared leaf functions kept the 617,354-byte evaluator source and binary
unchanged and added nothing to the seed. Valid code outside supported calling
conventions still returns `unsupported` with no partial output. On the full
808,585-byte bootstrap compiler source, compilation now reaches the lexer's
nominal diagnostic parameter at byte 64,677 (up from the first slice parameter
at byte 38,291). Stored nominal values and Console text output remain to do.

### Passing values into receiver methods and states

The compiled Epsilon lexer can now pass its diagnostic code into a method and
preserve it across two state transfers. A receiver method or state snapshots
each argument in source order, then allocates parameter homes—handling records,
arrays, sums, and views (views keep their original backing array). At this
checkpoint a free function taking a Delta enum could receive a checked nullary
constructor directly.

On the 825,064-byte bootstrap compiler and entry at `b95769558667` (SHA-256
`48f1b654605d1828c37af6e4472f2135367ecad1fc2435f2ef4919d862ab855f`), the native
compiler advanced from the diagnostic parameter of `OmegaLexScan::reject` (byte
64,899) to byte 66,755, where `set_keyword` passes a constructed
`OmegaTokenKind::Keyword` to `emit`.

`omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg && build/successor-cli/omega-program --reuse-constructed --compile-epsilon`
tests this using verified native predecessors: passing a record as the first
argument, mutating it in a later argument, and verifying the original value
after a state transfer, plus running the lexer methods with valid and invalid
diagnostic spans (the wrong-owner twin passes a token kind as a diagnostic code).

### Constructing a lexer token kind

The native Epsilon compiler now constructs `OmegaTokenKind::Keyword` inside a
receiver call. Runtime sums store their resolved case span and payload; before
reading a payload, a transition checks that the case belongs to the expected
enum, removing the separate owner record from every stored sum.

The lexer test runs production `set_keyword` and `emit`, returns the stored
token kind, and checks the start and end offsets of `Keyword`. Passing another
enum's `As` case produces the same type error in both the compiler and
evaluator. Receivers can also return array snapshots after freeing parameter
homes. Payload constructors in compiled receivers still report their source
offset as unsupported.

At this checkpoint the 825,064-byte compiler at `b95769558667` reached byte
67,414 and the 834,350-byte compiler at `720b1a10712f` reached byte 67,681—both
stopping at the `"as"` string literal passed to `span_equals`. The packed
evaluator shrank from 617,419 to 616,982 bytes.

### Compiling the keyword classifier’s string literals

The native Epsilon compiler now compiles the full `OmegaLexScan::classify_keyword`
method, passing immutable string views to `span_equals`. Ordinary quoted strings
and shared escapes emit directly as Delta strings; Epsilon hex escapes decode
through the evaluator's decoder into a balanced tree of `bytes_single` and
`bytes_concat` calls.

The compiled lexer produces `As` and `Copy` for those keywords, classifies
`aside` as an identifier, tests empty and sliced views plus a bounds trap, and
a separate compiled program writes all 256 byte values from a hex-escaped
literal matching the evaluator byte for byte.

On the frozen 825,064-byte source at `b95769558667`, compilation advanced from
byte 67,414 to 85,007, where `OmegaLexScan::consume_digits` passes
`self.numeric_base` to the free function `omega_digit_in_base`. The compiler's
Delta source grew from 760,383 to 762,106 bytes and the storage runtime grew by
393 bytes; the harness links the runtime and driver with the emitted module
before compiling through Delta and Gamma.

### Calling the numeric lexer with a stored enum

Modules with a nonempty receiver machine now share one calling convention: each
machine takes immutable arguments, allocates mutable homes, and threads the
current store and output; receiver methods also take the receiver's place, while
free machines do not. Pure modules keep direct scalar functions and named Delta
enums (including the Alpha-tape lexical test).

A stored nominal transition evaluates its subject once. Explicit nullary cases
must match both endpoints of a declared member; a sparse zero with no children
picks the first member when the owner matches. Compiled type descriptors keep
use-site coordinates and the declaration's name span (even after array copies),
and check that no payload is attached. These checks run before any wildcard so
invalid runtime values report an internal error.

Production `consume_digits` and `scan_number` now run with their calls to
`omega_digit_in_base`. The scanner test checks all four bases, exponents,
missing exponents, hex integers, argument-order mutation, and copied arrays
passed to free machines, matching the evaluator. A same-named case from another
enum fails type checking, and direct interface tests pass malformed cases, wrong
owners, and children on sparse values.

Two prototypes ran on the 44,706-byte scanner and driver at `7c9569ea1d7`, both
passing the scanner and all twelve interface checks. The typed adapter kept
named Delta enums across free calls; the shared convention compiled free
machines with the same store/output convention as methods.

| Prototype | Compiler Delta source | Generated scanner module | Native scanner with test driver |
| --- | ---: | ---: | ---: |
| Typed adapter | 766,900 bytes | 216,890 bytes | 13,121,786 bytes |
| Shared storage calling convention | 762,566 bytes | 274,206 bytes | 17,512,547 bytes |

For the 54,840-byte numeric scanner, native and Alpha Gamma compilers both
emitted the same 11,912,696-byte Alpha tape (SHA-256
`3848a7ed048f4f8a96e03b760526b95f4706872b527715dde94b925c5124527b`, leaving
4,864,516 bytes free in the seed). The tape and the 38,193,583-byte native ELF
agreed on all 13 inputs, including malformed values; the Epsilon evaluator and
independent model also exited 42.

At `1830ef8ec8e`, the 55,030-byte fixture builds a 38,264,464-byte native ELF
that passes the scanner and all 13 direct value checks.

The landed compiler adds checked wildcards and receiver-free signatures for free
machines (763,595 Delta bytes, 93,995-byte storage runtime, 5,429-byte pure
runtime). On the frozen 825,064-byte compiler at `b95769558667`, it advances
from byte 85,007 past the last lexer machine at byte 108,029 to an injected
unsupported constructor at byte 108,141 without modifying the lexer.
[Scanner fixture](../../../tests/bootstrap/independent/epsilon/lexing/lexer_digits_main.epsilon)

### Public Omega lexer observations

The compiled-Epsilon gate runs `OmegaLexScan::scan_at` and
`OmegaLexScan::validate_lexical` from production `source-to-tokens/scan.epsilon`,
along with the production character classes, UTF-8 validator, and lexical types.
Across 23 inputs (including bad UTF-8 after a valid token, nested comments,
invalid escapes, and an out-of-range cursor), it reports token/diagnostic kinds,
byte spans, decoded lengths, and whole-source validation. Both the evaluator and
compiled Linux x86-64 binary returned the same 465 bytes, including Epsilon exit
42 (SHA-256 `7d7a561d217ec1ce599a203fb8290b907c2582883c98dc71541c5bd0633f31aa`).

`scan_string` has a smaller closure: one Gamma output builds both a Linux
x86-64 ELF and an Alpha tape, and both match the evaluator on all 17 cases (175
bytes). Passing a diagnostic enum to the token classifier fails at the same call
offset in both frontends before code emission.
[Cases and exact output layout](../../../tests/bootstrap/independent/epsilon/lexer_scan_test/)

That run reused source-built native Gamma and Delta binaries (recompiling Delta
and the evaluator matched byte for byte) and rebuilt the 610,797-byte Epsilon
compiler. Its 795,622-byte Gamma output builds a 28,071,326-byte native ELF and
an 8,947,202-byte Alpha tape. Both compiler hosts emitted identical Delta for
the 16,466-byte string scanner and failed at byte 14,793 on the wrong-owner
test. Compiling the full public lexer on the Alpha-hosted Epsilon compiler hit
its 600-second wall-clock timeout under host load. The string scanner's
727,812-byte Gamma output built a 26,900,281-byte native ELF and an 8,391,472-byte
Alpha tape.

The 58,733-byte public lexer produced a 2,827,892-byte Gamma file and a
103,247,790-byte native ELF. Alpha's older backend exited 249 with empty output
because its calculated layout was 32,158,739 bytes—exceeding the seed's
16,777,212-byte limit (the same diagnostic measured the string tape at its exact
length). A later Alpha backend fits both in the seed, and the gate now requires
both tapes to run and match native outputs.
[Public lexer on Alpha](compiled-alpha.md#run-the-public-omega-lexer-on-alpha)

Run `omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg && build/successor-cli/omega-program --compile-epsilon`
from the repository root on Linux x86-64 (pass `--reuse-constructed` to reuse
the verified Gamma binary). Outputs, inputs, images, tapes, and `result.json`
go to `build/independent-successors/compiled-epsilon/`.

### Shared Epsilon continuations and the stock Alpha seed

The compiled public lexer runs all 23 cases on the unmodified Alpha seed,
returning the same 465 bytes (including exit 42) across Linux x86-64, Alpha, and
the Epsilon evaluator—checking tokens, whole-source validation, and error
offsets.

The Epsilon compiler emits only the success arm per value, scalar, or statement
continuation and forwards all non-success outcomes through shared Delta helpers
that preserve exit codes, traps, stdout prefixes, and internal coordinates.
Measured on the same lexer source, input, and stock Delta and Gamma compilers:

| Public lexer artifact | Earlier lowering | Shared continuations |
| --- | ---: | ---: |
| Epsilon compiler observation with storage marker | 1,951,373 bytes | 1,104,979 bytes |
| Delta program including runtime and entry | 2,045,415 bytes | 1,201,002 bytes |
| Gamma program | 2,827,892 bytes | 1,594,506 bytes |
| Linux x86-64 executable | 103,247,790 bytes | 48,731,647 bytes |
| Production Alpha publisher | Exit 249 and empty output | Exit 0 and 15,120,299 tape bytes |

The new Gamma file has SHA-256
`267f3b49246d8593e9fc467bee36bc3b82715dedb3e3e397e7757e02234cd8d3`, and the Alpha
tape has SHA-256
`c0cf4b55c846f46910f32ed5061416e68b66916e4e500acc09c13496721c50d6`. The gate now
requires both lexer tapes to execute and match native outputs.
[Public lexer cases](../../../tests/bootstrap/independent/epsilon/lexer_scan_test/)

A second test compiles the Omega compiler's state signature checker (146,904
Epsilon bytes containing production data types and 59 machines from checking,
layout, lexing, and name resolution). Given a syntax row with one state, the
checker accepts its implicit Unit return (storing type 2) and returns 0 when an
explicit return marker lacks a type. Both the evaluator and the 102,548,039-byte
Linux ELF emitted `00 2a 00 00 00 01 02 00`.

Its 3,315,409-byte Gamma file (`651e79d34e6484d3c5994571895f729668cc9f512088c8e97bb9d4cfe291083e`)
compiles with the compact Alpha backend to a 15,398,168-byte tape
(`e9343bc5219ff0dd30766b242ba3cc2091f5ca788bdc353741bc6d9cb2c73f0a`) that
produces the exact same eight bytes on the seed. This test feeds prepared syntax
directly; building the full Omega compiler from Epsilon remains open.
[Signature customer](../../../tests/bootstrap/independent/epsilon/values/signature_main.epsilon)

Earlier lowering emitted 4,013,215 bytes (4,107,257 Delta bytes with runtime and
entry, SHA-256 `3a726430d1e02a312dba9a8d68ec54331a474f1dab671c5e6ad3bc394ebebbc6`),
causing stock Delta to exit 2 with a 40-byte DCOUT at byte 3,132,226 when syntax
storage (space 1, code 7) requested 114,294,800 bytes against a 114,294,752-byte
limit. Shared continuations cut the Delta program to 2,386,951 bytes, which
compiled cleanly to the Gamma file above.

### Full bootstrap compiler source

A separate test fed the 845,978-byte bootstrap compiler plus its 6,118-byte
entry (852,096 bytes total, SHA-256
`01565beaf9f51478a156fa9b9ca997f5808b06ef39db66a41e4baf644ff59225`) to the
compiled Epsilon frontend. The `35e76509787` frontend ran for 1,500 seconds and
the revised frontend ran for the final 125 seconds of that wall-clock budget;
neither produced a Delta module or error before stopping, leaving relative speed
unmeasured. Running Omega source through the resulting compiler would be a
later step.

### Finding checked references while compiling the whole application

The compiled Epsilon frontend reached Delta's byte publisher on that same
852,096-byte source, exiting 254 (empty stdout/stderr) after 56.45 CPU seconds
(64.86 wall seconds, 3,035,040 KiB peak RSS), indicating the output exceeded the
4 MiB limit without reporting its exact size.

On the earlier `e45acdff0a9` compiler, half-second IP samples matched against
the 741 function prologues in the Gamma file showed 191 of 200 samples between
50.72s and 150.73s spent in reference-list scans and their expression/pattern
equality helpers (stopped at 157.84s with no output).

The compiler now indexes references by source coordinate once after checking and
queries that index for local, field, callable, and control lookups while keeping
exact identity and bucket order. The rebuilt native compiler is 28,537,595 bytes
(SHA-256 `414290b92745283ba88be370a5e4342a9aae1e1766734e058da220ef249d72ab`) and
emitted the identical 1,104,979-byte public lexer output. The grouped receiver
test covers a call and projections sharing a start offset inside an outer
expression with a different start.
[Stored receiver test](../../../tests/bootstrap/independent/epsilon/storage/storage_main.epsilon)

### Allocation before the parser's first declaration

The Omega parser runs `validate_lexical` on each source unit before parsing
declarations. Two small Epsilon drivers read `self.console.remaining_input`
directly—one calling `validate_lexical` and returning `self.scan.accepted`, the
other calling only the UTF-8 validator and returning `valid`.
[Parser](../../../bootstrap/omega/compiler/parser/parser.epsilon) · [Scanner](../../../bootstrap/omega/compiler/source-to-tokens/scan.epsilon)

These Linux peak RSS numbers compare the `e82b9824a5e` compiler with allocating
machine parameter homes before the state-local root floor (using native Gamma
and Delta and compiled Epsilon). Inputs are ASCII spaces except where noted;
the UTF-8 driver is 5,125 bytes (`babc79def616…`) and the lexical driver is
54,857 bytes (`1371b7a16bc8…`).

| Caller and input | Earlier peak KiB | Revised peak KiB | Guest exit |
| --- | ---: | ---: | ---: |
| UTF-8, 16,384 spaces | 166,912 | 141,824 | 1 |
| Full lexical validation, 8,192 spaces | 182,424 | 157,016 | 1 |
| Full lexical validation, 16,384 spaces | 361,368 | 310,616 | 1 |
| Full lexical validation, 8,192 bytes with first byte FF | 32,308 | 31,320 | 0 |
| Full lexical validation, 8,192 bytes with last byte FF | 86,424 | 73,240 | 0 |

The last two inputs have the same length and fail in UTF-8 validation; moving
the invalid byte to the end triggers more state transfers. Epsilon bindings are
freed on transfer, while the generated Gamma code still bumps its pair pointer
on every allocation.
[State storage](../../../bootstrap/epsilon/compiler/runtime/storage.delta) · [Gamma pair allocation](../../../bootstrap/gamma/compiler/compiler.gamma)
