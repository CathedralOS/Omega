# Standalone-language construction experiment

This peer constructs standalone Linux x86-64 compiler executables from Gamma
source. Generated successors execute their own native instructions and Linux
system calls: they carry no Alpha interpreter, seed container, bytecode dispatch
loop, or host compiler. The first customer is the actual Gamma compiler from
[the shared Gamma compiler](../../../bootstrap/gamma/compiler/), compiled into a native executable
that emits the ordinary Alpha compiler tape.

`../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma` supplies the assembler for the shared Gamma lowering. The
compiler source concatenates these three files in order.

1. `../../../bootstrap/gamma/compiler/compiler.gamma` owns declaration validation, scoped expression
   lowering, tagged values, call frames, runtime checks, and label resolution.
2. `../../../bootstrap/gamma/compiler/frontend.gamma` owns the Gamma source grammar and parsing.
3. `../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma` emits ELF64 headers, startup, and native instruction sequences.

No source text is rewritten or recognized as a special customer. The same
frontend and lowering serve the Alpha and native realizations. Each named
operation appends its native fields, and labels identify positions in the code.
The compiler validates all functions and branches before buffered publication.
The public [Gamma semantics](../../../bootstrap/gamma/LANGUAGE.md) and existing
compiler's explicit accepted subset govern both realizations.

## Delta syntax for the emitted Omega compiler

The Epsilon compiler emitted a complete 18,365,364-byte Delta program with
its storage runtime and entry (SHA-256
`f662e1a8007b819bd02fc1571d6314e49c1fac9785247ed58e278a16ca46dcab`).
It contains 7,774 top-level forms, 468,044 lists and 1,172,126 atoms.
Applying the parser's production allocation ledger gives 384,199,320 bytes
for balanced parsing. A diagnostic build that reported the ledger after
grammar measured 529,276,120 bytes in total, including 145,076,800 for
grammar.
[Syntax representation and charges](../../../bootstrap/delta/compiler/implementation/checking/syntax/README.md)

The ConstructionBytesV1 Delta compiler now provisions 1 GiB for syntax. On
this program it completed grammar, resolution, type checking and lowering.
With the earlier 16,777,212-byte Gamma output limit, its emission preflight
returned code 12 in emitted-payload space and requested 26,398,215 bytes.
[Emission preflight](../../../bootstrap/delta/compiler/implementation/pipeline.gamma)

The frozen 4,107,257-byte Omega signature-checking program
(`3a726430d1e02a312dba9a8d68ec54331a474f1dab671c5e6ad3bc394ebebbc6`) takes
90,118,000 bytes to parse and 31,712,800 for grammar. Its original 114,294,752-byte syntax provision ran out
during grammar at byte 3,132,226. With the construction provision the compiler
published 5,819,889 bytes of Gamma (SHA-256
`5bfd4417a851ca411730364a88935511494847cd8a80392e110ec895273a1e11`).
The reconstructed Gamma interpreter ran that receipt. Its eight-byte
observation, `002a000000010200`, matched both direct Delta execution and
the Epsilon evaluator, including guest exit 42.
[Signature customer](../../../tests/bootstrap/independent/epsilon/signature_main.epsilon)

To exercise the last complete parser frame and the next frame in each profile,
run `python3 tests/bootstrap/independent/delta_syntax.py DELTA_EXECUTABLE PACKED_SUPPORT`.

## Construction and acceptance

On Linux x86-64, build the native Gamma compiler in a new output directory:

```sh
tests/bootstrap/linux_x86_64/bootstrap . /tmp/omega-gamma-native
```

The checked-in driver takes the five source inputs described in the [Linux construction guide](../../../tests/bootstrap/linux_x86_64/README.md).

## Host checks

The native suite reconstructs the compiler, compares the generations, and exercises its Alpha-targeting customer:

```sh
python3 tests/bootstrap/independent/source_test.py
```

The cold route starts with the audited Alpha seed and separately admitted Beta
tape from `interpreted.md`. It reconstructs Beta from source byte for byte,
constructs the Gamma evaluator from Beta source byte for byte, then executes the
native compiler source through that evaluator. This constructs `compiler0.elf`.
Its successors rebuild the native compiler source into identical `compiler1.elf`
and `compiler2.elf`. These executions require neither the evaluator nor Alpha.

The native compiler then compiles the actual Alpha-targeting Gamma compiler
source into another ELF executable. That executable emits the Alpha compiler
tape from its real source; the stamped tape reconstructs the same tape exactly.
Each realization runs the existing 32 semantic and 15 rejected-source controls,
including wrapping arithmetic, signed division, scalar/pair separation, mixed
arity proper tail calls, complete source validation, sealed input, and atomic
publication. Five additional native controls cover exact/adjacent emitted-image
capacity and returned mapping/read/write errors. Capacity exhaustion returns 254
with no image, distinctly from a source refusal. The compiler fixed point is an intermediate construction check,
not the final Omega acceptance.

The test suite's `--accelerated` mode uses the Python Gamma compiler as a development comparator. The offline command above uses the Gamma evaluator constructed by Beta.

Artifacts, exact requests, and `report.json` go to ignored
`build/independent-native-reference/` (or `-accelerated`). `--seconds N` sets a
positive process watchdog. A timeout is an observation failure. A source refusal
must exit 249 without output. Successful compiler results are complete images;
the harness writes retained artifacts only after successful construction.

## Runtime and audit boundary

The ELF has one read/execute load segment and no dynamic interpreter or shared
libraries. Startup zeros 256 word slots on the process stack and reserves a
128-GiB private anonymous virtual region using `mmap(MAP_NORESERVE)`. Host `r14`
points to the register slots and `r15` to that region. Every instruction loads
its known slots into scratch registers, computes directly, and stores its result.
Native calls and returns use the process stack; source tail calls use native
jumps. Decimal emission constants carry their exact little-endian hex bytes in
comments for review.

The shared compiler's disjoint frame, sealed-input, buffered-output, immutable
pair and call-depth guards remain authoritative. Pair handles retain a separate
unforgeable tag. The backend receives memory operations only through the
compiler's checked lowering. The 128-MiB output limit includes the 128-byte
ELF header and 88-byte startup.
The Alpha backend separately retains its audited 16-MiB seed-hole limit.

The Linux runtime reuses the first 8 MiB of its pair area. At allocation,
both operands are still on the tagged value stack. When the area fills, the
runtime walks that stack and copies reachable young pairs into the rest of
the area. It then visits the children of each copy. A forwarding address
preserves shared children. Older pairs are immutable, so they cannot point
back into a later allocation batch.

When the promoted region has grown by at least 64 MiB and doubled its
surviving size since the last full scan, the Linux runtime traces it as well.
It copies live pairs into the unused upper half of the arena, then copies
them back to the old base. Once the promoted region reaches the midpoint,
the runtime uses the whole remaining capacity for nursery survivors. The
lifetime allocation limit counts each full nursery once. The seed-construction
test keeps a shared tree alive while discarding successive 290,000-pair
lists, and checks the last permitted allocation against its adjacent refusal.

On the same 25,733,081-byte Gamma source for the Epsilon-written Omega
compiler at `bcf71f0bbfc`, peak resident memory for native code generation
fell from 4,660,772 to 1,690,456 KiB. The resulting constructor checked the
same Omega package lacking its required process provider in 27,232 KiB,
down from 354,848 KiB. Both returned the same nine bytes, reporting the
missing provider at source byte 904.
[Allocation code](../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma) ·
[Seed-construction tests](../../../tests/bootstrap/linux-seed-construction.py)

Storage limits and authored traps retain the shared compiler's distinct statuses.
Returned `mmap`, read or write system-call errors exit 3. Host signals can
terminate execution separately: a pipe with no reader has the ordinary default
`SIGPIPE` behavior, rather than guaranteeing status 3. Physical memory and sufficient
process stack remain host dependencies; `MAP_NORESERVE` does not promise physical
memory availability. With the shared 131,072 call-depth limit, native return
addresses use at most 1,048,592 bytes plus the 2,048-byte register file and one
8-byte I/O scratch slot. Existing source bounds protect Gamma data accesses;
this experiment does not claim a machine-checked implementation proof.

A generated call site uses a five-byte native call for a Gamma primitive,
a push or a pop. Frame-slot access passes the byte offset in register 11
to a shared load or store routine. A tail call passes its argument word count
to a loop that copies them in their original order. The compiler generates the
same tag checks and allocation bounds in these shared routines. A primitive
can call a stack routine or the buffered writer, so at most two helper return
addresses are live beneath a Gamma call. The call-depth test executes the
last admitted frame and checks the adjacent refusal on both compiled targets.
[Shared operations](../../../bootstrap/gamma/compiler/compiler.gamma) ·
[Native helpers](../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma)

The shared Gamma compiler indexes declarations with the same balanced tree it
uses for assembler labels. Function keys compare identifier length, then their
exact source bytes. Duplicate names reject on insertion. The compiler still
checks and emits each body in source order, including unused bodies and forward
calls. The 26,398,215-byte constructor source has 7,597 functions and 103,173
calls. Scanning the old declaration list required 733,309,253 name comparisons
at those calls. Each unsuccessful comparison allocated a new list tail, consuming
more than 23 GB on the native host. The indexed lookup traverses the tree
without allocating list tails. [Gamma source](../../../bootstrap/gamma/compiler/compiler.gamma)

The native assembler uses x86-64 direct branches and calls. For `i_jz`,
`test rax,rax` sets the flags and `0f 84` jumps on zero. The next four
bytes hold a signed displacement from the end of that instruction. To
compute it, the assembler subtracts the target's distance from the code
end from the number of bytes following the field. Zero selects the following
instruction. Positive and negative displacements select later and earlier
addresses. The distance between any two positions in a 128 MiB image fits
within the signed 32-bit range. Calls and unconditional jumps use the same
calculation.
[Native assembler](../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma)

## Delivery continuation

No peer is selected by this experiment. The remaining delivery path is to use
native Gamma to construct the actual bootstrap compiler implementation, then
compile the shared Omega product source outside this directory and reproduce
its self-rebuild. Source/compiler/runtime size, execution and memory costs, and
failure observations must stay tied to their exact source closures. Intermediate
self-hosting and small language controls do not complete that path. Additional
facilities must serve that actual successor; a second source recognizer,
precomputed compiler image, or proof-certificate subsystem is not part of it.

## Construction evidence

Before the assembler refactor, a Linux x86-64 cold run constructed the
following source closures and artifacts. Two native compiler rebuilds matched byte for byte; the native Alpha
compiler's output also matched its Alpha-executed self-rebuild. The disclosed
Python-assisted development route independently produced the same native image.

| Subject | Bytes | SHA-256 |
| --- | ---: | --- |
| Native compiler source closure | 40,173 | `c174cc8862efbfaf6279d77e0624f51b4f60b6a557a55a2c5b05a05b73e30f07` |
| Native compiler ELF | 1,635,203 | `15831075c8059252e707957e3880b66a42b3e1df240a30803bbe348333690961` |
| Alpha compiler source closure | 33,605 | `8cc6f6ce3d29ff38a7f94c48857ac6036f0fe09110a442087ebbbb98d48cee86` |
| Native Alpha compiler ELF | 1,453,814 | `c157f919ea2cc0b53f2826e817262ff8217233be77f114d5910facb108867a06` |
| Alpha compiler tape | 458,402 | `25b8c1875dd866f885654c5344a16153f3a434eff9555196657f5f0249ef1af1` |

All 32 semantic and 15 refused-source observations passed for each realization,
along with all five native capacity and returned-system-call-error controls.
Reference construction took 155.649 seconds; the largest child-process resident
set reported by Linux `getrusage` across the complete run was 48,384 KiB. This is
a measured largest child RSS, not total simultaneous memory or the 128-GiB
virtual reservation. These are functional observations on a shared host, not a
controlled speed comparison or a compiler-correctness proof. None constructs
the Omega compiler source or closes its self-rebuild acceptance.

## Native successor customers

The next construction check uses the real Delta compiler and Epsilon evaluator,
then optionally runs the actual bootstrap Omega compiler on its existing fixture:

```sh
python3 tests/bootstrap/independent/successor_test.py --omega

# Explicitly reuse the retained source-constructed native compiler after
# checking its source and ELF identities against the construction report.
python3 tests/bootstrap/independent/successor_test.py --reuse-constructed --omega
```

Default execution first repeats the cold construction above. Reuse does not
invoke another compiler; it accepts only the retained reference construction
whose exact source and executable match. The retained differential Gamma
evaluator must also match a freshly stamped image of the audited Alpha seed
and the bound Gamma tape reconstructed during cold construction. This extra
stamping is an identity check, not a semantic construction shortcut. The test
compiles Delta to native ELF,
compares its real Bytes-transformer receipt with the constructed Gamma evaluator,
and executes the native receipt on empty, ASCII and all-byte inputs. Native Delta
then reconstructs the bound canonical Epsilon Gamma receipt, and native Gamma
compiles that receipt to ELF. Existing Console exit/stdin/trap/refusal and
malformed-envelope controls run unchanged. Both peers share these actual
customers; the compiled VM peer retains Alpha stamping by default.

This is a construction steppingstone: Epsilon remains the existing evaluator,
including its explicitly documented [implementation profile](../../../bootstrap/epsilon/interpreter/README.md).
The bootstrap compiler's Epsilon source still executes through that evaluator.
These results do not establish a standalone compiled bootstrap compiler, the
full normative Epsilon language, or an Omega compiler self-rebuild.

A retained-source-constructed-compiler run passed all those customers and the
Omega fixture with these identities:

| Subject | Bytes | SHA-256 |
| --- | ---: | --- |
| Delta compiler Gamma source | 147,840 | `fbcb9e17b7ce0c75849136086bc5a4b6df4264054be72b5aae6d70325f9d0929` |
| Delta compiler native ELF | 3,873,465 | `e465c0c4015ad9b3474689f18f3ad6b1324e3bc89c688dff378e73f9e353a6bb` |
| Bound Epsilon Gamma receipt | 729,060 | `bec9011e5216557a59ba701ac2a4112774e5f48240c729b95ffc8297f704c368` |
| Epsilon evaluator native ELF | 26,119,826 | `b1cc4441a52ec91feae60d958ada4c400122ce070a2ec66bdd8982c16bbfe2e0` |
| Exact Epsilon/Omega request | 734,042 | `326a8730e5aacf0880e638adaf16ecadbc5ae367c1318316d0885e001bba9e02` |
| Emitted Omega Alpha program | 50 | `7f22a6c26b9c2876da3ccba9c62fe1cc071cde61fb31399b0d35fb1fa7ca9cae` |

The Epsilon image exceeds Alpha's 16-MiB seed hole and serves the native backend's
larger image profile. The exact request includes the 714,400-byte bootstrap
compiler (`30e6ea13e8ccab73633af4887dfb3d5ef00d1c25a114f01496aa2290cd6c9511`)
and the existing OCREQ entry. It produced a 55-byte Epsilon observation; the
actual emitted program executed with exit 42 and empty output. That Omega stage
took 41.196 seconds. The largest child RSS across successor construction and
execution was 663,552 KiB. These are individual shared-host functional runs,
not a controlled performance comparison.

Exact sources, requests, artifacts and stage checkpoints go to ignored
`build/independent-successors/`. The current invocation starts a fresh preflight checkpoint with its PID and
start time before construction or identity checks. The report names passed
stages before starting the next, and marks the complete run passed only after
all requested checks.
A surviving `running` checkpoint is incomplete evidence. Invocation watchdogs
retain the existing customer-specific limits; `--seconds` bounds native Gamma
compilation and the optional Omega observation, while smaller controls retain
60-second process watchdogs. Host processes and resources remain execution
dependencies as documented above.

The next compiler's source encoder now uses Delta byte literals rather than
packed numeric text templates. Run its facility and actual encoder controls
with `successor_test.py --literals` (and optionally `--omega`). The encoder
consumes existing semantic name/input records; this remains an encoding module,
now used by the checked scalar lowering below. Its emitted Delta function is compiled
to native code and executed; generated-function runtime needs shared semantic
types, not the Epsilon parser or expression/state dispatcher.

The changed Delta closure is 151,525 bytes,
`de94946dd946c90c3311dba52aa4622a3c80a18866d5483531de1312cc62e0c6`.
Its native ELF is 3,984,546 bytes,
`fce5a6eb20973f6801309579b336b111e38d22d1cedb388b2fa35b4f86671a39`;
source-owned Alpha construction produced 1,219,139 tape bytes,
`6fde052af5b348f3b83f29635aaaedbd6959343352da3a3af1442000a102b1d0`,
matching the independent development producer. A focused all-escape/1,024-byte
literal and malformed twin agreed byte for byte through the selected Gamma
evaluator and Alpha Delta; the positive generated program also executed as
Alpha. Seven literal positives, ten malformed literals, three role/type refusals,
and the actual encoder/compiled-output controls passed. Existing frontend,
request, and Alpha customer controls passed; the canonical Epsilon receipt,
native Epsilon image and Omega fixture artifact above remained byte-identical.
These observations do not discharge the auditability debt or the existing open
whole-compiler cumulative arena-containment obligation.

The [shared native correspondence record](compiled-alpha.md#native-epsilon-correspondence-for-the-same-storage-customer)
now includes the full frozen SourceUnit storage customer through this same
native Epsilon evaluator: all 13 executable artifacts and 36 refusals matched
the Alpha VM observation. That record owns exact input/artifact provenance,
reused-runtime disclosure, allocation samples and shared-host timing limits;
it is stronger evaluator workload evidence, not compiled-Epsilon or Omega
self-rebuild acceptance.

## Checked Epsilon compilation

`successor_test.py --compile-epsilon --literals --omega` constructs a
Delta-written compiler using the source-constructed native predecessors, then
compiles and executes the complete unchanged production
`source-to-tokens/byte_classes.epsilon` with its `OmegaNumericBase` declaration. This is a compiled source
customer: the generated executable contains direct functions and lifted states,
with no Epsilon parser, checker, expression tree or AST dispatcher in its runtime.
The default invocation repeats cold construction; `--reuse-constructed` retains
the earlier explicitly checked reuse meaning.

The compiler first applies the complete existing Epsilon body-checking boundary,
including its [legacy arm-return admission profile](../../../bootstrap/epsilon/interpreter/README.md).
It then lowers
every machine and state body, including unreachable bodies. The current pure
capability is scalar and payload-free enum parameters, literals, checked scalar
operators, free calls, scalar returns, and scalar or explicitly exhaustive enum
state transitions. Parameter identity and call/control
identity come from the checker's retained records. Storage reads/writes,
receiver access, Console operations, payload-bearing sums, enum returns,
enum wildcards, arrays, views and ordinary statements
remain explicit `unsupported` results. Invalid source returns `rejected` with
the existing reason and packed offset; contradictions return `internal`.
Success is `compiled` followed by a newline and one complete Delta module.
Rejected, unsupported and internal responses contain no module. This is an experimental module compiler,
not a standalone compiled bootstrap compiler or full Epsilon implementation.

Pure functions use direct `Int` parameters under the checked Epsilon scalar
contract and a named scalar/resultless/trap/internal outcome. Literal and typed
parameter reads lower directly; operations that can trap retain outcome
propagation and short-circuit evaluation order. The shared Epsilon I32 helpers
own overflow, division, remainder, shifts and bitwise meaning. Delta primitive
failure is not an Epsilon trap. The storage runtime wraps these scalar results
when a stored expression uses one of the shared arithmetic leaves. Omega's
full-u64 `Wrapping` customers are not implemented by this I32 capability.
Named `EvaluateBoth`, `ShortOnTrue` and `ShortOnFalse` compiler cases express
eager and short-circuit control.

Extracting the shared binary operator and scalar outcome declarations preserved
the 617,354-byte Epsilon source and the canonical Gamma and native evaluator
artifacts measured for that experiment.
The [test source packer](../../../tests/bootstrap/independent/epsilon/composition.py)
takes whole files from the verified Epsilon manifest in declaration order.
The Epsilon-to-Delta compiler uses the source view, representations, lexer,
parser and checker. Its literal emitter also uses the byte decoder in
`execution/views/strings.delta`. The reference evaluator includes the
remaining execution functions and its entry. Compiled programs receive the runtime files required by
their calling convention. The Delta compiler checks each assembled program.

The PR2737 scalar milestone first compiled four lexical machines. An initial implementation threaded generic runtime values and stores through
every scalar node. Its lexical target was 123,827 Delta source bytes and
5,308,895 native bytes, with 68,837 bytes of fixed runtime. The direct scalar
lowering reduced the marginal generated functions to 11,105 bytes and the
native target to 882,941 bytes; its shared runtime is 5,429 bytes. These are
source/artifact sizes, not runtime speed measurements. Exact current identities,
requests, Gamma receipts, images and observations are retained in
`build/independent-successors/compiled-epsilon/`.

The focused customer checks all 256 byte values against the canonical Epsilon
evaluator and an independent expected observation. Twenty scalar controls cover
call/state arguments, I32 overflow, division/remainder traps, shift bounds,
logical guards/short-circuiting, scalar transition fallthrough, comparisons and
bitwise operations. Invalid-name and valid unsupported twins cover refusal
publication; empty input and byte 255 distinguish EOF. These controls do not discharge the native auditability debt above
or the remaining path through actual storage/Console customers, the complete
bootstrap compiler, shared Omega compiler and Omega self-rebuild.

| PR2737 scalar artifact (historical) | Bytes | SHA-256 |
| --- | ---: | --- |
| Epsilon-to-Delta compiler source closure | 658,613 | `97631db8c1962aca6331e08e03cf18d0c5b3013f86e9795ada2d876f67b50c7e` |
| Compiler native ELF | 28,287,105 | `69cbea7eda03e57ec362e282daabcc1c542614d0f636d273e95944eee4fbea6a` |
| Target scalar runtime | 5,429 | `89f0634a158f6c7ae4ad3acc58347713ce385f38010335dc4f019b69f4d2db6a` |
| Generated lexical functions | 11,105 | `feb75abbca7ec4ad5d97a676f2e065edfab3c9f5e7bdcc03d5d10ade71b7a5ea` |
| Lexical native ELF | 882,941 | `d54ea84617373d07691ea6d8bf166e78d10ace940a39c3c1fce9c679ca43aac7` |

Validation retained the complete cold run, including native/Alpha compiler
controls and the Omega fixture. Final shared-file separators were revalidated
with explicit predecessor reuse, and the named-control refinement repeated the
focused compiled customer and all its controls. The last focused run took
45.526 seconds with 716,928 KiB maximum child RSS on the shared host. Cold native
compiler construction took 149.653 seconds and rebuilt byte-identically twice.
These observations are functional receipts, not controlled speed comparisons.

The next customer includes all five production lexical machines (2,520 bytes)
and the exact 100-byte `OmegaNumericBase` declaration. It accepts raw ASCII
scalar values: binary `48..49`, octal `48..55`, decimal `48..57`, and hexadecimal
also `65..70` and `97..102`. The source-Psi helper has the same predicate on
the tested `0..255` range, while its `u32 in Trapping` domain remains distinct
from Epsilon's `i32` domain. Test adapters retain their own observation wires.

The compiler emits named Delta enum declarations and direct matches. Typed
callee parameters guide argument lowering, including enum transport through
machine parameters, lifted states and free calls. Generated parameter/state
names retain authored names plus lexical coordinates, such as
`ep_local_1407_base` and `ep_state_1655_binary`. Nominal declarations precede
target functions even when the authored Epsilon declaration follows them.
Composition concatenates complete owners; it performs no host AST extraction.

All 256 raw bytes across four bases and 1,024 forwarded cases agree between
native, source-owned Alpha, canonical Epsilon and independent expected output.
Empty-input and byte-255 controls distinguish EOF. Two negative sources reject
as `TypeMismatch`: distinct owners with identical case spellings, and enum
equality under Epsilon's scalar-only comparison rule. Three reference-valid
sources return `unsupported` for payloads, enum returns and enum wildcards,
without emitting partial type/function text. Wildcard expansion remains a
deliberate boundary; explicit exhaustive matches lower each continuation once.
This customer exercises no storage/default initialization.

| Complete lexical customer artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Compiler source closure | 680,001 | `17b893307f4c98282e6364d50ce60cc0d4d1d58d9bd1b0b817d14a375e5805cc` |
| Compiler native ELF | 29,524,318 | `a6fa540c1f2253fc5076b35c791b62aa0bf5dbeddf4b68036ac2e1b8efe68d61` |
| Generated lexical functions/types | 22,431 | `61501a41c1d1fe445e1526a64749260dbb1ad0e587cc68c5d2d8f0f5bb452ceb` |
| Native ELF | 1,288,464 | `728acc958bfc6f2b17c23f238aab3957741dbec7927213ffe8806a72f5b3171c` |
| Alpha tape | 403,669 | `e92be2d814063d4e84e8f3a79f7c73f823f31a445eff80dec6027eefcccbf3f4` |
| Complete observation | 3,072 | `ff892de42bfed3f900a8adc303fa93a1f2cf91f6033986638e49ea36bc9d1597` |

The 5,429-byte arithmetic runtime remains unchanged. Source, requests, receipts,
images, refusals and the final invocation report remain under
`build/independent-successors/compiled-epsilon/`. The next construction boundary
is the actual receiver/storage operations used by the bootstrap compiler;
neither this module nor its successful controls completes Epsilon or the whole
bootstrap/Omega self-rebuild goal.

The final invocation used `--reuse-constructed --literals --compile-epsilon
--omega`, explicitly checking retained cold predecessor identities. Source-closure
and Epsilon identity/refusal gates, the updated literal encoder, all scalar and
nominal controls, unchanged canonical Epsilon artifacts, and the Omega smoke
fixture passed. It took 166.949 seconds with 748,544 KiB maximum child RSS on the
shared host. Earlier cold receipts remain historical evidence for their exact
sources; this invocation does not claim a new cold seed run or controlled timing.

Receiver methods and views now compile to direct Delta functions over the
existing Epsilon storage primitives. The complete 23,678-byte production
`request_and_utf8.epsilon` owner, including all ten request framing, structure
and UTF-8 machines, constructs a standalone native program. Its six request
and Unicode observations agree exactly with the constructed Epsilon evaluator.

Parameters and local variables have live homes. Lifted states retain machine
parameter homes and the ultimate array roots borrowed by transferred views.
Assignments evaluate the destination before the value; call arguments retain
their snapshots and order. Record and array copies, indexing, slices, lengths,
short circuiting and the three byte/exit Console primitives share the reference
runtime's leaf operations. Generated programs contain no source parser or AST
execution dispatcher. The supplied runtime declarations still include syntax
types required by their shared metadata representation.

Each statement has a named tail continuation carrying home identifiers and
effects. This prevents both duplicated successor text and excessive expression
nesting; the seed's existing expression-depth bound remains unchanged. A
300,000-transfer native execution retains a local array through a view and
exits 42 with the expected output. It takes 14.968 seconds and peaks at
1,058,456 KiB in this observation. This exercises tail control, not bounded
heap usage: the common persistent storage implementation still allocates.

| Receiver construction artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Compiler source closure | 760,507 | `926a0d2f36860e0dcf13eb31943747e03cd0cb36d23560bd2a47978c8b96d42f` |
| Compiler native ELF | 35,684,546 | `328b1377ba2bb47c29fcd13e4465d0d46678cc34d95b2538a76b77dd777c1506` |
| Request/UTF8 test program source | 61,490 | `f3337980f94a8e0043de63d137ac4920983df537477c18540027562833067eb3` |
| Request/UTF8 native ELF | 61,440,709 | `db153206dad893ac51a2137a4bef9ee8620e4f2f0ea6de1b7ad426b2b4419c2a` |

The full invocation repeats the scalar and nominal controls, including the
unchanged Alpha lexical artifact, then compares six production-module and three
storage observations against the constructed evaluator. The storage program
also checks parameter mutation, argument snapshots, sibling fields, record and
array copies, live view backing, and preserved output on bounds traps and EOF.
Its longer native transfer path is a separate stress observation. Receipts are
under `build/independent-storage-blocks/`; retained earlier failures show the
successor-duplication and expression-depth defects that these continuations fix.
Final source cleanup reproduces the same tested compiler and customer native
images, with distinct source receipts recorded there.

This invocation explicitly reuses the verified cold Gamma, Delta and Epsilon
predecessors. Extracting shared primitive leaves preserves the complete
617,354-byte evaluator source and its previously constructed artifact. It adds
no compiler or assembler to the construction seed. Valid source outside the
implemented calling conventions still produces an explicit unsupported result
with no partial module. The full 808,585-byte bootstrap compiler construction
source now reaches the lexer's nominal diagnostic parameter at coordinate
64,677, beyond the previous first slice parameter at 38,291. Nominal values in
stored methods and Console text output remain subsequent implementation work;
this is a completed receiver/view capability, not an Omega compiler self-build.

### Passing values into receiver methods and states

The compiled Epsilon lexer can now pass its diagnostic code through a method
and retain it while transferring to two states. A receiver method or state
takes an immutable snapshot of each argument, in source order, then allocates
its parameter homes. The same operation carries records, arrays, sums and
views. A view still refers to its original backing array. At this checkpoint a free function
taking a Delta enum could receive a checked nullary constructor directly.

On the 825,064-byte bootstrap compiler and construction entry at
`b95769558667` (SHA-256
`48f1b654605d1828c37af6e4472f2135367ecad1fc2435f2ef4919d862ab855f`),
the native compiler previously stopped at the diagnostic parameter of
`OmegaLexScan::reject`, byte 64,899. It now reaches byte 66,755, where
`set_keyword` passes the constructed `OmegaTokenKind::Keyword` to `emit`.
At this checkpoint, the compiler stopped before constructing that receiver argument.

`python3 tests/bootstrap/independent/successor_test.py --reuse-constructed --compile-epsilon`
uses the verified native predecessors to exercise argument passing. The storage
fixture passes a record as its first argument, mutates that same record in a
later argument, and checks the original value after a state transfer. The unchanged
lexer methods also run both valid and invalid diagnostic spans. The wrong-owner
twin substitutes the scanner's token kind for its diagnostic code.

### Constructing a lexer token kind

The native Epsilon compiler now constructs the lexer's `OmegaTokenKind::Keyword`
in a receiver call. A runtime sum carries its resolved case and payload. The
case's exact source span identifies its declaration within the checked source.
A transition checks that the case belongs to its expected owner before it reads
the payload. This removes the separate owner declaration from every stored sum.

The lexer fixture runs the production `set_keyword` and `emit` methods. Its
compiled method returns the stored token kind, and the target driver checks the
start and end of the authored `Keyword` case. Substituting another owner's
`As` constructor produces the same type error in the native compiler and the
source-built evaluator. A receiver can also return an array snapshot after its
parameter homes are released. Constructing a case with payload arguments in a
compiled receiver still reports the source coordinate.

At this checkpoint the 825,064-byte compiler at `b95769558667` reached byte 67,414. The
834,350-byte compiler at `720b1a10712f` reaches byte 67,681. Both stop at the
same string literal, `"as"`, passed to `span_equals`. The shared evaluator
packs to 616,982 bytes, down from 617,419.

### Compiling the keyword classifier’s string literals

The native Epsilon compiler compiles the complete `OmegaLexScan::classify_keyword`
method. Its calls to `span_equals` receive immutable views of the authored
strings. The emitted Delta preserves ordinary quoted spellings, including
shared escapes. For Epsilon’s hexadecimal escape it decodes the string with
the checked evaluator’s decoder and emits a balanced tree of ordinary
`bytes_single` and `bytes_concat` expressions.

The compiled lexer stores the authored cases `As` and `Copy` for those two
keywords and classifies `aside` as an identifier. The same fixture checks empty and sliced literal
views and a bounds trap. A separate compiled program writes all 256 values of a
hex-escaped literal. Its complete output agrees with the constructed evaluator.

On the frozen 825,064-byte source at `b95769558667`, compilation advances from
byte 67,414 to 85,007, where `OmegaLexScan::consume_digits` passes the stored
`self.numeric_base` to the free function `omega_digit_in_base`. The compiler’s
composed Delta grows from 760,383 to 762,106 bytes. The storage runtime grows
by 393 bytes. The experiment composes that runtime and a driver with the emitted
module before Delta and Gamma construct the target executable.

### Calling the numeric lexer with a stored enum

The native Epsilon compiler uses one calling convention throughout a module
with a nonempty receiver machine. Each machine receives immutable argument values, allocates
mutable homes, and carries the current store and output. Receiver methods
also receive the authored receiver's place. Free machines take no receiver.
Pure modules continue to use direct scalar functions and named Delta enum
types, including the Alpha-tape lexical customer.

A stored nominal transition evaluates its subject once. An explicit nullary
case must match both endpoints of a member of the checked declaration. A sparse
zero with no children selects the first member when its owner matches the
declaration. Compiled type descriptors retain use-site coordinates and the
declaration’s name span, including after an array copy. The compiler also
checks the absence of payloads. The selected
member's source start identifies its arm. These checks precede the wildcard
so an invalid runtime value yields an internal diagnostic.

The production `consume_digits` and `scan_number` methods now run with their
authored calls to `omega_digit_in_base`. The scanner fixture checks all four
bases, an exponent, a missing exponent and a hex integer. A second argument
mutates the field read by the first argument. A copied array passes through a
free machine and keeps its original value. The constructed evaluator agrees
with the compiled entry. A same-spelling case from a different owner fails
source checking at the call. The target-interface controls also supply
malformed cases, wrong owners and children on sparse values.

Two prototypes used the same 44,706-byte scanner and target driver at
`7c9569ea1d7`. Both passed the scanner and all twelve direct target-interface
controls. The typed adapter preserved the named Delta enum across free calls.
The shared convention compiled free machines in the storage module with the
same store and output as methods.

| Prototype | Compiler Delta source | Generated scanner module | Native scanner with test driver |
| --- | ---: | ---: | ---: |
| Typed adapter | 766,900 bytes | 216,890 bytes | 13,121,786 bytes |
| Shared storage calling convention | 762,566 bytes | 274,206 bytes | 17,512,547 bytes |

For the complete 54,840-byte numeric scanner, native-hosted and Alpha-hosted
Gamma compilers both constructed the same 11,912,696-byte Alpha tape
(SHA-256 `3848a7ed048f4f8a96e03b760526b95f4706872b527715dde94b925c5124527b`).
It left 4,864,516 bytes in the unchanged seed. The tape and the 38,193,583-byte
native executable matched on all thirteen inputs, including the malformed
target values. The constructed Epsilon evaluator and the independent model
also ran the authored scanner to exit 42.

With the representations at `1830ef8ec8e`, the repository fixture has 55,030
source bytes. Its 38,264,464-byte native executable also passes the authored
entry and thirteen direct value controls.

The landed compiler also handles the checked wildcard and gives free machines
their own receiver-free signature. Its Delta composition is 763,595 bytes.
The storage runtime is 93,995 bytes. The pure runtime is 5,429 bytes.
On the frozen 825,064-byte compiler at `b95769558667`, the previous compiler
stopped at byte 85,007. A control inserts one known unsupported constructor
after the frozen lexer's last machine at byte 108,029. The new compiler reaches
that constructor at byte 108,141. The lexer itself is unchanged. The complete
numeric scanner also compiles and runs as a separate executable. [Scanner
fixture](../../../tests/bootstrap/independent/epsilon/lexer_digits_main.epsilon)

### Public Omega lexer observations

The compiled-Epsilon gate exercises `OmegaLexScan::scan_at` and
`OmegaLexScan::validate_lexical` in the complete production `source-to-tokens/scan.epsilon`.
The customer includes the production lexical classification file, the UTF-8
validator and its lexical types. For each of 23 input records it reports the
selected token or diagnostic, byte coordinates, decoded length, and the result
of validating the whole source. The cases include malformed UTF-8 after a
valid token, nested comments, invalid escapes and an out-of-range cursor.
The source evaluator and compiled Linux x86-64 program returned the same
465-byte observation, including Epsilon exit 42 (SHA-256
`7d7a561d217ec1ce599a203fb8290b907c2582883c98dc71541c5bd0633f31aa`).

`scan_string` has a smaller dependency closure. One emitted Gamma receipt
builds both its Linux x86-64 executable and its Alpha tape. Both and the
source-built evaluator returned the expected 175 bytes across 17 positive
and negative cases. Passing the diagnostic enum to the token classifier
also makes both Epsilon frontends reject the same call offset before code
publication. [Cases and exact output layout](../../../tests/bootstrap/independent/epsilon/lexer_scan_test.py)

The measured run reused the source-built native Gamma and Delta executables.
Recompiling the current Delta source and the bound evaluator request reproduced
those predecessor artifacts byte for byte. The 610,797-byte Delta-written
Epsilon compiler was rebuilt. Its 795,622-byte Gamma receipt produces a
28,071,326-byte native executable and an 8,947,202-byte Alpha tape. Both
compiler hosts emitted identical Delta for the 16,466-byte string customer
and returned the same wrong-owner refusal at byte 14,793. A separate attempt
to compile the full public source on the Alpha-hosted Epsilon compiler reached
its 600-second wall-clock limit under shared host load before publishing a
module. The string customer's
727,812-byte Gamma receipt produced a 26,900,281-byte native executable and an
8,391,472-byte Alpha tape.

The 58,733-byte public customer produced a 2,827,892-byte Gamma receipt and
a 103,247,790-byte native executable. Alpha's production compiler returned
249 with empty output for the same receipt. A separate diagnostic copy of its publisher
reported 32,158,739 bytes of computed layout for that receipt. Alpha's
stamped seed accepts 16,777,212 tape bytes. The same diagnostic measured the
smaller string tape at exactly its published length. A later Alpha backend
fits both customers in the fixed seed. The gate now requires both tapes to
execute and reproduce the same observations. [Public lexer on Alpha](compiled-alpha.md#run-the-public-omega-lexer-on-alpha)

Run `python3 tests/bootstrap/independent/successor_test.py --compile-epsilon`
from the repository root on Linux x86-64. `--reuse-constructed` reuses the
verified Gamma predecessor. Look under `build/independent-successors/compiled-epsilon/`
for the authored sources, emitted Delta, common Gamma receipts, native images,
Alpha tape, input, expected bytes, actual outputs and `result.json`.

### Shared Epsilon continuations and the stock Alpha seed

The compiled public lexer now executes all 23 cases on the stock Alpha seed.
The Linux x86-64 target, Alpha target and source-built Epsilon evaluator
returned the same 465 bytes, including exit 42. The batch checks individual
tokens, whole-source lexical validation and rejection coordinates.

The Epsilon compiler emits one successful arm per value, scalar or statement
continuation. The other arm forwards the complete stopped outcome. Shared
Delta functions perform the constructor matching and preserve the exit code,
trap, output prefix or internal source coordinate. The following runs used
the same Epsilon lexer source, input and stock Delta and Gamma predecessors.

| Public lexer artifact | Earlier lowering | Shared continuations |
| --- | ---: | ---: |
| Epsilon compiler observation with storage marker | 1,951,373 bytes | 1,104,979 bytes |
| Delta program including runtime and entry | 2,045,415 bytes | 1,201,002 bytes |
| Gamma program | 2,827,892 bytes | 1,594,506 bytes |
| Linux x86-64 executable | 103,247,790 bytes | 48,731,647 bytes |
| Production Alpha publisher | Exit 249 and empty output | Exit 0 and 15,120,299 tape bytes |

The new Gamma program has SHA-256
`267f3b49246d8593e9fc467bee36bc3b82715dedb3e3e397e7757e02234cd8d3`.
The Alpha tape has SHA-256
`c0cf4b55c846f46910f32ed5061416e68b66916e4e500acc09c13496721c50d6`.
The gate now requires both lexer customers to publish runnable tapes and
compares their output bytes with the same expected records as the native
programs. [Public lexer cases](../../../tests/bootstrap/independent/epsilon/lexer_scan_test.py)

A second customer executes the Omega compiler's state signature checker. Its
146,904-byte Epsilon source retains the production data declarations and 59
complete machine declarations from checking, layout, lexical scanning and
name resolution. The test supplies a syntax row with one state. The checker
accepts its implicit Unit return and stores type 2. Setting the same row's
explicit return marker without a formed type makes the checker return 0.
The source-built evaluator and 102,548,039-byte Linux executable both emitted
`00 2a 00 00 00 01 02 00`.

The same 3,315,409-byte Gamma program has SHA-256
`651e79d34e6484d3c5994571895f729668cc9f512088c8e97bb9d4cfe291083e`.
With the compact Gamma-to-Alpha backend it produces a 15,398,168-byte tape
with SHA-256 `e9343bc5219ff0dd30766b242ba3cc2091f5ca788bdc353741bc6d9cb2c73f0a`.
That tape returned the identical eight bytes on the seed. The customer enters
the checker with prepared syntax. Constructing the full Omega compiler from its
Epsilon sources remains open. [Signature customer](../../../tests/bootstrap/independent/epsilon/signature_main.epsilon)

The earlier Epsilon compiler emitted 4,013,215 bytes for that same signature
customer, including the storage marker. Its matching runtime and entry made a
4,107,257-byte Delta program. The stock Delta producer admitted the input and
returned status 2 with a 40-byte DCOUT at program byte 3,132,226. Syntax
storage (space 1, code 7) requested 114,294,800 bytes against a 114,294,752-byte
limit. Shared continuations brought the program to 2,386,951 bytes including
runtime and entry. The same stock Delta producer then published the Gamma
program executed above. The old Delta program's SHA-256 is
`3a726430d1e02a312dba9a8d68ec54331a474f1dab671c5e6ad3bc394ebebbc6`.

### Full bootstrap compiler source

A separate run gave the compiled Epsilon frontend the complete 845,978-byte
bootstrap compiler plus its 6,118-byte construction entry. The 852,096-byte
source had SHA-256 `01565beaf9f51478a156fa9b9ca997f5808b06ef39db66a41e4baf644ff59225`.
The stock frontend built from `35e76509787` ran for 1,500 seconds on the
shared host. The revised frontend ran for the last 125 seconds of that same
wall-clock budget. Neither had published a Delta module or diagnostic when
stopped. The unequal budgets leave their relative speed unmeasured. This step
compiles the Epsilon implementation of the bootstrap compiler. Supplying Omega
product source to the resulting compiler would be a subsequent step.

### Finding checked references while compiling the whole application

The compiled Epsilon frontend reached the stock Delta byte publisher on
the complete 852,096-byte Omega compiler and construction entry described
above. Ordinary publication returned status 254, with empty stdout and
stderr, after 56.45 CPU seconds, 64.86 wall seconds and 3,035,040 KiB peak RSS.
This status identifies a result over the 4 MiB publication limit. It gives
no exact module length.

On the preceding compiler from `e45acdff0a9`, half-second instruction-pointer
samples on that input located the cost in lowering. The 741 native function
prologues were matched to the 741 function declarations in order in the
source-built Gamma receipt. Between elapsed seconds 50.72 and 150.73,
191 of 200 samples were in reference-list searches or the expression and
pattern identity functions those searches call. The profiler stopped the
original process at 157.84 wall seconds with no output.

The compiler now builds the interpreter's source-coordinate index once after
checking and queries it for local, field, callable and control references.
The index limits each search to the applicable start coordinate and retains
the original exact identity and lookup order within the bucket. The native
compiler built by the stock predecessors was 28,537,595 bytes, SHA-256
`414290b92745283ba88be370a5e4342a9aae1e1766734e058da220ef249d72ab`.
The public lexer emitted the same 1,104,979-byte compiled observation as
before. The grouped receiver control checks a call and its projections with
a shared start and an enclosing expression with a different start.
[Stored receiver test](../../../tests/bootstrap/independent/epsilon/storage_main.epsilon)

### Allocation before the parser's first declaration

The Omega parser calls `validate_lexical` on each source unit before parsing
its declarations. A small Epsilon caller passed `self.console.remaining_input`
to that production method and returned `self.scan.accepted`. Another called
only the production UTF-8 validator and returned its `valid` field. Both read
the sealed input directly. [Parser](../../../bootstrap/omega/compiler/parser.epsilon) · [Scanner](../../../bootstrap/omega/compiler/source-to-tokens/scan.epsilon)

These are Linux peak RSS measurements from native Gamma and Delta and compiled
Epsilon. Both versions ran the same Epsilon bytes, first with the compiler from
`e82b9824a5e`, then with machine parameter homes allocated before the
state-local root floor. Each input was ASCII space except for the marked
substitutions. The UTF-8 caller was 5,125 bytes (`babc79def616…`), and the
lexical caller was 54,857 bytes (`1371b7a16bc8…`).

| Caller and input | Earlier peak KiB | Revised peak KiB | Guest exit |
| --- | ---: | ---: | ---: |
| UTF-8, 16,384 spaces | 166,912 | 141,824 | 1 |
| Full lexical validation, 8,192 spaces | 182,424 | 157,016 | 1 |
| Full lexical validation, 16,384 spaces | 361,368 | 310,616 | 1 |
| Full lexical validation, 8,192 bytes with first byte FF | 32,308 | 31,320 | 0 |
| Full lexical validation, 8,192 bytes with last byte FF | 86,424 | 73,240 | 0 |

The last two inputs have identical lengths and fail in the UTF-8 pass. Moving
the invalid byte to the end exercises more state transfers before returning.
Live Epsilon bindings are released during those transfers, while the generated
Gamma program advances its pair allocation pointer on every allocation.
[State storage](../../../bootstrap/epsilon/compiler/runtime/storage.delta) · [Gamma pair allocation](../../../bootstrap/gamma/compiler/compiler.gamma)
