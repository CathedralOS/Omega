# Compiled VM experiment

This route removes Gamma interpretation after building a Gamma compiler from
source. [`../../../bootstrap/gamma/compiler/compiler.gamma`](../../../bootstrap/gamma/compiler/compiler.gamma)
and [`../../../bootstrap/gamma/compiler/frontend.gamma`](../../../bootstrap/gamma/compiler/frontend.gamma),
paired with the [`Alpha backend`](../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma),
compile Gamma to standalone Alpha tapes. Their first target is the Gamma-written
Delta compiler, which builds the Delta-written Epsilon evaluator; compiling that
Gamma output to an Alpha tape runs the Epsilon-written bootstrap compiler. This
experiment does not select a final route.

Cold construction starts from the checked-in native
[Alpha seed](../../../bootstrap/alpha/README.md), the trusted
[Beta compiler tape](../../../bootstrap/beta/AUDIT.md), and the host OS. It
stamps that tape into Alpha, rebuilds Beta from source, and uses the rebuilt
Beta to build the Gamma evaluator from source; both tapes must match their
pinned hashes byte for byte. The Gamma evaluator then compiles the Gamma
compiler source to produce `compiler0`, and two self-rebuilds must produce three
identical tapes. Rebuilding Beta checks the trusted seed—it does not derive the
initial Beta tape from nothing.

## Run

From the repository root on Linux x86-64, build the Alpha-tape Gamma compiler
into a fresh directory:

```sh
tests/bootstrap/linux_x86_64/bootstrap --alpha . /tmp/omega-gamma-alpha
/tmp/omega-gamma-alpha/gamma-compiler < source.gamma > program.tape
```

The native driver feeds the seed and each rebuilt compiler directly.
[Linux construction and inputs](../../../tests/bootstrap/linux_x86_64/README.md)

### Run the public Omega lexer on Alpha

The public Omega lexer fits inside the audited Linux x86-64 Alpha seed thanks to
two independent changes measured on the same 58,733-byte Epsilon program: the
Epsilon compiler shares exit/trap/internal outcome handling, and the Gamma Alpha
backend shares evaluation-stack push and pop helpers.

| Epsilon emission | Gamma source bytes | Original Gamma backend | Compact Gamma backend |
| --- | ---: | ---: | ---: |
| Original | 2,827,892 | 32,158,739 bytes of calculated layout; refused | 15,449,892-byte tape |
| Shared outcome handling | 1,594,506 | 15,120,299-byte tape | **7,342,855-byte tape** |

Each emitted tape ran the 148-byte batch and returned the expected 465 bytes
across all 23 cases (including Epsilon exit 42), matching both the evaluator and
the native binary. The smallest tape leaves 9,434,357 bytes free in the seed.
[Lexer cases and expected bytes](../../../tests/bootstrap/independent/epsilon/lexer_scan_test/)

A cold run copied only `bootstrap/` into a new tree and ran the Linux launcher
with an empty `PATH`. From the seed it built the native Gamma, Delta, and
Epsilon compilers; a packer read the Epsilon compiler's source and runtime lists,
the compiled Epsilon program ran with its standard entry, and the cold Gamma
compiler built the Alpha-targeting compiler that emitted the 7,342,855-byte tape.
Stamping that tape reproduced the 465-byte output.
[Source lists and commands](../../../bootstrap/epsilon/compiler/README.md)

The old encoding inlined a 69-byte push at 209,820 sites and a 32-byte pop at
179,121 sites. The Alpha backend now calls three leaf helpers via nine-byte
Alpha calls: one pushes the word and tag (checking frame bounds first), and two
pop into the left or right operand register pair. Each helper returns before any
source call, tail jump, or next stack op, adding at most one temporary return
address above active Gamma calls. Native code still inlines these ops.
[Alpha assembler](../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma)

| Public lexer artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Original Gamma input to either backend | 2,827,892 | `fa5dedc6e8b95c533ae9208d0c9fcc7d07fc98b20c29c199ccd4f6efe2c4e0b7` |
| Compact backend, original Epsilon emission | 15,449,892 | `983501625a9d9fe4458d0386ff0808ecfca172c0831e0ed9dbb65d963f1f4ddf` |
| Gamma input with shared outcome handling | 1,594,506 | `267f3b49246d8593e9fc467bee36bc3b82715dedb3e3e397e7757e02234cd8d3` |
| Original backend, shared Epsilon outcomes | 15,120,299 | `c0cf4b55c846f46910f32ed5061416e68b66916e4e500acc09c13496721c50d6` |
| Compact backend, shared Epsilon outcomes | 7,342,855 | `f445ec71096c3be69d78a00aba2402130f196998248e977466865fcc924e5e30` |
| Lexer output | 465 | `7d7a561d217ec1ce599a203fb8290b907c2582883c98dc71541c5bd0633f31aa` |

From the trusted Beta tape, the launcher built the 227,471-byte Gamma compiler
tape and reproduced it twice (`76d58ec432aa1f0d2e1c4471f5a99a7240ea900af672722bcde317f4e32cfca2`),
passing all 47 portable Gamma checks. At 131,072 active source calls it wrote
both expected bytes; one more call returned 250 with empty output. The 17-case
string scanner also ran on Alpha in 4,025,521 tape bytes.

To rebuild this lexer from Epsilon and run its checks, execute
`omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg && build/successor-cli/omega-program --compile-epsilon`.
Outputs go under `build/independent-successors/compiled-epsilon/`.

### Running the whole Omega constructor on one tape

The cold launcher used the Gamma evaluator to compile the 43,315-byte
Alpha-targeting compiler source (`afee5b7c75679386d30e483d4a627aeeca617f9c3de2dd637adc0474277cc007`)
into a 207,681-byte tape; two self-rebuilds produced three identical tapes
(`c3274d349b53511e4a8bcd8624927d1d2aee3052f1212ed113234255f650f7e1`).

A seed-built Linux binary of the Gamma-to-Alpha compiler assembled the
25,733,081-byte Gamma constructor from `bcf71f0bbfc` into an 11,976,860-byte
packed tape (`172bd421b5c2cf334a7a5688c843e1e9dc24cefe11d7bb2b25a9d514ad17d491`),
whose uncompressed instructions span 57,004,893 bytes. The stamped tape begins
with a 340-byte Alpha decoder and a 3,840-byte dictionary run directly by the
seed; smaller programs stay uncompressed. The Alpha backend grew from 3,681 to
11,814 bytes, total compiler source grew from 35,082 to 43,315 bytes, and its
tape grew from 176,772 to 207,681 bytes. Old and new compilers still emitted the
same tape for the old source at `980fa9c6a6c`
(`940396e8eb92b1599996a5b1d9ad1df3bf04b5d6e9ceae10a984de0472d4f4c8`). Running the
final constructor on the Gamma interpreter avoids this packing step.

On the seed, the packed constructor compiled a 111-byte Omega package to the
expected 22-byte Alpha tape (`25c789ed6ce473847a1dc82854aad7b59d3ff336d4ed73a64a56c540b5d78384`),
which exited 42. On the 828-byte two-package wire decoder it emitted a
1,607-byte tape (`f5ac1bf6ddc9158a4164a644c9342f73cc6c6698c93773e32dfe035176e3a371`)
that exited 42 with empty stdout/stderr; removing the dependency edge returned
guest exit 1 at byte 11, and appending a byte returned framing refusal 3.
[Same package on original Gamma](../../../tests/bootstrap/independent/WHOLE_REQUEST.md#running-the-compiled-omega-constructor-as-gamma-on-the-seed)

For large programs, the compiler picks up to 240 instructions seen twice among
the first 4,096 and encodes each as one byte. Tokens 1–11 introduce that many
literal instruction bytes; tokens 16–255 select a 16-byte dictionary entry whose
first byte is the instruction length. Only the compiler builds the dictionary.
The seed unpacks bytes into `[0x28000000, 0x30000000)` (between the output
buffer and pair heap), checking stream end, dictionary indexes, copy lengths,
and destination end before restoring registers and jumping to the code.

The compiler relocates branches and calls for this range without altering
literal integers (even integers matching an old branch address). Independent
expansion matched the original instructions with the exact base offset added to
all 3,484,036 branch and call targets. The encoded tape must still fit the
16 MiB stamp limit, and source validation still checks every function (including
unused ones) before output.
[Alpha encoder and decoder](../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma) ·
[Seed instructions](../../../bootstrap/alpha/SEMANTICS.md#5-transition-rules)

To build and test the constructor with the Alpha launcher using `omega.gamma`
and a fresh output directory:

```sh
tests/bootstrap/linux_x86_64/bootstrap --alpha . /tmp/omega-packed-alpha /path/to/omega.gamma
omega build --build-dir /tmp/product-wire tests/bootstrap/independent/product/product_wire/cli/build.omg
/tmp/product-wire/omega-program /tmp/omega-packed-wire --constructor /tmp/omega-packed-alpha/program
```

To test packed output without building the full Omega constructor, build and run
`tests/bootstrap/compiled_vm/source_test/build.omg` with `--compiler-only --large-alpha`.
It compiles 700 unused arithmetic definitions and a forward call (21,467,587
expanded bytes packed into 5,030,606 bytes), verifying byte output, guest
refusal, an arithmetic trap, and rejection of an invalid call in the last
declaration.
[Source](../../../tests/bootstrap/compiled_vm/source_test/main.omg) ·
[Whole-constructor input](../../../tests/bootstrap/independent/WHOLE_REQUEST.md)

#### Building the packed constructor entirely on Alpha

At `c6d64f0f3c4`, Alpha-hosted Epsilon and Delta compilers translated the
899,962-byte Epsilon-written Omega compiler into 26,354,274 bytes of Gamma, and
the `770c184573c` Gamma-to-Alpha compiler assembled it on the seed. All three
compiler generations matched byte for byte (207,681 bytes from 43,315 source
bytes), while the shell launcher only stamped tapes and wired files.
[Reproduce the Epsilon and Delta stages](../../../tests/bootstrap/independent/WHOLE_REQUEST.md#running-the-compiled-omega-constructor-as-gamma-on-the-seed)

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Gamma compiler tape, all three generations | 207,681 | `c3274d349b53511e4a8bcd8624927d1d2aee3052f1212ed113234255f650f7e1` |
| Alpha-produced Gamma input | 26,354,274 | `215cd20cbc51fcdff281fb1075c474fc0afe3f4d1b89d141c18a974da6cd19cd` |
| Packed constructor tape | 12,074,120 | `c5d2041b9e8ecc5bb39fd008f5a13d1973c9dd46ae39c24370ec92229bd6d694` |

Final assembly used 1,412.64 CPU seconds and 4,888,848 KiB peak RSS. The
independent reader expanded 58,526,320 instruction bytes and rebased 3,574,727
jump/call targets (`90b2236bc647b67539ed0a54db989c53bbec621168a3bf726481ff3431ff7be1`).

The packed constructor produced the same 22-byte tape on the 111-byte Omega
package and the same 1,607-byte tape
(`f5ac1bf6ddc9158a4164a644c9342f73cc6c6698c93773e32dfe035176e3a371`) on the
828-byte wire decoder; both exited 42 with empty output. Removing the wire
dependency returned guest exit 1 at byte 11, and appending a byte returned the
five-byte framing refusal (guest exit 3).

#### Comparing the same constructor on Alpha and Linux

At `980fa9c6a6c`, the Epsilon-written Omega compiler added typed forward-call
parameters and qualified sum cases in transition result arms. Packing its
manifest with the construction entry yielded 934,574 source bytes; seed-built
Linux tools generated the Gamma input, and both Alpha and Linux backends
assembled it.
[Compiler manifest](https://github.com/CathedralOS/Omega/blob/980fa9c6a6c/bootstrap/omega/compiler/omega_compiler.epsilon.sources) ·
[Construction entry](../../../bootstrap/omega/construct_omega.epsilon)

| Artifact | Bytes | SHA-256 |
| --- | ---: | --- |
| Epsilon constructor source | 934,574 | `9384d52f1fafbb94c2c4229e3ddc4ea4d5d6ede68f30f0615c6ea1ede4490611` |
| Generated Gamma source for both targets | 26,574,759 | `5452dfddad14b49a8451a0e080cb237723d5268f1a78394b58d164628ee173f1` |
| Packed Alpha tape | 12,359,478 | `554b7ee19a07cfe50a6d8eed1cfc56911768553b1a19c7c2c6080047d63f88c3` |
| Linux x86-64 executable | 56,615,863 | `2fe8ba0c5e1fa254c2c83e673c3f7495f4e673cfc5fc4fe8cde52593c981bdfe` |

The tape reader expanded 58,805,184 bytes and rebased 3,596,175 jump/call
targets to base zero (`a6c236eb3db6002e3622b4b987f32cdf808bb6c525338882c098e857fcf77577`).
On the 111-byte package, the Alpha seed and Linux executable emitted identical
27-byte output (including the 22-byte tape
`25c789ed6ce473847a1dc82854aad7b59d3ff336d4ed73a64a56c540b5d78384`), which exited
42 with empty output. On the trailing-byte wire package, Alpha returned the
exact five-byte guest exit 3.

#### Checking the expanded instructions

The hosted Omega reader validates instruction widths, subtracts the code base
from absolute jump/call targets, writes ordinary Alpha bytes to stdout, and
prints expanded byte and rebased-target counts to stderr. Any nonzero exit means
validation failed and partial stdout must be discarded. The seed-only compiler
test keeps an independent Python reader so it needs no hosted Omega compiler.

Build the inspector once from the repository root, pipe a packed tape into it,
and hash the output on success:

```sh
inspector_dir=$(mktemp -d)
omega build --target linux_x86_64 --build-dir "$inspector_dir" \
  --build-input build.omg --build-input main.omg --build-input input.omg \
  --build-input instruction.omg --build-input dictionary.omg --build-input stream.omg \
  tests/bootstrap/compiled_vm/packed_tape/build.omg
inspector="$inspector_dir/omega-program"
"$inspector" </tmp/omega-packed-alpha/program.tape >"$inspector_dir/ordinary.alpha" && \
  sha256sum "$inspector_dir/ordinary.alpha"
```

Build and run `tests/bootstrap/compiled_vm/packed_tape/tests/build.omg` passing
`"$inspector"` to test every opcode, relocated operands, malformed inputs, and
mismatches.

The 11,976,860-byte historical tape expanded to 57,004,893 bytes with 3,484,036
targets (`bc0af6bd305ffc11ab70a416de08811e849a2ddefdb54525472e425ec9fdf66a`).

To diff every instruction against a straight assembly at address zero, create a
temporary Alpha backend copy that outputs the uncompressed list for the same
Gamma file:

```sh
audit_dir=$(mktemp -d)
cat bootstrap/gamma/compiler/compiler.gamma bootstrap/gamma/compiler/alpha/alpha_backend.gamma |
  awk '/^\(def i_publish \(\(fields Int\) \(size Int\) \(labels Int\)\) Int/{ print; print "  (i_output fields size labels size))"; exit } { print }' \
  > "$audit_dir/measure.gamma"
tests/bootstrap/linux_x86_64/bootstrap . "$audit_dir/native" "$audit_dir/measure.gamma" /path/to/omega.gamma
omega build --target linux_x86_64 --build-dir "$audit_dir/packed_cli" tests/bootstrap/compiled_vm/packed_tape_cli/build.omg
"$audit_dir/packed_cli/omega-program" --inspector "$inspector" \
  /tmp/omega-packed-alpha/program.tape "$audit_dir/native/producer.output"
```

<a id="can-the-whole-omega-constructor-fit-in-alpha"></a>

### Earlier single-tape size limits

At `43e334bc2b0`, the 27,177,694-byte Gamma constructor
(`b2160c526041d7d695bbe133f0ef4cb9d3b2f403a5cf901e0b9cd625e5f9454f`) exceeded the
seed's **16,777,212-byte tape limit**. Its 245,493 `pair` expressions alone took
**35,350,992 bytes** (117 bytes for heap check, store, and tagging plus three
9-byte stack-helper calls). The Linux-hosted Alpha compiler emitted 750 bytes
for `(def main () Int 0)` and 923 bytes for `(def main () Int (pair 0 0))` (the
173-byte difference includes one 29-byte literal).
[Alpha backend](../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma)

To reproduce that lower bound (the file has no character literals after stripping
comments):

```sh
pairs=$(sed 's/;.*//' "$OMEGA_GAMMA" | grep -oE '\([[:space:]]*pair([[:space:]]|\))' | wc -l)
echo "$pairs $((pairs * 144))"
```

Summing instruction widths across all 7,768 definitions gave a **calculated
layout of 125,445,123 bytes** (matching emitted test, Delta, and Epsilon tapes
of 16,422, 638,297, and 3,798,810 bytes). The backend checks the limit before
writing: on the Linux seed, a 16,777,212-byte tape exited 42, while setting its
length word to 16,777,213 triggered `SIGILL` before the first instruction with
empty output. [Seed loader](../../../bootstrap/alpha/alpha_x64_linux.s)

Built natively on Linux, that same Gamma constructor accepted an 828-byte linked
Omega request and emitted a 1,607-byte Alpha tape
(`f5ac1bf6ddc9158a4164a644c9342f73cc6c6698c93773e32dfe035176e3a371`) that exited
42 on the seed with empty output.

### Sharing Alpha pair allocation

At #4577, the Alpha backend emitted the 117-byte pair allocator once with a
one-byte return and called it from each `pair` site (9 bytes). It popped both
operands and pushed the result at the call site, keeping one return address per
helper. Tapes with `N` pair sites changed by `118 - 108 × N` bytes.

| Gamma program | Pair sites | Old tape bytes | New tape bytes |
| --- | ---: | ---: | ---: |
| Delta compiler | 260 | 638,297 | 610,335 |
| Epsilon evaluator | 2,492 | 3,798,810 | 3,529,792 |
| Public Omega lexer (original Gamma input above) | 27,626 | 15,449,892 | 12,466,402 |

The 12,466,402-byte lexer tape
(`37a9e1d5cfa497496f6fbfb70437ef93abd1ffd43d4063b74f14a42c87fab92f`) reproduced
the same 465 bytes across all 23 cases on the seed.

On the frozen constructor, calculated layout dropped from 125,445,123 to
**98,931,997 bytes**—still above the seed limit because its 245,493 `pair` sites
(36 bytes each) and 221,110 `second` sites (63 bytes each) alone needed
22,767,678 bytes before operands.

Three cold Gamma compiler generations produced identical 208,153-byte tapes
(`4bf3d6225a5bb8639ae773ed53ac022762915ddccdcd94a9ecb25dd15ef4673d`), matched by
Linux, passing 34 Gamma tests and 16 rejections. Pair allocation succeeded at
the last allowed call frame and returned 250 with empty output one frame deeper;
the Epsilon evaluator matched seven wire tests (including stdin and guest traps).

### Pair projections and frame slots on Alpha

On the #4558 public Omega lexer, sharing all three pair operations (`pair`,
`first`, `second`) plus tagged frame-slot loads and stores shrank the tape again:

| Alpha backend on the same 1,575,418-byte Gamma source | Published tape bytes |
| --- | ---: |
| Shared pair allocation (#4577) | 5,970,717 |
| Single call for `pair`, `first` and `second` | 4,650,419 |
| Also share tagged frame-slot loads and stores | **3,718,385** |

Every tape reproduced the 465-byte lexer result on the seed (final tape SHA-256
`536bf79af57a78bb2cf5872a987e5d08a50a0f1694ac3085d74136681b811ea6`). Pair helpers
pop operands, allocate or check the pair, and tail-jump to stack push so it
returns directly to the caller. Frame-slot helpers take a byte offset in
register 10 and load/store both value and tag. Emitting the shared routines grew
`(def main () Int 0)` from 868 to 1,129 bytes.
[Alpha assembler](../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma)

On the frozen 27,177,694-byte constructor, calculated layout fell from
98,931,997 to 74,702,984 bytes (pair ops) and then to **60,276,870 bytes**
(frame slots). Even if every literal, pair op, and local read/binding took a
single nine-byte call, those 1,904,960 sites alone would need 17,144,640 bytes—
above the 16,777,212-byte seed limit without smaller encodings or multi-op
calls.

Cold builds with empty `PATH` produced three identical 178,112-byte Gamma
compiler tapes (`4f56a6e5b1004595c91dc89120c3d5f266d679168e0ed169ee42b4f46252e1a2`),
matching Linux, passing both projections at max call depth and preserving tagged
local reads after a 258-argument tail call.

The Alpha-hosted Epsilon evaluator also interpreted the 58,917-byte #4558 lexer
directly from the same 726,582-byte evaluator Gamma source:

| Alpha backend | Evaluator tape bytes | Emit CPU seconds | Emit peak KiB | Run lexer CPU seconds | Run lexer peak KiB |
| --- | ---: | ---: | ---: | ---: | ---: |
| Shared allocation (#4577) | 3,529,792 | 10.63 | 236,540 | 31.91 | 52,796 |
| Shared pair operations and frame slots | 2,267,080 | 8.70 | 192,528 | 17.41 | 52,028 |

It also ran the live 58,127-byte lexer from `0a0b233a152` in 21.05 CPU seconds
(52,220 KiB peak RSS), matching all 23 cases and error offsets with 465-byte
SHA-256 `7d7a561d217ec1ce599a203fb8290b907c2582883c98dc71541c5bd0633f31aa`.
[Lexer source and cases](../../../tests/bootstrap/independent/epsilon/lexer_scan_test/)

### Compile the product wire decoder through Epsilon on Alpha

The Alpha-hosted Epsilon evaluator ran the 873,205-byte Omega compiler program
to compile a two-package Omega app whose 323-byte `wire/codec.omg` decoded zero,
mixed bytes, and all-ones. The caller's 1,607-byte Alpha tape exited 42 with
empty output on the seed; removing the dependency edge returned Exit 1 at byte
11 (the caller's import).
[Product codec](../../../source/foundation/wire/codec.omg) · [Caller](../../../tests/bootstrap/conformance/omega/wire_word.omg)

The constructor and source list came from `d3a79047ce09` (#4542; constructor
SHA-256 `8bdbb90999c6b62a04754a3d452966b4903af74179fbc113fdc910a628d27401`),
reproducing both EEREQs and evaluator digest
`7b214d058c086ffcf5e5481e5dd08e4e6f47275ae07a4cb2cb6b4d26764b1bae`. At
`d00a570048e` (#4589), emitting the 2,267,080-byte evaluator tape took 8.70 CPU
seconds (192,528 KiB peak RSS). Timings below start at evaluator launch:

| Omega input | EEREQ bytes | EEREQ SHA-256 | CPU seconds | Peak KiB |
| --- | ---: | --- | ---: | ---: |
| Linked, 828 bytes | 874,085 | `83cdc63dfcecb7470adf783c2d4ddf6113ef0e17264d1b3f283626177de16fd8` | 866.64 | 1,576,788 |
| Missing edge, 808 bytes | 874,065 | `c6bf88ab9e069e7275e5da6f21b075805ccf9183dfeb9a7c9f4b75ad13e6507a` | 705.31 | 1,195,000 |

The linked tape matched
`f5ac1bf6ddc9158a4164a644c9342f73cc6c6698c93773e32dfe035176e3a371`, and the
missing-edge output was `00010000000b000000`—both identical to the frozen
Linux-native constructor (`ccc6eb867203f3250e9025e8f616d07e8b2253582b34499201ffe9e4ce4cb21b`).
[Wire test and earlier Linux results](../../../tests/bootstrap/independent/WHOLE_REQUEST.md#product-wire-package-through-the-construction-entry)

### Compare a production request operation across evaluator hosts

The [Request.clear test](../../../tests/bootstrap/independent/product/request_clear/)
uses the original `Request` type and `clear` machine, now preserved in
[the request fixture](../../../tests/bootstrap/independent/fixtures/prototype/request.omg).
Its caller sets both metadata words and the last byte of the 64 KiB buffer,
calls `clear`, verifies both words are zero, and returns that last byte as exit
code.

Build the Linux and Alpha Epsilon evaluators from the same Delta request and
compare them:
[Linux construction](../../../tests/bootstrap/linux_x86_64/README.md#run-the-compiled-alpha-tape-route)

```sh
omega build --build-dir /tmp/request-clear tests/bootstrap/independent/product/request_clear/cli/build.omg
/tmp/request-clear/omega-program /tmp/omega-epsilon/successor \
    --compare-with /tmp/omega-epsilon-alpha/successor --timeout 1200
```

The script sends one sealed request to both evaluators, compares every output
byte, and runs the resulting Alpha tape expecting exit 42 with empty output
(timeout applies per evaluator).

At `e488ba404bf` on Linux x86-64, the launcher built the Alpha-hosted evaluator
in 192.870 seconds. All three Gamma compiler tapes matched, Delta emitted the
same 726,601-byte Gamma source (`1d3a700d970acda04ee4699c19bf03a3654eb481a46755399d0daf759fe030af`)
as the native route, and Alpha compiled it to a 7,844,855-byte tape.

| Epsilon evaluator | Executable SHA-256 | Elapsed for the same request |
| --- | --- | ---: |
| Freshly seed-built Alpha host | `fefb42b13bf9ba1a3eb87e7d810f9441d2f73ed0119544438eb910db33c7bace` | 664.705 s |
| Reused native Linux host | `80226b25de03c6608638a1c6a35f4d0fcbc23a3dd1445aa474fb9a34194907f8` | 118.177 s |

On the same 842,218-byte request (`3f534a4a2c566fae357899a4fbb15994314bac581e278a5d1b5b717779a946a8`),
both evaluators emitted the identical 1,355-byte output
(`e267db6d2e9b3a39e3cb1207452ce08d74345037892aa723ba162c160c021b45`), whose
1,350-byte Alpha program exited 42 with empty output. With the 845,978-byte
checked-word-arithmetic compiler (848,897-byte request
`8f344dc65c26b3bbc388acb53ed32085ec942160f8fc3809f0ec03f16bcfc928`), both again
emitted that exact 1,355-byte output. Timings are single shared-host runs, and
staging/decoding are tested separately.

The [whole construction input](../../../tests/bootstrap/independent/WHOLE_REQUEST.md)
tests all product sources and sealed input.

### Stage and read a byte with the native Omega constructor

Pass a compiled constructor binary to test the full request storage unit
(`main.omg` plus unchanged `request.omg` in one package):

```sh
omega build --build-dir /tmp/request-clear tests/bootstrap/independent/product/request_clear/cli/build.omg
/tmp/request-clear/omega-program --staging-constructor /path/to/constructor --timeout 1800
```

The caller stages 42 and reads byte 0. Reading byte 1 triggers an Alpha Trap
(Linux SIGILL); staging `true` fails at compile time at that token (arena byte
143 on the 2,082-byte unit; both runnable cases emitted 2,071-byte tapes). A
fourth caller starts at capacity (65,536) and checks that staging one more byte
advances `observed` to 65,537 while keeping `length` at 65,536 and preserving
the last stored byte.

The Linux x86-64 constructor from `807099e8790` (883,526-byte Epsilon source
`6fcc6d17e45ab53205f964f16cbfb0d21591812339fa411ff773c46b6ed13031`, compiled with
PR #4584 `d7b67e70954` into a 55,348,424-byte ELF
`381c4b2bc372ac0f0e23ad001a3e89f541cb6f80cc434934ab1f8912105ac175`) compiled the
2,082-byte request unit (`bdc293370165c8cc6b92de1e17e77d261956f2a70bc6683e276dc47f15dde4c1`).
[Build a native constructor](../../../tests/bootstrap/independent/WHOLE_REQUEST.md#build-from-the-seed)

For `stage-first` (2,382-byte packet
`b355eff899789463165edc9a2188016808eb1aa3d27b41d19793a140ec1a2cfb`), it emitted
2,076 bytes (`42ce29ec6fd6873db56be0da0599f1b7d26e563e529f58d4e8ba34cce5e2a2ec`;
2,071-byte tape `955589ac5af9b1a49df301d6f0953e6cb03b20e6208476a0de2815b82e214c27`)
that exited 42 with empty output on the Alpha seed. Changing `42` to `true`
(2,384-byte packet `a03975bc9eed13c327c855ec3622816d1b198de029fb0b97c66142215ce40717`)
returned `00010000008f000000` (rejection at byte 143, the start of `true`). The
independent Epsilon model matched both outputs byte for byte.

| Native constructor input | CPU seconds | Peak RSS (KiB) |
| --- | ---: | ---: |
| Stage and read 42 | 96.75 | 2,323,252 |
| Stage a Boolean | 91.88 | 1,908,136 |

## Host checks

On a host that runs the Alpha seed, compiled Omega binaries and shell drive
the differential tests. The [Gamma compiler package](../../../tests/bootstrap/compiled_vm/gamma/cli/build.omg)
provides an independent comparator and the `--accelerated` dev mode.

```sh
# Build the two test runners:
omega build --build-dir build/source-test-bin tests/bootstrap/compiled_vm/source_test/build.omg
omega build --build-dir build/compiled-vm-bin tests/bootstrap/compiled_vm/test/build.omg

# Seed construction, compiler fixed point, Delta/Epsilon, and an Omega program.
build/source-test-bin/omega-program --omega

# Recheck construction/rebuilds/controls without repeating larger customers.
build/source-test-bin/omega-program --compiler-only

# Explicit host-compiler-assisted development construction of the same compiler.
build/source-test-bin/omega-program --accelerated --omega

# Native differential controls and the real Delta Bytes compiler customer.
build/compiled-vm-bin/omega-program

# Also construct the complete Epsilon evaluator and run its Console boundary.
build/compiled-vm-bin/omega-program --epsilon

# Also feed the complete bootstrap compiler its existing Omega fixture.
build/compiled-vm-bin/omega-program --omega --omega-timeout 1800

# Exercise the existing changed-source, rejection, and reset customer too.
build/compiled-vm-bin/omega-program --omega-controls --omega-timeout 1800
```

Outputs go to ignored `build/source-gamma-reference/`,
`build/source-gamma-accelerated/`, and `build/compiled-vm/`. Adding `--seconds N`
to `compiled_vm/source_test` sets a watchdog timeout (default waits to completion). Rejected source must exit
249 with empty output; any other failure fails the test.

Tests reuse the standard closure packer, hash checks, and seed stamper. Host
scripts only frame inputs and compare outputs—all Gamma, Delta, Epsilon, and
Omega code runs in generated tapes or the reference evaluator. Timeouts never
count as language results.

The Gamma compiler writes raw Alpha code; stamp it with
[`seed_env.sh`](../../../tools/bootstrap/alpha/seed_env.sh). Stamped programs
read only sealed stdin (without the Gamma evaluator's four-byte length prefix).
Failed builds leave existing outputs untouched; valid builds replace them
atomically.

## Meaning and storage

[`../../../bootstrap/2_gamma/LANGUAGE.md`](../../../bootstrap/gamma/LANGUAGE.md)
defines Gamma. The compiler validates every function and branch before emitting
code. It supports wrapping words, checked scalars, immutable pairs, sequential
grouped bindings, mutually recursive functions, proper tail calls, sealed byte
input, and atomic buffered output. Primitive names work as ordinary bindings
while list heads keep primitive meanings; numeric and character tokens are
literals, not names. The reserved application declaration must take zero args
and cannot be called as a user function. Invalid source fails compilation.

Each value is a word plus an unforgeable scalar/pair tag; pairs take four words.
Frames store arguments, saved caller frame pointer, and lexical slots, followed
by expression temporaries. Non-tail calls use Alpha's return stack; tail calls
evaluate arguments, overwrite the old frame, restore the caller frame pointer,
and jump directly without growing call depth (even across arities). Pair
allocation is bump-only with no GC.

The generated runtime splits Alpha's 128 GiB address space into disjoint regions:

| Region | Half-open address range | Boundary behavior |
| --- | --- | --- |
| Code | `0 .. 0x1000000` | Tape limited to the seed's 16 MiB hole minus its length word |
| Frames and temporaries | `0x02000000 .. 0x08000000` | Check every push and frame reservation |
| Alpha return stack | `0x0feffff8 .. 0x10000000` | At most 131,072 active source calls plus one runtime helper (1,048,584 bytes), above the frame region |
| Sealed input | `0x10000000 .. 0x18300000` | Check ingestion and every source read |
| Buffered output | `0x20000000 .. 0x28000000` | Check every append; flush only after valid main result |
| Expanded code (packed tape only) | `0x28000000 .. 0x30000000` | The decoder checks each copy and verifies the final length |
| Immutable pairs | `0x30000000 .. 0x2000000000` | Check every 32-byte allocation |

Program traps exit 2; storage limits exit 3. Application traps and
frame/heap/input/output overflows exit 249/250/252/253/254. Pair handles cannot
be forged via arithmetic or input, and scalar ops reject tagged pairs. These
bounds are this backend's profile, not the reference evaluator's; physical RAM
remains a host dependency.

## Evidence and remaining work

At base `c930a0075d7` on Linux x86-64, `--epsilon` passed 30 differential tests
and 15 source rejections (100,001 tail swaps, mixed-arity and pair tail calls,
caller-frame preservation, tag traps, division overflow, lexical errors, and
atomic output), plus nine storage-boundary tests under a reduced profile and a
CLI refusal check preserving existing output.

The 147,840-byte Delta compiler produced a 1,184,046-byte Alpha tape that
compiled a Delta Bytes duplicator to a 3,082-byte Gamma file matching the
reference evaluator; compiling that file to Alpha duplicated empty, ASCII, and
all-byte inputs.

Compiled Delta rebuilt the pinned 729,060-byte canonical Epsilon evaluator
(`bec9011e5216557a59ba701ac2a4112774e5f48240c729b95ffc8297f704c368`) in 11–17s
(contended, not benchmarked), which compiled to 7,876,070 Alpha bytes and passed
Console exit, stdin, trap-with-stdout, refusal, and malformed-envelope tests.

On the 622,933-byte request (`6386d0d5729a320e73b9865809751ae2962865f4ebc1b3472f2e828de9ab7f76`),
compiled Delta produced the identical 721,484-byte Epsilon execution-adapter
output (`71a016f53f63501760e3a10632d86c9561aa0e8387b794b074d98ce98a823082`) in
8.708s vs 354.968s on the reference (uncontrolled runs).

Running the 591,392-byte bootstrap compiler plus OCREQ entry under compiled
Epsilon compiled the 180-byte Omega fixture to 50 Alpha bytes (exit 42, empty
output) in 95.329s under a 300s limit. No Omega self-rebuild is shown here.

The earlier `tests/bootstrap/conformance/omega/matrix/controls_b.epsilon` suite ran on
compiled Epsilon (575,227-byte compiler) in 159.692s, testing six bitwise/shift
cases, rejecting literal 256 with empty tape, and recompiling 42 (`C` + 22-byte
tape -> exit 42). Later review found those anonymous bitwise/shift forms invalid
in Omega; the current compiler (`f765c26d704c41552739e32fc592232edcf814f5d57ee3990e92660aacb6152f`)
rejects them, and its updated suite passed in 139.663s with the same reset tape.
Default Omega timeout is now 1,800s (`--omega-timeout` overrides it).

## Source compiler implementation and evidence

The frontend keeps immutable AST nodes and source spans, enforcing the 255-level
list-nesting limit with an explicit stack. Decimal words wrap modulo 2^64,
comments end at CR or LF, character literals check escapes, and all bytes
(including comments) are validated.

The backend collects declarations and parameter scopes, counts lexical slots,
and compiles with an explicit action stack, visiting every function and branch
(including dead code). Lowering emits target ops like `i_add` and `i_jeq`,
prepending little-endian fields; a backward pass records label distances from
code end in an AVL tree, checks capacity, patches jump targets, and emits bytes
in order. Name lookup compares source spans in lists.

Integer tags in `c_kind` identify keywords and primitives: `1=def`, `2=Int`,
`3=main`, `4=$application`, `5=if`, `6=let`, `7..11=+,-,*,/,%`, `12=eq`,
`13=lt`, `14=pair`, `15=read`, `16=write`, `17=first`, `18=second`, `19=input`;
other names stay spans. Labels 1–13 are runtime helpers, functions start at 100,
and remaining labels follow.

In the initial Alpha build, the two files totaled 33,329 bytes (851 lines;
33,330 bytes joined, `7b439ef26f2cb8a27bb9c0a2b4d5bfca6e7efeed0a5bdf9d798c04b65370b946`).
Cold construction on Linux took 62.362s and produced a 457,252-byte tape
(`71f6650f8201294e6654217f38fcd431fd8daaa233e0330c5da29e9819ad7e71`), matching
both self-rebuilds and Python, passing 32 differential tests and 15 rejections
(including a valid binder named `let`).

Downstream runs below used an earlier 31,890-byte version with decimal ASCII
constants (`584d3d94e903998defa96d417f65ff43a98630b55211c66a0ca01fa46287c79b`,
built in 62.386s); replacing them with character literals produced the identical
compiler tape.

That source-built compiler built the same Delta compiler tape (9.705s; emitted
the 3,082-byte Bytes output) and Epsilon evaluator tape (9.875s; passed Console
checks) as Python, and compiled the 180-byte Omega fixture via the 591,392-byte
bootstrap compiler in 105.255s (50-byte tape -> exit 42; contended timings).

Full Omega coverage and reproducible Omega self-rebuilds remain open—a Gamma
fixed point is not an Omega fixed point.

Run `tests/bootstrap/compiled_vm/source_test` with `--omega-values` to test
parameter, local, and call lowering and execute emitted tapes. The older
anonymous modulo/shift/bitwise results above are historical only; those forms
are now unsupported coverage refusals.

An earlier `--omega-values` run took 1,050.206s on Epsilon tape
`5f12d53066179df5e92929ab7a41933a2ed3c0234400d9c7b3cda8718a469c12` (601,461-byte
source `0465ac3c9ee18d7f59b62a4cf1ca7d8323a5c0324e9ac7f6fdeaea76cad64c32`),
passing 9 tapes and 30 rejections with reset.

Updated `controls`, `controls_c`, and `controls_d` passed with reset tapes
(603,476 bytes, `64f98ca7aff4e1f651a3a347ea4cc3f955d74795b50370d2eb0088fa43e75a36`,
exit 42), then hit an unsupported ungrouped terminal call in `controls_i`. After
fixing the parser to retain call expressions, unchanged `controls_i`, four
overload/duplicate rejections, a nested parameterized call, and reset passed in
420.248s (604,432 bytes, `601f5013b8ff23c35f934fe5da184ea85e10ed4af187b4439f609b29754adf41`;
tapes exited 42, 47, 43).

Restoring per-body diagnostic offsets after declaration census gave the
598,333-byte compiler (`0c402370392af73910cf6caa05b0198dd7ccf0820397e26b85367a1dfcec9f72`).
A focused early-body rejection checked offset 0 and empty output, then reset and
emitted exit 43 in 76.013s (600,677 bytes,
`20ffacd689a6712f78070ccde506f14a4abe5f9edaaa3f4f9189893b05a620ed`).

## Compiler-source lexer customer

`--omega-control` compiles and runs the real lexer identifier predicates
unchanged on the source-built Epsilon tape, using `as +Trapping` casts across
ASCII boundaries and high `u32` values.

The source-built test runs to completion by default (`--seconds` sets a limit;
dev mode `--omega-timeout` defaults to 7,200s). Extra tests check parallel
transfers, skipped looping Boolean operands, nested calls/comparisons, domain
casts, rejections, and compiler reuse.

An explicit-domain smoke run finished in 478.167s, emitting a 2,153-byte tape
(`58a5d2ff0e45242e9382c7f940fdfede2089742152d8bb747a61b633e7ccf0b7`) that exited
42 (644,808-byte Epsilon source
`449d795abd68930a95fc0f08ee190caa3bfb2519465851e96b693370f8a09b7a`, compiler
`7f0540c05d1c31033f3164dc1fb0c552d41ae2e57764451387c2618e47de46e3`, 1,341-byte
Omega input `d26ea6de810d23de785af5b4cfc9a7490b865431ddedf181b878343879268117`),
predating final crash-ceiling and visibility checks.

An earlier grouped run failed on a short-circuit call expression (Epsilon exit
12 after 1,114.986s) and omitted required domain casts; fixing the parser kept
expression context around nested calls without weakening the test.

A later run (653,357-byte source
`6863d967b67ff9311dd6f121348cb9e725e287bcfd325ce54c0d4e46b923c621`, compiler
`6459924a185619f637f16166b10b1f29e274692c3c4f7580fd7bc1e2032d22bf`) passed all 25
rejections (including crash-ceiling propagation) and six tapes exiting
`42, 42, 43, 44, 45, 46` (4,352-byte lexer input
`169002a5c460e9af180c4f3954fc28fd601132b131164483d459fe3cbda38c33`; 6,095-byte
tape `925bed6ed031e0d3ed5ddbb0c4f21fa2771cb7912e002c73755076784a924f59`), but was
still a **failed complete matrix**—its final case hit a missing transition
subject call path (Epsilon exit 90; 9,063-byte output
`4253b9bb07f6debeb0f1db968f55ce7fe699667aafc222be23b21708139f4bbe`; 2,644.870s
including ~208s paused for the 32 GiB host memory cap).

Separately, a 35-case parser suite reached `A` before stopping on a leading-`!1`
rejection (677,942-byte source
`7b0c364de404419b64eedc5f5b502635ede0a00af78ba62347756fa084e060cd`, 623.514s,
exit 2 + `A`). Routing statement-leading unary prefixes through the shared
expression parser fixed this.

The fixed parser and legacy batch passed in 2,011.789s: 37 parser and 65
compiler runs exited 0 with empty stderr (644,910-byte compiler
`5609861565dfbc77b8fb5586189f8dee2d490b267627b1bb9d35520ecbd682f7`, 686,637-byte
source `887c48bba803aeb7f08670a56c2eaf3b193b5b075d15864e57b497ac615fb5fd`, Git
`6710c426bccfff359e4f283d42d2e739c2547c6e`, 728-byte output
`b58537980b677917b92bbac2ca570ffc2c6aef1823086b955543c46d6880c44b`). All nine
tapes ran cleanly (43, 47, and seven 42 resets).

A final classification fix distinguishes unsupported visible global targets
(`Incomplete`) from missing targets (`Reject`). The 645,486-byte compiler
(`ec5caf34674af271f408e03bdbe77608b445c306956a0dc1064a41792141f377`) passed its
three-case check in 166.294s (647,792-byte source
`cd0bad694b6a6c4622c2dc8578b1faa2ae930ec0b647ed640038bf1523b7a299`, 22-byte tape
`5d6986842b024c50356357ef47eb431838ba94157e40091d2b998e7046db3373` -> exit 49),
now retained as the 26th refusal case.

## Records and scoped references toward SourceUnit

`--omega-storage` compiles and runs the real SourceId, SourceUnit, and
`source_unit_clear` declarations with a small caller. The compiler now supports
record storage, copy values, field writes, scoped shared/mutable reference
parameters, Unit completion, and a bounded default-domain solver
([compiler contract](../../../bootstrap/omega/compiler/README.md)). Adding
generic record/place support grew the compiler from 645,486 to 706,044 bytes
(+60,558 bytes, ~9.4%).

The first source-owned clear run took 234.069s (699,956-byte compiler
`de2a5daf3598b488d91fdd5581a29a9354bdacad974fd1e0c0d467345b32f236`, 702,129-byte
Epsilon source `3f153e4867db19bfe543e3881129061a798ff51b64fe62826823f73b7c1173cd`,
780-byte Omega program `dd163843c7ab778f828e1ae384a2bbb2e78fef125b036045b9c36ba70c6ed2d0`,
1,206-byte tape `9226c731f5b9ede9eab633ffd240f3f07b9fe7dfea50fa406676f6478c8eb1a6`
-> exit 42). It verified `clear`'s three field resets without yet checking
nonzero array elements.

A separate storage run passed in 698.231s (704,912-byte source
`5d505a3a9ba0b39e0887aad3810c4991141703082abb25be2737c29aec21e0cb`, 1,382-byte
output `73fe5a3f8a033b3a2d5bb5293a54805a97cc83ca7fedffa2e7dd0ce7ed8fff2e` matching
the independent dev model), running five tapes (exits 44, 45, 0, 2, 59) and 13
rejections on Epsilon tape
`5f12d53066179df5e92929ab7a41933a2ed3c0234400d9c7b3cda8718a469c12`.

Early failures caught parameter shadowing in Epsilon and an old scalar-only flag
check on `&mut SourceUnit` (byte 243), both fixed without changing the helper.
The Rust comparator separately rejected `SourceId { value: 77 as +Trapping }`
because its domain pass ignored expected field types—a Rust bug, not an implicit
cast rule.

On the 706,044-byte compiler
(`9f6abccac3ceab338541d78a77e912388146a51e3d60f0ebd326013cec670baa`), the dev
model finished the expanded storage suite in 19.222s (714,065-byte source
`77f05d47606f51828a04fc98e21999c13d540d15d7acfb0882b59684fe77d2e1`, 5,162-byte
output `abea3e5f8b8e983f909974ccbaee614979c531027682a942eb54fb0cfc64726d`), running
nine tapes (exits 42, 43, 44, 45, 46, 0, 2, 48, 59) and 16 rejections.

The 59-case parser suite passed on the source-built Epsilon binary in 2,396.104s
(744,089-byte source `b5c761c1711dbf9c210d5aab44fc4255c8e8bff85b787f79377ce4c1872df40c`
= compiler `9f6abccac3ceab338541d78a77e912388146a51e3d60f0ebd326013cec670baa` +
38,045-byte entry `50ec5053fd956e9291355246b64d741da8914130767538877e25599b33112385`,
output `000000000041` = Exit(0) + `A`, Git `d1ebbb8e459e879f296a0abbb95ed963934aee77`).
Final source-owned storage acceptance also passed on that exact revision in
1,750.770s, matching the 5,162-byte output above and all nine tapes.

The repaired Rust comparator
(`37b4f2188d46c0e12096a3dcfc6af629d124706d6c6050dacfb9a99bc6e61518`) later
accepted the unchanged 780-byte SourceUnit program through checked lowering and
CanonicalTerminalArtifact in 320.101s (independent front-end check only, not a
bootstrap stage).

The compiler joins `../../../bootstrap/gamma/compiler/compiler.gamma`,
`../../../bootstrap/gamma/compiler/frontend.gamma`, and
`../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma` in order;
`../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma` is an alternative
backend, not a separate stage. After splitting these files, cold construction of
the 33,605-byte source (`8cc6f6ce3d29ff38a7f94c48857ac6036f0fe09110a442087ebbbb98d48cee86`)
took 89.270s and produced a 458,402-byte tape
(`25b8c1875dd866f885654c5344a16153f3a434eff9555196657f5f0249ef1af1`), matching
both Alpha self-rebuilds and the native compiler, passing 32 semantic and 15
rejection tests.

## Explicit storage contracts through actual append/read helpers

The expanded storage suite compiles the real SourceUnit clear/append/read and
ModulePath append helpers. Their private helper contracts now state their
guarded upper bounds, and array-shell views give plain-byte access. The built
tape tests empty/final/full appends, missing reads, flags and bytes, ModulePath
capacity, and `clear`'s canary, while generic tests check disjoint vs
invalidating earlier-argument mutations.

The source-owned Epsilon run finished in 3411.948s, running all 13 emitted tapes
and 36 rejections/resets with zero partial output. Its 12,666-byte result
(`2cea12d28e8fad007802cac92f6c2838e387b387f9cbe22d68cbb1e627a5a7a6`) matched the
dev model (17.808s) byte for byte.

Identities: 749,173-byte compiler (`4b94fda7d672b3b27173077cdf57075824c0ecc6c56275338936a9c65b39a896`),
763,256-byte Epsilon suite (`ab66dc787783d86a11e9705352f1843efac5ffd77a9c1db7f7b217b66662d42c`),
3,729-byte Omega program (`1db5ce53884cb7e02bc4bb2968ff985875448425562eefd1eae47cabbfedaac4`),
6,099-byte tape (`03b0acfdf8ba67b365856bc7ac3667d841c27a1e0e4e843cc2c0242001bf8d93`),
reusing the 16,789,856-byte Epsilon binary (`09e43db0cfe48e8217fec1d571d5e8f9e5e15ed0ef29d4aea884d77acf473eab`)
from 617,354-byte source (`4a8c97f9ad8f3ef5bae6c2f9a1c72f3433405e6e79610169b03b03a74217fd8e`).

The compiler grew 34,773 bytes for requirement parsing, checked arrival bounds,
range mutation tracking, bounded addition, and safe incoming-reference transfer.
Record/enum arrays and broader features remain open for full self-hosting. A
103-case parser model run passed in 7.584s (not rerun natively). Later directory
relocation changed no source or runtime bytes; the model re-passed in 18.921s
with identical outputs, while the source-owned run keeps its pre-relocation
source record.

### Native Epsilon correspondence for the same storage customer

The source-built native Epsilon binary from
[PR2719](https://github.com/CathedralOS/Omega/pull/2719) (26,119,826 bytes,
`b1cc4441a52ec91feae60d958ada4c400122ce070a2ec66bdd8982c16bbfe2e0`, from the same
729,060-byte Gamma source `bec9011e5216557a59ba701ac2a4112774e5f48240c729b95ffc8297f704c368`)
ran the exact 767,037-byte PR2722 request
(`1bce7413e7085408fd052a0cb786ff08f3f2f99bee2e69e6a8a5f633e1a81048`) in 907.570s,
matching all 13 tapes and 36 rejections from the Alpha VM run byte for byte.

Both backends used monotonic 32-byte pair allocation without GC. A sample
observed 16,436,004 KiB RSS and 16,803,601,088 allocated pair bytes (final peak
RSS unrecorded). The 907.570s native and 3,411.948s VM timings were separate
shared-host runs, not controlled benchmarks. See [the independent peer](native.md)
for remaining native work.

## Actual UTF-8 decoder through checked arithmetic

The bootstrap compiler now builds `decode_scalar` with its SourceUnit
append/read dependencies. Its Alpha tape passes 28 UTF-8 cases (bad
continuations, overlong sequences, surrogates, truncation, and Unicode max).
Checked Trapping arithmetic preserves operand order and traps on
overflow/underflow; reference forwarding keeps argument borrows, and named value
variants replace numeric tags.

The reused native Epsilon binary ran four fresh processes to check all 13 tapes
(matching the model byte for byte: five Alpha SIGILL traps and eight normal
exits), 14 rejections, and the final reset. Batch 0 builds the full decoder;
batches 1–3 use small generic sources (batch 3 tests success, all rejections,
and reset in one compiler instance).

| Batch | Emitted artifacts | Native Epsilon seconds | Maximum child RSS (KiB) |
| --- | ---: | ---: | ---: |
| 0 | 1 | 970.332 | 21,031,988 |
| 1 | 7 | 165.265 | 3,502,628 |
| 2 | 3 | 324.005 | 6,488,740 |
| 3 | 2 | 153.049 | 3,270,436 |

Total native time was 1612.651s (shared-host runs, no interruptions). The dev
model passed in 46.762s, the storage model regression passed in 15.500s, and
identity/closure tests passed.

Checkpoint `8f27a2b7f65f4f8554a2a96d3c4fe014cbfd1408`: 764,081-byte compiler
(`2d7602e4e1e63822be65b950ccb4170c9dfddcc6de8344f9ab0729209133a681`), 775,834-byte
Epsilon suite (`8107bea7fa2f8c6370d706037f1cb2418d99493c1239a0201452c957320a9434`),
12,406-byte Omega source (`7f89108d7c2191eb7a932159dcec418943b37d672beef81843342787e45e01f8`),
31,279-byte decoder tape (`ea7052722e423ccd4f6133432482879dd725b6f878d896a649181028dcd92af8`).
Driver framing lives in [tests/bootstrap/compiled_vm/test/main.omg](../../../tests/bootstrap/compiled_vm/test/main.omg),
also exposed as `omega build --build-dir build/successor-cli tests/bootstrap/independent/native/successor_test/cli/build.omg && build/successor-cli/omega-program --omega-utf8 --seconds 14400`.

- Batch 0 observation: `169b7abb2b2e44dddb65606f27b3568ed40a6e8116c69e79ee230ae3ba404e58`.
- Batch 1 observation: `f9d78d1b0218c548e48a566feb882deba731ae6364c38a9516254f2d634cb1fb`.
- Batch 2 observation: `209d389076b3fc9dd63512d1b941a512c319cc5caa6ac8b03ce4e0fdb6db962d`.
- Batch 3 observation: `6cdc45313a524911f6d744ba70e0f2211811d3804cc72fa628cb935e79207c07`.

An earlier monolithic run on the 760,804-byte compiler
(`9b2ed3c5c7921e504f672324ca1b6510bf4be519d260d8506be369e1b79f8ece`) was stopped
gracefully at 1,387.703s near the 32 GiB host limit (32,207,012 KiB RSS, no OOM,
no output); that compiler later finished the isolated decoder batch in 933.007s
(21,028,664 KiB RSS). Separate processes cap cumulative validation memory but do
not guarantee larger single inputs will fit.

This update added 14,908 compiler bytes; unsupported indexed types return
coverage refusals without masking diagnosed source errors. Full modules, sums,
and Omega self-rebuilds remain open.

## Following an instruction through both assemblers

For register addition, shared lowering calls `i_add`. Alpha writes opcode 3 and
two register indexes in three bytes; Linux x86-64 loads both slots, emits
`48 01 d8` (`add rax,rbx`), and stores the result. Each field contributes its
byte width to label offsets, and jumps store label IDs until output.

For `(def main () Int 42)`, the input loop checks for EOF. At Alpha offset
`0x48`, `10 00 01` compares registers 0 and 1, followed by eight-byte
little-endian destination `0xa1`. In ELF, `48 39 d8` compares the values, and
`0f 84 d6 00 00 00` at `0x40019e` jumps +214 bytes from `0x4001a4` to `0x40027a`
(past the loop). The backward jump `e9 c4 fe ff ff` at `0x400275` jumps −316
bytes to `0x40013e` (Alpha `0x3c`).
See [Alpha assembler](../../../bootstrap/gamma/compiler/alpha/alpha_backend.gamma)
and [native assembler](../../../bootstrap/gamma/compiler/linux_x86_64/native.gamma).

At `a59d45e8bd77` (still using absolute native jumps), the native compiler was
1,543,898 bytes (`04c864bd27c5ae5fb5870b2fb1339c63d7caf29541d53af3fbb8dc0f2e3eea89`,
matching two self-rebuilds) and built the 35,123-byte Alpha compiler into a
456,334-byte tape (`d9620222d49ba7b5604bfd516751fe93b5ddfb78521fc5aff0538c88518e5629`)
that matched its own self-rebuild.

Both assemblers rebuilt Delta and Epsilon from `b95769558667` Gamma sources
using already built native compilers on the same host:

| Gamma source | Alpha tape bytes | Peak KiB, old → new | Linux ELF bytes | Peak KiB, old → new |
| --- | ---: | ---: | ---: | ---: |
| Delta compiler (151,525 bytes) | 1,219,139 | 101,248 → 66,560 | 3,984,546 | 104,064 → 120,320 |
| Epsilon evaluator (729,060 bytes) | 7,876,070 | 645,504 → 417,408 | 26,119,826 | 663,552 → 771,584 |

Recording multiple fields per native op raised native compiler RSS. Both Delta
binaries emitted the 3,082-byte output, and both Epsilon binaries compiled the
Omega fixture to the 50-byte tape (exit 42). The full product request exceeded
the 4 MiB input limit and exited 253 with empty output.

### Direct Linux branches

The native assembler now emits six-byte conditional branches and five-byte
direct calls/unconditional jumps using signed x86 displacements (replacing an
inverted condition plus twelve-byte absolute jump), while Alpha keeps absolute
offsets.

Paired runs using built Linux compilers (Delta unchanged across `b95769558667`
and `124129cd2d6`; Epsilon updated; all Alpha outputs byte-identical):

| Gamma source | Absolute ELF bytes | Relative ELF bytes | Peak compiler KiB, absolute → relative | Branch and call destinations checked |
| --- | ---: | ---: | ---: | ---: |
| Delta | 3,984,546 | 3,856,065 | 120,320 → 116,396 | 16,387 |
| Epsilon at `b95769558667` | 26,119,826 | 25,322,912 | 771,584 → 746,924 | 100,900 |
| Epsilon at `124129cd2d6` | 26,075,468 | 25,280,528 | 770,176 → 745,516 | 100,648 |

Largest backward/forward displacements were −25,319,803 and +25,312,592 bytes.
The native compiler rebuilt its 1,484,898-byte ELF from 40,323 source bytes;
extra target helpers grew the Alpha compiler to 35,337 source bytes and 457,463
tape bytes (+1,129 bytes). All four Epsilon runs produced the same 50-byte tape
(exit 42).

## Earlier nominal-case construction interruption

At `501411f37fe18b55b4e068811c36258f318b002b`, the bootstrap compiler added
nullary copy sums for `NumericBase` and `lexer_digit_in_base`. On its 6,797-byte
lexer test (256 bytes across four bases plus identifier edges), the dev model
ran 17 Alpha tapes and 36 rejections/resets in 21.620s and re-passed the storage
regression in 18.887s (model results only).

The reused native Epsilon binary (`b1cc4441…fe2e0`) started the 793,158-byte
suite (778,742-byte compiler `f250f98315032419393d2a297cf5ff892bcfddb95346cf62f2cc32a2019659c5`,
request `aacf5003762b373cad3cb5dc6c52a21cd834eb25be0a0c7fe586a0fb8d12c5c3`), but
stopped at 1,009.487s when free headroom on the 32 GiB host fell below the
1.5 GB guard (22,525,132 KiB RSS, no OOM, no output). This was a host-memory
stop, not a language failure.

Review also replaced an unsupported-syntax negative test with a parsed payload
declaration; that rejection and reset passed an 11.655s model run. A later
bounded native run completed the classifier, corrected payload/default reset,
and two-package build; see
[the bootstrap compiler](../../../bootstrap/omega/compiler/REFERENCE.md#executed-nominal-values-and-source-set-construction).
