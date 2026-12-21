# Interpreted construction path

In this route the Gamma interpreter executes the Delta **compiler**. That
compiler translates the Epsilon evaluator from Delta to Gamma. The same Gamma
interpreter then runs the emitted evaluator on Epsilon source.

```text
alpha/                 audited VM
beta/                  self-reproducing compiler tape
gamma/interpreter/     Beta-written Gamma interpreter
delta/compiler/        Gamma-written Delta compiler
epsilon/interpreter/   Delta-written Epsilon evaluator
omega/compiler/        Epsilon-written bootstrap compiler
```

The construction target is:

```text
Alpha -> Beta -> Gamma -> Delta -> Epsilon -> bootstrap compiler
      -> Omega compiler -> reproducibly self-rebuilt Omega compiler
```

The seed includes the audited [Alpha implementation](../../../bootstrap/alpha/README.md) and
separately admitted [1,773-byte Beta tape](../../../bootstrap/beta/AUDIT.md). Reconstructing that
tape from source establishes identity; it does not remove the tape as a trust
input. Source and disassembly annotations retain historical paths so relocation
preserves their bytes.

The executable upper edge constructs exercised Omega programs. Full construction
of the product compiler and its self-rebuild remain unfinished. The product is
[the Omega product sources](../../../source), rather than another implementation
owned by this variant. Its implementation subset should keep bootstrap demands
small without changing the semantics of supported Omega facilities.

Cross-rung invocation resolves paths through
[`tools/bootstrap/paths.sh`](../../../tools/bootstrap/paths.sh). Existing identity,
source-closure and executable gates remain under `tests/bootstrap/interpreted/` and the
language-specific test directories. Reused artifacts and development accelerators
must remain distinguished from fresh reference-chain execution.

[The compiled VM peer](compiled-alpha.md) explicitly reuses these retained
sources. That reuse grants this architecture no preferred or selected status.
[Windows x64 gate observations](windows-x64.md) record measured Git Bash execution
across Alpha, Beta, Gamma, Delta, Epsilon, and `omega-*` customers.
[Optional proof research](../../../tests/bootstrap/proofs/README.md) does not gate construction.

## Build Delta from the Alpha seed on Linux x86-64

The cold launcher embeds the audited Alpha executable and the separately admitted
Beta compiler tape. The Linux kernel runs the launcher. A reviewer can reproduce
the launcher with GCC and binutils and the Alpha executable with the assembler
and linker. The cold run itself needs only that launcher, the source inputs and
a fresh output directory on an executable filesystem. [Launcher source and rebuild](../../../tests/bootstrap/linux_x86_64/README.md#audit-the-native-entry) · [Alpha seed](../../../bootstrap/alpha/README.md) · [Beta tape audit](../../../bootstrap/beta/AUDIT.md)

Run these commands from the checkout on Linux x86-64. Each output directory
must be new.

```sh
env -i PATH= tests/bootstrap/linux_x86_64/bootstrap --delta . /tmp/delta-native
env -i PATH= tests/bootstrap/linux_x86_64/bootstrap --alpha --delta . /tmp/delta-alpha
```

Each run rebuilds Beta, compares every tape byte with the admitted tape, then
executes the rebuilt Beta on the Gamma evaluator source. From there the
evaluator can run the packed Delta source directly. For compiled Delta, the
evaluator builds a Gamma compiler for the chosen backend. Two subsequent
self-rebuilds reproduce its bytes before it compiles Delta. The native run
uses the default cumulative pair policy. Each source-only run starts with
the Beta compiler source, the Gamma evaluator source, the shared Gamma frontend
and lowering, and the selected backend. Delta adds its entry, manifest and 67
Gamma members at this revision.

| Artifact at `b71933efe1c` | Bytes | SHA-256 |
| --- | ---: | --- |
| Rebuilt Beta tape | 1,773 | `4b1572a5ce406fc5b194e047ac6c5c601c1860261933381443a08c9041b77361` |
| Beta-built Gamma evaluator tape | 8,447 | `b2d35f99f8886985306dba1c5bc5309fb2c389b1c80b1fe79b79ed69f7042a0a` |
| Native Gamma compiler, all three generations | 55,002 | `6ac5a73107d1d61b3c92a1719ed9d8a8c3099567d5a61774dc73fdd6acfe08e3` |
| Gamma compiler Alpha tape, all three generations | 211,137 | `d494ba8914becd29898d114b6b02f45ab6e328075f7c5bbc912ca2477ba5213a` |
| Packed Delta compiler source for all three modes | 152,411 | `24c1265ff2b8efd3411422dfece327c24e2e3611a6781aabb9cff231545d0ee6` |
| Native Delta compiler | 107,223 | `6fd5c2b37029ae30c577f96b7caeb91a43a7a4a76c9d8410abe9e78c870369b5` |
| Delta compiler Alpha tape | 491,064 | `f0a9cb35a646006c497e3d71f5a91bf6437baddc4f6ba10ba99b71838ce42b3d` |

The native and Alpha-tape runs to Delta took 59 and 107 seconds respectively
on a shared Linux host. The interpreted check reused the freshly built
`gamma-evaluator` and `program.gamma`. Its stdin was the four-byte little-endian
source length, then that source, then the same Delta request passed directly to
each compiled executable.

All three modes compiled the profile-1 byte-doubling program to 3,082 identical
Gamma bytes (SHA-256 `bbd8d7fa746c4801a7ba810f85792fb89bbe6d78481664e7bd869f482f9cce99`).
Running that Gamma on the three input bytes `41 00 42` produced
`41 00 42 41 00 42`. Each mode also exited 1 with an identical 40-byte
refusal for the truncated header `DCR` and another for a function declared
to return `Bytes` that returned `42`. The cold construction tests rerun the
byte-doubling customer on empty, embedded-NUL and all-256-byte payloads.
[Construction tests and customer](../../../tests/bootstrap/linux_seed_construction/build.omg)

## Earlier Delta compiler measurements

```text
3,350-line / 147,840-byte canonical entry plus shared Gamma implementation
7-line / 195-byte nullary-ADT Delta fixture
  -> 3-line / 165-byte Gamma receipt
  -> selected Gamma evaluation produces byte 9
7-line / 186-byte payload-ADT Delta fixture
  -> 3-line / 230-byte Gamma receipt
  -> selected Gamma evaluation produces byte 9
7-line / 187-byte recursive-ADT Delta fixture
  -> 3-line / 425-byte Gamma receipt
  -> selected Gamma evaluation produces byte 3
8-line / 221-byte two-field recursive List fixture
  -> 3-line / 502-byte Gamma receipt
  -> selected Gamma evaluation produces byte 9
24-line / 767-byte three-field recursive rope fixture
  -> 7-line / 1,404-byte Gamma receipt
  -> indexing produces byte 0x42; indexing empty traps
7-line / 277-byte proper-tail List fixture
  -> 4-line / 568-byte Gamma receipt
  -> constructs and traverses 100,000 nodes through if, let, and match
10-line / 379-byte typed Bytes fixture
  -> 10-line / 1,184-byte Gamma receipt
  -> all five builtins produce byte 0x42
5-line / 209-byte skewed Bytes fixture
  -> 9-line / 1,000-byte Gamma receipt
  -> 100,000-node lookup produces byte 0x5a in bounded call context
11-line / 397-byte forward/mutual nominal fixture
  -> 3-line / 956-byte byte-identical Gamma receipt
  -> all nullary, unary, and three-field constructor shapes produce byte 7
946-line / 35,826-byte current Epsilon declaration prefix plus scalar entry
  -> exact 21-byte scalar Gamma receipt within the evaluator watchdog
12,018-line / 612,210-byte current Epsilon source plus checking entry
  -> measured 708,456-byte Gamma receipt
  -> checking gate requires 70 exact judgments
3,001-function / 66,266-byte scale fixture
  -> 78,271-byte Gamma receipt
  -> selected Gamma evaluation produces byte 199
  -> transforms within the staged gate's unchanged 30-second watchdog
```

## Intrinsic lookup in the Gamma interpreter

The interpreter tests the head of every list while checking and executing Gamma. The original table stored two words per intrinsic. Each probe unpacked a class and a length, then called the string comparator. The revised table stores one word per spelling and uses its position for the class. This removes 128 bytes from the evaluator tape, taking it from 8,575 to 8,447 bytes. The interpreter packs short tokens once per visit. A head longer than eight bytes goes straight to ordinary function lookup.

The 153,051-byte Delta compiler at `0a0b233a152` checked the three inputs below with the same 4,301-byte support bundle. Both evaluator tapes ran on the Linux x86-64 Alpha seed. Instruction counts cover the contiguous Beta routines from `token_equals` up to `is_open`, including their uses outside list-head dispatch. The counter builds incremented a register before each instruction in that interval and appended its little-endian value at halt. Removing those eight bytes yielded the ordinary output in every case. CPU figures are medians of eight uninstrumented runs each, alternating the order of the two evaluators.

| Delta request | Previous instructions | Revised instructions | Previous / revised CPU seconds | Exact result |
| --- | ---: | ---: | ---: | --- |
| Concatenate the input with itself | 13,580,205 | 5,386,853 | 0.545 / 0.478 | 3,082-byte Gamma receipt |
| Return an unbound name | 8,122,735 | 3,209,424 | 0.393 / 0.361 | Status 1, DCOUT space 1, code 14, byte 33 |
| Flip the last support byte | 6,335,092 | 2,531,634 | 0.324 / 0.301 | Status 1, DCOUT space 5, code 2, byte 3,055 |

The three sources use `(def main ((source Bytes)) Bytes BODY)` followed by LF. Their bodies are `(bytes_concat source source)`, `missing`, and `source`. For the last request, XOR the final byte of the packed support with 1. Frame each with Delta profile 1 and supply it as sealed input to the Gamma-written Delta compiler, assembled from `delta_compiler.gamma` followed by its manifest members. The copy request visited 80,263 list heads and called the generic string comparator 614,356 times before and 33,014 after. [Request and compiler packing](../../../tests/bootstrap/lib/compiled/)

The earlier 151,983-byte Delta compiler from the interpreted matrix also ran on the revised evaluator. Given the original 99,270-byte linked Delta program, it returned the same 81,742-byte Gamma receipt, SHA-256 `cbd56e337c1d0c2374ba36fdfff71f1cebe5a2cc1b8d912a5a68d6b0843718bf`. The new run used 87.06 CPU seconds. The original measurement recorded wall time only. [Interpreted matrix](interpreted-gamma-matrix.md)
