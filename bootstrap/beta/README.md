# Beta

[Bootstrap stages](../README.md) · [Previous — Alpha](../alpha/README.md) · [Next — Gamma](../gamma/README.md)

Beta is the first trusted language above Alpha. It is a minimal imperative
assembly language that gives Alpha instructions readable mnemonics, numeric
address assertions, hex operands, and raw word data.

[`LANGUAGE.md`](LANGUAGE.md) specifies the exact mapping from Beta source bytes
to a raw Alpha `.tape`. The compiler is the platform-independent
[`beta_compiler_bytecode.tape`](beta_compiler_bytecode.tape), a checked-in Alpha
program in the bootstrap chain. Its readable source
[`beta_compiler.beta`](beta_compiler.beta) must reproduce that tape
byte-for-byte. The [compiler root audit](AUDIT.md) records its hashes, decoded
Alpha instruction counts, control flow, memory bounds, and independent
source-to-tape checks.

```text
audited native Alpha VM
  + beta_compiler_bytecode.tape
  + program.beta
    -> program.tape
```

The Beta compiler is written in Beta and rebuilds its own checked-in tape
byte-for-byte. The committed tape breaks the cold-start loop, while
self-reconstruction lets humans audit the readable source without adding a
second native compiler.

Gamma's evaluator is written in Beta, so both the Alpha-to-Beta and
Beta-to-Gamma steps depend on Beta. Compiled Alpha tapes execute under
[`bootstrap/alpha/SEMANTICS.md`](../alpha/SEMANTICS.md).

## Beta compiler

The checked-in tape is 1,773 bytes.
`tests/bootstrap/interpreted/beta/compiler/reconstruction.sh` verifies that
compiling the readable source reproduces it byte-for-byte.

The compiler accepts mnemonic opcodes, lowercase hex registers `rH`/`rHH`,
`0x`-prefixed lowercase 64-bit hex words, numeric address assertions, comments,
and 64-bit `dw` data words. It compiles in one pass using a mnemonic table with
NUL-terminated operand-width strings and bounded source/output pointers in high
registers. It emits raw tapes only, not native executables; local build scripts
stamp the emitted tape into a native Alpha seed because the seeds do not yet
load external tape files directly.

The minimized compiler validates source bytes while reading, bounds all pointers
explicitly, shares one hex parser, checks every address assertion against the
output cursor, and drives operand encoding from the width string beside each
mnemonic. Alpha's zero-initialized registers hold persistent state and constants.
The compiler buffers up to 64 MiB of source so readable outputs from higher
stages fit, while emitted tapes stay within the 16,777,212-byte seed limit. It
has no symbol table, labels, relocation pass, hashing, fixup chains, or name
compression. Removing commas or adding Alpha opcodes stays rejected because the
extra trust cost outweighs small byte savings. Comments repeat human block names
beside numeric branch targets and address assertions to help auditing without
affecting encoding.

Build scripts live in `tools/bootstrap/beta/`. Self-reconstruction, the
independent reference compiler, regression tests, and examples live in
`tests/bootstrap/interpreted/beta/compiler/`.

## Retention inventory

| Retained child | Direct role | Deletion condition |
| --- | --- | --- |
| `LANGUAGE.md` | Exact Beta-source-to-Alpha-tape specification. | Replace only with a versioned spec and synchronized compiler and tests. |
| `beta_compiler_bytecode.tape` | Checked-in Alpha program implementing the Beta compiler. | Replace atomically with its checked spec and reconstruction. |
| `beta_compiler.beta` | Readable source that rebuilds the compiler tape. | Delete only if an equally direct reconstruction replaces it. |
| `AUDIT.md` | Decoded instruction audit and source-to-tape check for the checked-in pair. | Replace only with a stronger audit of the exact checked-in pair. |
