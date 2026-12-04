# Beta language and encoding

This document specifies the assembly language that encodes deterministically
into an Alpha bytecode payload. [`bootstrap/alpha/SEMANTICS.md`](../alpha/SEMANTICS.md)
specifies how that payload executes; Beta specifies only the mapping from text
to bytes.

Encoding is a partial function `assemble(P) = T`, where `P` is a valid assembly
source and `T` is the raw, platform-independent bytecode stored in a `.tape`
file. Stamping a payload into a native seed adds its four-byte length and host
executable wrapper; neither belongs to `assemble` or the compiler's identity.

## Lexical form

Beta source uses the bootstrap textual-ASCII byte set: horizontal tab (`0x09`),
line feed (`0x0A`), carriage return (`0x0D`), and printable ASCII (`0x20..0x7E`).
NUL, DEL, bytes above `0x7F`, and all other control bytes fail before
tokenization at their exact byte offset. Beta does no decoding, BOM handling,
Unicode classification, or locale-dependent checks:

- space, tab, CR, LF, and comma separate tokens;
- `;` starts a comment that runs to the next CR, LF, or end of input;
- separators and comments have no other effect.

The grammar is:

```text
program     := item*
item        := address-assertion | instruction | data
address-assertion := HEXWORD ':'
instruction := MNEMONIC operand*
data        := 'dw' HEXWORD

REGISTER    := 'r' HEXDIGIT | 'r' HEXDIGIT HEXDIGIT
HEXWORD     := '0x' HEXDIGIT{1,16}
HEXDIGIT    := [0-9a-f]
```

Leading zeroes are allowed. A `HEXWORD` is an unsigned 64-bit value in
`0..2^64-1`. A `REGISTER` is a register index in `0..255`. Hex digits must be
lowercase; uppercase `A..F`, decimal numbers without `0x`, bare `0x`, and
numbers longer than sixteen hex digits are rejected. Only a complete one- or
two-digit hex number after `r` counts as a register. An address assertion emits
no bytes and checks that its word equals the current output length. Put block
names in comments beside assertions and branch targets; Beta has no symbolic
names or label resolution.

`dw` emits its word as eight little-endian bytes. Words are always Alpha's
64-bit width regardless of host architecture. Alpha does not skip embedded data
automatically; control flow must jump past data in reachable address ranges.
Pack short strings and tables into explicit words with any trailing zero padding
visible in source.

## Instructions

Operand kind `r` takes a hex register and emits one byte. Operand kind `x` takes
one `HEXWORD` and emits an eight-byte little-endian word or address.

| Mnemonic | Opcode | Operands | Width |
| --- | ---: | --- | ---: |
| `halt` | `0x00` | `r` | 2 |
| `imm` | `0x01` | `r x` | 10 |
| `mov` | `0x02` | `r r` | 3 |
| `add` | `0x03` | `r r` | 3 |
| `sub` | `0x04` | `r r` | 3 |
| `mul` | `0x05` | `r r` | 3 |
| `div` | `0x06` | `r r` | 3 |
| `mod` | `0x07` | `r r` | 3 |
| `loadb` | `0x08` | `r r` | 3 |
| `storeb` | `0x09` | `r r` | 3 |
| `load` | `0x0a` | `r r` | 3 |
| `store` | `0x0b` | `r r` | 3 |
| `jmp` | `0x0c` | `x` | 9 |
| `jz` | `0x0d` | `r x` | 10 |
| `jnz` | `0x0e` | `r x` | 10 |
| `jlt` | `0x0f` | `r r x` | 11 |
| `jeq` | `0x10` | `r r x` | 11 |
| `read` | `0x11` | `r` | 2 |
| `write` | `0x12` | `r` | 2 |
| `call` | `0x13` | `x` | 9 |
| `ret` | `0x14` | none | 1 |

Every instruction starts with its one-byte opcode, followed by each `r` operand
as one byte and each `x` operand as eight little-endian bytes.

## Deterministic one-pass encoding

The compiler starts with empty output and processes each item once in source
order:

1. `a:` verifies that `a` equals the current output length and emits nothing;
2. an instruction appends its opcode and encoded operands;
3. `dw w` appends the eight-byte little-endian encoding of `w`.

Every control target appears directly in source, and every asserted address is
checked against the preceding bytes. A valid source therefore produces one exact
payload with no symbol table, relocation pass, or fixup table.

Malformed syntax, unknown mnemonics, invalid operands, mismatched address
assertions, arithmetic overflow, and exhausted compiler capacity are invalid and
yield no `assemble(P) = T` result. The compiler may write partial bytes to
stdout before hitting a late error, so the caller publishes stdout as an output
file only when the compiler exits with status 0. Accepting malformed input never
extends the language.

The current compiler holds at most `0x4000000` source bytes and emits at most
`0xfffffc` output bytes. If either limit is exceeded, it exits nonzero and
publishes no output file, though its raw stdout stream may hold a partial prefix
as noted above.

## Canonical assembler reconstruction subject

The compiler itself is small enough for complete audited reconstruction:

| Subject fact | Value |
| --- | ---: |
| Source bytes | 12,536 |
| Source lines | 383 |
| Encoded payload bytes | 1,773 |

An acceptance check binds the raw source and tape outside the proof tool,
partitions every source item and output byte once, verifies every address
assertion, and checks the tape length. Matching bytes then guarantee identical
Alpha initial programs under the same input and resource limits. Because Alpha
execution is deterministic, output, halt, trap, resource, and divergence
behavior match step for step without needing a stuttering proof.
