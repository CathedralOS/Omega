# Admitted Beta compiler audit

This document audits the Alpha tape that implements the Beta compiler. It checks
one fixed artifact; self-reconstruction alone does not prove compiler
correctness.

## Bound subject

| Subject | Size | SHA-256 |
| --- | ---: | --- |
| `beta_compiler.beta` | 12,536 bytes / 383 lines | `2f9a9f55a2c708731567367380521bfe35b1c13a00a367febd1f9f654c25f320` |
| `beta_compiler_bytecode.tape` | 1,773 bytes | `4b1572a5ce406fc5b194e047ac6c5c601c1860261933381443a08c9041b77361` |

The tape holds 1,613 instruction bytes at `0x000..0x64c` and 160 mnemonic-table
bytes at `0x64d..0x6ec`. Its source has 52 address assertions, 253 instructions,
and 20 `dw` words. Both `scan_program` and its entry loop intentionally assert
`0x123` because they share the same block.

## Decoded instruction inventory

Every instruction byte decodes under Alpha's 21-opcode table with no unknown or
truncated opcodes.

| Instruction | Count | Instruction | Count | Instruction | Count |
| --- | ---: | --- | ---: | --- | ---: |
| `halt` | 4 | `imm` | 37 | `mov` | 55 |
| `add` | 24 | `sub` | 7 | `mul` | 1 |
| `div` | 0 | `mod` | 0 | `loadb` | 16 |
| `storeb` | 1 | `load` | 1 | `store` | 1 |
| `jmp` | 26 | `jz` | 5 | `jnz` | 3 |
| `jlt` | 24 | `jeq` | 19 | `read` | 2 |
| `write` | 3 | `call` | 12 | `ret` | 12 |

All 253 instructions are reachable from address `0` by following branches, both
arms of conditionals, call targets, and return sites. All 89 branch and call
targets land on instruction boundaries below `0x64d`; none enters an operand or
the mnemonic table.

## Control-flow reconstruction

| Range | Routine | Beta responsibility |
| --- | --- | --- |
| `0x000..0x122` | entry/read loop | Initialize limits, validate and buffer all source bytes, run the scan, and halt 0. |
| `0x123..0x1e3` | program scan | Dispatch address assertions vs. mnemonics, emit opcodes/operands, count output bytes, and handle `dw`. |
| `0x1e4..0x352` | tokenizer | Skip separators and comments; return an ordinary token, address assertion, or end-of-source. |
| `0x353..0x3d0` | hexadecimal word | Require `0x` followed by 1 to 16 lowercase hex digits. |
| `0x3d1..0x416` | hexadecimal digits | Parse the checked digits into the 8-byte scratch word. |
| `0x417..0x47e` | hexadecimal nibble | Convert `0..9` and `a..f`; reject all other bytes. |
| `0x47f..0x54f` | mnemonic lookup | Match the token against the table and return its opcode and operand widths. |
| `0x550..0x631` | operand emission | Parse a one/two-digit `r` register or hex word and emit its little-endian bytes. |
| `0x632..0x64c` | `dw` emission | Count and emit one 8-byte word through the shared operand path. |
| `0x64d..0x6ec` | immutable table | 21 Alpha mnemonics in opcode order plus `dw`, each followed by a NUL-terminated `1`/`8` width string. |

The call graph is acyclic. Its deepest chain is entry -> program scan -> `dw`
-> operand emission -> hexadecimal word -> hexadecimal digits -> hexadecimal
nibble: six live Alpha return addresses (48 bytes). Loops use branches, never
recursion.

The shared hex-word routine checks token length before reading the first two
bytes and requires both `0` and `x`. Address assertions, branch targets,
immediates, and `dw` all share this check. Previously, checking only in the
word-operand caller let address assertions accept bad prefixes like `qx0:`; the
duplicate caller check has been removed. Register operands keep their separate
`r` prefix check.

Success exits with status 0. Bad operands or bad address tokens exit 7; unknown
mnemonics exit 8; invalid source bytes, source/output overflow, or mismatched
address assertions exit 9. A late failure may have already written partial bytes
to stdout, so the caller publishes an output file only on status 0.

## Memory and ceilings

| Region/value | Exact extent | Reason it is contained |
| --- | --- | --- |
| compiler tape | `0x000000..0x0006ed` | Fixed 1,773-byte checked-in program. |
| numeric scratch | `0x080060..0x080068` | Single 8-byte word, disjoint from code and source. |
| source buffer | `0x100000..0x4100000` | Exactly 67,108,864 bytes; every write checks `pointer != end`. |
| successful emitted tape | stdout only | Checked before every opcode, operand, and data write; max `0xfffffc` = 16,777,212 bytes. |
| Alpha return stack | down from `0x10000000` | At most six 8-byte entries; far from any buffer. |

At the source limit, the compiler buffers 67,108,864 bytes and probes for EOF;
one extra byte exits 9 before any out-of-range write. Token pointers stay inside
that half-open buffer. The mnemonic table and scratch word sit at fixed valid
addresses. For operands and `dw`, the compiler adds the full byte width and
checks against `0xfffffc` before emitting, accepting equality and exiting 9 if
exceeded. Opcode emission writes its one byte, increments the count, and then
checks the same limit, so raw stdout on failure can exceed the limit by one
byte; status-gated callers discard that stream.

The compiler executes no `div` or `mod`, has no indirect jumps, and writes only
to the bounded source buffer and 8-byte scratch word. It cannot hit Alpha's
arithmetic or bounds traps.

## Source-to-tape correspondence

Five scripts verify complementary properties:

1. `root_audit` (`tests/bootstrap/interpreted/beta/compiler/root_audit/`) checks both hashes, independently parses the Beta source,
   verifies all 52 address assertions, partitions every emitted byte once,
   decodes the raw tape against Alpha's opcode table, checks the mnemonic table,
   and confirms full control-flow reachability.
2. `compiler-diamond.sh` runs the independent reference assembler on the
   compiler and examples and compares output byte-for-byte with the checked-in
   compiler.
3. `reconstruction.sh` runs the checked-in tape on the canonical source and
   verifies the exact 1,773-byte output.
4. `register-address-regression.sh` tests strict grammar rules, numeric targets,
   exact and off-by-one source/output limits, and status-gated publishing.
5. `word-prefix.sh` tests 736 first-byte prefix cases across early and late
   assertions, `jmp`, and `dw` at both EOF and newline, checking exit status and
   exact output bytes.

The independent Omega decoder and reference assembler are diagnostic checks, not trusted
bootstrap stages. Trust rests on the small source/tape pair, this audit, the
Beta and Alpha specs, and the Alpha VM audits. Self-reconstruction confirms
identity; it does not replace auditing the 253 decoded instructions above.
