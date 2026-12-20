# Beta encoding theory

[theory/theory.gamma](theory/theory.gamma) emits the source-owned Beta encoder
definitions: byte classification, nibble conversion, fixed-width words,
little-endian byte lists, checked counter increment, unsigned comparison, and
the complete error-valued encoder over the raw source tree. It does not emit an
assembler, root reconstruction, or full-source certificate.

The [complete encoding contract](ACCEPTANCE.md) sets the target: the selected
Gamma evaluator's full Beta source and persisted Alpha tape under the complete
error-valued encoder. Artifact-specific definitions, root reconstruction, and
proof production stay here, separate from the [generic checker](../checker/README.md).
Passing formation or generic proof checking does not prove that a partial or
producer-chosen theory matches Beta.

## Source organization

The [source closure](theory/theory.gamma.sources) is ordinary Gamma run by the
selected Beta-authored evaluator. The entry file sequences vocabulary and
definitions: `vocabulary.gamma` declares sorts and constructors;
`definitions.gamma` orders lexical, nibble, word, and counter definitions;
`definitions/counters.gamma` and `definitions/counters/` implement byte helpers,
result selection, carry stages, and successor; `definitions/ordering.gamma` and
`definitions/ordering/` implement nibble, byte, and word comparison;
`definitions/encoding.gamma` and `definitions/encoding/` implement the 50
encoder functions after function 57; and `encoding/` holds shared wire-field and
template writers. The checker consumes Gamma-emitted bytes rather than
host-generated definitions, with no new checker primitive.

Packing the closure yields 3,408 lines / 130,363 bytes (SHA-256
`632871b5c22c22a0ba397ad4dc6054af797a364f789570e6b25be08840b41ddf`). The manifest
is 5,536 bytes (SHA-256
`f93d98315b2197d81babcc8b3345a1df0e4eb219bf7e5c3288132ec2d3fe2e5d`).
`tests/bootstrap/proofs/sources_env.sh` checks both hashes on every assembly;
the [archived identity tests](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/bootstrap/proofs-identity.sh)
record refusal cases. A hash verifies source bytes, not theory authenticity.

## Constructor vocabulary

Byte is a finite free-constructor sort, not a checker integer: its 256 nullary
constructors represent byte values 0..255, and Nibble has 16 nullary
constructors. This lets byte classification run in one case step without unary
counters, invalid inhabitants, or trusted arithmetic. Constructor IDs only name
symbols; the calculus cannot add or compare them numerically. The artifact owner
must map raw source and tape bytes to these exact constructors independently of
the certificate producer.

| Sort | Identity | Constructors, in exact wire order |
| --- | ---: | --- |
| Byte | 1 | IDs 1..256 denote byte values 0..255. |
| Bool | 2 | False 257, True 258. |
| Nibble | 3 | IDs 259..274 denote nibble values 0..15. |
| HexResult | 4 | NoHex 275; Hex 276 takes one Nibble. |
| Word | 5 | Word 277 takes exactly eight Bytes, least significant first. |
| ByteList | 6 | Nil 278; Cons 279 takes one Byte and one ByteList. |
| WordResult | 7 | Overflow 280; WordValue 281 takes one Word. |
| Ordering | 8 | Less 282, Equal 283, Greater 284. |
| Source | 9 | SEmpty 285; SLeaf 286 takes one Byte; SJoin 287 takes two Sources. |
| Expect | 10 | Ready 288, R 289, X 290, RR 291, RX 292, RRX 293: the operand expectation. |
| Status | 11 | Ok 294, Invalid 295, Exhausted 296: the sticky scan status. |
| State | 12 | State 297 takes Bool comment, ByteList reversed pending, Expect, Word count, Status, Word output limit. |
| Fragment | 13 | FEmpty 298; FChunk 299 takes one ByteList; FJoin 300 takes two Fragments. |
| ScanResult | 14 | ScanResult 301 takes State and Fragment. |
| Admission | 15 | Rejected 302; Exhausted 303; Admitted 304 takes one Word byte count. |
| DState | 16 | Token automaton states 305..351; DZgo takes Word and Byte count, DReg2 two Nibbles, DRd1 one Nibble, DZdone one Word, DDone one TokenClass. |
| TokenClass | 17 | TEmpty 352, TInvalid 353, TDw 354, TRegister 355 takes Byte, TWord 356 takes Word, TAssert 357 takes Word, TMnemonic 358 takes Byte opcode and Expect. |
| EncodeResult | 18 | RInvalid 359; RExhausted 360; RSuccess 361 takes one ByteList. |

Every constructor term is finite. Word represents the exact unsigned 64-bit
domain as eight Byte fields (no shorter, wider, or signed forms) without Gamma
integer arithmetic. ByteList is a free finite list for source and tape bytes.
Mapping raw bytes and words remains the artifact owner's responsibility.

## Lexical definitions

Functions 1..4 each take one Byte, match argument zero in mode 1, and list 256
constructor-only clauses in Byte order with no recursion or assumptions.

| Function identity | Result | Definition from the Beta contract |
| ---: | --- | --- |
| 1 `source_byte` | Bool | True for HT, LF, CR, and printable ASCII 32..126. |
| 2 `separator` | Bool | True for HT, LF, CR, space, and comma. |
| 3 `comment_end` | Bool | True for LF and CR. EOF is not a byte. |
| 4 `hex_digit` | HexResult | Hex(0..9) for `0`..`9`, Hex(10..15) for `a`..`f`, otherwise NoHex. |

These predicates are independent: printable uppercase letters are valid source
bytes but not hex digits, and a semicolon starts a comment without being a
separator or comment ending. The encoder must still enforce the source envelope
inside comments, handle semicolons and EOF, and require whole tokens.

## Nibbles and words

| Function identity | Signature | Defining behavior |
| --- | --- | --- |
| 5..20 | `Nibble -> Byte` | Helper with fixed high nibble 0..15; case on low nibble selects the corresponding Byte constructor. |
| 21 `byte_from_nibbles` | `(Nibble high, Nibble low) -> Byte` | Case on high nibble, then call its earlier helper with the unchanged low nibble. |
| 22 `high_nibble` | `Byte -> Nibble` | Select the high four-bit value by a complete 256-case table. |
| 23 `low_nibble` | `Byte -> Nibble` | Select the low four-bit value by a complete 256-case table. |
| 24 `word_bytes` | `Word -> ByteList` | Preserve all eight Word children in low-to-high list order, ending in Nil. |

Each helper has 16 constructor-only clauses; function 21 has 16 clauses calling
strictly earlier helpers, with its matched high-nibble slot unbound and low
nibble in slot 1. Byte splitting uses pure constructor lookup with no division
or remainder primitive.

`word_bytes(Word(b0,b1,b2,b3,b4,b5,b6,b7))` has one clause producing
`Cons(b0, Cons(b1, ... Cons(b7, Nil)))` from slots 1..8, listing those variables
first, then Nil, then eight Cons rows. This total definition covers all 2^64
words and handles fixed-width serialization for Beta `x` operands and `dw`.

Unfolding `byte_from_nibbles` produces a helper call rather than evaluating to a
byte immediately. Round-trip proofs must give both nibble equalities,
congruence, both join unfoldings, and transitivity. Likewise, `word_bytes` keeps
unevaluated expressions inside its Word fields.

## Checked counters

`word_successor` supports exact source/output length checks and address
assertions, returning `WordValue(w + 1)` for every Word below `2^64 - 1` and
`Overflow` at the maximum. It performs unsigned arithmetic on eight bytes, never
Gamma's signed or wrapping arithmetic, so crossing the high bit succeeds.

| Function identity | Signature | Defining behavior |
| --- | --- | --- |
| 25 `byte_increment` | `Byte -> Byte` | Complete byte table; 255 becomes zero internally. |
| 26 `byte_is_max` | `Byte -> Bool` | True only at 255. |
| 27 `choose_word_result` | `(Bool, WordResult false, WordResult true) -> WordResult` | Return the selected argument without evaluating either branch. |
| 28..35 | `(Byte b0, ..., Byte b7) -> WordResult` | Carry stages for positions 7 down to 0, respectively. |
| 36 `word_successor` | `Word -> WordResult` | Decompose all eight bytes and begin carry propagation at position zero. |

Each carry stage checks whether its byte is 255. If not, it increments that
byte, keeps the other seven, and returns WordValue. Otherwise it passes zero in
that position to the earlier higher-byte helper; carry past byte 7 returns
Overflow. All eight stages depend strictly backward with no recursion, and the
public function never silently wraps a maximal Word to zero.

Proofs must rewrite the Boolean condition before unfolding the chosen branch;
unchosen branches need no normalization. Overflow is an ordinary theory value,
distinct from a checker resource error.

## Unsigned comparison

`word_compare(left, right)` returns Less, Equal, or Greater over all unsigned
64-bit Words for address assertions and capacity checks. It never uses Gamma's
signed ordering or wrapping subtraction, so the high bit has positive weight.

| Function identity | Signature | Defining behavior |
| --- | --- | --- |
| 37..52 | `Nibble right -> Ordering` | Complete sixteen-case helper with fixed left nibble 0..15. |
| 53 `nibble_compare` | `(Nibble left, Nibble right) -> Ordering` | Case on left; apply its earlier helper to right. |
| 54 `ordering_then` | `(Ordering high, Ordering low) -> Ordering` | Preserve Less or Greater; use low only when high is Equal. |
| 55 `byte_compare` | `(Byte left, Byte right) -> Ordering` | Compare high nibbles first, then low nibbles on equality. |
| 56 `word_compare_right` | `(Byte left0, ..., Byte left7, Word right) -> Ordering` | Decompose right and combine the eight byte comparisons. |
| 57 `word_compare` | `(Word left, Word right) -> Ordering` | Decompose left, then call the right-word helper. |

Nibble helpers enumerate all 256 ordered pairs, byte comparison reuses nibble
splits, and word comparison checks byte 7 down to byte 0 (reverse of storage
order), deciding at the highest differing byte and returning Equal only when all
eight match. Both word clauses use standard constructor matching with no nested
patterns, integer primitives, or new proof rules. Proofs must normalize the high
argument of `ordering_then` to an Ordering constructor before unfolding it.

## Encoding and execution boundary

`beta_encoding_theory()` writes one complete `GTH1` section and returns scalar
zero without parameters or input. No production artifact-admitting `main`
exists; the test entry rejects nonempty input and uses Gamma's marked result to
write bytes without a terminator. The [theory gate](../beta-encoding-theory/README.md)
pins the closure and entry.

The section contains 18 sorts, 361 constructors, and 107 functions in 116,900
bytes: vocabulary/header 4,508; lexical 33,200; high-nibble helpers 8,640;
public join 800; nibble splits 16,440; word serialization 348; counter byte
helpers 16,440; result chooser 92; carry stages 2,896; public successor 188;
ordering nibble helpers 8,640; public nibble compare 800; ordering chooser 124;
byte compare 224; right-word helper 628; public word compare 208; and encoder
functions 58..107 (including the 47-state token automaton and encode entry)
22,724. All header fields fit u31 and never act as theory integers.
[PROFILE.md](PROFILE.md) records static bounds and test measurements.

## Definition package

[definition_package.bin](definition_package.bin) stores the exact 116,900-byte
theory section written by `theory.gamma` under the selected evaluator (SHA-256
`6bbdd15abac8060a9c5718f58944f758c5c647c1aae827d92f61231b01c3987c`). Because the
request envelope's theory section uses these exact bytes
([REQUEST.md](../checker/REQUEST.md)), this file is the owner-fixed definition
package from [ACCEPTANCE.md](ACCEPTANCE.md). The host mirror reproduces it
byte-for-byte, and `tests/bootstrap/proofs/sources_env.sh` pins it via
`require_beta_encoding_definition_package_identity`. A hash checks package
bytes, not the encoded source.

## Certificate request

The full certificate request consumed by the
[certificate-check gate](https://github.com/CathedralOS/Omega/blob/86090d7aadaf54c24d3470dfe259b52a5ba85e68/_recycling/tests/gamma/beta-encoding-check/README.md)
is pinned at 135,485,028 bytes, SHA-256
`7c0e3bf230a2675a170ea77dc6962ef6aa7c03ce15248b27475c7c6a3e592908`
(`require_beta_encoding_certificate_request_identity` in
`tests/bootstrap/proofs/sources_env.sh`). It is generated rather than committed:
the stepper reproduces it from the pinned theory and checker closures. A hash
checks produced bytes, not proof validity. The check gate's 17-byte `Checked`
result fixes its proof-row count in the producing record; its measured work
field binds on the first native run.

## Error-valued encoder definitions

Functions 58..107 implement the complete encoder over the Source tree: list
reversal/flattening, per-byte and whole-source admission, hex token shifting,
the 47-state token automaton and classification, comment/separator scanning,
operand dispatch, counted emission, and
`encode(Source, source_limit, output_limit)` returning `RInvalid`, `RExhausted`,
or `RSuccess`. Every clause uses ordinary constructor matching with backward
dependencies and no input reads.
`tests/bootstrap/proofs/beta-encoding-theory/runner/main.omg --emit-gamma`
(`theory/emit_gamma.omg`) generates `definitions/encoding/` from
`tests/bootstrap/proofs/beta-encoding-theory/theory/encoding.omg` using
checked-in literal emitters, matching the independent package byte-for-byte.

A complete theory is not a complete certificate: the owner must still fix the
raw source and tape, reconstruct the proposition, and verify an explicit proof
within the chosen resource budget. See
[TASKS_BOOTSTRAP.md](../../../../TASKS_BOOTSTRAP.md) for the feasibility
blocker. Generic formation checks every declaration and clause (including unused
ones), and finite derivations test lexical, nibble, word, counter, and ordering
equations against independent literals; these support source audit without
proving the full Beta root.

## Remaining encoder dependency

The theory now covers hex parsing, token/operand state, all mnemonics, address
assertions, failure values, and exact source/output limits. Structural recursion
consumes an unchanged immediate child while earlier total helpers update state;
the only mode-1 self-calls are functions 69, 70, 71, 73, 81, and 103.

The theory gate verifies 198 equations across functions 58..107 (including tiny
end-to-end encodes) using the ordinary checker. The stepper also reconstructed
the full historical proposition and emitted the complete derivation (3,182,484
rows, 135,451,492 request bytes — 16.1× the old 8,388,608-byte limit). The
larger 136,314,880-byte request cap is now landed in the Alpha checker, and
[PROFILE.md](PROFILE.md) records the measurements; remaining options are the
owner-level routes in the cost review. Never let a producer choose the
definitions for an artifact being accepted.
