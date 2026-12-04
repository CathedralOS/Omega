# Derivation-checker request envelope

This document specifies the outer framing layer for the
[ground equality checker design](README.md).
The [inner theory, proposition, and certificate formats](FORMAT.md) go through
[physical layout traversal](LAYOUT.md), [conservative theory formation](FORMATION.md),
and [ground-term validation](GROUND.md). [Structural comparison](COMPARISON.md)
compares validated terms, [checked substitution](SUBSTITUTION.md) verifies one
clause unfolding, and [explicit proof checking](CHECKING.md) checks all proof
rows and the owner root under a combined resource budget. **Framed is not proof
acceptance.** This layer supplies no canonical checker entry point or accepted
artifact.

## Byte framing

All offsets are relative to one immutable Gamma sealed input, not to the Gamma
source or its four-byte evaluator frame. The envelope layout is:

| Offset | Width | Meaning |
| ---: | ---: | --- |
| 0 | 8 | `47 44 52 45 51 01 00 00` (`GDREQ`, version 1, reserved zero bytes) |
| 8 | 4 | Theory-section byte length |
| 12 | 4 | Independently reconstructed proposition-section byte length |
| 16 | 4 | Certificate-section byte length |
| 20 | 4 | Reserved, all zero |
| 24 | theory length | Exact theory bytes |
| next | proposition length | Exact proposition bytes |
| next | certificate length | Exact certificate bytes, followed by exact end |

Lengths are little-endian unsigned words with the high bit clear. They are
header sizes in `0..2^31-1`, not numbers in the proof theory. Empty sections
pass outer framing; inner decoders decide whether they are valid. Unknown inner
tags are never accepted based on outer framing.

The artifact owner supplies the theory and proposition sections independently;
the certificate producer supplies only the third section. Concatenating them
does not authenticate the subject. The artifact owner must verify the first two
sections before treating a generic checker result as proof about an artifact; a
digest inside the certificate cannot replace that check.

## Deterministic admission

`admit_derivation_request()` reads the sealed input and returns a private
result without writing bytes. It checks in this order:

1. Reject any request shorter than 24 bytes at its byte length.
2. Check the eight header identity bytes (0..7) in order, then reserved bytes
   20..23 in order.
3. Check the high length bytes at 11, 15, and 19 in order before decoding.
4. Check each section length against remaining input bytes in section order,
   advancing the cursor only when it fits, then require exact end of input.
5. Apply the request-byte cap to the complete, structurally exact envelope.

Each section end is computed only after checking remaining bytes by subtraction.
No declared length drives input reads, allocation, or unchecked addition. A
short request claiming a huge section is malformed, not a capacity error. Outer
framing neither reads section contents nor allocates per section byte.

Private result tags:

| Tag | Payload |
| ---: | --- |
| 0 Framed | Three ordered section-end offsets; section 1 starts at 24 and each later section starts at the previous end. |
| 1 Rejected | Rejection code, request-byte offset, zero limit, zero requested. |
| 2 Incomplete | Resource code, request-byte offset, limit, requested. |

Rejection codes are 1 `short_header` (offset is input length), 2
`identity_or_reserved` (first bad byte), 3 `length_high_bit` (offending high
byte), 4 `section_extent` (start of that section's length field), and 5
`trailing_input` (first trailing byte). Resource code 1 is `request_bytes`, with
offset and limit 136,314,880 and requested equal to the sealed-input length.
These are framing results, not compiler-boundary or proof verdicts.

The 130 MiB cap is the smallest whole MiB above the measured 135,451,492-byte
complete certificate request and fits inside the 131 MiB Gamma evaluator frame
along with the checker source and framing. This cap is an adjustable
implementation budget, not a calculus limit. Both exact and adjacent sizes are
tested. The [generic checking profile](CHECKING.md#complete-generic-execution-provision)
accounts for source framing and evaluator limits. The artifact owner must still
measure the full Beta certificate under its exact entry point and profile. An
outer evaluator refusal, trap, or host timeout is never a framing result.

## Private representation

Every result is `(pair tag payload)`. A framed payload is
`(pair theory_end (pair proposition_end certificate_end))`; a failure payload is
`(pair code (pair coordinate (pair limit requested)))`. Named accessors read
these fields. Only tag 0 allows reading section ends; failure results never
expose partial section cursors as valid.

The production entry point and helpers live in `implementation/`, listed by
`implementation.gamma.sources`. Tests supply separate diagnostic entry points;
no host script extracts, parses, or replaces production functions. The generic
`check_derivation` entry point returns a structured proof result, but no
artifact-admitting production `main` or accepted Beta certificate lives here.
