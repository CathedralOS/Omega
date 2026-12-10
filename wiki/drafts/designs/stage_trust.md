# What each stage may trust

Each compiler stage reads its predecessor's output instead of re-deriving its
decisions. That does not make any stage infallible, and a digest is not a proof.
[Verification placement](../../../source-rust/subsystems/compiler/README.md#verification-placement)
lists where each check lives; this note explains what holds at each boundary.

## The decision

| Boundary | Required treatment |
| --- | --- |
| A stage's output within one compilation | Read its data structures and resolved IDs directly. Never re-derive selections from source text or re-run the same producer as a fake independent validator. |
| A source proof obligation | The lowered-form checker discharges it on the module being checked, supplying proof evidence records to the proof kernel. Unproved obligations fail to compile rather than falling back to slow runtime checks. Ownership and loan rules keep their own structural checks. |
| A separately received artifact | Decode its canonical format under resource limits, and reuse its judgments only when the host explicitly trusts that exact artifact and producer. A valid hash or clean decode grants no execution permission. |
| An installed provider or external entry | Verify actual calling, storage, authority, lifetime, and resource contracts. Matching a signature or selecting a provider creates neither backing memory nor permission. |

The backend trusts accepted judgments under the selected installation contracts
and never repeats source proof search. Reusing a trusted artifact does not
require replaying proof evidence records just because proof evidence bytes exist (see
[publication and separate consumption](../../spec/terminal-psi/product.md#publication-and-separate-consumption)).

## Evidence, seals and validation

A seal binds bytes and identities. A consistency check compares related records
from the same producer. An independent validator re-checks a property without
calling the producer to generate its expected answer. Name the actual check and
its scope; none of these replaces another.

Normal builds do not run independent validators on every stage. Focused tests
and explicit
[validator requests](../../spec/build/command_line.md#independent-stage-validators)
run them instead. Mandatory source checking, artifact admission, and
installation checks are never optional.

The checker's obligations must match the checked module's actual operations and
control flow. Proving every item on a producer's list means nothing if the
producer dropped an obligation or attached it to the wrong value. Tests must
catch missing, weakened, and misattached obligations, not just count verdicts
(see [lowered-form design](check_on_lowered_form.md#the-gate)).

A missing result, unsupported feature, or skipped validation is never a pass.
Record the reason and source location; if a generated operation has no source
location, report that instead of guessing a nearby declaration.

## What execution comparisons establish

`omega build --compare-tests` compares registered test outputs between the Psi
interpreter and native binaries. Agreement proves they match only on the inputs,
paths, and outputs actually exercised — both can share an upstream semantic bug.

Semantic fixes therefore need their own positive and negative tests plus any
relevant boundary checks. Publication fixes must test the real
source-independent consumer without accidentally falling back to live producer
objects. Tampering with a claim or breaking an association must fail at the
boundary that owns it.

A missing engine, timeout, skipped comparison, or unavailable validator is never
success; they are coverage gaps, not shortcuts past the
[release gates](../reference/rust_compiler_completion.md).

## Lessons to preserve

Trust a checked judgment for its exact subject — never a flag like
`source_checked`, a hash, or matching row counts. Two consumers agreeing on
corrupt input do not prove the input right. Dropping resolved IDs forces later
stages to guess; keep each relationship with its owner.

Track missing features in [TASKS.md](../../../TASKS.md) and cross-cutting code
defects in [repair queue](../../../OWNER_CODE_CONCERNS.md). Retired audits,
traces, measurements, and fallback designs belong in Git history, not beside
active docs.
