# Complete Beta encoding acceptance

This optional research target sits outside the bootstrap construction MVP.
Existing full-subject measurements apply only to the source and tape at
`d19361fe4deae73e1b488a940a872fec1ed885cb`; they do not certify later
evaluators.

The first complete certificate proves the independently reconstructed root:

```text
encode_Beta(S, source_limit, output_limit) = Success(T)
```

`S` is the selected Gamma evaluator's entire raw Beta source (including comments
and whitespace), and `T` is its persisted Alpha tape. The
[evaluator profile](../../../../bootstrap/gamma/interpreter/EVALUATOR_PROFILE.md)
tracks current hashes. The artifact owner fixes both subjects, the full Beta
definition package, the resource profile, and the root independently of the
certificate producer. Neither a formed theory nor a producer-supplied hash
proves the definitions match Beta.

## Meaning of success

The encoder is a total error-valued definition, not a primitive calling Beta.
`Success(T)` holds if and only if valid bounded source encodes to those bytes
under [Beta's complete language](../../../../bootstrap/beta/LANGUAGE.md), with
no unchecked well-formedness premise. Invalid source and exhausted capacity are
distinct theory values, neither equal to checker Incomplete.

This theorem captures admission and encoding from Beta's partial relation; it
need not reproduce rejected stdout prefixes, exit codes, diagnostic payloads, or
invalid-byte offsets on failing inputs. That does not relax the compiler's
envelope-first, exact-offset failure contract. Every raw byte, bad form, limit,
and EOF check stays in the total definitions, so no unexamined suffix can yield
Success.

The complete theory covers ASCII, separators, comments, EOF, lowercase registers
and words, all 21 opcode/operand/width rows, little-endian words, `dw`, address
assertions, malformed inputs, source/output limits, overflow, and exact/adjacent
exhaustion — not only cases used by this subject. Fixed constructor words
represent limits without unary millions; no trusted arithmetic, assembler, or
hash shortcut is allowed.

Equal tapes behave identically under Alpha for the same input and limits. This
does not prove the Beta-written evaluator implements Gamma. Byte comparisons,
assembler agreement, digests, or isolated instruction proofs cannot replace the
full encoding root.

## Composition and custody

The [generic checker](../checker/README.md) handles conservative definitions and
equality rules. Artifact definitions, independent root reconstruction, and
untrusted proof production stay here. Definitions are source-owned, and
production runs through the selected bootstrap chain, not a host script.

Closed intermediate equalities may pass source tails, encoder states, and output
fragments. Composing them proves source/tape adjacency separately, zero initial
offsets, matching states, exact endpoints, and full input consumption. Trivia
and assertions consume source without emitting bytes. Cut points act as proof
hints while the owner fixes the composition theorem and endpoints. There are no
gaps, overlaps, dropped assertions, or two-pass fixups. Recursive definitions
consume unchanged immediate constructor children; a computed cursor never proves
structural decrease.

Accepted closure pins the owner, theory, checker, source/tape subjects,
profiles, derivation, and checker outputs. Every kept proof rule needs full
certificate use, positive/mutation tests, and measured size impact; unused
convenience rules should not enlarge the checker.

## Acceptance and feasibility

Full-subject mutations must cover source, tape, assertions, theory identity,
rules, clauses, substitution, premises, sorts, arities, partition joints,
endpoints, and final-root selection. Invalid or exhausted input must never pass
after a valid prefix. Small generic rule tests do not meet this gate.

Measure exact certificate/request bytes, live proof state, comparison and
substitution scratch, stack depth, cumulative pair allocation, and runtime. The
checker profile is distinct from Gamma's; evaluator crashes, timeouts, and
truncated outputs are never verdicts. A profile must satisfy all limits
together, not only tape size.

If certificates grow too large, compare sharing and closed-lemma composition
before adding rules. Weakening the root, allowing unchecked recursion, adding a
trusted assembly rule, or adding a host stage requires
[owner escalation](../../../../bootstrap/MINIMIZATION.md#owner-escalation). The
[encoder candidate](ENCODER_CANDIDATE.md) records the paused design; it is
neither an accepted theory nor a proven resource fit.
