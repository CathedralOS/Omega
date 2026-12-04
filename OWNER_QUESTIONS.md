# Owner Questions

Only the two owners, Zac and Jarod, answer an entry. An owner's word in a
session is the ruling. To close an answered question at the owner's direction,
update the governing documentation or specification, point existing references
there, and remove the question from this queue in the same PR. Track any
remaining implementation work in the owning task.

Only unresolved owner-level language or architecture decisions belong here.
Settled decisions live in the specification and language guide; implementation
and deliberately deferred research live in `TASKS.md`. Questions are numbered
consecutively; pruning or adding one requires updating every repository
reference in the same change.

Question numbers are mutable queue positions, not permanent decision identities.
Code, canaries, and settled documentation must cite a stable named decision or
the governing guide section rather than an owner-question number. A settled
decision's durable identity does not change when this queue is pruned.

Psi representation and encoding design is delegated; human review is deferred
under [the current policy](source-rust/subsystems/compiler/psi/README.md#changes-to-psi).
Missing IR operations or a schema change needed for accepted behavior are
implementation work, not owner questions.

Before a proposed surface becomes an owner question, audit whether it is
implemented, whether any authored source uses it, and whether ordinary Omega
already expresses the customer. An unimplemented, unused spelling that adds no
capability beyond existing checked machines is retired rather than redesigned.
Hypothetical future utility does not by itself preserve syntax; a concrete
customer requiring a distinct capability may propose a new surface later.

Every `OWNER-BLOCKED` escalation must name an independently motivated product
requirement or credible external use case. Existing corpus use is not required.
A test, experiment, benchmark, or implementation task cannot be the sole
motivation, and machinery introduced only to support such work is removed or
kept non-authoritative rather than promoted into an owner decision.

Application ports, including Squalr, are implementation customers, not a separate
class of owner questions. Port shape, API adaptation, missing library operations,
and compiler rejections stay with the implementer under the existing contracts.
Escalate only a specific unresolved language, architecture, or trust rule, citing
the contracts that leave it open. The application may motivate that question;
its name or a workaround does not establish one. Do not ask the owner to approve
ordinary port choices or treat a workaround as permission to reduce acceptance.

Apply the same test to security machinery. Omega owns only claims it can
enforce at its actual compiler, package, and artifact boundaries. A proposal
that merely restates host operating-system, credential, transport, or operator
trust must be deleted or delegated to that owner rather than dressed as an
Omega guarantee. If the boundary or enforceable claim is genuinely ambiguous,
promote that narrow ambiguity here before adding machinery.

Bootstrap construction follows the owner's [variant mandate](bootstrap/MINIMIZATION.md).
Architecture exploration and implementation within that mandate are delegated.
Unresolved changes outside it belong in [OWNER_QUESTIONS_BOOTSTRAP.md](OWNER_QUESTIONS_BOOTSTRAP.md).
This file continues to own product-language questions.

Name the contracts checked and found silent. A question that cannot cite them
has not shown its decision is open. Specifications are organized by mechanism
while questions arrive by symptom, so the answering clause is routinely in a
document whose subject is not the question's: a containment rule sits with
activation inputs rather than with the vocabulary it confines, and an
instantiation rule sits with contract import rather than with the value class
it instantiates. A reviewer verifies those citations before the framing.

## Open questions

<a id="fact-only-citation-ownership"></a>

### 1. Does a fact-only citation transfer a non-`copy` argument it receives by value?

- **Customer:** The `representation_agreement` sample family (TASKS.md row 30). `use_agreement<Frame, ...>(value: Pair, frame: Frame, malformed: Frame)` cites `Agreement::encode_valid(value, frame)`, `Agreement::decode_covers(frame)`, `Agreement::round_trip(value, frame)` and then calls `require_round_trip::<Frame, Encode, Decode>(value, frame)`. `Frame` has no `copy` property, so the compiler refuses the second use of `frame` ("owned storage is used after its value was transferred").
- **Contracts checked:**
  - [Ownership, establishment and erasure](wiki/spec/language/ownership.md#establishment-and-erasure): "moves, calls, returns, receives, and storage operations transfer it rather than copying it", and "Explicitly erased Type witnesses likewise keep their identity, multiplicity, validity, and conservation."
  - [Contracts](wiki/spec/proofs/contracts.md#citation-and-induction): "the compiler erases fact-only calls", and "Fact-only calls emit no runtime call or work."
  - The sample's README: "A checked, fact-only citation performs no runtime write; an abstract subject alone cannot invalidate the facts it establishes. Mutable, linear and effectful calls retain their ordinary ownership and mutation obligations."
- **Ambiguity:** The spec says a call transfers ownership and that erasure keeps multiplicity, and separately that a fact-only call emits no runtime work. It does not say that a fact-only call leaves its by-value arguments owned by the caller. The README reads it that way for an affine (non-`copy`, non-`linear`) generic argument.
- **Reading the compiler follows now:** A fact-only call transfers its by-value arguments like any call, because ownership.md names calls without exception. Under that reading the sample needs `Frame [copy]` (as its concrete frames already are) or a borrowed `@Frame` parameter.
- **Options:**
  1. **Calls transfer, the sample changes (recommended):** the spec text stays as written, and the sample declares `Frame [copy]` or borrows the frame.
  2. **Fact-only calls do not transfer affine arguments:** the checker treats a call whose callee emits no runtime work as a non-consuming use of its affine by-value arguments, and keeps linear arguments transferred. This needs a sentence in ownership.md.
- **Status:** Raised from the `representation_agreement` sample (2026-12-04); awaiting Zac + Jarod ruling.
