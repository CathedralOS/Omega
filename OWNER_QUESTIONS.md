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

<a id="standalone-law-expansion-limit"></a>

### 1. Should the root Build’s expansion limit also govern standalone mathematical laws?

A Build author needs to know when raising the expansion limit can finish a proof. The [proof-work policy](wiki/spec/build/configuration.md#proof-work-policy) governs automatic record-index compatibility proofs. The [compiler request contract](wiki/spec/build/compiler_request.md#outcomes) assigns code 38 to exhaustion “during an automatic record-index compatibility proof” and requires the internal row of the unproved obligation. Neither defines how to report the same expansion when proving a machine’s mathematical postcondition independently of any record index.

The [four-term law](samples/spec/build/proof_expansion_terms/local/main.omg) proves distributivity over two sums. With a grant of four summands the Rust compiler accepts it. Changing only the grant to three produces an ordinary error (exit 1) naming the four required summands. A compiler client cannot read a structured incomplete result for this case.

I recommend adding this rule to the proof-work policy and the code 38 contract. “The root expansion allowance also applies when automatic discovery expands a product to prove a standalone mathematical law. Exhaustion reports code 38 with the effective allowance, the required summand count, and the internal row of the law obligation left unproved.” This lets a client identify the exhausted allowance and retry either proof. If the allowance should apply only to record-index compatibility, standalone law discovery needs its own exhaustion policy.

<a id="issued-membership-after-field-write"></a>

### 2. Which field writes preserve a membership granted by an issuer?

A driver receives a buffer from a provider and lends it to a foreign reader. After completion the driver owns the same buffer and needs to write its next value. The [issuance rule](wiki/spec/resources/authority.md#external-roots-and-issuance) requires a provider grant for fresh content. The [access policy](wiki/spec/resources/access.md#plans-and-admitted-supply) says that `IssuedBy` adds no writer restriction. The [domain rule](wiki/spec/language/domains.md#carrier-exact-membership) says mutation invalidates subject-bound facts “unless preserved or re-proved.” It leaves open which part of an issued value the issuer’s endorsement covers when the value’s declared predicates and content stay true.

The [released buffer](samples/spec/build/foreign_retained_shared_borrow/controls/released_write/main.omg) has a constant declared quantity of one. Writing 91 into its value field changes neither that quantity nor the identity of the buffer. The checker still requires the writer to be an issuer. The same rule currently protects a [stamped ticket](source-rust/subsystems/compiler/source-to-psi/pipeline/06_lowered-program-to-checked-program/src/tests/domains/routed_domain_writes.rs) whose amount is changed after stamping. Its marker has no predicate that mentions the amount. Moving the buffer assignment into a separately authorized update machine already type-checks after completion and rejects a call while the reader holds the loan. The open case is a direct write by an ordinary holder.

I recommend adding this sentence to the domain rule. “An issuer endorses the complete value at the qualified place. A write beneath that place requires an authorized establishment route to retain the endorsement.” This preserves the stamped-ticket guarantee. A driver can place the issued qualification on a separate field beside its writable payload. The alternative is to bind provenance to the identity of the live claim and require only the declared predicates and content to survive a write. The driver could then keep the whole-buffer qualification, but changing the amount of the predicate-free ticket would also preserve its stamp. Either rule must still reject an overlapping write while the foreign reader holds its loan.
