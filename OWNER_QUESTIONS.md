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

<a id="generic-machine-callback-instantiation"></a>

### 1. May a generic machine fill a non-generic callback binder by instantiating its static parameters from the binder's signature?

- **Customer:** A helper that takes one callback for buffers of a fixed length and is handed a general machine written for any length: a checksum over `[u8; N]` passed where `machine(value: @[u8; 16]) -> u64` is expected, or a codec stage selected per frame size. The facts family `named_const_callable_family` (18 programs) passes `measure<'borrow, const Length: u64>(value: @'borrow [u8; Length]) -> u64` to `apply<const Count: u64, const Callback: CountedCallback<Count>>`, where `data CountedCallback<const Count: u64> = machine(value: @[u8; Count]) -> u64`, written `apply::<FOUR, measure>(@four)`.
- **Contracts checked:** [generics, nested contracts and proof families](wiki/spec/language/generics.md#nested-contracts-and-proof-families) ("Parameters on the alias name are supplied when naming the type; parameters on the signature are supplied when calling the callback"; "Selected arguments must satisfy the full callable contract"), [generics, invocation-lifetime families](wiki/spec/language/generics.md#invocation-lifetime-families) (lifetime binders match by fresh instantiation; "Type-generic callable families similarly check every admitted type alternative. Consumers prove each demanded application fits the declared family rather than inferring an interface from current uses"), and stage 04 `passes/specialization/conformances/callable_binder.rs` `binder_shape`, which requires the callback and the binder to declare the same static parameters and refuses with "its static parameters do not match the binder's".
- **Ambiguity:** The pages say how a callable type's own signature parameters are supplied and that a selected argument must satisfy the full contract, but none says whether naming a generic machine without its static arguments, where the binder has none, instantiates it from the binder's parameter types (`Length := Count`) or is refused. The lifetime rule creates fresh binders for invocation lifetimes, which suggests matching by instantiation, while "rather than inferring an interface" suggests refusal.
- **Options:**
  1. **Instantiate from the binder (recommended):** when every static parameter of the supplied machine is fixed by matching its parameter and result types against the binder's closed signature, the argument names that instance (`measure::<Count>`), and the full contract is then checked as for any selected callable. A parameter the signature does not fix is still refused. The 18 programs are accepted as written.
  2. **Require the instance to be written:** the argument must name a non-generic callable, so the programs write `apply::<FOUR, measure::<FOUR>>(@four)`. The binder matcher stays as it is.
  3. **Require a generic binder:** the binder declares the parameter on its signature (`machine<const Length: u64>(value: @[u8; Length]) -> u64`) and `apply` supplies it at the call (`Callback::<Count>(value)`).
- **Status:** Raised from the `named_const_callable_family` sample failures (2026-12-04); awaiting Zac + Jarod ruling.

<a id="reference-recast-backing-footprint"></a>

### 2. Does a recast of one borrowed array element to a wider record borrow the bytes that record covers?

- **Customer:** Code that reads a fixed-layout record sitting at an offset inside a byte buffer, such as a packet header, a descriptor ring entry or a file-format record, by viewing the bytes in place instead of copying them. The facts family `reference_recast_backing_footprint` (18 programs) writes `let view: @Pair = @bytes[1] as @Pair;` over a live `[u8; 4]`, where `Pair` is two `u8` fields, and expects the view to cover bytes 1 and 2 and to block a write to `bytes[2]` while it lives. The probe `samples/cli/probes/descriptor_walk` writes `@main.buf[off] as @Desc` over a `[u8; 48]` buffer the same way.
- **Contracts checked:** [recasts, access authority and concurrent observation](wiki/spec/layouts/recasts.md#access-authority-and-concurrent-observation) ("Every storage operation enabled by the target view must be authorized by the source access and its established evidence. A recast cannot add read, write, or concurrent-mutation permission"), [recasts, shared and mutable views](wiki/spec/layouts/recasts.md#shared-and-mutable-views) ("A runtime byte offset needs proved alignment congruence before supporting multi-byte elements"), and the checker test `representation_views.rs` ("One borrowed byte does not grant access to its siblings"), which expects `@receiver.stat_buf[0] as @...` to be refused. Today stage 06 `storage/places/loans/formation.rs` refuses every such recast as an internal error, "reference formation changes its captured referent type".
- **Ambiguity:** The access rule reads as if `@bytes[1]` authorizes only byte 1, so a two-byte target would add read permission over byte 2. But no page says whether element-borrow syntax followed by a recast names the source element alone, or the window the target needs from that element onward. Writing the window explicitly is not available as a workaround either: `@bytes[1..3]` over an owned mutable local array is refused today ("range of a collection that is not a shared view").
- **Options:**
  1. **The recast borrows the window (recommended):** `@a[i] as @T` borrows bytes `i` to `i + size_of(T)` of `a`. The checker proves that the window fits inside `a`, and that `i` is aligned when `T` needs alignment. The loan covers the whole window, so a write to any byte in it conflicts. The source access is then the window, so the access rule holds unchanged. The test that refuses `stat_buf[0]` flips to accepting it when the record fits. The 18 programs are accepted as written, and the probe still needs its alignment proof.
  2. **Write the window explicitly:** `@a[i] as @T` stays refused, but with a user-facing diagnostic instead of an internal error. Authors write `@a[i..i + 2] as @Pair`, and the checker gains ranges over owned arrays. The family and the probe are rewritten to that form.
  3. **Element recasts only to same-size targets:** a single element may be recast only to a type of the element's own size, and wider views must start from a whole array or slice borrow (`@a as @[u8]` first).
- **Status:** Raised from the `reference_recast_backing_footprint` sample failures and the `descriptor_walk` probe (2026-12-04); awaiting Zac + Jarod ruling.

<a id="exclusive-reference-read-in-a-later-argument"></a>

### 3. May a later argument of one call read through an exclusive reference that an earlier argument passes on?

- **Customer:** Protocol and simulation state machines that hand their whole state to the next state together with one field of it, `transition { _ -> store(protocol, final, protocol.position) }` where `protocol: @mutable Protocol`. Four programs write this: `samples/cli/probes/stage_vector_match` (`report(main, main.stage.values)`), `samples/cli/scientific/layered_particle_settling` (`iterate(main, main.steps, 1)`), `samples/cli/scientific/blackbody_band_radiometry` (`io::protocol::read::fractional`) and `samples/cli/scientific/orbital_dynamics` (`io::protocol::read::guarded_store`).
- **Contracts checked:** [evaluation schedule](wiki/spec/language/expressions.md#evaluation-schedule) ("Named machine call | All authored arguments left to right"), [ownership, borrows and aliases](wiki/spec/language/ownership.md) ("Passing a reference by value moves or copies its loan carrier"; "exclusive children suspend the matching parent branch"; "Existing mutable references still forward normally under move and reborrow rules", expressions.md), and stage 05 `read/invocations/calls/loans.rs` `lent_storage_is_untouched`, which refuses all four with "not supported yet: call argument that names storage another argument lends" because lowering forms the call's loans together at the call.
- **Ambiguity:** Read literally, the first argument moves or reborrows `protocol` before the third argument runs, so `protocol.position` reads through a moved carrier or a suspended parent and the call is wrong. No page says whether a call argument's exclusive loan is only reserved until the callee starts, which would let later arguments read (but not write) the same storage, as the four programs assume.
- **Options:**
  1. **Strict left to right (recommended):** the call is refused as a use after transfer or a read under an exclusive loan. Authors read the field first (`let position: i32 = protocol.position; store(protocol, final, position)`), and the four programs are rewritten that way. This needs no new rule.
  2. **Reserved exclusive loans:** an exclusive loan formed for a call argument is only reserved until every argument has been evaluated. Later arguments may read, but not write, move or lend mutably, the reserved storage. The checker models the reservation, and the four programs are accepted as written.
- **Status:** Raised from the `SAMPLE-SECTOR-UNJUDGED-SITES` refusal-site work (2026-12-04); awaiting Zac + Jarod ruling.
