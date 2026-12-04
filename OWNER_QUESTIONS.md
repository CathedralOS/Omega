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

<a id="reference-recast-backing-footprint"></a>

### 1. Does a recast of one borrowed array element to a wider record borrow the bytes that record covers?

- **Customer:** Code that reads a fixed-layout record sitting at an offset inside a byte buffer, such as a packet header, a descriptor ring entry or a file-format record, by viewing the bytes in place instead of copying them. The facts family `reference_recast_backing_footprint` (18 programs) writes `let view: @Pair = @bytes[1] as @Pair;` over a live `[u8; 4]`, where `Pair` is two `u8` fields, and expects the view to cover bytes 1 and 2 and to block a write to `bytes[2]` while it lives. The probe `samples/cli/probes/descriptor_walk` writes `@main.buf[off] as @Desc` over a `[u8; 48]` buffer the same way.
- **Contracts checked:** [recasts, access authority and concurrent observation](wiki/spec/layouts/recasts.md#access-authority-and-concurrent-observation) ("Every storage operation enabled by the target view must be authorized by the source access and its established evidence. A recast cannot add read, write, or concurrent-mutation permission"), [recasts, shared and mutable views](wiki/spec/layouts/recasts.md#shared-and-mutable-views) ("A runtime byte offset needs proved alignment congruence before supporting multi-byte elements"), and the checker test `representation_views.rs` ("One borrowed byte does not grant access to its siblings"), which expects `@receiver.stat_buf[0] as @...` to be refused. Today stage 06 `storage/places/loans/formation.rs` refuses every such recast as an internal error, "reference formation changes its captured referent type".
- **Ambiguity:** The access rule reads as if `@bytes[1]` authorizes only byte 1, so a two-byte target would add read permission over byte 2. But no page says whether element-borrow syntax followed by a recast names the source element alone, or the window the target needs from that element onward. Writing the window explicitly is not available as a workaround either: `@bytes[1..3]` over an owned mutable local array is refused today ("range of a collection that is not a shared view").
- **Options:**
  1. **The recast borrows the window (recommended):** `@a[i] as @T` borrows bytes `i` to `i + size_of(T)` of `a`. The checker proves that the window fits inside `a`, and that `i` is aligned when `T` needs alignment. The loan covers the whole window, so a write to any byte in it conflicts. The source access is then the window, so the access rule holds unchanged. The test that refuses `stat_buf[0]` flips to accepting it when the record fits. The 18 programs are accepted as written, and the probe still needs its alignment proof.
  2. **Write the window explicitly:** `@a[i] as @T` stays refused, but with a user-facing diagnostic instead of an internal error. Authors write `@a[i..i + 2] as @Pair`, and the checker gains ranges over owned arrays. The family and the probe are rewritten to that form.
  3. **Element recasts only to same-size targets:** a single element may be recast only to a type of the element's own size, and wider views must start from a whole array or slice borrow (`@a as @[u8]` first).
- **Status:** Raised from the `reference_recast_backing_footprint` sample failures and the `descriptor_walk` probe (2026-12-04); awaiting Zac + Jarod ruling.

<a id="sample-engine-exclusion"></a>

### 2. May a sample that one engine cannot run declare that engine disabled, the way a registered test can?

- **Customer:** The repository sample gate (`mbx xtask sample-gate`), which runs every program sample natively and under Psi and passes it only on native/Psi agreement. 52 samples on the Linux gate of 2026-12-04 cannot reach agreement by construction, and each has a correct native result:
  - 39 bind foreign symbols from fixture libraries that only the native build links (`zero_leaf_make`, `arraydiv`, `nesteddiv`, `darwin_stat`);
  - 10 read `code_layout::<Machine>()`, which has no regions under interpretation;
  - 3 call ALSA `snd_pcm_open`, for which the interpreter has no trusted host adapter.

  The interpreter once ran such imports through a native sponsor; #7171 ("psi: enforce standalone Psi directory grants without host fallback") removed that fallback from standalone runs to keep them contained.
- **Contracts checked:**
  - [Testing, engine policy](wiki/spec/build/testing.md) lets a registered test write `TestGroup::engine(group, target, TestEngine::Psi, TestEnginePolicy::Disabled)`. It also says "Missing host adapters or engines are never a pass", and that "Every enabled test must run on at least one engine".
  - [Standalone interpretation](wiki/spec/build/embedding.md#standalone-interpretation) says "`code_layout::<Machine>()` cannot describe native regions for a purely interpreted body because none exist", and that `--target` "still runs the interpreter".
  - The sample gate's `agreement()` (`tools/xtask/src/samples/application.rs`) has no engine policy: a sample's Psi run that stops for a missing adapter fails the sample.
- **Ambiguity:** The engine policy is defined for registered `build.omg` tests, not for repository samples. Nothing says whether a sample may carry the same declaration, or whether every sample must run on both engines.
- **Current sentence (testing.md):** "Every enabled test must run on at least one engine, and every scheduled run must pass."
- **Proposed text:** "A repository sample may disable one engine for one target with the same `TestEnginePolicy::Disabled` declaration a registered test uses, naming the reason (a foreign library only the native build links, a native-only observation such as `code_layout`, or a host service without an interpreter adapter). The sample gate reports such a sample as run on one engine, never as agreement, and a sample with every engine disabled fails."
- **Reason:** It keeps the spec's existing engine-policy mechanism as the only way to exclude an engine, so the gate never has to guess and never counts a missing engine as a pass. It also keeps #7171's containment: no fallback to native code from a standalone Psi run.
- **Options:**
  1. **Samples use the test engine policy (recommended):** as in the proposed text.
  2. **Every sample runs on both engines:** these 52 samples stay failing until the interpreter gains adapters for fixture libraries and ALSA, and the `code_layout` samples move out of the sample corpus.
  3. **Restore a native sponsor for gate runs only:** the gate's Psi run may call native imports, which #7171 removed from standalone runs.
- **Status:** Raised from the Linux sample-gate failure grouping (2026-12-04); awaiting Zac + Jarod ruling.
