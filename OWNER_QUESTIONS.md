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

### 1. Foreign shared-library exports and relocatable static data (`foreign-shared-library-exports`)

- **Customer / use case:** Building foreign-facing C-ABI shared libraries (Windows `.dll`, Linux `.so`, macOS `.dylib`) such as CLAP and VST3 audio plugins in plain Omega, replacing the temporary `#7724` `OMEGA_WINDOWS_DLL` / `clap_entry` shortcut in `image-pe`.
- **Contracts checked and found silent:**
  - [wiki/spec/build/declarations.md](wiki/spec/build/declarations.md) (`BuildProduct` covers `Package`, `Application`, `Workspace`, `InterpretedBuild`, not a foreign-facing shared library).
  - [wiki/spec/build/provider_selection.md](wiki/spec/build/provider_selection.md#independent-library-exports-and-owned-providers) and [wiki/spec/build/component_publication.md](wiki/spec/build/component_publication.md) (`Build::export_provider` covers Omega-to-Omega component slots, not named C-ABI function/data exports).
  - [wiki/spec/build/foreign_bindings.md](wiki/spec/build/foreign_bindings.md) (covers inbound foreign imports and function tables, not outbound foreign symbol exports).
  - [wiki/spec/build/external_roots.md](wiki/spec/build/external_roots.md) and [wiki/spec/language/constants.md](wiki/spec/language/constants.md) (do not specify authored relocatable immutable static records containing function pointers or process-lifetime mutable static storage for foreign-loaded libraries).
- **Decisions needed:**
  1. **Build surface:** Should foreign shared-library exports use a new `BuildProduct::SharedLibrary { name }` plus `Build::export_native::<Decl>(plan, target, "symbol")`, or extend `BuildProduct::Package` / `Build::export_provider` with an explicit foreign-ABI export mode?
  2. **Source surface for static data:** How should Omega declare (a) relocatable immutable static records with closed C layout containing function/data pointers (e.g. `clap_entry`), and (b) process-lifetime mutable static storage in `.data`/`.bss` that satisfies [concurrency.md](wiki/spec/language/concurrency.md) when entered from foreign-managed threads?
- **Design draft:** [wiki/drafts/designs/foreign_shared_library_exports.md](wiki/drafts/designs/foreign_shared_library_exports.md)
