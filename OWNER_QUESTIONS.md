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

### 1. Launching executables produced during an `omega run` session

**Decision needed:** Should `omega run` keep startup-only executable identity pinning for `ProgramLaunch`, or add an explicit opt-in grant allowing a script to execute a binary compiled inside a granted writable directory during the same run?

**Why it matters:** Build-and-verify scripts replacing Python across `Squalr-Omega`, `Cathedral`, and `omega-prism` compile a target binary (via `omega build` or a host C compiler) and immediately run that freshly produced executable to verify its output. Under the current grant rule, a single `omega run` script cannot execute any binary that did not already exist with its final file identity before `omega run` started, forcing an outer shell script to split build and execution across separate `omega run` invocations.

**Contracts checked:**
- [Launching a program from a Build](wiki/spec/build/program_launch.md#grant-and-delegation) states: *"The host resolves the external locator at grant creation and pins the executable's identity and runtime files through launch; replacing the file at that path later cannot authorize the new binary."*
- [Runtime Product launches](wiki/spec/build/program_launch.md#runtime-product-launches) applies the same startup-pinned grant model to `omega run --run-program`.
- [Command-line tools](wiki/spec/build/command_line.md#runtime-directory-mappings) provides no opt-in grant for launching newly built outputs produced inside a granted writable mount.

**Alternatives:**
- **Option A (keep startup pinning):** Preserve the current trust boundary strictly: `omega run` can launch only pre-existing executables pinned at startup, and build-then-run workflows must either use `omega build --compare-tests` (for Omega targets) or split build and execution in an outer shell driver.
- **Option B (explicit scoped build-output launch grant):** Keep `--run-program` startup-pinned by default, and add an explicit opt-in CLI grant (for example, `--run-allow-exec-dir <guest-dir>`) that permits launching newly created executables confined to a specific writable guest directory under the same timeout, no-ambient-env, and read/write confinement rules.

**Dependent work:** Replacing build-then-run Python orchestration scripts in `Squalr-Omega` (`tools/native_probe_driver.py`, native execution leg of `tools/verify`), `Cathedral` (`tools/ports/*/check.py`, `tools/storage-lab/build.py`), and `omega-prism` (`tests/m4_aac/verify_*.py`, `tests/m2_frame_scale/run.sh` callers).


