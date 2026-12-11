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

### 1. Compiler-verified arena-region coloring for phased workspaces

**Decision needed:** Should Omega add a compiler-checked phased-workspace mechanism (coloring non-overlapping linear region lifetimes inside a caller-supplied backing extent and synthesizing its symbolic `workspace_bytes(...)` high-water mark), or keep all non-stack memory reuse strictly in library packages (e.g., linear watermark arenas and explicit split/merge)?

**Context:** Streaming systems pipelines—video/image codecs (`omega-prism`), DSP graphs, and multi-pass compilers—avoid heap allocation and OS page faults by accepting a single pre-touched caller-owned workspace buffer and reusing it across frames. Inside a frame, intermediate buffers have runtime-dimensioned sizes (5–40 MiB, dependent on frame dimensions) and non-LIFO lifetimes (e.g., output planes stay live across the whole pipeline while tile-decode grids die before CDEF, whose ping-pong ring reuses their backing and dies before loop restoration).

In `omega-prism`, manually aliasing non-overlapping phase regions inside a single `[u8]` workspace cut 1080p AV1 memory by `6.86×` (`35.4 MB → 5.16 MB`, with 720p decode speeding up to `1.12×` faster than `libdav1d` NEON assembly due to L2 residency and `0` page faults), HEVC by `1.92×` (`4.44 MB → 2.31 MB`), and JPEG 2000 by `1.94×` (`6.72 MB → 3.46 MB`). Today, achieving that requires hand-maintained `u64` offset formulas duplicated between `probe()` and `decode()`, where a single offset mistake causes silent aliasing corruption or brittle bounds proofs. See [wiki/drafts/designs/arena_region_coloring.md](wiki/drafts/designs/arena_region_coloring.md).

**Why it matters:** Omega's explicit state-machine DAG and linear ownership checker (`03_check`) already compute exact region creation, loan, and consumption points—the exact liveness information required for sound offline storage coloring—and already apply `max`-over-disjoint-lifetimes / `+`-over-simultaneous-live accounting to stack frames. Deciding whether to expose this for caller-supplied workspaces determines whether zero-allocation streaming pipelines can get compiler-proved minimal-RAM layouts without unsafe or error-prone manual offset arithmetic, or whether library-level scoped watermark arenas are the permanent ceiling.

**Contracts checked and found silent:**
- [wiki/spec/resources/allocation.md](wiki/spec/resources/allocation.md#monotonic-allocation-and-return) — defines allocation strategies as ordinary checked packages, not compiler primitives; monotonic bump allocators explicitly cannot rewind on individual release (`Release runs value cleanup and returns the exact extent as retired content without rewinding the cursor`), and [Reuse and fragmentation](wiki/spec/resources/allocation.md#reuse-and-fragmentation) leaves non-monotonic reuse fallible unless exact placement evidence is constructed manually.
- [wiki/spec/resources/activation_storage.md](wiki/spec/resources/activation_storage.md#the-bounded-claim) — covers runtime-sized regions only inside activation stack storage with a static compile-time bound fitting stack WCSU, and [Custody](wiki/spec/resources/activation_storage.md#custody) enforces strict LIFO release (`Claims release in reverse establishment order: a claim cannot release while a later-established sibling is still live`).
- [wiki/spec/resources/storage.md](wiki/spec/resources/storage.md#stack-demand-and-backing) — defines `max`-over-mutually-exclusive-branches and `+`-over-simultaneous-live accounting only for stack frames/spills, and [Capacity is not placement](wiki/spec/resources/storage.md#capacity-is-not-placement) states that byte counts never prove contiguous placement without an explicit placement theorem.
- [wiki/spec/resources/extents.md](wiki/spec/resources/extents.md#conservation-and-loans) — defines exact split/merge extent conservation (`parent content = separate(all child content)`), but is silent on compiler-derived offset assignment or symbolic high-water-mark synthesis over a state machine's linear region lifetimes.

**Alternatives:**

- **Option A — Library-only linear `PhaseArena` (no language or compiler change):** Keep [allocation.md](wiki/spec/resources/allocation.md) strictly package-owned. Ship a checked linear watermark/phase arena in libraries (using existing linear tokens for scoped `mark`/`retire` and explicit `max_cut` planners). Zero compiler complexity, but limited to LIFO-nested phase scopes and requires authors to keep `probe()` sizing in sync with `run()` manually.
  ```omega
  // Ordinary Omega today (no new syntax):
  let tile_phase_mark: PhaseMark = begin_phase(@mutable phase_arena);
  let grids_claim: ClaimResult = claim_cache_line_aligned(@mutable phase_arena, grid_bytes);
  decode_tiles(workspace_buffer, output_planes, grids_claim.span);
  retire_phase(@mutable phase_arena, tile_phase_mark); // rewinds cursor; CDEF reuses grids' backing
  let cdef_ring_claim: ClaimResult = claim_cache_line_aligned(@mutable phase_arena, cdef_ring_bytes);
  ```
- **Option B — Compiler-verified `workspace` region coloring (language + `03_check` pass):** Add a closed workspace declaration whose linear region tokens are claimed and retired across a machine's states. The compiler extracts the interference graph from linear liveness, assigns 64-byte-aligned non-overlapping offsets (including non-LIFO handoffs like `A↔B`, `B↔C`, `A` shares with `C`), synthesizes the exact symbolic `workspace_bytes(...)` high-water bound, and lowers claims to zero-cost checked offset projections over caller-supplied backing.
  ```omega
  workspace Av1FrameWorkspace(width: u64, height: u64) {
      region output_planes:        [u8; plane_bytes(width, height)] align 64;
      region tile_mode_info_grids: [u8; grid_bytes(width, height)]  align 64;
      region cdef_ping_pong_ring:  [u8; cdef_ring_bytes(width)]     align 64;
  }
  ```
- **Option C — Phased adoption (Recommended):** Ship Option A in libraries now (`omega-prism`'s `frame/arena.omg`) to eliminate manual offset math immediately with zero compiler risk, collect real codec/pipeline usage data on how often non-LIFO interference graphs arise in practice, and revisit Option B as a post-port compiler pass once the Omega-written compiler is self-hosted.
