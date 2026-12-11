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

### 1. CPU-feature declarations and checked runtime witnesses for Layer 0 SIMD

**Decision needed:** Which Build declarations and runtime proofs should satisfy a Layer 0 SIMD instruction's CPU-feature obligation in Phase 1B?

**Context:** Phase 1 requires proof of the instruction's features (`sse2`, `ssse3`, `sse4_1`, `avx2`, `fma`, `avx512f`, `avx512bw`, `pclmulqdq`, `neon`, `dotprod`, `pmull`). The [x86-64 Build deployment setting](source-rust/subsystems/compiler/build/inputs/declarations/prelude/declarations/deployment.omg) exposes only `Baseline` and `AvxFma3`. The AArch64 Build surface exposes baseline NEON only. The internal catalogs already carry finer-grained requirements ([#10046](https://github.com/CathedralOS/Omega/pull/10046), [#11913](https://github.com/CathedralOS/Omega/pull/11913)), and the SIMD library already uses [AVX2 assembly](source/library/system/simd/i32x8.omg). The source form for declaring those deployment guarantees or establishing a runtime feature witness is open.

**Why it matters:** A scanner such as Squalr needs one baseline-hosted executable that can select AVX2 or AVX-512 on machines that support it and fall back on other machines. A deployment with a known CPU floor can use the same kernels without a runtime probe. See the [scanner workload audit](wiki/drafts/designs/simd_architecture_plan.md#evidence-from-a-real-production-simd-user-squalr).

**Contracts checked and found silent:**
- [Build configuration](wiki/spec/build/configuration.md#exact-target-requests) keeps the target schema toolchain-owned. [Multi-target compilation](wiki/spec/build/configuration.md#multi-target-compilation) keeps Build selections in target-keyed rows and checks ISA compatibility per realization. Neither defines fine-grained authored feature sets.
- [Instruction obligations](wiki/spec/language/assembly.md#instruction-obligations) requires checked target-feature evidence. [SIMD realization](wiki/spec/language/simd.md#memory-and-realization) and the [Phase 1 plan](wiki/drafts/designs/simd_architecture_plan.md#phase-1-value-type-vectors-and-cpu-feature-contracts) leave the source declaration and runtime witness contract open.

**Alternatives:**
- **Option A (typed Build target feature sets):** Let each target row declare a toolchain-defined, architecture-specific set of deployment guarantees. Keep `Baseline` and `AvxFma3` as presets. Normalize implied features using the catalog and reject features from the wrong architecture. Examples include x86-64 `Avx2`, `Fma`, `Avx512f`, `Avx512bw`, and `Pclmulqdq`, and AArch64 `DotProd` and `Pmull`. The normalized row discharges the ISA requirement for its realization with no runtime probe. That artifact requires the declared CPU floor.

  Proposed Omega Build spelling for a Linux x86-64 deployment that guarantees AVX2 and FMA:

  ```omega
  machine build(builder: @mutable BuildPlan) {
      builder.target_features.linux_x86_64 =
          X86TargetFeatures::Baseline + X86TargetFeature::Avx2 + X86TargetFeature::Fma;
  }
  ```

  A kernel in that Build row can use the AVX2 instruction directly:

  ```omega
  machine add_i32x8<'left, 'right>(left: @'left[i32; 8], right: @'right[i32; 8]) -> [i32; 8] {
      mutable out: [i32; 8];
      asm { vpaddd_i32x8 out, left, right }
      out
  }
  ```

- **Option B (checked runtime CPU-feature witness):** A `{system}/cpu` probe machine returns a checked transition carrying a feature-specific `Granted` witness on success. The probe proves execution support. On x86-64, AVX2 requires CPUID evidence and OS-enabled XMM/YMM state. The existing lowered-form checker discharges the catalog obligation where the matching witness is live and its execution-context guarantee still holds. An unsupported arm, a join that loses the fact, and a plain Boolean all leave the obligation open. The baseline executable can dispatch at runtime, with the cost of probing and supplying a fallback. The proposed contract uses zero new keywords and zero `Unsafe`.

  Proposed Omega witness API in a baseline x86-64 kernel:

  ```omega
  use {system}/cpu.omg;

  machine add_i32x8<'left, 'right>(left: @'left[i32; 8], right: @'right[i32; 8]) -> [i32; 8] {
      match |cpu|::probe_avx2() {
          |cpu|::Avx2Probe::Supported { witness } -> {
              mutable out: [i32; 8];
              asm { vpaddd_i32x8 out, left, right }
              out
          },
          |cpu|::Avx2Probe::Unsupported -> add_i32x8_scalar(left, right),
      }
  }
  ```

  Here `Supported` binds the checked AVX2 proof in `witness`, and `add_i32x8_scalar` is the baseline fallback. The declaration and probe spellings above illustrate the proposed APIs.

**Recommendation:** Approve both as ways to discharge the same catalog obligation. Land typed Build guarantees first for fixed deployments, then add checked witnesses for baseline dispatch. Keep the instruction's feature requirement explicit through lowering so the checker can discharge it from live runtime evidence or preserve it for validation against each realized Build row. Refuse realization if neither route proves the requirement.

**Dependent work:** Phase 1B feature admission and refusal tests for Layer 0, followed by checked multi-width dispatch for portable SIMD.
