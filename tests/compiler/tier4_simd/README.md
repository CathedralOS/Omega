# SIMD compiler comparisons

Run `omega build --compare-tests tests/compiler/tier4_simd/build.omg` on a hosted target.
The six tests check expected results in each engine and compare the executions. Both
encoders run on the host. The tests inspect the bytes they emit for x86-64 and ARM64.

| Case | What a mismatch would mean |
| --- | --- |
| `structural_word_boundary` | A group split across mask words changed the first top-level comma, or the producer accepted a short destination. |
| `translated_order` | Displacement arithmetic wrapped, a strict inequality lost its successor, or one source used a different source's distance. |
| `scoped_premises` | A branch assumption escaped its scope or a pruned row supplied evidence. |
| `mixed_x86_forms` | A register extension, immediate width, memory displacement, frame address, copy template or refusal changed. |
| `mixed_arm64_forms` | A register field, scaled offset, page transfer, copy pair or refusal changed. |
| `full_group_and_partial_group` | A lane was lost across the sixteen-row boundary or a spilled operand used the wrong reload. |

## Where the reference operations live

[Token indexing](../../../source/subsystems/compiler/source-to-psi/representations/tokens/structural.omg)
runs after lexical fixups. Omega retains trivia, so the next start and final source
length supply the exact exclusive ends. The [token package](../../../source/subsystems/compiler/source-to-psi/representations/tokens/build.omg)
also checks every possible token byte against the structural vocabulary.

[Proof search](../../../source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/search/translation.omg)
works on checked subject identities and exact signed displacements. It groups active
relations once per closure. A dependency on a pending destination forces publication
before the next read. The [lane operations](../../../source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/proofs/search/simd_kernels.omg)
test strict succession, signed overflow, and unsigned subtraction bounds before
publishing a witness. Opaque arithmetic stays opaque.

[Hosted emission](../../../source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/emit_pipeline/image/body_batch.omg)
packs independent fields out of order, then publishes them in instruction order.
Omega represents frame homes as one-based word slots. The terminator owns the
epilogue and final return. The [emitter suite](../../../source/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/emit_pipeline/build.omg)
checks complete images, control flow, live flags and call patches.
