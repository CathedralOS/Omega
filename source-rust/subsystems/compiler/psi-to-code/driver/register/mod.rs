//! Register machines select instructions and assign homes before emission.

// Mechanism (Notes Last Updated: 2026-12-18)
//
// `produce` is the single register-machine dispatch point after `driver` has
// admitted providers and verified producer authorization:
//   - `Riscv64`: delegates to `riscv64::produce` for a standalone static Linux
//     console executable (subsystem 3, no linked components, no cohorts).
//   - `Alpha`: delegates to `alpha::produce` for a single raw `AlphaTape`
//     executable without linked components or cohorts.
//   - Hosted test cohort (`cohort.is_some()`): prepares a shared cohort object
//     via `image::prepare_cohort_program_image`, attaches component products,
//     and emits one image per cohort entry.
//   - Standard native image (x86-64 / AArch64): prepares the fragment object
//     via `image::prepare_program_image`, attaches component products and
//     optional stage originals, and emits the final `FinishedNativeImage`.
//
// Hosted targets retain a roster for interprocedural analysis. Alpha and
// RISC-V stream selection through allocation via compile_body::stream_functions.

// Scope Boundary
//
// We dispatch admitted register-machine realizations to their target emitter
// and attach linked component products. Stack-machine (WebAssembly) lowering
// lives in `driver::stack`, and fragment-object assembly lives in `driver::image`.

mod alpha;
pub(crate) mod compile_body;
mod riscv64;
pub(crate) mod tier3_trial;

use super::observations::{NativePipelineObservation, NativePipelineStage};
use super::{AdmittedRealization, Cohort, Produced, image};
use artifacts::compile_timings::{BoundaryCounts, StageMeta};
use diagnostics::Diagnostic;

pub(crate) struct RegisterWorkers;

impl instruction_selection::FunctionRanges for RegisterWorkers {
    fn workers() -> usize {
        worker_budget::current_workers()
    }
    fn join<Left: Send, Right: Send>(
        left: impl FnOnce() -> Left + Send,
        right: impl FnOnce() -> Right + Send,
    ) -> (Left, Right) {
        worker_budget::join(left, right)
    }
    fn map<T: Send, R: Send>(jobs: Vec<T>, run: impl Fn(T) -> R + Sync + Send) -> Vec<R> {
        use worker_budget::prelude::*;
        jobs.into_par_iter().map(run).collect()
    }
}

impl native_pcc_verifier::ParallelExecutor for RegisterWorkers {
    fn workers(&self) -> usize {
        worker_budget::current_workers()
    }

    fn for_each_indexed<Item: Send, Run: Fn(usize, &mut Item) + Sync>(
        &self,
        items: &mut [Item],
        run: Run,
    ) {
        use worker_budget::prelude::*;
        items
            .par_iter_mut()
            .enumerate()
            .for_each(|(index, item)| run(index, item));
    }
}

pub(super) enum PlannedRegisterProduction<'proposal> {
    Complete(Produced),
    EmitHosted {
        planned: image::PlannedProgramImage<'proposal>,
        archive: native_artifact::NativeImageArchive,
        elf_interpreter: Option<target::NormalizedElfInterpreterPlan>,
        object_count: u64,
        component_originals: Vec<(
            [u8; 32],
            std::sync::Arc<published_object_verification::RetainedPhysicalInputs>,
        )>,
        observation: NativePipelineObservation,
    },
}

pub(super) fn plan<'proposal>(
    artifact: &std::sync::Arc<terminal_codec::CanonicalTerminalArtifact>,
    realization: AdmittedRealization<'_>,
    planning: &image::plan_callables::NativeProgramPlanningRequest<'_, 'proposal, '_>,
    image_request: target::ExecutableImageEmissionRequest,
    components: image::components::Emission<'_>,
    observation: NativePipelineObservation,
    cohort: Option<Cohort<'_>>,
) -> Result<PlannedRegisterProduction<'proposal>, Vec<Diagnostic>> {
    // Keep the canonical declarations available to the independent call
    // verifier, including definitions eliminated before selection.
    #[cfg(feature = "dag-bytes")]
    if std::env::var_os("OMEGA_DAG_PSI").is_some_and(|value| value == "1") {
        use std::fmt::Write;
        let bytes = artifact.semantic_bytes();
        eprintln!("DAGPSI1 {}", bytes.len());
        for (index, chunk) in bytes.chunks(4096).enumerate() {
            let mut hex = String::with_capacity(chunk.len() * 2);
            for byte in chunk {
                write!(hex, "{byte:02x}").unwrap();
            }
            eprintln!("DAGPSICHUNK1 {index} {hex}");
        }
    }
    if planning.admission.providers.target().architecture == target::Architecture::Riscv64 {
        if cohort.is_some()
            || !components.products.is_empty()
            || !matches!(
                image_request,
                target::ExecutableImageEmissionRequest::Direct {
                    subsystem: 3,
                    code_signature_identifier: None
                }
            )
        {
            return Err(vec![Diagnostic::error(
                "linux_riscv64 requires one static console executable without linked components",
            )]);
        }
        let result = riscv64::produce(artifact, realization, planning, &observation)?;
        observation.complete();
        return Ok(PlannedRegisterProduction::Complete(result));
    }
    if planning.admission.providers.target().architecture == target::Architecture::Alpha {
        if cohort.is_some()
            || !components.products.is_empty()
            || !matches!(
                image_request,
                target::ExecutableImageEmissionRequest::Direct { .. }
            )
        {
            return Err(vec![Diagnostic::error(
                "Alpha requires a single executable without linked components",
            )]);
        }
        let result = alpha::produce(artifact, realization, planning, &observation)?;
        observation.complete();
        return Ok(PlannedRegisterProduction::Complete(result));
    }
    let object_count = (1 + components.products.len()) as u64;
    let elf_interpreter = planning.proposal.application().elf_interpreter.clone();
    let archive = native_artifact::NativeImageArchive::new(
        std::sync::Arc::clone(artifact),
        native_artifact::NativeImageProviders::retain(
            &realization.admitted.providers,
            planning.admission.providers.selected_provider_plans,
        )?
        .with_behavior_exclusion_receipt(realization.admitted.behavior_exclusion_receipt.clone()),
        components.products,
    );
    let planned = if cohort.is_some() {
        image::plan_cohort_program_image(
            artifact,
            realization,
            planning,
            image_request,
            &observation,
        )?
    } else {
        image::plan_program_image(artifact, realization, planning, image_request, &observation)?
    };
    Ok(PlannedRegisterProduction::EmitHosted {
        planned,
        archive,
        elf_interpreter,
        object_count,
        component_originals: components.originals,
        observation,
    })
}

pub(super) fn finish_hosted(
    planned: image::PlannedProgramImage<'_>,
    archive: native_artifact::NativeImageArchive,
    elf_interpreter: Option<target::NormalizedElfInterpreterPlan>,
    object_count: u64,
    component_originals: Vec<(
        [u8; 32],
        std::sync::Arc<published_object_verification::RetainedPhysicalInputs>,
    )>,
    observation: NativePipelineObservation,
    cohort: Option<Cohort<'_>>,
    clock: &super::observations::NativeTimings,
) -> Result<Produced, Vec<Diagnostic>> {
    if let Some(cohort_entries) = cohort {
        let (image, cohort_dispatch) = image::emit_cohort_program_image(
            planned,
            elf_interpreter,
            cohort_entries,
            &observation,
        )?;
        observation.enter(NativePipelineStage::ImageEmission);
        let emit_start = std::env::var_os("OMEGA_TEST_TIMINGS").map(|_| std::time::Instant::now());
        let entry_count = cohort_dispatch.entries.len();
        let emitted = archive.publish_cohort(image, cohort_dispatch)?;
        if let Some(started) = emit_start {
            eprintln!(
                "OMEGA_TEST_TIMINGS cohort_emit_images count=1 entries={} elapsed={:.3}s",
                entry_count,
                started.elapsed().as_secs_f64()
            );
        }
        observation.complete();
        return Ok(Produced::Cohort(emitted));
    }
    let (image, stage_inputs) =
        image::emit_program_image(planned, elf_interpreter.as_ref(), &observation)?;
    observation.enter(NativePipelineStage::ImageEmission);
    let stage_inputs = stage_inputs
        .with_components(component_originals)
        .map_err(|why| vec![why])?;
    let image = clock.measure_counted(
        StageMeta::new("Native 09", "Objects", "ExecutableImage"),
        || archive.publish(image.emit()?),
        |result| match result {
            Ok(emitted) => BoundaryCounts::new(
                object_count,
                "objects",
                emitted.emitted_byte_count(),
                "emitted_bytes",
            ),
            Err(_) => BoundaryCounts::input(object_count, "objects"),
        },
    )?;
    observation.complete();
    Ok(Produced::Image(image, stage_inputs))
}

#[cfg(test)]
mod tests {
    use super::RegisterWorkers;
    use legalized_operations::function_ranges::{map_chunks_mut, map_ranges};

    #[test]
    fn flat_ranges_preserve_function_and_error_order() {
        for workers in [1, 2, 4] {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    for count in [0, 1, 2, 17, 4097] {
                        let parts = map_ranges::<RegisterWorkers, _>(count, |range| range);
                        assert!(parts.len() <= workers);
                        assert_eq!(
                            parts.into_iter().flatten().collect::<Vec<_>>(),
                            (0..count).collect::<Vec<_>>()
                        );
                    }
                    let mut rows: Vec<_> = (0..31).collect();
                    let failures = map_chunks_mut::<RegisterWorkers, _, _>(&mut rows, |chunk| {
                        for value in chunk {
                            if *value == 3 || *value == 29 {
                                return Err(*value);
                            }
                            *value += 10;
                        }
                        Ok(())
                    });
                    assert_eq!(failures.into_iter().collect::<Result<Vec<_>, _>>(), Err(3));
                    assert_eq!(&rows[..3], &[10, 11, 12]);
                });
        }
    }
}
