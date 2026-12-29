// We are the crate entry point for Stage 01 instruction selection. Given a
// prepared execution plan and its admitted installations, we verify program
// identity, bind installation resources and the baseline target register
// environment, translate optimization selections and x86/SIMD feature flags
// into `BoundExecutionPlan`, run `instruction_selection::select_bound_instructions`,
// and package the resulting `SelectedProgram`, custody core, and work schedule
// into a `SelectedInstructionBody`.
//
// We own single-body target instruction selection and the vector-register
// eligibility split (separating general SIMD normalization from opportunistic
// 128-bit VEX copies/zero-fill so freestanding `UefiX64` and no-vector
// interrupt bodies stay clean). Register allocation, frame layout, and machine
// code emission live in downstream stages.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "../../graph_scratch.rs"]
mod graph_scratch;

mod input;
mod installation_resources;
mod instruction_selection;
mod selected;
pub mod streaming;

#[cfg(feature = "test-support")]
pub mod test_support;

use input::BoundExecutionPlan;
pub use input::SelectionInput;
pub use selected::OptimizedSelectionPipelineError;
pub use selected_instruction_body::SelectedInstructionBody;

pub use legalized_operations::function_ranges::FunctionRanges;
#[cfg(feature = "test-support")]
use legalized_operations::function_ranges::SingleRange;

/// Select instructions for a prepared execution plan.
pub fn select_instructions(
    input: SelectionInput,
) -> Result<SelectedInstructionBody, OptimizedSelectionPipelineError> {
    let (program, semantic, private_references) = input.body.into_selection();
    let target = program.plan.plan();
    if target.psi != semantic.program.psi || target.entry != semantic.program.entry {
        return Err(OptimizedSelectionPipelineError::BodyBindings(
            "physical planning inputs name different programs or entries",
        ));
    }
    let installations = crate::installation_resources::InstallationRequirements {
        interrupts: semantic.admission.installed_interrupts(),
        callbacks: semantic.admission.native_callbacks(),
        entry_execution: input.entry_execution,
        stack: input.stack,
    }
    .bind(&program.plan)
    .map_err(OptimizedSelectionPipelineError::Installation)?;
    let register_environment =
        register_environment::baseline_target_register_environment(target.target)
            .map_err(OptimizedSelectionPipelineError::RegisterEnvironment)?;
    let legalized_operations::PreparedInstructionSelection {
        plan,
        target_rules,
        selections,
        budget_per_pass,
    } = program;
    let receipt = plan.receipt();
    let mut owned_plan;
    let mut owned_functions;
    let retained_plan;
    let (target, mut sources, can_defer_contracts): (_, Vec<_>, _) =
        match std::sync::Arc::try_unwrap(plan) {
            Ok(prepared) => {
                owned_plan = prepared.into_plan();
                owned_functions = std::mem::take(&mut owned_plan.scalar_functions);
                (
                    &owned_plan,
                    owned_functions
                        .iter_mut()
                        .map(input::FunctionSource::Owned)
                        .collect(),
                    true,
                )
            }
            Err(mut prepared) => {
                if !prepared.scalar_slabs().is_empty() {
                    std::sync::Arc::make_mut(&mut prepared)
                        .materialize_scalar_functions::<legalized_operations::function_ranges::SingleRange>();
                }
                retained_plan = prepared;
                let target = retained_plan.plan();
                (
                    target,
                    target
                        .scalar_functions
                        .iter()
                        .map(input::FunctionSource::Retained)
                        .collect(),
                    false,
                )
            }
        };
    let mut bound = BoundExecutionPlan::bind(target, receipt, installations.facts())
        .map_err(OptimizedSelectionPipelineError::Binding)?;
    bound.microarch_profile = target::MicroarchProfile::from_env_for_target(target.target)
        .map_err(OptimizedSelectionPipelineError::InvalidMicroarchProfile)?;
    let pgo_profile = optimization_core::PgoProfile::from_env();
    bound.pgo_profile = (!pgo_profile.is_empty()).then_some(&pgo_profile);
    let target_selections = target_rules.selections();
    bound.remainder_mask = target_selections
        .contains(optimization_core::Optimization::UnsignedPowerOfTwoRemainderMask);
    bound.target_instruction_fusion =
        target_selections.contains(optimization_core::Optimization::TargetInstructionFusion);
    bound.signed_power_of_two_remainder = bound.remainder_mask || bound.target_instruction_fusion;
    bound.allow_auto_vectorize =
        target_selections.contains(optimization_core::Optimization::AutoVectorize);
    bound.scaled_loads = target_selections
        .contains(optimization_core::Optimization::X86ScaledIndexedLoad)
        || bound.target_instruction_fusion;
    bound.target_tail_call_optimization =
        target_selections.contains(optimization_core::Optimization::TargetTailCallOptimization);
    bound.target_scalar_cleanup =
        target_selections.contains(optimization_core::Optimization::TargetScalarCleanup);
    if target.target.architecture == target::Architecture::X86_64 {
        let features = semantic.admission.x86_features();
        bound.x86_deployment_features = features;
        bound.vnni_encoding = if features.contains(target::X86TargetFeature::Avx512vl)
            && features.contains(target::X86TargetFeature::Avx512Vnni)
        {
            Some(selected_instructions::instructions::VnniEncoding::Evex)
        } else if features.contains(target::X86TargetFeature::AvxVnni) {
            Some(selected_instructions::instructions::VnniEncoding::Vex)
        } else {
            None
        };
    }
    bound.x86_wide_compare_exchange = semantic
        .admission
        .x86_features()
        .contains(target::X86TargetFeature::CompareExchange16Bytes);
    // Separate target/entry vector-register eligibility from opportunistic
    // 128-bit VEX copies and zero-fill:
    // - `allow_opportunistic_vector_registers` tracks whether the target and
    //   installed interrupt/entry policy permit vector registers at all
    //   (disallowing freestanding `UefiX64` where firmware leaves CR4.OSXSAVE=0
    //   and no-vector interrupt bodies), so explicitly selected SIMD passes
    //   (`SelectedPackedVectorPromotion` / `SelectedAcyclicCallInlining`) can
    //   normalize programs that explicitly author packed SIMD operations.
    // - `allow_vector128_copy` additionally requires `SelectedPackedVectorPromotion`
    //   so scalar/aggregate builds without that optimization stay free of
    //   opportunistic 128-bit VEX copies and zero-fill.
    let (allow_opportunistic_vector_registers, allow_vector128_copy) =
        compute_vector_register_policy(
            installations.permits_opportunistic_vector_registers(),
            target.profile,
            selections.contains(optimization_core::Optimization::SelectedPackedVectorPromotion),
        );
    bound.allow_opportunistic_vector_registers = allow_opportunistic_vector_registers;
    bound.allow_vector128_copy = allow_vector128_copy;
    if target.target.architecture == target::Architecture::X86_64
        && allow_opportunistic_vector_registers
    {
        let features = semantic.admission.x86_features();
        bound.crypto_rounds = semantic.admission.crypto_rounds();
        bound.x86_aes_ni = features.contains(target::X86TargetFeature::AesNi);
        bound.x86_sha_ni = features.contains(target::X86TargetFeature::ShaNi);
    }
    let (mut selected_plan, receipt, deferred) =
        instruction_selection::select_bound_instructions_deferring::<
            legalized_operations::function_ranges::SingleRange,
        >(
            &bound,
            &mut sources,
            &register_environment,
            can_defer_contracts,
        )
        .map_err(OptimizedSelectionPipelineError::Selection)?;
    let custody = selected::selection_custody_core(
        &selections,
        budget_per_pass,
        &register_environment,
        &bound,
    );
    if deferred.provenance || deferred.structural {
        if !sources.is_sorted_by_key(|source| source.function().machine) {
            sources.sort_unstable_by_key(|source| source.function().machine);
        }
        if sources.len() != selected_plan.functions.len() {
            return Err(OptimizedSelectionPipelineError::BodyBindings(
                "selected function roster differs from the prepared plan",
            ));
        }
        for (source, function) in sources.into_iter().zip(selected_plan.functions.iter_mut()) {
            let input::FunctionSource::Owned(source) = source else {
                return Err(OptimizedSelectionPipelineError::BodyBindings(
                    "deferred contracts require exclusive ownership of the prepared plan",
                ));
            };
            if source.machine != function.machine {
                return Err(OptimizedSelectionPipelineError::BodyBindings(
                    "selected function identity differs from the prepared plan",
                ));
            }
            let contracts = std::sync::Arc::get_mut(&mut function.contracts)
                .expect("freshly selected function contracts must be unique");
            if deferred.provenance {
                contracts.provenance = std::mem::take(&mut source.provenance);
            }
            if deferred.structural {
                contracts.structural = source.structural.take();
            }
        }
    }
    if selections.contains(optimization_core::Optimization::InterproceduralRegisterAllocation) {
        selected_plan.functions.prepare_call_summaries();
    }
    let selected_program = selected_instructions::SelectedProgram {
        plan: std::sync::Arc::new(selected_plan),
        optimization_unit: receipt.optimization_unit(),
        work_schedule: receipt.work_schedule(),
    };
    let body = SelectedInstructionBody::new(
        selected_instruction_body::issuer::INSTRUCTION_SELECTION,
        selected_instruction_body::SelectedInstructionParts {
            body: std::sync::Arc::new(
                physical_program::NativeBodyFacts::retain_selected_body_facts(
                    semantic,
                    private_references,
                    installations,
                ),
            ),
            program: selected_program,
            custody,
            register_environment,
            selections,
            budget_per_pass,
        },
    );
    Ok(body)
}

pub(crate) fn issue_joined_body_facts(
    semantic: target_vocabulary::publication::SemanticEmissionFacts,
    private_references: Vec<function_identity::MachineFunctionIdentity>,
    installations: installation_admission::PlannedInstallationResources,
) -> std::sync::Arc<physical_program::NativeBodyFacts> {
    std::sync::Arc::new(
        physical_program::NativeBodyFacts::retain_selected_body_facts(
            semantic,
            private_references,
            installations,
        ),
    )
}

/// Computes `(allow_opportunistic_vector_registers, allow_vector128_copy)`.
///
/// Freestanding `UefiX64` and no-vector interrupt entry policies disable both.
/// Hosted targets keep `allow_opportunistic_vector_registers = true` even when
/// `SelectedPackedVectorPromotion` is absent so `SelectedAcyclicCallInlining`
/// can still normalize explicitly authored packed SIMD wrappers, while gating
/// opportunistic Stage-01 128-bit VEX copies/zero-fill on
/// `SelectedPackedVectorPromotion`.
pub(crate) fn compute_vector_register_policy(
    permits_opportunistic_vector_registers: bool,
    profile: Option<target::TargetProfile>,
    selected_packed_vector_promotion: bool,
) -> (bool, bool) {
    let allow_opportunistic_vector_registers = permits_opportunistic_vector_registers
        && !matches!(profile, Some(target::TargetProfile::UefiX64));
    let allow_vector128_copy =
        allow_opportunistic_vector_registers && selected_packed_vector_promotion;
    (allow_opportunistic_vector_registers, allow_vector128_copy)
}

#[cfg(test)]
mod vector_policy_tests {
    use super::compute_vector_register_policy;
    use target::TargetProfile;

    #[test]
    fn hosted_default_keeps_baseline_simd_eligible_without_opportunistic_vector128_copy() {
        // Positive: hosted default build (no SelectedPackedVectorPromotion) keeps
        // baseline SIMD normalization enabled while keeping Stage-01 VEX copies off.
        assert_eq!(
            compute_vector_register_policy(true, Some(TargetProfile::MacosX64), false),
            (true, false)
        );
        assert_eq!(
            compute_vector_register_policy(true, Some(TargetProfile::LinuxX64), true),
            (true, true)
        );
        // Negative twins: freestanding UefiX64 and no-vector interrupt policies
        // forbid both flags regardless of SelectedPackedVectorPromotion.
        assert_eq!(
            compute_vector_register_policy(true, Some(TargetProfile::UefiX64), true),
            (false, false)
        );
        assert_eq!(
            compute_vector_register_policy(false, Some(TargetProfile::MacosX64), true),
            (false, false)
        );
    }
}
