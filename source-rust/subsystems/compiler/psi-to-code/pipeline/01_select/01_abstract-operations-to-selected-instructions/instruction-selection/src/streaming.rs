// Streaming per-function Stage 04 (`TargetOperations -> SelectedInstructions`)
// session. Replaces whole-program `SelectedInstructionPlan` accumulation with:
//   1. `PreparedSelectionSession::prepare`: binds installations, register
//      environment, foreign scalar backing proofs, and single-pass plan facts
//      (x86 probes, fixed activations, code layout targets) in canonical
//      `MachineId` order.
//   2. `run_prepass`: when interprocedural caller ranges, x86 AVX dispatch
//      proofs, or a downstream Stage 05/06 summary prepass are active, runs
//      selection in parallel while immediately dropping every
//      `SelectedFunctionBundle` after extracting compact summaries.
//   3. `take_wave_sources` + `select_wave_function`: streams each function in
//      a wave directly into Stage 05 and drops its `LegalizedScalarFunction`
//      before returning.

use std::sync::Arc;

use crate::input::{BoundExecutionPlan, SelectionInput};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::native_geometry::NativeGeometries;
use crate::instruction_selection::selection::call_abi::key_index::CallKeyIndex;
use crate::instruction_selection::selection::constraints::require_key_rows;
use crate::instruction_selection::selection::construction::caller_ranges::{
    self, CallerFacts, Updates as CallerRangeUpdates,
};
use crate::instruction_selection::selection::construction::{
    needs_wide_reselect, needs_wide_reselect_rows, scan_plan_streaming_facts_in,
    vectorize_deferred_loops,
};
use crate::instruction_selection::selection::foreign_scalar_backings::{
    BackingAnalysis, BackingProof, ForeignScalarBackings, ForeignScalarBackingsIndex,
};
use crate::instruction_selection::selection::identity;
use crate::instruction_selection::selection::model::SelectedInstructionValidationReceipt;
use crate::instruction_selection::selection::scalar_graph::{
    self, ContractDeferral, SelectionContext, WideFeatures,
};
use crate::instruction_selection::selection::view_descriptor_loads::CleanupScratch;
use crate::selected::{OptimizedSelectionPipelineError, selection_custody_core};
use legalized_operations::function_ranges::{FunctionRanges, instruction_ranges};
use legalized_operations::{
    LegalizedOperationPlan, LegalizedScalarFunction, LegalizedSlab, PreparationReceipt,
    PreparedExecutionPlan,
};
use optimization_core::{Optimization, OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::feature_availability::{
    X86DispatchAnalysis, X86DispatchSummary, dispatch_entries,
};
use selected_instructions::{
    SelectedCallSummary, SelectedFunction, SelectedInstruction, SelectedProgramContracts,
    SelectedValueRanges, StagedOptimizedCustodyCore, terminator_instruction,
};
use semantic_vocabulary::MachineId;

#[derive(Clone, Copy)]
struct BoundSelectionFlags {
    remainder_mask: bool,
    signed_power_of_two_remainder: bool,
    scaled_loads: bool,
    target_tail_call_optimization: bool,
    target_instruction_fusion: bool,
    target_scalar_cleanup: bool,
    x86_deployment_features: target::X86FeatureSet,
    microarch_profile: Option<target::MicroarchProfile>,
    vnni_encoding: Option<selected_instructions::instructions::VnniEncoding>,
    x86_aes_ni: bool,
    x86_sha_ni: bool,
    x86_wide_compare_exchange: bool,
    allow_vector128_copy: bool,
    allow_opportunistic_vector_registers: bool,
    allow_auto_vectorize: bool,
    has_crypto_rounds: bool,
}

enum SelectionPlanStorage {
    Owned {
        plan: LegalizedOperationPlan,
        functions: Box<[Option<LegalizedSlab>]>, // In canonical MachineId order until the prepass ends.
    },
    Retained {
        plan: Arc<PreparedExecutionPlan>,
        sorted_indices: Vec<usize>, // Maps canonical `MachineId` order `0..count` -> `plan.scalar_functions` index.
    },
}

/// Detach the owned slots once. Selection workers can then borrow the session's
/// immutable type catalogs across every wave. Audits keep the original plan.
pub struct WaveSources {
    owned: Option<Box<[Option<LegalizedSlab>]>>,
}

impl WaveSources {
    pub fn take(&mut self, index: usize) -> WaveFunctionSource {
        match &mut self.owned {
            Some(slots) => WaveFunctionSource::Owned(
                slots[index]
                    .take()
                    .expect("each function is selected in exactly one wave"),
            ),
            None => WaveFunctionSource::Retained(index),
        }
    }
}

/// Owned or retained function source handed to one wave worker.
/// Dropping `WaveFunctionSource::Owned` releases the `LegalizedScalarFunction` immediately.
pub enum WaveFunctionSource {
    Owned(LegalizedSlab),
    Retained(usize), // Canonical sorted index into `PreparedSelectionSession`.
}

/// Lightweight Pass-0 prescan facts extracted directly from
/// `LegalizedScalarFunction` without running Stage 04 instruction selection.
/// Direct callees are packed in a flat CSR array (`direct_callee_offsets` +
/// `direct_callee_items`) to avoid per-function heap allocations.
pub struct SparsePass0Prescan {
    direct_callee_offsets: Box<[u32]>,
    direct_callee_items: Box<[usize]>,
    pub has_indirect_call: Box<[bool]>,
    non_tail: Box<[bool]>,
    pub has_x86_probe_or_wide: Box<[bool]>,
    pub may_emit_encoded_scalar: Box<[bool]>,
    pub takes_address: Box<[bool]>,
}

impl SparsePass0Prescan {
    /// Closed codec specialization requires all incoming paths to each seed.
    /// Unobserved callers cannot be interpreted as absent callers.
    pub fn include_codec_callers(&self, seeds: &mut [bool]) {
        let mut incoming = Vec::with_capacity(self.direct_callee_items.len());
        for caller in 0..seeds.len() {
            incoming.extend(
                self.direct_callees(caller)
                    .iter()
                    .map(|&callee| (callee, caller)),
            );
        }
        incoming.sort_unstable();
        let mut pending: Vec<_> = (0..seeds.len()).filter(|&index| seeds[index]).collect();
        while let Some(callee) = pending.pop() {
            let start = incoming.partition_point(|row| row.0 < callee);
            for &(_, caller) in incoming[start..].iter().take_while(|row| row.0 == callee) {
                if !seeds[caller] {
                    seeds[caller] = true;
                    pending.push(caller);
                }
            }
        }
        for (seed, &taken) in seeds.iter_mut().zip(&self.takes_address) {
            *seed |= taken;
        }
    }

    #[inline]
    pub fn direct_callees(&self, index: usize) -> &[usize] {
        let start = self.direct_callee_offsets[index] as usize;
        let end = self.direct_callee_offsets[index + 1] as usize;
        &self.direct_callee_items[start..end]
    }
}

/// Output of streaming Stage 04 for one function.
pub struct SelectedFunctionOutput {
    pub function: SelectedFunction,
    pub selected_value_ranges: Option<Arc<SelectedValueRanges>>,
    pub target_op_count: u64,
    pub selected_instruction_count: u64,
}

/// Recycled scratch owned by one streaming worker across all waves.
pub struct SelectionWorkerScratch<'session> {
    geometries: NativeGeometries<'session>,
    cleanup: CleanupScratch,
    instructions: Vec<SelectedInstruction>,
}

pub struct PreparedSelectionSession {
    storage: SelectionPlanStorage,
    receipt: PreparationReceipt,
    semantic: target_vocabulary::publication::SemanticEmissionFacts,
    private_references: Vec<function_identity::MachineFunctionIdentity>,
    installations: Arc<installation_admission::PlannedInstallationResources>,
    installation_facts: Arc<crate::input::BoundInstallations>,
    crypto_rounds: Vec<(MachineId, terminal_psi::CheckedCryptoRound)>,
    register_environment: ValidatedTargetRegisterEnvironment,
    selections: OptimizationSelections,
    budget_per_pass: OptimizationWorkBudget,
    flags: BoundSelectionFlags,
    custody: StagedOptimizedCustodyCore,
    selection_receipt: SelectedInstructionValidationReceipt,
    call_key_index: CallKeyIndex,
    target_facts: scalar_graph::TargetSelectionFacts,
    unique_catalogs:
        Vec<Option<structural_storage::structural_type_catalog::StructuralTypeCatalog>>,
    proofs: Vec<Vec<BackingProof>>,
    base_contracts: Arc<SelectedProgramContracts>,
    ordered_machines: Vec<MachineId>,
    operation_counts: Box<[usize]>, // Per machine in canonical order, excluding terminators.
    dispatch: bool,
    has_any_x86_probe: bool,
    has_fixed_activations: bool,
    code_layout_machines: Vec<MachineId>,
    expected_caller_sites: Vec<MachineId>,
    defer_loops: bool,
    can_defer_contracts: bool,
    caller_updates: CallerRangeUpdates,
    dispatch_entries: Vec<target::X86FeatureSet>,
    local_wide_features: Vec<Option<Vec<target::X86FeatureSet>>>, // Some(empty) means only the entry contributes.
}

impl PreparedSelectionSession {
    pub fn prepare<Workers: FunctionRanges>(
        input: SelectionInput,
    ) -> Result<Self, OptimizedSelectionPipelineError> {
        let (program, semantic, private_references) = input.body.into_selection();
        let target_plan = program.plan.plan();
        if target_plan.psi != semantic.program.psi || target_plan.entry != semantic.program.entry {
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
            register_environment::baseline_target_register_environment(target_plan.target)
                .map_err(OptimizedSelectionPipelineError::RegisterEnvironment)?;
        let legalized_operations::PreparedInstructionSelection {
            plan,
            target_rules,
            selections,
            budget_per_pass,
        } = program;
        let receipt = plan.receipt();
        let (storage, can_defer_contracts) = match Arc::try_unwrap(plan) {
            Ok(prepared) => {
                let (mut owned_plan, mut owned_functions) = prepared.into_streaming_parts();
                if !owned_plan.scalar_functions.is_empty() {
                    owned_functions = std::mem::take(&mut owned_plan.scalar_functions)
                        .into_iter()
                        .map(LegalizedSlab::take_function)
                        .collect();
                }
                if !owned_functions.is_sorted_by_key(|function| function.header().machine) {
                    owned_functions.sort_unstable_by_key(|function| function.header().machine);
                }
                let functions = owned_functions.into_iter().map(Some).collect();
                (
                    SelectionPlanStorage::Owned {
                        plan: owned_plan,
                        functions,
                    },
                    true,
                )
            }
            Err(mut retained) => {
                if !retained.scalar_slabs().is_empty() {
                    Arc::make_mut(&mut retained).materialize_scalar_functions::<Workers>();
                }
                let scalar_functions = &retained.plan().scalar_functions;
                let mut sorted_indices: Vec<usize> = (0..scalar_functions.len()).collect();
                if !scalar_functions.is_sorted_by_key(|function| function.machine) {
                    sorted_indices.sort_unstable_by_key(|&index| scalar_functions[index].machine);
                }
                (
                    SelectionPlanStorage::Retained {
                        plan: retained,
                        sorted_indices,
                    },
                    false,
                )
            }
        };

        let target = match &storage {
            SelectionPlanStorage::Owned { plan, .. } => plan,
            SelectionPlanStorage::Retained { plan, .. } => plan.plan(),
        };
        if target.target != register_environment.target() {
            return Err(OptimizedSelectionPipelineError::Selection(
                SelectedInstructionError::custody(),
            ));
        }
        let catalog = register_environment.constraints();
        let constraints = register_environment.selected_keys_ref();
        require_key_rows(constraints, catalog)
            .map_err(OptimizedSelectionPipelineError::Selection)?;

        let target_selections = target_rules.selections();
        let remainder_mask =
            target_selections.contains(Optimization::UnsignedPowerOfTwoRemainderMask);
        let target_instruction_fusion =
            target_selections.contains(Optimization::TargetInstructionFusion);
        let signed_power_of_two_remainder = remainder_mask || target_instruction_fusion;
        let allow_auto_vectorize = target_selections.contains(Optimization::AutoVectorize);
        let scaled_loads = target_selections.contains(Optimization::X86ScaledIndexedLoad)
            || target_instruction_fusion;
        let target_tail_call_optimization =
            target_selections.contains(Optimization::TargetTailCallOptimization);
        let target_scalar_cleanup = target_selections.contains(Optimization::TargetScalarCleanup);
        let (x86_deployment_features, vnni_encoding) =
            if target.target.architecture == target::Architecture::X86_64 {
                let features = semantic.admission.x86_features();
                let vnni = if features.contains(target::X86TargetFeature::Avx512vl)
                    && features.contains(target::X86TargetFeature::Avx512Vnni)
                {
                    Some(selected_instructions::instructions::VnniEncoding::Evex)
                } else if features.contains(target::X86TargetFeature::AvxVnni) {
                    Some(selected_instructions::instructions::VnniEncoding::Vex)
                } else {
                    None
                };
                (features, vnni)
            } else {
                (target::X86FeatureSet::EMPTY, None)
            };
        let x86_wide_compare_exchange = semantic
            .admission
            .x86_features()
            .contains(target::X86TargetFeature::CompareExchange16Bytes);
        let (allow_opportunistic_vector_registers, allow_vector128_copy) =
            crate::compute_vector_register_policy(
                installations.permits_opportunistic_vector_registers(),
                target.profile,
                selections.contains(Optimization::SelectedPackedVectorPromotion),
            );
        let has_crypto_rounds = target.target.architecture == target::Architecture::X86_64
            && allow_opportunistic_vector_registers;
        let (x86_aes_ni, x86_sha_ni) = if has_crypto_rounds {
            let features = semantic.admission.x86_features();
            (
                features.contains(target::X86TargetFeature::AesNi),
                features.contains(target::X86TargetFeature::ShaNi),
            )
        } else {
            (false, false)
        };
        let microarch_profile = target::MicroarchProfile::from_env_for_target(target.target)
            .map_err(OptimizedSelectionPipelineError::InvalidMicroarchProfile)?;
        let pgo_profile = optimization_core::PgoProfile::from_env();
        let flags = BoundSelectionFlags {
            remainder_mask,
            signed_power_of_two_remainder,
            scaled_loads,
            target_tail_call_optimization,
            target_instruction_fusion,
            target_scalar_cleanup,
            x86_deployment_features,
            microarch_profile,
            vnni_encoding,
            x86_aes_ni,
            x86_sha_ni,
            x86_wide_compare_exchange,
            allow_vector128_copy,
            allow_opportunistic_vector_registers,
            allow_auto_vectorize,
            has_crypto_rounds,
        };

        let installation_facts = Arc::clone(installations.facts());
        let crypto_rounds = if has_crypto_rounds {
            semantic.admission.crypto_rounds().to_vec()
        } else {
            Vec::new()
        };
        let installations = Arc::new(installations);
        let bound = build_bound_plan(target, receipt, &installation_facts, &crypto_rounds, flags)?;
        let custody =
            selection_custody_core(&selections, budget_per_pass, &register_environment, &bound);
        let selection_receipt = identity::receipt(&bound);

        let slabs = match &storage {
            SelectionPlanStorage::Owned { functions, .. } => functions
                .iter()
                .map(|slot| slot.as_ref().expect("freshly owned body"))
                .collect::<Vec<_>>(),
            SelectionPlanStorage::Retained { .. } => Vec::new(),
        };
        let function_refs: Vec<&LegalizedScalarFunction> = match &storage {
            SelectionPlanStorage::Owned { .. } => slabs.iter().map(|slab| slab.header()).collect(),
            SelectionPlanStorage::Retained {
                plan,
                sorted_indices,
            } => {
                let raw = &plan.plan().scalar_functions;
                sorted_indices.iter().map(|&index| &raw[index]).collect()
            }
        };
        let ordered_machines: Vec<MachineId> = function_refs
            .iter()
            .map(|function| function.machine)
            .collect();

        let operation_counts: Box<[usize]> = if !slabs.is_empty() {
            slabs.iter().map(|body| body.ops.len()).collect()
        } else {
            function_refs
                .iter()
                .map(|function| {
                    function
                        .blocks
                        .iter()
                        .map(|block| block.instructions.len())
                        .sum()
                })
                .collect()
        };
        let mut unique_catalog_pairs = Vec::new();
        for source in &function_refs {
            let entry = source.native_layout_inputs();
            let key = (
                entry.0.as_ptr() as usize,
                entry.0.len(),
                entry.1.owned_sequences.as_ptr() as usize,
                entry.1.owned_sequences.len(),
                entry.1.package_witnesses.as_ptr() as usize,
                entry.1.package_witnesses.len(),
                entry.1.execution_owners.as_ptr() as usize,
                entry.1.execution_owners.len(),
                entry.1.disable_x86_64_internal_vector128,
            );
            if unique_catalog_pairs
                .last()
                .is_some_and(|&(prev_key, _)| prev_key == key)
            {
                continue;
            }
            unique_catalog_pairs.push((
                key,
                source
                    .structural
                    .as_ref()
                    .map(|contract| contract.structural_types.clone()),
            ));
        }
        if unique_catalog_pairs.len() > 1 {
            unique_catalog_pairs.sort_unstable_by_key(|&(key, _)| key);
            unique_catalog_pairs.dedup_by_key(|(key, _)| *key);
        }
        let unique_catalogs: Vec<_> = unique_catalog_pairs
            .into_iter()
            .map(|(_, catalog)| catalog)
            .collect();

        let streaming_facts =
            scan_plan_streaming_facts_in::<Workers>(&bound, &function_refs, &slabs);
        let backings_index = ForeignScalarBackingsIndex::new_in::<Workers>(
            target,
            function_refs.clone(),
            &slabs,
            bound.callable_invocations(),
            &streaming_facts.external_entries,
        )
        .map_err(OptimizedSelectionPipelineError::Selection)?;

        let function_count = ordered_machines.len();
        let proofs = {
            let parts = map_selection_ranges::<Workers, _>(
                operation_counts.iter().map(|&count| count.max(1)),
                |range| {
                    let any_query_in_range = range
                        .clone()
                        .any(|index| backings_index.has_query_site(index));
                    if !any_query_in_range {
                        return Ok((0..range.len()).map(|_| Vec::new()).collect());
                    }
                    let layouts = build_geometries(&unique_catalogs, target.target)?;
                    let analysis =
                        BackingAnalysis::with_index(Arc::clone(&backings_index), &layouts);
                    range
                        .map(|index| {
                            if backings_index.has_query_site(index) {
                                analysis.proofs(index)
                            } else {
                                Ok(Vec::new())
                            }
                        })
                        .collect::<Result<Vec<_>, _>>()
                },
            );
            let mut all_proofs = Vec::with_capacity(function_count);
            for part in parts {
                all_proofs.extend(part.map_err(OptimizedSelectionPipelineError::Selection)?);
            }
            all_proofs
        };
        drop(backings_index);

        let base_contracts = SelectedProgramContracts::new(
            target.borrowed_storage_layouts.clone(),
            target.profile,
            Arc::clone(&target.function_abis),
            target.publication.clone(),
            target.execution.clone(),
        )
        .map_err(|reason| {
            OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody_because(
                reason,
            ))
        })?
        .with_opportunistic_vector_registers(bound.allow_opportunistic_vector_registers)
        .with_x86_deployment_features(bound.x86_deployment_features)
        .with_optional_microarch_profile(bound.microarch_profile)
        .with_pgo_profile(pgo_profile)
        .with_auto_vectorization(bound.allow_auto_vectorize)
        .with_proved_value_ranges(target.proved_value_ranges.clone())
        .with_inlined_origins(Arc::clone(&target.inlined_origins))
        .with_entry_exclusions(
            streaming_facts.external_entries,
            bound.callable_invocations(),
        );
        let expected_caller_sites = caller_ranges::expected_sites(&base_contracts, &bound);
        let caller_updates = if expected_caller_sites.is_empty() {
            CallerRangeUpdates::default()
        } else {
            caller_ranges::from_legalized(&expected_caller_sites, &function_refs, &slabs, &bound)
        };
        let defer_loops = streaming_facts.dispatch
            && bound.allow_auto_vectorize
            && bound.allow_opportunistic_vector_registers;
        let call_key_index = CallKeyIndex::new(&register_environment);
        let materialize_class = scalar_graph::row(catalog, constraints.materialize_i64)
            .map_err(|_| {
                OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
            })?
            .operands
            .first()
            .map(|operand| operand.class)
            .ok_or_else(|| {
                OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
            })?;
        let target_facts = scalar_graph::TargetSelectionFacts {
            materialize_class,
            immediate_capabilities: scalar_graph::integer_arithmetic::ImmediateCapabilities {
                architecture: register_environment.target().architecture,
                add_i64_immediate: catalog.constraint(constraints.add_i64_immediate).is_some(),
                subtract_i64_immediate: catalog
                    .constraint(constraints.subtract_i64_immediate)
                    .is_some(),
                compare_i64_immediate: catalog
                    .constraint(constraints.compare_i64_immediate)
                    .is_some(),
            },
            float_reg_keys: scalar_graph::ieee_float_arithmetic::NativeFloatRegKeys::resolve(
                register_environment.target().architecture,
                constraints,
                catalog,
            ),
        };

        Ok(Self {
            storage,
            receipt,
            semantic,
            private_references,
            installations,
            installation_facts,
            crypto_rounds,
            register_environment,
            selections,
            budget_per_pass,
            flags,
            custody,
            selection_receipt,
            call_key_index,
            target_facts,
            unique_catalogs,
            proofs,
            base_contracts: Arc::new(base_contracts),
            ordered_machines,
            operation_counts,
            dispatch: streaming_facts.dispatch,
            has_any_x86_probe: streaming_facts.has_any_x86_probe,
            has_fixed_activations: streaming_facts.has_fixed_activations,
            code_layout_machines: streaming_facts.code_layout_machines,
            expected_caller_sites,
            defer_loops,
            can_defer_contracts,
            caller_updates,
            dispatch_entries: Vec::new(),
            local_wide_features: Vec::new(),
        })
    }

    pub fn function_count(&self) -> usize {
        self.ordered_machines.len()
    }

    pub fn ordered_machines(&self) -> &[MachineId] {
        &self.ordered_machines
    }

    pub fn target(&self) -> target::NativeTarget {
        self.plan().target
    }

    pub fn psi(&self) -> terminal_psi::TerminalPsiIdentity {
        self.plan().psi
    }

    pub fn entry(&self) -> MachineId {
        self.plan().entry
    }

    pub fn work_schedule(&self) -> semantic_vocabulary::WorkScheduleIdentity {
        self.plan().work_schedule
    }

    pub fn optimization_unit(&self) -> optimization_core::OptimizationUnitIdentity {
        self.selection_receipt.optimization_unit()
    }

    pub fn semantic(&self) -> &target_vocabulary::publication::SemanticEmissionFacts {
        &self.semantic
    }

    pub fn installations(&self) -> &Arc<installation_admission::PlannedInstallationResources> {
        &self.installations
    }

    pub fn clone_body_facts(&self) -> Arc<physical_program::NativeBodyFacts> {
        crate::issue_joined_body_facts(
            self.semantic.clone(),
            self.private_references.clone(),
            (*self.installations).clone(),
        )
    }

    pub fn into_body_facts(self) -> Arc<physical_program::NativeBodyFacts> {
        let installations = Arc::unwrap_or_clone(self.installations);
        crate::issue_joined_body_facts(self.semantic, self.private_references, installations)
    }

    pub fn register_environment(&self) -> &ValidatedTargetRegisterEnvironment {
        &self.register_environment
    }

    pub fn selections(&self) -> &OptimizationSelections {
        &self.selections
    }

    pub fn budget_per_pass(&self) -> OptimizationWorkBudget {
        self.budget_per_pass
    }

    pub fn custody(&self) -> StagedOptimizedCustodyCore {
        self.custody
    }

    pub fn base_contracts(&self) -> &Arc<SelectedProgramContracts> {
        &self.base_contracts
    }

    pub fn has_dispatch(&self) -> bool {
        self.dispatch
    }

    pub fn has_any_x86_probe(&self) -> bool {
        self.has_any_x86_probe
    }

    pub fn has_fixed_activations(&self) -> bool {
        self.has_fixed_activations
    }

    pub fn code_layout_machines(&self) -> &[MachineId] {
        &self.code_layout_machines
    }

    pub fn x86_deployment_features(&self) -> target::X86FeatureSet {
        self.flags.x86_deployment_features
    }

    pub fn call_summaries(&self, prescan: &SparsePass0Prescan) -> Vec<SelectedCallSummary> {
        self.ordered_machines.iter().enumerate().map(|(index, &machine)| {
            let start = prescan.direct_callee_offsets[index] as usize;
            let callees = prescan.direct_callees(index);
            let source = self.source_ref(index);
            // The register count is a cost hint for small leaf preservation.
            let register_count = source.parameters.len() + self.operation_counts[index]
                + source.blocks.iter().map(|block| block.parameters.len()).sum::<usize>();
            SelectedCallSummary {
                machine,
                register_count,
                has_call: prescan.has_indirect_call[index] || !callees.is_empty()
                    || self.slab(index).map_or_else(|| source.instructions().any(|row| matches!(row.kind, legalized_operations::LegalizedScalarInstructionKind::NormalizedForeignCall(_))), |body| !body.cold_foreign_calls.is_empty()),
                direct: callees.iter().enumerate().map(|(offset, &callee)| (self.ordered_machines[callee], prescan.non_tail[start + offset])).collect(),
            }
        }).collect()
    }

    pub fn needs_selection_prepass(&self) -> bool {
        !self.expected_caller_sites.is_empty() || self.dispatch
    }

    pub fn target_operation_count(&self) -> u64 {
        self.operation_counts
            .iter()
            .map(|&count| count as u64)
            .sum()
    }

    /// Even an empty body requires selecting its terminator.
    pub fn selection_work(&self, index: usize) -> usize {
        self.operation_counts[index].max(1)
    }

    fn plan(&self) -> &LegalizedOperationPlan {
        match &self.storage {
            SelectionPlanStorage::Owned { plan, .. } => plan,
            SelectionPlanStorage::Retained { plan, .. } => plan.plan(),
        }
    }

    fn bound_plan(&self) -> BoundExecutionPlan<'_> {
        build_bound_plan(
            self.plan(),
            self.receipt,
            &self.installation_facts,
            &self.crypto_rounds,
            self.flags,
        )
        .expect("bound execution plan already validated in PreparedSelectionSession::prepare")
    }

    fn slab(&self, index: usize) -> Option<&LegalizedSlab> {
        match &self.storage {
            SelectionPlanStorage::Owned { functions, .. } => Some(
                functions[index]
                    .as_ref()
                    .expect("body available before waves"),
            ),
            SelectionPlanStorage::Retained { .. } => None,
        }
    }

    fn observer_source(&self, index: usize) -> std::borrow::Cow<'_, LegalizedScalarFunction> {
        match self.slab(index) {
            Some(slab) => std::borrow::Cow::Owned(slab.clone().into_function()),
            None => std::borrow::Cow::Borrowed(self.source_ref(index)),
        }
    }

    fn source_ref(&self, sorted_index: usize) -> &LegalizedScalarFunction {
        match &self.storage {
            SelectionPlanStorage::Owned { functions, .. } => functions[sorted_index]
                .as_ref()
                .expect("scalar function still present during prepass")
                .header(),
            SelectionPlanStorage::Retained {
                plan,
                sorted_indices,
            } => &plan.plan().scalar_functions[sorted_indices[sorted_index]],
        }
    }

    /// Creates recycled per-worker selection scratch borrowing this session's
    /// deduplicated native type geometries.
    pub fn new_worker_scratch(
        &self,
    ) -> Result<SelectionWorkerScratch<'_>, OptimizedSelectionPipelineError> {
        let geometries = build_geometries(&self.unique_catalogs, self.target())
            .map_err(OptimizedSelectionPipelineError::Selection)?;
        Ok(SelectionWorkerScratch {
            geometries,
            cleanup: CleanupScratch::new(),
            instructions: Vec::new(),
        })
    }

    /// Runs lightweight Pass 0 in parallel across `Workers` whenever caller
    /// value-range refinement, x86 AVX dispatch proofs, IPRA call summaries, or
    /// a downstream Stage 05 summary observer requires whole-body facts.
    ///
    /// Every `SelectedFunctionBundle` is dropped immediately after its compact
    /// summaries are extracted, keeping Pass 0 memory proportional to worker count.
    pub fn run_prepass<Workers, WorkerState, Summary, E>(
        &mut self,
        run_observer: bool,
        collect_call_summaries: bool,
        materialize_contracts_for_observer: bool,
        init_worker: impl Fn() -> Result<WorkerState, E> + Sync,
        observe_function: impl Fn(
            &mut WorkerState,
            usize,
            SelectedFunction,
            Option<Arc<SelectedValueRanges>>,
        ) -> Result<Summary, E>
        + Sync,
    ) -> Result<(Vec<SelectedCallSummary>, Vec<Summary>), Result<OptimizedSelectionPipelineError, E>>
    where
        Workers: FunctionRanges,
        Summary: Send,
        E: Send,
    {
        let function_count = self.function_count();
        let need_callers = !self.expected_caller_sites.is_empty();
        if !need_callers && !self.dispatch && !run_observer && !collect_call_summaries {
            return Ok((Vec::new(), Vec::new()));
        }

        let bound = self.bound_plan();
        let mut selection = bound;
        selection.allow_auto_vectorize &= !self.defer_loops;
        let pass0_defer = ContractDeferral {
            provenance: !materialize_contracts_for_observer,
            structural: !materialize_contracts_for_observer && !self.defer_loops,
        };
        let constraints = self.register_environment.selected_keys_ref();
        let environment = &self.register_environment;
        let base_contracts = &self.base_contracts;
        let call_key_index = &self.call_key_index;
        let target_facts = self.target_facts;
        let proofs = &self.proofs;
        // Dispatch initially knows only deployment and local guards. Keep each
        // body's small observations by ordinal, so a stronger entry proof only
        // replaces facts for bodies which actually consume the new feature.
        let dispatch = self.dispatch;
        let deployment_features = self.flags.x86_deployment_features;
        let dispatch_analysis =
            dispatch.then(|| X86DispatchAnalysis::new(Some(base_contracts), None));
        type WideProofs<'a> = (
            &'a [target::X86FeatureSet],
            &'a [Option<Vec<target::X86FeatureSet>>],
        );
        let select = |indices: &[usize], proved: Option<WideProofs<'_>>| {
            map_selection_ranges::<Workers, _>(
                indices.iter().map(|&index| self.selection_work(index)),
                |range| {
                    let mut scratch = self.new_worker_scratch().map_err(Ok)?;
                    let mut worker_state = if run_observer {
                        Some(init_worker().map_err(Err)?)
                    } else {
                        None
                    };
                    let mut rows = Vec::with_capacity(range.len());
                    for &sorted_index in &indices[range] {
                        let source_body = self.observer_source(sorted_index);
                        let source = source_body.as_ref();
                        let backings = ForeignScalarBackings(&proofs[sorted_index]);
                        let (declarations, inputs) = source.native_layout_inputs();
                        let wide_features = proved.map(|(entries, local)| WideFeatures {
                            entry: entries[sorted_index],
                            blocks: local[sorted_index].as_deref().expect("selected wide proof"),
                        });
                        let bundle = scalar_graph::build(
                            sorted_index,
                            source,
                            scratch
                                .geometries
                                .get(declarations, inputs)
                                .ok_or_else(|| {
                                    Ok(OptimizedSelectionPipelineError::Selection(
                                        SelectedInstructionError::custody(),
                                    ))
                                })?,
                            SelectionContext {
                                constraints,
                                environment,
                                call_key_index,
                                backings: &backings,
                                input: &selection,
                                wide_features,
                                normalize_entry_integers: base_contracts
                                    .requires_entry_integer_normalization(source.machine),
                                defer_contracts: pass0_defer,
                                target_facts,
                            },
                            &mut scratch.cleanup,
                            &mut scratch.instructions,
                        )
                        .map_err(|error| Ok(OptimizedSelectionPipelineError::Selection(error)))?;
                        let guards = if proved.is_none() {
                            dispatch_analysis
                                .as_ref()
                                .map(|analysis| analysis.summarize(&bundle.function))
                        } else {
                            None
                        };
                        let mut callers = CallerFacts::default();
                        if need_callers {
                            callers.record(&bundle, base_contracts, &bound, environment);
                        }
                        let calls = collect_call_summaries
                            .then(|| selected_call_summary_of(&bundle.function));
                        let observed = worker_state.as_mut().map(|state| {
                            observe_function(
                                state,
                                sorted_index,
                                bundle.function,
                                bundle.transport.selected_value_ranges,
                            )
                        });
                        let observed = match observed {
                            Some(Err(error)) => {
                                // Only an unresolved dispatch candidate may still
                                // change. Never let failed scratch reach a peer.
                                if guards.is_none()
                                    || !needs_wide_reselect(source, deployment_features, None)
                                {
                                    return Err(Err(error));
                                }
                                worker_state = Some(init_worker().map_err(Err)?);
                                Some(Err(error))
                            }
                            other => other,
                        };
                        rows.push((
                            sorted_index,
                            guards,
                            bundle.local_wide_features,
                            (callers, calls, observed),
                        ));
                    }
                    Ok::<_, Result<OptimizedSelectionPipelineError, E>>(rows)
                },
            )
        };

        let mut indices: Vec<_> = (0..function_count).collect();
        let mut summaries = Vec::with_capacity(if dispatch { function_count } else { 0 });
        let mut local_features = Vec::with_capacity(summaries.capacity());
        let mut facts = Vec::with_capacity(function_count);
        for part in select(&indices, None) {
            for (index, guards, features, row) in part? {
                debug_assert_eq!(index, facts.len());
                if let Some(guards) = guards {
                    summaries.push(guards);
                    local_features.push(Some(features));
                }
                facts.push(row);
            }
        }
        if dispatch {
            let entries = dispatch_entries(&summaries, base_contracts);
            drop(summaries);
            indices.retain(|&index| {
                let proof = WideFeatures {
                    entry: entries[index],
                    blocks: local_features[index]
                        .as_deref()
                        .expect("initial block features"),
                };
                let needed = needs_wide_reselect_rows(
                    self.source_ref(index),
                    self.slab(index),
                    deployment_features,
                    Some(&proof),
                );
                if !needed {
                    local_features[index] = None;
                }
                needed
            });
            // An observer error for a candidate whose features did not change
            // still outranks later candidates, including their selection errors.
            if let Some(first) = facts
                .iter()
                .enumerate()
                .position(|(index, (_, _, observed))| {
                    local_features[index].is_none() && matches!(observed, Some(Err(_)))
                })
            {
                indices.truncate(indices.partition_point(|&index| index < first));
            }
            if !indices.is_empty() && (need_callers || collect_call_summaries || run_observer) {
                for part in select(&indices, Some((&entries, &local_features))) {
                    for (index, _, _, row) in part? {
                        // The earlier observation (including its verdict) described
                        // the superseded selection. Publish only the final one.
                        facts[index] = row;
                    }
                }
            }
            self.dispatch_entries = entries;
            self.local_wide_features = local_features;
        }

        let mut all_caller_facts = Vec::new();
        let mut call_summaries = Vec::new();
        let mut observations = Vec::new();
        for (callers, calls, observed) in facts {
            if need_callers {
                all_caller_facts.push(callers);
            }
            if let Some(summary) = calls {
                call_summaries.push(summary);
            }
            if let Some(observation) = observed {
                observations.push(observation.map_err(Err)?);
            }
        }
        if need_callers {
            self.caller_updates =
                caller_ranges::resolve(&self.expected_caller_sites, all_caller_facts).ok_or_else(
                    || {
                        Ok(OptimizedSelectionPipelineError::Selection(
                            SelectedInstructionError::custody(),
                        ))
                    },
                )?;
        }
        Ok((call_summaries, observations))
    }

    /// Scans all `LegalizedScalarFunction` bodies in parallel to extract exact
    /// reachable call edges, x86 CPUID probe / wide-vector seeds, and an exact
    /// sound set of functions that can emit `LoadEncodedScalar` /
    /// `StoreEncodedScalar`, letting sparse Pass 0 skip full Stage 04 selection
    /// on ~98.5% of functions.
    pub fn prescan_sparse_pass0<Workers: FunctionRanges>(
        &self,
        check_encoded_scalar: bool,
        check_x86_probe_or_wide: bool,
    ) -> Result<SparsePass0Prescan, OptimizedSelectionPipelineError> {
        let function_count = self.function_count();
        let ordered_machines = &self.ordered_machines;
        let catalog_has_noncanonical: Vec<bool> = if check_encoded_scalar {
            self.unique_catalogs
                .iter()
                .map(|catalog| {
                    catalog
                        .as_ref()
                        .is_some_and(|cat| catalog_has_noncanonical_or_odd_scalar(cat.as_slice()))
                })
                .collect()
        } else {
            Vec::new()
        };
        let parts = map_selection_ranges::<Workers, _>(
            self.operation_counts.iter().map(|&count| count.max(1)),
            |range| {
                let geometries = if check_encoded_scalar {
                    Some(build_geometries(&self.unique_catalogs, self.target())?)
                } else {
                    None
                };
                let mut rows = Vec::with_capacity(range.len());
                let mut visited = Vec::new();
                let mut stack = Vec::new();
                for sorted_index in range {
                    let row = prescan_one_legalized_function(
                        self.source_ref(sorted_index),
                        self.slab(sorted_index),
                        ordered_machines,
                        check_encoded_scalar,
                        check_x86_probe_or_wide,
                        geometries.as_ref(),
                        &self.unique_catalogs,
                        &catalog_has_noncanonical,
                        &mut visited,
                        &mut stack,
                    )?;
                    rows.push(row);
                }
                Ok::<_, SelectedInstructionError>(rows)
            },
        );
        let mut direct_callee_offsets = Vec::with_capacity(function_count + 1);
        let mut direct_callee_items = Vec::new();
        let mut has_indirect_call = Vec::with_capacity(function_count);
        let mut has_x86_probe_or_wide = Vec::with_capacity(function_count);
        let mut may_emit_encoded_scalar = Vec::with_capacity(function_count);
        direct_callee_offsets.push(0u32);
        for part in parts {
            for (callees, indirect, x86_wide, enc) in
                part.map_err(OptimizedSelectionPipelineError::Selection)?
            {
                direct_callee_items.extend_from_slice(&callees);
                direct_callee_offsets.push(u32::try_from(direct_callee_items.len()).map_err(
                    |_| {
                        OptimizedSelectionPipelineError::Selection(
                            SelectedInstructionError::custody(),
                        )
                    },
                )?);
                has_indirect_call.push(indirect);
                has_x86_probe_or_wide.push(x86_wide);
                may_emit_encoded_scalar.push(enc);
            }
        }
        Ok(SparsePass0Prescan {
            direct_callee_offsets: direct_callee_offsets.into_boxed_slice(),
            // Tail conversion is a later selected rewrite. Every source call
            // may retain its return address until the target proves otherwise.
            non_tail: vec![true; direct_callee_items.len()].into_boxed_slice(),
            direct_callee_items: direct_callee_items.into_boxed_slice(),
            has_indirect_call: has_indirect_call.into_boxed_slice(),
            has_x86_probe_or_wide: has_x86_probe_or_wide.into_boxed_slice(),
            may_emit_encoded_scalar: may_emit_encoded_scalar.into_boxed_slice(),
            takes_address: (0..function_count)
                .map(|index| {
                    use legalized_operations::LegalizedScalarInstructionKind as Kind;
                    let address = |kind: &Kind| {
                        matches!(
                            kind,
                            Kind::MachineAddress { .. }
                                | Kind::EstablishNativeCodeLayout { .. }
                                | Kind::RegisterAccess { .. }
                                | Kind::InstallStaticInterrupt { .. }
                                | Kind::NormalizedForeignCall(_)
                        )
                    };
                    if let Some(body) = self.slab(index) {
                        !body.cold_foreign_calls.is_empty()
                            || body.cold_structural.iter().any(address)
                    } else {
                        self.source_ref(index)
                            .instructions()
                            .any(|row| address(&row.kind))
                    }
                })
                .collect(),
        })
    }

    /// Runs sparse Pass 0: executes `scalar_graph::build` ONLY on `seed_indices`
    /// (plus any `needs_wide_reselect` functions proved by x86 dispatch), while
    /// synthesizing exact dispatch summaries for every remaining function from
    /// `prescan.direct_callees`.
    #[allow(clippy::too_many_arguments)]
    pub fn run_sparse_prepass<Workers, WorkerState, Summary, E>(
        &mut self,
        seed_indices: &[usize],
        prescan: &SparsePass0Prescan,
        run_observer: bool,
        init_worker: impl Fn() -> Result<WorkerState, E> + Sync,
        observe_function: impl Fn(
            &mut WorkerState,
            usize,
            SelectedFunction,
            Option<Arc<SelectedValueRanges>>,
        ) -> Result<Summary, E>
        + Sync,
    ) -> Result<Vec<(usize, Summary)>, Result<OptimizedSelectionPipelineError, E>>
    where
        Workers: FunctionRanges,
        Summary: Send,
        E: Send,
    {
        let function_count = self.function_count();
        let bound = self.bound_plan();
        let mut selection = bound;
        selection.allow_auto_vectorize &= !self.defer_loops;
        let pass0_defer = ContractDeferral {
            provenance: true,
            structural: !self.defer_loops,
        };
        let constraints = self.register_environment.selected_keys_ref();
        let environment = &self.register_environment;
        let base_contracts = &self.base_contracts;
        let call_key_index = &self.call_key_index;
        let target_facts = self.target_facts;
        let proofs = &self.proofs;
        let dispatch = self.dispatch;
        let deployment_features = self.flags.x86_deployment_features;
        let dispatch_analysis =
            dispatch.then(|| X86DispatchAnalysis::new(Some(base_contracts), None));
        type WideProofs<'a> = (
            &'a [target::X86FeatureSet],
            &'a [Option<Vec<target::X86FeatureSet>>],
        );
        let select = |indices: &[usize], proved: Option<WideProofs<'_>>| {
            if indices.is_empty() {
                return Vec::new();
            }
            map_selection_ranges::<Workers, _>(
                indices.iter().map(|&index| self.selection_work(index)),
                |range| {
                    let mut scratch = self.new_worker_scratch().map_err(Ok)?;
                    let mut worker_state = if run_observer {
                        Some(init_worker().map_err(Err)?)
                    } else {
                        None
                    };
                    let mut rows = Vec::with_capacity(range.len());
                    for &sorted_index in &indices[range] {
                        let source_body = self.observer_source(sorted_index);
                        let source = source_body.as_ref();
                        let backings = ForeignScalarBackings(&proofs[sorted_index]);
                        let (declarations, inputs) = source.native_layout_inputs();
                        let wide_features = proved.map(|(entries, local)| WideFeatures {
                            entry: entries[sorted_index],
                            blocks: local[sorted_index].as_deref().unwrap_or(&[]),
                        });
                        let bundle = scalar_graph::build(
                            sorted_index,
                            source,
                            scratch
                                .geometries
                                .get(declarations, inputs)
                                .ok_or_else(|| {
                                    Ok(OptimizedSelectionPipelineError::Selection(
                                        SelectedInstructionError::custody(),
                                    ))
                                })?,
                            SelectionContext {
                                constraints,
                                environment,
                                call_key_index,
                                backings: &backings,
                                input: &selection,
                                wide_features,
                                normalize_entry_integers: base_contracts
                                    .requires_entry_integer_normalization(source.machine),
                                defer_contracts: pass0_defer,
                                target_facts,
                            },
                            &mut scratch.cleanup,
                            &mut scratch.instructions,
                        )
                        .map_err(|error| Ok(OptimizedSelectionPipelineError::Selection(error)))?;
                        let guards = if proved.is_none() {
                            dispatch_analysis
                                .as_ref()
                                .map(|analysis| analysis.summarize(&bundle.function))
                        } else {
                            None
                        };
                        let observed = worker_state.as_mut().map(|state| {
                            observe_function(
                                state,
                                sorted_index,
                                bundle.function,
                                bundle.transport.selected_value_ranges,
                            )
                        });
                        let observed = match observed {
                            Some(Err(error)) => {
                                if guards.is_none()
                                    || !needs_wide_reselect(source, deployment_features, None)
                                {
                                    return Err(Err(error));
                                }
                                worker_state = Some(init_worker().map_err(Err)?);
                                Some(Err(error))
                            }
                            other => other,
                        };
                        rows.push((sorted_index, guards, bundle.local_wide_features, observed));
                    }
                    Ok::<_, Result<OptimizedSelectionPipelineError, E>>(rows)
                },
            )
        };

        let mut dispatch_summaries: Vec<Option<X86DispatchSummary>> = if dispatch {
            (0..function_count).map(|_| None).collect()
        } else {
            Vec::new()
        };
        let mut local_features: Vec<Option<Vec<target::X86FeatureSet>>> = if dispatch {
            vec![None; function_count]
        } else {
            Vec::new()
        };
        let mut observed_by_index: Vec<Option<Result<Summary, E>>> = if run_observer {
            (0..function_count).map(|_| None).collect()
        } else {
            Vec::new()
        };

        for part in select(seed_indices, None) {
            for (index, guards, features, observed) in part? {
                if let Some(guards) = guards {
                    dispatch_summaries[index] = Some(guards);
                    local_features[index] = Some(features);
                }
                if let Some(obs) = observed {
                    observed_by_index[index] = Some(obs);
                }
            }
        }

        if dispatch {
            let ordered_machines = &self.ordered_machines;
            let full_summaries: Vec<X86DispatchSummary> = dispatch_summaries
                .into_iter()
                .enumerate()
                .map(|(index, summary)| {
                    summary.unwrap_or_else(|| {
                        X86DispatchSummary::without_probes_or_wide(
                            ordered_machines[index],
                            prescan
                                .direct_callees(index)
                                .iter()
                                .map(|&callee| ordered_machines[callee]),
                        )
                    })
                })
                .collect();
            let entries = dispatch_entries(&full_summaries, base_contracts);
            drop(full_summaries);
            let mut reselect_indices = Vec::new();
            for index in 0..function_count {
                let blocks_slice = local_features[index].as_deref().unwrap_or(&[]);
                let proof = WideFeatures {
                    entry: entries[index],
                    blocks: blocks_slice,
                };
                let needed = needs_wide_reselect_rows(
                    self.source_ref(index),
                    self.slab(index),
                    deployment_features,
                    Some(&proof),
                );
                if needed {
                    if local_features[index].is_none() {
                        local_features[index] = Some(Vec::new());
                    }
                    reselect_indices.push(index);
                } else {
                    local_features[index] = None;
                }
            }
            if run_observer
                && let Some(first) =
                    observed_by_index
                        .iter()
                        .enumerate()
                        .position(|(index, obs)| {
                            local_features[index].is_none() && matches!(obs, Some(Err(_)))
                        })
            {
                reselect_indices.truncate(reselect_indices.partition_point(|&index| index < first));
            }
            if !reselect_indices.is_empty() && run_observer {
                for part in select(&reselect_indices, Some((&entries, &local_features))) {
                    for (index, _, _, observed) in part? {
                        if let Some(obs) = observed {
                            observed_by_index[index] = Some(obs);
                        }
                    }
                }
            }
            self.dispatch_entries = entries;
            self.local_wide_features = local_features;
        }

        let mut results = Vec::new();
        for (index, observed) in observed_by_index.into_iter().enumerate() {
            if let Some(obs) = observed {
                results.push((index, obs.map_err(Err)?));
            }
        }
        Ok(results)
    }

    /// Selects a targeted subset of functions with `defer_contracts = true` and
    /// the solved dispatch proofs for sparse Pass-0 follow-up observers
    /// (encoded-scalar forward callees and `VZeroUpper` closure).
    pub fn select_sparse_observer_indices<Workers, WorkerState, Summary, E>(
        &self,
        indices: &[usize],
        init_worker: impl Fn() -> Result<WorkerState, E> + Sync,
        observe_function: impl Fn(
            &mut WorkerState,
            usize,
            SelectedFunction,
            Option<Arc<SelectedValueRanges>>,
        ) -> Result<Summary, E>
        + Sync,
    ) -> Result<Vec<(usize, Summary)>, Result<OptimizedSelectionPipelineError, E>>
    where
        Workers: FunctionRanges,
        Summary: Send,
        E: Send,
    {
        if indices.is_empty() {
            return Ok(Vec::new());
        }
        let mut selection = self.bound_plan();
        selection.allow_auto_vectorize &= !self.defer_loops;
        let pass0_defer = ContractDeferral {
            provenance: true,
            structural: !self.defer_loops,
        };
        let constraints = self.register_environment.selected_keys_ref();
        let environment = &self.register_environment;
        let base_contracts = &self.base_contracts;
        let call_key_index = &self.call_key_index;
        let target_facts = self.target_facts;
        let proofs = &self.proofs;
        let parts = map_selection_ranges::<Workers, _>(
            indices.iter().map(|&index| self.selection_work(index)),
            |range| {
                let mut scratch = self.new_worker_scratch().map_err(Ok)?;
                let mut worker_state = init_worker().map_err(Err)?;
                let mut rows = Vec::with_capacity(range.len());
                for &sorted_index in &indices[range] {
                    let source_body = self.observer_source(sorted_index);
                    let source = source_body.as_ref();
                    let backings = ForeignScalarBackings(&proofs[sorted_index]);
                    let (declarations, inputs) = source.native_layout_inputs();
                    let wide_features = if self.dispatch {
                        self.local_wide_features
                            .get(sorted_index)
                            .and_then(|local| local.as_deref())
                            .map(|blocks| WideFeatures {
                                entry: self.dispatch_entries[sorted_index],
                                blocks,
                            })
                    } else {
                        None
                    };
                    let bundle = scalar_graph::build(
                        sorted_index,
                        source,
                        scratch
                            .geometries
                            .get(declarations, inputs)
                            .ok_or_else(|| {
                                Ok(OptimizedSelectionPipelineError::Selection(
                                    SelectedInstructionError::custody(),
                                ))
                            })?,
                        SelectionContext {
                            constraints,
                            environment,
                            call_key_index,
                            backings: &backings,
                            input: &selection,
                            wide_features,
                            normalize_entry_integers: base_contracts
                                .requires_entry_integer_normalization(source.machine),
                            defer_contracts: pass0_defer,
                            target_facts,
                        },
                        &mut scratch.cleanup,
                        &mut scratch.instructions,
                    )
                    .map_err(|error| Ok(OptimizedSelectionPipelineError::Selection(error)))?;
                    let observed = observe_function(
                        &mut worker_state,
                        sorted_index,
                        bundle.function,
                        bundle.transport.selected_value_ranges,
                    )
                    .map_err(Err)?;
                    rows.push((sorted_index, observed));
                }
                Ok::<_, Result<OptimizedSelectionPipelineError, E>>(rows)
            },
        );
        let mut results = Vec::with_capacity(indices.len());
        for part in parts {
            results.extend(part?);
        }
        Ok(results)
    }

    /// Re-selects a targeted subset of functions with materialized contracts for
    /// a deferred Pass-0 observer pass (e.g., x86 CPUID probe seeds and minimal
    /// `VZeroUpper` follow-up functions), reusing the exact wide-feature proofs
    /// already solved by `run_prepass`.
    pub fn reselect_for_observer<Workers, WorkerState, Summary, E>(
        &self,
        indices: &[usize],
        init_worker: impl Fn() -> Result<WorkerState, E> + Sync,
        observe_function: impl Fn(
            &mut WorkerState,
            usize,
            SelectedFunction,
            Option<Arc<SelectedValueRanges>>,
        ) -> Result<Summary, E>
        + Sync,
    ) -> Result<Vec<(usize, Summary)>, Result<OptimizedSelectionPipelineError, E>>
    where
        Workers: FunctionRanges,
        Summary: Send,
        E: Send,
    {
        if indices.is_empty() {
            return Ok(Vec::new());
        }
        let mut selection = self.bound_plan();
        selection.allow_auto_vectorize &= !self.defer_loops;
        let constraints = self.register_environment.selected_keys_ref();
        let environment = &self.register_environment;
        let base_contracts = &self.base_contracts;
        let call_key_index = &self.call_key_index;
        let target_facts = self.target_facts;
        let proofs = &self.proofs;
        let parts = map_selection_ranges::<Workers, _>(
            indices.iter().map(|&index| self.selection_work(index)),
            |range| {
                let mut scratch = self.new_worker_scratch().map_err(Ok)?;
                let mut worker_state = init_worker().map_err(Err)?;
                let mut rows = Vec::with_capacity(range.len());
                for &sorted_index in &indices[range] {
                    let source_body = self.observer_source(sorted_index);
                    let source = source_body.as_ref();
                    let backings = ForeignScalarBackings(&proofs[sorted_index]);
                    let (declarations, inputs) = source.native_layout_inputs();
                    let wide_features = if self.dispatch {
                        self.local_wide_features
                            .get(sorted_index)
                            .and_then(|local| local.as_deref())
                            .map(|blocks| WideFeatures {
                                entry: self.dispatch_entries[sorted_index],
                                blocks,
                            })
                    } else {
                        None
                    };
                    let bundle = scalar_graph::build(
                        sorted_index,
                        source,
                        scratch
                            .geometries
                            .get(declarations, inputs)
                            .ok_or_else(|| {
                                Ok(OptimizedSelectionPipelineError::Selection(
                                    SelectedInstructionError::custody(),
                                ))
                            })?,
                        SelectionContext {
                            constraints,
                            environment,
                            call_key_index,
                            backings: &backings,
                            input: &selection,
                            wide_features,
                            normalize_entry_integers: base_contracts
                                .requires_entry_integer_normalization(source.machine),
                            defer_contracts: ContractDeferral {
                                provenance: false,
                                structural: false,
                            },
                            target_facts,
                        },
                        &mut scratch.cleanup,
                        &mut scratch.instructions,
                    )
                    .map_err(|error| Ok(OptimizedSelectionPipelineError::Selection(error)))?;
                    let observed = observe_function(
                        &mut worker_state,
                        sorted_index,
                        bundle.function,
                        bundle.transport.selected_value_ranges,
                    )
                    .map_err(Err)?;
                    rows.push((sorted_index, observed));
                }
                Ok::<_, Result<OptimizedSelectionPipelineError, E>>(rows)
            },
        );
        let mut results = Vec::with_capacity(indices.len());
        for part in parts {
            results.extend(part?);
        }
        Ok(results)
    }

    /// Move out the owned function slots after the interprocedural prepass.
    pub fn take_wave_sources(&mut self) -> WaveSources {
        let owned = match &mut self.storage {
            SelectionPlanStorage::Owned { functions, .. } => Some(std::mem::take(functions)),
            SelectionPlanStorage::Retained { .. } => None,
        };
        WaveSources { owned }
    }

    /// Runs Stage 04 for one function in a wave, applies resolved interprocedural
    /// caller value ranges and deferred loop vectorization, moves deferred
    /// contracts, and drops `source` immediately when exclusively owned.
    pub fn select_wave_function(
        &self,
        sorted_index: usize,
        source: WaveFunctionSource,
        scratch: &mut SelectionWorkerScratch<'_>,
    ) -> Result<SelectedFunctionOutput, OptimizedSelectionPipelineError> {
        let bound = self.bound_plan();
        let mut selection = bound;
        selection.allow_auto_vectorize &= !self.defer_loops;
        let defer_contracts = ContractDeferral {
            provenance: self.can_defer_contracts,
            structural: self.can_defer_contracts && !self.defer_loops,
        };
        let mut source = match source {
            WaveFunctionSource::Owned(body) => std::borrow::Cow::Owned(body.into_function()),
            WaveFunctionSource::Retained(index) => {
                std::borrow::Cow::Borrowed(self.source_ref(index))
            }
        };
        let source_ref = source.as_ref();
        let target_op_count = self.operation_counts[sorted_index] as u64;
        let wide_features = if self.dispatch {
            self.local_wide_features[sorted_index]
                .as_deref()
                .map(|blocks| WideFeatures {
                    entry: self.dispatch_entries[sorted_index],
                    blocks,
                })
        } else {
            None
        };
        let constraints = self.register_environment.selected_keys_ref();
        let backings = ForeignScalarBackings(&self.proofs[sorted_index]);
        let (declarations, inputs) = source_ref.native_layout_inputs();
        let geometry = scratch
            .geometries
            .get(declarations, inputs)
            .ok_or_else(|| {
                OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
            })?;
        let mut bundle = scalar_graph::build(
            sorted_index,
            source_ref,
            geometry,
            SelectionContext {
                constraints,
                environment: &self.register_environment,
                call_key_index: &self.call_key_index,
                backings: &backings,
                input: &selection,
                wide_features,
                normalize_entry_integers: self
                    .base_contracts
                    .requires_entry_integer_normalization(source_ref.machine),
                defer_contracts,
                target_facts: self.target_facts,
            },
            &mut scratch.cleanup,
            &mut scratch.instructions,
        )
        .map_err(OptimizedSelectionPipelineError::Selection)?;

        self.caller_updates.apply(&mut bundle);

        if self.defer_loops {
            let mut loop_input = bound;
            loop_input.x86_deployment_features = self.dispatch_entries[sorted_index];
            vectorize_deferred_loops(
                &mut bundle,
                &loop_input,
                constraints,
                &self.register_environment,
            )
            .map_err(OptimizedSelectionPipelineError::Selection)?;
        }

        if defer_contracts.provenance || defer_contracts.structural {
            let std::borrow::Cow::Owned(ref mut owned_source) = source else {
                return Err(OptimizedSelectionPipelineError::BodyBindings(
                    "deferred contracts require exclusive ownership of the prepared plan",
                ));
            };
            let contracts = Arc::get_mut(&mut bundle.function.contracts)
                .expect("freshly selected function contracts must be unique");
            if defer_contracts.provenance {
                contracts.provenance = std::mem::take(&mut owned_source.provenance);
            }
            if defer_contracts.structural {
                contracts.structural = owned_source.structural.take();
            }
        }
        // Release the legalized function immediately before downstream stages run.
        drop(source);

        let selected_instruction_count: u64 = bundle
            .function
            .blocks
            .iter()
            .map(|block| (block.instructions.len() + 1) as u64)
            .sum();
        Ok(SelectedFunctionOutput {
            function: bundle.function,
            selected_value_ranges: bundle.transport.selected_value_ranges,
            target_op_count,
            selected_instruction_count,
        })
    }
}

fn build_bound_plan<'input>(
    plan: &'input LegalizedOperationPlan,
    receipt: PreparationReceipt,
    installation_facts: &'input crate::input::BoundInstallations,
    crypto_rounds: &'input [(MachineId, terminal_psi::CheckedCryptoRound)],
    flags: BoundSelectionFlags,
) -> Result<BoundExecutionPlan<'input>, OptimizedSelectionPipelineError> {
    let mut bound = BoundExecutionPlan::bind(plan, receipt, installation_facts)
        .map_err(OptimizedSelectionPipelineError::Binding)?;
    bound.remainder_mask = flags.remainder_mask;
    bound.signed_power_of_two_remainder = flags.signed_power_of_two_remainder;
    bound.scaled_loads = flags.scaled_loads;
    bound.target_tail_call_optimization = flags.target_tail_call_optimization;
    bound.target_instruction_fusion = flags.target_instruction_fusion;
    bound.target_scalar_cleanup = flags.target_scalar_cleanup;
    bound.x86_deployment_features = flags.x86_deployment_features;
    bound.microarch_profile = flags.microarch_profile;
    bound.vnni_encoding = flags.vnni_encoding;
    bound.x86_wide_compare_exchange = flags.x86_wide_compare_exchange;
    bound.allow_vector128_copy = flags.allow_vector128_copy;
    bound.allow_opportunistic_vector_registers = flags.allow_opportunistic_vector_registers;
    bound.allow_auto_vectorize = flags.allow_auto_vectorize;
    if flags.has_crypto_rounds {
        bound.crypto_rounds = crypto_rounds;
        bound.x86_aes_ni = flags.x86_aes_ni;
        bound.x86_sha_ni = flags.x86_sha_ni;
    }
    Ok(bound)
}

/// Split adjacent functions by estimated selection work. Keep the scheduler's
/// ordinal checks and first-error ordering for every group of adjacent ranges.
fn map_selection_ranges<Workers: FunctionRanges, Output: Send>(
    work: impl ExactSizeIterator<Item = usize>,
    select: impl Fn(std::ops::Range<usize>) -> Output + Send + Sync,
) -> Vec<Output> {
    let ranges = instruction_ranges(work, Workers::workers());
    if ranges.is_empty() {
        return Vec::new();
    }
    legalized_operations::function_ranges::map_ranges::<Workers, _>(ranges.len(), |lanes| {
        select(ranges[lanes.start].0.start..ranges[lanes.end - 1].0.end)
    })
}

fn build_geometries<'catalog>(
    unique_catalogs: &'catalog [Option<
        structural_storage::structural_type_catalog::StructuralTypeCatalog,
    >],
    target: target::NativeTarget,
) -> Result<NativeGeometries<'catalog>, SelectedInstructionError> {
    NativeGeometries::new(
        unique_catalogs.iter().map(|catalog| {
            catalog
                .as_ref()
                .map_or((&[][..], Default::default()), |catalog| {
                    (catalog.as_slice(), catalog.storage_inputs())
                })
        }),
        target,
    )
    .map_err(|_| SelectedInstructionError::custody())
}

/// Computes the exact `SelectedCallSummary` for one selected function so wave
/// scheduling and IPRA match `SelectedFunctions::prepare_call_summaries`.
pub fn selected_call_summary_of(function: &SelectedFunction) -> SelectedCallSummary {
    let mut direct = Vec::new();
    let mut has_call = false;
    for block in &function.blocks {
        for instruction in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            if let Some(target) = instruction.kind.call_target() {
                has_call = true;
                if let Some(machine) = target.machine() {
                    direct.push((
                        machine,
                        !matches!(
                            instruction.kind,
                            selected_instructions::SelectedInstructionKind::TailCall { .. }
                        ),
                    ));
                }
            }
        }
    }
    SelectedCallSummary {
        machine: function.machine,
        register_count: function.virtual_registers.len(),
        has_call,
        direct,
    }
}

fn catalog_has_noncanonical_or_odd_scalar(
    declarations: &[terminal_psi::StructuralTypeDeclaration],
) -> bool {
    let field_triggers = |field: &terminal_psi::StructuralFieldDeclaration| -> bool {
        if let Some(stored) = field
            .storage
            .as_ref()
            .and_then(|storage| storage.stored_scalar())
        {
            let canonical_diff = field.field_type.scalar_type() != Some(stored);
            let odd = runtime_abi::ScalarStorageCodec::from_scalar(stored)
                .is_some_and(|codec| matches!(codec.byte_size(), 3 | 5 | 6 | 7));
            if canonical_diff || odd {
                return true;
            }
        }
        if let Some(scalar) = field.field_type.scalar_type()
            && runtime_abi::ScalarStorageCodec::from_scalar(scalar)
                .is_some_and(|codec| matches!(codec.byte_size(), 3 | 5 | 6 | 7))
        {
            return true;
        }
        false
    };
    for decl in declarations {
        match &decl.shape {
            terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar) => {
                if runtime_abi::ScalarStorageCodec::from_scalar(*scalar)
                    .is_some_and(|codec| matches!(codec.byte_size(), 3 | 5 | 6 | 7))
                {
                    return true;
                }
            }
            terminal_psi::StructuralTypeShape::Record { fields, .. } => {
                if fields.iter().any(field_triggers) {
                    return true;
                }
            }
            terminal_psi::StructuralTypeShape::Sum { cases } => {
                if cases
                    .iter()
                    .any(|case| case.fields.iter().any(field_triggers))
                {
                    return true;
                }
            }
            terminal_psi::StructuralTypeShape::Mixed { fields, cases }
            | terminal_psi::StructuralTypeShape::TargetSum { fields, cases, .. } => {
                if fields.iter().any(field_triggers)
                    || cases
                        .iter()
                        .any(|case| case.fields.iter().any(field_triggers))
                {
                    return true;
                }
            }
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::ByteSequence(_)
            | terminal_psi::StructuralTypeShape::ElementView { .. }
            | terminal_psi::StructuralTypeShape::FixedArray { .. }
            | terminal_psi::StructuralTypeShape::Reference { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => {}
        }
    }
    false
}

fn codec_triggers_encoded_scalar(
    codec: runtime_abi::ScalarStorageCodec,
    storage_scalar: semantic_vocabulary::ScalarType,
) -> bool {
    let Some(canonical) = runtime_abi::ScalarStorageCodec::from_scalar(storage_scalar) else {
        return true;
    };
    codec != canonical || matches!(codec.byte_size(), 3 | 5 | 6 | 7)
}

fn record_establish_may_emit_encoded_scalar(
    parent_type: semantic_vocabulary::StructuralTypeId,
    fields: &[terminal_psi::RecordFieldInitializer],
    geometry: &crate::instruction_selection::native_geometry::NativeGeometry,
) -> bool {
    use crate::instruction_selection::structural_inputs::structural_reference_input::scalar_field_codec;
    let Ok(decl) = geometry.declaration(parent_type) else {
        return true;
    };
    let declared_fields = match &decl.shape {
        terminal_psi::StructuralTypeShape::Record { fields, .. }
        | terminal_psi::StructuralTypeShape::Mixed { fields, .. }
        | terminal_psi::StructuralTypeShape::TargetSum { fields, .. } => fields.as_slice(),
        terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
        | terminal_psi::StructuralTypeShape::Sum { .. }
        | terminal_psi::StructuralTypeShape::Opaque
        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
        | terminal_psi::StructuralTypeShape::ByteSequence(_)
        | terminal_psi::StructuralTypeShape::ElementView { .. }
        | terminal_psi::StructuralTypeShape::FixedArray { .. }
        | terminal_psi::StructuralTypeShape::Reference { .. }
        | terminal_psi::StructuralTypeShape::AtomicCell(_)
        | terminal_psi::StructuralTypeShape::TypeParameter => return false,
    };
    for initializer in fields {
        let Some(codec) = scalar_field_codec(parent_type, &[], initializer.field, geometry) else {
            continue;
        };
        let expected_scalar = declared_fields
            .iter()
            .find(|field| field.id == initializer.field)
            .and_then(|field| field.field_type.scalar_type());
        let Some(scalar) = expected_scalar else {
            return true;
        };
        if codec_triggers_encoded_scalar(codec, scalar) {
            return true;
        }
    }
    false
}

#[allow(clippy::too_many_arguments)]
fn prescan_one_legalized_function(
    source: &LegalizedScalarFunction,
    slab: Option<&LegalizedSlab>,
    ordered_machines: &[MachineId],
    check_encoded_scalar: bool,
    check_x86_probe_or_wide: bool,
    geometries: Option<&NativeGeometries<'_>>,
    unique_catalogs: &[Option<
        structural_storage::structural_type_catalog::StructuralTypeCatalog,
    >],
    catalog_has_noncanonical: &[bool],
    visited: &mut Vec<bool>,
    stack: &mut Vec<usize>,
) -> Result<(Vec<usize>, bool, bool, bool), SelectedInstructionError> {
    use crate::instruction_selection::native_geometry::NativeFunction;
    use crate::instruction_selection::selection::primitive_local_input::{
        read_geometry_parts, read_storage_codec_parts,
    };
    use crate::instruction_selection::selection::reference_input::borrowed_scalar_source;
    use crate::instruction_selection::structural_inputs::structural_reference_input::{
        field_store_geometry, primitive_store, projected_scalar_codec, scalar_field_codec,
    };
    use legalized_operations::{LegalizedScalarInstructionKind as Kind, LegalizedScalarTerminator};
    use operation_operands::calls::AbstractCallTarget;

    let blocks = &source.blocks;
    let block_count = blocks.len();
    visited.clear();
    visited.resize(block_count, false);
    stack.clear();
    let find_block = |id: semantic_vocabulary::BlockId| -> Option<usize> {
        let direct = id.get() as usize;
        if let Some(block) = blocks.get(direct)
            && block.id == id
        {
            return Some(direct);
        }
        if let Some(direct_m1) = direct.checked_sub(1)
            && let Some(block) = blocks.get(direct_m1)
            && block.id == id
        {
            return Some(direct_m1);
        }
        blocks.iter().position(|block| block.id == id)
    };
    if let Some(entry_idx) = find_block(source.entry_block) {
        visited[entry_idx] = true;
        stack.push(entry_idx);
        while let Some(block_idx) = stack.pop() {
            let mut visit_target = |target: semantic_vocabulary::BlockId| {
                if let Some(target_idx) = find_block(target)
                    && !visited[target_idx]
                {
                    visited[target_idx] = true;
                    stack.push(target_idx);
                }
            };
            match &blocks[block_idx].terminator {
                LegalizedScalarTerminator::Jump { successor, .. } => visit_target(successor.target),
                LegalizedScalarTerminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    visit_target(when_true.target);
                    visit_target(when_false.target);
                }
                LegalizedScalarTerminator::StructuralCase { cases, .. } => {
                    for case in cases.iter() {
                        visit_target(case.target);
                    }
                }
                LegalizedScalarTerminator::EliminateEmpty { .. }
                | LegalizedScalarTerminator::InvokeNoNormal { .. }
                | LegalizedScalarTerminator::ExternalCompletion { .. }
                | LegalizedScalarTerminator::Crash { .. }
                | LegalizedScalarTerminator::PrivilegeExit { .. }
                | LegalizedScalarTerminator::Return(_)
                | LegalizedScalarTerminator::ReturnCleanup { .. } => {}
            }
        }
    }

    let mut direct_callees = Vec::new();
    let mut has_indirect_call = false;
    let mut has_x86_probe_or_wide = false;
    let mut may_emit_encoded_scalar = false;

    let mut catalog_noncanonical = false;
    let mut native_fn_opt = None;
    let mut geometry_opt = None;
    if check_encoded_scalar && source.structural.is_some() {
        let (declarations, inputs) = source.native_layout_inputs();
        if let Some(geos) = geometries
            && let Some(geometry) = geos.get(declarations, inputs)
        {
            geometry_opt = Some(geometry);
            native_fn_opt = Some(NativeFunction::new(source, geometry));
        } else {
            may_emit_encoded_scalar = true;
        }
        if let Some(cat_idx) = unique_catalogs.iter().position(|cat| {
            let entry = cat.as_ref().map_or((&[][..], Default::default()), |c| {
                (c.as_slice(), c.storage_inputs())
            });
            entry.0.as_ptr() == declarations.as_ptr()
                && entry.0.len() == declarations.len()
                && entry.1.disable_x86_64_internal_vector128
                    == inputs.disable_x86_64_internal_vector128
        }) {
            catalog_noncanonical = catalog_has_noncanonical[cat_idx];
        } else {
            catalog_noncanonical = true;
        }
    }

    let mut record_call = |target: &AbstractCallTarget| match target {
        AbstractCallTarget::Machine(machine) => {
            if let Ok(callee_idx) = ordered_machines.binary_search(machine) {
                direct_callees.push(callee_idx);
            }
        }
        AbstractCallTarget::Callable { .. } => {
            has_indirect_call = true;
        }
    };

    for (block_idx, block) in blocks.iter().enumerate() {
        if !visited[block_idx] {
            continue;
        }
        let compact = slab
            .into_iter()
            .flat_map(|body| body.block_ops(block_idx).iter().map(move |row| (body, row)));
        let structural = compact.filter_map(|(body, row)| {
            if let Some(call) = body.call(row) {
                Some((None, Some(call), None))
            } else {
                Some((
                    Some(body.structural(row)?),
                    None,
                    body.op_meta[row.cold_meta_idx as usize].definition_site,
                ))
            }
        });
        for (kind, call, result) in structural.chain(
            block
                .instructions
                .iter()
                .map(|row| (Some(&row.kind), None, row.result)),
        ) {
            if let Some(call) = call {
                record_call(&call.target);
                continue;
            }
            let kind = kind.expect("structural operation");
            if check_x86_probe_or_wide
                && !has_x86_probe_or_wide
                && scalar_graph::wide_x86_feature(kind).is_some()
            {
                has_x86_probe_or_wide = true;
            }
            match kind {
                Kind::Call(call) => record_call(&call.target),
                Kind::InstallStaticInterrupt { calls, .. } => {
                    for call in calls.iter() {
                        record_call(&call.target);
                    }
                }
                Kind::RegisterAccess { event, .. } => {
                    if check_x86_probe_or_wide
                        && matches!(
                            event.operation(),
                            terminal_psi::RegisterOperation::CpuFeatureProbe(
                                target::CpuFeature::X86_64(_)
                            )
                        )
                    {
                        has_x86_probe_or_wide = true;
                    }
                }
                Kind::PackedIntegerUnary { .. }
                | Kind::PackedIntegerBinary { .. }
                | Kind::PackedIntegerTernary { .. }
                | Kind::PackedFloatUnary { .. }
                | Kind::PackedFloatBinary { .. }
                | Kind::PackedFloatTernary { .. } => {
                    if check_x86_probe_or_wide {
                        has_x86_probe_or_wide = true;
                    }
                }
                Kind::PrimitiveScalarRead { .. }
                | Kind::StructuralScalarFieldRead { .. }
                | Kind::StructuralByteSequenceFieldLength { .. }
                | Kind::ByteSequenceLength { .. }
                | Kind::ElementViewLength { .. } => {
                    if check_encoded_scalar
                        && !may_emit_encoded_scalar
                        && let Some(native_fn) = native_fn_opt.as_ref()
                    {
                        match read_geometry_parts(native_fn, kind, result) {
                            Some((place, _, pointer_slots)) => {
                                if pointer_slots
                                    .last()
                                    .is_some_and(|slot| slot.scalar_descriptor)
                                    || borrowed_scalar_source(native_fn, place).is_some()
                                {
                                    may_emit_encoded_scalar = true;
                                } else if catalog_noncanonical {
                                    let is_canonical = match (
                                        result,
                                        read_storage_codec_parts(native_fn, kind, result),
                                    ) {
                                        (Some(definition), Some(codec)) => {
                                            !codec_triggers_encoded_scalar(
                                                codec,
                                                definition.scalar_type.as_checking(),
                                            )
                                        }
                                        (Some(_), None) | (None, Some(_)) | (None, None) => false,
                                    };
                                    if !is_canonical {
                                        may_emit_encoded_scalar = true;
                                    }
                                }
                            }
                            None => may_emit_encoded_scalar = true,
                        }
                    }
                }
                Kind::StructuralScalarFieldStore {
                    destination,
                    path,
                    field,
                    storage_scalar,
                    byte_size,
                    ..
                } => {
                    if check_encoded_scalar
                        && !may_emit_encoded_scalar
                        && let (Some(native_fn), Some(geometry)) =
                            (native_fn_opt.as_ref(), geometry_opt)
                    {
                        if matches!(byte_size, 3 | 5 | 6 | 7)
                            || borrowed_scalar_source(native_fn, destination.place()).is_some()
                        {
                            may_emit_encoded_scalar = true;
                        } else {
                            match field_store_geometry(
                                destination.structural_type(),
                                path,
                                *field,
                                *storage_scalar,
                                geometry,
                            ) {
                                Some(store_geom) => {
                                    if store_geom
                                        .pointer_slots
                                        .last()
                                        .is_some_and(|slot| slot.scalar_descriptor)
                                    {
                                        may_emit_encoded_scalar = true;
                                    } else if catalog_noncanonical {
                                        let is_canonical = match scalar_field_codec(
                                            destination.structural_type(),
                                            path,
                                            *field,
                                            geometry,
                                        ) {
                                            Some(codec) => !codec_triggers_encoded_scalar(
                                                codec,
                                                *storage_scalar,
                                            ),
                                            None => false,
                                        };
                                        if !is_canonical {
                                            may_emit_encoded_scalar = true;
                                        }
                                    }
                                }
                                None => may_emit_encoded_scalar = true,
                            }
                        }
                    }
                }
                Kind::WriteOnlyPrimitiveStore {
                    destination,
                    path,
                    value,
                    byte_size,
                    ..
                } => {
                    if check_encoded_scalar
                        && !may_emit_encoded_scalar
                        && let (Some(native_fn), Some(geometry)) =
                            (native_fn_opt.as_ref(), geometry_opt)
                    {
                        if matches!(byte_size, 3 | 5 | 6 | 7)
                            || borrowed_scalar_source(native_fn, destination.place()).is_some()
                        {
                            may_emit_encoded_scalar = true;
                        } else {
                            match primitive_store(destination, path, value.scalar_type, geometry) {
                                Some(store_geom) => {
                                    if store_geom
                                        .pointer_slots
                                        .last()
                                        .is_some_and(|slot| slot.scalar_descriptor)
                                    {
                                        may_emit_encoded_scalar = true;
                                    } else if catalog_noncanonical {
                                        let is_canonical = match projected_scalar_codec(
                                            destination.structural_type(),
                                            path,
                                            geometry,
                                        ) {
                                            Some(codec) => !codec_triggers_encoded_scalar(
                                                codec,
                                                value.scalar_type,
                                            ),
                                            None => false,
                                        };
                                        if !is_canonical {
                                            may_emit_encoded_scalar = true;
                                        }
                                    }
                                }
                                None => may_emit_encoded_scalar = true,
                            }
                        }
                    }
                }
                Kind::EstablishRecord { result, fields, .. } => {
                    if check_encoded_scalar
                        && !may_emit_encoded_scalar
                        && catalog_noncanonical
                        && let Some(geometry) = geometry_opt
                        && record_establish_may_emit_encoded_scalar(
                            result.structural_type,
                            fields,
                            geometry,
                        )
                    {
                        may_emit_encoded_scalar = true;
                    }
                }
                Kind::StaticInterrupt { .. }
                | Kind::AccessLifecycle { .. }
                | Kind::EstablishActivationClaim { .. }
                | Kind::ReleaseActivationClaim { .. }
                | Kind::SplitActivationClaim { .. }
                | Kind::MergeActivationClaim { .. }
                | Kind::CoreResidentStore { .. }
                | Kind::CoreResidentLoad { .. }
                | Kind::CoreResidentProject { .. }
                | Kind::EstablishNativeCodeLayout { .. }
                | Kind::ProgramImageAddress { .. }
                | Kind::MachineAddress { .. }
                | Kind::ObserveStorageLocation { .. }
                | Kind::ActivateTaskRegister { .. }
                | Kind::ReloadSegmentDescriptors { .. }
                | Kind::ReadSegmentSelector { .. }
                | Kind::ReadTaskRegister { .. }
                | Kind::GlobalDescriptorTable { .. }
                | Kind::FxState { .. }
                | Kind::PortWrite { .. }
                | Kind::AccessorScalarAccess { .. }
                | Kind::AtomicFence { .. }
                | Kind::SelectMachine { .. }
                | Kind::FloatResultPolicy { .. }
                | Kind::AtomicAccess { .. }
                | Kind::IeeeFloatCompare { .. }
                | Kind::IeeeFloatClassify { .. }
                | Kind::NearestIeeeFloatArithmetic { .. }
                | Kind::EstablishByteSequenceConcatenation { .. }
                | Kind::EstablishStructuralArray { .. }
                | Kind::EstablishScalarArray { .. }
                | Kind::EstablishZeroedStructural { .. }
                | Kind::EstablishStructuralLocal { .. }
                | Kind::EstablishCase { .. }
                | Kind::EstablishAccessReference { .. }
                | Kind::ElementViewFixedArray { .. }
                | Kind::BorrowAt { .. }
                | Kind::UpgradeMutability { .. }
                | Kind::EstablishReference { .. }
                | Kind::ReleaseReference { .. }
                | Kind::EstablishPrimitiveLocal { .. }
                | Kind::PrimitiveLocalStore { .. }
                | Kind::StructuralByteSequenceFieldRead { .. }
                | Kind::ByteSequenceStore { .. }
                | Kind::StructuralByteSequenceFieldStore { .. }
                | Kind::StructuralByteViewFieldStore { .. }
                | Kind::StructuralByteSequenceFieldByteStore { .. }
                | Kind::StructuralCaseMembership { .. }
                | Kind::StructuralLeafCopy { .. }
                | Kind::StoreStructuralField { .. }
                | Kind::DecomposeStructuralValue { .. }
                | Kind::EstablishTrivialAffineLocal { .. }
                | Kind::HostedWriteByteI32 { .. }
                | Kind::AlphaConsoleReadByte { .. }
                | Kind::AlphaConsoleWriteByte { .. }
                | Kind::EstablishByteSequenceLiteral { .. }
                | Kind::ByteSequenceSubslice { .. }
                | Kind::ByteSequenceWrite { .. }
                | Kind::ByteSequenceRead { .. }
                | Kind::ByteSequencePredicate { .. }
                | Kind::ByteSequenceEqual { .. }
                | Kind::EstablishElementView { .. }
                | Kind::ElementViewWrite { .. }
                | Kind::ElementViewSubslice { .. }
                | Kind::ElementViewRead { .. }
                | Kind::Constant(_)
                | Kind::BooleanNot { .. }
                | Kind::IntegerWiden { .. }
                | Kind::ScalarRepresentationView { .. }
                | Kind::IntegerExactCast { .. }
                | Kind::BoundarySettlement(_)
                | Kind::NormalizedForeignCall(_)
                | Kind::SaturatingBinary { .. }
                | Kind::TrappingBinary { .. }
                | Kind::TrappingConvert { .. }
                | Kind::WrappingRemainder { .. }
                | Kind::WrappingDivide { .. }
                | Kind::WrappingAdd { .. }
                | Kind::WrappingSubtract { .. }
                | Kind::WrappingMultiply { .. }
                | Kind::WrappingShiftLeft { .. }
                | Kind::WrappingShiftRight { .. }
                | Kind::ExactShiftLeft { .. }
                | Kind::ExactShiftRight { .. }
                | Kind::ExactBinary { .. }
                | Kind::BitwiseAnd { .. }
                | Kind::BitwiseOr { .. }
                | Kind::BitwiseXor { .. }
                | Kind::BitwiseNot { .. }
                | Kind::BitOp { .. }
                | Kind::Compare { .. } => {}
            }
        }
        if let LegalizedScalarTerminator::InvokeNoNormal { call, .. } = &block.terminator {
            record_call(&call.target);
        }
        for (_, cleanup_call) in block.terminator.cleanup_calls() {
            record_call(&cleanup_call.target);
        }
    }
    if direct_callees.len() > 1 {
        direct_callees.sort_unstable();
        direct_callees.dedup();
    }
    Ok((
        direct_callees,
        has_indirect_call,
        has_x86_probe_or_wide,
        may_emit_encoded_scalar,
    ))
}
