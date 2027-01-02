// Streaming per-function Stage 04 (`TargetOperations -> SelectedInstructions`)
// session. Replaces whole-program `SelectedInstructionPlan` accumulation with:
//   1. `PreparedSelectionSession::prepare`: binds installations, register
//      environment, foreign scalar backing proofs, and single-pass plan facts
//      (x86 probes, fixed activations, code layout targets) in canonical
//      `MachineId` order.
//   2. Scan legalized call edges and range evidence. Select only feature
//      and codec seeds, plus the callers or callees required by their proofs.
//   3. `take_wave_sources` + `select_wave_function`: streams each function in
//      a wave directly into Stage 05 and drops its `LegalizedSlab`
//      before returning.

use std::sync::{Arc, OnceLock};

use crate::input::{BoundExecutionPlan, SelectionInput};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::call_abi::key_index::CallKeyIndex;
use crate::instruction_selection::selection::constraints::require_key_rows;
use crate::instruction_selection::selection::construction::caller_ranges::{
    self, Updates as CallerRangeUpdates,
};
use crate::instruction_selection::selection::construction::{
    needs_wide_reselect_slab, scan_plan_streaming_facts_in, vectorize_deferred_loops,
};
use crate::instruction_selection::selection::foreign_scalar_backings::{
    BackingAnalysis, BackingProof, ForeignScalarBackings, ForeignScalarBackingsIndex,
};
use crate::instruction_selection::selection::scalar_graph::{
    self, ContractDeferral, SelectionContext, WideFeatures,
};
use crate::instruction_selection::selection::view_descriptor_loads::CleanupScratch;
use crate::selected::{OptimizedSelectionPipelineError, selection_custody_core};
use legalized_operations::function_ranges::{FunctionRanges, instruction_ranges};
use legalized_operations::native_geometry::FrozenNativeGeometries as NativeGeometries;
use legalized_operations::{LegalizedOperationPlan, LegalizedSlab, PreparedExecutionPlan};
use optimization_core::{Optimization, OptimizationSelections, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instruction_analyses::feature_availability::{
    X86DispatchAnalysis, X86DispatchSummary, dispatch_entries,
};
use selected_instructions::{
    SelectedCallSummary, SelectedFunction, SelectedInstruction, SelectedProgramContracts,
    SelectedValueRanges, StagedOptimizedCustodyCore,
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
    x86_disabled_features: target::X86FeatureSet,
    aarch64_features: target::Aarch64FeatureSet,
    aarch64_disabled_features: target::Aarch64FeatureSet,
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
        slabs: Vec<usize>,
    },
}

/// Pass 0 observers consume a function by value. Keep the unmodified
/// selection for the wave, including the ranges before caller refinement.
pub struct SelectionSeed {
    bundle: scalar_graph::fact_transport::SelectedFunctionBundle,
    deferred: ContractDeferral,
}

impl SelectionSeed {
    fn restore(
        &mut self,
        provenance: target_vocabulary::TerminalPsiProvenance,
        structural: Option<target_vocabulary::LegalizedStructuralContract>,
    ) {
        if self.deferred.provenance {
            self.bundle.function.provenance = provenance;
        }
        if self.deferred.structural {
            self.bundle.function.structural = structural;
        }
        self.deferred = ContractDeferral::default();
    }
}

// Allocate slots only in groups that contain observed functions. Parallel
// observers publish once. Wave extraction has exclusive access and moves out.
const SEED_GROUP: usize = 32;
#[derive(Default)]
struct SeedTable {
    groups: Box<[OnceLock<Box<[OnceLock<SelectionSeed>]>>]>,
}

impl SeedTable {
    fn new(count: usize) -> Self {
        Self {
            groups: (0..count.div_ceil(SEED_GROUP))
                .map(|_| OnceLock::new())
                .collect(),
        }
    }

    fn publish(&self, index: usize, seed: SelectionSeed) {
        let group = self.groups[index / SEED_GROUP]
            .get_or_init(|| (0..SEED_GROUP).map(|_| OnceLock::new()).collect());
        group[index % SEED_GROUP].get_or_init(|| seed);
    }

    fn take(&mut self, index: usize) -> Option<SelectionSeed> {
        self.groups.get_mut(index / SEED_GROUP)?.get_mut()?[index % SEED_GROUP].take()
    }
}

/// Detach the owned slots once. Selection workers can then borrow the session's
/// immutable type catalogs across every wave. Audits keep the original plan.
pub struct WaveSources {
    seeds: SeedTable,
    owned: Option<Box<[Option<LegalizedSlab>]>>,
}

impl WaveSources {
    pub fn take(&mut self, index: usize) -> WaveFunctionSource {
        let body = self.owned.as_mut().map(|slots| {
            slots[index]
                .take()
                .expect("each function is selected in exactly one wave")
        });
        if let Some(mut seed) = self.seeds.take(index) {
            if let Some(body) = body {
                let header = body.into_header().expect("validated seed");
                seed.restore(header.provenance, header.structural);
            }
            return WaveFunctionSource::Selected(seed);
        }
        match body {
            Some(body) => WaveFunctionSource::Owned(body),
            None => WaveFunctionSource::Retained(index),
        }
    }
}

/// Owned or retained function source handed to one wave worker.
/// Dropping `WaveFunctionSource::Owned` releases the `LegalizedSlab` immediately.
pub enum WaveFunctionSource {
    Selected(SelectionSeed),
    Owned(LegalizedSlab),
    Retained(usize), // Canonical sorted index into `PreparedSelectionSession`.
}

/// Lightweight Pass-0 prescan facts extracted directly from
/// `LegalizedSlab` without running Stage 04 instruction selection.
/// Direct callees are packed in a flat CSR array (`direct_callee_offsets` +
/// `direct_callee_items`) to avoid per-function heap allocations.
pub struct SparsePass0Prescan {
    direct_callee_offsets: Box<[u32]>,
    direct_callee_items: Box<[usize]>,
    pub has_indirect_call: Box<[bool]>,
    non_tail: Box<[bool]>,
    pub has_x86_probe: Box<[bool]>,
    pub has_wide_candidate: Box<[bool]>,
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
    geometries: legalized_operations::native_geometry::NativeGeometries<'session>,
    cleanup: CleanupScratch,
    instructions: Vec<SelectedInstruction>,
}

pub struct SelectionPublication {
    semantic: target_vocabulary::publication::SemanticEmissionFacts,
    private_references: Vec<function_identity::MachineFunctionIdentity>,
    installations: Arc<installation_admission::PlannedInstallationResources>,
}

pub struct PreparedSelectionSession<Publication = SelectionPublication> {
    storage: SelectionPlanStorage,
    seeds: SeedTable,
    publication: Publication,
    installation_facts: Arc<crate::input::BoundInstallations>,
    crypto_rounds: Vec<(MachineId, terminal_psi::CheckedCryptoRound)>,
    register_environment: ValidatedTargetRegisterEnvironment,
    selections: OptimizationSelections,
    budget_per_pass: OptimizationWorkBudget,
    flags: BoundSelectionFlags,
    custody: StagedOptimizedCustodyCore,
    call_key_index: CallKeyIndex,
    target_facts: scalar_graph::TargetSelectionFacts,
    layouts: NativeGeometries,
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
    defer_loops: bool,
    can_defer_contracts: bool,
    caller_updates: CallerRangeUpdates,
    dispatch_entries: Vec<target::X86FeatureSet>,
    local_wide_features: Vec<Option<Vec<target::X86FeatureSet>>>, // Some(empty) means only the entry contributes.
}

/// Inputs admitted for selection. Only a lowered body carries authority
/// to publish emission facts after the final wave.
pub struct SelectionPreparation<Publication> {
    pub(crate) program: legalized_operations::PreparedInstructionSelection,
    pub(crate) installation_facts: Arc<crate::input::BoundInstallations>,
    pub(crate) features: target::X86FeatureSet,
    pub(crate) disabled_features: target::X86FeatureSet,
    pub(crate) aarch64_features: target::Aarch64FeatureSet,
    pub(crate) aarch64_disabled_features: target::Aarch64FeatureSet,
    pub(crate) permits_vectors: bool,
    pub(crate) crypto_rounds: Vec<(MachineId, terminal_psi::CheckedCryptoRound)>,
    pub(crate) publication: Publication,
}

impl TryFrom<SelectionInput> for SelectionPreparation<SelectionPublication> {
    type Error = OptimizedSelectionPipelineError;
    fn try_from(input: SelectionInput) -> Result<Self, Self::Error> {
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
        let features = semantic.admission.x86_features();
        let disabled_features = semantic.admission.x86_disabled_features();
        let aarch64_features = semantic.admission.aarch64_features();
        let aarch64_disabled_features = semantic.admission.aarch64_disabled_features();
        let permits_vectors = installations.permits_opportunistic_vector_registers();
        let facts = Arc::clone(installations.facts());
        let publication = SelectionPublication {
            semantic,
            private_references,
            installations: Arc::new(installations),
        };
        let crypto_rounds =
            if target_plan.target.architecture == target::Architecture::X86_64 && permits_vectors {
                publication.semantic.admission.crypto_rounds().to_vec()
            } else {
                Vec::new()
            };
        Ok(Self {
            program,
            installation_facts: facts,
            features,
            disabled_features,
            aarch64_features,
            aarch64_disabled_features,
            permits_vectors,
            publication,
            crypto_rounds,
        })
    }
}

impl PreparedSelectionSession {
    pub fn semantic(&self) -> &target_vocabulary::publication::SemanticEmissionFacts {
        &self.publication.semantic
    }

    pub fn installations(&self) -> &Arc<installation_admission::PlannedInstallationResources> {
        &self.publication.installations
    }

    pub fn into_body_facts(self) -> Arc<physical_program::NativeBodyFacts> {
        let installations = Arc::unwrap_or_clone(self.publication.installations);
        crate::issue_joined_body_facts(
            self.publication.semantic,
            self.publication.private_references,
            installations,
        )
    }
}

impl<Publication: Sync> PreparedSelectionSession<Publication> {
    pub fn prepare<Workers: FunctionRanges>(
        input: impl TryInto<SelectionPreparation<Publication>, Error = OptimizedSelectionPipelineError>,
    ) -> Result<Self, OptimizedSelectionPipelineError> {
        let SelectionPreparation {
            program,
            installation_facts,
            features,
            disabled_features,
            aarch64_features,
            aarch64_disabled_features,
            permits_vectors,
            publication,
            mut crypto_rounds,
        } = input.try_into()?;
        let register_environment =
            register_environment::baseline_target_register_environment(program.plan.plan().target)
                .map_err(OptimizedSelectionPipelineError::RegisterEnvironment)?;
        let legalized_operations::PreparedInstructionSelection {
            plan,
            target_rules,
            selections,
            budget_per_pass,
        } = program;
        // Sorting and the installation prepass read headers before wave selection.
        let slabs = plan.scalar_slabs();
        if let Some(invalid) = map_selection_ranges::<Workers, _>(
            slabs.iter().map(|slab| slab.ops.len().max(1)),
            |mut range| range.find(|&index| slabs[index].checked_header().is_none()),
        )
        .into_iter()
        .flatten()
        .next()
        {
            return Err(OptimizedSelectionPipelineError::Selection(
                scalar_graph::invalid_slab(invalid),
            ));
        }
        let (storage, can_defer_contracts) = match Arc::try_unwrap(plan) {
            Ok(prepared) => {
                let (owned_plan, mut owned_functions) = prepared.into_streaming_parts();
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
            Err(retained) => {
                let raw = retained.scalar_slabs();
                let mut sorted_indices: Vec<usize> = (0..raw.len()).collect();
                if !raw.is_sorted_by_key(|slab| slab.header().machine) {
                    sorted_indices.sort_unstable_by_key(|&index| raw[index].header().machine);
                }
                (
                    SelectionPlanStorage::Retained {
                        plan: retained,
                        slabs: sorted_indices,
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
        let (x86_deployment_features, x86_disabled_features, vnni_encoding) =
            if target.target.architecture == target::Architecture::X86_64 {
                let vnni = if features.contains(target::X86TargetFeature::Avx512vl)
                    && features.contains(target::X86TargetFeature::Avx512Vnni)
                {
                    Some(selected_instructions::instructions::VnniEncoding::Evex)
                } else if features.contains(target::X86TargetFeature::AvxVnni) {
                    Some(selected_instructions::instructions::VnniEncoding::Vex)
                } else {
                    None
                };
                (features, disabled_features, vnni)
            } else {
                (
                    target::X86FeatureSet::EMPTY,
                    target::X86FeatureSet::EMPTY,
                    None,
                )
            };
        let (aarch64_features, aarch64_disabled_features) =
            if target.target.architecture == target::Architecture::Aarch64 {
                (aarch64_features, aarch64_disabled_features)
            } else {
                (
                    target::Aarch64FeatureSet::EMPTY,
                    target::Aarch64FeatureSet::EMPTY,
                )
            };
        let x86_wide_compare_exchange =
            features.contains(target::X86TargetFeature::CompareExchange16Bytes);
        let (allow_opportunistic_vector_registers, allow_vector128_copy) =
            crate::compute_vector_register_policy(
                permits_vectors,
                target.profile,
                selections.contains(Optimization::SelectedPackedVectorPromotion),
            );
        let has_crypto_rounds = target.target.architecture == target::Architecture::X86_64
            && allow_opportunistic_vector_registers;
        let (x86_aes_ni, x86_sha_ni) = if has_crypto_rounds {
            (
                features.contains(target::X86TargetFeature::AesNi),
                features.contains(target::X86TargetFeature::ShaNi),
            )
        } else {
            (false, false)
        };
        let microarch_profile = None;
        let pgo_profile = optimization_core::PgoProfile::empty();
        let flags = BoundSelectionFlags {
            remainder_mask,
            signed_power_of_two_remainder,
            scaled_loads,
            target_tail_call_optimization,
            target_instruction_fusion,
            target_scalar_cleanup,
            x86_deployment_features,
            x86_disabled_features,
            aarch64_features,
            aarch64_disabled_features,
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

        if !has_crypto_rounds {
            crypto_rounds.clear();
        }
        let bound = build_bound_plan(target, &installation_facts, &crypto_rounds, flags)?;
        let custody =
            selection_custody_core(&selections, budget_per_pass, &register_environment, &bound);

        let slabs: Vec<&LegalizedSlab> = match &storage {
            SelectionPlanStorage::Owned { functions, .. } => functions
                .iter()
                .map(|slot| slot.as_ref().expect("freshly owned body"))
                .collect(),
            SelectionPlanStorage::Retained { plan, slabs, .. } => slabs
                .iter()
                .map(|&index| &plan.scalar_slabs()[index])
                .collect(),
        };
        let ordered_machines: Vec<MachineId> =
            slabs.iter().map(|slab| slab.header().machine).collect();
        let operation_counts: Box<[usize]> = slabs.iter().map(|body| body.ops.len()).collect();
        let mut unique_catalog_pairs = Vec::new();
        for slab in &slabs {
            let source = slab.header();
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

        let layouts = NativeGeometries::new_parallel::<Workers>(
            catalog_inputs(&unique_catalogs),
            target.target,
        )
        .map_err(|_| {
            OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
        })?;
        let streaming_facts = scan_plan_streaming_facts_in::<Workers>(&bound, &slabs);
        let backings_index = ForeignScalarBackingsIndex::new_in::<Workers>(
            target,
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
        .with_x86_disabled_features(flags.x86_disabled_features)
        .with_aarch64_features(flags.aarch64_features)
        .with_aarch64_disabled_features(flags.aarch64_disabled_features)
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
        let (caller_updates, indices) = if expected_caller_sites.is_empty() {
            (CallerRangeUpdates::default(), Vec::new())
        } else {
            caller_ranges::from_legalized::<Workers>(&expected_caller_sites, &slabs, &bound)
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

        let mut session = Self {
            storage,
            seeds: SeedTable::new(function_count),
            publication,
            installation_facts,
            crypto_rounds,
            register_environment,
            selections,
            budget_per_pass,
            flags,
            custody,
            call_key_index,
            target_facts,
            layouts,
            unique_catalogs,
            proofs,
            base_contracts: Arc::new(base_contracts),
            ordered_machines,
            operation_counts,
            dispatch: streaming_facts.dispatch,
            has_any_x86_probe: streaming_facts.has_any_x86_probe,
            has_fixed_activations: streaming_facts.has_fixed_activations,
            code_layout_machines: streaming_facts.code_layout_machines,
            defer_loops,
            can_defer_contracts,
            caller_updates,
            dispatch_entries: Vec::new(),
            local_wide_features: Vec::new(),
        };
        if !indices.is_empty() {
            let bound = session.bound_plan();
            let facts = session
                .observe_bundles::<Workers, _, _, std::convert::Infallible>(
                    &indices,
                    true,
                    || Ok(()),
                    |(), _, bundle| {
                        let mut facts = caller_ranges::CallerFacts::default();
                        facts.record(
                            &bundle,
                            &session.base_contracts,
                            &bound,
                            &session.register_environment,
                        );
                        Ok(facts)
                    },
                )
                .map_err(|failure| match failure {
                    Ok(error) => error,
                    Err(never) => match never {},
                })?;
            let selected = caller_ranges::resolve(
                &expected_caller_sites,
                facts.into_iter().map(|(_, facts)| facts).collect(),
            )
            .ok_or_else(|| {
                OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
            })?;
            session.caller_updates.refine(selected).ok_or_else(|| {
                OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
            })?;
        }
        Ok(session)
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
        self.plan().optimization_unit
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

    pub fn dispatch_entry(&self, sorted_index: usize) -> target::X86FeatureSet {
        self.dispatch_entries
            .get(sorted_index)
            .copied()
            .unwrap_or(target::X86FeatureSet::EMPTY)
    }

    pub fn call_summaries(&self, prescan: &SparsePass0Prescan) -> Vec<SelectedCallSummary> {
        self.ordered_machines
            .iter()
            .enumerate()
            .map(|(index, &machine)| {
                let start = prescan.direct_callee_offsets[index] as usize;
                let callees = prescan.direct_callees(index);
                let body = self.slab(index);
                let source = body.header();
                let foreign = !body.cold_foreign_calls.is_empty();
                // A cost hint for small leaf preservation. Actual register
                // placement still uses the final selected register roster.
                let register_count = source.parameters.len()
                    + self.operation_counts[index]
                    + source.block_parameters().count();
                let direct = callees
                    .iter()
                    .enumerate()
                    .map(|(offset, &callee)| {
                        (
                            self.ordered_machines[callee],
                            prescan.non_tail[start + offset],
                        )
                    })
                    .collect();
                SelectedCallSummary {
                    machine,
                    register_count,
                    has_call: prescan.has_indirect_call[index] || !callees.is_empty() || foreign,
                    direct,
                }
            })
            .collect()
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
            &self.installation_facts,
            &self.crypto_rounds,
            self.flags,
        )
        .expect("bound execution plan already validated in PreparedSelectionSession::prepare")
    }

    fn slab(&self, index: usize) -> &LegalizedSlab {
        match &self.storage {
            SelectionPlanStorage::Owned { functions, .. } => functions[index]
                .as_ref()
                .expect("body available before waves"),
            SelectionPlanStorage::Retained { plan, slabs, .. } => {
                &plan.scalar_slabs()[slabs[index]]
            }
        }
    }

    /// Creates recycled per-worker selection scratch borrowing this session's
    /// deduplicated native type geometries.
    pub fn new_worker_scratch(
        &self,
    ) -> Result<SelectionWorkerScratch<'_>, OptimizedSelectionPipelineError> {
        let geometries = self
            .layouts
            .worker(catalog_inputs(&self.unique_catalogs))
            .ok_or_else(|| {
                OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
            })?;
        Ok(SelectionWorkerScratch {
            geometries,
            cleanup: CleanupScratch::new(),
            instructions: Vec::new(),
        })
    }

    /// Walk reachable legalized operations before instruction selection.
    /// Hot scalar arithmetic has no probe or descriptor side effects.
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
                let geometries = if check_encoded_scalar || check_x86_probe_or_wide {
                    Some(&self.layouts)
                } else {
                    None
                };
                let mut rows = Vec::with_capacity(range.len());
                let mut visited = Vec::new();
                let mut stack = Vec::new();
                let mut edges = Vec::new();
                let mut callees = Vec::new();
                for sorted_index in range {
                    let row = prescan_one_legalized_function(
                        self.slab(sorted_index),
                        self.flags.target_tail_call_optimization,
                        self.flags.allow_auto_vectorize,
                        ordered_machines,
                        check_encoded_scalar,
                        check_x86_probe_or_wide,
                        geometries,
                        &self.unique_catalogs,
                        &catalog_has_noncanonical,
                        &mut visited,
                        &mut stack,
                        &mut callees,
                    )?;
                    edges.append(&mut callees);
                    rows.push(row);
                }
                Ok::<_, SelectedInstructionError>((rows, edges))
            },
        );
        let mut direct_callee_offsets = Vec::with_capacity(function_count + 1);
        let mut direct_callee_items = Vec::new();
        let mut non_tail = Vec::new();
        let mut has_indirect_call = Vec::with_capacity(function_count);
        let mut has_x86_probe = Vec::with_capacity(function_count);
        let mut has_wide_candidate = Vec::with_capacity(function_count);
        let mut may_emit_encoded_scalar = Vec::with_capacity(function_count);
        direct_callee_offsets.push(0u32);
        for part in parts {
            let (rows, edges) = part.map_err(OptimizedSelectionPipelineError::Selection)?;
            let mut offset = 0;
            for (count, indirect, x86_probe, wide_candidate, enc) in rows {
                let end = offset + count;
                for &(callee, returns) in &edges[offset..end] {
                    direct_callee_items.push(callee);
                    non_tail.push(returns);
                }
                offset = end;
                direct_callee_offsets.push(u32::try_from(direct_callee_items.len()).map_err(
                    |_| {
                        OptimizedSelectionPipelineError::Selection(
                            SelectedInstructionError::custody(),
                        )
                    },
                )?);
                has_indirect_call.push(indirect);
                has_x86_probe.push(x86_probe);
                has_wide_candidate.push(wide_candidate);
                may_emit_encoded_scalar.push(enc);
            }
        }
        Ok(SparsePass0Prescan {
            direct_callee_offsets: direct_callee_offsets.into_boxed_slice(),
            non_tail: non_tail.into_boxed_slice(),
            direct_callee_items: direct_callee_items.into_boxed_slice(),
            has_indirect_call: has_indirect_call.into_boxed_slice(),
            has_x86_probe: has_x86_probe.into_boxed_slice(),
            has_wide_candidate: has_wide_candidate.into_boxed_slice(),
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
                        )
                    };
                    let body = self.slab(index);
                    body.cold_structural.iter().any(address)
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
            bool,
            target::X86FeatureSet,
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
        let deployment_has_avx = deployment_features
            .with_implied()
            .contains(target::X86TargetFeature::Avx);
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
                        let slab = self.slab(sorted_index);
                        let source = slab.header();
                        let backings = ForeignScalarBackings(&proofs[sorted_index]);
                        let wide_features = proved.map(|(entries, local)| WideFeatures {
                            entry: entries[sorted_index],
                            blocks: local[sorted_index].as_deref().unwrap_or(&[]),
                        });
                        let entry_features = proved
                            .map_or(target::X86FeatureSet::EMPTY, |(entries, _)| {
                                entries[sorted_index]
                            });
                        let is_wide_seed = proved.is_some()
                            || prescan.has_x86_probe[sorted_index]
                            || (deployment_has_avx && prescan.has_wide_candidate[sorted_index]);
                        let mut bundle = scalar_graph::build_from_slab(
                            sorted_index,
                            slab,
                            scratch.geometries.for_selection(slab).ok_or_else(|| {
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
                                defer_contracts: if is_wide_seed {
                                    ContractDeferral {
                                        provenance: false,
                                        structural: false,
                                    }
                                } else {
                                    pass0_defer
                                },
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
                                bundle.function.clone(),
                                bundle.transport.selected_value_ranges.clone(),
                                is_wide_seed,
                                entry_features,
                            )
                        });
                        let observed = match observed {
                            Some(Err(error)) => {
                                if guards.is_none()
                                    || !needs_wide_reselect_slab(slab, deployment_features, None)
                                {
                                    return Err(Err(error));
                                }
                                worker_state = Some(init_worker().map_err(Err)?);
                                Some(Err(error))
                            }
                            other => other,
                        };
                        let features = std::mem::take(&mut bundle.local_wide_features);
                        let seed = SelectionSeed {
                            bundle,
                            deferred: if is_wide_seed {
                                ContractDeferral::default()
                            } else {
                                pass0_defer
                            },
                        };
                        rows.push((sorted_index, guards, features, observed, seed));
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

        let mut seeds = SeedTable::new(function_count);
        for part in select(seed_indices, None) {
            for (index, guards, features, observed, seed) in part? {
                seeds.publish(index, seed);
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
                let needed =
                    needs_wide_reselect_slab(self.slab(index), deployment_features, Some(&proof));
                let proof_gains_avx = !deployment_has_avx
                    && (entries[index]
                        .with_implied()
                        .contains(target::X86TargetFeature::Avx)
                        || blocks_slice.iter().any(|features| {
                            features
                                .with_implied()
                                .contains(target::X86TargetFeature::Avx)
                        }));
                let needs_pass0_wide_observe =
                    run_observer && proof_gains_avx && prescan.has_wide_candidate[index];
                // Only a changed dispatch proof invalidates the original selection.
                if needed {
                    seeds.take(index);
                    if local_features[index].is_none() {
                        local_features[index] = Some(Vec::new());
                    }
                    reselect_indices.push(index);
                } else {
                    local_features[index] = None;
                    if needs_pass0_wide_observe {
                        reselect_indices.push(index);
                    }
                }
            }
            if run_observer
                && let Some(first) =
                    observed_by_index
                        .iter()
                        .enumerate()
                        .position(|(index, obs)| {
                            reselect_indices.binary_search(&index).is_err()
                                && matches!(obs, Some(Err(_)))
                        })
            {
                reselect_indices.truncate(reselect_indices.partition_point(|&index| index < first));
            }
            if !reselect_indices.is_empty() && run_observer {
                for part in select(&reselect_indices, Some((&entries, &local_features))) {
                    for (index, _, _, observed, seed) in part? {
                        seeds.publish(index, seed);
                        if let Some(obs) = observed {
                            observed_by_index[index] = Some(obs);
                        }
                    }
                }
            }
            self.dispatch_entries = entries;
            self.local_wide_features = local_features;
        }

        self.seeds = seeds;
        let mut results = Vec::new();
        for (index, observed) in observed_by_index.into_iter().enumerate() {
            if let Some(obs) = observed {
                results.push((index, obs.map_err(Err)?));
            }
        }
        Ok(results)
    }

    /// Use the solved feature proofs on additional codec and AVX edges.
    /// Only promotion needs full provenance and structural contracts.
    pub fn select_sparse_observer_indices<Workers, WorkerState, Summary, E>(
        &self,
        indices: &[usize],
        promote: bool,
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
        self.observe_bundles::<Workers, _, _, _>(
            indices,
            promote,
            init_worker,
            |worker, index, bundle| {
                let summary = observe_function(
                    worker,
                    index,
                    bundle.function.clone(),
                    bundle.transport.selected_value_ranges.clone(),
                )?;
                self.seeds.publish(
                    index,
                    SelectionSeed {
                        bundle,
                        deferred: ContractDeferral {
                            provenance: !promote,
                            structural: !promote && !self.defer_loops,
                        },
                    },
                );
                Ok(summary)
            },
        )
    }

    fn observe_bundles<Workers: FunctionRanges, WorkerState, Summary: Send, E: Send>(
        &self,
        indices: &[usize],
        promote: bool,
        init_worker: impl Fn() -> Result<WorkerState, E> + Sync,
        observe_function: impl Fn(
            &mut WorkerState,
            usize,
            scalar_graph::fact_transport::SelectedFunctionBundle,
        ) -> Result<Summary, E>
        + Sync,
    ) -> Result<Vec<(usize, Summary)>, Result<OptimizedSelectionPipelineError, E>> {
        if indices.is_empty() {
            return Ok(Vec::new());
        }
        let mut selection = self.bound_plan();
        selection.allow_auto_vectorize &= !self.defer_loops;
        let pass0_defer = ContractDeferral {
            provenance: !promote,
            structural: !promote && !self.defer_loops,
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
                    let slab = self.slab(sorted_index);
                    let source = slab.header();
                    let backings = ForeignScalarBackings(&proofs[sorted_index]);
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
                    let bundle = scalar_graph::build_from_slab(
                        sorted_index,
                        slab,
                        scratch.geometries.for_selection(slab).ok_or_else(|| {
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
                    let observed =
                        observe_function(&mut worker_state, sorted_index, bundle).map_err(Err)?;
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
        WaveSources {
            owned,
            seeds: std::mem::take(&mut self.seeds),
        }
    }

    /// Runs Stage 04 for one function in a wave, applies resolved interprocedural
    /// caller value ranges and deferred loop vectorization, moves deferred
    /// contracts, and drops `source` immediately when exclusively owned.
    pub fn select_wave_function(
        &self,
        sorted_index: usize,
        source: WaveFunctionSource,
        scratch: &mut SelectionWorkerScratch<'_>,
        selected: &mut selected_instructions::SelSlab,
    ) -> Result<SelectedFunctionOutput, OptimizedSelectionPipelineError> {
        let bound = self.bound_plan();
        let target_op_count = self.operation_counts[sorted_index] as u64;
        let constraints = self.register_environment.selected_keys_ref();
        let mut select = |slab: &LegalizedSlab| {
            let mut selection = bound;
            selection.allow_auto_vectorize &= !self.defer_loops;
            let defer_contracts = ContractDeferral {
                provenance: self.can_defer_contracts,
                structural: self.can_defer_contracts && !self.defer_loops,
            };

            let source_ref = slab.header();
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
            let backings = ForeignScalarBackings(&self.proofs[sorted_index]);
            let geometry = scratch.geometries.for_selection(slab).ok_or_else(|| {
                OptimizedSelectionPipelineError::Selection(SelectedInstructionError::custody())
            })?;
            let context = SelectionContext {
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
            };
            scalar_graph::build_from_slab(
                sorted_index,
                slab,
                geometry,
                context,
                &mut scratch.cleanup,
                &mut scratch.instructions,
            )
            .map_err(OptimizedSelectionPipelineError::Selection)
            .map(|bundle| SelectionSeed {
                bundle,
                deferred: defer_contracts,
            })
        };
        let mut seed = match source {
            WaveFunctionSource::Selected(seed) => seed,
            WaveFunctionSource::Retained(index) => select(self.slab(index))?,
            WaveFunctionSource::Owned(body) => {
                let mut seed = select(&body)?;
                let header = body.into_header().ok_or_else(|| {
                    OptimizedSelectionPipelineError::Selection(scalar_graph::invalid_slab(
                        sorted_index,
                    ))
                })?;
                seed.restore(header.provenance, header.structural);
                seed
            }
        };
        if seed.deferred.provenance || seed.deferred.structural {
            let header = self.slab(sorted_index).header();
            seed.restore(header.provenance.clone(), header.structural.clone());
        }
        let mut bundle = seed.bundle;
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

        // Stage 05 consumes `&mut SelectedFunction` directly in `promote_selected_slab`
        // and clears `selected` before Stage 06. Avoid copying 1.2M+ instructions and
        // cloning their provenance `Arc`s into `selected` only to discard them immediately.
        selected.clear_retain_capacity();
        let selected_instruction_count = bundle
            .function
            .blocks
            .iter()
            .map(|block| block.instructions.len() + 1)
            .sum::<usize>() as u64;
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
    installation_facts: &'input crate::input::BoundInstallations,
    crypto_rounds: &'input [(MachineId, terminal_psi::CheckedCryptoRound)],
    flags: BoundSelectionFlags,
) -> Result<BoundExecutionPlan<'input>, OptimizedSelectionPipelineError> {
    let mut bound = BoundExecutionPlan::bind(plan, installation_facts)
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

fn catalog_inputs(
    unique_catalogs: &[Option<
        structural_storage::structural_type_catalog::StructuralTypeCatalog,
    >],
) -> impl ExactSizeIterator<
    Item = (
        &[terminal_psi::StructuralTypeDeclaration],
        calling_conventions::terminal_layout::StorageLayoutInputs<'_>,
    ),
> {
    unique_catalogs.iter().map(|catalog| {
        catalog
            .as_ref()
            .map_or((&[][..], Default::default()), |catalog| {
                (catalog.as_slice(), catalog.storage_inputs())
            })
    })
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

type PrescanEdges = Vec<(usize, bool)>;

#[allow(clippy::too_many_arguments)]
fn prescan_one_legalized_function(
    slab: &LegalizedSlab,
    tail_calls: bool,
    allow_auto_vectorize: bool,
    ordered_machines: &[MachineId],
    check_encoded_scalar: bool,
    check_x86_probe_or_wide: bool,
    geometries: Option<&NativeGeometries>,
    unique_catalogs: &[Option<
        structural_storage::structural_type_catalog::StructuralTypeCatalog,
    >],
    catalog_has_noncanonical: &[bool],
    visited: &mut Vec<bool>,
    stack: &mut Vec<usize>,
    direct_callees: &mut PrescanEdges,
) -> Result<(usize, bool, bool, bool, bool), SelectedInstructionError> {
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

    enum PrescanOperation<'a> {
        Call(&'a legalized_operations::LegalizedScalarCall),
        Instruction(&'a Kind),
    }

    let source = slab.header();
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
        blocks.binary_search_by_key(&id, |block| block.id).ok()
    };
    let mut cfg_has_cycle = false;
    if let Some(entry_idx) = find_block(source.entry_block) {
        visited[entry_idx] = true;
        stack.push(entry_idx);
        while let Some(block_idx) = stack.pop() {
            let mut visit_target = |target: semantic_vocabulary::BlockId| {
                if let Some(target_idx) = find_block(target) {
                    if !visited[target_idx] {
                        visited[target_idx] = true;
                        stack.push(target_idx);
                    } else if target_idx <= block_idx {
                        cfg_has_cycle = true;
                    }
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

    direct_callees.clear();
    let mut has_indirect_call = false;
    let mut has_x86_probe = false;
    let mut has_wide_candidate = false;
    let mut may_emit_encoded_scalar = false;

    let mut catalog_noncanonical = false;
    let mut native_fn_opt = None;
    let geometry_storage;
    let mut geometry_opt = None;
    if (check_encoded_scalar || check_x86_probe_or_wide) && source.structural.is_some() {
        let (declarations, inputs) = source.native_layout_inputs();
        if let Some(geos) = geometries
            && let Some(geometry) = geos.get(declarations, inputs)
        {
            geometry_storage = geometry;
            let geometry = &geometry_storage;
            geometry_opt = Some(geometry);
            if check_encoded_scalar {
                native_fn_opt = Some(NativeFunction::new(slab, geometry));
            }
        } else {
            if check_encoded_scalar {
                may_emit_encoded_scalar = true;
            }
            if check_x86_probe_or_wide {
                has_wide_candidate = true;
            }
        }
        if check_encoded_scalar {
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
    }
    if check_x86_probe_or_wide
        && !has_wide_candidate
        && let Some(signature) = source.structural.as_ref()
    {
        // Only structural homes or parameters of `>= 32` bytes can emit 256/512-bit
        // vector copies, zero-fills, or `halves::Copies` 64-byte ZMM promotions.
        // Keep the wide pass enabled until every shape is known to be narrow.
        let type_is_narrow = |ty: semantic_vocabulary::StructuralTypeId| {
            geometry_opt
                .is_some_and(|geometry| geometry.shape(ty).is_ok_and(|shape| shape.byte_size < 32))
        };
        if signature
            .parameters
            .iter()
            .any(|parameter| parameter.target.shape.byte_size >= 32)
            || signature
                .result
                .as_ref()
                .is_some_and(|result| !type_is_narrow(result.structural_type))
            || source.blocks.iter().any(|block| {
                block
                    .structural_parameters
                    .iter()
                    .any(|param| !type_is_narrow(param.structural_type))
            })
        {
            has_wide_candidate = true;
        } else {
            use semantic_vocabulary::StructuralPlaceKind;
            has_wide_candidate = signature
                .structural_places
                .iter()
                .any(|place| match place.kind {
                    StructuralPlaceKind::OperationResult {
                        structural_type, ..
                    }
                    | StructuralPlaceKind::ByteSequenceLiteral {
                        structural_type, ..
                    }
                    | StructuralPlaceKind::TrivialAffineLocal {
                        structural_type, ..
                    } => !type_is_narrow(structural_type),
                    StructuralPlaceKind::ProviderAttachment { attachment, .. } => {
                        !type_is_narrow(attachment)
                    }
                    StructuralPlaceKind::Parameter { .. }
                    | StructuralPlaceKind::BlockParameter { .. }
                    | StructuralPlaceKind::Result => false,
                });
        }
    }

    let mut record_call = |target: &AbstractCallTarget, non_tail: bool| match target {
        AbstractCallTarget::Machine(machine) => {
            if let Ok(callee_idx) = ordered_machines.binary_search(machine) {
                direct_callees.push((callee_idx, non_tail));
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
        // This is a scheduling hint only. Selection proves tail-call
        // legality against actual views, uses and effect settlements.
        let returns_directly = |result: Option<legalized_operations::LegalizedValueDefinition>| {
            use legalized_operations::LegalizedScalarReturnValue as Return;
            if !tail_calls {
                return false;
            }
            let LegalizedScalarTerminator::Return(returned) = &block.terminator else {
                return false;
            };
            match (&returned.value, result) {
                (Return::Unit, None) => true,
                (Return::Value { value, .. }, Some(definition)) => *value == definition.value,
                (Return::Unit, Some(_))
                | (Return::Value { .. }, None)
                | (
                    Return::SharedDescriptor { .. }
                    | Return::StructuralParameter { .. }
                    | Return::Structural { .. },
                    _,
                ) => false,
            }
        };
        let rows = slab.block_ops(block_idx);
        let row_count = rows.len();
        let mut block_scalar_stores = 0usize;
        for (index, row) in rows.iter().enumerate() {
            let last = index + 1 == row_count;
            let operation = if let Some(call) = slab.call(row) {
                PrescanOperation::Call(call)
            } else if let Some(kind) = slab.structural(row) {
                PrescanOperation::Instruction(kind)
            } else {
                continue;
            };
            let result = slab.op_meta[row.cold_meta_idx as usize].definition_site;
            let kind = match operation {
                PrescanOperation::Instruction(kind) => kind,
                PrescanOperation::Call(call) => {
                    record_call(&call.target, !last || !returns_directly(result));
                    continue;
                }
            };
            if check_x86_probe_or_wide
                && !has_wide_candidate
                && scalar_graph::wide_x86_feature(kind).is_some()
            {
                has_wide_candidate = true;
            }
            match kind {
                Kind::Call(call) => record_call(&call.target, !last || !returns_directly(result)),
                Kind::InstallStaticInterrupt { calls, .. } => {
                    for call in calls.iter() {
                        record_call(&call.target, true);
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
                        has_x86_probe = true;
                    }
                }
                Kind::PackedIntegerUnary { .. }
                | Kind::PackedIntegerBinary { .. }
                | Kind::PackedIntegerTernary { .. }
                | Kind::PackedFloatUnary { .. }
                | Kind::PackedFloatBinary { .. }
                | Kind::PackedFloatTernary { .. }
                | Kind::EstablishByteSequenceConcatenation { .. }
                | Kind::ByteSequenceStore { .. }
                | Kind::StructuralByteSequenceFieldStore { .. }
                | Kind::StructuralByteViewFieldStore { .. } => {
                    if check_x86_probe_or_wide {
                        has_wide_candidate = true;
                    }
                }
                Kind::ByteSequenceWrite { .. }
                | Kind::ElementViewWrite { .. }
                | Kind::StructuralByteSequenceFieldByteStore { .. } => {
                    if check_x86_probe_or_wide && allow_auto_vectorize {
                        block_scalar_stores += 1;
                        if cfg_has_cycle || block_scalar_stores >= 4 {
                            has_wide_candidate = true;
                        }
                    }
                }
                Kind::ByteSequenceRead { .. } | Kind::ElementViewRead { .. } => {
                    if check_x86_probe_or_wide && allow_auto_vectorize && cfg_has_cycle {
                        has_wide_candidate = true;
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
                    if check_x86_probe_or_wide && allow_auto_vectorize {
                        block_scalar_stores += 1;
                        if cfg_has_cycle || block_scalar_stores >= 4 {
                            has_wide_candidate = true;
                        }
                    }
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
                    if check_x86_probe_or_wide && allow_auto_vectorize {
                        block_scalar_stores += 1;
                        if cfg_has_cycle || block_scalar_stores >= 4 {
                            has_wide_candidate = true;
                        }
                    }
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
                | Kind::ByteSequencePredicate { .. }
                | Kind::ByteSequenceEqual { .. }
                | Kind::EstablishElementView { .. }
                | Kind::ElementViewSubslice { .. }
                | Kind::Constant(_)
                | Kind::WideIntegerConstant { .. }
                | Kind::BooleanNot { .. }
                | Kind::IntegerWiden { .. }
                | Kind::ScalarRepresentationView { .. }
                | Kind::ScalarSelect { .. }
                | Kind::ScalarClassify { .. }
                | Kind::ScalarDeclassify { .. }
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
            record_call(&call.target, true);
        }
        for (_, cleanup_call) in block.terminator.cleanup_calls() {
            record_call(&cleanup_call.target, true);
        }
    }
    if direct_callees.len() > 1 {
        direct_callees.sort_unstable();
        direct_callees.dedup_by(|later, earlier| {
            if later.0 != earlier.0 {
                return false;
            }
            earlier.1 |= later.1;
            true
        });
    }
    Ok((
        direct_callees.len(),
        has_indirect_call,
        has_x86_probe,
        has_wide_candidate,
        may_emit_encoded_scalar,
    ))
}

#[cfg(test)]
mod pass0_prescan_tests {
    use super::*;
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use legalized_operations::{
        LegalizedCallUnitParameter, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind as Kind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use semantic_vocabulary::{
        BlockId, EdgeId, MachineId, OperationId, PlaceId, StructuralPlaceKind, StructuralTypeId,
    };
    use terminal_psi::{
        RegisterAccessEvent, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralPlaceDeclaration,
    };

    fn make_structural_function(
        place_byte_size: u32,
        instructions: Vec<LegalizedScalarInstruction>,
    ) -> crate::test_support::fixtures::FunctionFixture {
        let place = PlaceId::new(1).unwrap();
        let ty_id = StructuralTypeId::new(1).unwrap();
        let shape = ValueShape {
            class: calling_conventions::ValueClass::BorrowedReference,
            byte_size: place_byte_size,
            alignment: 8,
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(target::NativeTarget::linux_x64()),
            &CallSignature {
                parameters: vec![shape],
                result: None,
            },
        )
        .unwrap();
        let entry_block = BlockId::new(1).unwrap();
        crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan: call_plan.clone(),
            parameters: Vec::new(),
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: Vec::new().into(),
                parameters: std::sync::Arc::from([LegalizedCallUnitParameter {
                    semantic: StructuralParameterDeclaration {
                        place,
                        position: 0,
                        structural_type: ty_id,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: StructuralAccess::SharedBorrow,
                        qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                    },
                    target: target_vocabulary::TargetStructuralParameter {
                        place,
                        structural_type: ty_id,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: StructuralAccess::SharedBorrow,
                        projected_qualifications: Vec::new().into(),
                        shape,
                        placement: call_plan.parameters[0].clone(),
                    },
                }]),
                structural_places: std::sync::Arc::from([StructuralPlaceDeclaration {
                    id: place,
                    kind: StructuralPlaceKind::Parameter { position: 0 },
                }]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            entry_block,
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: entry_block,
                parameters: Vec::new(),
                structural_parameters: std::sync::Arc::from([]),
                instructions,
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    value: LegalizedScalarReturnValue::Unit,
                    edge: EdgeId::new(1).unwrap(),
                    work: std::sync::Arc::from([]),
                    effect: EffectLink {
                        input: 0,
                        output: 0,
                    },
                    ownership: std::sync::Arc::from([]),
                }),
            }],
        }
    }

    #[test]
    fn slab_selection_is_deterministic_across_workers() {
        use legalized_operations::{LegalizedScalarSuccessor, LegalizedValueDefinition};
        use operation_evidence::provenance::ValueDefinitionSite;
        use semantic_vocabulary::{
            ClosedIntegerType, ClosedScalarType, IntegerSign, IntegerValue, ValueId,
            WorkScheduleIdentity,
        };
        use target_lowering::test_support::{psi, standalone_budget};
        let target = target::NativeTarget::linux_x64();
        let entry = MachineId::new(1).unwrap();
        let roots = target_vocabulary::NativeExecutionRoots {
            psi: psi(),
            optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
            entry,
            selection: OptimizationSelections::default().identity(),
            budget_per_pass: standalone_budget(),
        };
        let execution = target_vocabulary::NativeExecutionFacts::seal(
            roots,
            Arc::new(
                terminal_semantics::callable_values::ReachableCallableInvocations {
                    roots: vec![entry],
                    reached_machines: vec![entry],
                    inputs: vec![],
                    invocations: vec![],
                },
            ),
            vec![],
        )
        .unwrap();
        let mut function = make_structural_function(8, vec![]);
        function.call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: vec![],
                result: Some(ValueShape::integer(8, 8)),
            },
        )
        .unwrap();
        function.structural = None;
        let mut exit = function.blocks[0].clone();
        let scalar_type =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let LegalizedScalarTerminator::Return(returned) = &mut exit.terminator else {
            panic!("expected return block")
        };
        returned.value = LegalizedScalarReturnValue::Value {
            value: ValueId::new(2).unwrap(),
            scalar_type,
        };
        exit.id = BlockId::new(2).unwrap();
        let effect = EffectLink {
            input: 0,
            output: 0,
        };
        let row = |number: u64, kind| LegalizedScalarInstruction {
            operation: OperationId::new(number).unwrap(),
            kind,
            result: (number < 3).then(|| LegalizedValueDefinition {
                value: ValueId::new(number).unwrap(),
                scalar_type,
                definition_site: ValueDefinitionSite::Node {
                    block: function.entry_block,
                    node: (number - 1) as u32,
                },
            }),
            work: Arc::from([]),
            ownership: Arc::from([]),
            effect,
        };
        function.blocks[0].instructions = vec![
            row(1, Kind::Constant(IntegerValue::Unsigned(42))),
            row(
                2,
                Kind::BitwiseNot {
                    operand: ValueId::new(1).unwrap(),
                },
            ),
        ];
        function.blocks[0].terminator = LegalizedScalarTerminator::Jump {
            successor: LegalizedScalarSuccessor {
                edge: EdgeId::new(2).unwrap(),
                target: exit.id,
                bindings: vec![],
                structural_bindings: vec![],
                work: Arc::from([]),
                cleanup_calls: Arc::from([]),
            },
            effect,
            ownership: Arc::from([]),
        };
        exit.instructions.push(row(
            3,
            Kind::AtomicFence {
                ordering: terminal_psi::FenceOrdering::ReceivePublish,
            },
        ));
        function.blocks.push(exit);
        let slab = crate::test_support::fixture_slab(function);
        let plan = LegalizedOperationPlan {
            psi: roots.psi,
            optimization_unit: roots.optimization_unit,
            work_schedule: roots.work_schedule,
            target,
            entry,
            execution: Some(execution),
            profile: None,
            scalar_slabs: vec![slab],
            invariant_scalar_parameters: Default::default(),
            installation_operations: vec![],
            function_abis: Arc::from([]),
            place_facts: Default::default(),
            inlined_origins: Default::default(),
            publication: Default::default(),
            borrowed_storage_layouts: Default::default(),
            proved_value_ranges: Default::default(),
        };
        let prepared = PreparedExecutionPlan::seal_with_slabs(
            plan,
            optimization_core::OptimizationValidatorIdentity::from_canonical_bytes(
                b"slab selection",
            ),
        )
        .unwrap();
        let slab = &prepared.scalar_slabs()[0];
        let installations = crate::input::BoundInstallations::empty(roots.psi);
        let input = BoundExecutionPlan::bind(prepared.plan(), &installations).unwrap();
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let constraints = environment.selected_keys_ref();
        let catalog = environment.constraints();
        let keys = CallKeyIndex::new(&environment);
        let context = SelectionContext {
            constraints,
            environment: &environment,
            call_key_index: &keys,
            backings: &ForeignScalarBackings(&[]),
            input: &input,
            wide_features: None,
            normalize_entry_integers: false,
            defer_contracts: ContractDeferral::default(),
            target_facts: scalar_graph::TargetSelectionFacts {
                materialize_class: scalar_graph::row(catalog, constraints.materialize_i64)
                    .unwrap()
                    .operands[0]
                    .class,
                immediate_capabilities: scalar_graph::integer_arithmetic::ImmediateCapabilities {
                    architecture: target.architecture,
                    add_i64_immediate: true,
                    subtract_i64_immediate: true,
                    compare_i64_immediate: true,
                },
                float_reg_keys: None,
            },
        };
        let layouts = NativeGeometries::new(
            std::iter::once(slab.header().native_layout_inputs()),
            target,
        )
        .unwrap();
        let select =
            |body: &LegalizedSlab, scratch: &mut CleanupScratch, instructions: &mut Vec<_>| {
                let (types, inputs) = body.header().native_layout_inputs();
                scalar_graph::build_from_slab(
                    0,
                    body,
                    &layouts.get(types, inputs).unwrap(),
                    context,
                    scratch,
                    instructions,
                )
                .unwrap()
                .function
            };
        let mut other = slab.clone();
        other.header_mut().machine = MachineId::new(2).unwrap();
        other.ops[0].payload_or_imm = 17;
        assert!(other.checked_header().is_some());
        let expected = select(slab, &mut CleanupScratch::new(), &mut Vec::new());
        let alternate = select(&other, &mut CleanupScratch::new(), &mut Vec::new());
        assert_ne!(expected, alternate);
        for workers in [1, 4, 16] {
            std::thread::scope(|scope| {
                for _ in 0..workers {
                    scope.spawn(|| {
                        let mut scratch = CleanupScratch::new();
                        let mut instructions = Vec::new();
                        for (body, reference) in
                            [(slab, &expected), (&other, &alternate), (slab, &expected)]
                        {
                            assert_eq!(&select(body, &mut scratch, &mut instructions), reference);
                        }
                    });
                }
            });
        }

        let session = || {
            let mut input = prepared.plan().clone();
            let call_plan = slab.header().call_plan.clone();
            input.function_abis = Arc::from([target_vocabulary::LegalizedFunctionAbi {
                machine: entry,
                ordinary_entry: None,
                assembly_return: None,
                assembly_register_versions: Arc::from([]),
                assembly_hardware_entry: None,
                assembly_verbatim: false,
                entry_scalar_codecs: Arc::from([]),
                scalar_parameters: Arc::from([]),
                structural_parameters: Arc::from([]),
                mixed_structural_scalar: None,
                call_plan: call_plan.clone(),
                scalar: Some(target_vocabulary::ScalarFunctionAbi {
                    parameters: Vec::new(),
                    result: Some(target_vocabulary::ScalarAbiValue {
                        value: ValueId::new(2).unwrap(),
                        scalar_type: scalar_type.as_checking(),
                        placement: call_plan.result.clone().unwrap(),
                    }),
                    call_plan,
                }),
            }]);
            input.publication = target_vocabulary::NativePublicationFacts::seal(
                vec![target_vocabulary::NativeFunctionPublication {
                    machine: entry,
                    operation_count: 3,
                    sites: Vec::new(),
                    byte_literals: Vec::new(),
                    call_targets: Vec::new(),
                }],
                Default::default(),
            )
            .unwrap();
            let plan =
                PreparedExecutionPlan::seal_with_slabs(input, prepared.receipt().validator())
                    .unwrap();
            PreparedSelectionSession::prepare::<crate::test_support::SingleRange>(
                crate::test_support::FixtureInput(
                    plan,
                    crate::input::BoundInstallations::empty(roots.psi),
                ),
            )
            .unwrap()
        };
        let wave = |mut session: PreparedSelectionSession<()>, cached| {
            let source = session.take_wave_sources().take(0);
            assert_eq!(matches!(source, WaveFunctionSource::Selected(_)), cached);
            let mut scratch = session.new_worker_scratch().unwrap();
            session
                .select_wave_function(0, source, &mut scratch, &mut Default::default())
                .unwrap()
                .function
        };
        let direct = wave(session(), false);
        let observed = session();
        observed
            .select_sparse_observer_indices::<crate::test_support::SingleRange, _, _, ()>(
                &[0],
                false,
                || Ok(()),
                |(), _, _, _| Ok(()),
            )
            .unwrap();
        assert_eq!(wave(observed, true), direct);

        let mut seeded = session();
        let prescan = seeded
            .prescan_sparse_pass0::<crate::test_support::SingleRange>(true, true)
            .unwrap();
        seeded
            .run_sparse_prepass::<crate::test_support::SingleRange, _, _, ()>(
                &[0],
                &prescan,
                true,
                || Ok(()),
                |(), _, mut function, _, _, _| {
                    // Observer mutations must stay private to the observer.
                    function.entry_block = selected_instructions::SelectedBlockId(99);
                    Ok(function.entry_block)
                },
            )
            .unwrap();
        assert_eq!(wave(seeded, true), direct);

        let mut bad_block = slab.clone();
        bad_block.block_ranges[0].end = u32::MAX;
        let mut bad_operand = slab.clone();
        bad_operand.ops[1].args_start = u32::MAX;
        for bad in [bad_block, bad_operand, LegalizedSlab::default()] {
            assert!(bad.checked_header().is_none());
            // A missing header must fail before the session sorts the roster.
            let mut malformed = prepared.plan().clone();
            malformed.scalar_slabs[0] = bad;
            malformed.scalar_slabs.push(slab.clone());
            let malformed =
                PreparedExecutionPlan::seal_with_slabs(malformed, prepared.receipt().validator())
                    .unwrap();
            let result = PreparedSelectionSession::prepare::<crate::test_support::SingleRange>(
                crate::test_support::FixtureInput(
                    malformed,
                    crate::input::BoundInstallations::empty(roots.psi),
                ),
            );
            assert!(
                matches!(result, Err(OptimizedSelectionPipelineError::Selection(error)) if error == scalar_graph::invalid_slab(0))
            );
        }
    }

    #[test]
    fn prescan_splits_x86_probe_from_wide_structural_candidates() {
        let small_fn = make_structural_function(16, Vec::new());
        let wide_fn = make_structural_function(64, Vec::new());
        let probe_inst = LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            result: None,
            kind: Kind::RegisterAccess {
                service: None,
                event: RegisterAccessEvent::CpuFeatureProbe(target::CpuFeature::X86_64(
                    target::X86TargetFeature::Avx512f,
                )),
            },
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            work: std::sync::Arc::from([]),
            ownership: std::sync::Arc::from([]),
        };
        let probe_fn = make_structural_function(16, vec![probe_inst]);
        let ordered = [MachineId::new(1).unwrap()];
        let run = |source: &crate::test_support::fixtures::FunctionFixture| {
            let catalogs = vec![
                source
                    .structural
                    .as_ref()
                    .map(|c| c.structural_types.clone()),
            ];
            let geos =
                NativeGeometries::new(catalog_inputs(&catalogs), target::NativeTarget::linux_x64())
                    .unwrap();
            let mut visited = Vec::new();
            let mut stack = Vec::new();
            let slab = crate::test_support::fixture_slab(source.clone());
            prescan_one_legalized_function(
                &slab,
                true,
                true,
                &ordered,
                false,
                true,
                Some(&geos),
                &catalogs,
                &[],
                &mut visited,
                &mut stack,
                &mut Vec::new(),
            )
            .unwrap()
        };

        let (_, _, small_probe, small_wide, _) = run(&small_fn);
        assert!(!small_probe, "small structural function has no x86 probe");
        assert!(
            !small_wide,
            "16-byte structural place must not trigger wide candidate storm"
        );

        let (_, _, wide_probe, wide_candidate, _) = run(&wide_fn);
        assert!(!wide_probe, "64-byte structural function has no x86 probe");
        assert!(
            wide_candidate,
            "64-byte structural place must remain a wide candidate for AVX-512 Phase-2/AVX deployment"
        );

        let (_, _, has_probe, _, _) = run(&probe_fn);
        assert!(
            has_probe,
            "CpuFeatureProbe(X86_64(Avx512f)) must set has_x86_probe for Phase-1 seeding"
        );
    }
}
