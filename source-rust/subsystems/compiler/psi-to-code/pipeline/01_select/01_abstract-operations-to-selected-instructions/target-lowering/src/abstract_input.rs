// Admits a verified Stage 02 abstract program into `PsiOptimizationUnit`,
// checks obligation evidence seals, and issues the unoptimized program record
// consumed by `lower_native_body`.

mod error {
    use semantic_vocabulary::{MachineId, ObligationId, OperationId};
    use terminal_codec::CodecError;
    #[derive(Debug)]
    pub enum AbstractInputError {
        Unit(optimization_unit::OptimizationUnitBuildError),
        MissingReconstructedObligation {
            machine: MachineId,
            operation: OperationId,
            obligation: ObligationId,
        },
        MissingAcceptedObligation {
            machine: MachineId,
            operation: OperationId,
            obligation: ObligationId,
        },
        PropositionCodec(CodecError),
        FactIndex(optimization_unit::AcceptedObligationFactIndexError),
        MissingNativeSeed,
        MissingStructuralCatalogMachine(MachineId),
        /// Input came from Psi accepted only for sandboxed interpretation;
        /// optimization and native lowering require producer trust.
        ProducerTrustRequired,
        /// An evidence seal disagrees with the check at this site: its fields
        /// changed, the site is missing, or the module's goal differs.
        EvidenceSealMismatch {
            machine: MachineId,
            site: terminal_psi::ExecutionSite,
            obligation: ObligationId,
        },
        /// An evidence seal names no accepted check in the unit.
        UnattachedEvidenceSeal {
            machine: MachineId,
            obligation: ObligationId,
        },
        Publication(optimization_unit::UnoptimizedAbstractProgramError),
    }

    impl std::fmt::Display for AbstractInputError {
        fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            write!(
                formatter,
                "cannot admit the abstract program for target lowering: {self:?}"
            )
        }
    }

    impl std::error::Error for AbstractInputError {}

    impl From<optimization_unit::OptimizationUnitBuildError> for AbstractInputError {
        fn from(error: optimization_unit::OptimizationUnitBuildError) -> Self {
            Self::Unit(error)
        }
    }

    impl From<CodecError> for AbstractInputError {
        fn from(error: CodecError) -> Self {
            Self::PropositionCodec(error)
        }
    }

    impl From<optimization_unit::AcceptedObligationFactIndexError> for AbstractInputError {
        fn from(error: optimization_unit::AcceptedObligationFactIndexError) -> Self {
            Self::FactIndex(error)
        }
    }
}

pub use error::AbstractInputError;

use operation_evidence::value_ranges::SealedIndexOrder;
use optimization_unit::{AcceptedObligationFact, PsiOptimizationUnit};
use verified_optimization_input::VerifiedPsiOptimizationInput;

type ObligationCoordinate = (
    optimization_unit::AcceptedObligationOwner,
    semantic_vocabulary::ObligationId,
);

#[derive(Default)]
struct ObligationCoordinateSet {
    entries: arena::InlineProbeTable<ObligationCoordinate>,
}

impl ObligationCoordinateSet {
    fn insert(&mut self, coordinate: ObligationCoordinate) -> bool {
        self.entries.insert_unique(
            mix_obligation_coordinate(coordinate),
            |&existing| existing == coordinate,
            coordinate,
        )
    }
}

#[inline]
fn mix_obligation_coordinate((owner, obligation): ObligationCoordinate) -> u64 {
    let (owner_tag, owner_raw) = match owner {
        optimization_unit::AcceptedObligationOwner::Operation(id) => (1u64, id.get()),
        optimization_unit::AcceptedObligationOwner::Edge(id) => (2u64, id.get()),
        optimization_unit::AcceptedObligationOwner::Terminator(id) => (3u64, id.get()),
    };
    let mut state = owner_raw.wrapping_mul(0x9e3779b97f4a7c15)
        ^ obligation.get().wrapping_mul(0xbf58476d1ce4e5b9)
        ^ owner_tag;
    state ^= state >> 30;
    state = state.wrapping_mul(0xbf58476d1ce4e5b9);
    state ^= state >> 27;
    state = state.wrapping_mul(0x94d049bb133111eb);
    state ^ (state >> 31)
}

pub(crate) struct AdmittedBody {
    pub plan: abstract_operations::AbstractOperationPlan,
    unit: PsiOptimizationUnit,
    lowering_facts: verified_optimization_input::AdmittedLoweringFacts,
}

// Validate producer trust and all obligation seals before preparing target layouts.
pub(crate) fn admit_abstract_body<Workers: optimization_core::function_ranges::FunctionRanges>(
    mut input: VerifiedPsiOptimizationInput,
    target: target::NativeTarget,
) -> Result<AdmittedBody, AbstractInputError> {
    input
        .context()
        .authorization()
        .authorized()
        .map_err(|_| AbstractInputError::ProducerTrustRequired)?;
    let (unit, index_orders) = build_unit::<Workers>(&mut input, target)?;
    let (mut plan, lowering_facts) = input.into_plan_and_lowering_facts();
    plan.proved_value_ranges
        .set_sealed_index_orders(index_orders);
    Ok(AdmittedBody {
        plan,
        unit,
        lowering_facts,
    })
}

pub(crate) fn finish_abstract_body<Workers: optimization_core::function_ranges::FunctionRanges>(
    admitted: AdmittedBody,
    target: target::NativeTarget,
    selections: &optimization_core::OptimizationSelections,
    budget_per_pass: optimization_core::OptimizationWorkBudget,
    retain_original: bool,
    inlining_layouts: Option<&calling_conventions::terminal_layout::StructuralLayouts<'_>>,
) -> Result<
    (
        optimization_unit::OptimizedAbstractProgram,
        verified_optimization_input::AdmittedLoweringFacts,
        Vec<semantic_vocabulary::MachineId>,
    ),
    AbstractInputError,
> {
    let AdmittedBody {
        mut plan,
        mut unit,
        mut lowering_facts,
    } = admitted;
    let take_blocks = !retain_original && inlining_layouts.is_some();
    if take_blocks {
        optimization_unit::take_plan_blocks_for_inlining::<Workers>(&mut plan, &mut unit);
    } else if retain_original {
        optimization_unit::restore_plan_blocks(&mut plan, &unit);
    }
    let modified_machines = match inlining_layouts {
        Some(layouts) => crate::abstract_inlining::inline_acyclic_calls::<Workers>(
            &mut plan,
            &mut unit,
            &mut lowering_facts,
            target,
            selections,
            layouts,
        ),
        None => Vec::new(),
    };
    let source = if take_blocks {
        optimization_unit::OptimizationPlanSource::Taking(&mut plan)
    } else {
        optimization_unit::OptimizationPlanSource::Borrowed(&plan)
    };
    unit.finish_abstract_inlining::<Workers>(source, &modified_machines)?;
    if retain_original {
        retain_obligation_origins(&mut plan, &unit, lowering_facts.module())?;
    }
    if !selections.contains(optimization_core::Optimization::SelectedPackedVectorPromotion) {
        plan.structural_types = plan
            .structural_types
            .with_disable_x86_64_internal_vector128(true);
        unit.structural_types = unit
            .structural_types
            .with_disable_x86_64_internal_vector128(true);
    }
    let program = optimization_unit::OptimizedAbstractProgram::unoptimized(
        std::sync::Arc::new(plan),
        unit,
        selections.clone(),
        budget_per_pass,
    )
    .map_err(AbstractInputError::Publication)?;
    Ok((program, lowering_facts, modified_machines))
}

/// Preserve site identities for independent validators. This is provenance,
/// never a source of machine-entry assumptions or permission to move a check.
fn retain_obligation_origins(
    plan: &mut abstract_operations::AbstractOperationPlan,
    unit: &PsiOptimizationUnit,
    module: &terminal_psi::TerminalModule,
) -> Result<(), AbstractInputError> {
    use operation_evidence::fact_transport::{
        ObligationOrigin, RetainedObligation, SealedSiteFact, SealedSiteOwner,
    };
    use semantic_vocabulary::fact_transport::{FactFamily, FactSubjectIdentity, FactValidityScope};

    let mut sites = Vec::new();
    let mut origins = Vec::new();
    let mut indexed_machine = None;
    let mut operation_blocks = Vec::new();
    for fact in &unit.accepted_obligation_facts {
        // A reconstructed check without a matching proof bundle isn't a seal.
        if fact.proof_bundle_fingerprint == [0; 32] {
            origins.push(RetainedObligation {
                machine: fact.machine,
                obligation: fact.obligation,
                origin: ObligationOrigin::Reconstructed {
                    owner: fact.owner.sealed_site_owner(),
                    accepted_fact: fact.identity.bytes(),
                },
            });
            continue;
        }
        let owner = fact.owner.sealed_site_owner();
        let (subject, validity_scope) = match owner {
            SealedSiteOwner::Operation(operation) => {
                // The accepted facts are ordered by machine. Keep one compact
                // operation-to-block index for the current machine only.
                if indexed_machine != Some(fact.machine) {
                    operation_blocks.clear();
                    let machine = module.machine(fact.machine).ok_or(
                        AbstractInputError::MissingStructuralCatalogMachine(fact.machine),
                    )?;
                    for block in &machine.blocks {
                        operation_blocks.extend(
                            block
                                .operations
                                .iter()
                                .map(|operation| (operation.id, block.id)),
                        );
                    }
                    if operation_blocks.len() > 1 && !operation_blocks.is_sorted() {
                        operation_blocks.sort_unstable();
                    }
                    indexed_machine = Some(fact.machine);
                }
                let index = operation_blocks
                    .binary_search_by_key(&operation, |row| row.0)
                    .map_err(|_| AbstractInputError::MissingReconstructedObligation {
                        machine: fact.machine,
                        operation,
                        obligation: fact.obligation,
                    })?;
                (
                    FactSubjectIdentity::OperationSite {
                        block_id: operation_blocks[index].1.get(),
                        operation_id: operation.get(),
                    },
                    FactValidityScope::PostOperation(operation.get()),
                )
            }
            SealedSiteOwner::Edge(edge) => (
                FactSubjectIdentity::EdgeSite(edge.get()),
                FactValidityScope::BranchEdge(edge.get()),
            ),
            SealedSiteOwner::Terminator(block) => (
                FactSubjectIdentity::TerminatorSite(block.get()),
                FactValidityScope::BlockDominated(block.get()),
            ),
        };
        sites.push(SealedSiteFact {
            machine: fact.machine,
            owner,
            obligation: fact.obligation,
            accepted_fact: fact.identity.bytes(),
            fact_family: FactFamily::OperationSafetyObligation,
            subject,
            validity_scope,
        });
    }
    // Calls and guarantees keep their original clause and invocation. These
    // source obligations need no fabricated instruction or operation seal.
    for function in unit.functions.iter() {
        let machine = module.machine(function.machine).ok_or(
            AbstractInputError::MissingStructuralCatalogMachine(function.machine),
        )?;
        for (clause, guarantee) in machine.contract.ensures.iter().enumerate() {
            origins.push(RetainedObligation {
                machine: machine.id,
                obligation: guarantee.obligation,
                origin: ObligationOrigin::Guarantee {
                    contract: machine.contract.id,
                    clause,
                },
            });
        }
        let mut retain_call = |site, obligations: &[semantic_vocabulary::ObligationId]| {
            origins.extend(obligations.iter().enumerate().map(|(clause, &obligation)| {
                RetainedObligation {
                    machine: machine.id,
                    obligation,
                    origin: ObligationOrigin::CallRequirement { site, clause },
                }
            }));
        };
        for call in machine.module_invocations() {
            retain_call(call.site, call.inputs.requirement_obligations);
        }
        for call in machine.boundary_invocations() {
            retain_call(call.site, call.requirement_obligations);
        }
        for call in machine.callable_invocations() {
            retain_call(call.site, call.inputs.requirement_obligations);
        }
    }

    // Callees fully inlined at Stage 00 and pruned from `unit.functions` can
    // still contribute surviving inlined call sites (e.g. a tail call later
    // converted to a loop jump) and inlined obligations. Retain their matching
    // call requirements and guarantees in lockstep with `collect_module_obligations`.
    let mut lowered_machines: Vec<semantic_vocabulary::MachineId> = unit
        .functions
        .iter()
        .map(|function| function.machine)
        .collect();
    lowered_machines.sort_unstable();
    lowered_machines.dedup();

    let mut inlined_operations: Vec<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )> = Vec::new();
    let mut inlined_edges: Vec<(semantic_vocabulary::MachineId, semantic_vocabulary::EdgeId)> =
        Vec::new();
    let mut inlined_obligations: Vec<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::ObligationId,
    )> = Vec::new();
    let mut inlined_machines: Vec<semantic_vocabulary::MachineId> = Vec::new();
    for function in plan.functions.iter() {
        if lowered_machines.binary_search(&function.machine).is_err() {
            continue;
        }
        for row in function.inlined_origins.operations() {
            if lowered_machines.binary_search(&row.origin_machine).is_err() {
                inlined_operations.push((row.origin_machine, row.origin_operation));
                inlined_machines.push(row.origin_machine);
            }
        }
        for row in function.inlined_origins.edges() {
            if lowered_machines.binary_search(&row.origin_machine).is_err() {
                inlined_edges.push((row.origin_machine, row.origin_edge));
                inlined_machines.push(row.origin_machine);
            }
        }
        for row in function.inlined_origins.obligations() {
            if lowered_machines.binary_search(&row.origin_machine).is_err() {
                inlined_obligations.push((row.origin_machine, row.origin_obligation));
                inlined_machines.push(row.origin_machine);
            }
        }
    }
    inlined_operations.sort_unstable();
    inlined_operations.dedup();
    inlined_edges.sort_unstable();
    inlined_edges.dedup();
    inlined_obligations.sort_unstable();
    inlined_obligations.dedup();
    inlined_machines.sort_unstable();
    inlined_machines.dedup();

    for machine_id in inlined_machines {
        let machine = module.machine(machine_id).ok_or(
            AbstractInputError::MissingStructuralCatalogMachine(machine_id),
        )?;
        for (clause, guarantee) in machine.contract.ensures.iter().enumerate() {
            if inlined_obligations
                .binary_search(&(machine.id, guarantee.obligation))
                .is_ok()
            {
                origins.push(RetainedObligation {
                    machine: machine.id,
                    obligation: guarantee.obligation,
                    origin: ObligationOrigin::Guarantee {
                        contract: machine.contract.id,
                        clause,
                    },
                });
            }
        }
        let site_inlined = |site: semantic_vocabulary::InvocationSite| match site {
            semantic_vocabulary::InvocationSite::Operation(op_id) => inlined_operations
                .binary_search(&(machine.id, op_id))
                .is_ok(),
            semantic_vocabulary::InvocationSite::InvokeNoNormal(edge_id)
            | semantic_vocabulary::InvocationSite::ExternalCompletion(edge_id)
            | semantic_vocabulary::InvocationSite::Cleanup { edge: edge_id, .. } => {
                inlined_edges.binary_search(&(machine.id, edge_id)).is_ok()
            }
        };
        let mut retain_inlined_call = |site, obligations: &[semantic_vocabulary::ObligationId]| {
            let inlined = site_inlined(site);
            for (clause, &obligation) in obligations.iter().enumerate() {
                if inlined
                    || inlined_obligations
                        .binary_search(&(machine.id, obligation))
                        .is_ok()
                {
                    origins.push(RetainedObligation {
                        machine: machine.id,
                        obligation,
                        origin: ObligationOrigin::CallRequirement { site, clause },
                    });
                }
            }
        };
        for call in machine.module_invocations() {
            retain_inlined_call(call.site, call.inputs.requirement_obligations);
        }
        for call in machine.boundary_invocations() {
            retain_inlined_call(call.site, call.requirement_obligations);
        }
        for call in machine.callable_invocations() {
            retain_inlined_call(call.site, call.inputs.requirement_obligations);
        }
    }

    if !sites.is_empty() || !origins.is_empty() {
        let table = plan
            .proved_value_ranges
            .fact_transport()
            .cloned()
            .unwrap_or_default();
        plan.proved_value_ranges
            .set_fact_transport(Some(std::sync::Arc::new(
                table
                    .with_sealed_site_facts(sites)
                    .with_obligation_origins(origins),
            )));
    }
    Ok(())
}

fn build_unit<Workers: optimization_core::function_ranges::FunctionRanges>(
    input: &mut VerifiedPsiOptimizationInput,
    target: target::NativeTarget,
) -> Result<(PsiOptimizationUnit, Vec<SealedIndexOrder>), AbstractInputError> {
    let seed = input
        .take_native_seed()
        .ok_or(AbstractInputError::MissingNativeSeed)?;
    let context = input.context();
    let seals = input.evidence_seals();
    let machine_scope = input.evidence_machine_scope();
    let module = context.module();
    let mut validator = match context.authorization().artifact().encoded_evidence() {
        Some(encoded) if std::ptr::eq(seals, encoded.evidence().seals.as_slice()) => {
            encoded.validator(module)
        }
        _ => terminal_codec::EvidenceSealValidator::new(module, seals),
    };
    validator.precheck_intact();
    let CheckedObligations {
        facts,
        index_orders,
    } = source_checked_obligation_facts::<Workers>(
        &seed,
        module,
        seals,
        machine_scope,
        target,
        validator,
    )?;
    if std::env::var_os("OMEGA_PROOF_MEASUREMENTS").is_some() {
        let scoped_seal_count = match machine_scope {
            Some(scope) => seals
                .iter()
                .filter(|seal| scope.binary_search(&seal.machine).is_ok())
                .count(),
            None => seals.len(),
        };
        eprint!(
            "{}",
            product_obligation_census(context.module(), &facts, scoped_seal_count)
        );
    }
    let unit = seed.attach_obligations_before_refresh(facts)?;
    Ok((unit, index_orders))
}

/// Prints a per-operation census of accepted checks and how many carry proof
/// evidence (a nonzero fingerprint), for `check_on_lowered_form.md`. Reads
/// only already-built data without changing verdicts or outputs. Call
/// `requires` stay on calls and are tallied separately as `carried`.
fn product_obligation_census(
    module: &terminal_psi::TerminalModule,
    facts: &[AcceptedObligationFact],
    seals: usize,
) -> String {
    use semantic_vocabulary::{MachineId, OperationId};
    let mut owners: Vec<((MachineId, OperationId), &'static str)> = Vec::new();
    let mut carried_requires = 0usize;
    let mut source_checked_requires = 0usize;
    for machine in &module.machines {
        source_checked_requires += machine.contract.source_checked_requires.len();
        for block in &machine.blocks {
            carried_requires += block
                .boundary_invocations()
                .map(|call| call.requirement_obligations.len())
                .sum::<usize>();
            for operation in &block.operations {
                owners.push((
                    (machine.id, operation.id),
                    terminal_semantics::OperationSemanticTag::for_operation(&operation.kind).name(),
                ));
                carried_requires += operation
                    .kind
                    .module_invocation()
                    .map_or(0, |call| call.requirement_obligations.len());
            }
        }
    }
    if owners.len() > 1 && !owners.is_sorted() {
        owners.sort_unstable();
    }
    // Measurement output only; never feeds a compiler decision.
    let mut kinds: Vec<(&'static str, [usize; 3])> = Vec::new();
    for fact in facts {
        let kind = match fact.owner {
            optimization_unit::AcceptedObligationOwner::Operation(operation) => owners
                .binary_search_by_key(&(fact.machine, operation), |(key, _)| *key)
                .map_or("unknown_operation", |found| owners[found].1),
            optimization_unit::AcceptedObligationOwner::Edge(_) => "EdgeRuntimeIndex",
            optimization_unit::AcceptedObligationOwner::Terminator(_) => "TerminatorRuntimeIndex",
        };
        let row = match kinds.binary_search_by_key(&kind, |(existing, _)| *existing) {
            Ok(entry_index) => &mut kinds[entry_index].1,
            Err(insert_at) => {
                kinds.insert(insert_at, (kind, [0; 3]));
                &mut kinds[insert_at].1
            }
        };
        row[0] += 1;
        row[1] += usize::from(fact.proof_bundle_fingerprint != [0; 32]);
        row[2] += usize::from(!fact.proposition.is_empty());
    }
    let mut census = String::new();
    for (kind, [accepted, evidence, goal]) in kinds {
        census.push_str(&format!(
            "product_obligation_census kind={kind} accepted={accepted} \
             with_evidence={evidence} reconstructed_goal={goal}\n"
        ));
    }
    census.push_str(&format!(
        "product_obligation_census kind=CallRequires carried={carried_requires} \
         accepted=0 with_evidence=0 callee_source_checked_requires={source_checked_requires}\n"
    ));
    // Whole-module summary of accepted checks with evidence seals (only
    // lowered-form modules carry seals; others report zero).
    let sealed = facts
        .iter()
        .filter(|fact| fact.proof_bundle_fingerprint != [0; 32])
        .count();
    census.push_str(&format!(
        "product_obligation_census total accepted={} with_evidence={sealed} seals={seals}\n",
        facts.len()
    ));
    census
}

#[derive(Default)]
struct CheckedObligations {
    facts: Vec<AcceptedObligationFact>,
    index_orders: Vec<SealedIndexOrder>,
}

fn source_checked_obligation_facts<
    'unit,
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    unit: &'unit PsiOptimizationUnit,
    module: &terminal_psi::TerminalModule,
    seals: &[terminal_codec::ObligationEvidenceSeal],
    machine_scope: Option<&[semantic_vocabulary::MachineId]>,
    target: target::NativeTarget,
    validator: terminal_codec::EvidenceSealValidator<'_, '_>,
) -> Result<CheckedObligations, AbstractInputError> {
    use std::sync::atomic::{AtomicBool, Ordering};

    let attached: Vec<AtomicBool> = (0..seals.len()).map(|_| AtomicBool::new(false)).collect();
    let structural_type_index =
        terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(&unit.structural_types);

    type Site = (
        semantic_vocabulary::OperationId,
        semantic_vocabulary::ObligationId,
    );
    type IndexedNode<'a> = (Site, &'a abstract_operations::AbstractOperation);
    type Scratch<'a> = (
        Vec<IndexedNode<'a>>,
        Vec<IndexedNode<'a>>,
        Vec<Site>,
        ObligationCoordinateSet,
        Option<legalized_operations::native_geometry::NativeGeometry<'a>>,
    );
    let process_function = |function: &'unit optimization_unit::PsiOptimizationFunction,
                            output: &mut CheckedObligations,
                            scratch: &mut Scratch<'unit>|
     -> Result<(), AbstractInputError> {
        let (whole_reps, receiving_nodes, window_sites, coordinates, native_geometry) = scratch;
        whole_reps.clear();
        receiving_nodes.clear();
        window_sites.clear();
        coordinates.entries.clear_preserving_slots();
        for block in &function.blocks {
            for operation in block.operations() {
                match operation {
                    abstract_operations::AbstractOperation::EstablishReference {
                        psi_operation,
                        source,
                        result,
                        storage:
                            Some(terminal_psi::ReferenceStorageView {
                                window_end: Some((_, obligation)),
                                ..
                            }),
                    } => {
                        let missing = || AbstractInputError::MissingReconstructedObligation {
                            machine: function.machine,
                            operation: *psi_operation,
                            obligation: *obligation,
                        };
                        let machine = module.machine(function.machine).ok_or_else(missing)?;
                        let root = machine
                            .structural_place_type(source.place)
                            .ok_or_else(missing)?;
                        if machine.operation(*psi_operation).is_none() {
                            return Err(missing());
                        }
                        if native_geometry.is_none() {
                            *native_geometry = Some(legalized_operations::native_geometry::NativeGeometry::with_storage_inputs(
                                unit.structural_types.as_slice(), unit.structural_types.storage_inputs(), target,
                            ).map_err(|_| missing())?);
                        }
                        let physical = native_geometry.as_ref().ok_or_else(missing)?;
                        let target_window = physical
                            .byte_window_recast(root, &source.path, result.structural_type)
                            .ok_or_else(missing)?;
                        // Native code uses the captured start directly. At least one
                        // layout proved for these bytes must cover this target.
                        let layouts = terminal_semantics::reference_byte_window_layouts(
                            module,
                            root,
                            &source.path,
                            result.structural_type,
                        )
                        .map_err(|_| missing())?;
                        if !layouts.iter().any(|proved| target_window.covers(proved)) {
                            return Err(missing());
                        }
                        window_sites.push((*psi_operation, *obligation));
                    }
                    abstract_operations::AbstractOperation::EstablishElementView {
                        psi_operation,
                        region:
                            terminal_psi::ElementViewRegion::WholeRepresentation {
                                obligation: count_obligation,
                                ..
                            },
                        ..
                    } => {
                        whole_reps.push(((*psi_operation, *count_obligation), operation));
                    }
                    abstract_operations::AbstractOperation::WriteOnlyPrimitiveStore {
                        psi_operation,
                        range_obligation: Some(obligation),
                        ..
                    }
                    | abstract_operations::AbstractOperation::EstablishPrimitiveLocal {
                        psi_operation,
                        range_obligation: Some(obligation),
                        ..
                    }
                    | abstract_operations::AbstractOperation::AtomicEvent {
                        psi_operation,
                        resident_obligation: Some(obligation),
                        ..
                    } => {
                        receiving_nodes.push(((*psi_operation, *obligation), operation));
                    }
                    abstract_operations::AbstractOperation::EstablishActivationClaim { .. }
                    | abstract_operations::AbstractOperation::ReleaseActivationClaim { .. }
                    | abstract_operations::AbstractOperation::SplitActivationClaim { .. }
                    | abstract_operations::AbstractOperation::MergeActivationClaim { .. }
                    | abstract_operations::AbstractOperation::EstablishNativeCodeLayout { .. }
                    | abstract_operations::AbstractOperation::MachineAddress { .. }
                    | abstract_operations::AbstractOperation::ActivateTaskRegister { .. }
                    | abstract_operations::AbstractOperation::ReloadSegmentDescriptors { .. }
                    | abstract_operations::AbstractOperation::ReadSegmentSelector { .. }
                    | abstract_operations::AbstractOperation::ReadTaskRegister { .. }
                    | abstract_operations::AbstractOperation::GlobalDescriptorTable { .. }
                    | abstract_operations::AbstractOperation::FxState { .. }
                    | abstract_operations::AbstractOperation::ObserveStorageLocation { .. }
                    | abstract_operations::AbstractOperation::EstablishScalarArray { .. }
                    | abstract_operations::AbstractOperation::EstablishStructuralArray { .. }
                    | abstract_operations::AbstractOperation::EstablishPrimitiveLocal { .. }
                    | abstract_operations::AbstractOperation::PrimitiveLocalStore { .. }
                    | abstract_operations::AbstractOperation::PrimitiveScalarRead { .. }
                    | abstract_operations::AbstractOperation::StructuralCaseMembership { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceSubslice { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceRead { .. }
                    | abstract_operations::AbstractOperation::ByteSequencePredicate { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceEqual { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceWrite { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceStore { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldStore { .. }
                    | abstract_operations::AbstractOperation::StructuralByteViewFieldStore { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldRead { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldLength { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceLength { .. }
                    | abstract_operations::AbstractOperation::EstablishElementView { .. }
                    | abstract_operations::AbstractOperation::ElementViewLength { .. }
                    | abstract_operations::AbstractOperation::ElementViewRead { .. }
                    | abstract_operations::AbstractOperation::ElementViewWrite { .. }
                    | abstract_operations::AbstractOperation::ElementViewSubslice { .. }
                    | abstract_operations::AbstractOperation::ElementViewFixedArray { .. }
                    | abstract_operations::AbstractOperation::WriteOnlyPrimitiveStore { .. }
                    | abstract_operations::AbstractOperation::StructuralScalarFieldStore { .. }
                    | abstract_operations::AbstractOperation::MoveStructuralField { .. }
                    | abstract_operations::AbstractOperation::MoveStructuralValue { .. }
                    | abstract_operations::AbstractOperation::DecomposeStructuralValue { .. }
                    | abstract_operations::AbstractOperation::TransformContent { .. }
                    | abstract_operations::AbstractOperation::PackedIntegerUnary { .. }
                    | abstract_operations::AbstractOperation::PackedIntegerBinary { .. }
                    | abstract_operations::AbstractOperation::PackedFloatUnary { .. }
                    | abstract_operations::AbstractOperation::PackedFloatBinary { .. }
                    | abstract_operations::AbstractOperation::PackedIntegerTernary { .. }
                    | abstract_operations::AbstractOperation::PackedFloatTernary { .. }
                    | abstract_operations::AbstractOperation::StructuralLeafCopy { .. }
                    | abstract_operations::AbstractOperation::StoreStructuralField { .. }
                    | abstract_operations::AbstractOperation::AtomicEvent { .. }
                    | abstract_operations::AbstractOperation::EstablishCase { .. }
                    | abstract_operations::AbstractOperation::EstablishByteSequenceConcatenation { .. }
                    | abstract_operations::AbstractOperation::EstablishByteSequenceLiteral { .. }
                    | abstract_operations::AbstractOperation::EstablishTrivialAffineLocal { .. }
                    | abstract_operations::AbstractOperation::EstablishZeroedStructural { .. }
                    | abstract_operations::AbstractOperation::EstablishStructuralLocal { .. }
                    | abstract_operations::AbstractOperation::EstablishRecord { .. }
                    | abstract_operations::AbstractOperation::CallStructural { .. }
                    | abstract_operations::AbstractOperation::SelectMachine { .. }
                    | abstract_operations::AbstractOperation::BoundaryCall { .. }
                    | abstract_operations::AbstractOperation::PortWrite { .. }
                    | abstract_operations::AbstractOperation::RegisterAccess { .. }
                    | abstract_operations::AbstractOperation::IntegerConstant { .. }
                    | abstract_operations::AbstractOperation::WideIntegerConstant { .. }
                    | abstract_operations::AbstractOperation::IeeeFloatConstant { .. }
                    | abstract_operations::AbstractOperation::FloatResultPolicy { .. }
                    | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | abstract_operations::AbstractOperation::IeeeFloatCompare { .. }
                    | abstract_operations::AbstractOperation::BooleanConstant { .. }
                    | abstract_operations::AbstractOperation::StructuralScalarFieldRead { .. }
                    | abstract_operations::AbstractOperation::BooleanNot { .. }
                    | abstract_operations::AbstractOperation::BooleanEqual { .. }
                    | abstract_operations::AbstractOperation::IntegerEqual { .. }
                    | abstract_operations::AbstractOperation::IntegerLessThan { .. }
                    | abstract_operations::AbstractOperation::IntegerLessOrEqual { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseNot { .. }
                    | abstract_operations::AbstractOperation::IntegerBitOp { .. }
                    | abstract_operations::AbstractOperation::IntegerWiden { .. }
                    | abstract_operations::AbstractOperation::IntegerExactCast { .. }
                    | abstract_operations::AbstractOperation::ScalarRepresentationView { .. }
                    | abstract_operations::AbstractOperation::ScalarSelect { .. }
                    | abstract_operations::AbstractOperation::ScalarClassify { .. }
                    | abstract_operations::AbstractOperation::ScalarDeclassify { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseAnd { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseOr { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseXor { .. }
                    | abstract_operations::AbstractOperation::IntegerShift { .. }
                    | abstract_operations::AbstractOperation::IntegerArithmetic { .. }
                    | abstract_operations::AbstractOperation::TrappingInteger { .. }
                    | abstract_operations::AbstractOperation::Jump { .. }
                    | abstract_operations::AbstractOperation::Conditional { .. }
                    | abstract_operations::AbstractOperation::StructuralCase { .. }
                    | abstract_operations::AbstractOperation::Return { .. }
                    | abstract_operations::AbstractOperation::ReturnUnit { .. }
                    | abstract_operations::AbstractOperation::ReturnStructural { .. }
                    | abstract_operations::AbstractOperation::EstablishAccessReference { .. }
                    | abstract_operations::AbstractOperation::BorrowAt { .. }
                    | abstract_operations::AbstractOperation::UpgradeMutability { .. }
                    | abstract_operations::AbstractOperation::EstablishReference { .. }
                    | abstract_operations::AbstractOperation::ReleaseReference { .. }
                    | abstract_operations::AbstractOperation::EliminateEmpty { .. }
                    | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
                    | abstract_operations::AbstractOperation::ExternalCompletion { .. }
                    | abstract_operations::AbstractOperation::Crash { .. }
                    | abstract_operations::AbstractOperation::PrivilegeExit { .. } => {}
                }
            }
        }
        if window_sites.len() > 1 && !window_sites.is_sorted() {
            window_sites.sort_unstable();
        }
        if whole_reps.len() > 1 && !whole_reps.is_sorted_by_key(|(key, _)| *key) {
            whole_reps.sort_unstable_by_key(|(key, _)| *key);
        }
        if receiving_nodes.len() > 1 && !receiving_nodes.is_sorted_by_key(|(key, _)| *key) {
            receiving_nodes.sort_unstable_by_key(|(key, _)| *key);
        }

        let CheckedObligations {
            facts,
            index_orders,
        } = output;
        for fact in &function.facts {
            let optimization_unit::OptimizationFact::OperationObligationReference {
                obligation,
                support,
            } = fact
            else {
                continue;
            };
            let owner = optimization_unit::AcceptedObligationOwner::Operation(*support);
            if coordinates.insert((owner, *obligation)) {
                let key = (*support, *obligation);
                let is_window_site = window_sites.binary_search(&key).is_ok();
                let (fingerprint, seal_position) = sealed_fingerprint(
                    &validator,
                    &attached,
                    function.machine,
                    terminal_psi::ExecutionSite::Operation(*support),
                    *obligation,
                )?;
                if is_window_site && fingerprint == [0; 32] {
                    return Err(AbstractInputError::MissingAcceptedObligation {
                        machine: function.machine,
                        operation: *support,
                        obligation: *obligation,
                    });
                }
                let proposition = if is_window_site {
                    let Some(position) = seal_position else {
                        return Err(AbstractInputError::MissingAcceptedObligation {
                            machine: function.machine,
                            operation: *support,
                            obligation: *obligation,
                        });
                    };
                    terminal_codec::canonical_proposition_order_key(&seals[position].goal()?)?
                } else if let Ok(whole_representation_position) =
                    whole_reps.binary_search_by_key(&key, |(candidate, _)| *candidate)
                {
                    if let Some(position) = seal_position {
                        // EvidenceSealValidator already checked this seal's goal against
                        // `whole_representation_region_goal` on the authoritative module.
                        terminal_codec::canonical_proposition_order_key(&seals[position].goal()?)?
                    } else if let abstract_operations::AbstractOperation::EstablishElementView {
                        source,
                        element,
                        region:
                            region @ terminal_psi::ElementViewRegion::WholeRepresentation {
                                source_length,
                                ..
                            },
                        ..
                    } = whole_reps[whole_representation_position].1
                    {
                        let missing = || AbstractInputError::MissingReconstructedObligation {
                            machine: function.machine,
                            operation: *support,
                            obligation: *obligation,
                        };
                        let root = optimization_unit::field_evidence(function, source.place)
                            .and_then(|row| row.root_type)
                            .ok_or_else(missing)?;
                        let collection = terminal_semantics::runtime_structural_path_tip(
                            &structural_type_index,
                            root,
                            &source.path,
                        )
                        .ok_or_else(missing)?;
                        let Some(
                            terminal_semantics::ElementViewRegionGeometry::WholeRepresentation {
                                source: source_layout,
                                target: target_layout,
                                ..
                            },
                        ) = terminal_semantics::element_view_shape_region_geometry(
                            &structural_type_index,
                            &collection.shape,
                            *element,
                            *region,
                            source.access,
                        )
                        else {
                            return Err(missing());
                        };
                        let factor = source_layout
                            .size
                            .checked_div(target_layout.size)
                            .ok_or_else(missing)?;
                        let goal = terminal_semantics::whole_representation_count_goal(
                            *source_length,
                            factor,
                        )
                        .ok_or_else(missing)?;
                        terminal_codec::canonical_proposition_order_key(&goal)?
                    } else {
                        Vec::new()
                    }
                } else {
                    Vec::new()
                };
                let fact = AcceptedObligationFact::new(
                    unit.psi,
                    fingerprint,
                    function.machine,
                    owner,
                    *obligation,
                    proposition,
                );
                let start = receiving_nodes.partition_point(|(candidate, _)| *candidate < key);
                let receiving = receiving_nodes[start..]
                    .iter()
                    .take_while(|(candidate, _)| *candidate == key)
                    .find_map(|(_, operation)| {
                        let (value, restriction) = match operation {
                            abstract_operations::AbstractOperation::WriteOnlyPrimitiveStore {
                                destination,
                                path,
                                value,
                                ..
                            } => (
                                value.value,
                                {
                                    let (whole, projected) = match destination {
                                        abstract_operations::StructuralScalarStoreDestination::Parameter(parameter)
                                        | abstract_operations::StructuralScalarStoreDestination::OwnedBlockParameter { parameter, .. } => (&parameter.qualifications, &parameter.projected_qualifications),
                                        abstract_operations::StructuralScalarStoreDestination::OwnedResult { result, .. } => (&result.qualifications, &result.projected_qualifications),
                                    };
                                    terminal_semantics::primitive_store_restriction(
                                        &structural_type_index,
                                        unit.structural_domains.iter(),
                                        destination.structural_type(),
                                        whole,
                                        projected,
                                        destination.additional_input_qualifications(),
                                        path,
                                    )??
                                },
                            ),
                            abstract_operations::AbstractOperation::EstablishPrimitiveLocal {
                                result,
                                value,
                                ..
                            } => (
                                value.value,
                                terminal_semantics::primitive_projection_restriction(
                                    &structural_type_index,
                                    result.structural_type,
                                    &[],
                                )?
                                .clone(),
                            ),
                            abstract_operations::AbstractOperation::AtomicEvent { event, .. } => {
                                let location = event.location()?;
                                let root =
                                    optimization_unit::field_evidence(function, location.root)?
                                        .root_type?;
                                let cell = terminal_semantics::atomic_cell_type(
                                    &structural_type_index,
                                    root,
                                    &location.path,
                                )?;
                                let value = event.replacement().or(match event {
                                    abstract_operations::AbstractAtomicEvent::ReadModifyWrite {
                                        operand,
                                        ..
                                    } => Some(*operand),
                                    abstract_operations::AbstractAtomicEvent::Load { .. } | abstract_operations::AbstractAtomicEvent::Store { .. } | abstract_operations::AbstractAtomicEvent::Swap { .. } | abstract_operations::AbstractAtomicEvent::CompareExchange { .. } | abstract_operations::AbstractAtomicEvent::CompareExchangeOnce { .. } | abstract_operations::AbstractAtomicEvent::Fence { .. } => None,
                                })?;
                                (value, terminal_psi::StructuralFieldType::from(cell))
                            }
                            abstract_operations::AbstractOperation::EstablishActivationClaim { .. }
                            | abstract_operations::AbstractOperation::ReleaseActivationClaim { .. }
                            | abstract_operations::AbstractOperation::SplitActivationClaim { .. }
                            | abstract_operations::AbstractOperation::MergeActivationClaim { .. }
                            | abstract_operations::AbstractOperation::EstablishNativeCodeLayout { .. }
                            | abstract_operations::AbstractOperation::MachineAddress { .. }
                            | abstract_operations::AbstractOperation::ActivateTaskRegister { .. }
                            | abstract_operations::AbstractOperation::ReloadSegmentDescriptors { .. }
                            | abstract_operations::AbstractOperation::ReadSegmentSelector { .. }
                            | abstract_operations::AbstractOperation::ReadTaskRegister { .. }
                            | abstract_operations::AbstractOperation::GlobalDescriptorTable { .. }
                            | abstract_operations::AbstractOperation::FxState { .. }
                            | abstract_operations::AbstractOperation::ObserveStorageLocation { .. }
                            | abstract_operations::AbstractOperation::EstablishScalarArray { .. }
                            | abstract_operations::AbstractOperation::EstablishStructuralArray { .. }
                            | abstract_operations::AbstractOperation::PrimitiveLocalStore { .. }
                            | abstract_operations::AbstractOperation::PrimitiveScalarRead { .. }
                            | abstract_operations::AbstractOperation::StructuralCaseMembership { .. }
                            | abstract_operations::AbstractOperation::ByteSequenceSubslice { .. }
                            | abstract_operations::AbstractOperation::ByteSequenceRead { .. }
                            | abstract_operations::AbstractOperation::ByteSequencePredicate { .. }
                            | abstract_operations::AbstractOperation::ByteSequenceEqual { .. }
                            | abstract_operations::AbstractOperation::ByteSequenceWrite { .. }
                            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                            | abstract_operations::AbstractOperation::ByteSequenceStore { .. }
                            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldStore { .. }
                            | abstract_operations::AbstractOperation::StructuralByteViewFieldStore { .. }
                            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldRead { .. }
                            | abstract_operations::AbstractOperation::StructuralByteSequenceFieldLength { .. }
                            | abstract_operations::AbstractOperation::ByteSequenceLength { .. }
                            | abstract_operations::AbstractOperation::EstablishElementView { .. }
                            | abstract_operations::AbstractOperation::ElementViewLength { .. }
                            | abstract_operations::AbstractOperation::ElementViewRead { .. }
                            | abstract_operations::AbstractOperation::ElementViewWrite { .. }
                            | abstract_operations::AbstractOperation::ElementViewSubslice { .. }
                            | abstract_operations::AbstractOperation::ElementViewFixedArray { .. }
                            | abstract_operations::AbstractOperation::StructuralScalarFieldStore { .. }
                            | abstract_operations::AbstractOperation::MoveStructuralField { .. }
                            | abstract_operations::AbstractOperation::MoveStructuralValue { .. }
                            | abstract_operations::AbstractOperation::DecomposeStructuralValue { .. }
                            | abstract_operations::AbstractOperation::TransformContent { .. }
                            | abstract_operations::AbstractOperation::PackedIntegerUnary { .. }
                            | abstract_operations::AbstractOperation::PackedIntegerBinary { .. }
                            | abstract_operations::AbstractOperation::PackedFloatUnary { .. }
                            | abstract_operations::AbstractOperation::PackedFloatBinary { .. }
                            | abstract_operations::AbstractOperation::PackedIntegerTernary { .. }
                            | abstract_operations::AbstractOperation::PackedFloatTernary { .. }
                            | abstract_operations::AbstractOperation::StructuralLeafCopy { .. }
                            | abstract_operations::AbstractOperation::StoreStructuralField { .. }
                            | abstract_operations::AbstractOperation::EstablishCase { .. }
                            | abstract_operations::AbstractOperation::EstablishByteSequenceConcatenation { .. }
                            | abstract_operations::AbstractOperation::EstablishByteSequenceLiteral { .. }
                            | abstract_operations::AbstractOperation::EstablishTrivialAffineLocal { .. }
                            | abstract_operations::AbstractOperation::EstablishZeroedStructural { .. }
                            | abstract_operations::AbstractOperation::EstablishStructuralLocal { .. }
                            | abstract_operations::AbstractOperation::EstablishRecord { .. }
                            | abstract_operations::AbstractOperation::CallStructural { .. }
                            | abstract_operations::AbstractOperation::SelectMachine { .. }
                            | abstract_operations::AbstractOperation::BoundaryCall { .. }
                            | abstract_operations::AbstractOperation::PortWrite { .. }
                            | abstract_operations::AbstractOperation::RegisterAccess { .. }
                            | abstract_operations::AbstractOperation::IntegerConstant { .. }
                            | abstract_operations::AbstractOperation::WideIntegerConstant { .. }
                            | abstract_operations::AbstractOperation::IeeeFloatConstant { .. }
                            | abstract_operations::AbstractOperation::FloatResultPolicy { .. }
                            | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | abstract_operations::AbstractOperation::IeeeFloatCompare { .. }
                            | abstract_operations::AbstractOperation::BooleanConstant { .. }
                            | abstract_operations::AbstractOperation::StructuralScalarFieldRead { .. }
                            | abstract_operations::AbstractOperation::BooleanNot { .. }
                            | abstract_operations::AbstractOperation::BooleanEqual { .. }
                            | abstract_operations::AbstractOperation::IntegerEqual { .. }
                            | abstract_operations::AbstractOperation::IntegerLessThan { .. }
                            | abstract_operations::AbstractOperation::IntegerLessOrEqual { .. }
                            | abstract_operations::AbstractOperation::IntegerBitwiseNot { .. }
                            | abstract_operations::AbstractOperation::IntegerBitOp { .. }
                            | abstract_operations::AbstractOperation::IntegerWiden { .. }
                            | abstract_operations::AbstractOperation::IntegerExactCast { .. }
                            | abstract_operations::AbstractOperation::ScalarRepresentationView { .. }
                    | abstract_operations::AbstractOperation::ScalarSelect { .. }
                    | abstract_operations::AbstractOperation::ScalarClassify { .. }
                    | abstract_operations::AbstractOperation::ScalarDeclassify { .. }
                            | abstract_operations::AbstractOperation::IntegerBitwiseAnd { .. }
                            | abstract_operations::AbstractOperation::IntegerBitwiseOr { .. }
                            | abstract_operations::AbstractOperation::IntegerBitwiseXor { .. }
                            | abstract_operations::AbstractOperation::IntegerShift { .. }
                            | abstract_operations::AbstractOperation::IntegerArithmetic { .. }
                            | abstract_operations::AbstractOperation::TrappingInteger { .. }
                            | abstract_operations::AbstractOperation::Jump { .. }
                            | abstract_operations::AbstractOperation::Conditional { .. }
                            | abstract_operations::AbstractOperation::StructuralCase { .. }
                            | abstract_operations::AbstractOperation::Return { .. }
                            | abstract_operations::AbstractOperation::ReturnUnit { .. }
                            | abstract_operations::AbstractOperation::ReturnStructural { .. }
                            | abstract_operations::AbstractOperation::EstablishAccessReference { .. }
                            | abstract_operations::AbstractOperation::BorrowAt { .. }
                            | abstract_operations::AbstractOperation::UpgradeMutability { .. }
                            | abstract_operations::AbstractOperation::EstablishReference { .. }
                            | abstract_operations::AbstractOperation::ReleaseReference { .. }
                            | abstract_operations::AbstractOperation::EliminateEmpty { .. }
                            | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
                            | abstract_operations::AbstractOperation::ExternalCompletion { .. }
                            | abstract_operations::AbstractOperation::Crash { .. }
                            | abstract_operations::AbstractOperation::PrivilegeExit { .. } => return None,
                        };
                        Some(optimization_unit::SourceCheckedScalarReceiving {
                            value,
                            restriction,
                        })
                    });
                let fact = match receiving {
                    Some(receiving) => fact.with_scalar_receiving(receiving),
                    None => fact,
                };
                if let Some(position) = seal_position
                    && fingerprint != [0; 32]
                    && let Some(order) = sealed_index_order(&seals[position], &fact)
                {
                    index_orders.push(order);
                }
                facts.push(fact);
            }
        }
        // Terminators prove storage bounds at the block before choosing an
        // edge, so seals name the block. Discriminator reads belong to the
        // block; edge arguments belong to each edge (sharing the block's seal).
        // Cleanup lists are not terminator storage uses and carry no seal.
        for block in &function.blocks {
            for node in block.nodes() {
                let checked_block = match node.operation {
                    abstract_operations::AbstractOperation::StructuralCase {
                        psi_block, ..
                    } => *psi_block,
                    abstract_operations::AbstractOperation::EstablishActivationClaim { .. }
                    | abstract_operations::AbstractOperation::ReleaseActivationClaim { .. }
                    | abstract_operations::AbstractOperation::SplitActivationClaim { .. }
                    | abstract_operations::AbstractOperation::MergeActivationClaim { .. }
                    | abstract_operations::AbstractOperation::EstablishNativeCodeLayout { .. }
                    | abstract_operations::AbstractOperation::MachineAddress { .. }
                    | abstract_operations::AbstractOperation::ActivateTaskRegister { .. }
                    | abstract_operations::AbstractOperation::ReloadSegmentDescriptors { .. }
                    | abstract_operations::AbstractOperation::ReadSegmentSelector { .. }
                    | abstract_operations::AbstractOperation::ReadTaskRegister { .. }
                    | abstract_operations::AbstractOperation::GlobalDescriptorTable { .. }
                    | abstract_operations::AbstractOperation::FxState { .. }
                    | abstract_operations::AbstractOperation::ObserveStorageLocation { .. }
                    | abstract_operations::AbstractOperation::EstablishScalarArray { .. }
                    | abstract_operations::AbstractOperation::EstablishStructuralArray { .. }
                    | abstract_operations::AbstractOperation::EstablishPrimitiveLocal { .. }
                    | abstract_operations::AbstractOperation::PrimitiveLocalStore { .. }
                    | abstract_operations::AbstractOperation::PrimitiveScalarRead { .. }
                    | abstract_operations::AbstractOperation::StructuralCaseMembership { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceSubslice { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceRead { .. }
                    | abstract_operations::AbstractOperation::ByteSequencePredicate { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceEqual { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceWrite { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceStore { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldStore { .. }
                    | abstract_operations::AbstractOperation::StructuralByteViewFieldStore { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldRead { .. }
                    | abstract_operations::AbstractOperation::StructuralByteSequenceFieldLength { .. }
                    | abstract_operations::AbstractOperation::ByteSequenceLength { .. }
                    | abstract_operations::AbstractOperation::EstablishElementView { .. }
                    | abstract_operations::AbstractOperation::ElementViewLength { .. }
                    | abstract_operations::AbstractOperation::ElementViewRead { .. }
                    | abstract_operations::AbstractOperation::ElementViewWrite { .. }
                    | abstract_operations::AbstractOperation::ElementViewSubslice { .. }
                    | abstract_operations::AbstractOperation::ElementViewFixedArray { .. }
                    | abstract_operations::AbstractOperation::WriteOnlyPrimitiveStore { .. }
                    | abstract_operations::AbstractOperation::StructuralScalarFieldStore { .. }
                    | abstract_operations::AbstractOperation::MoveStructuralField { .. }
                    | abstract_operations::AbstractOperation::MoveStructuralValue { .. }
                    | abstract_operations::AbstractOperation::DecomposeStructuralValue { .. }
                    | abstract_operations::AbstractOperation::TransformContent { .. }
                    | abstract_operations::AbstractOperation::PackedIntegerUnary { .. }
                    | abstract_operations::AbstractOperation::PackedIntegerBinary { .. }
                    | abstract_operations::AbstractOperation::PackedFloatUnary { .. }
                    | abstract_operations::AbstractOperation::PackedFloatBinary { .. }
                    | abstract_operations::AbstractOperation::PackedIntegerTernary { .. }
                    | abstract_operations::AbstractOperation::PackedFloatTernary { .. }
                    | abstract_operations::AbstractOperation::StructuralLeafCopy { .. }
                    | abstract_operations::AbstractOperation::StoreStructuralField { .. }
                    | abstract_operations::AbstractOperation::AtomicEvent { .. }
                    | abstract_operations::AbstractOperation::EstablishCase { .. }
                    | abstract_operations::AbstractOperation::EstablishByteSequenceConcatenation { .. }
                    | abstract_operations::AbstractOperation::EstablishByteSequenceLiteral { .. }
                    | abstract_operations::AbstractOperation::EstablishTrivialAffineLocal { .. }
                    | abstract_operations::AbstractOperation::EstablishZeroedStructural { .. }
                    | abstract_operations::AbstractOperation::EstablishStructuralLocal { .. }
                    | abstract_operations::AbstractOperation::EstablishRecord { .. }
                    | abstract_operations::AbstractOperation::CallStructural { .. }
                    | abstract_operations::AbstractOperation::SelectMachine { .. }
                    | abstract_operations::AbstractOperation::BoundaryCall { .. }
                    | abstract_operations::AbstractOperation::PortWrite { .. }
                    | abstract_operations::AbstractOperation::RegisterAccess { .. }
                    | abstract_operations::AbstractOperation::IntegerConstant { .. }
                    | abstract_operations::AbstractOperation::WideIntegerConstant { .. }
                    | abstract_operations::AbstractOperation::IeeeFloatConstant { .. }
                    | abstract_operations::AbstractOperation::FloatResultPolicy { .. }
                    | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | abstract_operations::AbstractOperation::IeeeFloatCompare { .. }
                    | abstract_operations::AbstractOperation::BooleanConstant { .. }
                    | abstract_operations::AbstractOperation::StructuralScalarFieldRead { .. }
                    | abstract_operations::AbstractOperation::BooleanNot { .. }
                    | abstract_operations::AbstractOperation::BooleanEqual { .. }
                    | abstract_operations::AbstractOperation::IntegerEqual { .. }
                    | abstract_operations::AbstractOperation::IntegerLessThan { .. }
                    | abstract_operations::AbstractOperation::IntegerLessOrEqual { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseNot { .. }
                    | abstract_operations::AbstractOperation::IntegerBitOp { .. }
                    | abstract_operations::AbstractOperation::IntegerWiden { .. }
                    | abstract_operations::AbstractOperation::IntegerExactCast { .. }
                    | abstract_operations::AbstractOperation::ScalarRepresentationView { .. }
                    | abstract_operations::AbstractOperation::ScalarSelect { .. }
                    | abstract_operations::AbstractOperation::ScalarClassify { .. }
                    | abstract_operations::AbstractOperation::ScalarDeclassify { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseAnd { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseOr { .. }
                    | abstract_operations::AbstractOperation::IntegerBitwiseXor { .. }
                    | abstract_operations::AbstractOperation::IntegerShift { .. }
                    | abstract_operations::AbstractOperation::IntegerArithmetic { .. }
                    | abstract_operations::AbstractOperation::TrappingInteger { .. }
                    | abstract_operations::AbstractOperation::Jump { .. }
                    | abstract_operations::AbstractOperation::Conditional { .. }
                    | abstract_operations::AbstractOperation::Return { .. }
                    | abstract_operations::AbstractOperation::ReturnUnit { .. }
                    | abstract_operations::AbstractOperation::ReturnStructural { .. }
                    | abstract_operations::AbstractOperation::EstablishAccessReference { .. }
                    | abstract_operations::AbstractOperation::BorrowAt { .. }
                    | abstract_operations::AbstractOperation::UpgradeMutability { .. }
                    | abstract_operations::AbstractOperation::EstablishReference { .. }
                    | abstract_operations::AbstractOperation::ReleaseReference { .. }
                    | abstract_operations::AbstractOperation::EliminateEmpty { .. }
                    | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
                    | abstract_operations::AbstractOperation::ExternalCompletion { .. }
                    | abstract_operations::AbstractOperation::Crash { .. }
                    | abstract_operations::AbstractOperation::PrivilegeExit { .. } => block.id,
                };
                let site = terminal_psi::ExecutionSite::Block(checked_block);
                let shared = node.operation.terminator_read_path().map(|path| {
                    (
                        optimization_unit::AcceptedObligationOwner::Terminator(checked_block),
                        path,
                        true,
                    )
                });
                let bindings = node.successors.iter().flat_map(|edge| {
                    edge.structural_bindings.iter().map(move |binding| {
                        (
                            optimization_unit::AcceptedObligationOwner::Edge(edge.psi_edge),
                            binding.argument.path.as_slice(),
                            true,
                        )
                    })
                });
                let cleanup = node
                    .operation
                    .cleanup_rosters()
                    .flat_map(|(edge, actions)| {
                        actions.iter().map(move |action| {
                            (
                                optimization_unit::AcceptedObligationOwner::Edge(edge),
                                action.path(),
                                false,
                            )
                        })
                    });
                for (owner, path, sealed) in shared.into_iter().chain(bindings).chain(cleanup) {
                    for (_, obligation) in path
                        .iter()
                        .filter_map(terminal_psi::StructuralPathSegment::runtime_index)
                    {
                        if !coordinates.insert((owner, obligation)) {
                            continue;
                        }
                        let (fingerprint, _seal_position) = if sealed {
                            sealed_fingerprint(
                                &validator,
                                &attached,
                                function.machine,
                                site,
                                obligation,
                            )?
                        } else {
                            ([0; 32], None)
                        };
                        let fact = AcceptedObligationFact::new(
                            unit.psi,
                            fingerprint,
                            function.machine,
                            owner,
                            obligation,
                            Vec::new(),
                        );
                        facts.push(fact);
                    }
                }
            }
        }
        Ok(())
    };

    // Each range appends in source order. Join before checking unattached seals
    // so all marks are visible and the first refusal remains deterministic.
    let parts = optimization_core::function_ranges::ordered::<Workers, _, _>(
        crate::operation_ranges::<Workers>(unit).into_iter(),
        |range| {
            let mut output = CheckedObligations::default();
            let mut scratch = Scratch::default();
            for function in &unit.functions[range] {
                process_function(function, &mut output, &mut scratch)?;
            }
            Ok::<_, AbstractInputError>(output)
        },
    )
    .into_iter()
    .collect::<Result<Vec<_>, _>>()?;
    let mut index_orders =
        Vec::with_capacity(parts.iter().map(|part| part.index_orders.len()).sum());
    let mut facts = Vec::with_capacity(parts.iter().map(|part| part.facts.len()).sum());
    for mut part in parts {
        facts.append(&mut part.facts);
        index_orders.append(&mut part.index_orders);
    }
    if let Some(position) = attached.iter().enumerate().find_map(|(position, used)| {
        if used.load(Ordering::Relaxed) {
            return None;
        }
        let in_scope = machine_scope
            .iter()
            .all(|scope| scope.binary_search(&seals[position].machine).is_ok());
        in_scope.then_some(position)
    }) {
        let seal = &seals[position];
        return Err(AbstractInputError::UnattachedEvidenceSeal {
            machine: seal.machine,
            obligation: seal.obligation,
        });
    }
    Ok(CheckedObligations {
        facts,
        index_orders,
    })
}

/// Project only a checked strict bound between two distinct u64 SSA values.
/// No widening, arithmetic simplification or use of proof assumptions.
fn sealed_index_order(
    seal: &terminal_codec::ObligationEvidenceSeal,
    fact: &AcceptedObligationFact,
) -> Option<SealedIndexOrder> {
    use semantic_vocabulary::{IntegerSign, Proposition, ScalarTerm, ScalarType};

    let optimization_unit::AcceptedObligationOwner::Operation(operation) = fact.owner else {
        return None;
    };
    let Ok(goal) = seal.goal() else {
        return None;
    };
    let Proposition::LessThan(
        ScalarTerm::Value {
            id: index,
            scalar_type: ScalarType::Integer(index_type),
        },
        ScalarTerm::Value {
            id: length,
            scalar_type: ScalarType::Integer(length_type),
        },
    ) = &goal
    else {
        return None;
    };
    if index == length
        || index_type != length_type
        || index_type.sign() != IntegerSign::Unsigned
        || index_type.is_address()
        || index_type.bits() != Some(64)
        || fact.proof_bundle_fingerprint == [0; 32]
    {
        return None;
    }
    Some(SealedIndexOrder {
        machine: fact.machine,
        operation,
        obligation: fact.obligation,
        accepted_fact: fact.identity.bytes(),
        index: *index,
        length: *length,
    })
}

/// Returns the proof fingerprint and matched seal position for this site.
/// An absent seal supplies neither a fingerprint nor an order.
///
/// Validates three things before accepting a seal: the digest matches its
/// parts, the site exists and owns the check, and the reconstructed goal
/// matches the sealed goal. This stage does not re-run the proof kernel.
fn sealed_fingerprint(
    validator: &terminal_codec::EvidenceSealValidator<'_, '_>,
    attached: &[std::sync::atomic::AtomicBool],
    machine: semantic_vocabulary::MachineId,
    site: terminal_psi::ExecutionSite,
    obligation: semantic_vocabulary::ObligationId,
) -> Result<([u8; 32], Option<usize>), AbstractInputError> {
    let found = validator
        .fingerprint(machine, site, obligation)
        .map_err(|error| match error {
            terminal_codec::EvidenceSealValidationError::Codec(error) => {
                AbstractInputError::PropositionCodec(error)
            }
            terminal_codec::EvidenceSealValidationError::ModuleIdentityMismatch
            | terminal_codec::EvidenceSealValidationError::UnknownSelectedMachine(_)
            | terminal_codec::EvidenceSealValidationError::DuplicateSeal { .. }
            | terminal_codec::EvidenceSealValidationError::UnownedSeal { .. }
            | terminal_codec::EvidenceSealValidationError::SealMismatch { .. } => {
                AbstractInputError::EvidenceSealMismatch {
                    machine,
                    site,
                    obligation,
                }
            }
        })?;
    let Some((position, fingerprint)) = found else {
        return Ok(([0; 32], None));
    };
    attached[position].store(true, std::sync::atomic::Ordering::Relaxed);
    Ok((fingerprint, Some(position)))
}

#[test]
fn admission_projects_an_intact_index_goal_and_rejects_a_stale_seal() {
    use crate::test_support::{
        HOST, block_id, edge, entry, function_with_body, machine, op, parameter, plan,
        reference_type, ty, u64_type, val,
    };
    use abstract_operations::{AbstractOperation, AbstractParameter, AbstractResult};
    use semantic_vocabulary::{
        ContractId, EvidenceIdentity, IntegerSign, IntegerType, ObligationId, Proposition,
        ScalarTerm, ScalarType, WorkScheduleIdentity,
    };
    use terminal_psi::{
        Block, ByteSequenceCarrier, MachineContract, Operation, OperationKind, OperationResult,
        ProofEvidenceEnvelope, ProofNode, ProofRule, ProofSystemMarker,
        RegisterTargetApplicability, StructuralAccess, StructuralArgument, StructuralTypeShape,
        TerminalIdentityTableBuilder, TerminalMachine, TerminalModule, Terminator,
        ValueDeclaration,
    };

    let scalar_type = ScalarType::Integer(u64_type());
    let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let index = val(1);
    let length = val(2);
    let obligation = ObligationId::new(1).unwrap();
    let access = op(1);
    let receiver = parameter(ty(1));
    let source = StructuralArgument::whole(receiver.place, StructuralAccess::SharedBorrow);
    let goal = Proposition::LessThan(
        ScalarTerm::value(index, scalar_type),
        ScalarTerm::value(length, scalar_type),
    );
    let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
    contract.structural_parameters.push(receiver.clone());
    contract.parameters = [index, length]
        .map(|id| ValueDeclaration {
            id,
            scalar_type,
            qualifications: Default::default(),
            secrecy: Default::default(),
        })
        .to_vec();
    contract.requires.push(goal.clone());
    let mut block = Block::plain(
        block_id(1),
        Vec::new(),
        Terminator::ReturnUnit {
            edge: edge(1),
            cleanup_actions: Vec::new().into(),
        },
    );
    block.operations.push(Operation::unsuspended(
        access,
        OperationResult::Scalar(ValueDeclaration {
            id: val(3),
            scalar_type: byte,
            qualifications: Default::default(),
            secrecy: Default::default(),
        }),
        OperationKind::ByteSequenceRead {
            source: source.clone(),
            index,
            length,
            obligation,
        },
    ));
    let mut module = TerminalModule::for_entry(machine());
    module.machines.push(TerminalMachine {
        id: machine(),
        call_formations: Default::default(),
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: block_id(1),
        blocks: vec![block].into(),
        contract,
    });
    let seal = terminal_codec::ObligationEvidenceSeal::seal(
        machine(),
        obligation,
        &goal,
        std::slice::from_ref(&goal),
        &[],
        &ProofEvidenceEnvelope {
            identity: EvidenceIdentity::new(1).unwrap(),
            proof_system_marker: ProofSystemMarker::CURRENT,
            proof: ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::Assumption { index: 0 },
            },
        },
    )
    .unwrap();

    let mut names = TerminalIdentityTableBuilder::default();
    let mut bytes = reference_type(1, names.intern("Bytes"), ty(1));
    bytes.shape = StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
        access: Some(StructuralAccess::SharedBorrow),
    });
    let mut function = function_with_body(
        vec![receiver],
        vec![entry(
            1,
            vec![
                AbstractOperation::ByteSequenceRead {
                    psi_operation: access,
                    result: AbstractResult {
                        value: val(3),
                        scalar_type: byte,
                    },
                    source,
                    index,
                    length,
                    obligation,
                },
                AbstractOperation::ReturnUnit {
                    psi_edge: edge(1),
                    cleanup_actions: Vec::new(),
                },
            ],
        )],
    );
    function.parameters =
        std::sync::Arc::from([index, length].map(|value| AbstractParameter { value, scalar_type }));
    let plan = plan(names, vec![bytes], function);
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();
    let admit = |seals: &[terminal_codec::ObligationEvidenceSeal]| {
        let validator = terminal_codec::EvidenceSealValidator::new(&module, seals);
        source_checked_obligation_facts::<optimization_core::function_ranges::SingleRange>(
            &unit,
            &module,
            seals,
            None,
            HOST(),
            validator,
        )
    };
    let companion = terminal_codec::EvidenceSeals {
        module: plan.psi,
        seals: vec![seal.clone()].into(),
    };
    let encoded = terminal_codec::encode_operation_evidence(&companion).unwrap();
    let decoded = terminal_codec::decode_operation_evidence(&encoded).unwrap();
    assert_eq!(decoded.module, plan.psi);
    let accepted = admit(&decoded.seals).unwrap();
    assert_eq!(accepted.facts.len(), 1);
    assert_eq!(accepted.facts[0].proof_bundle_fingerprint, seal.fingerprint);
    assert_eq!(
        accepted.index_orders,
        [SealedIndexOrder {
            machine: machine(),
            operation: access,
            obligation,
            accepted_fact: accepted.facts[0].identity.bytes(),
            index,
            length,
        }]
    );
    assert!(admit(&[]).unwrap().index_orders.is_empty());

    // Scoped shared evidence ignores dormant seals outside the lowered machine
    // scope while still rejecting any unattached seal inside the scope.
    let dormant_machine = semantic_vocabulary::MachineId::new(99).unwrap();
    let mut dormant_seal = seal.clone();
    dormant_seal.machine = dormant_machine;
    let scoped_seals = vec![seal.clone(), dormant_seal];
    let scoped_validator = terminal_codec::EvidenceSealValidator::new(&module, &scoped_seals);
    assert!(
        source_checked_obligation_facts::<optimization_core::function_ranges::SingleRange>(
            &unit,
            &module,
            &scoped_seals,
            Some(&[machine()]),
            HOST(),
            scoped_validator,
        )
        .is_ok()
    );
    let unattached_in_scope_validator =
        terminal_codec::EvidenceSealValidator::new(&module, &scoped_seals);
    assert!(matches!(
        source_checked_obligation_facts::<optimization_core::function_ranges::SingleRange>(
            &unit,
            &module,
            &scoped_seals,
            Some(&[machine(), dormant_machine]),
            HOST(),
            unattached_in_scope_validator,
        ),
        Err(AbstractInputError::UnattachedEvidenceSeal { machine, .. })
            if machine == dormant_machine
    ));

    let stale_parts = seal.decode_parts().unwrap();
    let stale_goal = Proposition::LessThan(
        ScalarTerm::value(length, scalar_type),
        ScalarTerm::value(index, scalar_type),
    );
    // An intact digest alone cannot authorize a different goal at this site.
    let stale = terminal_codec::ObligationEvidenceSeal::seal(
        seal.machine,
        seal.obligation,
        &stale_goal,
        &stale_parts.assumptions,
        &stale_parts.axioms,
        &stale_parts.proof_evidence,
    )
    .unwrap();
    assert!(matches!(
        admit(&[stale]),
        Err(AbstractInputError::EvidenceSealMismatch { .. })
    ));
}

#[test]
fn retain_obligation_origins_keeps_surviving_inlined_callee_call_requirements_and_guarantees() {
    use crate::test_support::{
        block_id, edge, entry, function_with_body, machine, op, plan, u64_type, val,
    };
    use abstract_operations::{
        AbstractOperation, InlinedEdgeOrigin, InlinedObligationOrigin, InlinedOperationOrigin,
    };
    use operation_evidence::fact_transport::{ObligationOrigin, RetainedObligation};
    use semantic_vocabulary::{
        ContractId, InvocationSite, MachineId, ObligationId, Proposition, ScalarTerm, ScalarType,
        WorkScheduleIdentity,
    };
    use terminal_psi::{
        Block, ContractClause, MachineContract, Operation, OperationKind, OperationResult,
        RegisterTargetApplicability, TerminalIdentityTableBuilder, TerminalMachine, TerminalModule,
        Terminator,
    };

    let caller_id = machine();
    let pruned_id = MachineId::new(2).unwrap();
    let inlined_operation_obligation = ObligationId::new(8).unwrap();
    let inlined_edge_obligation = ObligationId::new(9).unwrap();
    let dropped_operation_obligation = ObligationId::new(10).unwrap();
    let inlined_ensures_obligation = ObligationId::new(11).unwrap();
    let dropped_ensures_obligation = ObligationId::new(12).unwrap();
    let scalar_type = ScalarType::Integer(u64_type());
    let sample_prop = Proposition::LessThan(
        ScalarTerm::value(val(1), scalar_type),
        ScalarTerm::value(val(2), scalar_type),
    );

    let caller_machine = TerminalMachine {
        id: caller_id,
        call_formations: Default::default(),
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: block_id(1),
        blocks: vec![Block::plain(
            block_id(1),
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge(1),
                cleanup_actions: Vec::new().into(),
            },
        )]
        .into(),
        contract: MachineContract::empty(ContractId::new(1).unwrap()),
    };

    let mut pruned_contract = MachineContract::empty(ContractId::new(2).unwrap());
    pruned_contract.ensures.push(ContractClause {
        obligation: inlined_ensures_obligation,
        proposition: sample_prop.clone(),
    });
    pruned_contract.ensures.push(ContractClause {
        obligation: dropped_ensures_obligation,
        proposition: sample_prop,
    });
    let mut pruned_block = Block::plain(
        block_id(1),
        Vec::new(),
        Terminator::InvokeNoNormal {
            edge: edge(11),
            static_reach_binding: None,
            required_contract: None,
            callee: caller_id,
            arguments: Vec::new().into(),
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: vec![inlined_edge_obligation].into(),
            crash_continuations: Vec::new().into(),
        },
    );
    pruned_block.operations.push(Operation::unsuspended(
        op(10),
        OperationResult::Unit,
        OperationKind::CallUnit {
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            arguments: Vec::new().into(),
            callee: caller_id,
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: vec![inlined_operation_obligation].into(),
            crash_continuations: Vec::new().into(),
        },
    ));
    pruned_block.operations.push(Operation::unsuspended(
        op(12),
        OperationResult::Unit,
        OperationKind::CallUnit {
            erased_arguments: Vec::new().into(),
            erased_proof_arguments: Vec::new().into(),
            arguments: Vec::new().into(),
            callee: caller_id,
            structural_arguments: Vec::new().into(),
            claim_transfers: Vec::new().into(),
            requirement_obligations: vec![dropped_operation_obligation].into(),
            crash_continuations: Vec::new().into(),
        },
    ));
    let pruned_machine = TerminalMachine {
        id: pruned_id,
        call_formations: Default::default(),
        assembly_target_requirement: RegisterTargetApplicability::Any,
        assembly_verbatim: false,
        attachment: None,
        ranked_scc: None,
        structural_places: Default::default(),
        block_entry_claims: Default::default(),
        loan_completions: Default::default(),
        content_identity_reshuffles: Default::default(),
        content_partition_compositions: Default::default(),
        entry: block_id(1),
        blocks: vec![pruned_block].into(),
        contract: pruned_contract,
    };

    let mut module = TerminalModule::for_entry(caller_id);
    module.machines.push(caller_machine);
    module.machines.push(pruned_machine);

    let mut caller_fn = function_with_body(
        Vec::new(),
        vec![entry(
            1,
            vec![AbstractOperation::ReturnUnit {
                psi_edge: edge(1),
                cleanup_actions: Vec::new(),
            }],
        )],
    );
    caller_fn
        .inlined_origins
        .push_operation(InlinedOperationOrigin {
            operation: op(100),
            origin_machine: pruned_id,
            origin_operation: op(10),
        });
    caller_fn.inlined_origins.push_edge(InlinedEdgeOrigin {
        edge: edge(101),
        origin_machine: pruned_id,
        origin_edge: edge(11),
    });
    caller_fn
        .inlined_origins
        .push_obligation(InlinedObligationOrigin {
            operation: op(102),
            obligation: ObligationId::new(102).unwrap(),
            origin_machine: pruned_id,
            origin_operation: op(10),
            origin_obligation: inlined_ensures_obligation,
        });

    let mut abstract_plan = plan(
        TerminalIdentityTableBuilder::default(),
        Vec::new(),
        caller_fn,
    );
    let unit = optimization_unit::reconstruct_psi_optimization_unit_seed(
        &abstract_plan,
        WorkScheduleIdentity::new(1).unwrap(),
    )
    .unwrap();

    retain_obligation_origins(&mut abstract_plan, &unit, &module).unwrap();
    let origins = abstract_plan
        .proved_value_ranges
        .fact_transport()
        .expect("fact transport table populated")
        .obligation_origins();

    assert!(origins.contains(&RetainedObligation {
        machine: pruned_id,
        obligation: inlined_operation_obligation,
        origin: ObligationOrigin::CallRequirement {
            site: InvocationSite::Operation(op(10)),
            clause: 0,
        },
    }));
    assert!(origins.contains(&RetainedObligation {
        machine: pruned_id,
        obligation: inlined_edge_obligation,
        origin: ObligationOrigin::CallRequirement {
            site: InvocationSite::InvokeNoNormal(edge(11)),
            clause: 0,
        },
    }));
    assert!(origins.contains(&RetainedObligation {
        machine: pruned_id,
        obligation: inlined_ensures_obligation,
        origin: ObligationOrigin::Guarantee {
            contract: ContractId::new(2).unwrap(),
            clause: 0,
        },
    }));
    assert!(!origins.iter().any(|row| row.machine == pruned_id
        && (row.obligation == dropped_operation_obligation
            || row.obligation == dropped_ensures_obligation)));
}
