// We manage verifier-admitted proof custody (`RuntimeEvidenceCatalog`,
// `AcceptedObligationFact`) and the one-time attachment and validation
// routines that bind verified Terminal module context into a
// `PsiOptimizationUnit`.

use std::hash::{Hash, Hasher};
use terminal_psi::{EvidenceContractLane, MachineContract, TerminalModule};

/// Word-width 256-bit `std::hash::Hasher` adapter over `FastDigest256` used
/// to bind whole-module proof tables and per-machine contracts in memory
/// without cloning them or paying per-field cryptographic compression overhead.
struct CustodyHasher(crate::identity::unit_encoding::FastDigest256);

impl CustodyHasher {
    #[inline(always)]
    fn new(domain: &[u8]) -> Self {
        Self(crate::identity::unit_encoding::FastDigest256::new(domain))
    }

    #[inline(always)]
    fn finish_digest(self) -> [u8; 32] {
        self.0.finish()
    }
}

impl Hasher for CustodyHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        self.0.absorb_bytes(bytes);
    }

    #[inline(always)]
    fn write_u8(&mut self, value: u8) {
        self.0.absorb_word(u64::from(value), 0x243f_6a88_85a3_08d3);
    }

    #[inline(always)]
    fn write_u16(&mut self, value: u16) {
        self.0.absorb_word(u64::from(value), 0x1319_8a2e_0370_7344);
    }

    #[inline(always)]
    fn write_u32(&mut self, value: u32) {
        self.0.absorb_word(u64::from(value), 0xa409_3822_299f_31d0);
    }

    #[inline(always)]
    fn write_u64(&mut self, value: u64) {
        self.0.absorb_word(value, 0x082e_fa98_ec4e_6c89);
    }

    #[inline(always)]
    fn write_usize(&mut self, value: usize) {
        self.0.absorb_word(value as u64, 0x4528_21e6_38d0_1377);
    }

    #[inline(always)]
    fn write_i8(&mut self, value: i8) {
        self.0.absorb_word(value as u64, 0xbe54_66cf_34e9_0c6c);
    }

    #[inline(always)]
    fn write_i16(&mut self, value: i16) {
        self.0.absorb_word(value as u64, 0xc0ac_29b7_c97c_50dd);
    }

    #[inline(always)]
    fn write_i32(&mut self, value: i32) {
        self.0.absorb_word(value as u64, 0x3f84_d5b5_b547_0917);
    }

    #[inline(always)]
    fn write_i64(&mut self, value: i64) {
        self.0.absorb_word(value as u64, 0x9216_d5d9_8979_fb1b);
    }

    #[inline(always)]
    fn write_isize(&mut self, value: isize) {
        self.0.absorb_word(value as u64, 0xd131_0ba6_98df_b5ac);
    }

    fn finish(&self) -> u64 {
        unreachable!("use finish_digest for 256-bit custody digests")
    }
}

fn hash_closed_reach_parameter(
    hasher: &mut CustodyHasher,
    parameter: &terminal_psi::ClosedReachParameter,
) {
    match parameter {
        terminal_psi::ClosedReachParameter::Type { argument } => {
            0u8.hash(hasher);
            argument.hash(hasher);
        }
        terminal_psi::ClosedReachParameter::Const { argument } => {
            1u8.hash(hasher);
            argument.hash(hasher);
        }
        terminal_psi::ClosedReachParameter::Proposition { argument } => {
            2u8.hash(hasher);
            argument.hash(hasher);
        }
        terminal_psi::ClosedReachParameter::Machine(binding) => {
            3u8.hash(hasher);
            let terminal_psi::ClosedReachMachineBinding {
                nominal_requirement,
                requirement_parameter_kinds,
                requirement_arguments,
                upper_bound,
                upper_bound_may_suspend,
                upper_bound_may_block,
                upper_bound_crashes,
                upper_bound_terminates,
                selected_may_suspend,
                selected_may_block,
                selected_crashes,
                selected_terminates,
                selected_identity,
                selected_contract_commitment,
                selected_reach,
                selected_writes,
                callee,
                schema,
            } = binding;
            nominal_requirement.hash(hasher);
            requirement_parameter_kinds.hash(hasher);
            requirement_arguments.hash(hasher);
            upper_bound.hash(hasher);
            upper_bound_may_suspend.hash(hasher);
            upper_bound_may_block.hash(hasher);
            upper_bound_crashes.hash(hasher);
            upper_bound_terminates.hash(hasher);
            selected_may_suspend.hash(hasher);
            selected_may_block.hash(hasher);
            selected_crashes.hash(hasher);
            selected_terminates.hash(hasher);
            selected_identity.hash(hasher);
            selected_contract_commitment.hash(hasher);
            selected_reach.hash(hasher);
            selected_writes.hash(hasher);
            callee.hash(hasher);
            match schema {
                None => 0u8.hash(hasher),
                Some(terminal_psi::ClosedReachSchema {
                    template_identity,
                    template_commitment,
                }) => {
                    1u8.hash(hasher);
                    template_identity.hash(hasher);
                    template_commitment.hash(hasher);
                }
            }
        }
    }
}

fn hash_closed_reach_application(
    hasher: &mut CustodyHasher,
    application: &terminal_psi::ClosedReachApplication,
) {
    let terminal_psi::ClosedReachApplication {
        template_identity,
        template_base_commitment,
        template_commitment,
        suspension_dependency,
        blocking_dependency,
        crash_dependencies,
        termination_dependency,
        write_frame_dependency,
        specialization_commitment,
        parameter_kinds,
        telescope,
        capture,
        reach_dependency,
        calls,
        forwarded_calls,
        forwarded_boundary_calls,
    } = application;
    template_identity.hash(hasher);
    template_base_commitment.hash(hasher);
    template_commitment.hash(hasher);
    suspension_dependency.hash(hasher);
    blocking_dependency.hash(hasher);
    crash_dependencies.hash(hasher);
    termination_dependency.hash(hasher);
    write_frame_dependency.hash(hasher);
    specialization_commitment.hash(hasher);
    parameter_kinds.hash(hasher);
    telescope.len().hash(hasher);
    for parameter in telescope {
        hash_closed_reach_parameter(hasher, parameter);
    }
    match capture {
        None => 0u8.hash(hasher),
        Some(terminal_psi::ClosedReachCapture {
            template_identity,
            template_base_commitment,
            template_commitment,
            suspension_dependency,
            blocking_dependency,
            crash_dependencies,
            termination_dependency,
            write_frame_dependency,
            specialization_commitment,
            parameter_kinds,
            telescope,
        }) => {
            1u8.hash(hasher);
            template_identity.hash(hasher);
            template_base_commitment.hash(hasher);
            template_commitment.hash(hasher);
            suspension_dependency.hash(hasher);
            blocking_dependency.hash(hasher);
            crash_dependencies.hash(hasher);
            termination_dependency.hash(hasher);
            write_frame_dependency.hash(hasher);
            specialization_commitment.hash(hasher);
            parameter_kinds.hash(hasher);
            telescope.len().hash(hasher);
            for parameter in telescope {
                hash_closed_reach_parameter(hasher, parameter);
            }
        }
    }
    reach_dependency.hash(hasher);
    calls.len().hash(hasher);
    for call in calls {
        let terminal_psi::ClosedReachCall {
            site,
            binder,
            application,
        } = call;
        site.hash(hasher);
        binder.hash(hasher);
        match application {
            None => 0u8.hash(hasher),
            Some(terminal_psi::ClosedReachCallApplication {
                callee,
                specialization_commitment,
                arguments,
            }) => {
                1u8.hash(hasher);
                callee.hash(hasher);
                specialization_commitment.hash(hasher);
                arguments.hash(hasher);
            }
        }
    }
    forwarded_calls.len().hash(hasher);
    for call in forwarded_calls {
        let terminal_psi::ClosedForwardedCall {
            site,
            callee,
            bindings,
        } = call;
        site.hash(hasher);
        callee.hash(hasher);
        bindings.hash(hasher);
    }
    forwarded_boundary_calls.len().hash(hasher);
    for call in forwarded_boundary_calls {
        let terminal_psi::ClosedForwardedBoundaryCall {
            site,
            boundary,
            bindings,
        } = call;
        site.hash(hasher);
        boundary.hash(hasher);
        bindings.hash(hasher);
    }
}

fn hash_machine_contract(hasher: &mut CustodyHasher, contract: &MachineContract) {
    let MachineContract {
        id,
        declaration,
        selected_application,
        parameters,
        parameter_order,
        structural_parameters,
        result,
        result_lifetimes,
        entry_claims,
        declared_service_reach,
        declared_synchronous_entries,
        declared_crash_routes,
        declared_suspension,
        declared_blocking,
        declared_must_suspend,
        declared_must_block,
        declared_must_crash,
        published_may_suspend,
        published_may_block,
        closed_reach_application,
        published_service_ceiling,
        published_synchronous_entries,
        published_writes,
        termination,
        content_entry_claims,
        crash_routes,
        erased_scalar_formals,
        erased_proof_formals,
        membership_requires,
        membership_ensures,
        termination_premises,
        requires,
        source_checked_requires,
        ensures,
        outcome_specific_ensures,
    } = contract;
    id.hash(hasher);
    declaration.hash(hasher);
    selected_application.hash(hasher);
    parameters.hash(hasher);
    parameter_order.hash(hasher);
    structural_parameters.hash(hasher);
    result.hash(hasher);
    result_lifetimes.hash(hasher);
    entry_claims.hash(hasher);
    declared_service_reach.hash(hasher);
    declared_synchronous_entries.hash(hasher);
    declared_crash_routes.hash(hasher);
    declared_suspension.hash(hasher);
    declared_blocking.hash(hasher);
    declared_must_suspend.hash(hasher);
    declared_must_block.hash(hasher);
    declared_must_crash.hash(hasher);
    published_may_suspend.hash(hasher);
    published_may_block.hash(hasher);
    match closed_reach_application.as_ref() {
        None => 0u8.hash(hasher),
        Some(application) => {
            1u8.hash(hasher);
            hash_closed_reach_application(hasher, application);
        }
    }
    published_service_ceiling.hash(hasher);
    published_synchronous_entries.hash(hasher);
    published_writes.hash(hasher);
    match termination {
        semantic_vocabulary::Termination::Terminates => 0u8.hash(hasher),
        semantic_vocabulary::Termination::NoGuarantee => 1u8.hash(hasher),
    }
    content_entry_claims.hash(hasher);
    crash_routes.hash(hasher);
    erased_scalar_formals.hash(hasher);
    erased_proof_formals.len().hash(hasher);
    for formal in erased_proof_formals {
        match formal.source {
            terminal_psi::ProofFormalSource::ValueParameter(position) => {
                0u8.hash(hasher);
                position.hash(hasher);
            }
            terminal_psi::ProofFormalSource::GenericParameter(position) => {
                1u8.hash(hasher);
                position.hash(hasher);
            }
        }
        formal.type_identity.hash(hasher);
    }
    membership_requires.hash(hasher);
    membership_ensures.hash(hasher);
    termination_premises.hash(hasher);
    requires.hash(hasher);
    source_checked_requires.hash(hasher);
    ensures.len().hash(hasher);
    for clause in ensures {
        let terminal_psi::ContractClause {
            obligation,
            proposition,
        } = clause;
        obligation.hash(hasher);
        proposition.hash(hasher);
    }
    outcome_specific_ensures.len().hash(hasher);
    for ensure in outcome_specific_ensures {
        let terminal_psi::OutcomeSpecificEnsure {
            guard,
            position,
            obligation,
            proposition,
            evidence,
        } = ensure;
        guard.hash(hasher);
        position.hash(hasher);
        obligation.hash(hasher);
        proposition.hash(hasher);
        match evidence {
            None => 0u8.hash(hasher),
            Some(terminal_psi::OutcomeSpecificEvidence {
                term,
                output_field,
                argument_subjects,
            }) => {
                1u8.hash(hasher);
                term.hash(hasher);
                output_field.hash(hasher);
                argument_subjects.hash(hasher);
            }
        }
    }
}

fn function_contract_custody_digest<'lane>(
    contract: &MachineContract,
    lanes: impl IntoIterator<Item = &'lane EvidenceContractLane>,
) -> [u8; 32] {
    let mut hasher = CustodyHasher::new(b"omega.function-contract-custody.v1 ");
    hash_machine_contract(&mut hasher, contract);
    let mut lane_count = 0u64;
    for lane in lanes {
        lane.hash(&mut hasher);
        lane_count += 1;
    }
    lane_count.hash(&mut hasher);
    hasher.finish_digest()
}

fn module_evidence_digest(module: &TerminalModule) -> [u8; 32] {
    let mut hasher = CustodyHasher::new(b"omega.runtime-evidence-catalog.v1 ");
    module.machines.len().hash(&mut hasher);
    for machine in &module.machines {
        machine.id.hash(&mut hasher);
        machine.declaration.hash(&mut hasher);
    }
    module.proofs.proposition_declarations.hash(&mut hasher);
    module.proofs.proposition_applications.hash(&mut hasher);
    module.proofs.evidence_terms.hash(&mut hasher);
    module.proofs.evidence_contract_lanes.hash(&mut hasher);
    module.proofs.proof_output_calls.hash(&mut hasher);
    hasher.finish_digest()
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeEvidenceCatalog {
    psi: TerminalPsiIdentity, // Verified module identity this catalog was extracted from; must match `unit.psi`.
    evidence_digest: [u8; 32], // 256-bit custody digest over module machine declarations and proof tables.
    owned_cleanups: Vec<SourceOwnedCleanupInvocation>, // Strictly sorted by `(machine, edge, action_ordinal)` for binary search.
}

/// Checked cleanup requirements belong to one exact source action and subject.
/// Native stages preserve these coordinates instead of proving the call again.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceOwnedCleanupInvocation {
    pub machine: MachineId,
    pub edge: semantic_vocabulary::EdgeId,
    pub action_ordinal: u32,
    pub invocation: terminal_psi::OwnedCleanupInvocation,
}

fn collect_machine_owned_cleanups(
    module: &TerminalModule,
    range: std::ops::Range<usize>,
) -> Vec<SourceOwnedCleanupInvocation> {
    let mut rows = Vec::new();
    for machine_slot in range {
        let machine = &module.machines[machine_slot];
        let mut push_terminator = |terminator: &terminal_psi::Terminator| {
            for (edge, actions) in terminator.cleanup_rosters() {
                for (ordinal, action) in actions.iter().enumerate() {
                    if let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(invocation) =
                        action
                    {
                        rows.push(SourceOwnedCleanupInvocation {
                            machine: machine.id,
                            edge,
                            // Canonical Terminal artifacts bound every counted
                            // roster before this verified-context attachment.
                            action_ordinal: u32::try_from(ordinal)
                                .expect("verified cleanup action exceeds canonical format bound"),
                            invocation: invocation.clone(),
                        });
                    }
                }
            }
        };
        if let Some((slab, span)) = module.machine_body(machine_slot) {
            for block_row in slab.blocks(span) {
                let terminator = slab.terminator(block_row).decode_terminator(slab);
                push_terminator(&terminator);
            }
        } else {
            for block in &machine.blocks {
                push_terminator(&block.terminator);
            }
        }
    }
    rows
}

fn source_owned_cleanups_in<Workers: crate::function_ranges::FunctionRanges>(
    module: &TerminalModule,
) -> Vec<SourceOwnedCleanupInvocation> {
    let parts = crate::function_ranges::map_ranges::<Workers, _>(module.machines.len(), |range| {
        collect_machine_owned_cleanups(module, range)
    });
    let total: usize = parts.iter().map(Vec::len).sum();
    let mut rows = Vec::with_capacity(total);
    for part in parts {
        rows.extend(part);
    }
    if rows.len() > 1 && !rows.is_sorted_by_key(|row| (row.machine, row.edge, row.action_ordinal)) {
        rows.sort_unstable_by_key(|row| (row.machine, row.edge, row.action_ordinal));
    }
    rows
}

fn source_owned_cleanups(module: &TerminalModule) -> Vec<SourceOwnedCleanupInvocation> {
    source_owned_cleanups_in::<crate::function_ranges::SingleRange>(module)
}

fn module_has_no_owned_cleanups(module: &TerminalModule) -> bool {
    for (machine_slot, machine) in module.machines.iter().enumerate() {
        if let Some((slab, span)) = module.machine_body(machine_slot) {
            for block_row in slab.blocks(span) {
                let terminator = slab.terminator(block_row).decode_terminator(slab);
                for (_, actions) in terminator.cleanup_rosters() {
                    for action in actions {
                        if matches!(
                            action,
                            terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                        ) {
                            return false;
                        }
                    }
                }
            }
        } else {
            for block in &machine.blocks {
                for (_, actions) in block.terminator.cleanup_rosters() {
                    for action in actions {
                        if matches!(
                            action,
                            terminal_psi::TerminalAffineCleanupAction::InvokeOwned(_)
                        ) {
                            return false;
                        }
                    }
                }
            }
        }
    }
    true
}

impl RuntimeEvidenceCatalog {
    pub(crate) fn from_verified_module_in<Workers: crate::function_ranges::FunctionRanges>(
        psi: TerminalPsiIdentity,
        module: &TerminalModule,
    ) -> Self {
        Self {
            psi,
            evidence_digest: module_evidence_digest(module),
            owned_cleanups: source_owned_cleanups_in::<Workers>(module),
        }
    }
    pub fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }

    pub fn owns_cleanup(
        &self,
        machine: MachineId,
        edge: semantic_vocabulary::EdgeId,
        action_ordinal: u32,
        invocation: &terminal_psi::OwnedCleanupInvocation,
    ) -> bool {
        self.owned_cleanups
            .binary_search_by_key(&(machine, edge, action_ordinal), |row| {
                (row.machine, row.edge, row.action_ordinal)
            })
            .ok()
            .is_some_and(|index| self.owned_cleanups[index].invocation == *invocation)
    }
}

pub fn validate_runtime_evidence_context(
    unit: &super::PsiOptimizationUnit,
    expected: TerminalPsiIdentity,
    module: &terminal_psi::TerminalModule,
) -> Result<(), &'static str> {
    validate_runtime_evidence_context_in::<optimization_core::function_ranges::SingleRange>(
        unit, expected, module,
    )
}

pub fn validate_runtime_evidence_context_in<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    unit: &super::PsiOptimizationUnit,
    expected: TerminalPsiIdentity,
    module: &terminal_psi::TerminalModule,
) -> Result<(), &'static str> {
    if unit.psi != expected
        || unit.identities != module.identities
        || unit.callables != module.execution.callables
    {
        return Err("optimizer runtime evidence context belongs to another verified input");
    }
    let catalog = unit
        .runtime_evidence
        .as_ref()
        .ok_or("verified optimizer runtime evidence catalog is absent")?;
    let cleanups_match = if catalog.owned_cleanups.is_empty() {
        module_has_no_owned_cleanups(module)
    } else {
        catalog.owned_cleanups == source_owned_cleanups(module)
    };
    if catalog.psi != expected
        || catalog.evidence_digest != module_evidence_digest(module)
        || !cleanups_match
    {
        return Err("optimizer runtime evidence catalog differs from admitted Terminal source");
    }
    validate_owned_cleanup_evidence_in::<Workers>(unit)?;
    let lanes_by_machine = index_machine_contract_lanes(module);
    let functions = &unit.functions[..];
    let check_function_contract =
        |function: &super::PsiOptimizationFunction| -> Result<(), &'static str> {
            let source = module
                .machine(function.machine)
                .ok_or("runtime evidence function has no verified source declaration")?;
            let expected_digest = if lanes_by_machine.is_empty() {
                function_contract_custody_digest(&source.contract, std::iter::empty())
            } else {
                let start =
                    lanes_by_machine.partition_point(|&(machine, _)| machine < function.machine);
                let end = start
                    + lanes_by_machine[start..]
                        .partition_point(|&(machine, _)| machine == function.machine);
                function_contract_custody_digest(
                    &source.contract,
                    lanes_by_machine[start..end]
                        .iter()
                        .map(|&(_, index)| &module.proofs.evidence_contract_lanes[index]),
                )
            };
            if function.contract_custody_digest != Some(expected_digest) {
                return Err("optimizer changed verified evidence contract custody");
            }
            Ok(())
        };
    if Workers::workers() <= 1 || functions.len() < 64 {
        for function in functions {
            check_function_contract(function)?;
        }
    } else {
        let ranges = optimization_core::function_ranges::instruction_ranges(
            functions.iter().map(|_| 1usize),
            Workers::workers(),
        );
        for outcome in Workers::map(ranges, |(range, _)| {
            for function in &functions[range] {
                check_function_contract(function)?;
            }
            Ok::<(), &'static str>(())
        }) {
            outcome?;
        }
    }
    Ok(())
}

pub fn validate_owned_cleanup_evidence_in<
    Workers: optimization_core::function_ranges::FunctionRanges,
>(
    unit: &super::PsiOptimizationUnit,
) -> Result<(), &'static str> {
    if let Some(catalog) = &unit.runtime_evidence
        && (catalog.psi != unit.psi
            || !catalog.owned_cleanups.windows(2).all(|rows| {
                (rows[0].machine, rows[0].edge, rows[0].action_ordinal)
                    < (rows[1].machine, rows[1].edge, rows[1].action_ordinal)
            }))
    {
        return Err("cleanup source custody has a foreign or repeated action owner");
    }
    let check_roster = |machine: MachineId,
                        edge: semantic_vocabulary::EdgeId,
                        actions: &[terminal_psi::TerminalAffineCleanupAction]|
     -> Result<(), &'static str> {
        for (ordinal, action) in actions.iter().enumerate() {
            let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(cleanup) = action else {
                continue;
            };
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| "cleanup source owner ordinal exceeds canonical bound")?;
            match &unit.runtime_evidence {
                Some(catalog) if catalog.owns_cleanup(machine, edge, ordinal, cleanup) => {}
                Some(_) => {
                    return Err(
                        "current cleanup differs from its exact source action, subject or requirement evidence",
                    );
                }
                None if cleanup.requirement_obligations.is_empty() => {}
                None => return Err("cleanup requirements have no verified source custody"),
            }
        }
        Ok(())
    };
    let check_function = |function: &super::PsiOptimizationFunction| -> Result<(), &'static str> {
        for node in function.block_nodes() {
            if node.successors.is_empty() {
                for (edge, actions) in node.operation.cleanup_rosters() {
                    check_roster(function.machine, edge, actions)?;
                }
            } else {
                for edge in &node.successors {
                    check_roster(
                        function.machine,
                        edge.psi_edge,
                        edge.cleanup_actions.as_slice(),
                    )?;
                }
            }
        }
        Ok(())
    };
    let functions = &unit.functions[..];
    if Workers::workers() <= 1 || functions.len() < 64 {
        for function in functions {
            check_function(function)?;
        }
    } else {
        let ranges = optimization_core::function_ranges::instruction_ranges(
            functions
                .iter()
                .map(|function| function.blocks.len().max(1)),
            Workers::workers(),
        );
        for outcome in Workers::map(ranges, |(range, _)| {
            for function in &functions[range] {
                check_function(function)?;
            }
            Ok::<(), &'static str>(())
        }) {
            outcome?;
        }
    }
    Ok(())
}

use super::{AcceptedObligationFactIdentity, ObligationId};
use super::{MachineId, PsiProvenance, TerminalPsiIdentity};

/// The execution site that consumes one accepted obligation.
///
/// Operations and edges are the receiving provenance a node can carry. A
/// block terminator owns what it executes before any edge is chosen: the
/// discriminator a dispatch on `table.choices[index]` reads once, whichever
/// case follows. Terminal Psi states that bound at the terminator, and its
/// evidence seal names the block (`terminal_psi::ExecutionSite`), so no
/// chosen edge may stand in for the shared read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AcceptedObligationOwner {
    Operation(semantic_vocabulary::OperationId),
    Edge(semantic_vocabulary::EdgeId),
    Terminator(semantic_vocabulary::BlockId),
}

impl AcceptedObligationOwner {
    pub const fn sealed_site_owner(self) -> operation_evidence::fact_transport::SealedSiteOwner {
        match self {
            Self::Operation(operation) => {
                operation_evidence::fact_transport::SealedSiteOwner::Operation(operation)
            }
            Self::Edge(edge) => operation_evidence::fact_transport::SealedSiteOwner::Edge(edge),
            Self::Terminator(block) => {
                operation_evidence::fact_transport::SealedSiteOwner::Terminator(block)
            }
        }
    }
}

impl From<terminal_psi::ExecutionSite> for AcceptedObligationOwner {
    fn from(site: terminal_psi::ExecutionSite) -> Self {
        match site {
            terminal_psi::ExecutionSite::Operation(operation) => Self::Operation(operation),
            terminal_psi::ExecutionSite::Block(block) => Self::Terminator(block),
        }
    }
}

impl From<semantic_vocabulary::OperationId> for AcceptedObligationOwner {
    fn from(operation: semantic_vocabulary::OperationId) -> Self {
        Self::Operation(operation)
    }
}

impl From<PsiProvenance> for AcceptedObligationOwner {
    fn from(provenance: PsiProvenance) -> Self {
        match provenance {
            PsiProvenance::Operation(operation) => Self::Operation(operation),
            PsiProvenance::Edge(edge) => Self::Edge(edge),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AcceptedObligationFact {
    pub identity: AcceptedObligationFactIdentity, // Canonical digest of all fields below; verified by `has_canonical_identity`.
    pub psi: TerminalPsiIdentity,
    pub proof_bundle_fingerprint: [u8; 32],
    pub machine: MachineId,
    pub owner: AcceptedObligationOwner, // Distinct positional owner so equal propositions at different sites are never interchangeable.
    pub obligation: ObligationId,
    pub proposition: Vec<u8>,
    pub scalar_receiving: Option<SourceCheckedScalarReceiving>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceCheckedScalarReceiving {
    pub value: semantic_vocabulary::ValueId,
    pub restriction: terminal_psi::StructuralFieldType,
}

impl AcceptedObligationFact {
    pub fn new(
        psi: TerminalPsiIdentity,
        proof_bundle_fingerprint: [u8; 32],
        machine: MachineId,
        owner: impl Into<AcceptedObligationOwner>,
        obligation: ObligationId,
        proposition: Vec<u8>,
    ) -> Self {
        let owner = owner.into();
        let identity = accepted_obligation_fact_identity(
            psi,
            proof_bundle_fingerprint,
            machine,
            owner,
            obligation,
            &proposition,
            None,
        );
        Self {
            identity,
            psi,
            proof_bundle_fingerprint,
            machine,
            owner,
            obligation,
            proposition,
            scalar_receiving: None,
        }
    }

    pub fn with_scalar_receiving(mut self, receiving: SourceCheckedScalarReceiving) -> Self {
        self.scalar_receiving = Some(receiving);
        self.identity = accepted_obligation_fact_identity(
            self.psi,
            self.proof_bundle_fingerprint,
            self.machine,
            self.owner,
            self.obligation,
            &self.proposition,
            self.scalar_receiving.as_ref(),
        );
        self
    }

    pub fn has_canonical_identity(&self) -> bool {
        self.identity
            == accepted_obligation_fact_identity(
                self.psi,
                self.proof_bundle_fingerprint,
                self.machine,
                self.owner,
                self.obligation,
                &self.proposition,
                self.scalar_receiving.as_ref(),
            )
    }
}

pub(crate) fn accepted_obligation_fact_identity(
    psi: TerminalPsiIdentity,
    proof_bundle_fingerprint: [u8; 32],
    machine: MachineId,
    owner: AcceptedObligationOwner,
    obligation: ObligationId,
    proposition: &[u8],
    scalar_receiving: Option<&SourceCheckedScalarReceiving>,
) -> AcceptedObligationFactIdentity {
    const FACT_DOMAIN: &[u8] = b"omega.psi-accepted-obligation-fact.v2\0";
    const SCALAR_RECEIVING_DOMAIN: &[u8] = b"source-checked-scalar-receiving.v1\0";
    // @Volatile: Must match the exact byte count streamed into `encoder` below
    // (domain + 32 fingerprint + 2 marker + 32 bundle + 8 machine + 1 owner tag
    // + 8 owner id + 8 obligation + 8 proposition length).
    const FACT_FIXED_LEN: u64 = FACT_DOMAIN.len() as u64 + 32 + 2 + 32 + 8 + 1 + 8 + 8 + 8;

    let receiving_bytes = scalar_receiving.map(super::identity::scalar_receiving_identity_bytes);
    let proposition_len =
        u64::try_from(proposition.len()).expect("canonical proposition length fits u64");
    let receiving_len = receiving_bytes.as_ref().map_or(0u64, |bytes| {
        SCALAR_RECEIVING_DOMAIN.len() as u64
            + u64::try_from(bytes.len()).expect("canonical scalar receiving length fits u64")
    });
    let mut encoder = AcceptedObligationFactIdentity::canonical_encoder(
        FACT_FIXED_LEN + proposition_len + receiving_len,
    );
    encoder.update(FACT_DOMAIN);
    encoder.update(psi.program_fingerprint.as_bytes());
    encoder.update(&psi.vocabulary_marker.get().to_le_bytes());
    encoder.update(&proof_bundle_fingerprint);
    encoder.update(&machine.get().to_le_bytes());
    match owner {
        AcceptedObligationOwner::Operation(operation) => {
            encoder.update(&[0]);
            encoder.update(&operation.get().to_le_bytes());
        }
        AcceptedObligationOwner::Edge(edge) => {
            encoder.update(&[1]);
            encoder.update(&edge.get().to_le_bytes());
        }
        AcceptedObligationOwner::Terminator(block) => {
            encoder.update(&[2]);
            encoder.update(&block.get().to_le_bytes());
        }
    }
    encoder.update(&obligation.get().to_le_bytes());
    encoder.update(&proposition_len.to_le_bytes());
    encoder.update(proposition);
    if let Some(bytes) = &receiving_bytes {
        encoder.update(SCALAR_RECEIVING_DOMAIN);
        encoder.update(bytes);
    }
    AcceptedObligationFactIdentity::from_canonical_encoder(encoder)
}

fn index_machine_contract_lanes(module: &TerminalModule) -> Vec<(MachineId, usize)> {
    let mut lanes_by_machine: Vec<(MachineId, usize)> = module
        .proofs
        .evidence_contract_lanes
        .iter()
        .enumerate()
        .filter_map(|(index, lane)| match lane.owner {
            terminal_psi::EvidenceCallableOwner::Machine(machine) => Some((machine, index)),
            terminal_psi::EvidenceCallableOwner::Runtime(_) => None,
        })
        .collect();
    if lanes_by_machine.len() > 1 && !lanes_by_machine.is_sorted_by_key(|&(machine, _)| machine) {
        lanes_by_machine.sort_by_key(|&(machine, _)| machine);
    }
    lanes_by_machine
}

pub fn attach_verified_module_context(
    unit: &mut super::PsiOptimizationUnit,
    module: &terminal_psi::TerminalModule,
) -> Result<(), MachineId> {
    attach_verified_module_context_in::<crate::function_ranges::SingleRange>(unit, module)
}

pub(crate) fn attach_verified_module_context_in<Workers: crate::function_ranges::FunctionRanges>(
    unit: &mut super::PsiOptimizationUnit,
    module: &terminal_psi::TerminalModule,
) -> Result<(), MachineId> {
    unit.runtime_evidence = Some(std::sync::Arc::new(
        RuntimeEvidenceCatalog::from_verified_module_in::<Workers>(unit.psi, module),
    ));
    unit.structural_domains = module.types.structural_domains.clone().into();
    unit.services = module.interfaces.services.clone().into();
    unit.root_service_reach = module.interfaces.root_service_reach.clone();
    let lanes_by_machine = index_machine_contract_lanes(module);
    let attach_function = |function: &mut super::PsiOptimizationFunction| -> Result<(), MachineId> {
        let source = module.machine(function.machine).ok_or(function.machine)?;
        function.structural_places = std::sync::Arc::from(source.structural_places.as_ref());
        let custody_digest = if lanes_by_machine.is_empty() {
            function_contract_custody_digest(&source.contract, std::iter::empty())
        } else {
            let start =
                lanes_by_machine.partition_point(|&(machine, _)| machine < function.machine);
            let end = start
                + lanes_by_machine[start..]
                    .partition_point(|&(machine, _)| machine == function.machine);
            function_contract_custody_digest(
                &source.contract,
                lanes_by_machine[start..end]
                    .iter()
                    .map(|&(_, index)| &module.proofs.evidence_contract_lanes[index]),
            )
        };
        function.contract_custody_digest = Some(custody_digest);
        Ok(())
    };
    for result in
        crate::function_ranges::map_chunks_mut::<Workers, _, _>(&mut unit.functions.rows, |rows| {
            rows.iter_mut().try_for_each(attach_function)
        })
    {
        result?;
    }
    unit.identity = super::recompute_psi_optimization_unit_identity(unit);
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AcceptedObligationFactIndexError {
    AlreadyAttached,
    TerminalIdentityMismatch,
    InvalidFactIdentity,
    DuplicateOwner,
}

wire::invalid_error_display!(
    AcceptedObligationFactIndexError,
    "accepted obligation fact index"
);

pub fn attach_accepted_obligation_facts(
    unit: super::PsiOptimizationUnit,
    facts: Vec<AcceptedObligationFact>,
) -> Result<super::PsiOptimizationUnit, AcceptedObligationFactIndexError> {
    let mut unit = unit.attach_obligations_before_refresh(facts)?;
    unit.identity = super::recompute_psi_optimization_unit_identity(&unit);
    Ok(unit)
}

impl super::PsiOptimizationUnit {
    /// Validate facts before pruning. The caller must refresh the unit
    /// identity after installing the final function roster.
    pub fn attach_obligations_before_refresh(
        self,
        mut facts: Vec<AcceptedObligationFact>,
    ) -> Result<Self, AcceptedObligationFactIndexError> {
        let mut unit = self;
        if !unit.accepted_obligation_facts.is_empty() {
            return Err(AcceptedObligationFactIndexError::AlreadyAttached);
        }
        if facts.iter().any(|fact| fact.psi != unit.psi) {
            return Err(AcceptedObligationFactIndexError::TerminalIdentityMismatch);
        }
        if facts.iter().any(|fact| !fact.has_canonical_identity()) {
            return Err(AcceptedObligationFactIndexError::InvalidFactIdentity);
        }
        if facts.len() > 1 {
            let mut unsorted = false;
            for pair in facts.windows(2) {
                let left = (pair[0].machine, pair[0].owner, pair[0].obligation);
                let right = (pair[1].machine, pair[1].owner, pair[1].obligation);
                match left.cmp(&right) {
                    std::cmp::Ordering::Less => {}
                    std::cmp::Ordering::Equal => {
                        return Err(AcceptedObligationFactIndexError::DuplicateOwner);
                    }
                    std::cmp::Ordering::Greater => {
                        unsorted = true;
                        break;
                    }
                }
            }
            if unsorted {
                facts.sort_unstable_by_key(|fact| (fact.machine, fact.owner, fact.obligation));
                if facts.windows(2).any(|pair| {
                    (pair[0].machine, pair[0].owner, pair[0].obligation)
                        == (pair[1].machine, pair[1].owner, pair[1].obligation)
                }) {
                    return Err(AcceptedObligationFactIndexError::DuplicateOwner);
                }
            }
        }
        unit.accepted_obligation_facts = facts;
        Ok(unit)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn reference_contiguous_identity(
        psi: TerminalPsiIdentity,
        proof_bundle_fingerprint: [u8; 32],
        machine: MachineId,
        owner: AcceptedObligationOwner,
        obligation: ObligationId,
        proposition: &[u8],
        scalar_receiving: Option<&SourceCheckedScalarReceiving>,
    ) -> AcceptedObligationFactIdentity {
        let mut canonical = Vec::new();
        canonical.extend_from_slice(b"omega.psi-accepted-obligation-fact.v2\0");
        canonical.extend_from_slice(psi.program_fingerprint.as_bytes());
        ::wire::codec_bytes::push_encoded(
            &mut canonical,
            psi.vocabulary_marker.get().to_le_bytes(),
        );
        canonical.extend_from_slice(&proof_bundle_fingerprint);
        ::wire::codec_bytes::push_encoded(&mut canonical, machine.get().to_le_bytes());
        match owner {
            AcceptedObligationOwner::Operation(operation) => {
                canonical.push(0);
                ::wire::codec_bytes::push_encoded(&mut canonical, operation.get().to_le_bytes());
            }
            AcceptedObligationOwner::Edge(edge) => {
                canonical.push(1);
                ::wire::codec_bytes::push_encoded(&mut canonical, edge.get().to_le_bytes());
            }
            AcceptedObligationOwner::Terminator(block) => {
                canonical.push(2);
                ::wire::codec_bytes::push_encoded(&mut canonical, block.get().to_le_bytes());
            }
        }
        ::wire::codec_bytes::push_encoded(&mut canonical, obligation.get().to_le_bytes());
        canonical.extend_from_slice(
            &u64::try_from(proposition.len())
                .expect("canonical proposition length fits u64")
                .to_le_bytes(),
        );
        canonical.extend_from_slice(proposition);
        if let Some(receiving) = scalar_receiving {
            canonical.extend_from_slice(b"source-checked-scalar-receiving.v1\0");
            canonical.extend_from_slice(&super::super::identity::scalar_receiving_identity_bytes(
                receiving,
            ));
        }
        AcceptedObligationFactIdentity::from_canonical_bytes(&canonical)
    }

    #[test]
    fn runtime_evidence_custody_rejects_proof_and_contract_mutations() {
        let entry = MachineId::new(1).unwrap();
        let entry_block = semantic_vocabulary::BlockId::new(1).unwrap();
        let mut module = TerminalModule::for_entry(entry);
        module.machines.push(terminal_psi::TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            id: entry,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: entry_block,
            blocks: vec![terminal_psi::Block {
                id: entry_block,
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: Default::default(),
                assembly_exit: None,
                terminator: terminal_psi::Terminator::ReturnUnit {
                    edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new().into(),
                },
            }]
            .into(),
            contract: terminal_psi::MachineContract::empty(
                semantic_vocabulary::ContractId::new(1).unwrap(),
            ),
        });
        let plan = abstract_operations::AbstractOperationPlan {
            psi: TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([11; 32]),
            },
            entry,
            structural_types: abstract_operations::StructuralTypeCatalog::default(),
            boundary_machines: Vec::new(),
            provider_candidates: Vec::new(),
            callables: terminal_psi::TerminalCallableCatalog::default(),
            identities: terminal_psi::TerminalIdentityTable::default(),
            functions: vec![abstract_operations::AbstractFunction {
                machine: entry,
                attachment: None,
                entry: semantic_vocabulary::BlockId::new(1).unwrap(),
                parameters: std::sync::Arc::new([]),
                structural_parameters: std::sync::Arc::new([]),
                result: abstract_operations::AbstractFunctionResult::Unit,
                entry_claims: std::sync::Arc::new([]),
                block_entry_claims: std::sync::Arc::new([]),
                published_service_ceiling: std::sync::Arc::new([]),
                blocks: vec![abstract_operations::AbstractBlock {
                    block: semantic_vocabulary::BlockId::new(1).unwrap(),
                    parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: vec![abstract_operations::AbstractOperation::ReturnUnit {
                        psi_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    }],
                }],
                place_facts: Default::default(),
                inlined_origins: Default::default(),
                secret_values: Default::default(),
            }],
            proved_value_ranges: Default::default(),
        };
        let mut unit = super::super::reconstruct_psi_optimization_unit(
            super::super::OptimizationPlanSource::Borrowed(&plan),
            super::super::OptimizationUnitRequest {
                work_schedule: semantic_vocabulary::WorkScheduleIdentity::new(1).unwrap(),
                lowering_target: None,
                scalar_values: None,
                scope_provider_closure: None,
                module_context: Some(&module),
            },
        )
        .expect("unit builds with attached verified context");
        assert_eq!(
            validate_runtime_evidence_context(&unit, plan.psi, &module),
            Ok(())
        );

        // Mutating module proof tables must fail closed.
        let mut mutated_proofs = module.clone();
        mutated_proofs
            .proofs
            .proposition_declarations
            .push(terminal_psi::PropositionDeclaration {
                id: semantic_vocabulary::PropositionId::new(1).unwrap(),
                name: std::sync::Arc::from("tampered"),
                binders: Vec::new(),
                parameter_types: Vec::new(),
                evidence: terminal_psi::PropositionEvidence::FactOnly,
            });
        assert!(validate_runtime_evidence_context(&unit, plan.psi, &mutated_proofs).is_err());

        // Mutating a machine's verified contract must fail closed.
        let mut mutated_contract = module.clone();
        mutated_contract.machines[0].contract.published_may_block =
            !mutated_contract.machines[0].contract.published_may_block;
        assert!(validate_runtime_evidence_context(&unit, plan.psi, &mutated_contract).is_err());

        // Clearing contract custody on the unit must fail closed.
        unit.functions.rows[0].contract_custody_digest = None;
        assert!(validate_runtime_evidence_context(&unit, plan.psi, &module).is_err());
    }

    #[test]
    fn streamed_fact_identity_matches_contiguous_encoding() {
        let psi = TerminalPsiIdentity {
            vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
            program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([7; 32]),
        };
        let bundle = [42u8; 32];
        let machine = MachineId::new(10).unwrap();
        let obligation = ObligationId::new(1).unwrap();
        let proposition = [1u8, 2, 3, 4];
        let owners = [
            AcceptedObligationOwner::Operation(semantic_vocabulary::OperationId::new(100).unwrap()),
            AcceptedObligationOwner::Edge(semantic_vocabulary::EdgeId::new(100).unwrap()),
            AcceptedObligationOwner::Terminator(semantic_vocabulary::BlockId::new(100).unwrap()),
        ];
        let receiving = SourceCheckedScalarReceiving {
            value: semantic_vocabulary::ValueId::new(5).unwrap(),
            restriction: terminal_psi::StructuralFieldType::Scalar(
                semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            ),
        };
        for owner in owners {
            assert_eq!(
                accepted_obligation_fact_identity(
                    psi,
                    bundle,
                    machine,
                    owner,
                    obligation,
                    &proposition,
                    None,
                ),
                reference_contiguous_identity(
                    psi,
                    bundle,
                    machine,
                    owner,
                    obligation,
                    &proposition,
                    None,
                )
            );
            assert_eq!(
                accepted_obligation_fact_identity(
                    psi,
                    bundle,
                    machine,
                    owner,
                    obligation,
                    &proposition,
                    Some(&receiving),
                ),
                reference_contiguous_identity(
                    psi,
                    bundle,
                    machine,
                    owner,
                    obligation,
                    &proposition,
                    Some(&receiving),
                )
            );
        }
    }
}
