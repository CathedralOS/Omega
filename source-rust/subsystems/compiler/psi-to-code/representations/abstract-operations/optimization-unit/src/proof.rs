// We manage verifier-admitted proof custody (`RuntimeEvidenceCatalog`,
// `AcceptedObligationFact`) and the one-time attachment and validation
// routines that bind verified Terminal module context into a
// `PsiOptimizationUnit`.

use terminal_psi::{
    CheckedMachineDeclaration, EvidenceContractLane, EvidenceTermDeclaration, ProofOutputCall,
    PropositionApplicationIdentity, TerminalModule,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RuntimeEvidenceCatalog {
    psi: TerminalPsiIdentity, // Verified module identity this catalog was extracted from; must match `unit.psi`.
    declarations: Vec<(MachineId, Option<CheckedMachineDeclaration>)>,
    callables: terminal_psi::TerminalCallableCatalog,
    proposition_declarations: Vec<terminal_psi::PropositionDeclaration>,
    applications: Vec<PropositionApplicationIdentity>,
    terms: Vec<EvidenceTermDeclaration>,
    lanes: Vec<EvidenceContractLane>,
    calls: Vec<ProofOutputCall>,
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

fn source_owned_cleanups(module: &TerminalModule) -> Vec<SourceOwnedCleanupInvocation> {
    let mut rows = Vec::new();
    for machine in &module.machines {
        for block in &machine.blocks {
            for (edge, actions) in block.terminator.cleanup_rosters() {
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
        }
    }
    if rows.len() > 1 && !rows.is_sorted_by_key(|row| (row.machine, row.edge, row.action_ordinal)) {
        rows.sort_unstable_by_key(|row| (row.machine, row.edge, row.action_ordinal));
    }
    rows
}
impl RuntimeEvidenceCatalog {
    pub(crate) fn from_verified_module(psi: TerminalPsiIdentity, module: &TerminalModule) -> Self {
        Self {
            psi,
            callables: module.execution.callables.clone(),
            declarations: module
                .machines
                .iter()
                .map(|machine| (machine.id, machine.declaration.clone()))
                .collect(),
            proposition_declarations: module.proofs.proposition_declarations.clone(),
            applications: module.proofs.proposition_applications.clone(),
            terms: module.proofs.evidence_terms.clone(),
            lanes: module.proofs.evidence_contract_lanes.clone(),
            calls: module.proofs.proof_output_calls.clone(),
            owned_cleanups: source_owned_cleanups(module),
        }
    }
    pub fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }
    pub fn callables(&self) -> &terminal_psi::TerminalCallableCatalog {
        &self.callables
    }
    pub fn declarations(&self) -> &[(MachineId, Option<CheckedMachineDeclaration>)] {
        &self.declarations
    }
    pub fn proposition_declarations(&self) -> &[terminal_psi::PropositionDeclaration] {
        &self.proposition_declarations
    }
    pub fn applications(&self) -> &[PropositionApplicationIdentity] {
        &self.applications
    }
    pub fn terms(&self) -> &[EvidenceTermDeclaration] {
        &self.terms
    }
    pub fn lanes(&self) -> &[EvidenceContractLane] {
        &self.lanes
    }
    pub fn calls(&self) -> &[ProofOutputCall] {
        &self.calls
    }
    pub fn owned_cleanups(&self) -> &[SourceOwnedCleanupInvocation] {
        &self.owned_cleanups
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
    module: &TerminalModule,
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
    if catalog.psi != expected
        || catalog.callables != module.execution.callables
        || catalog.declarations.len() != module.machines.len()
        || !catalog
            .declarations
            .iter()
            .map(|(machine, declaration)| (*machine, declaration))
            .eq(module
                .machines
                .iter()
                .map(|machine| (machine.id, &machine.declaration)))
        || catalog.proposition_declarations != module.proofs.proposition_declarations
        || catalog.applications != module.proofs.proposition_applications
        || catalog.terms != module.proofs.evidence_terms
        || catalog.lanes != module.proofs.evidence_contract_lanes
        || catalog.calls != module.proofs.proof_output_calls
        || catalog.owned_cleanups != source_owned_cleanups(module)
    {
        return Err("optimizer runtime evidence catalog differs from admitted Terminal source");
    }
    validate_owned_cleanup_evidence(unit)?;
    for function in &unit.functions {
        let source = module
            .machine(function.machine)
            .ok_or("runtime evidence function has no verified source declaration")?;
        if function.verified_contract.as_ref() != Some(&source.contract)
            || !function.evidence_contract_lanes.iter().eq(module
                .proofs
                .evidence_contract_lanes
                .iter()
                .filter(|lane| {
                    lane.owner == terminal_psi::EvidenceCallableOwner::Machine(function.machine)
                }))
        {
            return Err("optimizer changed verified evidence contract custody");
        }
    }
    Ok(())
}

pub fn validate_owned_cleanup_evidence(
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
    for function in &unit.functions {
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
        RuntimeEvidenceCatalog::from_verified_module(unit.psi, module),
    ));
    unit.structural_domains = module.types.structural_domains.clone().into();
    unit.services = module.interfaces.services.clone().into();
    unit.root_service_reach = module.interfaces.root_service_reach.clone();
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
    let attach_function = |function: &mut super::PsiOptimizationFunction| -> Result<(), MachineId> {
        let source = module.machine(function.machine).ok_or(function.machine)?;
        function.structural_places = std::sync::Arc::from(source.structural_places.as_ref());
        function.content_entry_claims = source.content_entry_claims.clone();
        function.verified_contract = Some(source.contract.clone());
        let start = lanes_by_machine.partition_point(|&(machine, _)| machine < function.machine);
        let end = lanes_by_machine.partition_point(|&(machine, _)| machine <= function.machine);
        function.evidence_contract_lanes = lanes_by_machine[start..end]
            .iter()
            .map(|&(_, index)| module.proofs.evidence_contract_lanes[index].clone())
            .collect();
        function.declared_service_reach = source.declared_service_reach.clone().unwrap_or_default();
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
    mut unit: super::PsiOptimizationUnit,
    mut facts: Vec<AcceptedObligationFact>,
) -> Result<super::PsiOptimizationUnit, AcceptedObligationFactIndexError> {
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
    unit.identity = super::recompute_psi_optimization_unit_identity(&unit);
    Ok(unit)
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
                semantic_vocabulary::ScalarType::Boolean,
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
