//! Content-addressed behavior-exclusion receipts, saved-publication checks,
//! and replacement-envelope checks.
//!
//! Verification always re-checks the saved Psi module, execution scope,
//! provider closure, and reviewed mechanisms from scratch rather than trusting
//! a producer claim or cached receipt.

use crate::closure::VerifiedComponentBoundaryExclusion;
use crate::{BehaviorExclusion, BehaviorExclusions};
use build_model::behavior_exclusions::{
    PublishedBehaviorExclusion, PublishedBehaviorExclusionKind,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::{CrashCause, MachineId, TerminalAuthorityClass};
use terminal_authority_receipts::TerminalAuthorityClosureReviewReceipt;
use terminal_codec::CanonicalTerminalArtifact;
use terminal_psi::{TerminalModule, TerminalPsiIdentity};
use wire::digest_encoder::DomainDigestEncoder;

pub const BEHAVIOR_EXCLUSION_SCHEMA_V1: u32 = 1;

const RECEIPT_DIGEST_DOMAIN: &[u8] = b"omega.behavior-exclusion-receipt.v1";

/// Sorted, deduplicated exclusion policy using portable service identities so
/// separate artifacts and replacements can compare policies directly.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct CanonicalBehaviorExclusionSet {
    crash_causes: Vec<CrashCause>,
    service_identities: Vec<String>,
    physical_authority_classes: Vec<TerminalAuthorityClass>,
}

impl CanonicalBehaviorExclusionSet {
    pub fn from_parts(
        mut crash_causes: Vec<CrashCause>,
        mut service_identities: Vec<String>,
        mut physical_authority_classes: Vec<TerminalAuthorityClass>,
    ) -> Self {
        if crash_causes.len() > 1 {
            crash_causes.sort_unstable();
            crash_causes.dedup();
        }
        if service_identities.len() > 1 {
            service_identities.sort_unstable();
            service_identities.dedup();
        }
        if physical_authority_classes.len() > 1 {
            physical_authority_classes.sort_unstable();
            physical_authority_classes.dedup();
        }
        Self {
            crash_causes,
            service_identities,
            physical_authority_classes,
        }
    }

    pub fn from_published(requests: &[PublishedBehaviorExclusion]) -> Self {
        let mut crash_causes = Vec::new();
        let mut service_identities = Vec::new();
        let mut physical_authority_classes = Vec::new();
        for row in requests {
            match &row.kind {
                PublishedBehaviorExclusionKind::CrashCause(cause) => crash_causes.push(*cause),
                PublishedBehaviorExclusionKind::Service(identity) => {
                    service_identities.push(identity.clone());
                }
                PublishedBehaviorExclusionKind::PhysicalAuthorityClass(class) => {
                    physical_authority_classes.push(*class);
                }
            }
        }
        Self::from_parts(crash_causes, service_identities, physical_authority_classes)
    }

    pub fn from_behavior_exclusions(
        exclusions: &BehaviorExclusions,
        module: &TerminalModule,
    ) -> Result<Self, Vec<Diagnostic>> {
        let mut service_identities = Vec::with_capacity(
            exclusions.services().len() + exclusions.absent_service_identities().len(),
        );
        for &service in exclusions.services() {
            let identity =
                module
                    .service(service)
                    .and_then(|declaration| module.identities.text(declaration.identity))
                    .filter(|text| !text.is_empty())
                    .ok_or_else(|| {
                        vec![Diagnostic::error(format!(
                        "excluded service {service} has no canonical identity in the Psi module"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]
                    })?;
            service_identities.push(identity.to_owned());
        }
        service_identities.extend(exclusions.absent_service_identities().iter().cloned());
        Ok(Self::from_parts(
            exclusions.crash_causes().to_vec(),
            service_identities,
            exclusions.physical_authority_classes().to_vec(),
        ))
    }

    pub fn is_empty(&self) -> bool {
        self.crash_causes.is_empty()
            && self.service_identities.is_empty()
            && self.physical_authority_classes.is_empty()
    }

    pub fn crash_causes(&self) -> &[CrashCause] {
        &self.crash_causes
    }

    pub fn service_identities(&self) -> &[String] {
        &self.service_identities
    }

    pub fn physical_authority_classes(&self) -> &[TerminalAuthorityClass] {
        &self.physical_authority_classes
    }

    /// True iff every exclusion in `required` is also enforced by `self`.
    pub fn covers(&self, required: &Self) -> bool {
        required
            .crash_causes
            .iter()
            .all(|cause| self.crash_causes.binary_search(cause).is_ok())
            && required
                .service_identities
                .iter()
                .all(|identity| self.service_identities.binary_search(identity).is_ok())
            && required
                .physical_authority_classes
                .iter()
                .all(|class| self.physical_authority_classes.binary_search(class).is_ok())
    }

    /// True iff every semantic exclusion (crash causes and services) in `required` is covered.
    pub fn covers_semantic(&self, required: &Self) -> bool {
        required
            .crash_causes
            .iter()
            .all(|cause| self.crash_causes.binary_search(cause).is_ok())
            && required
                .service_identities
                .iter()
                .all(|identity| self.service_identities.binary_search(identity).is_ok())
    }

    pub fn union(&self, other: &Self) -> Self {
        let mut crash_causes = self.crash_causes.clone();
        crash_causes.extend_from_slice(&other.crash_causes);
        let mut service_identities = self.service_identities.clone();
        service_identities.extend(other.service_identities.iter().cloned());
        let mut physical_authority_classes = self.physical_authority_classes.clone();
        physical_authority_classes.extend_from_slice(&other.physical_authority_classes);
        Self::from_parts(crash_causes, service_identities, physical_authority_classes)
    }

    /// Resolves this policy against `module`. When `allow_absent_services` is
    /// false, every excluded service must match one declaration; when true,
    /// missing services are kept as verified-absent while ambiguous ones fail.
    pub fn resolve_in_module(
        &self,
        module: &TerminalModule,
        allow_absent_services: bool,
    ) -> Result<BehaviorExclusions, Vec<Diagnostic>> {
        let mut selections = Vec::new();
        let mut absent = Vec::new();
        for &cause in &self.crash_causes {
            selections.push(BehaviorExclusion::CrashCause(cause));
        }
        for &class in &self.physical_authority_classes {
            selections.push(BehaviorExclusion::PhysicalAuthorityClass(class));
        }
        let services_by_identity =
            if self.service_identities.len() > 1 && module.interfaces.services.len() > 8 {
                let mut rows: Vec<(&str, _)> = module
                    .interfaces
                    .services
                    .iter()
                    .filter_map(|service| {
                        module
                            .identities
                            .text(service.identity)
                            .map(|text| (text, service.id))
                    })
                    .collect();
                rows.sort_unstable_by_key(|&(text, _)| text);
                Some(rows)
            } else {
                None
            };
        for identity in &self.service_identities {
            let resolved = if let Some(rows) = &services_by_identity {
                let start = rows.partition_point(|&(text, _)| text < identity.as_str());
                let first = rows
                    .get(start)
                    .filter(|&&(text, _)| text == identity.as_str())
                    .map(|&(_, id)| id);
                let second = rows
                    .get(start + 1)
                    .filter(|&&(text, _)| text == identity.as_str())
                    .map(|&(_, id)| id);
                (first, second)
            } else {
                let mut matches = module
                    .interfaces
                    .services
                    .iter()
                    .filter(|service| module.identities.text(service.identity) == Some(identity))
                    .map(|service| service.id);
                (matches.next(), matches.next())
            };
            match resolved {
                (Some(service_id), None) => selections.push(BehaviorExclusion::Service(service_id)),
                (Some(_), Some(_)) => {
                    return Err(vec![Diagnostic::error(format!(
                        "excluded service `{identity}` has ambiguous declarations in the selected Psi artifact"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]);
                }
                (None, _) if allow_absent_services => {
                    absent.push(identity.clone());
                }
                (None, _) => {
                    return Err(vec![Diagnostic::error(format!(
                        "excluded service `{identity}` has no declaration in the selected Psi artifact"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]);
                }
            }
        }
        Ok(BehaviorExclusions::from_selections_and_absent_services(
            selections, absent,
        ))
    }
}

/// Content-addressed receipt binding a verified exclusion policy to the exact
/// artifact, Psi module, scope, provider closure, authority review, and
/// optional native build identity.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BehaviorExclusionReceipt {
    schema: u32,
    artifact_identity: [u8; 32],
    terminal_psi: TerminalPsiIdentity,
    target: String,
    entry: MachineId,
    selected_machines: Vec<MachineId>,
    selected_provider_closure: [u8; 32],
    terminal_authority_closure_review: [u8; 32],
    realization_identity: Option<[u8; 32]>,
    exclusions: CanonicalBehaviorExclusionSet,
    evidence_digest: [u8; 32],
}

impl BehaviorExclusionReceipt {
    #[allow(clippy::too_many_arguments)]
    fn seal(
        artifact_identity: [u8; 32],
        terminal_psi: TerminalPsiIdentity,
        target: String,
        entry: MachineId,
        mut selected_machines: Vec<MachineId>,
        selected_provider_closure: [u8; 32],
        terminal_authority_closure_review: [u8; 32],
        realization_identity: Option<[u8; 32]>,
        exclusions: CanonicalBehaviorExclusionSet,
    ) -> Self {
        if selected_machines.len() > 1 {
            selected_machines.sort_unstable();
            selected_machines.dedup();
        }
        let schema = BEHAVIOR_EXCLUSION_SCHEMA_V1;
        let evidence_digest = compute_receipt_digest(
            schema,
            &artifact_identity,
            terminal_psi,
            &target,
            entry,
            &selected_machines,
            &selected_provider_closure,
            &terminal_authority_closure_review,
            realization_identity.as_ref(),
            &exclusions,
        );
        Self {
            schema,
            artifact_identity,
            terminal_psi,
            target,
            entry,
            selected_machines,
            selected_provider_closure,
            terminal_authority_closure_review,
            realization_identity,
            exclusions,
            evidence_digest,
        }
    }

    pub const fn schema(&self) -> u32 {
        self.schema
    }

    pub const fn artifact_identity(&self) -> &[u8; 32] {
        &self.artifact_identity
    }

    pub const fn terminal_psi(&self) -> TerminalPsiIdentity {
        self.terminal_psi
    }

    pub fn target(&self) -> &str {
        &self.target
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub fn selected_machines(&self) -> &[MachineId] {
        &self.selected_machines
    }

    pub const fn selected_provider_closure(&self) -> &[u8; 32] {
        &self.selected_provider_closure
    }

    pub const fn terminal_authority_closure_review(&self) -> &[u8; 32] {
        &self.terminal_authority_closure_review
    }

    pub const fn realization_identity(&self) -> Option<&[u8; 32]> {
        self.realization_identity.as_ref()
    }

    pub const fn exclusions(&self) -> &CanonicalBehaviorExclusionSet {
        &self.exclusions
    }

    pub const fn evidence_digest(&self) -> &[u8; 32] {
        &self.evidence_digest
    }

    /// Re-seals this receipt with a specific native build identity.
    pub fn with_realization_identity(self, realization_identity: [u8; 32]) -> Self {
        Self::seal(
            self.artifact_identity,
            self.terminal_psi,
            self.target,
            self.entry,
            self.selected_machines,
            self.selected_provider_closure,
            self.terminal_authority_closure_review,
            Some(realization_identity),
            self.exclusions,
        )
    }

    pub fn verify_integrity(&self) -> Result<(), Vec<Diagnostic>> {
        if self.schema != BEHAVIOR_EXCLUSION_SCHEMA_V1 {
            return Err(vec![
                Diagnostic::error(format!(
                    "behavior exclusion receipt schema {} is unsupported; expected {}",
                    self.schema, BEHAVIOR_EXCLUSION_SCHEMA_V1
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
            ]);
        }
        let expected = compute_receipt_digest(
            self.schema,
            &self.artifact_identity,
            self.terminal_psi,
            &self.target,
            self.entry,
            &self.selected_machines,
            &self.selected_provider_closure,
            &self.terminal_authority_closure_review,
            self.realization_identity.as_ref(),
            &self.exclusions,
        );
        if self.evidence_digest != expected {
            return Err(vec![
                Diagnostic::error(
                    "behavior exclusion receipt digest does not match its retained fields",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
            ]);
        }
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn compute_receipt_digest(
    schema: u32,
    artifact_identity: &[u8; 32],
    terminal_psi: TerminalPsiIdentity,
    target: &str,
    entry: MachineId,
    selected_machines: &[MachineId],
    selected_provider_closure: &[u8; 32],
    terminal_authority_closure_review: &[u8; 32],
    realization_identity: Option<&[u8; 32]>,
    exclusions: &CanonicalBehaviorExclusionSet,
) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(RECEIPT_DIGEST_DOMAIN);
    digest.u32(schema);
    digest.raw(artifact_identity);
    digest.u32(u32::from(terminal_psi.vocabulary_marker.get()));
    digest.raw(terminal_psi.program_fingerprint.as_bytes());
    digest.string(target);
    digest.u64(entry.get());
    digest.u64(selected_machines.len() as u64);
    for machine in selected_machines {
        digest.u64(machine.get());
    }
    digest.raw(selected_provider_closure);
    digest.raw(terminal_authority_closure_review);
    match realization_identity {
        Some(id) => {
            digest.raw(&[1]);
            digest.raw(id);
        }
        None => digest.raw(&[0]),
    }
    digest.u64(exclusions.crash_causes().len() as u64);
    for cause in exclusions.crash_causes() {
        digest.raw(&[match cause {
            CrashCause::Trap => 1,
            CrashCause::Abort => 2,
        }]);
    }
    digest.u64(exclusions.service_identities().len() as u64);
    for identity in exclusions.service_identities() {
        digest.string(identity);
    }
    digest.u64(exclusions.physical_authority_classes().len() as u64);
    for class in exclusions.physical_authority_classes() {
        digest.raw(&[class.canonical_tag()]);
    }
    digest.finish()
}

/// Inputs needed to check behavior exclusions against one artifact, scope,
/// provider closure, and authority closure review.
pub struct BehaviorExclusionVerificationInputs<'a> {
    pub artifact: &'a CanonicalTerminalArtifact,
    pub entry: MachineId,
    pub selected_machines: Option<&'a [MachineId]>,
    pub providers: &'a build_providers::selections::SelectedProviderPlanFacts,
    pub closure_review: &'a TerminalAuthorityClosureReviewReceipt,
    pub profile: target::TargetProfile,
    pub verified_components: &'a [VerifiedComponentBoundaryExclusion<'a>],
    pub realization_identity: Option<[u8; 32]>,
}

/// Main entry point: checks semantic exclusions, physical authority exclusions,
/// and review ownership, then returns a sealed receipt bound to all inputs.
pub fn verify_behavior_exclusions(
    inputs: &BehaviorExclusionVerificationInputs<'_>,
    exclusions: &BehaviorExclusions,
) -> Result<BehaviorExclusionReceipt, Vec<Diagnostic>> {
    let artifact_identity = *inputs.artifact.manifest().identity().as_bytes();
    let provider_closure = *inputs.providers.identity_digest().as_bytes();
    if inputs.closure_review.terminal_artifact_identity() != artifact_identity
        || inputs.closure_review.target() != inputs.profile.native_target()
        || *inputs.closure_review.selected_provider_closure().as_bytes() != provider_closure
    {
        return Err(vec![Diagnostic::error(
            "physical authority closure review belongs to another artifact, target, or selected provider closure",
        ).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]);
    }
    let module = inputs.artifact.semantic_module();
    let reconstructed_psi = inputs.artifact.view().identity();
    if reconstructed_psi != inputs.artifact.manifest().semantic() {
        return Err(vec![
            Diagnostic::error("saved Psi semantic subject differs from its manifest identity")
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    let target = inputs.profile.target_name();
    exclusions.validate_semantic_scope_with_components(
        module,
        inputs.entry,
        inputs.selected_machines,
        inputs.providers,
        target,
        inputs.verified_components,
    )?;
    exclusions.validate_physical_authority_closure(inputs.closure_review)?;
    let canonical = CanonicalBehaviorExclusionSet::from_behavior_exclusions(exclusions, module)?;
    let selected_machines = match inputs.selected_machines {
        Some(machines) => machines.to_vec(),
        None => module.machines.iter().map(|machine| machine.id).collect(),
    };
    Ok(BehaviorExclusionReceipt::seal(
        artifact_identity,
        reconstructed_psi,
        target.to_owned(),
        inputs.entry,
        selected_machines,
        provider_closure,
        inputs.closure_review.identity(),
        inputs.realization_identity,
        canonical,
    ))
}

/// Re-checks a saved publication from scratch before accepting its claimed
/// exclusion receipt, rejecting stale inputs, weaker policies, or tampering.
pub fn verify_saved_publication_exclusions(
    inputs: &BehaviorExclusionVerificationInputs<'_>,
    claimed: &BehaviorExclusionReceipt,
    required: &CanonicalBehaviorExclusionSet,
) -> Result<BehaviorExclusionReceipt, Vec<Diagnostic>> {
    claimed.verify_integrity()?;
    let artifact_identity = *inputs.artifact.manifest().identity().as_bytes();
    if claimed.artifact_identity != artifact_identity {
        return Err(vec![
            Diagnostic::error(
                "stale behavior exclusion receipt: saved publication artifact identity differs",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    let reconstructed_psi = inputs.artifact.view().identity();
    if claimed.terminal_psi != reconstructed_psi {
        return Err(vec![
            Diagnostic::error(
                "stale behavior exclusion receipt: saved publication semantic subject differs",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    if claimed.target != inputs.profile.target_name() {
        return Err(vec![
            Diagnostic::error("stale behavior exclusion receipt: deployment target differs")
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    if claimed.entry != inputs.entry {
        return Err(vec![
            Diagnostic::error("stale behavior exclusion receipt: selected entry differs")
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    let expected_scope =
        canonical_scope(inputs.artifact.semantic_module(), inputs.selected_machines);
    if claimed.selected_machines != expected_scope {
        return Err(vec![
            Diagnostic::error("stale behavior exclusion receipt: selected execution scope differs")
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    if claimed.selected_provider_closure != *inputs.providers.identity_digest().as_bytes() {
        return Err(vec![
            Diagnostic::error(
                "stale behavior exclusion receipt: selected provider closure differs",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    if claimed.terminal_authority_closure_review != inputs.closure_review.identity() {
        return Err(vec![
            Diagnostic::error(
                "stale behavior exclusion receipt: physical authority closure review differs",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    if claimed.realization_identity != inputs.realization_identity {
        return Err(vec![
            Diagnostic::error("stale behavior exclusion receipt: realization identity differs")
                .with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid),
        ]);
    }
    if !claimed.exclusions.covers(required) {
        return Err(vec![Diagnostic::error(
            "behavior exclusion receipt covers a weaker policy than the receiving composition requires",
        ).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]);
    }
    // `claimed.exclusions` already covers every item in `required`.
    let resolved = claimed
        .exclusions
        .resolve_in_module(inputs.artifact.semantic_module(), false)?;
    verify_behavior_exclusions(inputs, &resolved)
}

/// Checks a replacement candidate against an accepted installation's receipt,
/// rejecting target changes, weaker policies, stale receipts, or violations.
pub fn verify_replacement_under_envelope(
    accepted_envelope: &BehaviorExclusionReceipt,
    candidate: &BehaviorExclusionVerificationInputs<'_>,
    candidate_claimed: Option<&BehaviorExclusionReceipt>,
) -> Result<BehaviorExclusionReceipt, Vec<Diagnostic>> {
    accepted_envelope.verify_integrity()?;
    if candidate.profile.target_name() != accepted_envelope.target {
        return Err(
            vec![Diagnostic::error(
            "replacement candidate targets a different deployment than the accepted installation",
        ).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)],
        );
    }
    if let Some(claimed) = candidate_claimed {
        return verify_saved_publication_exclusions(
            candidate,
            claimed,
            &accepted_envelope.exclusions,
        );
    }
    let resolved = accepted_envelope
        .exclusions
        .resolve_in_module(candidate.artifact.semantic_module(), true)?;
    verify_behavior_exclusions(candidate, &resolved)
}

fn canonical_scope(module: &TerminalModule, selected: Option<&[MachineId]>) -> Vec<MachineId> {
    let mut scope = match selected {
        Some(machines) => machines.to_vec(),
        None => module.machines.iter().map(|machine| machine.id).collect(),
    };
    if scope.len() > 1 {
        scope.sort_unstable();
        scope.dedup();
    }
    scope
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, ContractId, EdgeId};
    use terminal_authority_receipts::{
        TerminalAuthorityClosureReviewReceipt, TerminalAuthorityPolicyIdentity,
    };
    use terminal_psi::{
        Block, MachineContract, TerminalIdentityTable, TerminalMachine, Terminator,
        UnoptimizedMachineBehavior,
    };

    fn artifact_with_bodies(entry_traps: bool, dormant_traps: bool) -> CanonicalTerminalArtifact {
        let entry = MachineId::new(1).unwrap();
        let dormant = MachineId::new(2).unwrap();
        let block = BlockId::new(1).unwrap();
        let edge = EdgeId::new(1).unwrap();
        let terminator = |traps| {
            if traps {
                Terminator::Crash {
                    edge,
                    cause: CrashCause::Trap,
                    site_guard: Vec::new(),
                    frontier_lower_bound: Vec::new(),
                }
            } else {
                Terminator::ReturnUnit {
                    edge,
                    cleanup_actions: Vec::new(),
                }
            }
        };
        let machine = |id, traps| TerminalMachine {
            call_formations: Vec::new(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Vec::new(),
            block_entry_claims: Vec::new(),
            loan_completions: Vec::new(),
            content_identity_reshuffles: Vec::new(),
            content_partition_compositions: Vec::new(),
            entry: block,
            blocks: vec![Block::plain(block, Vec::new(), terminator(traps))],
            contract: MachineContract::empty(ContractId::new(1).unwrap()),
        };
        let mut module = TerminalModule::for_entry(entry);
        module.machines = vec![machine(entry, entry_traps), machine(dormant, dormant_traps)];
        module.execution.unoptimized_behavior = module
            .machines
            .iter()
            .map(UnoptimizedMachineBehavior::capture)
            .collect();
        let psi = terminal_codec::terminal_psi_identity(&module).unwrap();
        let optimization =
            terminal_codec::PsiOptimizationExecutionRecord::new(Default::default(), psi, psi)
                .unwrap();
        CanonicalTerminalArtifact::from_parts(module, optimization, None).unwrap()
    }

    fn closure_review_for(
        artifact: &CanonicalTerminalArtifact,
        providers: &build_providers::selections::SelectedProviderPlanFacts,
        profile: target::TargetProfile,
    ) -> TerminalAuthorityClosureReviewReceipt {
        TerminalAuthorityClosureReviewReceipt::from_reviewed_leaves(
            *artifact.manifest().identity().as_bytes(),
            profile.native_target(),
            providers.identity_digest(),
            TerminalAuthorityPolicyIdentity::from_parts(1, [7; 32]),
            None,
            Vec::new(),
            &TerminalIdentityTable::default(),
        )
        .unwrap()
    }

    #[test]
    fn saved_publication_verification_rejects_stale_inputs_tampered_receipts_and_weaker_policies() {
        let entry = MachineId::new(1).unwrap();
        let dormant = MachineId::new(2).unwrap();
        let profile = target::TargetProfile::LinuxX64;
        let providers = build_providers::selections::SelectedProviderPlanFacts::default();
        let clean = artifact_with_bodies(false, true);
        let review = closure_review_for(&clean, &providers, profile);
        let scope = [entry];
        let trap_only =
            BehaviorExclusions::from_selections([BehaviorExclusion::CrashCause(CrashCause::Trap)]);
        let inputs = BehaviorExclusionVerificationInputs {
            artifact: &clean,
            entry,
            selected_machines: Some(&scope),
            providers: &providers,
            closure_review: &review,
            profile,
            verified_components: &[],
            realization_identity: Some([0xAA; 32]),
        };

        // Dormant trapping body is outside the selected scope; receipt verifies cleanly.
        let receipt = verify_behavior_exclusions(&inputs, &trap_only).unwrap();
        let required_trap =
            CanonicalBehaviorExclusionSet::from_parts(vec![CrashCause::Trap], vec![], vec![]);
        assert_eq!(
            verify_saved_publication_exclusions(&inputs, &receipt, &required_trap).unwrap(),
            receipt
        );

        // Tampered digest rejects.
        let mut tampered = receipt.clone();
        tampered.evidence_digest[0] ^= 1;
        assert!(
            verify_saved_publication_exclusions(&inputs, &tampered, &required_trap).unwrap_err()[0]
                .message
                .contains("digest does not match")
        );

        // Unsupported schema rejects.
        let mut bad_schema = receipt.clone();
        bad_schema.schema = 99;
        assert!(
            verify_saved_publication_exclusions(&inputs, &bad_schema, &required_trap).unwrap_err()
                [0]
            .message
            .contains("schema 99 is unsupported")
        );

        // Stale scope (including the dormant machine) rejects.
        let widened_scope = [entry, dormant];
        let stale_scope = BehaviorExclusionVerificationInputs {
            selected_machines: Some(&widened_scope),
            ..inputs
        };
        assert!(
            verify_saved_publication_exclusions(&stale_scope, &receipt, &required_trap)
                .unwrap_err()[0]
                .message
                .contains("selected execution scope differs")
        );

        // Stale entry rejects.
        let stale_entry = BehaviorExclusionVerificationInputs {
            entry: dormant,
            ..inputs
        };
        assert!(
            verify_saved_publication_exclusions(&stale_entry, &receipt, &required_trap)
                .unwrap_err()[0]
                .message
                .contains("selected entry differs")
        );

        // Stale realization identity rejects.
        let stale_realization = BehaviorExclusionVerificationInputs {
            realization_identity: Some([0xBB; 32]),
            ..inputs
        };
        assert!(
            verify_saved_publication_exclusions(&stale_realization, &receipt, &required_trap)
                .unwrap_err()[0]
                .message
                .contains("realization identity differs")
        );

        // Stale artifact substituted for a violating saved publication rejects.
        let violating = artifact_with_bodies(true, false);
        let violating_review = closure_review_for(&violating, &providers, profile);
        let violating_inputs = BehaviorExclusionVerificationInputs {
            artifact: &violating,
            closure_review: &violating_review,
            ..inputs
        };
        assert!(
            verify_saved_publication_exclusions(&violating_inputs, &receipt, &required_trap)
                .unwrap_err()[0]
                .message
                .contains("artifact identity differs")
        );

        // Independent re-verification catches even a forged receipt for a violating artifact.
        let forged_for_violating = BehaviorExclusionReceipt::seal(
            *violating.manifest().identity().as_bytes(),
            violating.manifest().semantic(),
            profile.target_name().to_owned(),
            entry,
            vec![entry],
            *providers.identity_digest().as_bytes(),
            violating_review.identity(),
            Some([0xAA; 32]),
            required_trap.clone(),
        );
        assert!(
            verify_saved_publication_exclusions(
                &violating_inputs,
                &forged_for_violating,
                &required_trap,
            )
            .unwrap_err()[0]
                .message
                .contains("behavior exclusion violated: crash cause Trap is reachable")
        );

        // Weaker receipt (Trap only) rejects when the consumer requires Trap + Abort.
        let stricter = CanonicalBehaviorExclusionSet::from_parts(
            vec![CrashCause::Trap, CrashCause::Abort],
            vec![],
            vec![],
        );
        assert!(
            verify_saved_publication_exclusions(&inputs, &receipt, &stricter).unwrap_err()[0]
                .message
                .contains("weaker policy")
        );
    }

    #[test]
    fn replacement_under_envelope_accepts_clean_candidate_and_refuses_violations_and_target_drift()
    {
        let entry = MachineId::new(1).unwrap();
        let profile = target::TargetProfile::LinuxX64;
        let providers = build_providers::selections::SelectedProviderPlanFacts::default();
        let scope = [entry];
        let trap_only =
            BehaviorExclusions::from_selections([BehaviorExclusion::CrashCause(CrashCause::Trap)]);

        let accepted_artifact = artifact_with_bodies(false, false);
        let accepted_review = closure_review_for(&accepted_artifact, &providers, profile);
        let accepted_inputs = BehaviorExclusionVerificationInputs {
            artifact: &accepted_artifact,
            entry,
            selected_machines: Some(&scope),
            providers: &providers,
            closure_review: &accepted_review,
            profile,
            verified_components: &[],
            realization_identity: Some([0x11; 32]),
        };
        let envelope = verify_behavior_exclusions(&accepted_inputs, &trap_only).unwrap();

        // Clean replacement with a dormant trapping body still satisfies the envelope.
        let clean_replacement = artifact_with_bodies(false, true);
        let clean_review = closure_review_for(&clean_replacement, &providers, profile);
        let clean_candidate = BehaviorExclusionVerificationInputs {
            artifact: &clean_replacement,
            entry,
            selected_machines: Some(&scope),
            providers: &providers,
            closure_review: &clean_review,
            profile,
            verified_components: &[],
            realization_identity: Some([0x22; 32]),
        };
        let replaced =
            verify_replacement_under_envelope(&envelope, &clean_candidate, None).unwrap();
        assert_eq!(
            replaced.artifact_identity(),
            clean_replacement.manifest().identity().as_bytes()
        );
        assert!(replaced.exclusions().covers(envelope.exclusions()));

        // Replacement that introduces Trap in its entry is refused under the envelope.
        let trapping_replacement = artifact_with_bodies(true, false);
        let trapping_review = closure_review_for(&trapping_replacement, &providers, profile);
        let trapping_candidate = BehaviorExclusionVerificationInputs {
            artifact: &trapping_replacement,
            entry,
            selected_machines: Some(&scope),
            providers: &providers,
            closure_review: &trapping_review,
            profile,
            verified_components: &[],
            realization_identity: Some([0x33; 32]),
        };
        assert!(
            verify_replacement_under_envelope(&envelope, &trapping_candidate, None).unwrap_err()[0]
                .message
                .contains("behavior exclusion violated: crash cause Trap is reachable")
        );

        // Replacement targeting a different deployment is refused.
        let arm64 = target::TargetProfile::LinuxArm64;
        let arm64_review = closure_review_for(&clean_replacement, &providers, arm64);
        let wrong_target = BehaviorExclusionVerificationInputs {
            profile: arm64,
            closure_review: &arm64_review,
            ..clean_candidate
        };
        assert!(
            verify_replacement_under_envelope(&envelope, &wrong_target, None).unwrap_err()[0]
                .message
                .contains("different deployment")
        );
    }
}
