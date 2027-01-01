// Support module for behavior-exclusions: seals and re-verifies content-addressed
// behavior-exclusion receipts against saved publications and replacement policies.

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
    crash_causes: std::sync::Arc<[CrashCause]>, // Strictly sorted and deduplicated.
    service_identities: std::sync::Arc<[std::sync::Arc<str>]>, // Strictly sorted and deduplicated canonical service names.
    physical_authority_classes: std::sync::Arc<[TerminalAuthorityClass]>, // Strictly sorted and deduplicated.
}

impl CanonicalBehaviorExclusionSet {
    pub fn from_parts(
        mut crash_causes: Vec<CrashCause>,
        mut service_identities: Vec<std::sync::Arc<str>>,
        mut physical_authority_classes: Vec<TerminalAuthorityClass>,
    ) -> Self {
        crate::sort_and_dedup_strict(&mut crash_causes);
        crate::sort_and_dedup_strict(&mut service_identities);
        crate::sort_and_dedup_strict(&mut physical_authority_classes);
        Self {
            crash_causes: crash_causes.into(),
            service_identities: service_identities.into(),
            physical_authority_classes: physical_authority_classes.into(),
        }
    }

    pub fn from_published(requests: &[PublishedBehaviorExclusion]) -> Self {
        let mut crash_causes = Vec::new();
        let mut service_identities: Vec<std::sync::Arc<str>> = Vec::new();
        let mut physical_authority_classes = Vec::new();
        for row in requests {
            match &row.kind {
                PublishedBehaviorExclusionKind::CrashCause(cause) => crash_causes.push(*cause),
                PublishedBehaviorExclusionKind::Service(identity) => {
                    service_identities.push(std::sync::Arc::from(identity.as_ref()));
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
        let mut service_identities: Vec<std::sync::Arc<str>> = Vec::with_capacity(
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
            service_identities.push(std::sync::Arc::from(identity));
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

    pub fn service_identities(&self) -> &[std::sync::Arc<str>] {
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

    pub fn union(&self, other: &Self) -> Self {
        let mut crash_causes = self.crash_causes.to_vec();
        crate::union_sorted_dedup(&mut crash_causes, &other.crash_causes);
        let mut service_identities = self.service_identities.to_vec();
        crate::union_sorted_dedup(&mut service_identities, &other.service_identities);
        let mut physical_authority_classes = self.physical_authority_classes.to_vec();
        crate::union_sorted_dedup(
            &mut physical_authority_classes,
            &other.physical_authority_classes,
        );
        Self {
            crash_causes: crash_causes.into(),
            service_identities: service_identities.into(),
            physical_authority_classes: physical_authority_classes.into(),
        }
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
        for &cause in self.crash_causes.iter() {
            selections.push(BehaviorExclusion::CrashCause(cause));
        }
        for &class in self.physical_authority_classes.iter() {
            selections.push(BehaviorExclusion::PhysicalAuthorityClass(class));
        }
        let service_index = crate::ModuleServiceIndex::new(module, self.service_identities.len());
        for identity in self.service_identities.iter() {
            match service_index.lookup(identity) {
                crate::ServiceMatch::Unique(service_id) => {
                    selections.push(BehaviorExclusion::Service(service_id));
                }
                crate::ServiceMatch::Ambiguous => {
                    return Err(vec![Diagnostic::error(format!(
                        "excluded service `{identity}` has ambiguous declarations in the selected Psi artifact"
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::BehaviorExclusionInvalid)]);
                }
                crate::ServiceMatch::Missing if allow_absent_services => {
                    absent.push(std::sync::Arc::clone(identity));
                }
                crate::ServiceMatch::Missing => {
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
    schema: u32, // Must equal `BEHAVIOR_EXCLUSION_SCHEMA_V1`.
    artifact_identity: [u8; 32],
    terminal_psi: TerminalPsiIdentity,
    target: std::sync::Arc<str>,
    entry: MachineId,
    selected_machines: std::sync::Arc<[MachineId]>, // Sorted and deduplicated during `seal`.
    selected_provider_closure: [u8; 32],
    terminal_authority_closure_review: [u8; 32],
    realization_identity: Option<[u8; 32]>,
    exclusions: CanonicalBehaviorExclusionSet,
    evidence_digest: [u8; 32], // Domain-separated digest over all fields above.
}

impl BehaviorExclusionReceipt {
    fn seal(
        artifact_identity: [u8; 32],
        terminal_psi: TerminalPsiIdentity,
        target: impl Into<std::sync::Arc<str>>,
        entry: MachineId,
        mut selected_machines: Vec<MachineId>,
        selected_provider_closure: [u8; 32],
        terminal_authority_closure_review: [u8; 32],
        realization_identity: Option<[u8; 32]>,
        exclusions: CanonicalBehaviorExclusionSet,
    ) -> Self {
        let target: std::sync::Arc<str> = target.into();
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
            selected_machines: selected_machines.into(),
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
    pub fn with_realization_identity(mut self, realization_identity: [u8; 32]) -> Self {
        self.realization_identity = Some(realization_identity);
        self.evidence_digest = compute_receipt_digest(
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
        self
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

// @Volatile: field order and discriminant tags (1=Trap, 2=Abort, 0/1 option
// flag) are part of the content-addressed receipt format; any change here
// invalidates saved receipts and requires bumping `BEHAVIOR_EXCLUSION_SCHEMA_V1`.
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

type Check<'a> = &'a mut (dyn FnMut() + Send + 'a);
type JoinChecks = fn(Check<'_>, Check<'_>);

thread_local! {
 static JOIN_CHECKS: std::cell::Cell<JoinChecks> = std::cell::Cell::new(|left,right| {left();right();});
}

/// Supply the native scheduler across the verified input's synchronous scope
/// check. Restore the caller's scheduler on nested calls and unwinding.
pub fn with_exclusion_workers<Output>(join: JoinChecks, verify: impl FnOnce() -> Output) -> Output {
    struct Restore(JoinChecks);
    impl Drop for Restore {
        fn drop(&mut self) {
            JOIN_CHECKS.set(self.0);
        }
    }
    let _restore = Restore(JOIN_CHECKS.replace(join));
    verify()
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
    let mut semantic = None;
    let mut physical = None;
    JOIN_CHECKS.get()(
        &mut || {
            semantic = Some(exclusions.validate_semantic_scope_with_components(
                module,
                inputs.entry,
                inputs.selected_machines,
                inputs.providers,
                target,
                inputs.verified_components,
            ))
        },
        &mut || {
            let check = exclusions.validate_physical_authority_closure(inputs.closure_review);
            let canonical =
                CanonicalBehaviorExclusionSet::from_behavior_exclusions(exclusions, module);
            let selected_machines = match inputs.selected_machines {
                Some(machines) => machines.to_vec(),
                None => module.machines.iter().map(|machine| machine.id).collect(),
            };
            physical = Some((check, canonical, selected_machines));
        },
    );
    semantic.expect("semantic verification must run")?;
    let (check, canonical, selected_machines) = physical.expect("physical verification must run");
    check?;
    let canonical = canonical?;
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
    if claimed.target.as_ref() != inputs.profile.target_name() {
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
    if claimed.selected_machines.as_ref() != expected_scope.as_slice() {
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
                    cleanup_actions: Vec::new().into(),
                }
            }
        };
        let machine = |id, traps| TerminalMachine {
            call_formations: Default::default(),
            assembly_target_requirement: terminal_psi::RegisterTargetApplicability::Any,
            assembly_verbatim: false,
            id,
            attachment: None,
            ranked_scc: None,
            structural_places: Default::default(),
            block_entry_claims: Default::default(),
            loan_completions: Default::default(),
            content_identity_reshuffles: Default::default(),
            content_partition_compositions: Default::default(),
            entry: block,
            blocks: vec![Block::plain(block, Vec::new(), terminator(traps))].into(),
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
    fn canonical_service_names_keep_a_prefix_before_its_extensions() {
        let services: Vec<std::sync::Arc<str>> =
            vec!["read_all".into(), "read".into(), "read".into()];
        let policy = CanonicalBehaviorExclusionSet::from_parts(Vec::new(), services, Vec::new());
        assert_eq!(
            policy.service_identities(),
            [
                std::sync::Arc::from("read"),
                std::sync::Arc::from("read_all")
            ]
        );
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
        let parallel = with_exclusion_workers(
            |left, right| {
                std::thread::scope(|scope| {
                    let handle = scope.spawn(right);
                    left();
                    handle.join().unwrap();
                })
            },
            || verify_behavior_exclusions(&inputs, &trap_only),
        )
        .unwrap();
        assert_eq!(receipt, parallel);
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

        // Unsorted `selected_machines` still verifies when both machines are clean.
        let clean_both = artifact_with_bodies(false, false);
        let clean_both_review = closure_review_for(&clean_both, &providers, profile);
        let unsorted_scope = [dormant, entry];
        let unsorted_inputs = BehaviorExclusionVerificationInputs {
            artifact: &clean_both,
            selected_machines: Some(&unsorted_scope),
            closure_review: &clean_both_review,
            ..inputs
        };
        let unsorted_receipt = verify_behavior_exclusions(&unsorted_inputs, &trap_only).unwrap();
        assert_eq!(unsorted_receipt.selected_machines(), &[entry, dormant]);
        assert_eq!(
            verify_saved_publication_exclusions(
                &unsorted_inputs,
                &unsorted_receipt,
                &required_trap,
            )
            .unwrap(),
            unsorted_receipt
        );

        // A tampered component receipt must not discharge a boundary's crash contract.
        let mut consumer = clean_both.semantic_module().clone();
        let boundary_id = semantic_vocabulary::BoundaryMachineId::new(1).unwrap();
        let mut ids = std::mem::take(&mut consumer.identities).into_builder();
        let boundary_name = ids.intern("pkg::Component::run()");
        consumer.identities = ids.build();
        consumer
            .interfaces
            .boundary_machines
            .push(terminal_psi::BoundaryMachineDeclaration {
                id: boundary_id,
                declaration: None,
                numeric_intrinsic: None,
                role: terminal_psi::BoundaryDeclarationRole::Callable,
                kind: terminal_psi::BoundaryRequirementKind::Trait,
                completion: terminal_psi::BoundaryCompletion::NormalReturn,
                unconditional_termination: false,
                identity: boundary_name,
                owner: terminal_psi::NominalDeclarationIdentity::new(boundary_name),
                attachment: None,
                parameter_order: Vec::new(),
                scalar_parameters: Vec::new(),
                scalar_secret_parameters: Vec::new(),
                crash_routes: vec![terminal_psi::CrashRouteBucket {
                    cause: CrashCause::Trap,
                    alternatives: Vec::new(),
                }],
                structural_parameters: Vec::new(),
                result: terminal_psi::BoundaryMachineResult::Unit,
                result_lifetimes: None,
                requires: Vec::new(),
                membership_requires: Vec::new(),
                membership_ensures: Vec::new(),
                normal_qualifications: Vec::new(),
                scalar_domain_requirements: Vec::new(),
                scalar_requires: Vec::new(),
                scalar_ensures: Vec::new(),
                reference_outputs: Vec::new(),
                program_local_root_introductions: Vec::new(),
                content_guarantees: Vec::new(),
                fixed_service_reach: Vec::new(),
                service_reach_is_installation_bound: false,
                owning_service: Some(semantic_vocabulary::ServiceId::new(1).unwrap()),
                published_synchronous_entries: Vec::new(),
                published_service_ceiling: Vec::new(),
            });
        consumer.execution.unoptimized_behavior[0].operations.push(
            terminal_psi::UnoptimizedBehaviorOperation::BoundaryInvocation {
                block: BlockId::new(1).unwrap(),
                site: semantic_vocabulary::InvocationSite::Operation(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                ),
                boundary: boundary_id,
            },
        );
        let valid_component = VerifiedComponentBoundaryExclusion {
            boundary: boundary_id,
            supplier_module: clean.semantic_module(),
            receipt: &receipt,
        };
        assert!(
            trap_only
                .validate_semantic_scope_with_components(
                    &consumer,
                    entry,
                    Some(&[entry]),
                    &providers,
                    profile.target_name(),
                    &[valid_component],
                )
                .is_ok()
        );
        let tampered_component = VerifiedComponentBoundaryExclusion {
            boundary: boundary_id,
            supplier_module: clean.semantic_module(),
            receipt: &tampered,
        };
        assert!(
            trap_only
                .validate_semantic_scope_with_components(
                    &consumer,
                    entry,
                    Some(&[entry]),
                    &providers,
                    profile.target_name(),
                    &[tampered_component],
                )
                .is_err()
        );
    }
}
