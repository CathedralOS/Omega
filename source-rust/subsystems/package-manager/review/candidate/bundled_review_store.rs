// In-process retained review table for immutable bundled package occurrences within one invocation.

use super::occurrences::{CompletedOccurrence, OccurrenceFacts, PackageReviewOccurrence};
use super::review_set::CompilerIssuedPackageReview;
use crate::declarations::{DependencyPurpose, PackageKey};
use build_consent::source_acquisition::bundled_store::DomainSha256;
use build_consent::source_acquisition::{ImmutableSourceResolution, SourceLineage};
use build_providers::acceptance::AcceptedSemanticBinding;
use package_compilation::build_execution::{BuildObservationSummary, BuildSnapshotRequest};
use package_compilation::bundled_record::write_compilation_inputs;
use package_compilation::{
    PackageBuildHandoff, PackageCompilationInputs, PackageSourceConsumptionCommitment,
};
use project_build::build_evaluation_result::EvaluatedBuild;
use project_build::build_evaluation_result::bundled_record::write_evaluated_build;
use project_build::{ReviewedNativeExecution, ReviewedUnsafeAuthority};
use record_storage::{RecordLimits, RecordWriter};
use review_evidence::record::{
    PackagePolicyBaseline, PackagePolicyRow, SemanticBindingReviewCandidate,
};
use semantic_vocabulary::PackageKeyIdentity;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};
use target::TargetProfile;

const KEY_DOMAIN: &[u8] = b"omega-bundled-package-review-store-v1";
const INPUTS_DOMAIN: &[u8] = b"omega-bundled-review-compilation-inputs-v1";
const EVALUATED_DOMAIN: &[u8] = b"omega-bundled-review-evaluated-build-v1";
const MAXIMUM_DIGEST_BYTES: usize = 64 * 1024 * 1024;

fn review_record_limits() -> RecordLimits {
    RecordLimits {
        bytes: MAXIMUM_DIGEST_BYTES,
        elements: MAXIMUM_DIGEST_BYTES,
        ..RecordLimits::default()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct BundledReviewRecord {
    package_identity: PackageKeyIdentity,
    package_name: String,
    resolution_digest: [u8; 32],
    source_consumption_commitment: PackageSourceConsumptionCommitment,
    handoff_source_consumption_commitment: PackageSourceConsumptionCommitment,
    selected_build_machine_identity: String,
    unsafe_authority: ReviewedUnsafeAuthority,
    native_execution: ReviewedNativeExecution,
    build_observation_summary: Option<BuildObservationSummary>,
    semantic_bindings: Vec<AcceptedSemanticBinding>,
    semantic_binding_candidates: Vec<SemanticBindingReviewCandidate>,
    build_handoff: PackageBuildHandoff,
    policy: PackagePolicyBaseline,
    policy_rows: Vec<PackagePolicyRow>,
    policy_bytes: usize,
    policy_commitment: [u8; 32],
    facts: Arc<OccurrenceFacts>,
}

struct RetainedReviews {
    entries: Vec<([u8; 32], Arc<BundledReviewRecord>)>, // Kept strictly sorted by 32-byte review store key.
}

impl RetainedReviews {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
        }
    }

    fn lookup_slot(&self, key: &[u8; 32]) -> Result<usize, usize> {
        let Some((last_key, _)) = self.entries.last() else {
            return Err(0);
        };
        let last_index = self.entries.len() - 1;
        match last_key.cmp(key) {
            std::cmp::Ordering::Less => return Err(self.entries.len()),
            std::cmp::Ordering::Equal => return Ok(last_index),
            std::cmp::Ordering::Greater => {}
        }
        if last_index == 0 {
            return Err(0);
        }
        match self.entries[0].0.cmp(key) {
            std::cmp::Ordering::Greater => return Err(0),
            std::cmp::Ordering::Equal => return Ok(0),
            std::cmp::Ordering::Less => {}
        }
        if last_index == 1 {
            return Err(1);
        }
        match self.entries[1..last_index].binary_search_by_key(key, |(entry_key, _)| *entry_key) {
            Ok(offset) => Ok(offset + 1),
            Err(offset) => Err(offset + 1),
        }
    }

    fn get(&self, key: &[u8; 32]) -> Option<&Arc<BundledReviewRecord>> {
        let slot = self.lookup_slot(key).ok()?;
        Some(&self.entries[slot].1)
    }

    fn insert(&mut self, key: [u8; 32], value: Arc<BundledReviewRecord>) {
        match self.lookup_slot(&key) {
            Ok(slot) => self.entries[slot].1 = value,
            Err(slot) => {
                if slot == self.entries.len() {
                    self.entries.push((key, value));
                } else {
                    self.entries.insert(slot, (key, value));
                }
            }
        }
    }
}

static RETAINED_BUNDLED_REVIEWS: OnceLock<Mutex<RetainedReviews>> = OnceLock::new();

fn retained_reviews() -> &'static Mutex<RetainedReviews> {
    RETAINED_BUNDLED_REVIEWS.get_or_init(|| Mutex::new(RetainedReviews::new()))
}

pub(crate) fn clear_in_process_bundled_reviews() {
    if let Some(table) = RETAINED_BUNDLED_REVIEWS.get()
        && let Ok(mut guard) = table.lock()
    {
        guard.entries.clear();
        guard.entries.shrink_to_fit();
    }
}

pub(crate) fn is_eligible_bundled_review_evaluated(evaluated: &EvaluatedBuild) -> bool {
    evaluated.restricted_build_requests.is_empty() && evaluated.preparations.is_empty()
}

pub(crate) fn compute_review_store_key(
    compiler_identity: [u8; 32],
    toolchain_root: &Path,
    bundled_store_key: [u8; 32],
    package_key: &PackageKey,
    resolution: &ImmutableSourceResolution,
    purpose: DependencyPurpose,
    checked_target: TargetProfile,
    execution_profile: Option<TargetProfile>,
    build_snapshot: &BuildSnapshotRequest,
    inputs: &PackageCompilationInputs,
    evaluated: &EvaluatedBuild,
) -> Option<[u8; 32]> {
    if !is_eligible_bundled_review_evaluated(evaluated) {
        return None;
    }
    if *build_snapshot != BuildSnapshotRequest::for_activation(true) {
        return None;
    }
    let SourceLineage::Bundled { library, directory } = package_key.source_lineage() else {
        return None;
    };
    let ImmutableSourceResolution::Bundled { content } = resolution else {
        return None;
    };
    let inputs_digest = compilation_inputs_digest(inputs).ok()?;
    let evaluated_digest = evaluated_build_product_digest(evaluated).ok()?;

    let mut hasher = DomainSha256::new(KEY_DOMAIN);
    hasher.update_bytes(&compiler_identity);
    hasher.update_bytes(toolchain_root.to_string_lossy().as_bytes());
    hasher.update_bytes(&bundled_store_key);
    hasher.update_bytes(package_key.name().as_str().as_bytes());
    hasher.update_bytes(&package_key.identity().digest());
    hasher.update_bytes(library.digest());
    hasher.update_bytes(directory.as_str().as_bytes());
    hasher.update_bytes(content.digest());
    hasher.update_u64(match purpose {
        DependencyPurpose::Product => 1,
        DependencyPurpose::Build => 2,
    });
    hasher.update_bytes(checked_target.target_name().as_bytes());
    match execution_profile {
        Some(profile) => {
            hasher.update_bool(true);
            hasher.update_bytes(profile.target_name().as_bytes());
        }
        None => hasher.update_bool(false),
    }
    hasher.update_bytes(&inputs_digest);
    hasher.update_bytes(&evaluated_digest);
    Some(hasher.finish())
}

fn compilation_inputs_digest(inputs: &PackageCompilationInputs) -> Result<[u8; 32], String> {
    let mut writer = RecordWriter::new(review_record_limits());
    write_compilation_inputs(inputs, &mut writer)
        .map_err(|error| format!("cannot digest review compilation inputs: {error}"))?;
    let bytes = writer.finish();
    let mut hasher = DomainSha256::new(INPUTS_DOMAIN);
    hasher.update_bytes(&bytes);
    Ok(hasher.finish())
}

fn zero_source_id(span: source_text::SourceSpan) -> source_text::SourceSpan {
    source_text::SourceSpan::new(source_text::SourceId(0), span.span)
}

fn normalize_native_evaluation(eval: &mut Arc<build_model::receipts::NativeBuildEvaluation>) {
    let inner = Arc::make_mut(eval);
    inner.usage.session_peak_live_filesystem_handles = 0;
    inner.usage.session_peak_live_storage_cells = 0;
    inner.usage.session_peak_live_payload_bytes = 0;
}

// Strip session-local peak usage counters and `SourceId`s before hashing so
// the evaluated-build digest is stable across independent source-catalogue
// layouts within an invocation.
fn normalize_computed_config_for_digest(
    config: &mut project_build::build_evaluation_result::ComputedBuildConfig,
) {
    config.evaluation_usage = None;
    if let Some(eval) = &mut config.config.native_binding_evaluation {
        normalize_native_evaluation(eval);
    }
    for supply in &mut config.config.native_bindings {
        supply.selection.source_span = zero_source_id(supply.selection.source_span);
        normalize_native_evaluation(&mut supply.evaluation);
    }
    for grant in &mut config.config.grants {
        grant.source_span = zero_source_id(grant.source_span);
    }
    for binding in &mut config.config.root_bindings {
        if let Some(span) = &mut binding.source_span {
            *span = zero_source_id(*span);
        }
    }
    for exclusion in &mut config.config.behavior_exclusions {
        exclusion.source_span = zero_source_id(exclusion.source_span);
    }
    for group in &mut config.config.test_groups {
        group.source_span = zero_source_id(group.source_span);
        for provider in &mut group.configuration.providers {
            Arc::make_mut(&mut provider.request).remap_source_spans(zero_source_id);
            if let Some(span) = &mut provider.selecting_machine {
                *span = zero_source_id(*span);
            }
        }
    }
    for request in &mut config.root_binding_requests {
        request.source_span = zero_source_id(request.source_span);
    }
    for request in &mut config.declared_product_selections {
        Arc::make_mut(request).remap_source_spans(zero_source_id);
    }
    for request in &mut config.product_selection_requests {
        Arc::make_mut(&mut request.request).remap_source_spans(zero_source_id);
        if let Some(span) = &mut request.selecting_machine {
            *span = zero_source_id(*span);
        }
        if let Some(group) = &mut request.test_group {
            for provider in &mut group.providers {
                Arc::make_mut(&mut provider.request).remap_source_spans(zero_source_id);
                if let Some(span) = &mut provider.selecting_machine {
                    *span = zero_source_id(*span);
                }
            }
        }
    }
    for formation in &mut config.native_formations {
        Arc::make_mut(&mut formation.request).remap_source_spans(zero_source_id);
        formation.author = zero_source_id(formation.author);
    }
    for request in &mut config.native_binding_requests {
        Arc::make_mut(&mut request.request).remap_source_spans(zero_source_id);
        request.selecting_machine = zero_source_id(request.selecting_machine);
    }
    for request in &mut config.native_export_requests {
        Arc::make_mut(&mut request.request).remap_source_spans(zero_source_id);
        request.selecting_machine = zero_source_id(request.selecting_machine);
    }
    for request in &mut config.behavior_exclusion_requests {
        request.selecting_machine = zero_source_id(request.selecting_machine);
    }
}

pub(crate) fn evaluated_build_product_digest(
    evaluated: &EvaluatedBuild,
) -> Result<[u8; 32], String> {
    let mut normalized = evaluated.clone();
    let mut config = (*normalized.configuration).clone();
    normalize_computed_config_for_digest(&mut config);
    normalized.configuration = Arc::new(config);
    for (_, preparation) in &mut normalized.preparations {
        let mut prep_config = (**preparation).clone();
        normalize_computed_config_for_digest(&mut prep_config);
        *preparation = Arc::new(prep_config);
    }
    for subject in &mut normalized.dependency_validation {
        let mut dep_config = (*subject.configuration).clone();
        normalize_computed_config_for_digest(&mut dep_config);
        subject.configuration = Arc::new(dep_config);
    }
    let mut writer = RecordWriter::new(review_record_limits());
    write_evaluated_build(&normalized, &mut writer)
        .map_err(|error| format!("cannot digest review evaluated build: {error}"))?;
    let bytes = writer.finish();
    let mut hasher = DomainSha256::new(EVALUATED_DOMAIN);
    hasher.update_bytes(&bytes);
    Ok(hasher.finish())
}

pub(super) fn load_verified_occurrence(
    key: [u8; 32],
    occurrence: &PackageReviewOccurrence<'_>,
    inputs: &PackageCompilationInputs,
    evaluated: &EvaluatedBuild,
    execution_profile: Option<TargetProfile>,
) -> Option<CompletedOccurrence> {
    let record = load_record(key)?;
    if !matches_occurrence(&record, occurrence, inputs, evaluated, execution_profile) {
        return None;
    }
    let review = CompilerIssuedPackageReview {
        key: occurrence.key.clone(),
        resolution: occurrence.resolution.clone(),
        source_consumption_commitment: record.source_consumption_commitment,
        handoff_source_consumption_commitment: record.handoff_source_consumption_commitment,
        selected_build_machine_identity: record.selected_build_machine_identity.clone(),
        preparations: Vec::new(),
        unsafe_authority: record.unsafe_authority.clone(),
        native_execution: record.native_execution.clone(),
        build_evaluation_usage: evaluated.configuration.evaluation_usage,
        build_observation_summary: record.build_observation_summary.clone(),
        restricted_build_requests: Vec::new(),
        semantic_bindings: record.semantic_bindings.clone(),
        semantic_binding_candidates: record.semantic_binding_candidates.clone(),
        build_handoff: record.build_handoff.clone(),
        policy: record.policy.clone(),
        policy_rows: record.policy_rows.clone(),
        policy_commitment: record.policy_commitment,
    };
    Some(CompletedOccurrence {
        review,
        facts: Arc::clone(&record.facts),
        policy_bytes: record.policy_bytes,
        retained_source: None,
        retained_product: None,
    })
}

fn matches_occurrence(
    record: &BundledReviewRecord,
    occurrence: &PackageReviewOccurrence<'_>,
    inputs: &PackageCompilationInputs,
    evaluated: &EvaluatedBuild,
    execution_profile: Option<TargetProfile>,
) -> bool {
    if !is_eligible_bundled_review_evaluated(evaluated) {
        return false;
    }
    if record.package_identity != occurrence.key.identity()
        || record.package_name != occurrence.key.name().as_str()
        || record.resolution_digest != occurrence.resolution.identity_digest()
    {
        return false;
    }
    let handoff = &record.build_handoff;
    if handoff.package() != inputs.root()
        || handoff.purpose() != occurrence.purpose
        || handoff.target() != occurrence.checked_target
        || handoff.build_execution_profile() != execution_profile
        || handoff.source_consumption_commitment() != record.handoff_source_consumption_commitment
    {
        return false;
    }
    let build = &evaluated.configuration;
    if record.build_observation_summary != build.observation_summary
        || handoff.selection_observation().is_some_and(|selected| {
            Some(selected)
                != build
                    .observation_summary
                    .as_ref()
                    .map(|summary| summary.identity().digest())
        })
    {
        return false;
    }
    if !record
        .semantic_bindings
        .iter()
        .eq(inputs.accepted_semantic_bindings())
    {
        return false;
    }
    if record.policy.package != inputs.root() || record.policy.target != occurrence.checked_target {
        return false;
    }
    true
}

pub(super) fn store_verified_occurrence(key: [u8; 32], completed: &CompletedOccurrence) {
    let review = &completed.review;
    if !review.restricted_build_requests.is_empty() || !review.preparations.is_empty() {
        return;
    }
    let record = Arc::new(BundledReviewRecord {
        package_identity: review.key.identity(),
        package_name: review.key.name().as_str().to_owned(),
        resolution_digest: review.resolution.identity_digest(),
        source_consumption_commitment: review.source_consumption_commitment,
        handoff_source_consumption_commitment: review.handoff_source_consumption_commitment,
        selected_build_machine_identity: review.selected_build_machine_identity.clone(),
        unsafe_authority: review.unsafe_authority.clone(),
        native_execution: review.native_execution.clone(),
        build_observation_summary: review.build_observation_summary.clone(),
        semantic_bindings: review.semantic_bindings.clone(),
        semantic_binding_candidates: review.semantic_binding_candidates.clone(),
        build_handoff: review.build_handoff.clone(),
        policy: review.policy.clone(),
        policy_rows: review.policy_rows.clone(),
        policy_bytes: completed.policy_bytes,
        policy_commitment: review.policy_commitment,
        facts: Arc::clone(&completed.facts),
    });
    store_record(key, record);
}

fn load_record(key: [u8; 32]) -> Option<Arc<BundledReviewRecord>> {
    let entries = retained_reviews().lock().ok()?;
    entries.get(&key).map(Arc::clone)
}

fn store_record(key: [u8; 32], record: Arc<BundledReviewRecord>) {
    if let Ok(mut entries) = retained_reviews().lock() {
        entries.insert(key, record);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use package_compilation::PackageDependencyClosure;
    use package_compilation::build_declarations::BuildDeclarationKind;
    use review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION;
    use review_evidence::record::{
        PackagePolicyBoundaryApplications, PackagePolicyCallables, PackagePolicyPublicApi,
        PackagePolicyRepresentation, PackagePolicySelectedProviders,
        PackagePolicyTerminalPermissions, PackageReviewRepresentationArchitecture,
        PackageReviewRepresentationObjectFormat, PackageReviewRepresentationTarget,
        PackageReviewRepresentationTargetProfile,
    };

    fn minimal_policy(package: PackageKeyIdentity, target: TargetProfile) -> PackagePolicyBaseline {
        PackagePolicyBaseline {
            schema_version: PACKAGE_POLICY_BASELINE_VERSION,
            package,
            target,
            public_api: PackagePolicyPublicApi {
                traits: Vec::new(),
                conformances: Vec::new(),
                propositions: Vec::new(),
                consts: Vec::new(),
                data: Vec::new(),
                type_aliases: Vec::new(),
                mathematical_definitions: Vec::new(),
                domains: Vec::new(),
                operators: Vec::new(),
            },
            callables: PackagePolicyCallables {
                package,
                target,
                callables: Vec::new(),
            },
            selected_providers: PackagePolicySelectedProviders {
                boundary_grants: Vec::new(),
                exports: Vec::new(),
                package,
                target,
                plans: Vec::new(),
                families: Vec::new(),
            },
            terminal_permissions: PackagePolicyTerminalPermissions {
                package,
                target,
                services: Vec::new(),
            },
            representation: PackagePolicyRepresentation {
                package,
                target: PackageReviewRepresentationTarget {
                    profile: PackageReviewRepresentationTargetProfile::LinuxX64,
                    architecture: PackageReviewRepresentationArchitecture::X86_64,
                    object_format: PackageReviewRepresentationObjectFormat::Elf,
                    pointer_size: 8,
                    pointer_alignment: 8,
                },
                declarations: Vec::new(),
                producer_availability: Vec::new(),
                selected_availability: Vec::new(),
                demands: Vec::new(),
            },
            native_bindings: Vec::new(),
            external_supplies: Vec::new(),
            dangerous_capabilities: Vec::new(),
            slack_uses: Vec::new(),
            semantic_dependencies: Vec::new(),
            boundary_applications: PackagePolicyBoundaryApplications {
                demands: Vec::new(),
                realizations: Vec::new(),
            },
            service_audits: Vec::new(),
            restricted_build_requests: Vec::new(),
            component_assumptions: Vec::new(),
        }
    }

    fn minimal_record(
        package_name: &str,
        handoff_package: PackageKeyIdentity,
        policy_package: PackageKeyIdentity,
        target: TargetProfile,
    ) -> BundledReviewRecord {
        let policy = minimal_policy(policy_package, target);
        let policy_canonical_bytes = policy.canonical_bytes().unwrap();
        let policy_commitment = crate::digest_encoder::content_identity(&policy_canonical_bytes);
        let (policy_rows, _) = policy
            .canonical_rows_with_limits(review_evidence::record::PackagePolicyRowLimits::default())
            .unwrap();
        let commitment = PackageSourceConsumptionCommitment::from_retained_digest([0x33; 32]);
        let dependency_closure = PackageDependencyClosure::from_canonical_parts(
            handoff_package,
            BuildDeclarationKind::Package,
            vec![handoff_package],
            Vec::new(),
        )
        .unwrap();
        let build_handoff = PackageBuildHandoff::from_checked(
            handoff_package,
            DependencyPurpose::Product,
            target,
            None,
            dependency_closure,
            commitment,
            Vec::new(),
        );
        BundledReviewRecord {
            package_identity: handoff_package,
            package_name: package_name.to_owned(),
            resolution_digest: [0x11; 32],
            source_consumption_commitment: commitment,
            handoff_source_consumption_commitment: commitment,
            selected_build_machine_identity: "build".to_owned(),
            unsafe_authority: ReviewedUnsafeAuthority {
                enabled: Vec::new(),
                uses: Vec::new(),
                dependencies: Vec::new(),
            },
            native_execution: ReviewedNativeExecution {
                operations: Vec::new(),
            },
            build_observation_summary: None,
            semantic_bindings: Vec::new(),
            semantic_binding_candidates: Vec::new(),
            build_handoff,
            policy,
            policy_rows,
            policy_bytes: policy_canonical_bytes.len(),
            policy_commitment,
            facts: Arc::new(OccurrenceFacts {
                consumed_units: Vec::new(),
                handoff_consumed_units: None,
                component_description: None,
            }),
        }
    }

    #[test]
    fn in_process_retained_reviews_lookup_overwrite_and_clear() {
        let package = PackageKeyIdentity::from_digest([0x22; 32]).unwrap();
        let key_low = [0x10; 32];
        let key_mid = [0x44; 32];
        let key_high = [0x88; 32];
        let key_missing = [0x55; 32];

        let record_low = Arc::new(minimal_record(
            "low",
            package,
            package,
            TargetProfile::LinuxX64,
        ));
        let record_mid = Arc::new(minimal_record(
            "mid",
            package,
            package,
            TargetProfile::LinuxX64,
        ));
        let record_mid_updated = Arc::new(minimal_record(
            "mid_updated",
            package,
            package,
            TargetProfile::LinuxX64,
        ));
        let record_high = Arc::new(minimal_record(
            "high",
            package,
            package,
            TargetProfile::LinuxX64,
        ));

        let mut table = RetainedReviews::new();
        assert!(table.get(&key_mid).is_none());
        table.insert(key_mid, Arc::clone(&record_mid));
        table.insert(key_low, Arc::clone(&record_low));
        table.insert(key_high, Arc::clone(&record_high));
        assert_eq!(table.get(&key_low), Some(&record_low));
        assert_eq!(table.get(&key_mid), Some(&record_mid));
        assert_eq!(table.get(&key_high), Some(&record_high));
        assert!(table.get(&key_missing).is_none());

        // Overwriting an existing key replaces the entry in place.
        table.insert(key_mid, Arc::clone(&record_mid_updated));
        assert_eq!(table.get(&key_mid), Some(&record_mid_updated));
        assert_eq!(table.entries.len(), 3);

        // Process-global store retains entries in memory and drops them on clear.
        let global_key = [0x7a; 32];
        store_record(global_key, Arc::clone(&record_mid));
        assert_eq!(load_record(global_key), Some(Arc::clone(&record_mid)));
        assert!(load_record(key_missing).is_none());
        clear_in_process_bundled_reviews();
        assert!(load_record(global_key).is_none());
    }
}
