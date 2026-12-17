/*
Custody-verified persistent store for immutable bundled package review evidence.

Stores compiler-issued `CompilerIssuedPackageReview` + `OccurrenceFacts` records
for immutable bundled toolchain dependencies (`{system}`, `{allocation}`,
`{allocation_bump}`, `{arch}`) under
`<current_user_cache_base()>/CathedralOS/Omega/bundled-review-store/v1/`, plus an
in-process warm table.

Every entry is keyed by a domain-separated SHA-256 over the exact compiler and
toolchain library identity, canonical toolchain root, bundled build store key,
package identity, bundled resolution digest, purpose, target profile, build
execution profile, canonical `PackageCompilationInputs`, and canonical
`EvaluatedBuild`. Local, Git, workspace, staged, root, grant-bearing,
restricted-build, or preparation-bearing packages are never eligible.

On load, file custody, magic, key, payload SHA-256, canonical policy recovery,
policy row commitment, and occurrence invariants are re-verified; any mismatch or
tampering fails closed to a cache miss and full live candidate checking.
*/

use super::occurrences::{CompletedOccurrence, OccurrenceFacts, PackageReviewOccurrence};
use super::review_set::CompilerIssuedPackageReview;
use crate::declarations::{DependencyPurpose, PackageKey};
use build_consent::source_acquisition::bundled_store::{DomainSha256, PrivateArtifactStoreRoot};
use build_consent::source_acquisition::{ImmutableSourceResolution, SourceLineage};
use build_providers::acceptance::AcceptedSemanticBinding;
use build_providers::plans::{
    BoundaryCallingPlanCommitment, BoundaryCallingPlanPromise, ProviderIdentityId,
    ProviderIdentityTable, ServiceCallingApplication, ServiceCallingPlan,
    ServiceEntryAuthorityFlow, ServiceEntryClaim, ServiceMethod, ServiceProgressEstablishmentRoute,
    ServiceProgressEstablishmentRouteKind, ServiceProgressPremise, ServiceProgressSubject,
    ServiceReceiverApplication, ServiceResultClaim, ServiceSchema, ServiceSurface,
};
use language_core::core_vocabulary::UnsafeAtom;
use language_core::{CarryPolicy, DomainPredicatePresence};
use package_compilation::build_execution::{BuildObservationSummary, BuildSnapshotRequest};
use package_compilation::bundled_record::{
    read_build_handoff, read_commitment, read_option_with, read_vec_with, write_build_handoff,
    write_commitment, write_compilation_inputs, write_option_with, write_slice_with,
};
use package_compilation::{
    ConsumedSourceUnit, ConsumedSourceUnitKind, IndependentComponentDescription,
    PackageBuildHandoff, PackageCompilationInputs, PackageSourceConsumptionCommitment,
};
use project_build::build_evaluation_result::EvaluatedBuild;
use project_build::build_evaluation_result::bundled_record::write_evaluated_build;
use project_build::{
    ReviewedNativeExecution, ReviewedNativeExecutionOperation, ReviewedUnsafeAdmission,
    ReviewedUnsafeAuthority, ReviewedUnsafeDependency, ReviewedUnsafeOrigin, ReviewedUnsafePath,
    ReviewedUnsafeUse,
};
use record_storage::{Record, RecordError, RecordLimits, RecordReader, RecordWriter};
use review_evidence::encoding::PackagePolicyRecoveryLimits;
use review_evidence::record::{
    PackagePolicyBaseline, PackagePolicyRow, PackageReviewNominalIdentity,
    PackageReviewNominalOwner, PackageReviewToolchainSourceIdentity,
    SemanticBindingReviewCandidate,
};
use semantic_vocabulary::{
    BoundaryCompletion, CallingAbiIdentity, InvocationPathSegment, OperationId, PackageKeyIdentity,
    StructuralPlaceSegment, SynchronousInvocation,
};
use service_surface::{ServiceDomainMembership, ServiceMembershipSubject};
use source_provenance::DependencyScope;
use std::path::Path;
use std::sync::{Arc, Mutex, OnceLock};
use target::TargetProfile;

const RECORD_MAGIC: &[u8; 8] = b"OMGREV01";
const KEY_DOMAIN: &[u8] = b"omega-bundled-package-review-store-v1";
const INPUTS_DOMAIN: &[u8] = b"omega-bundled-review-compilation-inputs-v1";
const EVALUATED_DOMAIN: &[u8] = b"omega-bundled-review-evaluated-build-v1";
const PAYLOAD_DOMAIN: &[u8] = b"omega-bundled-review-store-payload-v1";
const MAXIMUM_METADATA_BYTES: usize = 64 * 1024 * 1024;
const MAXIMUM_POLICY_BYTES: usize = 64 * 1024 * 1024;
const MAXIMUM_ENTRY_BYTES: usize =
    RECORD_MAGIC.len() + 32 + 32 + 8 + MAXIMUM_METADATA_BYTES + 8 + MAXIMUM_POLICY_BYTES;

fn review_record_limits() -> RecordLimits {
    RecordLimits {
        bytes: MAXIMUM_METADATA_BYTES,
        elements: MAXIMUM_METADATA_BYTES,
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
    entries: Vec<([u8; 32], Arc<BundledReviewRecord>)>,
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

#[allow(clippy::too_many_arguments)]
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

fn payload_digest(payload: &[u8]) -> [u8; 32] {
    let mut hasher = DomainSha256::new(PAYLOAD_DOMAIN);
    hasher.update_bytes(payload);
    hasher.finish()
}

fn entry_file_name<'a>(key: &[u8; 32], buffer: &'a mut [u8; 68]) -> &'a str {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for (index, &byte) in key.iter().enumerate() {
        buffer[index * 2] = HEX[(byte >> 4) as usize];
        buffer[index * 2 + 1] = HEX[(byte & 0x0f) as usize];
    }
    buffer[64..68].copy_from_slice(b".bin");
    std::str::from_utf8(buffer).expect("hex filename is valid ASCII")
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
        || (occurrence.purpose.is_product()
            && record.handoff_source_consumption_commitment != record.source_consumption_commitment)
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

fn load_record_from(
    root: &PrivateArtifactStoreRoot,
    key: [u8; 32],
) -> Option<Arc<BundledReviewRecord>> {
    let mut name_buffer = [0u8; 68];
    let entry_name = entry_file_name(&key, &mut name_buffer);
    let bytes = root
        .read_verified_entry(entry_name, MAXIMUM_ENTRY_BYTES)
        .ok()??;
    let decoded = Arc::new(decode_verified_entry(key, &bytes).ok()?);
    Some(decoded)
}

fn store_record_to(root: &PrivateArtifactStoreRoot, key: [u8; 32], record: &BundledReviewRecord) {
    if let Ok(bytes) = encode_verified_entry(key, record)
        && bytes.len() <= MAXIMUM_ENTRY_BYTES
    {
        let mut name_buffer = [0u8; 68];
        let entry_name = entry_file_name(&key, &mut name_buffer);
        let _ = root.write_verified_entry(entry_name, &bytes);
    }
}

fn load_record(key: [u8; 32]) -> Option<Arc<BundledReviewRecord>> {
    if let Ok(entries) = retained_reviews().lock()
        && let Some(record) = entries.get(&key)
    {
        return Some(Arc::clone(record));
    }
    let root = PrivateArtifactStoreRoot::open_bundled_review_v1().ok()?;
    let decoded = load_record_from(&root, key)?;
    retain_in_memory(key, Arc::clone(&decoded));
    Some(decoded)
}

fn store_record(key: [u8; 32], record: Arc<BundledReviewRecord>) {
    retain_in_memory(key, Arc::clone(&record));
    if let Ok(root) = PrivateArtifactStoreRoot::open_bundled_review_v1() {
        store_record_to(&root, key, &record);
    }
}

fn retain_in_memory(key: [u8; 32], record: Arc<BundledReviewRecord>) {
    if let Ok(mut entries) = retained_reviews().lock() {
        entries.insert(key, record);
    }
}

pub(crate) fn encode_verified_entry(
    key: [u8; 32],
    record: &BundledReviewRecord,
) -> Result<Vec<u8>, String> {
    let policy_canonical_bytes = record
        .policy
        .canonical_bytes()
        .map_err(|error| format!("cannot encode bundled review policy: {error}"))?;
    if policy_canonical_bytes.len() != record.policy_bytes
        || crate::digest_encoder::content_identity(&policy_canonical_bytes)
            != record.policy_commitment
    {
        return Err("bundled review policy bytes disagree with recorded commitment".to_owned());
    }
    for entry in &record.unsafe_authority.uses {
        for origin in &entry.origins {
            if let ReviewedUnsafeOrigin::NativeOperation { name, atoms, .. } = origin {
                let Some((static_name, static_atoms)) = native_operation_authority(name) else {
                    return Err("unknown native borrow authority operation".to_owned());
                };
                if static_name != *name || static_atoms != *atoms {
                    return Err(
                        "native borrow authority atoms disagree with static table".to_owned()
                    );
                }
            }
        }
    }
    if policy_canonical_bytes.len() > MAXIMUM_POLICY_BYTES {
        return Err("bundled review policy exceeds maximum entry size".to_owned());
    }
    let mut payload_writer = RecordWriter::new(review_record_limits());
    let mut section = "header";
    payload_writer
        .record(|output| {
            record.package_identity.write(output)?;
            record.package_name.write(output)?;
            record.resolution_digest.write(output)?;
            write_commitment(record.source_consumption_commitment, output)?;
            write_commitment(record.handoff_source_consumption_commitment, output)?;
            record.selected_build_machine_identity.write(output)?;
            section = "unsafe_authority";
            write_unsafe_authority(&record.unsafe_authority, output)?;
            section = "native_execution";
            write_native_execution(&record.native_execution, output)?;
            section = "build_observation_summary";
            record.build_observation_summary.write(output)?;
            section = "semantic_bindings";
            record.semantic_bindings.write(output)?;
            section = "semantic_binding_candidates";
            write_slice_with(
                &record.semantic_binding_candidates,
                output,
                write_semantic_binding_candidate,
            )?;
            section = "build_handoff";
            write_build_handoff(&record.build_handoff, output)?;
            section = "policy_commitment";
            record.policy_commitment.write(output)?;
            section = "facts";
            write_slice_with(&record.facts.consumed_units, output, write_consumed_unit)?;
            write_option_with(
                record.facts.handoff_consumed_units.as_ref(),
                output,
                |units, output| write_slice_with(units, output, write_consumed_unit),
            )?;
            record.facts.component_description.write(output)
        })
        .map_err(|error| {
            format!(
                "cannot encode bundled review payload (section={section}, policy_bytes={}): {error}",
                policy_canonical_bytes.len()
            )
        })?;
    let meta = payload_writer.finish();
    let meta_len = u64::try_from(meta.len())
        .map_err(|_| "bundled review metadata length overflows u64".to_owned())?;
    let policy_len = u64::try_from(policy_canonical_bytes.len())
        .map_err(|_| "bundled review policy length overflows u64".to_owned())?;
    let payload_len = 8 + meta.len() + 8 + policy_canonical_bytes.len();
    let mut out = Vec::with_capacity(RECORD_MAGIC.len() + 32 + 32 + payload_len);
    out.extend_from_slice(RECORD_MAGIC);
    out.extend_from_slice(&key);
    out.extend_from_slice(&[0u8; 32]);
    let payload_start = out.len();
    out.extend_from_slice(&meta_len.to_le_bytes());
    out.extend_from_slice(&meta);
    out.extend_from_slice(&policy_len.to_le_bytes());
    out.extend_from_slice(&policy_canonical_bytes);
    let digest = payload_digest(&out[payload_start..]);
    out[RECORD_MAGIC.len() + 32..payload_start].copy_from_slice(&digest);
    Ok(out)
}

pub(crate) fn decode_verified_entry(
    expected_key: [u8; 32],
    bytes: &[u8],
) -> Result<BundledReviewRecord, String> {
    let header_len = RECORD_MAGIC.len() + 32 + 32;
    if bytes.len() < header_len + 16 || &bytes[..RECORD_MAGIC.len()] != RECORD_MAGIC {
        return Err("bundled review store entry has invalid header".to_owned());
    }
    let stored_key = &bytes[RECORD_MAGIC.len()..RECORD_MAGIC.len() + 32];
    if stored_key != expected_key {
        return Err(
            "bundled review store entry key does not match requested review context".to_owned(),
        );
    }
    let expected_digest = &bytes[RECORD_MAGIC.len() + 32..header_len];
    let payload = &bytes[header_len..];
    if payload_digest(payload) != expected_digest {
        return Err("bundled review store entry failed payload digest verification".to_owned());
    }
    let meta_len = u64::from_le_bytes(payload[..8].try_into().expect("8-byte length prefix"));
    let meta_len = usize::try_from(meta_len)
        .map_err(|_| "bundled review metadata length overflows host usize".to_owned())?;
    if meta_len > MAXIMUM_METADATA_BYTES || payload.len() < 8 + meta_len + 8 {
        return Err("bundled review metadata length exceeds bounds".to_owned());
    }
    let meta_bytes = &payload[8..8 + meta_len];
    let policy_len_offset = 8 + meta_len;
    let policy_len = u64::from_le_bytes(
        payload[policy_len_offset..policy_len_offset + 8]
            .try_into()
            .expect("8-byte length prefix"),
    );
    let policy_len = usize::try_from(policy_len)
        .map_err(|_| "bundled review policy length overflows host usize".to_owned())?;
    if policy_len > MAXIMUM_POLICY_BYTES || payload.len() != policy_len_offset + 8 + policy_len {
        return Err("bundled review policy length exceeds bounds or has trailing bytes".to_owned());
    }
    let policy_canonical_bytes = &payload[policy_len_offset + 8..];
    let mut reader = RecordReader::<()>::new(meta_bytes, review_record_limits())
        .map_err(|error| format!("bundled review store entry payload header invalid: {error}"))?;
    let (
        package_identity,
        package_name,
        resolution_digest,
        source_consumption_commitment,
        handoff_source_consumption_commitment,
        selected_build_machine_identity,
        unsafe_authority,
        native_execution,
        build_observation_summary,
        semantic_bindings,
        semantic_binding_candidates,
        build_handoff,
        stored_policy_commitment,
        consumed_units,
        handoff_consumed_units,
        component_description,
    ) = reader
        .record(|input| {
            let package_identity = PackageKeyIdentity::read(input)?;
            let package_name = String::read(input)?;
            let resolution_digest = <[u8; 32]>::read(input)?;
            let source_consumption_commitment = read_commitment(input)?;
            let handoff_source_consumption_commitment = read_commitment(input)?;
            let selected_build_machine_identity = String::read(input)?;
            let unsafe_authority = read_unsafe_authority(input)?;
            let native_execution = read_native_execution(input)?;
            let build_observation_summary = Option::<BuildObservationSummary>::read(input)?;
            let semantic_bindings = Vec::<AcceptedSemanticBinding>::read(input)?;
            let semantic_binding_candidates =
                read_vec_with(input, read_semantic_binding_candidate)?;
            let build_handoff = read_build_handoff(input)?;
            let stored_policy_commitment = <[u8; 32]>::read(input)?;
            let consumed_units = read_vec_with(input, read_consumed_unit)?;
            let handoff_consumed_units =
                read_option_with(input, |input| read_vec_with(input, read_consumed_unit))?;
            let component_description = Option::<IndependentComponentDescription>::read(input)?;
            Ok((
                package_identity,
                package_name,
                resolution_digest,
                source_consumption_commitment,
                handoff_source_consumption_commitment,
                selected_build_machine_identity,
                unsafe_authority,
                native_execution,
                build_observation_summary,
                semantic_bindings,
                semantic_binding_candidates,
                build_handoff,
                stored_policy_commitment,
                consumed_units,
                handoff_consumed_units,
                component_description,
            ))
        })
        .map_err(|error| format!("bundled review store entry payload is malformed: {error}"))?;
    reader
        .finish()
        .map_err(|error| format!("bundled review store entry has trailing bytes: {error}"))?;

    if crate::digest_encoder::content_identity(policy_canonical_bytes) != stored_policy_commitment {
        return Err("bundled review store entry policy bytes do not match commitment".to_owned());
    }
    let policy = PackagePolicyBaseline::recover_canonical(
        policy_canonical_bytes,
        PackagePolicyRecoveryLimits::default(),
    )
    .map_err(|error| format!("bundled review store policy failed canonical recovery: {error:?}"))?;
    // `recover_canonical` already verifies canonical structure and exact byte-for-byte
    // round-trip equality with `policy_canonical_bytes`, whose SHA-256 commitment matched
    // `stored_policy_commitment` above; derive rows directly without re-encoding 60+ MiB.
    let (policy_rows, _) = policy
        .canonical_rows_with_limits(review_evidence::record::PackagePolicyRowLimits::default())
        .map_err(|error| format!("bundled review store policy failed row projection: {error}"))?;
    Ok(BundledReviewRecord {
        package_identity,
        package_name,
        resolution_digest,
        source_consumption_commitment,
        handoff_source_consumption_commitment,
        selected_build_machine_identity,
        unsafe_authority,
        native_execution,
        build_observation_summary,
        semantic_bindings,
        semantic_binding_candidates,
        build_handoff,
        policy,
        policy_rows,
        policy_bytes: policy_canonical_bytes.len(),
        policy_commitment: stored_policy_commitment,
        facts: Arc::new(OccurrenceFacts {
            consumed_units,
            handoff_consumed_units,
            component_description,
        }),
    })
}

fn native_operation_authority(name: &str) -> Option<(&'static str, &'static [UnsafeAtom])> {
    use UnsafeAtom::*;
    match name {
        "upgrade_mutability" => Some(("upgrade_mutability", &[BorrowMutabilityUpgrade])),
        "borrow_slice_at" => Some(("borrow_slice_at", &[RawMemoryRead])),
        "borrow_slice_mut_at" => Some(("borrow_slice_mut_at", &[RawMemoryRead, RawMemoryWrite])),
        "borrow_at" => Some(("borrow_at", &[RawMemoryRead])),
        "borrow_mutable_at" => Some(("borrow_mutable_at", &[RawMemoryRead, RawMemoryWrite])),
        _ => None,
    }
}

fn write_nominal_identity(
    nominal: &PackageReviewNominalIdentity,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        match nominal.owner {
            PackageReviewNominalOwner::Package(package) => {
                0u8.write(output)?;
                package.write(output)?;
            }
            PackageReviewNominalOwner::ToolchainSource(source) => {
                1u8.write(output)?;
                source.digest.write(output)?;
            }
            PackageReviewNominalOwner::Unresolved => {
                2u8.write(output)?;
            }
        }
        nominal.path.write(output)
    })
}

fn read_nominal_identity<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<PackageReviewNominalIdentity, RecordError> {
    input.record(|input| {
        let owner = match u8::read(input)? {
            0 => PackageReviewNominalOwner::Package(PackageKeyIdentity::read(input)?),
            1 => PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
                digest: <[u8; 32]>::read(input)?,
            }),
            2 => PackageReviewNominalOwner::Unresolved,
            _ => return Err(input.error("unknown PackageReviewNominalOwner variant")),
        };
        let path = String::read(input)?;
        Ok(PackageReviewNominalIdentity { owner, path })
    })
}

fn write_unsafe_authority(
    authority: &ReviewedUnsafeAuthority,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        authority.enabled.write(output)?;
        write_slice_with(&authority.uses, output, |entry, output| {
            output.record(|output| {
                write_nominal_identity(&entry.callable, output)?;
                write_slice_with(&entry.origins, output, |origin, output| {
                    output.record(|output| match origin {
                        ReviewedUnsafeOrigin::NativeOperation { id, name, .. } => {
                            0u8.write(output)?;
                            id.write(output)?;
                            (*name).to_owned().write(output)
                        }
                        ReviewedUnsafeOrigin::BoundaryContract { atoms } => {
                            1u8.write(output)?;
                            atoms.write(output)
                        }
                    })
                })?;
                write_slice_with(&entry.paths, output, |path, output| {
                    output.record(|output| {
                        match &path.admission {
                            ReviewedUnsafeAdmission::Product => 0u8.write(output)?,
                            ReviewedUnsafeAdmission::Dependency {
                                requester,
                                target,
                                alias,
                            } => {
                                1u8.write(output)?;
                                requester.write(output)?;
                                target.write(output)?;
                                alias.write(output)?;
                            }
                        }
                        write_slice_with(&path.calls, output, write_nominal_identity)
                    })
                })
            })
        })?;
        write_slice_with(&authority.dependencies, output, |dep, output| {
            output.record(|output| {
                dep.alias.write(output)?;
                dep.target.write(output)?;
                dep.admits.write(output)
            })
        })
    })
}

fn read_unsafe_authority<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ReviewedUnsafeAuthority, RecordError> {
    input.record(|input| {
        let enabled = Vec::<UnsafeAtom>::read(input)?;
        let uses = read_vec_with(input, |input| {
            input.record(|input| {
                let callable = read_nominal_identity(input)?;
                let origins = read_vec_with(input, |input| {
                    input.record(|input| match u8::read(input)? {
                        0 => {
                            let id = OperationId::read(input)?;
                            let name = String::read(input)?;
                            let (static_name, static_atoms) = native_operation_authority(&name)
                                .ok_or_else(|| {
                                    input.error("unknown native borrow authority operation")
                                })?;
                            Ok(ReviewedUnsafeOrigin::NativeOperation {
                                id,
                                name: static_name,
                                atoms: static_atoms,
                            })
                        }
                        1 => Ok(ReviewedUnsafeOrigin::BoundaryContract {
                            atoms: Vec::<UnsafeAtom>::read(input)?,
                        }),
                        _ => Err(input.error("unknown ReviewedUnsafeOrigin variant")),
                    })
                })?;
                let paths = read_vec_with(input, |input| {
                    input.record(|input| {
                        let admission = match u8::read(input)? {
                            0 => ReviewedUnsafeAdmission::Product,
                            1 => ReviewedUnsafeAdmission::Dependency {
                                requester: Option::<PackageKeyIdentity>::read(input)?,
                                target: PackageKeyIdentity::read(input)?,
                                alias: String::read(input)?,
                            },
                            _ => return Err(input.error("unknown ReviewedUnsafeAdmission variant")),
                        };
                        let calls = read_vec_with(input, read_nominal_identity)?;
                        Ok(ReviewedUnsafePath { admission, calls })
                    })
                })?;
                Ok(ReviewedUnsafeUse {
                    callable,
                    origins,
                    paths,
                })
            })
        })?;
        let dependencies = read_vec_with(input, |input| {
            input.record(|input| {
                Ok(ReviewedUnsafeDependency {
                    alias: String::read(input)?,
                    target: PackageKeyIdentity::read(input)?,
                    admits: Vec::<UnsafeAtom>::read(input)?,
                })
            })
        })?;
        Ok(ReviewedUnsafeAuthority {
            enabled,
            uses,
            dependencies,
        })
    })
}

fn write_native_execution(
    execution: &ReviewedNativeExecution,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    write_slice_with(&execution.operations, output, |operation, output| {
        output.record(|output| {
            write_nominal_identity(&operation.callable, output)?;
            operation.loads_native_image.write(output)?;
            operation.executes_foreign_code.write(output)?;
            write_slice_with(&operation.call_paths, output, |path, output| {
                write_slice_with(path, output, write_nominal_identity)
            })
        })
    })
}

fn read_native_execution<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ReviewedNativeExecution, RecordError> {
    let operations = read_vec_with(input, |input| {
        input.record(|input| {
            let callable = read_nominal_identity(input)?;
            let loads_native_image = bool::read(input)?;
            let executes_foreign_code = bool::read(input)?;
            let call_paths =
                read_vec_with(input, |input| read_vec_with(input, read_nominal_identity))?;
            Ok(ReviewedNativeExecutionOperation {
                callable,
                loads_native_image,
                executes_foreign_code,
                call_paths,
            })
        })
    })?;
    Ok(ReviewedNativeExecution { operations })
}

fn write_consumed_unit(
    unit: &ConsumedSourceUnit,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        let kind_tag: u8 = match unit.kind() {
            ConsumedSourceUnitKind::PackageAuthored => 0,
            ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Product) => 1,
            ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Build) => 2,
            ConsumedSourceUnitKind::ToolchainVirtual => 3,
            ConsumedSourceUnitKind::ToolchainOwned => 4,
            ConsumedSourceUnitKind::ToolchainContract => 5,
        };
        kind_tag.write(output)?;
        unit.package().write(output)?;
        unit.toolchain_namespace()
            .map(str::to_owned)
            .write(output)?;
        unit.relative_path().to_vec().write(output)?;
        unit.byte_count().write(output)?;
        unit.content_digest().write(output)
    })
}

fn read_consumed_unit<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ConsumedSourceUnit, RecordError> {
    input.record(|input| {
        let kind = match u8::read(input)? {
            0 => ConsumedSourceUnitKind::PackageAuthored,
            1 => ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Product),
            2 => ConsumedSourceUnitKind::PackageGenerated(DependencyScope::Build),
            3 => ConsumedSourceUnitKind::ToolchainVirtual,
            4 => ConsumedSourceUnitKind::ToolchainOwned,
            5 => ConsumedSourceUnitKind::ToolchainContract,
            _ => return Err(input.error("unknown ConsumedSourceUnitKind variant")),
        };
        let package = Option::<PackageKeyIdentity>::read(input)?;
        let toolchain_namespace = Option::<String>::read(input)?;
        let relative_path = Vec::<String>::read(input)?;
        let byte_count = u64::read(input)?;
        let content_digest = <[u8; 32]>::read(input)?;
        ConsumedSourceUnit::from_retained(
            kind,
            package,
            toolchain_namespace,
            relative_path,
            byte_count,
            content_digest,
        )
        .map_err(|reason| input.error(reason))
    })
}

fn write_semantic_binding_candidate(
    candidate: &SemanticBindingReviewCandidate,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        candidate.binding().write(output)?;
        write_service_schema(candidate.service_schema(), output)
    })
}

fn read_semantic_binding_candidate<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<SemanticBindingReviewCandidate, RecordError> {
    input.record(|input| {
        let binding = AcceptedSemanticBinding::read(input)?;
        let service_schema = read_service_schema(input)?;
        if binding.normalized_schema_digest() != service_schema.identity_digest() {
            return Err(input.error("semantic binding candidate schema digest mismatch"));
        }
        Ok(SemanticBindingReviewCandidate::new(binding, service_schema))
    })
}

fn write_provider_id(id: ProviderIdentityId, output: &mut RecordWriter) -> Result<(), RecordError> {
    id.index().write(output)
}

fn read_provider_id<Context>(
    input: &mut RecordReader<'_, Context>,
    table_len: usize,
) -> Result<ProviderIdentityId, RecordError> {
    let raw = u32::read(input)?;
    if raw as usize > table_len {
        return Err(input.error("provider identity id out of table bounds"));
    }
    Ok(ProviderIdentityId::from_index(raw))
}

fn write_service_schema(
    schema: &ServiceSchema,
    output: &mut RecordWriter,
) -> Result<(), RecordError> {
    output.record(|output| {
        let surface = &schema.declaration;
        let texts: Vec<&str> = surface.identities.texts().collect();
        write_slice_with(&texts, output, |text, output| {
            (*text).to_owned().write(output)
        })?;
        write_provider_id(surface.trait_name, output)?;
        surface.trait_package_identity.write(output)?;
        write_slice_with(&surface.receiver_applications, output, |app, output| {
            output.record(|output| {
                write_provider_id(app.application, output)?;
                write_provider_id(app.trait_name, output)?;
                app.trait_package_identity.write(output)?;
                write_slice_with(&app.argument_identities, output, |id, output| {
                    write_provider_id(*id, output)
                })?;
                write_slice_with(&app.lifetime_argument_identities, output, |id, output| {
                    write_provider_id(*id, output)
                })?;
                write_slice_with(&app.requirement_identities, output, |id, output| {
                    write_provider_id(*id, output)
                })
            })
        })?;
        write_slice_with(&surface.methods, output, |method, output| {
            output.record(|output| {
                method.completion.write(output)?;
                method.name.write(output)?;
                method.requirement_owner.write(output)?;
                method.requirement_owner_package_identity.write(output)?;
                write_provider_id(method.requirement_identity, output)?;
                method.parameter_count.write(output)?;
                write_slice_with(&method.parameter_type_identities, output, |id, output| {
                    write_provider_id(*id, output)
                })?;
                method.declared_type_signature.write(output)?;
                write_slice_with(&method.entry_claims, output, |claim, output| {
                    output.record(|output| {
                        claim.parameter_index.write(output)?;
                        write_provider_id(claim.carrier_identity, output)?;
                        claim.domain.write(output)?;
                        claim.predicate_presence.write(output)?;
                        claim.effective_carry.write(output)?;
                        match claim.authority_flow {
                            ServiceEntryAuthorityFlow::Accepts => 0u8.write(output),
                        }
                    })
                })?;
                method.has_result.write(output)?;
                write_provider_id(method.result_type_identity, output)?;
                write_slice_with(&method.result_claims, output, |claim, output| {
                    output.record(|output| {
                        claim.domain.write(output)?;
                        claim.effective_carry.write(output)
                    })
                })?;
                write_slice_with(&method.domain_memberships, output, |membership, output| {
                    output.record(|output| {
                        match membership.subject {
                            ServiceMembershipSubject::Input(index) => {
                                0u8.write(output)?;
                                index.write(output)?;
                            }
                            ServiceMembershipSubject::NormalResult => {
                                1u8.write(output)?;
                            }
                            ServiceMembershipSubject::NormalInput(index) => {
                                2u8.write(output)?;
                                index.write(output)?;
                            }
                        }
                        membership.path.write(output)?;
                        membership.domain.write(output)
                    })
                })?;
                method.service_reach.write(output)?;
                write_slice_with(
                    &method.synchronous_invocations,
                    output,
                    |invocation, output| {
                        output.record(|output| match invocation {
                            SynchronousInvocation::Parameter(parameter) => {
                                0u8.write(output)?;
                                parameter.write(output)
                            }
                            SynchronousInvocation::Service(service) => {
                                1u8.write(output)?;
                                service.write(output)
                            }
                            SynchronousInvocation::ProjectedParameter { parameter, path } => {
                                2u8.write(output)?;
                                parameter.write(output)?;
                                path.write(output)
                            }
                        })
                    },
                )?;
                method.may_suspend.write(output)?;
                method.may_block.write(output)?;
                method.admitted_same_stack_bytes.write(output)?;
                method.terminates_guarantee.write(output)?;
                write_slice_with(&method.termination_premises, output, |premise, output| {
                    output.record(|output| {
                        premise.profile.write(output)?;
                        match premise.subject {
                            ServiceProgressSubject::Parameter(index) => {
                                0u8.write(output)?;
                                index.write(output)?;
                            }
                        }
                        premise.subject_projections.write(output)?;
                        write_slice_with(&premise.establishment_routes, output, |route, output| {
                            output.record(|output| {
                                match route.kind {
                                    ServiceProgressEstablishmentRouteKind::CheckedRequirement => {
                                        0u8.write(output)?
                                    }
                                    ServiceProgressEstablishmentRouteKind::BoundaryRequirement => {
                                        1u8.write(output)?
                                    }
                                }
                                write_provider_id(route.requirement_identity, output)
                            })
                        })
                    })
                })
            })
        })?;
        write_slice_with(&schema.calling_applications, output, |app, output| {
            output.record(|output| {
                write_provider_id(app.requirement, output)?;
                app.abi.write(output)?;
                app.plan.report_fingerprint.write(output)?;
                app.plan.commitment.as_bytes().write(output)?;
                app.plan.promise.as_bytes().write(output)
            })
        })
    })
}

fn read_service_schema<Context>(
    input: &mut RecordReader<'_, Context>,
) -> Result<ServiceSchema, RecordError> {
    input.record(|input| {
        let raw_texts = read_vec_with(input, String::read)?;
        let mut identities = ProviderIdentityTable::default();
        for (expected_slot, text) in raw_texts.iter().enumerate() {
            let interned = identities.intern(text);
            if interned.index() as usize != expected_slot + 1 {
                return Err(input.error("duplicate text in serialized ProviderIdentityTable"));
            }
        }
        let table_len = raw_texts.len();
        let trait_name = read_provider_id(input, table_len)?;
        let trait_package_identity = Option::<PackageKeyIdentity>::read(input)?;
        let receiver_applications = read_vec_with(input, |input| {
            input.record(|input| {
                let application = read_provider_id(input, table_len)?;
                let trait_name = read_provider_id(input, table_len)?;
                let trait_package_identity = Option::<PackageKeyIdentity>::read(input)?;
                let argument_identities =
                    read_vec_with(input, |input| read_provider_id(input, table_len))?;
                let lifetime_argument_identities =
                    read_vec_with(input, |input| read_provider_id(input, table_len))?;
                let requirement_identities =
                    read_vec_with(input, |input| read_provider_id(input, table_len))?;
                Ok(ServiceReceiverApplication {
                    application,
                    trait_name,
                    trait_package_identity,
                    argument_identities,
                    lifetime_argument_identities,
                    requirement_identities,
                })
            })
        })?;
        let methods = read_vec_with(input, |input| {
            input.record(|input| {
                let completion = BoundaryCompletion::read(input)?;
                let name = String::read(input)?;
                let requirement_owner = String::read(input)?;
                let requirement_owner_package_identity = Option::<PackageKeyIdentity>::read(input)?;
                let requirement_identity = read_provider_id(input, table_len)?;
                let parameter_count = usize::read(input)?;
                let parameter_type_identities =
                    read_vec_with(input, |input| read_provider_id(input, table_len))?;
                let declared_type_signature = <[u8; 32]>::read(input)?;
                let entry_claims = read_vec_with(input, |input| {
                    input.record(|input| {
                        let parameter_index = usize::read(input)?;
                        let carrier_identity = read_provider_id(input, table_len)?;
                        let domain = String::read(input)?;
                        let predicate_presence = DomainPredicatePresence::read(input)?;
                        let effective_carry = CarryPolicy::read(input)?;
                        let authority_flow = match u8::read(input)? {
                            0 => ServiceEntryAuthorityFlow::Accepts,
                            _ => return Err(input.error("unknown ServiceEntryAuthorityFlow")),
                        };
                        Ok(ServiceEntryClaim {
                            parameter_index,
                            carrier_identity,
                            domain,
                            predicate_presence,
                            effective_carry,
                            authority_flow,
                        })
                    })
                })?;
                let has_result = bool::read(input)?;
                let result_type_identity = read_provider_id(input, table_len)?;
                let result_claims = read_vec_with(input, |input| {
                    input.record(|input| {
                        Ok(ServiceResultClaim {
                            domain: String::read(input)?,
                            effective_carry: CarryPolicy::read(input)?,
                        })
                    })
                })?;
                let domain_memberships = read_vec_with(input, |input| {
                    input.record(|input| {
                        let subject = match u8::read(input)? {
                            0 => ServiceMembershipSubject::Input(u32::read(input)?),
                            1 => ServiceMembershipSubject::NormalResult,
                            2 => ServiceMembershipSubject::NormalInput(u32::read(input)?),
                            _ => return Err(input.error("unknown ServiceMembershipSubject")),
                        };
                        let path = Vec::<StructuralPlaceSegment<true>>::read(input)?;
                        let domain = String::read(input)?;
                        Ok(ServiceDomainMembership {
                            subject,
                            path,
                            domain,
                        })
                    })
                })?;
                let service_reach = Vec::<String>::read(input)?;
                let synchronous_invocations = read_vec_with(input, |input| {
                    input.record(|input| match u8::read(input)? {
                        0 => Ok(SynchronousInvocation::Parameter(u32::read(input)?)),
                        1 => Ok(SynchronousInvocation::Service(String::read(input)?)),
                        2 => Ok(SynchronousInvocation::ProjectedParameter {
                            parameter: u32::read(input)?,
                            path: Vec::<InvocationPathSegment>::read(input)?,
                        }),
                        _ => Err(input.error("unknown SynchronousInvocation variant")),
                    })
                })?;
                let may_suspend = bool::read(input)?;
                let may_block = bool::read(input)?;
                let admitted_same_stack_bytes = u64::read(input)?;
                let terminates_guarantee = bool::read(input)?;
                let termination_premises = read_vec_with(input, |input| {
                    input.record(|input| {
                        let profile = String::read(input)?;
                        let subject = match u8::read(input)? {
                            0 => ServiceProgressSubject::Parameter(usize::read(input)?),
                            _ => return Err(input.error("unknown ServiceProgressSubject")),
                        };
                        let subject_projections = Vec::<String>::read(input)?;
                        let establishment_routes = read_vec_with(input, |input| {
                            input.record(|input| {
                                let kind = match u8::read(input)? {
                                    0 => ServiceProgressEstablishmentRouteKind::CheckedRequirement,
                                    1 => ServiceProgressEstablishmentRouteKind::BoundaryRequirement,
                                    _ => {
                                        return Err(input.error(
                                            "unknown ServiceProgressEstablishmentRouteKind",
                                        ));
                                    }
                                };
                                let requirement_identity = read_provider_id(input, table_len)?;
                                Ok(ServiceProgressEstablishmentRoute {
                                    kind,
                                    requirement_identity,
                                })
                            })
                        })?;
                        Ok(ServiceProgressPremise {
                            profile,
                            subject,
                            subject_projections,
                            establishment_routes,
                        })
                    })
                })?;
                Ok(ServiceMethod {
                    completion,
                    name,
                    requirement_owner,
                    requirement_owner_package_identity,
                    requirement_identity,
                    parameter_count,
                    parameter_type_identities,
                    declared_type_signature,
                    entry_claims,
                    has_result,
                    result_type_identity,
                    result_claims,
                    domain_memberships,
                    service_reach,
                    synchronous_invocations,
                    may_suspend,
                    may_block,
                    admitted_same_stack_bytes,
                    terminates_guarantee,
                    termination_premises,
                })
            })
        })?;
        let calling_applications = read_vec_with(input, |input| {
            input.record(|input| {
                let requirement = read_provider_id(input, table_len)?;
                let abi = CallingAbiIdentity::read(input)?;
                let report_fingerprint = u64::read(input)?;
                let commitment =
                    BoundaryCallingPlanCommitment::from_digest(<[u8; 32]>::read(input)?);
                let promise = BoundaryCallingPlanPromise::from_digest(<[u8; 32]>::read(input)?);
                Ok(ServiceCallingApplication {
                    requirement,
                    abi,
                    plan: ServiceCallingPlan {
                        report_fingerprint,
                        commitment,
                        promise,
                    },
                })
            })
        })?;
        Ok(ServiceSchema {
            declaration: Arc::new(ServiceSurface {
                trait_name,
                identities,
                trait_package_identity,
                receiver_applications,
                methods,
            }),
            calling_applications,
        })
    })
}

#[cfg(all(test, feature = "legacy-typed-trees"))]
mod tests {
    use super::*;
    use crate::build_session::{PackageBuildSession, PackageSourceBindings};
    use crate::operations::begin_local_project_preparation;
    use crate::review::candidate::{CandidateReview, review_resolved_packages};
    use platform_custody::temporary_directory::TemporaryDirectory;
    use std::fs;

    #[test]
    fn bundled_review_store_round_trips_and_rejects_invalidation_and_tamper() {
        let Some(host) = TargetProfile::host_if_supported() else {
            return;
        };
        let other_target = if host == TargetProfile::LinuxArm64 {
            TargetProfile::WindowsX64
        } else {
            TargetProfile::LinuxArm64
        };
        let library = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../source/library");
        package_compilation::toolchain_library::configure(&library).unwrap();

        let temp = TemporaryDirectory::create("bundled-review-store-verify", false).unwrap();
        let root = temp.path();
        let app = root.join("app");
        fs::create_dir_all(&app).unwrap();
        fs::write(app.join("main.omg"), "machine main() {}\n").unwrap();
        let build_file = app.join("build.omg");
        fs::write(
            &build_file,
            r#"use {omega}/build/dependency.omg;
use main.omg;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: "app" };
    _ = Build::dependency(builder, |dependency|::from_source(Source::Bundled { name: "system" }));
    Build::bind(builder, linux_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, linux_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_arm64::ProgramEntry, |main|::main);
    Build::bind(builder, macos_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, windows_x86_64::ProgramEntry, |main|::main);
    Build::bind(builder, windows_arm64::ProgramEntry, |main|::main);
}
"#,
        )
        .unwrap();

        // Pre-populate bundled-build-store so resolve_build_sources restores
        // `system` without live sources, exercising lazy live Build
        // materialization on a review-store miss as well as warm hits.
        let opened = crate::project::open_products(
            crate::project::ProjectInput::File(&build_file),
            &[host],
            true,
            false,
            &root.join("open-first"),
            Default::default(),
        )
        .unwrap();
        assert!(opened.select(host).is_ok());
        drop(opened);

        let run_review = |tag: &str| {
            let preparation = begin_local_project_preparation(&build_file, &[host], true).unwrap();
            let acquired = preparation.acquire_root().unwrap();
            let mut acquisitions = preparation.source_acquisitions().unwrap();
            let mut session = PackageBuildSession::create(&root.join(tag)).unwrap();
            let resolved = crate::project::resolve_build_sources(
                &mut session,
                acquired,
                &mut acquisitions,
                Default::default(),
            )
            .unwrap();
            let closure = resolved.sources.into_source_closure();
            let target_closure = closure.for_exact_target(host);
            let mut bindings = PackageSourceBindings::for_closure(&closure);
            let reviews = review_resolved_packages(
                CandidateReview {
                    target_closure: &target_closure,
                    root_build_snapshot: None,
                },
                &mut session,
                &mut bindings,
                &resolved.builds,
            )
            .unwrap();
            session.close().unwrap();
            (closure, resolved.builds, reviews)
        };

        clear_in_process_bundled_reviews();
        let (closure_1, builds_1, reviews_1) = run_review("review-1");
        // Drop in-process warm table so the second run must read and verify from disk.
        clear_in_process_bundled_reviews();
        let (_, _, reviews_2) = run_review("review-2");
        assert_eq!(reviews_1.reviews().len(), reviews_2.reviews().len());
        let handoff_bytes = |handoff: &PackageBuildHandoff| {
            let mut writer = RecordWriter::new(review_record_limits());
            write_build_handoff(handoff, &mut writer).unwrap();
            writer.finish()
        };
        for (index, (left, right)) in reviews_1
            .reviews()
            .iter()
            .zip(reviews_2.reviews().iter())
            .enumerate()
        {
            assert_eq!(left.key, right.key, "review[{index}].key");
            assert_eq!(
                left.resolution, right.resolution,
                "review[{index}].resolution"
            );
            assert_eq!(
                left.source_consumption_commitment, right.source_consumption_commitment,
                "review[{index}].source_consumption_commitment"
            );
            assert_eq!(
                left.handoff_source_consumption_commitment,
                right.handoff_source_consumption_commitment,
                "review[{index}].handoff_source_consumption_commitment"
            );
            assert_eq!(
                left.selected_build_machine_identity, right.selected_build_machine_identity,
                "review[{index}].selected_build_machine_identity"
            );
            assert!(
                left.preparations == right.preparations,
                "review[{index}].preparations"
            );
            assert!(
                left.unsafe_authority == right.unsafe_authority,
                "review[{index}].unsafe_authority"
            );
            assert!(
                left.native_execution == right.native_execution,
                "review[{index}].native_execution"
            );
            assert_eq!(
                left.build_observation_summary, right.build_observation_summary,
                "review[{index}].build_observation_summary"
            );
            assert_eq!(
                left.restricted_build_requests, right.restricted_build_requests,
                "review[{index}].restricted_build_requests"
            );
            assert_eq!(
                left.semantic_bindings, right.semantic_bindings,
                "review[{index}].semantic_bindings"
            );
            assert!(
                left.semantic_binding_candidates == right.semantic_binding_candidates,
                "review[{index}].semantic_binding_candidates"
            );
            assert!(
                handoff_bytes(&left.build_handoff) == handoff_bytes(&right.build_handoff),
                "review[{index}].build_handoff canonical bytes"
            );
            assert_eq!(
                left.policy_commitment, right.policy_commitment,
                "review[{index}].policy_commitment"
            );
            assert!(
                left.policy_rows == right.policy_rows,
                "review[{index}].policy_rows"
            );
            assert!(
                left.policy.canonical_bytes().unwrap() == right.policy.canonical_bytes().unwrap(),
                "review[{index}].policy canonical_bytes"
            );
            // `selected_providers` and `native_bindings` contain `PackagePolicyServiceMethod`,
            // whose record-local `ProviderIdentityTable` mint order is not part of the canonical
            // encoding (verified above via exact `canonical_bytes` and `policy_rows` equality).
            assert_eq!(left.policy.schema_version, right.policy.schema_version);
            assert_eq!(left.policy.package, right.policy.package);
            assert_eq!(left.policy.target, right.policy.target);
            assert!(
                left.policy.public_api == right.policy.public_api,
                "review[{index}].policy.public_api"
            );
            assert!(
                left.policy.callables == right.policy.callables,
                "review[{index}].policy.callables"
            );
            assert!(
                left.policy.terminal_permissions == right.policy.terminal_permissions,
                "review[{index}].policy.terminal_permissions"
            );
            assert!(
                left.policy.representation == right.policy.representation,
                "review[{index}].policy.representation"
            );
            assert!(
                left.policy.external_supplies == right.policy.external_supplies,
                "review[{index}].policy.external_supplies"
            );
            assert!(
                left.policy.dangerous_capabilities == right.policy.dangerous_capabilities,
                "review[{index}].policy.dangerous_capabilities"
            );
            assert!(
                left.policy.slack_uses == right.policy.slack_uses,
                "review[{index}].policy.slack_uses"
            );
            assert!(
                left.policy.semantic_dependencies == right.policy.semantic_dependencies,
                "review[{index}].policy.semantic_dependencies"
            );
            assert!(
                left.policy.boundary_applications == right.policy.boundary_applications,
                "review[{index}].policy.boundary_applications"
            );
            assert!(
                left.policy.service_audits == right.policy.service_audits,
                "review[{index}].policy.service_audits"
            );
            assert!(
                left.policy.restricted_build_requests == right.policy.restricted_build_requests,
                "review[{index}].policy.restricted_build_requests"
            );
            assert!(
                left.policy.component_assumptions == right.policy.component_assumptions,
                "review[{index}].policy.component_assumptions"
            );
        }

        let system_custody = closure_1
            .custodies()
            .iter()
            .find(|custody| custody.key().name().as_str() == "system")
            .expect("system must be in closure");
        let system_scope =
            crate::resolution::PackageCompilationScope::new(&closure_1, system_custody.key());
        let mut system_binding = None;
        let system_inputs = system_scope
            .compilation_inputs_reusing(&mut system_binding)
            .unwrap()
            .with_compilation_purpose(DependencyPurpose::Product)
            .unwrap();

        let (bundled_store_key, evaluated) = builds_1
            .bundled_review_context(&system_inputs)
            .unwrap()
            .expect("system must expose bundled review context");
        let compiler_id = crate::dependencies::compiler_input_identity().unwrap();
        let toolchain_root = package_compilation::toolchain_library::root().unwrap();
        let dep_snapshot = BuildSnapshotRequest::for_activation(true);

        let base_key = compute_review_store_key(
            compiler_id,
            &toolchain_root,
            bundled_store_key,
            system_custody.key(),
            system_custody.resolution(),
            DependencyPurpose::Product,
            host,
            Some(host),
            &dep_snapshot,
            &system_inputs,
            &evaluated,
        )
        .expect("bundled system must produce a review store key");

        // Negative 1: mutated compiler identity produces a different key.
        let mut other_compiler = compiler_id;
        other_compiler[0] ^= 0x01;
        let key_other_compiler = compute_review_store_key(
            other_compiler,
            &toolchain_root,
            bundled_store_key,
            system_custody.key(),
            system_custody.resolution(),
            DependencyPurpose::Product,
            host,
            Some(host),
            &dep_snapshot,
            &system_inputs,
            &evaluated,
        )
        .unwrap();
        assert_ne!(base_key, key_other_compiler);

        // Negative 2: different target profile produces a different key.
        let key_other_target = compute_review_store_key(
            compiler_id,
            &toolchain_root,
            bundled_store_key,
            system_custody.key(),
            system_custody.resolution(),
            DependencyPurpose::Product,
            other_target,
            Some(host),
            &dep_snapshot,
            &system_inputs,
            &evaluated,
        )
        .unwrap();
        assert_ne!(base_key, key_other_target);

        // Negative 3: different compilation purpose produces a different key.
        let key_other_purpose = compute_review_store_key(
            compiler_id,
            &toolchain_root,
            bundled_store_key,
            system_custody.key(),
            system_custody.resolution(),
            DependencyPurpose::Build,
            host,
            Some(host),
            &dep_snapshot,
            &system_inputs,
            &evaluated,
        )
        .unwrap();
        assert_ne!(base_key, key_other_purpose);

        // Negative 4: different toolchain root produces a different key.
        let key_other_root = compute_review_store_key(
            compiler_id,
            &toolchain_root.join("other"),
            bundled_store_key,
            system_custody.key(),
            system_custody.resolution(),
            DependencyPurpose::Product,
            host,
            Some(host),
            &dep_snapshot,
            &system_inputs,
            &evaluated,
        )
        .unwrap();
        assert_ne!(base_key, key_other_root);

        // Negative 5: mutated source content digest produces a different key.
        let mut mutated_resolution = system_custody.resolution().clone();
        if let ImmutableSourceResolution::Bundled { content } = &mut mutated_resolution {
            *content = build_consent::source_acquisition::SourceContentDigest::derive(
                b"mutated-bundled-source-content",
            );
        }
        let key_other_source = compute_review_store_key(
            compiler_id,
            &toolchain_root,
            bundled_store_key,
            system_custody.key(),
            &mutated_resolution,
            DependencyPurpose::Product,
            host,
            Some(host),
            &dep_snapshot,
            &system_inputs,
            &evaluated,
        )
        .unwrap();
        assert_ne!(base_key, key_other_source);

        // Negative 6: non-dependency snapshot request is refused.
        assert!(
            compute_review_store_key(
                compiler_id,
                &toolchain_root,
                bundled_store_key,
                system_custody.key(),
                system_custody.resolution(),
                DependencyPurpose::Product,
                host,
                Some(host),
                &BuildSnapshotRequest::for_activation(false),
                &system_inputs,
                &evaluated,
            )
            .is_none()
        );

        // Negative 7: local root package is never eligible.
        let root_custody = closure_1.custody(closure_1.graph().root()).unwrap();
        assert!(
            compute_review_store_key(
                compiler_id,
                &toolchain_root,
                bundled_store_key,
                root_custody.key(),
                root_custody.resolution(),
                DependencyPurpose::Product,
                host,
                Some(host),
                &dep_snapshot,
                &system_inputs,
                &evaluated,
            )
            .is_none()
        );

        // Positive + Tamper codec verification against the persisted disk record.
        clear_in_process_bundled_reviews();
        let loaded = load_record(base_key)
            .expect("bundled system review store entry must exist after review");
        assert!(
            !loaded.policy_rows.is_empty(),
            "system review must exercise non-empty canonical policy rows"
        );
        let encoded = encode_verified_entry(base_key, &loaded).unwrap();
        let round_tripped = decode_verified_entry(base_key, &encoded).unwrap();
        assert!(
            round_tripped == *loaded,
            "decoded bundled review record must match original record"
        );

        assert!(decode_verified_entry(base_key, b"OMGREV00short").is_err());
        assert!(decode_verified_entry(key_other_compiler, &encoded).is_err());
        assert!(decode_verified_entry(key_other_target, &encoded).is_err());
        assert!(decode_verified_entry(key_other_source, &encoded).is_err());

        for offset in [
            0usize,
            RECORD_MAGIC.len(),
            RECORD_MAGIC.len() + 32,
            encoded.len() - 1,
        ] {
            let mut tampered = encoded.clone();
            tampered[offset] ^= 0x5A;
            assert!(
                decode_verified_entry(base_key, &tampered).is_err(),
                "tampered byte at offset {offset} must be rejected"
            );
        }
        let mut with_trailing = encoded.clone();
        with_trailing.push(0);
        assert!(decode_verified_entry(base_key, &with_trailing).is_err());

        // Negative 8: isolated on-disk store round-trip and tamper rejection.
        let isolated_store = PrivateArtifactStoreRoot::open_at(
            root.canonicalize().unwrap().join("isolated-review-store"),
        )
        .unwrap();
        store_record_to(&isolated_store, base_key, &loaded);
        let reloaded = load_record_from(&isolated_store, base_key)
            .expect("valid persisted record must reload from isolated store");
        assert!(
            *reloaded == *loaded,
            "reloaded isolated store record must match original record"
        );

        let mut tampered_disk = encoded.clone();
        let last_index = tampered_disk.len() - 1;
        tampered_disk[last_index] ^= 0xA5;
        let mut name_buffer = [0u8; 68];
        let entry_name = entry_file_name(&base_key, &mut name_buffer);
        isolated_store
            .write_verified_entry(entry_name, &tampered_disk)
            .unwrap();
        assert!(
            load_record_from(&isolated_store, base_key).is_none(),
            "tampered persisted entry on disk must fail closed to None"
        );
    }
}
