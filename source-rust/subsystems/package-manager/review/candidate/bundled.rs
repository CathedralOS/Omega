//! Identify and validate checked occurrences in the session's bundled store.

use super::occurrences::{CompletedOccurrence, OccurrenceFacts, PackageReviewOccurrence};
use super::review_set::CompilerIssuedPackageReview;
use crate::declarations::DependencyPurpose;
use crate::project::BundledStore;
use build_consent::source_acquisition::{ImmutableSourceResolution, SourceLineage};
use package_compilation::PackageCompilationInputs;
use package_compilation::build_execution::BuildSnapshotRequest;
use project_build::build_evaluation_result::EvaluatedBuild;
use project_build::build_evaluation_result::bundled_record::write_evaluated_build;
use record_storage::{RecordLimits, RecordWriter};
use std::path::Path;
use std::sync::Arc;
use target::TargetProfile;
use wire::digest_encoder::DomainDigestEncoder;

const KEY_DOMAIN: &[u8] = b"omega-bundled-package-review-v2\0";
const EVALUATED_DOMAIN: &[u8] = b"omega-bundled-review-evaluated-build-v2\0";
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
    review: CompilerIssuedPackageReview,
    policy_bytes: usize,
    facts: Arc<OccurrenceFacts>,
}

pub(crate) fn is_eligible_bundled_review_evaluated(evaluated: &EvaluatedBuild) -> bool {
    evaluated.restricted_build_requests.is_empty() && evaluated.preparations.is_empty()
}

pub(super) fn review_key(
    compiler_identity: [u8; 32],
    toolchain_root: &Path,
    bundled_store_key: [u8; 32],
    occurrence: &PackageReviewOccurrence<'_>,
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
    let package_key = occurrence.key;
    let SourceLineage::Bundled { library, directory } = package_key.source_lineage() else {
        return None;
    };
    let ImmutableSourceResolution::Bundled { content } = occurrence.resolution else {
        return None;
    };
    let inputs_digest = inputs.structural_content_digest();
    let evaluated_digest = evaluated_build_product_digest(evaluated).ok()?;

    let mut hasher = DomainDigestEncoder::new(KEY_DOMAIN);
    hasher.bytes(&compiler_identity);
    hasher.bytes(toolchain_root.as_os_str().as_encoded_bytes());
    hasher.bytes(&bundled_store_key);
    hasher.bytes(package_key.name().as_str().as_bytes());
    hasher.bytes(&package_key.identity().digest());
    hasher.bytes(library.digest());
    hasher.bytes(directory.as_str().as_bytes());
    hasher.bytes(content.digest());
    hasher.u64(match occurrence.purpose {
        DependencyPurpose::Product => 1,
        DependencyPurpose::Build => 2,
    });
    hasher.bytes(occurrence.checked_target.target_name().as_bytes());
    match execution_profile {
        Some(profile) => {
            hasher.bool(true);
            hasher.bytes(profile.target_name().as_bytes());
        }
        None => hasher.bool(false),
    }
    hasher.bytes(&inputs_digest);
    hasher.bytes(&evaluated_digest);
    Some(hasher.finish())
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
    if let Some(eval) = &mut config.native_binding_evaluation {
        normalize_native_evaluation(eval);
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
    Ok(DomainDigestEncoder::content(
        EVALUATED_DOMAIN,
        &writer.finish(),
    ))
}

pub(super) fn load_verified_occurrence(
    store: &BundledStore,
    key: [u8; 32],
    occurrence: &PackageReviewOccurrence<'_>,
    inputs: &PackageCompilationInputs,
    evaluated: &EvaluatedBuild,
    execution_profile: Option<TargetProfile>,
) -> Option<CompletedOccurrence> {
    let record = store.review(&key)?;
    if !matches_occurrence(
        &record.review,
        occurrence,
        inputs,
        evaluated,
        execution_profile,
    ) {
        return None;
    }
    let mut review = record.review.clone();
    review.build_evaluation_usage = evaluated.configuration.evaluation_usage;
    Some(CompletedOccurrence {
        review,
        facts: Arc::clone(&record.facts),
        policy_bytes: record.policy_bytes,
        retained_source: None,
        retained_product: None,
    })
}

fn matches_occurrence(
    record: &CompilerIssuedPackageReview,
    occurrence: &PackageReviewOccurrence<'_>,
    inputs: &PackageCompilationInputs,
    evaluated: &EvaluatedBuild,
    execution_profile: Option<TargetProfile>,
) -> bool {
    if !is_eligible_bundled_review_evaluated(evaluated) {
        return false;
    }
    if &record.key != occurrence.key || &record.resolution != occurrence.resolution {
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

pub(super) fn store_verified_occurrence(
    store: &mut BundledStore,
    key: [u8; 32],
    completed: &CompletedOccurrence,
) {
    let review = &completed.review;
    if !review.restricted_build_requests.is_empty() || !review.preparations.is_empty() {
        return;
    }
    store.retain_review(
        key,
        BundledReviewRecord {
            review: review.clone(),
            policy_bytes: completed.policy_bytes,
            facts: Arc::clone(&completed.facts),
        },
    );
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declarations::{PackageKey, PackageName};
    use build_consent::source_acquisition::{SourceContentDigest, SourceRelativePath};
    use package_compilation::build_declarations::BuildDeclarationKind;
    use package_compilation::{
        PackageBuildHandoff, PackageDependencyClosure, PackageSourceConsumptionCommitment,
    };
    use project_build::{ReviewedNativeExecution, ReviewedUnsafeAuthority};
    use review_evidence::encoding::PACKAGE_POLICY_BASELINE_VERSION;
    use review_evidence::record::PackagePolicyBaseline;
    use review_evidence::record::{
        PackagePolicyBoundaryApplications, PackagePolicyCallables, PackagePolicyPublicApi,
        PackagePolicyRepresentation, PackagePolicySelectedProviders,
        PackagePolicyTerminalPermissions, PackageReviewRepresentationArchitecture,
        PackageReviewRepresentationObjectFormat, PackageReviewRepresentationTarget,
        PackageReviewRepresentationTargetProfile,
    };
    use semantic_vocabulary::PackageKeyIdentity;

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

    fn minimal_record(package_name: &str) -> BundledReviewRecord {
        let target = TargetProfile::LinuxX64;
        let key = PackageKey::new(
            PackageName::parse(package_name).unwrap(),
            SourceLineage::Bundled {
                library: SourceContentDigest::derive(b"library"),
                directory: SourceRelativePath::parse(package_name).unwrap(),
            },
        );
        let handoff_package = key.identity();
        let policy = minimal_policy(handoff_package, target);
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
            review: CompilerIssuedPackageReview {
                key,
                resolution: ImmutableSourceResolution::Bundled {
                    content: SourceContentDigest::derive(package_name.as_bytes()),
                },
                preparations: Vec::new(),
                restricted_build_requests: Vec::new(),
                build_evaluation_usage: None,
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
                native_bindings: Arc::from([]),
                policy,
                policy_rows,
                policy_commitment,
            },
            policy_bytes: policy_canonical_bytes.len(),
            facts: Arc::new(OccurrenceFacts {
                consumed_units: Vec::new(),
                handoff_consumed_units: None,
                component_description: None,
            }),
        }
    }

    #[test]
    fn review_lookup_checks_the_whole_digest_across_growth_and_replacement() {
        let mut store = BundledStore::default();
        let record = minimal_record("first");
        let replacement = minimal_record("replacement");
        // Deliberately collide every probe seed and vary only the final byte.
        let key = |tag| {
            let mut key = [0x44; 32];
            key[31] = tag;
            key
        };
        for tag in (0..48).rev() {
            store.retain_review(key(tag), record.clone());
        }
        store.retain_review(key(17), replacement.clone());
        for tag in 0..48 {
            let expected = if tag == 17 { &replacement } else { &record };
            assert_eq!(store.review(&key(tag)), Some(expected));
        }
        assert!(store.review(&key(49)).is_none());
        assert!(BundledStore::default().review(&key(17)).is_none());
    }

    #[test]
    fn review_and_evaluated_build_have_distinct_blake3_domains() {
        let bytes = b"immutable bundled input";
        let mut framed = KEY_DOMAIN.to_vec();
        framed.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        framed.extend_from_slice(bytes);
        let expected: [u8; 32] = wire::crypto::blake3::hash(&framed).into();
        assert_eq!(DomainDigestEncoder::content(KEY_DOMAIN, bytes), expected);
        assert_ne!(
            DomainDigestEncoder::content(EVALUATED_DOMAIN, bytes),
            expected
        );
    }
}
