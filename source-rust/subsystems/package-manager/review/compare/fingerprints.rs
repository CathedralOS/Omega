// We compute domain-separated SHA-256 comparison fingerprints
// (`PackagePolicyChangeFingerprint`) binding both inert policy rows and fresh
// issuer provenance (source consumption commitment, policy commitment, selected
// build machine identity, and build observation commitment), along with paths,
// occurrence contexts, and change flags.

use super::{
    PackagePolicyChangeFingerprint, PackagePolicyChangeKind, PackagePolicyDependencyPath,
    PackagePolicyPackageChange, PackagePolicyReplacementSite,
};
use crate::declarations::PackageKey;
use crate::lock::PackageLockTarget;
use crate::lock::{PackageAcceptanceRow, PackageCheckedContext};
use crate::resolution::graph::CanonicalSourceClosureSubject;
use crate::review::{CompilerIssuedPackageReview, candidate::build_observation_commitment};
use review_evidence::record::PACKAGE_POLICY_ROW_VERSION;
use semantic_vocabulary::PackageKeyIdentity;

pub(super) fn context(
    accepted: Option<&PackageLockTarget>,
    source: &CanonicalSourceClosureSubject,
) -> wire::crypto::blake3::Hasher {
    let mut hash = wire::crypto::blake3::Hasher::new();
    field(&mut hash, b"OMEGA-PACKAGE-POLICY-COMPARISON-CONTEXT\0");
    let [v0, v1] = 4_u16.to_le_bytes();
    let [r0, r1] = PACKAGE_POLICY_ROW_VERSION.to_le_bytes();
    hash.update(&[v0, v1, r0, r1, u8::from(accepted.is_some())]);
    if let Some(accepted) = accepted {
        field(&mut hash, accepted.source().canonical_bytes());
    }
    field(&mut hash, source.canonical_bytes());
    hash
}

pub(super) fn package_context(
    hash: &mut wire::crypto::blake3::Hasher,
    key: &PackageKey,
    key_identity: PackageKeyIdentity,
    baseline_context: Option<PackageCheckedContext>,
    baseline: &[PackageAcceptanceRow],
    candidate: Option<&CompilerIssuedPackageReview>,
    rows: &[PackageAcceptanceRow],
) {
    field(hash, &key_identity.digest());
    checked_context(hash, baseline_context);
    row_set(hash, baseline);
    checked_context(
        hash,
        candidate.map(CompilerIssuedPackageReview::checked_context),
    );
    row_set(hash, rows);
    if let Some(candidate) = candidate {
        let source_commitment = candidate.source_consumption_commitment().digest();
        let policy_commitment = candidate.policy_commitment();
        let observation_commitment = candidate
            .build_observation_summary()
            .map(build_observation_commitment);
        crate::review::timings::note(|| {
            format!(
                "policy_comparison package={} source={} policy={} build={:?} observation={}",
                key.name().as_str(),
                crate::Hex(&source_commitment),
                crate::Hex(&policy_commitment),
                candidate.selected_build_machine_identity(),
                observation_commitment
                    .as_ref()
                    .map(|digest| crate::Hex(digest).to_string())
                    .unwrap_or_else(|| "none".to_owned()),
            )
        });
        field(hash, &source_commitment);
        field(hash, &policy_commitment);
        field(hash, candidate.selected_build_machine_identity().as_bytes());
        hash.update(&[u8::from(observation_commitment.is_some())]);
        if let Some(observation) = observation_commitment {
            field(hash, &observation);
        }
    }
}

pub(super) fn finish_package(
    context: PackagePolicyChangeFingerprint,
    package: &mut PackagePolicyPackageChange,
    key_identity: PackageKeyIdentity,
) {
    let mut hash = wire::crypto::blake3::Hasher::new();
    field(&mut hash, b"OMEGA-PACKAGE-POLICY-PACKAGE-CHANGE\0");
    hash.update(&3_u16.to_le_bytes());
    field(&mut hash, &context.digest());
    field(&mut hash, &key_identity.digest());
    path(&mut hash, package.baseline_path.as_ref());
    path(&mut hash, package.candidate_path.as_ref());
    context_set(&mut hash, &package.baseline_occurrence_contexts);
    context_set(&mut hash, &package.candidate_occurrence_contexts);
    hash.update(&[
        u8::from(package.source_changed),
        u8::from(package.source_association_changed),
        u8::from(package.audit_recommended),
    ]);
    package.fingerprint = PackagePolicyChangeFingerprint(hash.finalize().into());
    if package.rows.is_empty() {
        return;
    }
    let mut row_prefix = wire::crypto::blake3::Hasher::new();
    field(&mut row_prefix, b"OMEGA-PACKAGE-POLICY-ROW-CHANGE\0");
    row_prefix.update(&2_u16.to_le_bytes());
    field(&mut row_prefix, &package.fingerprint.digest());
    for delta in &mut package.rows {
        let mut hash = row_prefix.clone();
        checked_context(&mut hash, delta.baseline_context);
        checked_context(&mut hash, delta.candidate_context);
        let change_tag = match delta.change {
            PackagePolicyChangeKind::Added => 1,
            PackagePolicyChangeKind::Removed => 2,
            PackagePolicyChangeKind::Changed => 3,
        };
        hash.update(&[
            change_tag,
            u8::from(delta.requires_decision),
            u8::from(delta.audit_recommended),
        ]);
        for value in [delta.baseline.as_ref(), delta.candidate.as_ref()] {
            hash.update(&[u8::from(value.is_some())]);
            if let Some(value) = value {
                row(&mut hash, value);
            }
        }
        delta.fingerprint = PackagePolicyChangeFingerprint(hash.finalize().into());
    }
}

#[inline]
fn checked_context(
    hash: &mut wire::crypto::blake3::Hasher,
    context: Option<PackageCheckedContext>,
) {
    if let Some(context) = context {
        hash.update(&[1, u8::from(!context.purpose().is_product())]);
        field(hash, context.target().target_name().as_bytes());
        if let Some(profile) = context.build_execution_profile() {
            hash.update(&[1]);
            field(hash, profile.target_name().as_bytes());
        } else {
            hash.update(&[0]);
        }
    } else {
        hash.update(&[0]);
    }
}

fn context_set(hash: &mut wire::crypto::blake3::Hasher, contexts: &[PackageCheckedContext]) {
    hash.update(&(contexts.len() as u64).to_le_bytes());
    for context in contexts {
        checked_context(hash, Some(*context));
    }
}

fn row_set(hash: &mut wire::crypto::blake3::Hasher, rows: &[PackageAcceptanceRow]) {
    hash.update(&(rows.len() as u64).to_le_bytes());
    for value in rows {
        row(hash, value);
    }
}

pub(super) fn source_replacement(
    context: PackagePolicyChangeFingerprint,
    site: &PackagePolicyReplacementSite,
    baseline: &PackageKey,
    candidate: &PackageKey,
) -> PackagePolicyChangeFingerprint {
    let mut hash = wire::crypto::blake3::Hasher::new();
    field(&mut hash, b"OMEGA-PACKAGE-POLICY-SOURCE-REPLACEMENT\0");
    hash.update(&1_u16.to_le_bytes());
    field(&mut hash, &context.digest());
    match site {
        PackagePolicyReplacementSite::Root => {
            hash.update(&[0]);
        }
        PackagePolicyReplacementSite::Dependency {
            requester,
            purpose,
            alias,
        } => {
            hash.update(&[1]);
            field(&mut hash, &requester.identity().digest());
            hash.update(&[u8::from(!purpose.is_product())]);
            field(&mut hash, alias.as_str().as_bytes());
        }
    }
    field(&mut hash, &baseline.identity().digest());
    field(&mut hash, &candidate.identity().digest());
    PackagePolicyChangeFingerprint(hash.finalize().into())
}
#[inline]
fn row(hash: &mut wire::crypto::blake3::Hasher, value: &PackageAcceptanceRow) {
    hash.update(&[value.kind().canonical_tag()]);
    field(hash, value.key_bytes());
    field(hash, value.canonical_bytes());
    field(hash, value.canonical_text().as_bytes());
    hash.update(&[
        u8::from(value.initial_requires_decision()),
        u8::from(value.update_requires_decision()),
        u8::from(value.audit_recommended_when_present()),
        u8::from(value.audit_recommended_on_change()),
    ]);
}
fn path(hash: &mut wire::crypto::blake3::Hasher, value: Option<&PackagePolicyDependencyPath>) {
    hash.update(&[u8::from(value.is_some())]);
    if let Some(value) = value {
        field(hash, &value.root.digest());
        hash.update(&(value.steps.len() as u64).to_le_bytes());
        for step in &value.steps {
            field(hash, &step.requester.digest());
            let mut step_meta = [0u8; 9];
            step_meta[0] = u8::from(!step.purpose.is_product());
            step_meta[1..].copy_from_slice(&(step.dependency_index as u64).to_le_bytes());
            hash.update(&step_meta);
            field(hash, step.alias.as_bytes());
            field(hash, &step.target.digest());
        }
    }
}
#[inline]
fn field(hash: &mut wire::crypto::blake3::Hasher, bytes: &[u8]) {
    hash.update(&(bytes.len() as u64).to_le_bytes());
    hash.update(bytes);
}
