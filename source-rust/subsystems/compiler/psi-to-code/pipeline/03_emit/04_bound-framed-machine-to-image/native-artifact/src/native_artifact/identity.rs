// Serializes the domain-separated BLAKE3 identity preimages (`derive_native_artifact_identity` and `foreign_call_custody_digest`) for direct and dynamic native artifacts.

use super::{
    NativeArtifactIdentity, NativePhysicalEvidenceScope, NativeProviderExecution,
    NativeSelectedProviderPlan,
};
use crate::digest_encoder::DomainDigestEncoder;
use crate::physical::derivation::hashing::{
    hash_call_site_owner, hash_normalized_foreign_mechanism, hash_provider_execution_record,
};
use terminal_authority_receipts::{
    TerminalAuthorityPermissionPolicyIdentity, TerminalAuthorityPolicyIdentity,
};

const NATIVE_ARTIFACT_IDENTITY_DOMAIN: &[u8] = b"omega.native-artifact.blake3.v20\0";

// Derived physical evidence and its gaps are intentionally excluded from this preimage so
// artifact identity stays independent of any second audit pass over the emitted bytes.
pub(super) struct NativeArtifactIdentityFields<'a> {
    pub(super) physical_entry_requirements: Option<&'a image_emission::PhysicalEntryRequirements>,
    pub(super) terminal_artifact_identity: [u8; 32],
    pub(super) installation_assumptions:
        Vec<&'a installation_conditions::InstallationEnvironmentAssumption>,
    pub(super) target: target::NativeTarget,
    pub(super) object_text_bytes: &'a [u8],
    pub(super) image_bytes: &'a [u8],
    pub(super) final_text_bytes: &'a [u8],
    pub(super) image_subsystem: Option<u16>,
    pub(super) output_file_name: &'a str,
    pub(super) output_format: &'a str,
    pub(super) output_counts: [usize; 8],
    pub(super) callback_placement_identity_report_fingerprint: u64,
    pub(super) final_image_symbol_digest: [u8; 32],
    pub(super) executable_region_inventory_digest: [u8; 32],
    pub(super) executable_region_inventory_report_fingerprint: u64,
    pub(super) selected_provider_closure_digest: [u8; 32],
    pub(super) foreign_call_custody_digest: [u8; 32],
    pub(super) selected_provider_plans: &'a [NativeSelectedProviderPlan],
    pub(super) native_supply_digest: [u8; 32],
    pub(super) provider_executions: &'a [NativeProviderExecution],
    pub(super) terminal_authority_policy_identity: TerminalAuthorityPolicyIdentity,
    pub(super) terminal_authority_permission_policy_identity:
        Option<TerminalAuthorityPermissionPolicyIdentity>,
    pub(super) terminal_authority_closure_review_identity: [u8; 32],
    pub(super) boundary_application_coverage_identity: Option<[u8; 32]>,
    pub(super) physical_evidence_scope: &'a NativePhysicalEvidenceScope,
}

struct ParallelDigestEncoder {
    hasher: wire::crypto::blake3::Hasher,
    byte_count: usize,
}

impl ParallelDigestEncoder {
    fn new(domain: &[u8]) -> Self {
        let mut hasher = wire::crypto::blake3::Hasher::new();
        if !domain.is_empty() {
            hasher.update(domain);
        }
        Self {
            hasher,
            byte_count: domain.len(),
        }
    }

    #[inline]
    fn raw(&mut self, bytes: &[u8]) {
        if !bytes.is_empty() {
            self.hasher.update(bytes);
            self.byte_count += bytes.len();
        }
    }

    #[inline]
    fn byte(&mut self, value: u8) {
        self.raw(&[value]);
    }

    #[inline]
    fn len(&mut self, field_length: usize) {
        self.raw(&(field_length as u64).to_le_bytes());
    }

    #[inline]
    fn u64(&mut self, value: u64) {
        self.raw(&value.to_le_bytes());
    }

    #[inline]
    fn bytes(&mut self, bytes: &[u8]) {
        self.len(bytes.len());
        self.raw(bytes);
    }

    fn bytes_parallel(&mut self, bytes: &[u8]) {
        const PARALLEL_THRESHOLD: usize = 128 * 1024;
        const BATCH_CHUNKS: usize = 256;
        self.len(bytes.len());
        if worker_budget::current_workers() <= 1 || bytes.len() < PARALLEL_THRESHOLD {
            self.raw(bytes);
            return;
        }
        let chunk_len = wire::crypto::blake3::CHUNK_LEN_BYTES;
        let remainder_in_chunk = self.byte_count % chunk_len;
        let align_prefix_len = if remainder_in_chunk == 0 {
            0
        } else {
            chunk_len - remainder_in_chunk
        };
        if bytes.len() <= align_prefix_len + chunk_len {
            self.raw(bytes);
            return;
        }
        self.raw(&bytes[..align_prefix_len]);
        debug_assert_eq!(self.byte_count % chunk_len, 0);
        let aligned_bytes = &bytes[align_prefix_len..];
        let full_chunk_count = (aligned_bytes.len() - 1) / chunk_len;
        let base_chunk_counter = (self.byte_count / chunk_len) as u64;
        let mut chaining_values = vec![[0u32; 8]; full_chunk_count];
        {
            use worker_budget::prelude::*;
            chaining_values
                .par_chunks_mut(BATCH_CHUNKS)
                .enumerate()
                .for_each(|(batch_index, batch_cvs)| {
                    let start_chunk = batch_index * BATCH_CHUNKS;
                    let byte_start = start_chunk * chunk_len;
                    let byte_end = (start_chunk + batch_cvs.len()) * chunk_len;
                    wire::crypto::blake3::hash_full_chunks_range(
                        &aligned_bytes[byte_start..byte_end],
                        base_chunk_counter + start_chunk as u64,
                        batch_cvs,
                    );
                });
        }
        self.hasher.add_full_chunk_chaining_values(&chaining_values);
        let consumed_bytes = full_chunk_count * chunk_len;
        self.byte_count += consumed_bytes;
        self.raw(&aligned_bytes[consumed_bytes..]);
    }

    #[inline]
    fn finish(self) -> [u8; 32] {
        self.hasher.finalize().into()
    }
}

pub(super) fn derive_native_artifact_identity(
    fields: NativeArtifactIdentityFields<'_>,
) -> NativeArtifactIdentity {
    // @Volatile: version tag `v20` and field order must stay in sync with replay callers.
    let mut digest = ParallelDigestEncoder::new(NATIVE_ARTIFACT_IDENTITY_DOMAIN);
    digest.raw(&fields.terminal_artifact_identity);
    hash_physical_entry_requirements(&mut digest, fields.physical_entry_requirements);
    digest.u64(fields.installation_assumptions.len() as u64);
    for row in fields.installation_assumptions {
        digest.byte(row.condition_tag());
        digest.raw(row.psi().program_fingerprint.as_bytes());
        digest.raw(&row.psi().vocabulary_marker.get().to_le_bytes());
        digest.bytes(row.profile().identity().as_str().as_bytes());
        digest.raw(&row.entry().get().to_le_bytes());
        digest.raw(&row.installation().get().to_le_bytes());
        match row {
            installation_conditions::InstallationEnvironmentAssumption::Bootstrap(row) => {
                match row.interval {
                    installation_conditions::BootstrapAssumptionInterval::EntryUntilInstallationPublished => {
                        digest.byte(0);
                    }
                }
            }
            installation_conditions::InstallationEnvironmentAssumption::InterruptDelivery(row) => {
                match row.interval {
                    installation_conditions::InterruptDeliveryInterval::InstalledScopeLifetime => {
                        digest.byte(0);
                    }
                }
                match row.delivery {
                    installation_conditions::X86InterruptDeliveryProfile::ArchitecturalExceptionsAndExternalIrqs => {
                        digest.byte(0);
                    }
                }
            }
        }
        digest.raw(row.environment_description_sha256());
        digest.bytes(row.source_provenance().as_bytes());
        digest.bytes(row.caller_provenance().as_bytes());
    }
    digest.raw(&fields.target.wire_identity_bytes());
    digest.bytes_parallel(fields.object_text_bytes);
    digest.bytes_parallel(fields.image_bytes);
    digest.bytes_parallel(fields.final_text_bytes);
    match fields.image_subsystem {
        None => digest.raw(&[0]),
        Some(subsystem) => {
            digest.raw(&[1]);
            digest.raw(&subsystem.to_le_bytes());
        }
    }
    digest.bytes(fields.output_file_name.as_bytes());
    digest.bytes(fields.output_format.as_bytes());
    digest.raw(&[1]);
    for count in fields.output_counts {
        digest.len(count);
    }
    digest.raw(
        &fields
            .callback_placement_identity_report_fingerprint
            .to_le_bytes(),
    );
    digest.raw(&fields.final_image_symbol_digest);
    digest.raw(&fields.executable_region_inventory_digest);
    digest.raw(
        &fields
            .executable_region_inventory_report_fingerprint
            .to_le_bytes(),
    );
    digest.raw(&fields.selected_provider_closure_digest);
    digest.raw(&fields.native_supply_digest);
    digest.raw(&fields.foreign_call_custody_digest);
    digest.len(fields.selected_provider_plans.len());
    for plan in fields.selected_provider_plans {
        digest.raw(&plan.report_identity().to_le_bytes());
        digest.raw(plan.plan_digest().as_bytes());
        digest.len(plan.requirement_identities().len());
        for requirement in plan.requirement_identities() {
            digest.bytes(requirement.as_bytes());
        }
        digest.len(plan.external_requirement_applications().len());
        let identities = plan.identities();
        for row in plan.external_requirement_applications() {
            digest.raw(&row.provider_plan_report_identity.to_le_bytes());
            digest.raw(row.provider_plan_digest.as_bytes());
            hash_identity_text(&mut digest, identities, row.selected_requirement_identity);
            hash_identity_text(&mut digest, identities, row.requirement_identity);
        }
    }
    digest.len(fields.provider_executions.len());
    for execution in fields.provider_executions {
        digest.bytes(execution.requirement_identity.as_bytes());
        for report_coordinate in [
            execution.provider_plan_report_identity,
            execution.provider_execution_report_identity,
            execution.provider_execution_report_fingerprint,
            execution.normalized_root_report_identity,
            execution.boundary_contract_report_fingerprint,
        ] {
            digest.raw(&report_coordinate.to_le_bytes());
        }
    }
    digest.raw(
        &fields
            .terminal_authority_policy_identity
            .version()
            .to_le_bytes(),
    );
    digest.raw(&fields.terminal_authority_policy_identity.commitment());
    match fields.terminal_authority_permission_policy_identity {
        None => digest.raw(&[0]),
        Some(permission_policy_identity) => {
            digest.raw(&[1]);
            digest.raw(&permission_policy_identity.version().to_le_bytes());
            digest.raw(&permission_policy_identity.commitment());
        }
    }
    digest.raw(&fields.terminal_authority_closure_review_identity);
    hash_optional_digest(&mut digest, fields.boundary_application_coverage_identity);
    match fields.physical_evidence_scope {
        NativePhysicalEvidenceScope::Unavailable => digest.raw(&[0]),
        NativePhysicalEvidenceScope::UnoptimizedCompleteBoundaryEvidence => digest.raw(&[1]),
        NativePhysicalEvidenceScope::ValidatedOptimizedProjection(scope) => {
            digest.raw(&[2]);
            digest.raw(scope.identity());
        }
    }
    NativeArtifactIdentity(digest.finish())
}

pub(super) fn foreign_call_custody_digest(calls: &[image_emission::ObjectForeignCall]) -> [u8; 32] {
    let mut digest = DomainDigestEncoder::new(b"omega.native-artifact.foreign-call-custody.v4\0");
    digest.len(calls.len());
    let mut activation_bytes = Vec::new();
    for call in calls {
        digest.raw(&call.machine.get().to_le_bytes());
        hash_call_site_owner(&mut digest, &call.owner);
        digest.len(call.text_offset);
        digest.raw(&call.caller_live_bytes.to_le_bytes());
        match call.provider_execution {
            machine_code::ExternalExecutionRecord::FixedActivation(binding) => {
                digest.byte(3);
                activation_bytes.clear();
                binding.encode(&mut activation_bytes);
                digest.bytes(&activation_bytes);
            }
            machine_code::ExternalExecutionRecord::CompilerImport(import) => {
                digest.byte(2);
                digest.byte(import.tag());
            }
            machine_code::ExternalExecutionRecord::Provider(provider) => {
                digest.byte(0);
                hash_provider_execution_record(&mut digest, &provider);
            }
            machine_code::ExternalExecutionRecord::NativeBinding(native) => {
                digest.byte(1);
                digest.raw(&native.receipt());
                digest.raw(&native.contract());
                digest.raw(&native.calling());
            }
        }
        for control in [call.x86_floating_control, call.aarch64_floating_control] {
            hash_floating_control(&mut digest, control);
        }
        let Some(contribution) =
            hash_normalized_foreign_mechanism(&mut digest, &call.binding.mechanism)
        else {
            continue;
        };
        digest.raw(
            &contribution
                .report_identity()
                .normalized_identity()
                .to_le_bytes(),
        );
        digest.raw(&contribution.commitment().as_bytes());
        digest.raw(&contribution.provider_plan_report_identity().to_le_bytes());
        digest.raw(&contribution.provider_plan_commitment().as_bytes());
        digest.raw(&contribution.requirement_identity().0.to_le_bytes());
        digest.raw(&contribution.receipt().normalized_identity().to_le_bytes());
        digest.raw(&contribution.bytes().to_le_bytes());
        digest.raw(&contribution.alignment().to_le_bytes());
    }
    digest.finish()
}

fn hash_identity_text(
    digest: &mut ParallelDigestEncoder,
    identities: &terminal_psi::TerminalIdentityTable,
    identity: terminal_psi::TerminalIdentityIndex,
) {
    digest.bytes(identities.text(identity).unwrap_or_default().as_bytes());
}

fn hash_floating_control(
    digest: &mut DomainDigestEncoder,
    control: Option<machine_code::ForeignCallFloatingControlRecord>,
) {
    match control {
        None => digest.raw(&[0]),
        Some(control) => {
            digest.raw(&[1]);
            digest.raw(&control.target.wire_identity_bytes());
            digest.raw(&control.saved_slot_byte_offset.to_le_bytes());
            for value in [
                control.save_offset,
                control.save_byte_count,
                control.restore_offset,
                control.restore_byte_count,
            ] {
                digest.len(value);
            }
        }
    }
}

fn hash_optional_digest(digest: &mut ParallelDigestEncoder, value: Option<[u8; 32]>) {
    match value {
        None => digest.raw(&[0]),
        Some(value) => {
            digest.raw(&[1]);
            digest.raw(&value);
        }
    }
}

fn hash_physical_entry_requirements(
    digest: &mut ParallelDigestEncoder,
    requirement: Option<&image_emission::PhysicalEntryRequirements>,
) {
    let Some(row) = requirement else {
        digest.byte(0);
        return;
    };
    digest.byte(1);
    digest.byte(0);
    digest.raw(&row.psi().vocabulary_marker.get().to_le_bytes());
    digest.raw(row.psi().program_fingerprint.as_bytes());
    digest.raw(&row.target().wire_identity_bytes());
    digest.raw(&row.semantic_entry().get().to_le_bytes());
    digest.raw(&row.adapter().get().to_le_bytes());
    let contract = row.contract();
    digest.bytes(contract.target_slot().owner.identity().as_str().as_bytes());
    digest.bytes(contract.target_package().manifest_identity().as_bytes());
    digest.raw(contract.target_package_source_digest().as_bytes());
    hash_identity_text(
        digest,
        contract.identities(),
        contract.requirement_identity(),
    );
    digest.u64(contract.parameter_type_identities().len() as u64);
    for identity in contract.parameter_type_identities() {
        hash_identity_text(digest, contract.identities(), *identity);
    }
    hash_identity_text(
        digest,
        contract.identities(),
        contract.result_type_identity(),
    );
    let mut plan_bytes = Vec::with_capacity(64);
    target_vocabulary::encode_call_plan(&mut plan_bytes, &contract.boundary_entry_plan().call);
    calling_conventions::encode_state_plan_identity(
        &mut plan_bytes,
        &contract.boundary_entry_plan().state,
    );
    digest.bytes(&plan_bytes);
    hash_optional_digest(
        digest,
        contract
            .guaranteed_entry_stack()
            .map(|row| *row.compatibility_commitment()),
    );
    hash_physical_entry_stack(digest, row.stack());
    let storage = row.retained_storage();
    for value in [
        storage.retained_start_offset,
        storage.saved_state_offset,
        storage.stack_offset,
        storage.stack_byte_count,
        storage.end_offset,
    ] {
        digest.u64(value);
    }
    digest.u64(row.installed_scopes().len() as u64);
    for (machine, operation) in row.installed_scopes() {
        digest.raw(&machine.get().to_le_bytes());
        digest.raw(&operation.get().to_le_bytes());
    }
    digest.byte(match row.installed_cpu() {
        None => 0,
        Some(image_emission::InstalledPhysicalCpuRequirement::X86LongModeCpl0WithoutCet) => 1,
    });
}

fn hash_physical_entry_stack(
    digest: &mut ParallelDigestEncoder,
    requirement: image_emission::PhysicalEntryStackRequirement,
) {
    match requirement {
        image_emission::PhysicalEntryStackRequirement::CheckedPrivateImage {
            incoming,
            minimum_private_stack_bytes,
        } => {
            digest.byte(0);
            digest.u64(incoming.bytes_below_entry_rsp);
            digest.u64(incoming.readable_bytes_from_entry_rsp);
            digest.u64(incoming.caller_alignment);
            digest.u64(incoming.caller_rsp_bias);
            digest.u64(minimum_private_stack_bytes);
        }
    }
}

#[cfg(test)]
mod parallel_digest_tests {
    use super::*;

    #[test]
    fn parallel_digest_encoder_matches_domain_digest_encoder() {
        let domain = b"omega.test-parallel-digest.v1\0";
        let payload_a: Vec<u8> = (0..(300 * 1024 + 13))
            .map(|index: usize| (index.wrapping_mul(31).wrapping_add(7)) as u8)
            .collect();
        let payload_b: Vec<u8> = (0..(256 * 1024 + 1024))
            .map(|index: usize| (index.wrapping_mul(17).wrapping_add(3)) as u8)
            .collect();
        let payload_c: Vec<u8> = (0..(128 * 1024 + 1))
            .map(|index: usize| (index.wrapping_mul(13).wrapping_add(11)) as u8)
            .collect();

        for prefix_len in [0usize, 1, 7, 1023, 1024, 1025] {
            let prefix: Vec<u8> = (0..prefix_len).map(|byte| byte as u8).collect();
            let mut serial = DomainDigestEncoder::new(domain);
            serial.raw(&prefix);
            serial.bytes(&payload_a);
            serial.raw(b"mid");
            serial.bytes(&payload_b);
            serial.bytes(&payload_c);
            serial.raw(b"tail");
            let expected = serial.finish();

            let mut parallel = ParallelDigestEncoder::new(domain);
            parallel.raw(&prefix);
            parallel.bytes_parallel(&payload_a);
            parallel.raw(b"mid");
            parallel.bytes_parallel(&payload_b);
            parallel.bytes_parallel(&payload_c);
            parallel.raw(b"tail");
            let actual = parallel.finish();

            assert_eq!(actual, expected, "mismatch at prefix_len={prefix_len}");
        }
    }
}
