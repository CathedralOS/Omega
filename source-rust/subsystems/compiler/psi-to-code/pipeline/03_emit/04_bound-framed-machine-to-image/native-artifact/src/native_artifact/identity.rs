// Serializes the domain-separated BLAKE3 identity preimages (`derive_native_artifact_identity` and `foreign_call_custody_digest`) for direct and dynamic native artifacts.

use super::{
    NativeArtifactIdentity, NativePhysicalEvidenceScope, NativeProviderExecution,
    NativeSelectedProviderPlan,
};
use crate::digest_encoder::DomainDigestEncoder;
use crate::physical::derivation::hashing::{
    DigestEncoderExt, hash_call_site_owner, hash_normalized_foreign_mechanism,
    hash_provider_execution_record,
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

pub(super) fn derive_native_artifact_identity(
    fields: NativeArtifactIdentityFields<'_>,
) -> NativeArtifactIdentity {
    // @Volatile: version tag `v20` and field order must stay in sync with replay callers.
    let mut digest = DomainDigestEncoder::new(NATIVE_ARTIFACT_IDENTITY_DOMAIN);
    digest.raw(&fields.terminal_artifact_identity);
    hash_physical_entry_requirements(&mut digest, fields.physical_entry_requirements);
    digest.slice(&fields.installation_assumptions, |digest, row| {
        digest.byte(row.condition_tag());
        digest.raw(row.psi().program_fingerprint.as_bytes());
        digest.le(row.psi().vocabulary_marker.get());
        digest.string(row.profile().identity().as_str());
        digest.le(row.entry().get());
        digest.le(row.installation().get());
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
        digest.string(row.source_provenance());
        digest.string(row.caller_provenance());
    });
    digest.raw(&fields.target.wire_identity_bytes());
    digest.bytes(fields.object_text_bytes);
    digest.bytes(fields.image_bytes);
    digest.bytes(fields.final_text_bytes);
    digest.optional(fields.image_subsystem, |digest, subsystem| {
        digest.u16(subsystem);
    });
    digest.string(fields.output_file_name);
    digest.string(fields.output_format);
    digest.byte(1);
    for count in fields.output_counts {
        digest.len(count);
    }
    digest.u64(fields.callback_placement_identity_report_fingerprint);
    digest.raw(&fields.final_image_symbol_digest);
    digest.raw(&fields.executable_region_inventory_digest);
    digest.u64(fields.executable_region_inventory_report_fingerprint);
    digest.raw(&fields.selected_provider_closure_digest);
    digest.raw(&fields.native_supply_digest);
    digest.raw(&fields.foreign_call_custody_digest);
    digest.slice(fields.selected_provider_plans, |digest, plan| {
        digest.le(plan.report_identity());
        digest.raw(plan.plan_digest().as_bytes());
        digest.strings(plan.requirement_identities());
        let identities = plan.identities();
        digest.slice(plan.external_requirement_applications(), |digest, row| {
            digest.le(row.provider_plan_report_identity);
            digest.raw(row.provider_plan_digest.as_bytes());
            hash_identity_text(digest, identities, row.selected_requirement_identity);
            hash_identity_text(digest, identities, row.requirement_identity);
        });
    });
    digest.slice(fields.provider_executions, |digest, execution| {
        digest.string(&execution.requirement_identity);
        for report_coordinate in [
            execution.provider_plan_report_identity,
            execution.provider_execution_report_identity,
            execution.provider_execution_report_fingerprint,
            execution.normalized_root_report_identity,
            execution.boundary_contract_report_fingerprint,
        ] {
            digest.u64(report_coordinate);
        }
    });
    digest.le(fields.terminal_authority_policy_identity.version());
    digest.raw(&fields.terminal_authority_policy_identity.commitment());
    digest.optional(
        fields.terminal_authority_permission_policy_identity,
        |digest, permission_policy_identity| {
            digest.le(permission_policy_identity.version());
            digest.raw(&permission_policy_identity.commitment());
        },
    );
    digest.raw(&fields.terminal_authority_closure_review_identity);
    hash_optional_digest(&mut digest, fields.boundary_application_coverage_identity);
    match fields.physical_evidence_scope {
        NativePhysicalEvidenceScope::Unavailable => digest.byte(0),
        NativePhysicalEvidenceScope::UnoptimizedCompleteBoundaryEvidence => digest.byte(1),
        NativePhysicalEvidenceScope::ValidatedOptimizedProjection(scope) => {
            digest.byte(2);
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
        digest.le(call.machine.get());
        hash_call_site_owner(&mut digest, &call.owner);
        digest.len(call.text_offset);
        digest.le(call.caller_live_bytes);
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
        digest.le(contribution.report_identity().normalized_identity());
        digest.raw(&contribution.commitment().as_bytes());
        digest.le(contribution.provider_plan_report_identity());
        digest.raw(&contribution.provider_plan_commitment().as_bytes());
        digest.le(contribution.requirement_identity().0);
        digest.le(contribution.receipt().normalized_identity());
        digest.le(contribution.bytes());
        digest.le(contribution.alignment());
    }
    digest.finish()
}

fn hash_identity_text(
    digest: &mut DomainDigestEncoder,
    identities: &terminal_psi::TerminalIdentityTable,
    identity: terminal_psi::TerminalIdentityIndex,
) {
    digest.string(identities.text(identity).unwrap_or_default());
}

fn hash_floating_control(
    digest: &mut DomainDigestEncoder,
    control: Option<machine_code::ForeignCallFloatingControlRecord>,
) {
    digest.optional(control, |digest, control| {
        digest.raw(&control.target.wire_identity_bytes());
        digest.le(control.saved_slot_byte_offset);
        for value in [
            control.save_offset,
            control.save_byte_count,
            control.restore_offset,
            control.restore_byte_count,
        ] {
            digest.len(value);
        }
    });
}

fn hash_optional_digest(digest: &mut DomainDigestEncoder, value: Option<[u8; 32]>) {
    digest.optional(value, |digest, value| digest.raw(&value));
}

fn hash_physical_entry_requirements(
    digest: &mut DomainDigestEncoder,
    requirement: Option<&image_emission::PhysicalEntryRequirements>,
) {
    digest.optional(requirement, |digest, row| {
        digest.byte(0);
        digest.le(row.psi().vocabulary_marker.get());
        digest.raw(row.psi().program_fingerprint.as_bytes());
        digest.raw(&row.target().wire_identity_bytes());
        digest.le(row.semantic_entry().get());
        digest.le(row.adapter().get());
        let contract = row.contract();
        digest.string(contract.target_slot().owner.identity().as_str());
        digest.string(contract.target_package().manifest_identity());
        digest.raw(contract.target_package_source_digest().as_bytes());
        hash_identity_text(
            digest,
            contract.identities(),
            contract.requirement_identity(),
        );
        digest.slice(contract.parameter_type_identities(), |digest, identity| {
            hash_identity_text(digest, contract.identities(), *identity);
        });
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
        digest.slice(row.installed_scopes(), |digest, (machine, operation)| {
            digest.le(machine.get());
            digest.le(operation.get());
        });
        digest.byte(match row.installed_cpu() {
            None => 0,
            Some(image_emission::InstalledPhysicalCpuRequirement::X86LongModeCpl0WithoutCet) => 1,
        });
    });
}

fn hash_physical_entry_stack(
    digest: &mut DomainDigestEncoder,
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

            let mut reference = wire::crypto::blake3::Hasher::new();
            reference.update(domain);
            reference.update(&prefix);
            reference.update(&(payload_a.len() as u64).to_le_bytes());
            reference.update(&payload_a);
            reference.update(b"mid");
            reference.update(&(payload_b.len() as u64).to_le_bytes());
            reference.update(&payload_b);
            reference.update(&(payload_c.len() as u64).to_le_bytes());
            reference.update(&payload_c);
            reference.update(b"tail");
            let actual: [u8; 32] = reference.finalize().into();

            assert_eq!(actual, expected, "mismatch at prefix_len={prefix_len}");
        }
    }
}
