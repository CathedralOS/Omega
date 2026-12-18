// Encodes service-schema terminal permissions and physical authority classes.

use super::{
    encoder::{Encoder, encode_canonical_component},
    public_api::type_parameter as encode_type_parameter,
    selected_providers::encode_service_method,
    values::identity::encode_nominal,
};
use crate::encoding::encode::values::identity::encode_service;
use crate::encoding::{PackageReviewEncodingError, TERMINAL_PERMISSION_POLICY_MAGIC};
use crate::record::{PackagePolicyTerminalPermission, PackagePolicyTerminalPermissions};
use semantic_vocabulary::TerminalAuthorityClass;

impl PackagePolicyTerminalPermissions {
    encode_canonical_component!(TERMINAL_PERMISSION_POLICY_MAGIC, policy,);
}

pub(super) fn policy(
    encoder: &mut Encoder,
    policy: &PackagePolicyTerminalPermissions,
) -> Result<(), PackageReviewEncodingError> {
    encoder.package_identity_field("package", policy.package)?;
    encoder.string_field("target", policy.target.identity().as_str())?;
    encoder.field("services", |encoder| {
        encoder.sequence(&policy.services, |encoder, service| {
            encoder.field_by("service", &service.service, encode_service)?;
            encoder.field("static_parameters", |encoder| {
                encoder.sequence(&service.static_parameters, encode_type_parameter)
            })?;
            encoder.u32_field("lifetime_parameter_count", service.lifetime_parameter_count)?;
            encoder.sequence_field("methods", &service.methods, encode_service_method)?;
            encoder.field("permissions", |encoder| {
                encoder.sequence(&service.permissions, |encoder, permission_value| {
                    permission(encoder, permission_value)
                })
            })
        })
    })
}

pub(super) fn permission(
    encoder: &mut Encoder,
    permission: &PackagePolicyTerminalPermission,
) -> Result<(), PackageReviewEncodingError> {
    encoder.field_by("requirement", &permission.requirement, encode_nominal)?;
    encoder.field("permitted", |encoder| {
        physical_classes(encoder, permission.permitted.classes())
    })
}

// @Volatile: numeric tags come from `TerminalAuthorityClass::canonical_tag()`,
// while the text labels below must stay in sync with the canonical text decoder.
pub(super) fn physical_classes(
    encoder: &mut Encoder,
    classes: &[TerminalAuthorityClass],
) -> Result<(), PackageReviewEncodingError> {
    encoder.sequence(classes, |encoder, class| {
        let name = match class {
            TerminalAuthorityClass::FilesystemContentRead => "filesystem_content_read",
            TerminalAuthorityClass::FilesystemContentWrite => "filesystem_content_write",
            TerminalAuthorityClass::FilesystemMetadataQuery => "filesystem_metadata_query",
            TerminalAuthorityClass::DirectoryEnumeration => "directory_enumeration",
            TerminalAuthorityClass::FilesystemNamespaceMutation => "filesystem_namespace_mutation",
            TerminalAuthorityClass::FilesystemMetadataMutation => "filesystem_metadata_mutation",
            TerminalAuthorityClass::ProcessOutput => "process_output",
            TerminalAuthorityClass::ProcessTermination => "process_termination",
            TerminalAuthorityClass::MachineControl => "machine_control",
            TerminalAuthorityClass::PortIo => "port_io",
            TerminalAuthorityClass::InterruptControl => "interrupt_control",
            TerminalAuthorityClass::InterruptEntry => "interrupt_entry",
            TerminalAuthorityClass::RootMemoryAccess => "root_memory_access",
            TerminalAuthorityClass::ProcessInput => "process_input",
            TerminalAuthorityClass::HostNetworkStack => "host_network_stack",
            TerminalAuthorityClass::OffMachineNetworkTransmit => "off_machine_network_transmit",
        };
        encoder.tag(name, class.canonical_tag());
        Ok(())
    })
}
