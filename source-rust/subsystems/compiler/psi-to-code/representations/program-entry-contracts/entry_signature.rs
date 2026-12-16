/*
We capture the source-independent declaration and value-layout signature of a
selected `ProgramEntry` slot, including the address-free `Extent` record graph
and plan-local identity table needed to compute a durable signature join key
without crossing frontend arena coordinates.
*/

use crate::ProgramStorageEntryRootRole;

const SOURCE_SIGNATURE_SCHEMA: &[u8] = b"omega.program-entry.source-signature.v4\0";

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct ProgramEntrySignatureIdentity([u8; 32]);

impl ProgramEntrySignatureIdentity {
    pub const fn from_bytes(bytes: [u8; 32]) -> Self {
        Self(bytes)
    }

    pub const fn bytes(self) -> [u8; 32] {
        self.0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgramEntryResultSignature {
    Unit,
    Value {
        normalized_type_identity: terminal_psi::TerminalIdentityIndex,
        value_shape: calling_conventions::ValueShape,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ProgramEntryExtentFieldRole {
    Base,
    Length,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramEntryExtentFieldLayout {
    role: ProgramEntryExtentFieldRole,
    byte_offset: u16,
    shape: calling_conventions::ValueShape,
}

impl ProgramEntryExtentFieldLayout {
    pub const fn role(&self) -> ProgramEntryExtentFieldRole {
        self.role
    }

    pub const fn byte_offset(&self) -> u16 {
        self.byte_offset
    }

    pub const fn shape(&self) -> calling_conventions::ValueShape {
        self.shape
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramEntryExtentValueLayout {
    shape: calling_conventions::ValueShape,
    fields: [ProgramEntryExtentFieldLayout; 2],
}

impl ProgramEntryExtentValueLayout {
    pub const fn shape(&self) -> calling_conventions::ValueShape {
        self.shape
    }

    pub const fn fields(&self) -> &[ProgramEntryExtentFieldLayout; 2] {
        &self.fields
    }

    pub fn from_checked_record(
        base_offset: u16,
        base_shape: calling_conventions::ValueShape,
        length_offset: u16,
        length_shape: calling_conventions::ValueShape,
        shape: calling_conventions::ValueShape,
    ) -> Result<Self, String> {
        let layout = Self {
            shape,
            fields: [
                ProgramEntryExtentFieldLayout {
                    role: ProgramEntryExtentFieldRole::Base,
                    byte_offset: base_offset,
                    shape: base_shape,
                },
                ProgramEntryExtentFieldLayout {
                    role: ProgramEntryExtentFieldRole::Length,
                    byte_offset: length_offset,
                    shape: length_shape,
                },
            ],
        };
        layout.validate_capture()?;
        Ok(layout)
    }

    fn validate_capture(&self) -> Result<(), String> {
        let scalar = calling_conventions::ValueShape::integer(8, 8);
        if self.shape != calling_conventions::ValueShape::integer(16, 8)
            || self.fields[0].role != ProgramEntryExtentFieldRole::Base
            || self.fields[0].byte_offset != 0
            || self.fields[0].shape != scalar
            || self.fields[1].role != ProgramEntryExtentFieldRole::Length
            || self.fields[1].byte_offset != 8
            || self.fields[1].shape != scalar
        {
            return Err(
                "selected source Extent must be the exact {base: address@0, length: u64@8} x86-64 record"
                    .into(),
            );
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProgramEntryVisibleParameterSignature {
    role: ProgramStorageEntryRootRole,
    visible_parameter_index: usize, // Receiver-excluded ordinal in the target schema's visible list.
    normalized_type_identity: terminal_psi::TerminalIdentityIndex,
    value_shape: calling_conventions::ValueShape,
    extent_value_layout: Option<ProgramEntryExtentValueLayout>,
    is_const: bool,
    is_mutable: bool,
}

impl ProgramEntryVisibleParameterSignature {
    pub const fn role(&self) -> ProgramStorageEntryRootRole {
        self.role
    }

    pub const fn visible_parameter_index(&self) -> usize {
        self.visible_parameter_index
    }

    pub const fn normalized_type_identity(&self) -> terminal_psi::TerminalIdentityIndex {
        self.normalized_type_identity
    }

    pub const fn value_shape(&self) -> calling_conventions::ValueShape {
        self.value_shape
    }

    pub fn extent_value_layout(&self) -> &ProgramEntryExtentValueLayout {
        self.extent_value_layout
            .as_ref()
            .expect("Extent entry parameter carries an Extent layout")
    }

    pub const fn optional_extent_value_layout(&self) -> Option<&ProgramEntryExtentValueLayout> {
        self.extent_value_layout.as_ref()
    }

    pub const fn is_const(&self) -> bool {
        self.is_const
    }

    pub const fn is_mutable(&self) -> bool {
        self.is_mutable
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProgramEntrySignature {
    target_slot: target::ProgramEntrySlotDeclaration,
    declaration: String,
    machine_name: String,
    state_name: String,
    normalized_callable_identity: terminal_psi::TerminalIdentityIndex,
    visible_parameters: Vec<ProgramEntryVisibleParameterSignature>,
    result: ProgramEntryResultSignature,
    identities: terminal_psi::TerminalIdentityTable,
}

impl SelectedProgramEntrySignature {
    pub fn from_checked_declaration(
        target_slot: target::ProgramEntrySlotDeclaration,
        declaration: String,
        machine_name: String,
        state_name: String,
        normalized_callable_identity: terminal_psi::TerminalIdentityIndex,
        visible_parameters: Vec<ProgramEntryVisibleParameterSignature>,
        identities: terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, String> {
        Self::from_checked_declaration_with_result(
            target_slot,
            declaration,
            machine_name,
            state_name,
            normalized_callable_identity,
            visible_parameters,
            ProgramEntryResultSignature::Unit,
            identities,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn from_checked_declaration_with_result(
        target_slot: target::ProgramEntrySlotDeclaration,
        declaration: String,
        machine_name: String,
        state_name: String,
        normalized_callable_identity: terminal_psi::TerminalIdentityIndex,
        visible_parameters: Vec<ProgramEntryVisibleParameterSignature>,
        result: ProgramEntryResultSignature,
        identities: terminal_psi::TerminalIdentityTable,
    ) -> Result<Self, String> {
        let signature = Self {
            target_slot,
            declaration,
            machine_name,
            state_name,
            normalized_callable_identity,
            visible_parameters,
            result,
            identities,
        };
        signature.validate_capture()?;
        Ok(signature)
    }

    pub const fn target_slot(&self) -> target::ProgramEntrySlotDeclaration {
        self.target_slot
    }

    pub fn declaration(&self) -> &str {
        &self.declaration
    }

    pub fn machine_name(&self) -> &str {
        &self.machine_name
    }

    pub fn state_name(&self) -> &str {
        &self.state_name
    }

    pub const fn normalized_callable_identity(&self) -> terminal_psi::TerminalIdentityIndex {
        self.normalized_callable_identity
    }

    pub const fn identities(&self) -> &terminal_psi::TerminalIdentityTable {
        &self.identities
    }

    pub fn visible_parameters(&self) -> &[ProgramEntryVisibleParameterSignature] {
        &self.visible_parameters
    }

    pub const fn result(&self) -> ProgramEntryResultSignature {
        self.result
    }

    pub fn identity(&self) -> ProgramEntrySignatureIdentity {
        let mut digest = wire::digest_encoder::DomainDigestEncoder::new(SOURCE_SIGNATURE_SCHEMA);
        digest.string(&self.declaration);
        digest.string(self.target_slot.owner.target_name());
        digest.string(self.target_slot.slot_name);
        digest.byte(match self.target_slot.schema {
            target::ProgramEntrySchema::HostedApplication => 1,
            target::ProgramEntrySchema::ProgramStorageApplication => 2,
            target::ProgramEntrySchema::UefiPhysicalImage => 3,
            target::ProgramEntrySchema::LinuxCliApplication => 4,
        });
        digest.string(self.target_slot.semantic_arrival_requirement);
        hash_optional_string(&mut digest, self.target_slot.physical_arrival_requirement);
        hash_optional_string(
            &mut digest,
            self.target_slot
                .physical_contract_package
                .map(target::ProgramEntryPhysicalContractPackage::manifest_identity),
        );
        hash_optional_string(&mut digest, self.target_slot.boundary_schema);
        hash_optional_calling_convention(&mut digest, self.target_slot.physical_calling_convention);
        hash_optional_calling_convention(&mut digest, self.target_slot.semantic_calling_convention);
        // Preserve the v4 keys for a hidden or position-for-position arrival.
        // A projection selecting other formals must also identify those formals.
        let arguments = self.target_slot.visible_parameters;
        if arguments.is_empty() {
            digest.byte(1);
        } else if arguments
            .iter()
            .enumerate()
            .all(|(index, argument)| index == argument.requirement_parameter)
        {
            digest.byte(2);
        } else {
            digest.byte(3);
            digest.u64(arguments.len() as u64);
            for argument in arguments {
                digest.u64(argument.requirement_parameter as u64);
            }
        }
        digest.string(
            self.identities
                .text(self.normalized_callable_identity)
                .unwrap_or_default(),
        );

        digest.u64(
            u64::try_from(self.visible_parameters.len())
                .expect("ProgramEntry parameter count fits u64"),
        );
        for parameter in &self.visible_parameters {
            digest.byte(match parameter.role {
                ProgramStorageEntryRootRole::Image => 1,
                ProgramStorageEntryRootRole::InitialStorage => 2,
                ProgramStorageEntryRootRole::EfiBootSession => 3,
                ProgramStorageEntryRootRole::EfiSystemTable => 4,
                ProgramStorageEntryRootRole::ProcessArguments => 5,
            });
            digest.u64(
                u64::try_from(parameter.visible_parameter_index)
                    .expect("ProgramEntry parameter index fits u64"),
            );
            digest.string(
                self.identities
                    .text(parameter.normalized_type_identity)
                    .unwrap_or_default(),
            );
            hash_shape(&mut digest, parameter.value_shape);
            digest.byte(u8::from(parameter.is_const));
            digest.byte(u8::from(parameter.is_mutable));
            if let Some(extent) = &parameter.extent_value_layout {
                hash_shape(&mut digest, extent.shape);
                for field in &extent.fields {
                    digest.byte(match field.role {
                        ProgramEntryExtentFieldRole::Base => 1,
                        ProgramEntryExtentFieldRole::Length => 2,
                    });
                    digest.u16(field.byte_offset);
                    hash_shape(&mut digest, field.shape);
                }
            }
        }
        match self.result {
            ProgramEntryResultSignature::Unit => digest.byte(1),
            ProgramEntryResultSignature::Value {
                normalized_type_identity,
                value_shape,
            } => {
                digest.byte(2);
                digest.string(
                    self.identities
                        .text(normalized_type_identity)
                        .unwrap_or_default(),
                );
                hash_shape(&mut digest, value_shape);
            }
        }
        ProgramEntrySignatureIdentity(digest.finish())
    }

    fn validate_capture(&self) -> Result<(), String> {
        let is_uefi_physical =
            self.target_slot.schema == target::ProgramEntrySchema::UefiPhysicalImage;
        let result_valid = match self.result {
            ProgramEntryResultSignature::Unit => !is_uefi_physical,
            ProgramEntryResultSignature::Value {
                normalized_type_identity,
                value_shape,
            } => {
                is_uefi_physical
                    && !normalized_type_identity.is_absent()
                    && self.identities.text(normalized_type_identity).is_some()
                    && value_shape == calling_conventions::ValueShape::integer(8, 8)
            }
        };
        if !self.target_slot.owner.recognizes_entry_slot(self.target_slot)
            || self.machine_name.is_empty()
            || self.state_name.is_empty()
            || self.normalized_callable_identity.is_absent()
            // The identity hashes each identity by its table text, so an index
            // outside this table would hash as the empty string.
            || self.identities.text(self.normalized_callable_identity).is_none()
            || !result_valid
        {
            return Err(
                "selected source signature does not match its exact typed entry contract".into(),
            );
        }
        let installed = self.target_slot.visible_parameters;
        if self.visible_parameters.len() != installed.len()
            || self
                .visible_parameters
                .iter()
                .zip(installed)
                .enumerate()
                .any(|(ordinal, (captured, expected))| {
                    captured.visible_parameter_index != ordinal || captured.role != expected.role
                })
        {
            return Err(
                "selected source arguments differ from the installed entry contract".into(),
            );
        }
        if self.visible_parameters.iter().any(|parameter| {
            let layout_valid = if self.target_slot.schema
                == target::ProgramEntrySchema::LinuxCliApplication
            {
                parameter.extent_value_layout.is_none()
                    && parameter.value_shape == calling_conventions::ValueShape::integer(16, 8)
            } else if is_uefi_physical {
                parameter.extent_value_layout.is_none()
                    && parameter.value_shape == calling_conventions::ValueShape::integer(8, 8)
            } else {
                parameter
                    .extent_value_layout
                    .as_ref()
                    .is_some_and(|extent| {
                        extent.validate_capture().is_ok() && extent.shape() == parameter.value_shape
                    })
            };
            parameter.normalized_type_identity.is_absent()
                || self
                    .identities
                    .text(parameter.normalized_type_identity)
                    .is_none()
                || parameter.value_shape.byte_size == 0
                || parameter.value_shape.alignment == 0
                || !parameter.value_shape.alignment.is_power_of_two()
                || parameter.is_const
                || parameter.is_mutable
                || !layout_valid
        }) {
            return Err(
                "selected source signature contains an invalid parameter declaration".into(),
            );
        }
        Ok(())
    }

    pub fn declared_type_signature(&self) -> Result<[u8; 32], &'static str> {
        service_surface::declared_type_signature(
            self.visible_parameters.iter().map(|parameter| {
                self.identities
                    .text(parameter.normalized_type_identity)
                    .unwrap_or_default()
            }),
            match self.result {
                ProgramEntryResultSignature::Unit => "unit",
                ProgramEntryResultSignature::Value {
                    normalized_type_identity,
                    ..
                } => self
                    .identities
                    .text(normalized_type_identity)
                    .unwrap_or_default(),
            },
        )
    }

    pub fn visible_parameter(
        role: ProgramStorageEntryRootRole,
        visible_parameter_index: usize,
        normalized_type_identity: terminal_psi::TerminalIdentityIndex,
        value_shape: calling_conventions::ValueShape,
        extent_value_layout: ProgramEntryExtentValueLayout,
        is_const: bool,
        is_mutable: bool,
    ) -> ProgramEntryVisibleParameterSignature {
        ProgramEntryVisibleParameterSignature {
            role,
            visible_parameter_index,
            normalized_type_identity,
            value_shape,
            extent_value_layout: Some(extent_value_layout),
            is_const,
            is_mutable,
        }
    }

    pub fn physical_parameter(
        role: ProgramStorageEntryRootRole,
        visible_parameter_index: usize,
        normalized_type_identity: terminal_psi::TerminalIdentityIndex,
        value_shape: calling_conventions::ValueShape,
        is_const: bool,
        is_mutable: bool,
    ) -> ProgramEntryVisibleParameterSignature {
        ProgramEntryVisibleParameterSignature {
            role,
            visible_parameter_index,
            normalized_type_identity,
            value_shape,
            extent_value_layout: None,
            is_const,
            is_mutable,
        }
    }
}

fn hash_optional_string(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    value: Option<&str>,
) {
    match value {
        None => digest.byte(0),
        Some(value) => {
            digest.byte(1);
            digest.string(value);
        }
    }
}

fn hash_optional_calling_convention(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    value: Option<target::ProgramEntryCallingConvention>,
) {
    digest.byte(match value {
        None => 0,
        Some(target::ProgramEntryCallingConvention::MicrosoftX64) => 1,
        Some(target::ProgramEntryCallingConvention::Aapcs64) => 2,
        Some(target::ProgramEntryCallingConvention::SystemVAMD64) => 3,
        Some(target::ProgramEntryCallingConvention::WasmCore) => 4,
        Some(target::ProgramEntryCallingConvention::WasmCanonicalAbi) => 5,
        Some(target::ProgramEntryCallingConvention::Alpha) => 6,
    });
}

fn hash_shape(
    digest: &mut wire::digest_encoder::DomainDigestEncoder,
    shape: calling_conventions::ValueShape,
) {
    debug_assert!(matches!(
        shape.class,
        calling_conventions::ValueClass::Integer
    ));
    digest.u32(shape.byte_size);
    digest.u16(shape.alignment);
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn captured_arguments_match_the_installed_slots_in_order() {
        use crate::{ProgramEntryExtentValueLayout, ProgramStorageEntryRootRole};
        use calling_conventions::ValueShape;
        use target::TargetProfile;

        let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
        let callable = identities.intern("package::entry");
        let extent = identities.intern("Extent in Granted");
        let identities = identities.build();
        let scalar = ValueShape::integer(8, 8);
        let shape = ValueShape::integer(16, 8);
        let layout =
            ProgramEntryExtentValueLayout::from_checked_record(0, scalar, 8, scalar, shape)
                .unwrap();
        let parameter = |role, index| {
            SelectedProgramEntrySignature::visible_parameter(
                role,
                index,
                extent,
                shape,
                layout.clone(),
                false,
                false,
            )
        };
        let capture = |profile: TargetProfile, parameters| {
            SelectedProgramEntrySignature::from_checked_declaration(
                profile.program_entry_slot(),
                "package::entry".into(),
                "entry".into(),
                "entry".into(),
                callable,
                parameters,
                identities.clone(),
            )
        };
        let image = parameter(ProgramStorageEntryRootRole::Image, 0);
        let storage = parameter(ProgramStorageEntryRootRole::InitialStorage, 1);
        assert!(capture(TargetProfile::LinuxX64, vec![]).is_ok());
        assert!(capture(TargetProfile::UefiX64, vec![image.clone(), storage.clone()]).is_ok());
        assert!(capture(TargetProfile::LinuxX64, vec![image.clone()]).is_err());
        assert!(capture(TargetProfile::UefiX64, vec![]).is_err());
        assert!(capture(TargetProfile::UefiX64, vec![storage.clone(), image.clone()]).is_err());
        let wrong_role = parameter(ProgramStorageEntryRootRole::Image, 1);
        assert!(capture(TargetProfile::UefiX64, vec![image.clone(), wrong_role]).is_err());
        let wrong_position = parameter(ProgramStorageEntryRootRole::InitialStorage, 0);
        assert!(capture(TargetProfile::UefiX64, vec![image, wrong_position]).is_err());
    }

    #[test]
    fn captured_callable_identity_uses_its_table_not_its_ordinal_or_display_name() {
        let capture = |prefix, callable: &str, display: &str| {
            let mut identities = terminal_psi::TerminalIdentityTableBuilder::default();
            if prefix {
                identities.intern("unrelated identity");
            }
            let callable = identities.intern(callable);
            SelectedProgramEntrySignature::from_checked_declaration(
                target::TargetProfile::WindowsX64.program_entry_slot(),
                "package::entry".into(),
                display.into(),
                "entry".into(),
                callable,
                Vec::new(),
                identities.build(),
            )
            .unwrap()
        };
        let first = capture(false, "package::entry()", "entry");
        let moved = capture(true, "package::entry()", "renamed display");
        assert_ne!(
            first.normalized_callable_identity(),
            moved.normalized_callable_identity()
        );
        assert_eq!(first.identity(), moved.identity());
        assert_ne!(
            first.identity(),
            capture(false, "other::entry()", "entry").identity()
        );
        assert!(
            SelectedProgramEntrySignature::from_checked_declaration(
                first.target_slot(),
                "package::entry".into(),
                "entry".into(),
                "entry".into(),
                terminal_psi::TerminalIdentityIndex::ABSENT,
                Vec::new(),
                first.identities().clone(),
            )
            .is_err()
        );
        // An index that the supplied table does not contain must refuse
        // rather than hash as the empty string.
        let outside =
            terminal_psi::TerminalIdentityIndex(first.normalized_callable_identity().0 + 1);
        assert!(first.identities().text(outside).is_none());
        assert!(
            SelectedProgramEntrySignature::from_checked_declaration(
                first.target_slot(),
                "package::entry".into(),
                "entry".into(),
                "entry".into(),
                outside,
                Vec::new(),
                first.identities().clone(),
            )
            .is_err()
        );
    }
}
