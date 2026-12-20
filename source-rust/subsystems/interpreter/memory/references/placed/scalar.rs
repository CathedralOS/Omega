// Executes scalar `Read`, `Take`, `Write`, and `Swap` accessors on placed RAM and provider-backed `AccessReference`s.

use super::{AccessRamHome, AccessReference, AccessStorage};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::engine::execution::TerminalExecution;
use terminal_psi::{
    BoundaryMachineDeclaration, Operation, StructuralArgument, StructuralTypeShape,
    TerminalAccessFieldPlan, TerminalAccessViewPlan, TerminalAccessorKind,
};

impl TerminalExecution<'_> {
    pub(super) fn execute_placed_scalar(
        &mut self,
        operation: &Operation,
        declaration: &BoundaryMachineDeclaration,
        plan: &TerminalAccessViewPlan,
        field: &TerminalAccessFieldPlan,
        kind: TerminalAccessorKind,
        ram: &AccessReference,
        argument: &StructuralArgument,
        arguments: &[TerminalScalarValue],
    ) -> Result<(), TerminalInterpretError> {
        let program = std::sync::Arc::clone(&self.program);
        self.preflight_boundary_result(declaration, &operation.result)?;
        if kind == terminal_psi::TerminalAccessorKind::Write
            && (declaration.result != terminal_psi::BoundaryMachineResult::Unit
                || operation.result != terminal_psi::OperationResult::Unit)
        {
            return Err(malformed());
        }
        let returned = match &ram.storage {
            AccessStorage::Resident { binding, .. } => self.execute_provider_field(
                *binding,
                crate::storage::provider_storage::field_access::ProviderFieldContent::Resident,
                plan,
                field,
                &ram.projection,
                kind,
                ram.access,
                arguments,
            )?,
            AccessStorage::External {
                binding,
                compatibility,
                ..
            } => self.execute_provider_field(
                *binding,
                crate::storage::provider_storage::field_access::ProviderFieldContent::Borrowed(
                    compatibility,
                ),
                plan,
                field,
                &ram.projection,
                kind,
                ram.access,
                arguments,
            )?,
            AccessStorage::Ram {
                correspondence,
                byte_offset,
                home,
            } => {
                let source = correspondence
                    .fields
                    .iter()
                    .find(|source| source.access_slot == field.access_slot)
                    .ok_or(malformed())?;
                let terminal_psi::AccessRamFieldCodec::Scalar {
                    logical: logical_scalar,
                    stored: stored_scalar,
                } = source.codec
                else {
                    return Err(malformed());
                };
                let selected_projection = if ram.projection.is_empty() {
                    terminal_semantics::ReferenceStorageProjection {
                        byte_offset: source.byte_offset,
                        logical_scalar,
                        stored_scalar,
                    }
                } else {
                    terminal_semantics::access_region_projection(
                        &program.catalogs.types.structural_types,
                        plan,
                        field,
                        &ram.projection,
                    )
                    .map_err(TerminalInterpretError::AccessReference)?
                };
                ram.authorize_ram_transfer(
                    plan,
                    field,
                    kind,
                    selected_projection.byte_offset,
                    source.transfer_width_bits,
                )?;
                let width = u64::from(source.transfer_width_bits)
                    .checked_div(8)
                    .ok_or(malformed())?;
                if width == 0
                    || source.transfer_width_bits % 8 != 0
                    || selected_projection
                        .byte_offset
                        .checked_add(width)
                        .is_none_or(|end| end > correspondence.source_byte_length)
                    || byte_offset
                        .checked_add(selected_projection.byte_offset)
                        .and_then(|start| start.checked_add(width))
                        .is_none()
                {
                    return Err(malformed());
                }
                let StructuralTypeShape::Record { fields, .. } = &program
                    .structural_declaration(ram.source.structural_type)?
                    .shape
                else {
                    return Err(malformed());
                };
                let source_field = fields
                    .iter()
                    .find(|field| field.id == source.source_field)
                    .ok_or(malformed())?;
                let storage = if !ram.projection.is_empty() {
                    let AccessRamHome::Frame {
                        depth,
                        machine,
                        place,
                        allocation,
                    } = home
                    else {
                        return Err(malformed());
                    };
                    let mut path = ram
                        .source
                        .path
                        .strip_prefix(allocation.path.as_slice())
                        .ok_or(malformed())?
                        .to_vec();
                    path.push(terminal_psi::StructuralPathSegment::Field(
                        source_field.identity,
                    ));
                    path.extend_from_slice(&ram.projection);
                    let (storage, scalar, _) = self.primitive_home_access(
                        crate::storage::primitive_storage::PrimitiveStorageHome::captured_frame(
                            *depth,
                            *machine,
                            *place,
                            allocation.structural_type,
                        ),
                        kind != terminal_psi::TerminalAccessorKind::Read,
                        &path,
                    )?;
                    if scalar != selected_projection.logical_scalar {
                        return Err(malformed());
                    }
                    storage
                } else {
                    let cell = StructuralScalarRuntimeField::member(
                        StructuralRuntimePlace::from(&ram.source),
                        source.source_field,
                    );
                    crate::storage::primitive_storage::PrimitiveStorage {
                        endpoint:
                            crate::storage::primitive_storage::PrimitiveStorageEndpoint::ScalarField(
                                cell,
                            ),
                        encoding: Some(
                            crate::storage::primitive_storage::PrimitiveStorageEncoding {
                                source: stored_scalar,
                                view: stored_scalar,
                            },
                        ),
                    }
                };
                let selected_logical_scalar = selected_projection.logical_scalar;
                let value_type = if ram.projection.is_empty() {
                    source_field.field_type.clone()
                } else {
                    terminal_psi::StructuralFieldType::Scalar(selected_logical_scalar)
                };
                let write = match (kind, arguments) {
                    (
                        terminal_psi::TerminalAccessorKind::Read
                        | terminal_psi::TerminalAccessorKind::Take,
                        [],
                    ) => None,
                    (
                        terminal_psi::TerminalAccessorKind::Write
                        | terminal_psi::TerminalAccessorKind::Swap,
                        [value],
                    ) if value.scalar_type() == selected_logical_scalar
                        && value.satisfies_field(&value_type) =>
                    {
                        Some(value.clone())
                    }
                    _ => return Err(malformed()),
                };
                // Writing through an unqualified RAM view could invalidate qualifications
                // tracked on the owning source frame, so refuse qualified writes.
                if write.is_some()
                    && (!ram.source.qualifications.is_empty()
                        || !ram.source.projected_qualifications.is_empty())
                {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "qualified RAM writes require source frame correspondence",
                    ));
                }
                let result = if kind == terminal_psi::TerminalAccessorKind::Write {
                    crate::boundary::effects::results::TerminalEffectResult::Unit
                } else {
                    let value = self.read_primitive_storage(
                        argument.place,
                        storage.clone(),
                        selected_logical_scalar,
                        selected_logical_scalar,
                        false,
                    )?;
                    if !value.satisfies_field(&value_type) {
                        return Err(malformed());
                    }
                    crate::boundary::effects::results::TerminalEffectResult::Scalar(value)
                };
                if let Some(value) = write {
                    self.store_primitive_storage(
                        argument.place,
                        storage,
                        selected_logical_scalar,
                        value,
                    )?;
                }
                result
            }
        };
        self.commit_host_boundary_result(declaration, &operation.result, returned)?;
        Ok(())
    }
}
