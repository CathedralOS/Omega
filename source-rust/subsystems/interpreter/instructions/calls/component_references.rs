// Re-establishes references returned by a component guest against the caller's lent arguments before the guest loan scope closes.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::custody::project_structural_value;
use crate::engine::execution::TerminalExecution;
use crate::storage::reference::{ReferenceReferent, access_covers};
use crate::storage::runtime_rows::RuntimeRows;
use semantic_vocabulary::PlaceId;
use terminal_psi::{StructuralArgument, StructuralOperationResult, StructuralTypeShape};

pub(super) struct ComponentReferenceReturn {
    values: RuntimeRows<PlaceId, TerminalStructuralValue>, // Staged caller result carrier, uncommitted until validation passes.
    fields: RuntimeRows<StructuralRuntimePlace, ReferenceReferent>, // Staged referent rows for each reference field inside the carrier.
    cursor: Option<u64>, // Staged identity allocator cursor committed only after both tables append.
}

impl TerminalExecution<'_> {
    pub(super) fn receive_component_references(
        &self,
        child: &TerminalExecution<'_>,
        entry: semantic_vocabulary::MachineId,
        returned: &TerminalStructuralValue,
        result: &StructuralOperationResult,
        parameters: &[terminal_psi::StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
    ) -> Result<Option<ComponentReferenceReturn>, TerminalInterpretError> {
        let entry = child.program.verified_machine(entry)?;
        let signature = entry.result.structural().ok_or(malformed())?;
        if signature.reference_sources.is_empty() {
            return Ok(None);
        }
        // We can only rebuild a pure reference carrier (or a record whose non-reference
        // leaves are empty) from caller arguments; mixed storage transfer is not supported here.
        let child_types = child.structural_types();
        if !result.claims.is_empty()
            || !result.projected_qualifications.is_empty()
            || !(matches!(
                child_types.declaration(&signature.structural_type)?.shape,
                StructuralTypeShape::Reference { .. }
            ) || terminal_semantics::zeroed_structural_leaves_modulo_references(
                child_types.values(),
                signature.structural_type,
            )
            .is_some_and(|leaves| leaves.is_empty()))
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "component borrowed result also requires structural storage transfer",
            ));
        }
        let child_inputs = &child
            .entry_reference_backings
            .as_ref()
            .ok_or(malformed())?
            .parameters;
        let self_types = self.structural_types();
        let mut cursor = self.local_structural_identities.cursor();
        let carrier = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.clone(),
        );
        let mut fields = RuntimeRows::new(self.account.as_ref());
        for origin in &signature.reference_sources {
            let descriptor = project_structural_value(&child_types, returned, &origin.path)?;
            let actual = child
                .reference_referents
                .get(&StructuralRuntimePlace::from(&descriptor))
                .ok_or(malformed())?;
            if actual.placed.is_some()
                || actual.aggregate_view.is_some()
                || actual.byte_region.is_some()
                || actual.byte_owner.is_some()
                || actual.collection_loan.is_some()
            {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "component reference needs its original storage view",
                ));
            }
            let (field, reference_type) = self.component_result_path(
                child,
                signature.structural_type,
                result.structural_type,
                &origin.path,
            )?;
            let (_, access) = self.reference_contract(reference_type)?;
            let mut captured = None;
            for source in &origin.sources {
                let Some(parameter) = source.parameter() else {
                    continue;
                };
                let index = entry
                    .structural_parameters
                    .iter()
                    .position(|p| p.place == parameter.place)
                    .ok_or(malformed())?;
                let input = child_inputs.get(index).ok_or(malformed())?;
                let argument = arguments.get(index).ok_or(malformed())?;
                if argument.access == terminal_psi::StructuralAccess::Owned
                    || !access_covers(argument.access, access)
                    || actual.view.opaque_identity != input.opaque_identity
                {
                    continue;
                }
                let Some(suffix) = actual.view.path.strip_prefix(input.path.as_slice()) else {
                    continue;
                };
                let (relative, _) = self.component_result_path(
                    child,
                    input.structural_type,
                    parameters.get(index).ok_or(malformed())?.structural_type,
                    suffix,
                )?;
                let mut path = Vec::with_capacity(argument.path.len() + relative.len());
                path.extend_from_slice(&argument.path);
                path.extend(relative);
                let operand = StructuralArgument {
                    place: argument.place,
                    path,
                    access,
                };
                captured = Some(self.capture_reference(
                    &operand,
                    reference_type,
                    &[],
                    None,
                    &mut cursor,
                )?);
                break;
            }
            let reference =
                captured.ok_or(TerminalInterpretError::ContentTransformationMismatch(
                    "component returned reference does not select a live borrowed argument",
                ))?;
            let field_value = project_structural_value(&self_types, &carrier, &field)?;
            fields.insert_vacant(
                StructuralRuntimePlace::from(&field_value),
                reference.referent,
            )?;
        }
        let mut values = RuntimeRows::new(self.account.as_ref());
        values.insert_vacant(result.place, carrier)?;
        Ok(Some(ComponentReferenceReturn {
            values,
            fields,
            cursor,
        }))
    }

    pub(super) fn commit_component_references(
        &mut self,
        result: &StructuralOperationResult,
        mut returned: ComponentReferenceReturn,
    ) -> Result<(), TerminalInterpretError> {
        // Reserve both the descriptor fields and their result home before publishing either.
        self.reference_referents.validate_append(&returned.fields)?;
        self.structural_values.validate_append(&returned.values)?;
        self.reference_referents.append(&mut returned.fields)?;
        self.structural_values.append(&mut returned.values)?;
        self.local_structural_identities
            .commit_cursor(returned.cursor);
        self.track_affine_result(result);
        Ok(())
    }
}
