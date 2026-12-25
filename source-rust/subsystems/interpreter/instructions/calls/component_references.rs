// Re-establishes references returned by a component guest against the caller's lent arguments before the guest loan scope closes.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::case_membership::StructuralCaseContents;
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::custody::project_structural_value;
use crate::engine::execution::TerminalExecution;
use crate::storage::reference::{ReferenceReferent, access_covers};
use crate::storage::runtime_rows::RuntimeRows;
use terminal_psi::{StructuralArgument, StructuralOperationResult, StructuralTypeShape};

pub(super) struct ComponentReferenceReturn {
    values: crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>, // Staged caller result carrier, uncommitted until validation passes.
    fields: RuntimeRows<StructuralRuntimePlace, ReferenceReferent>, // Staged referent rows for each reference field inside the carrier.
    cases: RuntimeRows<StructuralRuntimePlace, StructuralCaseContents>,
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
        let child_types = child.structural_types();
        let unsupported = TerminalInterpretError::UnsupportedSemanticVariant(
            "component borrowed result also requires structural storage transfer",
        );
        let leaves = if matches!(
            child_types.declaration(&signature.structural_type)?.shape,
            StructuralTypeShape::Reference { .. }
        ) {
            Vec::new()
        } else {
            terminal_semantics::zeroed_structural_leaves_modulo_references(
                child_types.values(),
                signature.structural_type,
            )
            .ok_or(malformed())?
        };
        let child_inputs = &child
            .entry_reference_backings
            .as_ref()
            .ok_or(malformed())?
            .parameters;
        let self_types = self.structural_types();
        let mut cursor = self.local_structural_identities.cursor();
        let mut carrier = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.clone(),
        );
        carrier
            .projected_qualifications
            .clone_from(&result.projected_qualifications);
        // Only a single-case tag can accompany the borrowed descriptors.
        // Verify the active child case before staging any caller storage.
        let mut cases = RuntimeRows::new(self.account.as_ref());
        for leaf in leaves {
            let terminal_semantics::ZeroedStructuralLeaf::SumSelection {
                path,
                structural_type,
                case,
                ..
            } = leaf
            else {
                return Err(unsupported);
            };
            if child_types
                .declaration(&structural_type)?
                .shape
                .sole_case_tag(|id| child_types.get(&id))
                .is_none()
            {
                return Err(unsupported);
            }
            let source = project_structural_value(&child_types, returned, &path)?;
            let active = child.require_case(&StructuralRuntimePlace::from(&source))?;
            let (mapped, destination) = self.component_result_path(
                child,
                signature.structural_type,
                result.structural_type,
                &path,
            )?;
            let Some([original]) = child_types.declaration(&structural_type)?.shape.sum_cases()
            else {
                return Err(unsupported);
            };
            let Some([target]) = self_types.declaration(&destination)?.shape.sum_cases() else {
                return Err(unsupported);
            };
            if self_types
                .declaration(&destination)?
                .shape
                .sole_case_tag(|id| self_types.get(&id))
                .is_none()
                || active.structural_type != structural_type
                || active.case != case
                || case != original.id
                || !terminal_psi::NominalDeclarationIdentity::new(original.identity)
                    .same_identity_as(
                        &child.program.catalogs.identities,
                        &terminal_psi::NominalDeclarationIdentity::new(target.identity),
                        &self.program.catalogs.identities,
                    )
            {
                return Err(malformed());
            }
            let field = project_structural_value(&self_types, &carrier, &mapped)?;
            cases.insert_vacant(
                StructuralRuntimePlace::from(&field),
                StructuralCaseContents {
                    structural_type: destination,
                    case: target.id,
                },
            )?;
        }
        let mut fields = RuntimeRows::new(self.account.as_ref());
        let mut projected_count = 0;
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
            let (whole, projected) = terminal_psi::StructuralPathQualification::select(
                &[],
                &result.projected_qualifications,
                &field,
            );
            if !whole.is_empty() {
                return Err(unsupported);
            }
            projected_count += projected.len();
            let mut captured = None;
            for source in &origin.sources {
                let Some(parameter) = source.parameter() else {
                    continue;
                };
                let index = entry
                    .structural_parameters
                    .iter()
                    .position(|candidate| candidate.place == parameter.place)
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
                    &projected,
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
        if projected_count != result.projected_qualifications.len() {
            return Err(unsupported);
        }
        let mut values =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        values.insert_vacant(result.place, carrier)?;
        Ok(Some(ComponentReferenceReturn {
            values,
            fields,
            cases,
            cursor,
        }))
    }

    pub(super) fn commit_component_references(
        &mut self,
        result: &StructuralOperationResult,
        mut returned: ComponentReferenceReturn,
    ) -> Result<(), TerminalInterpretError> {
        // Reserve all descriptors, tags and result homes before publishing any of them.
        self.structural_cases.validate_append(&returned.cases)?;
        self.reference_referents.validate_append(&returned.fields)?;
        self.structural_values.validate_append(&returned.values)?;
        self.structural_cases.append(&mut returned.cases)?;
        self.reference_referents.append(&mut returned.fields)?;
        self.structural_values.append(&mut returned.values)?;
        self.local_structural_identities
            .commit_cursor(returned.cursor);
        self.track_affine_result(result);
        Ok(())
    }
}
