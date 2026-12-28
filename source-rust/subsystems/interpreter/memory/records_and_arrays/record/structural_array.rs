// Establishes fixed-length structural arrays and immutable stored-length
// element views from owned element operands.

use super::storage::{ConstructorStorage, ConstructorValue};
use super::*;
use crate::engine::execution::operation_kind;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{OperationKind, StructuralPathQualification};

fn validate_element_memberships(
    execution: &TerminalExecution<'_>,
    child: &ConstructorValue<'_>,
    required: &[semantic_vocabulary::StructuralDomainId],
    projected_required: &[StructuralPathQualification],
) -> Result<(), TerminalInterpretError> {
    let (actual, projected) = child.memberships();
    if required.iter().any(|domain| !actual.contains(domain)) {
        return Err(malformed());
    }
    let mut types_and_cases = None;
    for row in projected_required {
        if projected.contains(row) {
            continue;
        }
        if let ConstructorValue::Access(value) = child {
            let (types, cases) = types_and_cases.get_or_insert_with(|| {
                (
                    execution.structural_types(),
                    execution
                        .array_initialization
                        .cases(&execution.structural_cases),
                )
            });
            if !crate::boundary::structural_inputs::case_membership::case_projection_in_value_is_active(
                types,
                value,
                cases,
                &row.path,
            )? {
                continue;
            }
        }
        return Err(malformed());
    }
    Ok(())
}

impl TerminalExecution<'_> {
    // The same array operation owns the supplied element roster. A
    // stored-length result retains those values in Terminal's existing
    // immutable sequence backing rather than relabeling inline storage.
    fn establish_immutable_elements(
        &mut self,
        result: &terminal_psi::StructuralOperationResult,
        element: StructuralTypeId,
        elements: &[terminal_psi::StructuralArgument],
    ) -> Result<crate::engine::execution::OperationFlow, TerminalInterpretError> {
        use crate::storage::element_views::{
            ElementView, immutable_sequence::ImmutableStructuralSequence,
        };
        let element_declaration = self.structural_declaration(element)?;
        if !result.qualifications.is_empty()
            || !result.claims.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.result_place_in_use(result.place)
            || element_declaration.owns_linear_claim
            || !element_declaration.no_code_affine_cleanup
            || !element_declaration.descriptor_cleanup
        {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let mut descriptor = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            Vec::new(),
        );
        let mut staged = ConstructorStorage::new(self.account.as_ref());
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        let mut claim_operands = Vec::with_capacity(elements.len());
        let (required, projected) = StructuralPathQualification::select(
            &[],
            &result.projected_qualifications,
            &[StructuralPathSegment::AllElements],
        );
        let account = self.account.clone();
        // from_values reserves and meters the complete retained roster
        // before asking this iterator to construct any element.
        let values = ImmutableStructuralSequence::from_values(
            elements.len(),
            elements.iter().enumerate().map(|(index, argument)| {
                let child = ConstructorValue::resolve(self, argument)?;
                if argument.access != StructuralAccess::Owned
                    || argument.place == result.place
                    || child.structural_type() != element
                {
                    return Err(malformed());
                }
                let transfers =
                    self.stage_constructor_operand(argument, &mut frontier, &mut consumed)?;
                validate_element_memberships(self, &child, &required, &projected)?;
                let (whole, child_projected) = child.memberships();
                let mut value = TerminalStructuralValue::minted(
                    self.local_structural_identities
                        .allocate_staged(&mut cursor)?,
                    element,
                    whole.to_vec(),
                );
                value.projected_qualifications = child_projected.to_vec();
                let destination = StructuralRuntimePlace::from(&value);
                staged.stage(self, argument, &child, &destination, transfers)?;
                claim_operands.push((
                    argument,
                    vec![StructuralPathSegment::FixedIndex(
                        u64::try_from(index).map_err(|_| malformed())?,
                    )],
                ));
                Ok(value)
            }),
            account.as_ref(),
        )?;
        descriptor.projected_qualifications = result.projected_qualifications.to_vec();
        let claims = self.stage_constructor_claims(
            super::ResultClaimOrigin::Construction,
            result,
            &claim_operands,
            &mut frontier,
            &|current| staged.case_at_projection(self, &descriptor, &current.path),
        )?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        // Reserve both published homes before any staged storage is
        // made visible. Append transfers those already funded rows.
        let mut homes = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, descriptor.clone())],
        )?;
        let mut views = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(
                result.place,
                ElementView::immutable_sequence(values, descriptor, result.place),
            )],
        )?;
        self.structural_values.validate_append(&homes)?;
        self.element_view_values.validate_append(&views)?;
        staged.publish(self)?;
        self.element_view_values.append(&mut views)?;
        self.structural_values.append(&mut homes)?;
        retirement.commit(self)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(crate::engine::execution::OperationFlow::Advance)
    }

    pub(crate) fn execute_establish_structural_array(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<crate::engine::execution::OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => EstablishStructuralArray { elements });
        let result = operation.result.structural().ok_or(malformed())?;
        let (element, length) = match &self.structural_declaration(result.structural_type)?.shape {
            StructuralTypeShape::ElementView {
                element,
                access: None | Some(StructuralAccess::SharedBorrow),
            } => return self.establish_immutable_elements(result, *element, elements),
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => (*element, *length),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Err(malformed()),
        };
        if u64::try_from(elements.len()).ok() != Some(length)
            || !result.qualifications.is_empty()
            || self.live_affine_discard_at(result.place).is_some()
            || crate::engine::custody::place_is_claimed(&self.live_claims, result.place)
        {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let mut value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            Vec::new(),
        );
        let mut staged = ConstructorStorage::new(self.account.as_ref());
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        let mut claim_operands = Vec::with_capacity(elements.len());
        let (required, projected) = StructuralPathQualification::select(
            &[],
            &result.projected_qualifications,
            &[StructuralPathSegment::AllElements],
        );
        for (index, argument) in elements.iter().enumerate() {
            let child = ConstructorValue::resolve(self, argument)?;
            if argument.access != StructuralAccess::Owned
                || argument.place == result.place
                || child.structural_type() != element
            {
                return Err(malformed());
            }
            let transfers_custody =
                self.stage_constructor_operand(argument, &mut frontier, &mut consumed)?;
            let destination = StructuralRuntimePlace {
                opaque_identity: value.opaque_identity,
                path: vec![StructuralPathSegment::FixedIndex(
                    u64::try_from(index).map_err(|_| malformed())?,
                )],
            };
            validate_element_memberships(self, &child, &required, &projected)?;
            claim_operands.push((argument, destination.path.clone()));
            staged.stage(self, argument, &child, &destination, transfers_custody)?;
        }
        // Each element delivered the declared domains. Keep the same
        // family on the aggregate so a checked index can project it.
        value.projected_qualifications = result.projected_qualifications.to_vec();
        staged.publish_construction(
            self,
            result,
            value,
            &claim_operands,
            Some(frontier),
            &consumed,
            None,
        )?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(crate::engine::execution::OperationFlow::Advance)
    }
}
