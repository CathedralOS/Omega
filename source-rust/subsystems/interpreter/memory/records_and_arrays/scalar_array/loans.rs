// Captures borrowed fixed-array and element-view loans over packed scalar
// arrays or projected structural storage while preserving backing coordinates.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::TerminalStructuralValue;
use crate::engine::custody::{project_structural_value, resolve_structural_path_type};
use crate::engine::execution::TerminalExecution;
use crate::storage::element_views::{ElementView, ElementViewHome};
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    StructuralAccess, StructuralArgument, StructuralMultiplicity, StructuralParameterDeclaration,
    StructuralTypeShape,
};

struct CapturedArrayLoan {
    value: TerminalStructuralValue,
    companion: ElementView,
}

impl CapturedArrayLoan {
    fn into_companion(self) -> (TerminalStructuralValue, ElementView) {
        (self.value, self.companion)
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn prepare_scalar_array_reference(
        &self,
        referent_type: StructuralTypeId,
        argument: &StructuralArgument,
        identity_cursor: &mut Option<u64>,
        local_roots: &mut crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    ) -> Result<Option<(TerminalStructuralValue, ElementView)>, TerminalInterpretError> {
        if argument.access == StructuralAccess::Owned {
            return Ok(None);
        }
        let Some(collection_type) = self.lent_collection_type(referent_type, argument) else {
            return Ok(None);
        };
        Ok(self
            .capture_scalar_array_loan(
                referent_type,
                collection_type,
                argument,
                identity_cursor,
                local_roots,
            )?
            .map(CapturedArrayLoan::into_companion))
    }

    pub(crate) fn prepare_scalar_array_loan(
        &self,
        parameter: &StructuralParameterDeclaration,
        argument: &StructuralArgument,
        identity_cursor: &mut Option<u64>,
        local_roots: &mut crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    ) -> Result<Option<(TerminalStructuralValue, ElementView)>, TerminalInterpretError> {
        if parameter.access == StructuralAccess::Owned {
            return Ok(None);
        }
        let Some(collection_type) = self.lent_collection_type(parameter.structural_type, argument)
        else {
            return Ok(None);
        };
        let types = self.structural_types();
        let fixed_array_formal = matches!(
            types.get(&parameter.structural_type).map(|row| &row.shape),
            Some(StructuralTypeShape::FixedArray { .. })
        );
        let supported_memberships = fixed_array_formal
            || parameter.qualifications.is_empty() && parameter.projected_qualifications.is_empty();
        let Some(captured) = self.capture_scalar_array_loan(
            parameter.structural_type,
            collection_type,
            argument,
            identity_cursor,
            local_roots,
        )?
        else {
            return Ok(None);
        };
        if argument.access != parameter.access
            || parameter.multiplicity != StructuralMultiplicity::Unrestricted
            || !supported_memberships
            || fixed_array_formal && !borrowed_array_memberships_match(&captured.value, parameter)
        {
            return Err(malformed());
        }
        Ok(Some(captured.into_companion()))
    }

    fn capture_scalar_array_loan(
        &self,
        structural_type: StructuralTypeId,
        collection_type: StructuralTypeId,
        argument: &StructuralArgument,
        identity_cursor: &mut Option<u64>,
        local_roots: &mut crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    ) -> Result<Option<CapturedArrayLoan>, TerminalInterpretError> {
        if argument.access == StructuralAccess::Owned {
            return Ok(None);
        }
        let types = self.structural_types();
        if let Some(StructuralTypeShape::ElementView {
            access: Some(view_access),
            ..
        }) = types.get(&structural_type).map(|row| &row.shape)
            && !crate::storage::reference::access_covers(argument.access, *view_access)
        {
            return Err(malformed());
        }
        let fixed_array_formal = matches!(
            types.get(&structural_type).map(|row| &row.shape),
            Some(StructuralTypeShape::FixedArray { .. })
        );
        let preserves_membership_carrier = |whole: &[_], projected: &[_]| {
            fixed_array_formal || whole.is_empty() && projected.is_empty()
        };
        let Some(length) = (match self.structural_declaration(collection_type)?.shape {
            StructuralTypeShape::FixedArray { length, .. } => length.literal(),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Err(malformed()),
        }) else {
            return Ok(None);
        };
        let length = usize::try_from(length).map_err(|_| malformed())?;
        let root_type = self.live_structural_type(argument.place)?;
        let source_access =
            self.storage_carrier_access(argument.place, root_type, &argument.path)?;
        if !argument.access.admits(source_access) {
            return Err(malformed());
        }
        if argument.path.is_empty()
            && let Some(loan) = self.element_view_values.get(&argument.place)
        {
            let referent = self.structural_value(argument.place)?;
            if referent.structural_type != collection_type
                || !preserves_membership_carrier(
                    &referent.qualifications,
                    &referent.projected_qualifications,
                )
                || !loan.matches_descriptor_home(referent)
                || loan.len() != length
            {
                return Err(malformed());
            }
            let mut presented = referent.clone();
            presented.structural_type = structural_type;
            let loan = loan
                .subslice(0, length, argument.access)
                .ok_or(malformed())?
                .with_descriptor_home(presented.clone());
            return Ok(Some(CapturedArrayLoan {
                value: presented,
                companion: loan,
            }));
        }
        let (root, _) =
            self.array_storage_root_staged(argument.place, identity_cursor, local_roots)?;
        let (referent, captured_home) = if self.scalar_array_values.contains_key(&argument.place) {
            (
                project_structural_value(&types, &root, &argument.path)?,
                None,
            )
        } else {
            let projected = self.resolve_live_storage_projection(
                argument.place,
                &argument.path,
                argument.access,
            )?;
            // Byte-backed arrays must keep their checked region through
            // argument presentation. A structural array loan would discard
            // its byte offset and look for nonexistent local scalar cells.
            if projected.view_tip.is_some() || fixed_array_formal && projected.byte_region.is_some()
            {
                return Ok(None);
            }
            // Keep the established loan's backing and coordinates when
            // presenting the selected array to a new borrower.
            if let Some(window) = &projected.array_loan {
                let referent = &projected.value;
                if referent.structural_type != collection_type
                    || !preserves_membership_carrier(
                        &referent.qualifications,
                        &referent.projected_qualifications,
                    )
                    || window.len() != length
                {
                    return Err(malformed());
                }
                let mut presented = referent.clone();
                presented.structural_type = structural_type;
                let companion = window
                    .subslice(0, length, argument.access)
                    .ok_or(malformed())?
                    .with_descriptor_home(presented.clone());
                return Ok(Some(CapturedArrayLoan {
                    value: presented,
                    companion,
                }));
            }
            (projected.value, projected.collection_home)
        };
        // Aggregate arrays without an established view keep their existing
        // structural argument presentation.
        if fixed_array_formal && types.scalar_array_leaf_shape(collection_type).is_none() {
            return Ok(None);
        }
        if referent.structural_type != collection_type
            || !preserves_membership_carrier(
                &referent.qualifications,
                &referent.projected_qualifications,
            )
        {
            return Err(malformed());
        }
        let mut presented = referent.clone();
        presented.structural_type = structural_type;
        let home = match captured_home {
            Some(home) => Some(home),
            None if let Some(loan) = self.element_view_values.get(&argument.place) => {
                if !loan.matches_descriptor_home(&root)
                    || !argument.access.admits_referent(loan.access())
                {
                    return Err(malformed());
                }
                loan.captured_storage_home(&types, &argument.path)?
            }
            None if self.scalar_array_values.contains_key(&argument.place) => {
                Some(ElementViewHome {
                    storage: self.capture_primitive_home(argument.place)?,
                    path: argument.path.to_vec(),
                })
            }
            None => None,
        };
        let loan = ElementView::structural(referent, length, argument.access, home, argument.place)
            .with_descriptor_home(presented.clone());
        Ok(Some(CapturedArrayLoan {
            value: presented,
            companion: loan,
        }))
    }

    fn lent_collection_type(
        &self,
        structural_type: StructuralTypeId,
        argument: &StructuralArgument,
    ) -> Option<StructuralTypeId> {
        let types = self.structural_types();
        match types.get(&structural_type)?.shape {
            StructuralTypeShape::FixedArray { .. } => Some(structural_type),
            StructuralTypeShape::ElementView { element, .. } => {
                let root_type = self.live_structural_type(argument.place).ok()?;
                let collection_type =
                    resolve_structural_path_type(&types, root_type, &argument.path).ok()?;
                matches!(
                    types.get(&collection_type)?.shape,
                    StructuralTypeShape::FixedArray { element: source, .. } if source == element
                )
                .then_some(collection_type)
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => None,
        }
    }
}

// Shared borrows are covariant in qualifications (caller may supply more
// domains than the parameter requires), whereas mutable borrows require exact
// qualification equality so the callee cannot break caller-held domains.
pub(crate) fn borrowed_array_memberships_match(
    value: &TerminalStructuralValue,
    parameter: &StructuralParameterDeclaration,
) -> bool {
    parameter
        .qualifications
        .iter()
        .all(|domain| value.qualifications.contains(domain))
        && parameter
            .projected_qualifications
            .iter()
            .all(|row| value.projected_qualifications.contains(row))
        && (parameter.access == StructuralAccess::SharedBorrow
            || value
                .qualifications
                .iter()
                .all(|domain| parameter.qualifications.contains(domain))
                && value
                    .projected_qualifications
                    .iter()
                    .all(|row| parameter.projected_qualifications.contains(row)))
}

#[cfg(test)]
mod tests {
    use super::borrowed_array_memberships_match;
    use crate::boundary::values::TerminalStructuralValue;
    use semantic_vocabulary::{PlaceId, StructuralDomainId, StructuralTypeId};
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    #[test]
    fn borrowed_array_memberships_are_covariant_for_shared_and_invariant_for_mutable() {
        let structural_domain_1 = StructuralDomainId::new(1).unwrap();
        let structural_domain_2 = StructuralDomainId::new(2).unwrap();
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        let value = TerminalStructuralValue::minted(
            1,
            structural_type_id,
            vec![structural_domain_1, structural_domain_2],
        );
        let param = |access, qualifications| StructuralParameterDeclaration {
            place: PlaceId::new(1).unwrap(),
            position: 0,
            structural_type: structural_type_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            qualifications,
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        assert!(borrowed_array_memberships_match(
            &value,
            &param(
                StructuralAccess::SharedBorrow,
                vec![structural_domain_1].into()
            ),
        ));
        assert!(!borrowed_array_memberships_match(
            &value,
            &param(
                StructuralAccess::MutableBorrow,
                vec![structural_domain_1].into()
            ),
        ));
        assert!(borrowed_array_memberships_match(
            &value,
            &param(
                StructuralAccess::MutableBorrow,
                vec![structural_domain_1, structural_domain_2].into()
            ),
        ));
    }
}
