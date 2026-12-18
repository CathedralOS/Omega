// Validates access-view referent projection paths, canonical qualification lists, and `TerminalAccessViewInput` parameter bindings.

use crate::exactly_one::exactly_one;
use semantic_vocabulary::{StructuralDomainId, StructuralTypeId};
use terminal_psi::{
    StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
    TerminalModule,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessViewReferentError {
    QualificationsNonCanonical,
    BackingUndeclared(StructuralTypeId),
    RangeUnresolved,
    QualificationUndeclared(StructuralDomainId),
    QualificationCarrier(StructuralDomainId),
}

pub fn validate_access_view_referent(
    module: &TerminalModule,
    structural_type: StructuralTypeId,
    path: &[StructuralPathSegment],
    qualifications: &[StructuralDomainId],
) -> Result<(), AccessViewReferentError> {
    if qualifications.windows(2).any(|pair| pair[0] >= pair[1]) {
        return Err(AccessViewReferentError::QualificationsNonCanonical);
    }
    let declarations = &module.types.structural_types;
    let dense = structural_types_are_dense(declarations);
    let Some(root_declaration) = declared_structural_type(declarations, dense, structural_type)
    else {
        return Err(AccessViewReferentError::BackingUndeclared(structural_type));
    };
    if resolve_referent_place(declarations, dense, root_declaration, path).is_none() {
        return Err(AccessViewReferentError::RangeUnresolved);
    }
    for domain in qualifications {
        let declaration = module
            .structural_domain(*domain)
            .ok_or(AccessViewReferentError::QualificationUndeclared(*domain))?;
        if declaration.carrier != structural_type {
            return Err(AccessViewReferentError::QualificationCarrier(*domain));
        }
    }
    Ok(())
}

fn structural_types_are_dense(declarations: &[StructuralTypeDeclaration]) -> bool {
    declarations
        .iter()
        .enumerate()
        .all(|(index, declaration)| declaration.id.get() == (index + 1) as u64)
}

fn declared_structural_type(
    declarations: &[StructuralTypeDeclaration],
    dense: bool,
    structural_type: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    if dense {
        return usize::try_from(structural_type.get().checked_sub(1)?)
            .ok()
            .and_then(|index| declarations.get(index));
    }
    let mut matching = declarations
        .iter()
        .filter(|declaration| declaration.id == structural_type);
    let declaration = matching.next()?;
    matching.next().is_none().then_some(declaration)
}

fn resolve_referent_place(
    declarations: &[StructuralTypeDeclaration],
    dense: bool,
    root_declaration: &StructuralTypeDeclaration,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    let mut declaration = root_declaration;
    let mut structural_type = root_declaration.id;
    for (index, segment) in path.iter().enumerate() {
        if index > 0 {
            declaration = declared_structural_type(declarations, dense, structural_type)?;
        }
        structural_type = match (segment, &declaration.shape) {
            (
                StructuralPathSegment::Field(identity),
                terminal_psi::record_or_mixed_shape_pattern!(fields),
            ) => {
                let field = exactly_one(fields.iter(), |field| {
                    field.identity == *identity && !field.relevance.is_erased()
                })?;
                match &field.field_type {
                    StructuralFieldType::Structural(next) => *next,
                    leaf => {
                        leaf.canonical_leaf_type()?
                            .leaf_declaration(declarations.iter())?
                            .id
                    }
                }
            }
            (
                StructuralPathSegment::FixedIndex(index),
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                },
            ) if index < length => *element,
            (StructuralPathSegment::Referent, StructuralTypeShape::Reference { referent, .. }) => {
                *referent
            }
            _ => return None,
        };
    }
    Some(structural_type)
}

pub use terminal_psi::access::AccessViewInputError;

pub fn access_view_input_parameter<'module>(
    module: &'module TerminalModule,
    row: &terminal_psi::TerminalAccessViewInput,
) -> Result<&'module terminal_psi::StructuralParameterDeclaration, AccessViewInputError> {
    let machine = module
        .machine(row.machine)
        .ok_or(AccessViewInputError::MachineMissing)?;
    let declaration = machine
        .declaration
        .as_ref()
        .ok_or(AccessViewInputError::DeclarationMissing)?;
    if declaration.machine.identity() != row.source_machine_identity {
        return Err(AccessViewInputError::MachineIdentityMismatch);
    }
    let parameter = machine
        .structural_parameters
        .get(row.runtime_position as usize);
    let target_type = parameter.map(|param| param.structural_type);
    let mut has_carrier_identity = false;
    let mut carrier_for_param = None;
    for carrier in &module.types.structural_types {
        if carrier.identity == row.carrier_identity {
            has_carrier_identity = true;
        }
        if carrier_for_param.is_none() && target_type == Some(carrier.id) {
            carrier_for_param = Some(carrier);
        }
        if has_carrier_identity && (target_type.is_none() || carrier_for_param.is_some()) {
            break;
        }
    }
    if !has_carrier_identity {
        return Err(AccessViewInputError::CarrierIdentityMissing);
    }
    if declaration.state.identity() != row.source_state_identity {
        return Err(AccessViewInputError::StateIdentityMismatch);
    }
    let parameter = parameter.ok_or(AccessViewInputError::ParameterMissing)?;
    let carrier = carrier_for_param.ok_or(AccessViewInputError::CarrierIdentityMissing)?;
    if carrier.identity != row.carrier_identity {
        return Err(AccessViewInputError::CarrierMismatch);
    }
    if parameter.access != row.access || row.access == terminal_psi::StructuralAccess::Owned {
        return Err(AccessViewInputError::AccessMismatch);
    }
    Ok(parameter)
}
