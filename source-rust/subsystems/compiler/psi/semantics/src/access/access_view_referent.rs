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
    if row.carrier_identity.is_absent() {
        return Err(AccessViewInputError::CarrierIdentityMissing);
    }
    let parameter = machine
        .structural_parameters
        .get(row.runtime_position as usize);
    let target_type = parameter.map(|param| param.structural_type);
    let mut has_carrier_identity = false;
    let mut carrier_for_parameter = None;
    let mut duplicate_target_type = false;
    for carrier in &module.types.structural_types {
        if carrier.identity == row.carrier_identity {
            has_carrier_identity = true;
        }
        if target_type == Some(carrier.id) {
            if carrier_for_parameter.is_some() {
                duplicate_target_type = true;
            } else {
                carrier_for_parameter = Some(carrier);
            }
        }
    }
    if !has_carrier_identity {
        return Err(AccessViewInputError::CarrierIdentityMissing);
    }
    if declaration.state.identity() != row.source_state_identity {
        return Err(AccessViewInputError::StateIdentityMismatch);
    }
    let parameter = parameter.ok_or(AccessViewInputError::ParameterMissing)?;
    if duplicate_target_type {
        return Err(AccessViewInputError::CarrierIdentityMissing);
    }
    let carrier = carrier_for_parameter.ok_or(AccessViewInputError::CarrierIdentityMissing)?;
    if carrier.identity != row.carrier_identity {
        return Err(AccessViewInputError::CarrierMismatch);
    }
    if parameter.access != row.access || row.access == terminal_psi::StructuralAccess::Owned {
        return Err(AccessViewInputError::AccessMismatch);
    }
    Ok(parameter)
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{MachineId, PlaceId};
    use terminal_psi::{
        CheckedMachineDeclaration, NominalDeclarationIdentity, StructuralAccess,
        StructuralMultiplicity, StructuralParameterDeclaration, StructuralRecordStorage,
        TerminalAccessViewInput, TerminalIdentityIndex, TerminalIdentityTableBuilder,
    };

    #[test]
    fn access_view_input_parameter_rejects_absent_carrier_and_duplicate_structural_types() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let machine_id_text = identities.intern("pkg::Machine");
        let state_id_text = identities.intern("pkg::Machine::entry");
        let carrier_id_text = identities.intern("pkg::Carrier");
        let callable_id_text = identities.intern("pkg::Machine::entry()");

        let machine_id = MachineId::new(1).unwrap();
        let carrier_type_id = StructuralTypeId::new(1).unwrap();
        let mut machine = crate::module_analyses::tests::machine(1, Vec::new());
        machine.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(machine_id_text),
            state: NominalDeclarationIdentity::new(state_id_text),
            semantic_declaration: machine_id_text,
            parameter_types: Vec::new(),
            callable: callable_id_text,
            result_type: TerminalIdentityIndex::ABSENT,
            contract: [1; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
        machine
            .structural_parameters
            .push(StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: carrier_type_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Default::default(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });

        let carrier_declaration = StructuralTypeDeclaration {
            id: carrier_type_id,
            identity: carrier_id_text,
            declaration_identity: carrier_id_text,
            shape: StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Packed,
            },
            multiplicity: StructuralMultiplicity::Unrestricted,
            owns_linear_claim: false,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        };

        let mut module = TerminalModule::for_entry(machine_id);
        module.identities = identities.build();
        module.machines = vec![machine];
        module.types.structural_types = vec![carrier_declaration.clone()];

        let mut row = TerminalAccessViewInput {
            machine: machine_id,
            position: 0,
            runtime_position: 0,
            carrier_identity: carrier_id_text,
            source_machine_identity: machine_id_text,
            source_state_identity: state_id_text,
            source_parameter_identity: TerminalIdentityIndex::ABSENT,
            access: StructuralAccess::SharedBorrow,
            binding_is_const: false,
            binding_is_mutable: false,
            view_identity: TerminalIdentityIndex::ABSENT,
            policy_identity: TerminalIdentityIndex::ABSENT,
            policy_plan_machine_identity: TerminalIdentityIndex::ABSENT,
            schema_identity: TerminalIdentityIndex::ABSENT,
            placement_report_fingerprint: 1,
            placement_commitment: [1; 32],
        };
        assert!(access_view_input_parameter(&module, &row).is_ok());

        // Absent carrier identity is refused even if a type has ABSENT identity.
        let mut absent_declaration = carrier_declaration.clone();
        absent_declaration.id = StructuralTypeId::new(2).unwrap();
        absent_declaration.identity = TerminalIdentityIndex::ABSENT;
        module.types.structural_types.push(absent_declaration);
        row.carrier_identity = TerminalIdentityIndex::ABSENT;
        assert_eq!(
            access_view_input_parameter(&module, &row),
            Err(AccessViewInputError::CarrierIdentityMissing)
        );

        // Duplicate StructuralTypeId rows for the parameter type are refused.
        row.carrier_identity = carrier_id_text;
        module.types.structural_types = vec![carrier_declaration.clone(), carrier_declaration];
        assert_eq!(
            access_view_input_parameter(&module, &row),
            Err(AccessViewInputError::CarrierIdentityMissing)
        );
    }
}
