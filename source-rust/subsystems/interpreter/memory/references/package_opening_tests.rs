// Unit tests for opened call-reference resolution and package-reference return backing validation.

use super::*;
use crate::engine::calls::frames::tests::empty_program;

use terminal_psi::{StructuralTypeDeclaration, TerminalIdentityIndex};

fn declaration(id: StructuralTypeId, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
    StructuralTypeDeclaration {
        id,
        identity: TerminalIdentityIndex(id.get() as u32),
        declaration_identity: Default::default(),
        shape,
        requires: vec![],
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
    }
}

#[test]
fn opened_reference_checks_the_stored_referent_at_its_exact_home() {
    let witness = StructuralTypeId::new(1).unwrap();
    let file = StructuralTypeId::new(2).unwrap();
    let socket = StructuralTypeId::new(3).unwrap();
    let reference = StructuralTypeId::new(4).unwrap();
    let access = StructuralAccess::MutableBorrow;
    let mut program = empty_program();
    let catalog = &mut std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut()
        .types
        .structural_types;
    for (id, shape) in [
        (witness, StructuralTypeShape::Opaque),
        (file, StructuralTypeShape::Opaque),
        (socket, StructuralTypeShape::Opaque),
        (
            reference,
            StructuralTypeShape::Reference {
                referent: witness,
                access,
            },
        ),
    ] {
        catalog.push(declaration(id, shape));
    }
    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let left = TerminalStructuralValue::minted(10, reference, vec![]);
    let right = TerminalStructuralValue::minted(11, reference, vec![]);
    let file_state = TerminalStructuralValue::minted(12, file, vec![]);
    let socket_state = TerminalStructuralValue::minted(13, socket, vec![]);
    for (carrier, state) in [(&left, &file_state), (&right, &socket_state)] {
        execution
            .reference_referents
            .insert(
                StructuralRuntimePlace::from(carrier),
                ReferenceReferent::from_view(state.clone()),
            )
            .unwrap();
    }
    let read = |execution: &TerminalExecution<'_>, carrier: &TerminalStructuralValue| {
        execution
            .resolve_reference_storage_projection(
                carrier,
                &[StructuralPathSegment::Referent],
                access,
            )
            .map(|resolved| resolved.unwrap().value)
    };
    assert!(read(&execution, &left).is_err());
    execution
        .opened_call_references
        .insert(StructuralRuntimePlace::from(&left), file)
        .unwrap();
    assert_eq!(read(&execution, &left).unwrap(), file_state);
    assert!(read(&execution, &right).is_err());
    execution
        .opened_call_references
        .insert(StructuralRuntimePlace::from(&left), socket)
        .unwrap();
    assert!(read(&execution, &left).is_err());
}

#[test]
fn returned_package_reference_must_keep_its_arguments_backing() {
    use terminal_psi::{
        StructuralFieldDeclaration, StructuralFieldType, StructuralRecordStorage,
        StructuralReferenceOrigin, StructuralReferenceResultSource, TerminalPackageSchema,
    };
    let ty = |id| StructuralTypeId::new(id).unwrap();
    let (witness, file, reference, package) = (ty(1), ty(2), ty(3), ty(4));
    let field = TerminalIdentityIndex(5);
    let field_path = vec![StructuralPathSegment::Field(field)];
    let access = StructuralAccess::SharedBorrow;
    let input = PlaceId::new(1).unwrap();
    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    module.types.structural_types.extend([
        declaration(witness, StructuralTypeShape::Opaque),
        declaration(file, StructuralTypeShape::Opaque),
        declaration(
            reference,
            StructuralTypeShape::Reference {
                referent: witness,
                access,
            },
        ),
        declaration(
            package,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
                    identity: field,
                    declaration_identity: Default::default(),
                    field_type: StructuralFieldType::Structural(reference),
                    relevance: language_core::BindingRelevance::Relevant,
                    storage: None,
                    inline_carrier: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ]);
    module
        .execution
        .packages
        .schemas
        .push(TerminalPackageSchema {
            record: package,
            witnesses: vec![witness],
        });
    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let argument = TerminalStructuralValue::minted(10, package, vec![]);
    let result = TerminalStructuralValue::minted(11, package, vec![]);
    let original = TerminalStructuralValue::minted(12, file, vec![]);
    let other = TerminalStructuralValue::minted(13, file, vec![]);
    let field_home = |value: &TerminalStructuralValue| StructuralRuntimePlace {
        opaque_identity: value.opaque_identity,
        path: field_path.clone(),
    };
    execution
        .reference_referents
        .insert(
            field_home(&argument),
            ReferenceReferent::from_view(original.clone()),
        )
        .unwrap();
    let mut signature = StructuralResultDeclaration {
        place: PlaceId::new(2).unwrap(),
        structural_type: package,
        multiplicity: StructuralMultiplicity::Unrestricted,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        reference_sources: vec![StructuralReferenceResultSource {
            path: field_path.clone(),
            sources: vec![],
        }]
        .into(),
    };
    let mut parameter = StructuralParameterDeclaration {
        place: input,
        position: 0,
        structural_type: package,
        multiplicity: StructuralMultiplicity::Unrestricted,
        access,
        qualifications: vec![].into(),
        projected_qualifications: vec![].into(),
        additional_input_qualifications: vec![].into(),
    };
    // Repacking reads the loan in the incoming package. First-time
    // construction borrows the concrete input directly. Both keep its address.
    for (value, path) in [
        (
            argument,
            vec![
                StructuralPathSegment::Field(field),
                StructuralPathSegment::Referent,
            ],
        ),
        (original.clone(), vec![]),
    ] {
        parameter.structural_type = value.structural_type;
        execution.structural_values.insert(input, value).unwrap();
        signature.reference_sources[0].sources = vec![StructuralReferenceOrigin::Parameter(
            StructuralArgument {
                place: input,
                access,
                path: path.into(),
            }
            .into(),
        )];
        let rows = execution
            .bind_reference_return_backings(
                std::slice::from_ref(&parameter),
                &signature,
                &execution.structural_values,
                &execution.aggregate_argument_backings,
                &execution.primitive_loan_values,
                &execution.element_view_values,
                &execution.byte_sequence_values,
                &execution.access_view_occurrences,
            )
            .unwrap();
        execution
            .entry_reference_backings
            .get_or_insert_with(Default::default)
            .rows = rows;
        for (referent, valid) in [(original.clone(), true), (other.clone(), false)] {
            execution
                .reference_referents
                .insert(field_home(&result), ReferenceReferent::from_view(referent))
                .unwrap();
            assert_eq!(
                execution
                    .validate_reference_return(&signature, &result)
                    .is_ok(),
                valid
            );
        }
    }
}
