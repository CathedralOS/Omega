// Checks when a borrowed `BoundedOwned` byte sequence or projected field matches a callee's expected capacity and byte predicates.

use crate::descriptor_lifetimes::StructuralTypeIndex;
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralArgument, StructuralMultiplicity,
    StructuralParameterDeclaration, StructuralTypeShape, TerminalModule,
};

pub fn bounded_byte_owner_capacity(
    module: &TerminalModule,
    actual: &StructuralParameterDeclaration,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<u64> {
    bounded_byte_owner_capacity_from_catalogs(
        &module.types.structural_types,
        &module.types.structural_domains,
        actual,
        argument,
        expected,
    )
}

pub(crate) fn bounded_byte_owner_capacity_from_catalogs(
    types: &[terminal_psi::StructuralTypeDeclaration],
    domains: &[terminal_psi::StructuralDomainDeclaration],
    actual: &StructuralParameterDeclaration,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<u64> {
    let type_index = StructuralTypeIndex::new(types);
    bounded_byte_owner_capacity_in(&type_index, domains.iter(), actual, argument, expected)
}

pub(crate) fn bounded_byte_owner_capacity_in<'type_declaration, 'domain>(
    types: impl crate::StructuralDeclarations<'type_declaration>,
    domains: impl Iterator<Item = &'domain terminal_psi::StructuralDomainDeclaration> + Clone,
    actual: &StructuralParameterDeclaration,
    argument: &StructuralArgument,
    expected: &StructuralParameterDeclaration,
) -> Option<u64> {
    if actual.place != argument.place
        || argument.access != expected.access
        || expected.multiplicity != StructuralMultiplicity::Unrestricted
        || !matches!(
            actual.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
        || argument.access == StructuralAccess::Owned
        || (!argument.path.is_empty()
            && (!actual.qualifications.is_empty() || !actual.projected_qualifications.is_empty()))
    {
        return None;
    }
    let expected_type = types.find_declaration(expected.structural_type)?;
    let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity }) =
        expected_type.shape
    else {
        return None;
    };
    let (actual_capacity, field_predicates) = if argument.path.is_empty() {
        let declaration = types.find_declaration(actual.structural_type)?;
        let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity }) =
            declaration.shape
        else {
            return None;
        };
        (capacity, None)
    } else {
        let field =
            crate::runtime_structural_field(types.clone(), actual.structural_type, &argument.path)?;
        let ByteSequenceCarrier::BoundedOwned { capacity } =
            field.field_type.byte_sequence_carrier()?
        else {
            return None;
        };
        (capacity, Some(field.field_type.byte_predicates()))
    };
    if actual_capacity != capacity
        || !crate::reference_source_projection_accessible(
            types,
            actual.structural_type,
            actual.multiplicity,
            actual.access,
            &argument.path,
            argument.access,
        )
    {
        return None;
    }
    let required = crate::byte_parameter_predicates_in(domains.clone(), expected)?;
    let predicates = match field_predicates {
        Some(predicates) => predicates,
        None => crate::byte_parameter_predicates_in(domains, actual)?,
    };
    // Shared borrows are covariant in byte predicates (caller may offer stronger
    // facts than callee requires); mutable borrows require equivalence so the
    // callee cannot write bytes that violate the caller's stronger predicates.
    if !predicates.implies(required)
        || (argument.access != StructuralAccess::SharedBorrow && !required.implies(predicates))
    {
        return None;
    }
    Some(capacity)
}
