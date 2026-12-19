// Computes the effective borrow authority (`SharedBorrow` or `MutableBorrow`)
// of a byte-view or element-view place by walking backward through its
// producing instructions (`StructuralLeafCopy`, `UpgradeMutability`,
// `ByteSequenceSubslice`, `ElementViewSubslice`, `EstablishElementView`,
// parameters, and byte literals). Each hop checks that the producer supplies
// the required access and preserves descriptor presentation; projected leaf
// copies delegate to `copied::projected_view`.

// Scope boundary: this module only verifies access authority along the
// descriptor provenance chain; it does not compute runtime byte offsets or
// emit instructions.

use legalized_operations::LegalizedScalarInstructionKind as I;
use semantic_vocabulary::{PlaceId, StructuralPlaceKind};
use terminal_psi::{StructuralAccess as A, StructuralMultiplicity as M, StructuralTypeShape};

pub(crate) mod copied;

fn supplies(actual: A, requested: A) -> bool {
    actual == A::Owned
        || matches!(
            (actual, requested),
            (A::MutableBorrow, A::SharedBorrow | A::MutableBorrow)
                | (A::SharedBorrow, A::SharedBorrow)
        )
}

pub(crate) fn view_access(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<A> {
    // Cap the backward walk at the total number of declared structural places
    // so a malformed or cyclic copy chain fails closed without a visited set.
    let budget = function.structural.as_ref()?.structural_places.len();
    view_access_with_budget(function, place, budget)
}

fn same_descriptor_presentation(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    actual: semantic_vocabulary::StructuralTypeId,
    expected: semantic_vocabulary::StructuralTypeId,
) -> bool {
    function.structural.as_ref().is_some_and(|signature| {
        terminal_semantics::borrowed_referent_presentation(
            signature.structural_types.iter(),
            actual,
            expected,
        ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
    })
}

fn view_access_with_budget(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    mut place: PlaceId,
    budget: usize,
) -> Option<A> {
    let signature = function.structural.as_ref()?;
    let mut required = A::SharedBorrow;
    let mut initial = None;
    let mut expected_type = None;
    for remaining in (0..budget).rev() {
        if let Some((_, result)) = super::descriptor_result(function, place)
            .or_else(|| super::descriptor_home(function, place))
        {
            let access = terminal_semantics::descriptor_results::descriptor_value_access(
                signature.structural_types.iter(),
                result.structural_type,
                result.multiplicity,
            )?;
            return (supplies(access, required)
                && expected_type.is_none_or(|identity| {
                    same_descriptor_presentation(function, result.structural_type, identity)
                }))
            .then_some(initial.unwrap_or(access));
        }
        let mut declarations = signature
            .structural_places
            .iter()
            .filter(|declaration| declaration.id == place);
        let declaration = declarations.next()?;
        if declarations.next().is_some() {
            return None;
        }
        let mut parameters = signature
            .parameters
            .iter()
            .map(|parameter| (None, &parameter.semantic))
            .chain(function.blocks.iter().flat_map(|block| {
                block
                    .structural_parameters
                    .iter()
                    .map(move |parameter| (Some(block.id), parameter))
            }))
            .filter(|(_, parameter)| parameter.place == place);
        if let Some((owner, parameter)) = parameters.next() {
            let expected_kind = owner.map_or(
                StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
                |block| StructuralPlaceKind::BlockParameter {
                    block,
                    position: parameter.position,
                },
            );
            let access = terminal_semantics::descriptor_parameter_access(
                parameter,
                signature.structural_types.iter(),
            )?;
            if parameters.next().is_some()
                || declaration.kind != expected_kind
                || expected_type.is_some_and(|identity| {
                    !same_descriptor_presentation(function, parameter.structural_type, identity)
                })
                || (!parameter.qualifications.is_empty()
                    && !(matches!(access, A::SharedBorrow | A::MutableBorrow)
                        && signature.structural_types.iter().any(|row| {
                            row.id == parameter.structural_type
                                && (row.shape.is_borrowed_byte_carrier()
                                    || matches!(row.shape, StructuralTypeShape::ElementView { .. }))
                        })))
                || !supplies(access, required)
            {
                return None;
            }
            return Some(initial.unwrap_or(access));
        }
        if let StructuralPlaceKind::ByteSequenceLiteral {
            structural_type, ..
        } = declaration.kind
        {
            if required != A::SharedBorrow
                || expected_type.is_some_and(|expected| !same_descriptor_presentation(function, structural_type, expected))
                || !signature.structural_types.iter().any(|row|
                    row.id == structural_type && row.shape.is_borrowed_byte_view())
                || !function.instructions().any(|row|
                    matches!(&row.kind, I::EstablishByteSequenceLiteral { destination, structural_type: actual, .. }
                        if destination == declaration && actual.id == structural_type)) {
                return None;
            }
            return Some(initial.unwrap_or(A::SharedBorrow));
        }
        let (producer, structural_type) = declaration.kind.as_operation_result()?;
        if expected_type.is_some_and(|identity| {
            !same_descriptor_presentation(function, structural_type, identity)
        }) || !signature.structural_types.iter().any(|row| {
            row.id == structural_type
                && (matches!(row.shape, StructuralTypeShape::ElementView { .. })
                    || row.shape.is_borrowed_byte_carrier())
        }) {
            return None;
        }
        let mut producers = function
            .instructions()
            .filter(|row| row.operation == producer);
        let row = producers.next()?;
        if producers.next().is_some() || row.result.is_some() {
            return None;
        }
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        let result = match &row.kind {
            I::ByteSequenceSubslice { result, .. }
            | I::ElementViewSubslice { result, .. }
            | I::EstablishElementView { result, .. }
            | I::UpgradeMutability { result, .. }
            | I::StructuralLeafCopy { result, .. } => result,
            _ => return None,
        };
        if result.place != place
            || result.structural_type != structural_type
            || result
                .projected_qualifications
                .iter()
                .any(|row| !row.is_element_membership())
            || !result.qualification_establishments.is_empty()
            || !result.claims.is_empty()
        {
            return None;
        }
        let access = terminal_semantics::descriptor_results::descriptor_value_access(
            signature.structural_types.iter(),
            result.structural_type,
            result.multiplicity,
        )?;
        if !supplies(access, required) {
            return None;
        }
        initial.get_or_insert(access);
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        match &row.kind {
            I::StructuralLeafCopy {
                source,
                path,
                byte_offset,
                shape,
                indices,
                ..
            } => {
                if !matches!(access, A::SharedBorrow | A::MutableBorrow) {
                    return None;
                }
                if matches!(path, operation_operands::structural_stores::StructuralCopyPath::Ordinary(path) if path.is_empty())
                {
                    if *byte_offset != 0
                        || !indices.is_empty()
                        || crate::instruction_selection::structural_inputs::structural_reference_input::shape(
                            structural_type,
                            function.geometry(),
                        )? != *shape
                    {
                        return None;
                    }
                    required = access;
                    expected_type = Some(structural_type);
                    place = *source;
                } else {
                    copied::projected_view(function, row, access)?;
                    return initial;
                }
            }
            I::UpgradeMutability { source, .. } => {
                if access != A::MutableBorrow {
                    return None;
                }
                projected_source_access(function, source, A::SharedBorrow, remaining)?;
                return initial;
            }
            I::ByteSequenceSubslice { source, .. } | I::ElementViewSubslice { source, .. } => {
                projected_source_access(function, source, access, remaining)?;
                return initial;
            }
            I::EstablishElementView {
                source,
                destination,
                element,
                ..
            } => {
                if *destination != place || source.access != access
                    || !signature.structural_types.iter().any(|row| row.id == structural_type && (
                        matches!(row.shape, StructuralTypeShape::ElementView { element: declared, .. } if declared == *element)
                        || row.shape.is_borrowed_byte_carrier() && signature.structural_types.iter().any(|leaf|
                            leaf.id == *element && matches!(leaf.shape,
                                StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(integer))
                                if Ok(integer) == semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8))))) {
                    return None;
                }
                projected_source_access(function, source, access, remaining)?;
                return initial;
            }
            _ => return None,
        }
    }
    None
}

fn projected_source_access(
    function: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    source: &terminal_psi::StructuralArgument,
    requested: A,
    budget: usize,
) -> Option<()> {
    use crate::instruction_selection::structural_inputs::structural_reference_input as geometry;
    use structural_storage_queries::storage_projection::StructuralStorageProjection;
    let signature = function.structural.as_ref()?;
    let types = function.geometry();
    let mut current = crate::instruction_selection::selection::reference_input::root_type(
        function,
        source.place,
    )?;
    let mut authority = if types.iter().any(|row| {
        row.id == current
            && (matches!(row.shape, StructuralTypeShape::ElementView { .. })
                || row.shape.is_borrowed_byte_carrier())
    }) {
        view_access_with_budget(function, source.place, budget)?
    } else if let Some(parameter) = signature
        .parameters
        .iter()
        .map(|parameter| &parameter.semantic)
        .chain(function.block_structural_parameters())
        .find(|parameter| parameter.place == source.place)
    {
        parameter.access
    } else {
        crate::instruction_selection::selection::aggregate_result_input::home(
            function,
            source.place,
        )?;
        A::Owned
    };
    if !supplies(source.access, requested) || authority == A::WriteOnlyBorrow {
        return None;
    }
    // Each `Referent` hop intersects the running authority with the reference's
    // own access, rejecting `WriteOnlyBorrow` because views require readable
    // backing or explicit mutable authority.
    let mut prefix_start = 0;
    for (position, segment) in source.path.iter().enumerate() {
        if *segment != terminal_psi::StructuralPathSegment::Referent {
            continue;
        }
        let (reference, _, _) =
            geometry::runtime_projection(current, &source.path[prefix_start..position], types)?;
        let StructuralTypeShape::Reference { referent, access } =
            types.declaration(reference).ok()?.shape
        else {
            return None;
        };
        authority = if supplies(authority, access) {
            access
        } else if supplies(access, authority) {
            authority
        } else {
            return None;
        };
        if authority == A::WriteOnlyBorrow {
            return None;
        }
        current = referent;
        prefix_start = position + 1;
    }
    let selected =
        structural_storage_queries::storage_projection::structural_borrowed_storage_projection(
            types.iter(),
            current,
            &source.path[prefix_start..],
            requested,
        )?;
    let ceiling = match selected {
        StructuralStorageProjection::ByteField { carrier, .. } => match carrier {
            terminal_psi::ByteSequenceCarrier::BorrowedView { access }
            | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. } => {
                access.unwrap_or(A::SharedBorrow)
            }
            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => A::Owned,
        },
        StructuralStorageProjection::Endpoint(identity) => {
            match types.declaration(identity).ok()?.shape {
                StructuralTypeShape::ElementView { access, .. } => access.unwrap_or({
                    if source.path.len() == prefix_start {
                        authority
                    } else {
                        A::SharedBorrow
                    }
                }),
                StructuralTypeShape::FixedArray { .. } => authority,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access }
                    | terminal_psi::ByteSequenceCarrier::BoundedView { access, .. },
                ) => access.unwrap_or(authority),
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
                ) => A::Owned,
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => return None,
            }
        }
        StructuralStorageProjection::CollectionWindow { .. }
        | StructuralStorageProjection::ScalarField(_) => return None,
    };
    (supplies(authority, requested) && supplies(ceiling, requested)).then_some(())
}
