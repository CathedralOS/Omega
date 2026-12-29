// Validates the `ActivationPreparation` sum layout (`Ready` / `Rejected` cases and retained backing carrier) for `owned_activation::prepare_shape`.

use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind, StructuralFieldType,
    StructuralMultiplicity, StructuralTypeShape, TerminalModule,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreparationShape {
    pub selected: terminal_psi::TerminalPreparedActivationEntry,
    pub result: StructuralTypeId, // `ActivationPreparation` sum type.
    pub ready: StructuralCaseId,
    pub owner: StructuralFieldId, // `Ready::owner` field holding the linear `ReadyActivation`.
    pub owner_type: StructuralTypeId, // Artifact-local `ReadyActivation` carrier.
    pub rejected: StructuralCaseId,
    pub arguments: StructuralFieldId, // `Rejected::arguments` returning the caller's arguments unchanged.
    pub retained: StructuralFieldId, // `Rejected::retained` returning the exclusive backing slice unchanged.
    pub retained_carrier: StructuralTypeId, // Resolved mutable byte-slice carrier of `retained`.
}

/// This checks the source members and their physical carriers, not the size
/// offered by a caller or whether a target can run on that backing.
pub(super) fn result_shape(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    selected: terminal_psi::TerminalPreparedActivationEntry,
) -> Result<PreparationShape, &'static str> {
    let BoundaryMachineResult::Structural(output) = &boundary.result else {
        return Err("prepare must return the ready or rejected outcome");
    };
    let result = module
        .structural_type(output.structural_type)
        .ok_or("prepare result type is absent")?;
    let StructuralTypeShape::Sum { cases } = &result.shape else {
        return Err("prepare result has no ready and rejected cases");
    };
    let name = |id| module.identities.text(id);
    if name(result.declaration_identity) != Some("toolchain::ActivationPreparation")
        || cases.len() != 2
        || result.multiplicity != output.multiplicity
        || !output.qualifications.is_empty()
    {
        return Err("prepare has a foreign or incomplete result");
    }
    let (mut ready, mut rejected) = (None, None);
    for case in cases {
        match name(case.declaration_identity) {
            Some("toolchain::ActivationPreparation::Ready") if ready.is_none() => {
                ready = Some(case);
            }
            Some("toolchain::ActivationPreparation::Rejected") if rejected.is_none() => {
                rejected = Some(case);
            }
            Some(_) | None => {}
        }
    }
    let (Some(ready), Some(rejected)) = (ready, rejected) else {
        return Err("prepare result lacks a declared case");
    };
    let [owner] = ready.fields.as_slice() else {
        return Err("ready must hold one execution owner");
    };
    let StructuralFieldType::Structural(owner_type) = owner.field_type else {
        return Err("a ready owner must not be scalar");
    };
    let token = module
        .structural_type(owner_type)
        .ok_or("ready owner is absent")?;
    if owner.relevance.is_erased()
        || owner.storage.is_some()
        || name(owner.declaration_identity)
            != Some("toolchain::ActivationPreparation::Ready::owner")
        || name(token.declaration_identity) != Some("toolchain::ReadyActivation")
        || !token.owns_linear_claim
        || token.multiplicity != StructuralMultiplicity::Linear
        || !matches!(token.shape, StructuralTypeShape::BorrowingOpaque { lifetime_count } if lifetime_count.get() == 1)
    {
        return Err("ready must hold the core linear execution owner");
    }
    if !super::result_carries_owner(
        module,
        result,
        "ActivationPreparation",
        token,
        "ReadyActivation",
        0,
    )? {
        return Err("prepare returned an owner with different argument or storage types");
    }
    if rejected.fields.len() != 2 {
        return Err("rejection must return both inputs");
    }
    let (mut arguments, mut retained) = (None, None);
    for field in &rejected.fields {
        match name(field.declaration_identity) {
            Some("toolchain::ActivationPreparation::Rejected::arguments")
                if arguments.is_none() =>
            {
                arguments = Some(field);
            }
            Some("toolchain::ActivationPreparation::Rejected::retained") if retained.is_none() => {
                retained = Some(field);
            }
            Some(_) | None => {}
        }
    }
    let (Some(arguments), Some(retained)) = (arguments, retained) else {
        return Err("rejection must return the original arguments and retained loan");
    };
    if retained.relevance.is_erased() || retained.storage.is_some() || arguments.storage.is_some() {
        return Err("preparation changed the storage of a rejected input");
    }
    let [argument_kind, BoundaryParameterKind::Structural] = boundary.parameter_order.as_slice()
    else {
        return Err("prepare needs arguments and one retained loan");
    };
    let (backing, rest) = boundary
        .structural_parameters
        .split_last()
        .ok_or("retained loan is absent")?;
    let backing_type = module
        .structural_type(backing.structural_type)
        .ok_or("retained loan type is absent")?;
    if usize::try_from(backing.position).ok() != Some(rest.len()) {
        return Err("prepare lost its structural backing parameter");
    }
    let retained_carrier = retained_backing_carrier(module, backing, backing_type, retained)
        .ok_or("retained backing must return the original exclusive byte slice")?;
    let arguments_match = match (argument_kind, boundary.scalar_parameters.as_slice(), rest) {
        (BoundaryParameterKind::Scalar, [ty], []) => {
            arguments.field_type.canonical_leaf_shape()
                == Some(StructuralTypeShape::PrimitiveScalar(*ty))
        }
        (BoundaryParameterKind::Structural, [], [arg]) => {
            super::field_matches_carrier(module, arguments, arg.structural_type)
        }
        _ => false,
    };
    if !arguments_match {
        return Err("rejection changed an argument or the retained loan's carrier");
    }
    if !super::forwarded_qualifications(
        &output.projected_qualifications,
        rejected.id,
        &[
            (arguments.identity, rest.first()),
            (retained.identity, Some(backing)),
        ],
    ) {
        return Err("preparation asserted an unprovided result qualification");
    }
    Ok(PreparationShape {
        selected,
        result: result.id,
        ready: ready.id,
        owner: owner.id,
        owner_type,
        rejected: rejected.id,
        arguments: arguments.id,
        retained: retained.id,
        retained_carrier,
    })
}

/// Passing a mutable slice directly borrows its element storage. The result
/// holds that same borrow as a first-class mutable view of the same elements.
fn retained_backing_carrier(
    module: &TerminalModule,
    backing: &terminal_psi::StructuralParameterDeclaration,
    input: &terminal_psi::StructuralTypeDeclaration,
    field: &terminal_psi::StructuralFieldDeclaration,
) -> Option<StructuralTypeId> {
    use terminal_psi::{ByteSequenceCarrier, StructuralAccess};
    if field.relevance.is_erased() {
        return None;
    }
    let output = if field.inline_carrier.is_some() {
        crate::inline_carrier_declaration(module.types.structural_types.iter(), field)?
    } else if let StructuralFieldType::Structural(id) = field.field_type {
        module.structural_type(id)?
    } else {
        super::field_matches_carrier(module, field, input.id).then_some(input)?
    };
    let access = |ty: &terminal_psi::StructuralTypeDeclaration| {
        crate::descriptors::descriptor_results::descriptor_value_access(
            std::iter::once(ty),
            ty.id,
            ty.multiplicity,
        )
    };
    if access(output) != Some(StructuralAccess::MutableBorrow) {
        return None;
    }
    let declared_access = match (&input.shape, &output.shape) {
        (
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }),
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. }),
        ) => *access,
        (
            StructuralTypeShape::ElementView { element, access },
            StructuralTypeShape::ElementView { element: returned, .. },
        ) if element == returned && module.structural_type(*element).is_some_and(|ty| matches!(
            ty.shape, StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(i))
                if !i.is_address() && i.bits() == Some(8) && i.sign() == semantic_vocabulary::IntegerSign::Unsigned
        )) => *access,
        _ => return None,
    };
    match backing.access {
        StructuralAccess::Owned
            if input.id == output.id && access(input) == Some(StructuralAccess::MutableBorrow) =>
        {
            Some(output.id)
        }
        StructuralAccess::MutableBorrow
            if (input.id == output.id
                || (input.declaration_identity.is_absent()
                    && output.declaration_identity.is_absent()))
                && !declared_access
                    .is_some_and(|access| access != StructuralAccess::MutableBorrow) =>
        {
            Some(output.id)
        }
        _ => None,
    }
}
