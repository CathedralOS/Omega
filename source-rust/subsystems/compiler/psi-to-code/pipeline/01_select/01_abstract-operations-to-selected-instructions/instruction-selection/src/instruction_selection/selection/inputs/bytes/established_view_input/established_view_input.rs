// Resolves established byte-view and element-view descriptor inputs for
// instruction selection: whether a view place needs a materialized descriptor
// (`requires_descriptor`), its declared view type (`view_type`,
// `element_view_type`, `readable_byte_type`), call-site argument and loan
// admission (`accepts`, `accepts_at`, `accepts_view_loan`), and completed
// descriptor homes/results (`completed_descriptor`, `descriptor_home`,
// `descriptor_result`). Transitive borrow-access verification lives in the
// sibling `access` submodule.

// Scope boundary: this module validates view provenance, borrow authority, and
// producer-before-use ordering at call sites; it does not emit descriptor
// construction or subslice instructions.

use crate::instruction_selection::selection::place_declaration::{
    declares_block_parameter, declares_operation_result,
};
use crate::instruction_selection::selection::scalar_call_abi::input_site::{
    producer_before_use, use_cut,
};

use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarInstructionKind, LegalizedScalarTerminator,
};
use semantic_vocabulary::{OperationId, PlaceId, StructuralPlaceKind};
use target_vocabulary::{TargetStructuralArgument, TargetStructuralArgumentSource};
use terminal_psi::StructuralTypeShape;

#[path = "access/access.rs"]
pub(crate) mod access;
pub(crate) use access::view_access;

fn needs_address(argument: &LegalizedScalarArgument, place: PlaceId) -> bool {
    matches!(argument, LegalizedScalarArgument::Structural { semantic, target, .. }
        if semantic.place == place && (!semantic.path.is_empty() || target.shape == target.destination.shape))
}

pub(crate) fn requires_descriptor(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> bool {
    if !source.may_require_descriptor(place) {
        return false;
    }
    transferred(source, place)
        || source.blocks.iter().any(|block| matches!(&block.terminator,
            LegalizedScalarTerminator::InvokeNoNormal { call, .. } if call.arguments.iter().any(|argument| needs_address(argument, place))))
        || source.blocks.iter().any(|block| matches!(&block.terminator,
            LegalizedScalarTerminator::Return(returned) | LegalizedScalarTerminator::ReturnCleanup { returned, .. } if matches!(&returned.value,
                legalized_operations::LegalizedScalarReturnValue::SharedDescriptor { place: returned } if *returned == place)
                || matches!(&returned.value,
                legalized_operations::LegalizedScalarReturnValue::Structural { source: legalized_operations::LegalizedStructuralCaseSource::OperationResult { result, .. } } if result.place == place)))
        || source.instructions().any(|row| {
            if let Some(call) = row.call_ref() {
                return call.arguments.iter().any(|argument| needs_address(argument, place));
            }
            if let Some(call) = row.foreign_call() {
                return call
                    .structural_arguments
                    .iter()
                    .any(|argument| argument.place == place);
            }
            let Some(kind) = row.structural() else {
                return false;
            };
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset query over full 110+ variant LegalizedScalarInstructionKind catalog for view descriptor uses"
            )]
            match kind {
                LegalizedScalarInstructionKind::EstablishReference { source: argument, .. }
                | LegalizedScalarInstructionKind::UpgradeMutability { source: argument, .. }
                | LegalizedScalarInstructionKind::EstablishAccessReference { source: argument, .. } =>
                    argument.place == place
                        && crate::instruction_selection::selection::reference_input::establishment(source, row.structural(), row.result, row.operation).is_some_and(|address|
                            address.place == place && address.pointer_slots.is_empty()),
                LegalizedScalarInstructionKind::ByteSequenceLength { source, .. }
                | LegalizedScalarInstructionKind::ElementViewLength { source, .. }
                | LegalizedScalarInstructionKind::ByteSequenceSubslice { source, .. }
                | LegalizedScalarInstructionKind::ElementViewSubslice { source, .. }
                | LegalizedScalarInstructionKind::StructuralScalarFieldRead { source, .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldLength { source, .. }
                | LegalizedScalarInstructionKind::StructuralByteSequenceFieldRead { source, .. } =>
                    source.place == place && !source.path.is_empty(),
                LegalizedScalarInstructionKind::ActivateTaskRegister { gdt, task_state, scratch, .. } =>
                    [gdt, task_state, scratch].into_iter().any(|argument| argument.place == place && !argument.path.is_empty()),
                LegalizedScalarInstructionKind::ReloadSegmentDescriptors { gdt, scratch, .. } =>
                    [gdt, scratch].into_iter().any(|argument| argument.place == place && !argument.path.is_empty()),
                LegalizedScalarInstructionKind::ObserveStorageLocation { source, path, .. }
                | LegalizedScalarInstructionKind::GlobalDescriptorTable { source, path, .. }
                | LegalizedScalarInstructionKind::FxState { source, path, .. }
                | LegalizedScalarInstructionKind::PrimitiveScalarRead { source, path, .. } =>
                    *source == place && !path.is_empty(),
                LegalizedScalarInstructionKind::EstablishRecord { fields, .. }
                | LegalizedScalarInstructionKind::EstablishCase { fields, .. } => fields.iter().any(|field|
                    matches!(&field.value, terminal_psi::RecordFieldValue::Structural(argument)
                        if argument.place == place)),
                LegalizedScalarInstructionKind::EstablishStructuralArray { elements, .. } =>
                    elements.iter().any(|argument| argument.place == place),
                LegalizedScalarInstructionKind::StructuralByteViewFieldStore { source, .. }
                | LegalizedScalarInstructionKind::StructuralLeafCopy { source, .. } => *source == place,
                LegalizedScalarInstructionKind::PackedIntegerUnary { source, .. }
                | LegalizedScalarInstructionKind::PackedFloatUnary { source, .. } => {
                    source.place == place
                }
                LegalizedScalarInstructionKind::PackedIntegerBinary { left, right, .. }
                | LegalizedScalarInstructionKind::PackedFloatBinary { left, right, .. } => {
                    left.place == place || right.place == place
                }
                LegalizedScalarInstructionKind::PackedIntegerTernary { a: first_operand, b: second_operand, c: third_operand, .. }
                | LegalizedScalarInstructionKind::PackedFloatTernary { a: first_operand, b: second_operand, c: third_operand, .. } => {
                    first_operand.place == place || second_operand.place == place || third_operand.place == place
                }
                LegalizedScalarInstructionKind::StoreStructuralField { value, .. } => *value == place,
                _ => false,
            }
        })
}

pub(crate) fn transferred(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> bool {
    source
        .blocks
        .iter()
        .any(|block| transferred_places(&block.terminator).any(|used| used == place))
}

pub(in super::super) fn transferred_places(
    terminator: &legalized_operations::LegalizedScalarTerminator,
) -> impl Iterator<Item = PlaceId> + '_ {
    let successors = match terminator {
        legalized_operations::LegalizedScalarTerminator::EliminateEmpty { .. }
        | legalized_operations::LegalizedScalarTerminator::Crash { .. }
        | legalized_operations::LegalizedScalarTerminator::PrivilegeExit { .. }
        | legalized_operations::LegalizedScalarTerminator::InvokeNoNormal { .. }
        | legalized_operations::LegalizedScalarTerminator::ExternalCompletion { .. }
        | legalized_operations::LegalizedScalarTerminator::Return(_)
        | legalized_operations::LegalizedScalarTerminator::ReturnCleanup { .. }
        | legalized_operations::LegalizedScalarTerminator::StructuralCase { .. } => [None, None],
        legalized_operations::LegalizedScalarTerminator::Jump { successor, .. } => {
            [Some(successor), None]
        }
        legalized_operations::LegalizedScalarTerminator::Conditional {
            when_true,
            when_false,
            ..
        } => [Some(when_true), Some(when_false)],
    };
    successors.into_iter().flatten().flat_map(|successor| {
        successor
            .structural_bindings
            .iter()
            .map(|binding| binding.semantic.argument.place)
    })
}

pub(crate) fn view_type(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    declared_view_type(source, place).filter(|identity| {
        source.structural.as_ref().is_some_and(|_signature| {
            source
                .geometry()
                .declaration(*identity)
                .is_ok_and(|declaration| declaration.shape.is_borrowed_byte_carrier())
        })
    })
}

pub(crate) fn element_view_type(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    declared_view_type(source, place).filter(|identity| {
        source.structural.as_ref().is_some_and(|_signature| {
            source
                .geometry()
                .declaration(*identity)
                .is_ok_and(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
                })
        })
    })
}

fn declared_view_type(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    let _signature = source.structural.as_ref()?;
    if let Some((_, parameter)) = source.structural_parameters_for_place(place).next() {
        terminal_semantics::descriptor_parameter_access(parameter, source.declarations())?;
        return Some(parameter.structural_type);
    }
    if let Some(result) = source
        .structural_result_instructions(place)
        .next()
        .and_then(|row| row.structural_result())
    {
        return Some(result.structural_type);
    }
    source
        .structural_place_declarations(place)
        .find_map(|declaration| match declaration.kind {
            StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } => Some(structural_type),
            StructuralPlaceKind::Parameter { .. }
            | StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::OperationResult { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => None,
        })
}

pub(crate) fn accepts(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: OperationId,
    target: &TargetStructuralArgument,
) -> Option<()> {
    accepts_at(
        source,
        semantic_vocabulary::InvocationSite::Operation(call),
        target,
    )
}

pub(crate) fn accepts_at(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: semantic_vocabulary::InvocationSite,
    target: &TargetStructuralArgument,
) -> Option<()> {
    use_cut(source, call)?;
    if let TargetStructuralArgumentSource::BlockParameter { block, place } = target.source {
        let owner = source.block(block)?;
        let parameter = owner.structural_parameter(place)?;
        let signature = source.structural.as_ref()?;
        let access =
            terminal_semantics::descriptor_parameter_access(parameter, source.declarations())?;
        return (place == target.place
            && parameter.structural_type == target.root_structural_type
            && matches!(
                access,
                terminal_psi::StructuralAccess::SharedBorrow
                    | terminal_psi::StructuralAccess::MutableBorrow
            )
            && (target.access == access
                || target.access == terminal_psi::StructuralAccess::SharedBorrow
                    && access == terminal_psi::StructuralAccess::MutableBorrow)
            && terminal_semantics::view_descriptor_projected_qualifications(
                source.declarations(),
                parameter.structural_type,
                &parameter.projected_qualifications,
            )
            && declares_block_parameter(signature, place, block, parameter.position))
        .then_some(());
    }
    let (psi_operation, element_view_source) = match &target.source {
        TargetStructuralArgumentSource::EstablishedByteView { psi_operation } => {
            (*psi_operation, false)
        }
        TargetStructuralArgumentSource::EstablishedElementView { psi_operation } => {
            (*psi_operation, true)
        }
        TargetStructuralArgumentSource::StructuralHome { .. }
        | TargetStructuralArgumentSource::EstablishedPrimitiveLocal { .. }
        | TargetStructuralArgumentSource::Placement(_)
        | TargetStructuralArgumentSource::BlockParameter { .. } => return None,
    };
    // A mutable borrow may narrow to a shared borrow at the call site, but a
    // shared borrow can never widen to mutable.
    {
        let actual = view_access(source, target.place)?;
        if target.access != actual
            && !(target.access == terminal_psi::StructuralAccess::SharedBorrow
                && actual == terminal_psi::StructuralAccess::MutableBorrow)
        {
            return None;
        }
    }
    let signature = source.structural.as_ref()?;
    let producer = producer_before_use(source, psi_operation, call)?;
    if producer.2.result.is_some() {
        return None;
    }
    if let Some(result) = producer.2.structural_result()
        && !terminal_semantics::borrowed_referent_matches(
            source.declarations(),
            result.structural_type,
            target.structural_type,
        )
    {
        return None;
    }
    let kind = producer.2.structural()?;
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    match kind {
        LegalizedScalarInstructionKind::EstablishByteSequenceLiteral {
            destination,
            structural_type,
            ..
        } => {
            if destination.id != target.place
                || element_view_source
                || !signature.structural_places.contains(destination)
                || !signature.structural_types.contains(structural_type)
                || structural_type.id != target.root_structural_type
                || terminal_semantics::borrowed_referent_presentation(
                    source.declarations(),
                    structural_type.id,
                    target.structural_type,
                ) != Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
                || !structural_type.shape.is_borrowed_byte_view()
                || !matches!(destination.kind, StructuralPlaceKind::ByteSequenceLiteral { structural_type: identity, .. } if identity == structural_type.id)
            {
                return None;
            }
        }
        LegalizedScalarInstructionKind::ByteSequenceSubslice { result, .. } => {
            if result.place != target.place
                || !result.qualifications.is_empty()
                || !terminal_semantics::view_descriptor_projected_qualifications(source.declarations(), result.structural_type, &result.projected_qualifications)
                || !result.claims.is_empty()
                || element_view_source
                || !declares_operation_result(
                    signature,
                    result.place,
                    psi_operation,
                    result.structural_type,
                )
                || !source.geometry().declaration(result.structural_type).is_ok_and(|declaration| {
                    declaration.shape.is_borrowed_byte_view()
                })
            {
                return None;
            }
        }
        LegalizedScalarInstructionKind::ElementViewSubslice { result, .. } => {
            if result.place != target.place
                || !result.qualifications.is_empty()
                || !terminal_semantics::view_descriptor_projected_qualifications(source.declarations(), result.structural_type, &result.projected_qualifications)
                || !result.claims.is_empty()
                || !element_view_source
                || !declares_operation_result(
                    signature,
                    result.place,
                    psi_operation,
                    result.structural_type,
                )
                || !source.geometry().declaration(result.structural_type).is_ok_and(|declaration| {
                    matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
                })
            {
                return None;
            }
        }
        LegalizedScalarInstructionKind::EstablishElementView {
            result,
            destination,
            element,
            ..
        } => {
            if result.place != target.place
                || *destination != target.place
                || !result.qualifications.is_empty()
                || !terminal_semantics::view_descriptor_projected_qualifications(source.declarations(), result.structural_type, &result.projected_qualifications)
                || !result.claims.is_empty()
                || !declares_operation_result(
                    signature,
                    result.place,
                    psi_operation,
                    result.structural_type,
                )
                || !source.geometry().declaration(result.structural_type).is_ok_and(|declaration| {
                    if element_view_source {
                            matches!(declaration.shape, StructuralTypeShape::ElementView { element: declared, .. } if declared == *element)
                        } else {
                            declaration.shape.is_borrowed_byte_carrier()
                        }
                })
            {
                return None;
            }
        }
        _ => return None,
    }
    Some(())
}

pub(crate) fn accepts_view_loan(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: semantic_vocabulary::InvocationSite,
    target: &TargetStructuralArgument,
) -> Option<()> {
    let TargetStructuralArgumentSource::EstablishedElementView { psi_operation } = target.source
    else {
        return None;
    };
    let access = view_access(source, target.place)?;
    if target.access != access
        && !(access == terminal_psi::StructuralAccess::MutableBorrow
            && matches!(
                target.access,
                terminal_psi::StructuralAccess::SharedBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ))
    {
        return None;
    }
    let signature = source.structural.as_ref()?;
    let producer = producer_before_use(source, psi_operation, call)?;
    if producer.2.result.is_some() {
        return None;
    }
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
    )]
    let (result, destination) = match producer.2.structural()? {
        LegalizedScalarInstructionKind::EstablishElementView {
            result,
            destination,
            ..
        } => (result, Some(*destination)),
        LegalizedScalarInstructionKind::ElementViewSubslice { result, .. } => (result, None),
        _ => return None,
    };
    (destination.is_none_or(|destination| destination == target.place)
        && result.place == target.place
        && result.structural_type == target.root_structural_type
        && matches!(
            result.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
        && result.qualifications.is_empty()
        && terminal_semantics::view_descriptor_projected_qualifications(
            source.declarations(),
            result.structural_type,
            &result.projected_qualifications,
        )
        && result.claims.is_empty()
        && declares_operation_result(
            signature,
            result.place,
            psi_operation,
            result.structural_type,
        )
        && source
            .geometry()
            .declaration(result.structural_type)
            .is_ok_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
            }))
    .then_some(())
}

pub(crate) fn readable_byte_type(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    place: PlaceId,
) -> Option<semantic_vocabulary::StructuralTypeId> {
    view_type(source, place).or_else(|| {
        crate::instruction_selection::selection::byte_concatenation_input::owner_layout_type(
            source, place,
        )
    })
}

pub(crate) fn completed_descriptor<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<(OperationId, &'input terminal_psi::StructuralOperationResult)> {
    let (operation, result) =
        crate::instruction_selection::selection::aggregate_result_input::operation_result(
            source, place,
        )?;
    let _signature = source.structural.as_ref()?;
    (matches!(
        result.multiplicity,
        terminal_psi::nonlinear_multiplicity_pair_pattern!()
    ) && terminal_semantics::view_descriptor_projected_qualifications(
        source.declarations(),
        result.structural_type,
        &result.projected_qualifications,
    ) && result.qualification_establishments.is_empty()
        && result.claims.is_empty()
        && source
            .geometry()
            .declaration(result.structural_type)
            .is_ok_and(|declaration| declaration.shape.is_view_descriptor()))
    .then_some((operation, result))
}

pub(crate) fn descriptor_home<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<(OperationId, &'input terminal_psi::StructuralOperationResult)> {
    let (operation, result) = completed_descriptor(source, place)?;
    let row = source.instructions_by_operation(operation).next()?;
    row.structural()
        .is_some_and(|kind| {
            matches!(
                kind,
                LegalizedScalarInstructionKind::EstablishStructuralLocal {
                    result: established,
                    ..
                } | LegalizedScalarInstructionKind::CoreResidentProject {
                    result: established,
                    ..
                } | LegalizedScalarInstructionKind::BorrowAt {
                    result: established,
                    element_count: Some(_),
                    ..
                } if established == result
            )
        })
        .then_some((operation, result))
}

pub(crate) fn descriptor_result<'input>(
    source: &'input crate::instruction_selection::native_geometry::NativeFunction<'input>,
    place: PlaceId,
) -> Option<(OperationId, &'input terminal_psi::StructuralOperationResult)> {
    let (operation, result) = completed_descriptor(source, place)?;
    let row = source.instructions_by_operation(operation).next()?;
    let call = row.call_ref()?;
    if call.descriptor_origins.is_empty()
        || call.structural_result.as_ref() != Some(result)
        || crate::instruction_selection::selection::aggregate_result_input::call_result(
            source, call,
        )
        .map(|(result, _)| result)
            != Some(result)
    {
        return None;
    }
    Some((operation, result))
}
