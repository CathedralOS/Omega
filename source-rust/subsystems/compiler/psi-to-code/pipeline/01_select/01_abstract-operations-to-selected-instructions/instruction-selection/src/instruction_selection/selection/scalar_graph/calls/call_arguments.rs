// Shared ABI argument marshaling, call constraint validation, and call-contract emission.

use super::super::{
    Builder, RegisterConstraintKey, SelectedInstructionProvenance, VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::row;
use crate::instruction_selection::selection::construction::scalar_graph::structural;
use crate::instruction_selection::structural_inputs::structural_reference_input::{
    projected_scalar_codec_at, scalar_storage_type, stack_pointer_offset,
};
use legalized_operations::{
    LegalizedScalarArgument, LegalizedScalarCall, LegalizedScalarInstruction,
};
use selected_instructions::{SelectedCallContract, SelectedInstructionId, SelectedInstructionKind};
use terminal_psi::StructuralAccess;

pub(crate) trait InvocationArgumentSource {
    fn invocation_site(&self) -> semantic_vocabulary::InvocationSite;
    fn invocation_call_plan(&self) -> Option<&calling_conventions::CallPlan>;
    fn invocation_ownership(&self) -> &[operation_evidence::provenance::OwnershipEvent];
    fn invocation_work(&self) -> &[operation_evidence::provenance::WorkSettlement];
    fn invocation_argument_place(&self, position: usize) -> Option<semantic_vocabulary::PlaceId>;
}

impl InvocationArgumentSource for LegalizedScalarInstruction {
    fn invocation_site(&self) -> semantic_vocabulary::InvocationSite {
        self.operation.into()
    }
    fn invocation_call_plan(&self) -> Option<&calling_conventions::CallPlan> {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        match &self.kind {
            legalized_operations::LegalizedScalarInstructionKind::Call(call) => {
                Some(&call.call_plan)
            }
            legalized_operations::LegalizedScalarInstructionKind::NormalizedForeignCall(call) => {
                Some(&call.binding.boundary_entry_plan.call)
            }
            _ => None,
        }
    }
    fn invocation_ownership(&self) -> &[operation_evidence::provenance::OwnershipEvent] {
        &self.ownership
    }
    fn invocation_work(&self) -> &[operation_evidence::provenance::WorkSettlement] {
        &self.work
    }
    fn invocation_argument_place(&self, position: usize) -> Option<semantic_vocabulary::PlaceId> {
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 110+ variant LegalizedScalarInstructionKind catalog"
        )]
        match &self.kind {
            legalized_operations::LegalizedScalarInstructionKind::Call(call) => {
                match call.arguments.get(position)? {
                    legalized_operations::LegalizedScalarArgument::Structural {
                        semantic, ..
                    } => Some(semantic.place),
                    _ => None,
                }
            }
            legalized_operations::LegalizedScalarInstructionKind::NormalizedForeignCall(call) => {
                let mut arguments = crate::instruction_selection::selection::scalar_call_abi::normalized_foreign::structural_parameter_positions(call)
                    .zip(call.structural_arguments.iter()).filter(|(ordinal,_)| *ordinal == position);
                let (_, argument) = arguments.next()?;
                arguments.next().is_none().then_some(argument.place)
            }
            _ => None,
        }
    }
}

pub(crate) struct TerminalInvocation<'a> {
    pub site: semantic_vocabulary::InvocationSite,
    pub call: &'a LegalizedScalarCall,
    pub ownership: &'a [operation_evidence::provenance::OwnershipEvent],
    pub work: &'a [operation_evidence::provenance::WorkSettlement],
}

impl InvocationArgumentSource for TerminalInvocation<'_> {
    fn invocation_site(&self) -> semantic_vocabulary::InvocationSite {
        self.site
    }
    fn invocation_call_plan(&self) -> Option<&calling_conventions::CallPlan> {
        Some(&self.call.call_plan)
    }
    fn invocation_ownership(&self) -> &[operation_evidence::provenance::OwnershipEvent] {
        self.ownership
    }
    fn invocation_work(&self) -> &[operation_evidence::provenance::WorkSettlement] {
        self.work
    }
    fn invocation_argument_place(&self, position: usize) -> Option<semantic_vocabulary::PlaceId> {
        match self.call.arguments.get(position)? {
            legalized_operations::LegalizedScalarArgument::Structural { semantic, .. } => {
                Some(semantic.place)
            }
            _ => None,
        }
    }
}

pub(crate) fn invocation_provenance(
    source: &impl InvocationArgumentSource,
) -> SelectedInstructionProvenance {
    match source.invocation_site() {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![operation],
                    ..Default::default()
                },
            )
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
        | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => {
            SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    edges: vec![edge],
                    ..Default::default()
                },
            )
        }
    }
}

pub(crate) fn invocation_memory_origin(
    source: &impl InvocationArgumentSource,
) -> selected_instructions::SelectedMemoryAccessOrigin {
    match source.invocation_site() {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            selected_instructions::SelectedMemoryAccessOrigin::Operation(operation)
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge)
        | semantic_vocabulary::InvocationSite::Cleanup { edge, .. } => {
            selected_instructions::SelectedMemoryAccessOrigin::Edge(edge)
        }
    }
}

pub(crate) fn argument_slot(
    source: &impl InvocationArgumentSource,
    argument_index: u32,
) -> Result<selected_instructions::LocalStorageSlotId, SelectedInstructionError> {
    Ok(match source.invocation_site() {
        semantic_vocabulary::InvocationSite::Operation(operation) => {
            selected_instructions::LocalStorageSlotId::StructuralCallArgument {
                operation,
                argument_index,
            }
        }
        semantic_vocabulary::InvocationSite::ExternalCompletion(edge)
        | semantic_vocabulary::InvocationSite::InvokeNoNormal(edge) => {
            selected_instructions::LocalStorageSlotId::InvocationArgument {
                edge,
                argument_index,
            }
        }
        semantic_vocabulary::InvocationSite::Cleanup { .. } => {
            // Owned cleanup uses exact per-action outgoing slots. This
            // borrowed descriptor scratch lane has no action owner.
            return Err(SelectedInstructionError::custody());
        }
    })
}

pub(crate) fn marshal(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &impl InvocationArgumentSource,
    call: &LegalizedScalarCall,
    builder: &mut Builder<'_>,
    invalid: impl Fn() -> SelectedInstructionError,
) -> Result<Vec<VirtualRegisterId>, SelectedInstructionError> {
    call.validate_source(operation.invocation_ownership())
        .map_err(|_| invalid())?;
    marshal_validated(source, operation, call, builder, invalid)
}

pub(crate) fn marshal_validated(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &impl InvocationArgumentSource,
    call: &LegalizedScalarCall,
    builder: &mut Builder<'_>,
    invalid: impl Fn() -> SelectedInstructionError,
) -> Result<Vec<VirtualRegisterId>, SelectedInstructionError> {
    if call.arguments.is_empty() {
        return Ok(Vec::new());
    }
    let use_vector128_bank =
        crate::instruction_selection::selection::scalar_call_abi::call_uses_vector128_arg_bank(
            call,
        );
    let mut operands = Vec::with_capacity(call.arguments.len() + 2);
    for (argument_index, argument) in call.arguments.iter().enumerate() {
        let (value, placement) = match argument {
            LegalizedScalarArgument::Structural {
                semantic,
                target,
                indices,
            } => {
                structural_argument(
                    source,
                    operation,
                    StructuralCallArgument {
                        argument_index,
                        semantic,
                        target,
                        indices,
                    },
                    builder,
                    |register| operands.push((argument_index, register)),
                )?;
                continue;
            }
            LegalizedScalarArgument::Scalar {
                source: value,
                placement,
            } => (value.value, placement),
        };
        if builder.resolve_wide(value).is_some() {
            operands.extend(
                super::super::wide_integer::abi::marshal_call_argument(
                    operation.invocation_site(),
                    argument_index,
                    value,
                    placement,
                    builder,
                )?
                .into_iter()
                .map(|register| (argument_index, register)),
            );
            continue;
        }
        if let Some(output) = scalar_argument_for_call(
            operation.invocation_site(),
            argument_index,
            value,
            placement,
            use_vector128_bank,
            builder,
        )? {
            operands.push((argument_index, output));
        }
    }
    register_ordered_operands(call, &operands, invalid)
}

pub(crate) fn register_ordered_operands(
    call: &LegalizedScalarCall,
    operands: &[(usize, VirtualRegisterId)],
    invalid: impl Fn() -> SelectedInstructionError,
) -> Result<Vec<VirtualRegisterId>, SelectedInstructionError> {
    if operands.is_empty() {
        return Ok(Vec::new());
    }
    let order =
        crate::instruction_selection::selection::scalar_call_abi::register_argument_order(call);
    let identity_order = order
        .iter()
        .enumerate()
        .all(|(position, &argument_index)| argument_index == position);
    if identity_order
        && operands.windows(2).all(|pair| pair[0].0 <= pair[1].0)
        && operands
            .last()
            .is_none_or(|&(argument_index, _)| argument_index < order.len())
    {
        return Ok(operands.iter().map(|&(_, register)| register).collect());
    }
    if operands
        .iter()
        .any(|(argument, _)| !order.contains(argument))
    {
        return Err(invalid());
    }
    let mut ordered = Vec::with_capacity(operands.len());
    for index in &order {
        for &(argument, register) in operands {
            if argument == *index {
                ordered.push(register);
            }
        }
    }
    Ok(ordered)
}

pub(crate) fn scalar_argument(
    invocation_site: semantic_vocabulary::InvocationSite,
    argument_index: usize,
    value: semantic_vocabulary::ValueId,
    placement: &calling_conventions::ValuePlacement,
    builder: &mut Builder<'_>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    scalar_argument_for_call(
        invocation_site,
        argument_index,
        value,
        placement,
        false,
        builder,
    )
}

fn scalar_argument_for_call(
    invocation_site: semantic_vocabulary::InvocationSite,
    argument_index: usize,
    value: semantic_vocabulary::ValueId,
    placement: &calling_conventions::ValuePlacement,
    use_vector128_bank: bool,
    builder: &mut Builder<'_>,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let invalid = SelectedInstructionError::custody;
    let bridge_float_to_vec128 = use_vector128_bank
        && builder.environment.target().architecture == target::Architecture::Aarch64
        && super::super::ieee_float_arithmetic::is_register_float_placement(placement);
    if bridge_float_to_vec128 {
        let copy_128_key = builder
            .constraints
            .packed_copy_128_reg
            .ok_or_else(invalid)?;
        let f64_to_vec_key = builder
            .constraints
            .float64_to_vector128
            .ok_or_else(invalid)?;
        let vec128_class = row(builder.catalog, copy_128_key)?
            .operands
            .get(1)
            .ok_or_else(invalid)?
            .class;
        if let Some((vec_input, site, scalar_type)) =
            builder.live_float_registers.lookup_with_site(value)
        {
            if calling_conventions::ValueShape::for_internal_scalar(scalar_type)
                != Some(placement.shape)
            {
                return Err(invalid());
            }
            let output = builder.register(value, site, scalar_type)?;
            builder.registers[output.0 as usize].class = vec128_class;
            let prov = builder.value_provenance(value);
            builder.emit(
                SelectedInstructionKind::PackedCopy128Reg,
                copy_128_key,
                &[vec_input, output],
                prov,
            )?;
            return Ok(Some(output));
        }
        if let Some((_, f64_input, site, scalar_type)) = builder.resolve_float64(value) {
            if calling_conventions::ValueShape::for_internal_scalar(scalar_type)
                != Some(placement.shape)
            {
                return Err(invalid());
            }
            let output = builder.register(value, site, scalar_type)?;
            builder.registers[output.0 as usize].class = vec128_class;
            let prov = builder.value_provenance(value);
            builder.emit(
                SelectedInstructionKind::Float64ToVector128,
                f64_to_vec_key,
                &[f64_input, output],
                prov,
            )?;
            return Ok(Some(output));
        }
        let (_, input, site, scalar_type) = builder.resolve(value).ok_or_else(invalid)?;
        if calling_conventions::ValueShape::for_internal_scalar(scalar_type)
            != Some(placement.shape)
        {
            return Err(invalid());
        }
        let (kind, key) =
            crate::instruction_selection::selection::scalar_call_abi::outgoing_float_transfer(
                scalar_type.as_checking(),
                builder.constraints,
            )
            .ok_or_else(invalid)?;
        let f64_reg = builder.register(value, site, scalar_type)?;
        builder.registers[f64_reg.0 as usize].class = row(builder.catalog, key)?
            .operands
            .get(1)
            .ok_or_else(invalid)?
            .class;
        let prov = builder.value_provenance(value);
        builder.emit(kind, key, &[input, f64_reg], prov.clone())?;
        let output = builder.register(value, site, scalar_type)?;
        builder.registers[output.0 as usize].class = vec128_class;
        builder.emit(
            SelectedInstructionKind::Float64ToVector128,
            f64_to_vec_key,
            &[f64_reg, output],
            prov,
        )?;
        return Ok(Some(output));
    }
    if let Some(reg_keys) = builder.scalar_float_plan.keys
        && super::super::ieee_float_arithmetic::is_register_float_placement(placement)
        && let Some((vec_input, site, scalar_type)) =
            builder.live_float_registers.lookup_with_site(value)
    {
        if calling_conventions::ValueShape::for_internal_scalar(scalar_type)
            != Some(placement.shape)
        {
            return Err(invalid());
        }
        let output = builder.register(value, site, scalar_type)?;
        builder.registers[output.0 as usize].class = reg_keys.float64_class;
        let (bridge_kind, bridge_key) = reg_keys.arith_bridge_to_float64();
        let prov = builder.value_provenance(value);
        builder.emit(bridge_kind, bridge_key, &[vec_input, output], prov)?;
        return Ok(Some(output));
    }
    if let Some(reg_keys) = builder.scalar_float_plan.keys
        && let Some(copy_key) = reg_keys.copy_float64_key
        && super::super::ieee_float_arithmetic::is_register_float_placement(placement)
        && let Some((_, f64_input, site, scalar_type)) = builder.resolve_float64(value)
    {
        if calling_conventions::ValueShape::for_internal_scalar(scalar_type)
            != Some(placement.shape)
        {
            return Err(invalid());
        }
        let output = builder.register(value, site, scalar_type)?;
        builder.registers[output.0 as usize].class = reg_keys.float64_class;
        let prov = builder.value_provenance(value);
        builder.emit(
            SelectedInstructionKind::CopyFloat64,
            copy_key,
            &[f64_input, output],
            prov,
        )?;
        return Ok(Some(output));
    }
    let (_, input, site, scalar_type) = builder.resolve(value).ok_or_else(invalid)?;
    if calling_conventions::ValueShape::for_internal_scalar(scalar_type) != Some(placement.shape) {
        return Err(invalid());
    }
    if super::super::scalar_stack::invocation_argument(
        builder,
        invocation_site,
        argument_index,
        value,
        placement,
    )? {
        return Ok(None);
    }
    let output = if let Some((kind, key)) =
        crate::instruction_selection::selection::scalar_call_abi::outgoing_float_transfer(
            scalar_type.as_checking(),
            builder.constraints,
        ) {
        let output = builder.register(value, site, scalar_type)?;
        builder.registers[output.0 as usize].class = row(builder.catalog, key)?
            .operands
            .get(1)
            .ok_or_else(invalid)?
            .class;
        let prov = builder.value_provenance(value);
        builder.emit(kind, key, &[input, output], prov)?;
        output
    } else {
        builder.copy(input, value, site, scalar_type)?
    };
    Ok(Some(output))
}

#[derive(Clone, Copy)]
pub(crate) struct StructuralCallArgument<'a> {
    pub(crate) argument_index: usize,
    pub(crate) semantic: &'a terminal_psi::StructuralArgument,
    pub(crate) target: &'a target_vocabulary::TargetStructuralArgument,
    pub(crate) indices: &'a [legalized_operations::LegalizedRuntimeIndexOperand],
}

pub(crate) fn structural_argument(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &impl InvocationArgumentSource,
    argument: StructuralCallArgument<'_>,
    builder: &mut Builder<'_>,
    mut emit: impl FnMut(VirtualRegisterId),
) -> Result<(), SelectedInstructionError> {
    let StructuralCallArgument {
        argument_index,
        semantic,
        target,
        indices,
    } = argument;
    if semantic.place != target.place
        || *semantic.path != *target.path
        || semantic.access != target.access
    {
        return Err(SelectedInstructionError::custody());
    }
    if (semantic.access == StructuralAccess::Owned)
        != (target.derivation == target_vocabulary::StructuralArgumentDerivation::Owned)
    {
        return Err(SelectedInstructionError::custody());
    }
    if semantic.access == StructuralAccess::Owned {
        for register in super::super::aggregate_argument::argument(
            source,
            operation,
            argument_index,
            semantic,
            target,
            indices,
            builder,
        )? {
            emit(register);
        }
        return Ok(());
    }
    if target.destination.shape.class != calling_conventions::ValueClass::BorrowedReference
        && source.structural.as_ref().is_some_and(|signature| {
            signature
                .structural_type(target.structural_type)
                .is_some_and(|declaration| {
                    declaration.shape.is_borrowed_byte_carrier()
                        || calling_conventions::terminal_layout::direct_slice_parameter(
                            &declaration.shape,
                            semantic.access,
                            target.shape,
                        )
                })
        })
    {
        if !matches!(target.shape.byte_size, 8 | 16)
            || target.shape.alignment != 8
            || target.destination.shape.byte_size != target.shape.byte_size
            || target.destination.shape.alignment != 8
        {
            return Err(SelectedInstructionError::custody());
        }
        let pointer = referent_pointer(
            builder,
            source,
            operation,
            argument_index,
            semantic,
            target,
            indices,
        )?;
        let block = crate::instruction_selection::selection::scalar_call_abi::input_site::use_cut(
            source,
            operation.invocation_site(),
        )
        .ok_or_else(SelectedInstructionError::custody)?
        .0;
        let (address, words) = match pointer {
            structural::PresentedDescriptor::Address(address) => (Some(address), None),
            structural::PresentedDescriptor::Words(words) => (None, Some(words)),
        };
        for register in super::super::aggregate_argument::transport(
            operation,
            argument_index,
            target,
            &[],
            address,
            target.source_byte_offset,
            words,
            block,
            builder,
        )? {
            emit(register);
        }
        return Ok(());
    }
    if let Some(register) = argument_pointer(
        builder,
        source,
        operation,
        argument_index,
        semantic,
        target,
        indices,
    )? {
        emit(register);
    }
    Ok(())
}

fn argument_pointer(
    builder: &mut Builder<'_>,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &impl InvocationArgumentSource,
    argument_index: usize,
    semantic: &terminal_psi::StructuralArgument,
    target: &target_vocabulary::TargetStructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let pointer = referent_pointer(
        builder,
        source,
        operation,
        argument_index,
        semantic,
        target,
        indices,
    )?;
    let pointer = match pointer {
        structural::PresentedDescriptor::Address(address) => address,
        structural::PresentedDescriptor::Words([data, length]) => structural::stage_descriptor(
            builder,
            operation,
            argument_slot(
                operation,
                argument_index
                    .try_into()
                    .map_err(|_| SelectedInstructionError::custody())?,
            )?,
            data,
            length,
        )?,
    };
    place_pointer_argument(
        builder,
        operation,
        argument_index,
        semantic.place,
        target,
        pointer,
    )
}

fn referent_pointer(
    builder: &mut Builder<'_>,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    operation: &impl InvocationArgumentSource,
    argument_index: usize,
    semantic: &terminal_psi::StructuralArgument,
    target: &target_vocabulary::TargetStructuralArgument,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
) -> Result<structural::PresentedDescriptor, SelectedInstructionError> {
    use crate::instruction_selection::selection::reference_input::BorrowedReferenceAddress;
    use target_vocabulary::StructuralArgumentDerivation as Derivation;
    let reference = match &target.derivation {
        Derivation::Owned => return Err(SelectedInstructionError::custody()),
        Derivation::IndirectLoan(slots) => Some(
            BorrowedReferenceAddress::new(target, slots, indices)
                .ok_or_else(SelectedInstructionError::custody)?,
        ),
        Derivation::WholeBorrow
        | Derivation::PrimitiveLocal
        | Derivation::InlineLoan
        | Derivation::FixedByteView
        | Derivation::FixedElementView
        | Derivation::ByteOwnerView => None,
    };
    let thin_scalar = if target.shape.class == calling_conventions::ValueClass::BorrowedReference {
        if reference
            .as_ref()
            .is_some_and(|address| address.scalar_descriptor)
        {
            source
                .structural
                .as_ref()
                .ok_or_else(|| SelectedInstructionError::custody())?;
            let declarations = source.geometry();
            scalar_storage_type(target.structural_type, declarations)
        } else if target.derivation == Derivation::WholeBorrow {
            crate::instruction_selection::selection::reference_input::borrowed_scalar_source(
                source,
                semantic.place,
            )
        } else {
            None
        }
    } else {
        None
    };
    if let Some(scalar) = thin_scalar {
        crate::instruction_selection::selection::reference_input::validate_scalar_foreign_export(
            source,
            builder.backings,
            semantic,
            scalar,
            target.shape.byte_size,
        )?;
    }
    if target.derivation == Derivation::WholeBorrow && target.shape != target.destination.shape {
        if let Some(words) = builder.transport.slice_words(semantic.place) {
            return Ok(structural::PresentedDescriptor::Words(words));
        }
        if (builder.transport.view(semantic.place).is_some()
            || builder.transport.element_view(semantic.place).is_some())
            && let Some(words) = structural::descriptor_operands::completed_view_words(
                source, builder, operation, semantic, indices,
            )?
        {
            return Ok(structural::PresentedDescriptor::Words(words));
        }
    }
    let pointer_place = semantic.place;
    let pointer = if let Some(address) = &reference {
        structural::reference::borrowed_argument(
            source,
            builder,
            operation,
            semantic.place,
            address,
        )?
    } else if target.derivation == Derivation::FixedByteView
        && crate::instruction_selection::selection::established_view_input::view_type(
            source,
            pointer_place,
        )
        .is_some()
    {
        structural::view_element_pointer(
            source,
            builder,
            operation,
            pointer_place,
            target.source_byte_offset,
        )?
    } else {
        structural::place_pointer(builder, operation, pointer_place, target.source_byte_offset)?
    };
    let pointer = if thin_scalar.is_some() {
        structural::reference::load_scalar_referent(
            builder,
            operation,
            pointer_place,
            pointer,
            reference.as_ref(),
        )?
    } else {
        pointer
    };
    let pointer = if reference.is_some() || indices.is_empty() {
        pointer
    } else {
        structural::runtime_address::scale(
            builder,
            operation,
            pointer_place,
            target.source_byte_offset,
            pointer,
            indices,
        )?
    };
    if target.shape.class == calling_conventions::ValueClass::BorrowedScalarReference {
        let pointer = if reference
            .as_ref()
            .is_some_and(|address| address.scalar_descriptor)
            || semantic.path.is_empty()
                && crate::instruction_selection::selection::reference_input::borrowed_scalar_source(
                    source,
                    semantic.place,
                )
                .is_some()
        {
            pointer
        } else {
            source
                .structural
                .as_ref()
                .ok_or_else(|| SelectedInstructionError::custody())?;
            let declarations = source.geometry();
            let formal =
                crate::instruction_selection::selection::arrival_parameter_input::parameter(
                    source,
                    semantic.place,
                );
            let codec = projected_scalar_codec_at(
                target.root_structural_type,
                formal,
                &semantic.path,
                declarations,
            )
            .and_then(runtime_abi::ScalarStorageCodec::encode)
            .ok_or_else(|| SelectedInstructionError::custody())?;
            let codec_register = structural::transport_register(builder, semantic.place, 8)?;
            let provenance = builder.invocation_provenance(operation.invocation_site());
            builder.emit_materialize_i64(
                semantic_vocabulary::IntegerValue::Unsigned(u128::from(codec)),
                codec_register,
                provenance,
            )?;
            structural::stage_descriptor(
                builder,
                operation,
                argument_slot(
                    operation,
                    argument_index
                        .try_into()
                        .map_err(|_| SelectedInstructionError::custody())?,
                )?,
                pointer,
                codec_register,
            )?
        };
        return Ok(structural::PresentedDescriptor::Address(pointer));
    }
    let presentation = if matches!(
        target.derivation,
        Derivation::FixedByteView | Derivation::FixedElementView
    ) {
        let length = target
            .fixed_array_length
            .ok_or_else(SelectedInstructionError::custody)?;
        Some(structural::fixed_array_argument(
            builder,
            operation,
            semantic.place,
            argument_index
                .try_into()
                .map_err(|_| SelectedInstructionError::custody())?,
            pointer,
            length,
            target.shape.byte_size,
        )?)
    } else if target.derivation == Derivation::ByteOwnerView {
        let field_offset = target.source_byte_offset;
        Some(structural::byte_field_argument(
            builder,
            operation,
            semantic.place,
            pointer,
            field_offset,
            indices,
        )?)
    } else {
        None
    };
    Ok(presentation.unwrap_or(structural::PresentedDescriptor::Address(pointer)))
}

fn place_pointer_argument(
    builder: &mut Builder<'_>,
    operation: &impl InvocationArgumentSource,
    argument_index: usize,
    pointer_place: semantic_vocabulary::PlaceId,
    target: &target_vocabulary::TargetStructuralArgument,
    pointer: VirtualRegisterId,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    let Some(stack_byte_offset) = stack_pointer_offset(&target.destination) else {
        // Call operands pin each argument to a fixed ABI register. Give every
        // register-passed pointer a fresh unpinned virtual register so an
        // entry-pinned parameter or aliased pointer never acquires two
        // conflicting fixed views at the same call site; register coalescing
        // still eliminates the copy when the source already sits in place.
        let output = super::super::structural::transport_register(
            builder,
            pointer_place,
            target.source_byte_offset,
        )?;
        let provenance = builder.invocation_provenance(operation.invocation_site());
        builder.emit_copy_i64(pointer, output, provenance)?;
        return Ok(Some(output));
    };
    let slot = selected_instructions::OutgoingArgumentSlotId {
        role: selected_instructions::OutgoingArgumentSlotRole::Argument,
        invocation_site: operation.invocation_site(),
        argument_index: argument_index
            .try_into()
            .map_err(|_| SelectedInstructionError::custody())?,
    };
    builder
        .transport
        .slots
        .push(selected_instructions::SelectedOutgoingArgumentSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            abi_stack_byte_offset: stack_byte_offset,
        });
    super::super::structural::memory_at_origin(
        builder,
        invocation_memory_origin(operation),
        pointer_place,
        0,
        8,
        selected_instructions::SelectedMemoryAccessRole::WriteOutgoing { slot },
    )?;
    let provenance = builder.invocation_provenance(operation.invocation_site());
    builder.emit_store64(
        selected_instructions::FrameStorageSlotId::Outgoing(slot),
        0,
        pointer,
        provenance,
    )?;
    Ok(None)
}

pub(crate) fn validated_call_key(
    function: usize,
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    call: &LegalizedScalarCall,
    owner: target_vocabulary::CallSiteOwner,
    builder: &Builder<'_>,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    invalid: impl Fn() -> SelectedInstructionError,
) -> Result<RegisterConstraintKey, SelectedInstructionError> {
    let key = crate::instruction_selection::selection::scalar_call_abi::unit_key_indexed(
        call,
        environment,
        builder.call_key_index,
    )
    .ok_or_else(invalid)?;
    crate::instruction_selection::selection::scalar_call_abi::validate_with_resolved_key(
        function,
        source,
        call,
        crate::instruction_selection::selection::scalar_call_abi::ResolvedCallValidation {
            owner,
            key,
            row: row(builder.catalog, key)?,
            environment,
            key_index: builder.call_key_index,
            call_tables: builder.call_tables,
            key_already_verified: true,
        },
    )?;
    Ok(key)
}

pub(crate) fn emit_call(
    builder: &mut Builder<'_>,
    owner: target_vocabulary::CallSiteOwner,
    call: &LegalizedScalarCall,
    effect: operation_evidence::provenance::EffectLink,
    ownership: Vec<operation_evidence::provenance::OwnershipEvent>,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    operands: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    let instruction = SelectedInstructionId(super::super::next_index(builder.instructions.len())?);
    builder.transport.calls.push(SelectedCallContract {
        instruction,
        owner,
        call: std::sync::Arc::new(call.clone()),
        effect,
        ownership: ownership.into(),
        inline_path: Default::default(),
    });
    builder.emit(kind, key, operands, provenance)?;
    builder.live_float_registers.on_barrier();
    Ok(())
}
