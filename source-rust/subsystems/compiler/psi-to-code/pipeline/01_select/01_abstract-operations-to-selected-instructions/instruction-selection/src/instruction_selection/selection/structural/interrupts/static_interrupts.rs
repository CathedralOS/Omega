// Lowers runtime `StaticInterrupt` operations (`Context`, `ArrivalFrame`, `BeginCompletion`,
// `FinishCompletion`) after verifying the caller's token against the live published control root.

use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::{
    Builder, LegalizedScalarInstructionKind, PlaceId, SelectedInstructionKind,
    SelectedMemoryAccessRole, VirtualRegisterId, memory, provenance, transport_register,
};
use crate::instruction_selection::selection::scalar_graph::EmissionRow;
use crate::instruction_selection::structural_inputs::structural_reference_input;
use language_core::static_interrupts::StaticInterruptOperation;
use runtime_abi::static_interrupts::{self as abi, acknowledgement as ack, permit, root};

fn failure() -> SelectedInstructionError {
    SelectedInstructionError::custody_because(
        "installed interrupt helper lost its exact token or result",
    )
}

pub(crate) fn emit(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &EmissionRow<'_>,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let LegalizedScalarInstructionKind::StaticInterrupt {
        operation,
        token,
        indices,
        result,
        ..
    } = row.payload()
    else {
        return Err(failure());
    };
    if builder.environment.target().architecture != target::Architecture::X86_64
        || *operation == StaticInterruptOperation::Install
        || row.result.is_some()
    {
        return Err(failure());
    }
    builder
        .installations
        .require((source.machine, row.operation), *operation)
        .map_err(SelectedInstructionError::custody_because)?;
    source.structural.as_ref().ok_or_else(failure)?;
    let declarations = source.geometry();
    let token_root =
        crate::instruction_selection::selection::reference_input::root_type(source, token.place)
            .ok_or_else(failure)?;
    let geometry = structural_reference_input::reference_formation_geometry(
        token_root,
        &token.path,
        declarations,
    )
    .ok_or_else(failure)?;
    let token_type = geometry.selected.as_structural().ok_or_else(failure)?;
    let token_shape = structural_reference_input::stored_value_shape(token_type, declarations)
        .ok_or_else(failure)?;
    let completing = *operation == StaticInterruptOperation::FinishCompletion;
    let token_bytes = if completing {
        permit::BYTES
    } else {
        ack::BYTES
    };
    if !geometry.readable
        || token_shape.byte_size != token_bytes
        || u32::from(token_shape.alignment) != abi::ALIGNMENT
    {
        return Err(failure());
    }
    let (token_pointer, token_offset) =
        crate::instruction_selection::selection::construction::scalar_graph::structural::primitive_locals::borrowed_storage_address(source, builder, row, token, indices)?;
    let token_word = |builder: &mut Builder<'_>, offset| {
        load(
            builder,
            row,
            token.place,
            token_pointer,
            offset,
            token_offset,
            SelectedMemoryAccessRole::ReadPlace,
        )
    };
    let installed = token_word(builder, 0)?;
    crate::instruction_selection::selection::construction::scalar_graph::operation_control::require_nonzero(
        builder, row, installed,
    )?;
    let root_word = |builder: &mut Builder<'_>, offset| {
        load(
            builder,
            row,
            token.place,
            installed,
            offset,
            0,
            SelectedMemoryAccessRole::ReadBacking,
        )
    };
    let active = root_word(builder, root::STATE)?;
    let expected_active =
        crate::instruction_selection::selection::construction::scalar_graph::structural::fragmented_scalar::constant(
            builder,
            row,
            token.place,
            root::ACTIVE,
        )?;
    require_equal(builder, row, token.place, active, expected_active)?;
    let invocation = token_word(
        builder,
        if completing {
            permit::INVOCATION
        } else {
            ack::INVOCATION
        },
    )?;
    let current_invocation = root_word(builder, root::INVOCATION)?;
    require_equal(builder, row, token.place, invocation, current_invocation)?;
    let debt = token_word(builder, if completing { permit::DEBT } else { ack::DEBT })?;
    crate::instruction_selection::selection::construction::scalar_graph::operation_control::require_nonzero(
        builder, row, debt,
    )?;
    let current_debt = root_word(builder, root::DEBT)?;
    require_equal(builder, row, token.place, debt, current_debt)?;
    if !completing {
        let provider = token_word(builder, ack::PROVIDER)?;
        let current_provider = root_word(builder, root::PROVIDER)?;
        require_equal(builder, row, token.place, provider, current_provider)?;
        let completion = token_word(builder, ack::COMPLETION)?;
        let current_completion = root_word(builder, root::COMPLETION)?;
        require_equal(builder, row, token.place, completion, current_completion)?;
    }
    if completing {
        if result.is_some() {
            return Err(failure());
        }
        let zero = crate::instruction_selection::selection::construction::scalar_graph::structural::fragmented_scalar::constant(builder, row, token.place, 0)?;
        store(
            builder,
            row,
            token.place,
            installed,
            root::DEBT,
            SelectedMemoryAccessRole::WriteBacking,
            zero,
        )?;
        store(
            builder,
            row,
            token.place,
            installed,
            root::ARRIVAL_FRAME,
            SelectedMemoryAccessRole::WriteBacking,
            zero,
        )?;
        return Ok(());
    }
    let result = result.as_ref().ok_or_else(failure)?;
    let shape =
        structural_reference_input::stored_value_shape(result.structural_type, declarations)
            .ok_or_else(failure)?;
    let expected_bytes = match *operation {
        StaticInterruptOperation::Context | StaticInterruptOperation::ArrivalFrame => {
            abi::WORD_BYTES
        }
        StaticInterruptOperation::BeginCompletion => permit::BYTES,
        StaticInterruptOperation::Install | StaticInterruptOperation::FinishCompletion => {
            return Err(failure());
        }
    };
    if shape.byte_size != expected_bytes || u32::from(shape.alignment) != abi::ALIGNMENT {
        return Err(failure());
    }
    let pointer =
        crate::instruction_selection::selection::construction::scalar_graph::structural::record::initialize_storage(
            row,
            builder,
            result.place,
            shape,
        )?;
    if *operation == StaticInterruptOperation::Context {
        if !declarations
            .declaration(result.structural_type)
            .is_ok_and(|declaration| {
                matches!(
                    declaration.shape,
                    terminal_psi::StructuralTypeShape::Reference {
                        access: terminal_psi::StructuralAccess::SharedBorrow,
                        ..
                    }
                )
            })
        {
            return Err(failure());
        }
        let context = root_word(builder, root::CONTEXT)?;
        crate::instruction_selection::selection::construction::scalar_graph::operation_control::require_nonzero(
            builder, row, context,
        )?;
        store(
            builder,
            row,
            result.place,
            pointer,
            0,
            SelectedMemoryAccessRole::WritePlace,
            context,
        )?;
    } else if *operation == StaticInterruptOperation::ArrivalFrame {
        if !is_shared_arrival_frame_reference(source, result.structural_type) {
            return Err(failure());
        }
        let arrival_frame = root_word(builder, root::ARRIVAL_FRAME)?;
        crate::instruction_selection::selection::construction::scalar_graph::operation_control::require_nonzero(
            builder,
            row,
            arrival_frame,
        )?;
        store(
            builder,
            row,
            result.place,
            pointer,
            0,
            SelectedMemoryAccessRole::WritePlace,
            arrival_frame,
        )?;
    } else {
        for (offset, value) in [
            (permit::ROOT, installed),
            (permit::INVOCATION, invocation),
            (permit::DEBT, debt),
        ] {
            store(
                builder,
                row,
                result.place,
                pointer,
                offset,
                SelectedMemoryAccessRole::WritePlace,
                value,
            )?;
        }
    }
    builder.transport.pointers.push((result.place, pointer));
    Ok(())
}

// A saved x86-64 arrival frame is `[u64; 21]` (16 saved GPRs plus the 5-word hardware interrupt frame).
fn is_shared_arrival_frame_reference(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    type_id: semantic_vocabulary::StructuralTypeId,
) -> bool {
    let declarations = source.geometry();
    let Some(terminal_psi::StructuralTypeShape::Reference {
        referent,
        access: terminal_psi::StructuralAccess::SharedBorrow,
    }) = declarations.declaration(type_id).ok().map(|row| &row.shape)
    else {
        return false;
    };
    let Some(terminal_psi::StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(21),
    }) = declarations
        .declaration(*referent)
        .ok()
        .map(|row| &row.shape)
    else {
        return false;
    };
    let Ok(expected_u64) = semantic_vocabulary::IntegerType::new(
        semantic_vocabulary::IntegerSign::Unsigned,
        64_u8.into(),
    ) else {
        return false;
    };
    matches!(
        declarations.declaration(*element).ok().map(|row| &row.shape),
        Some(terminal_psi::StructuralTypeShape::PrimitiveScalar(
            semantic_vocabulary::ScalarType::Integer(actual)
        )) if *actual == expected_u64
    )
}

fn load(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    pointer: VirtualRegisterId,
    offset: u32,
    footprint_offset: u32,
    role: SelectedMemoryAccessRole,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let value = transport_register(builder, place, offset)?;
    memory(
        builder,
        row,
        place,
        footprint_offset.checked_add(offset).ok_or_else(failure)?,
        abi::WORD_BYTES,
        role,
    )?;
    builder.emit(
        SelectedInstructionKind::Load64 {
            byte_offset: offset,
        },
        builder.constraints.load64.ok_or_else(failure)?,
        &[pointer, value],
        provenance(row),
    )?;
    Ok(value)
}

fn store(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    pointer: VirtualRegisterId,
    offset: u32,
    role: SelectedMemoryAccessRole,
    value: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    memory(builder, row, place, offset, abi::WORD_BYTES, role)?;
    builder.emit_store(
        offset,
        abi::WORD_BYTES as u8,
        pointer,
        value,
        provenance(row),
    )
}

fn require_equal(
    builder: &mut Builder<'_>,
    row: &EmissionRow<'_>,
    place: PlaceId,
    left: VirtualRegisterId,
    right: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    let predicate = crate::instruction_selection::selection::construction::scalar_graph::structural::access_lifecycles::outcome::compare(
        builder,
        row,
        place,
        left,
        right,
        SelectedInstructionKind::MaterializeBooleanEqual,
    )?;
    crate::instruction_selection::selection::construction::scalar_graph::operation_control::require_nonzero(
        builder, row, predicate,
    )
}
