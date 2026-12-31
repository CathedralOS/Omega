// Calling-convention placement decoders and structural field/view/array layout
// helpers for Alpha instruction selection.

use calling_conventions::{
    ConventionalSumLayout, IndirectPointerLocation, MachineRegister, ValueLocation, ValuePlacement,
    terminal_layout::{StructuralLayoutResolver, StructuralLayouts},
};
use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, PlaceId, StructuralCaseId, StructuralTypeId,
};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
    StructuralRecordStorage, StructuralTypeShape,
};

use super::{
    ALPHA_ARGUMENT_REGISTERS, AlphaResultPassing, ArgHome, FieldKey, FieldLayout,
    LocalByteSequence, LocalElementView, OwnedArgPassing, Register::Fixed, StructuralArrayLayout,
    integer,
};

pub(super) fn argument(placement: &ValuePlacement) -> Result<ArgHome, String> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Register {
                register: MachineRegister::Alpha(number),
                value_byte_offset: 0,
                ..
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) => Ok(ArgHome::Register(Fixed(*number))),
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => Ok(ArgHome::Stack(*stack_byte_offset)),
        _ => Err("Alpha argument outside the ABI register bank or stack area".into()),
    }
}

pub(super) fn borrowed_argument(placement: &ValuePlacement) -> Result<ArgHome, String> {
    match placement.locations.as_slice() {
        [
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(number)),
                copy_stack_byte_offset: None,
                ..
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) => Ok(ArgHome::Register(Fixed(*number))),
        [
            ValueLocation::Indirect {
                pointer:
                    IndirectPointerLocation::Stack {
                        stack_byte_offset, ..
                    },
                copy_stack_byte_offset: None,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => Ok(ArgHome::Stack(*stack_byte_offset)),
        _ => Err("Alpha borrowed argument requires an ABI pointer register or stack slot".into()),
    }
}

pub(super) fn owned_argument(placement: &ValuePlacement) -> Result<OwnedArgPassing, String> {
    match placement.locations.as_slice() {
        [] => Ok(OwnedArgPassing::ZeroSized),
        [
            ValueLocation::Register {
                register: MachineRegister::Alpha(number),
                value_byte_offset: 0,
                byte_size,
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) && (1..=8).contains(byte_size) => {
            Ok(OwnedArgPassing::DirectWord {
                home: ArgHome::Register(Fixed(*number)),
                byte_size: *byte_size,
            })
        }
        [
            ValueLocation::Stack {
                stack_byte_offset,
                value_byte_offset: 0,
                byte_size,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) && (1..=8).contains(byte_size) => {
            Ok(OwnedArgPassing::DirectWord {
                home: ArgHome::Stack(*stack_byte_offset),
                byte_size: *byte_size,
            })
        }
        [
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(number)),
                copy_stack_byte_offset: Some(_),
                byte_size,
                ..
            },
        ] if ALPHA_ARGUMENT_REGISTERS.contains(number) => Ok(OwnedArgPassing::IndirectCopy {
            home: ArgHome::Register(Fixed(*number)),
            byte_size: *byte_size,
        }),
        [
            ValueLocation::Indirect {
                pointer:
                    IndirectPointerLocation::Stack {
                        stack_byte_offset, ..
                    },
                copy_stack_byte_offset: Some(_),
                byte_size,
                ..
            },
        ] if stack_byte_offset.is_multiple_of(8) => Ok(OwnedArgPassing::IndirectCopy {
            home: ArgHome::Stack(*stack_byte_offset),
            byte_size: *byte_size,
        }),
        _ => Err(
            "Alpha owned structural argument requires an ABI register, stack slot, or indirect copy"
                .into(),
        ),
    }
}

pub(super) fn alpha_result_passing(
    placement: Option<&ValuePlacement>,
) -> Result<AlphaResultPassing, String> {
    let Some(placement) = placement else {
        return Ok(AlphaResultPassing::NoneOrZeroSized);
    };
    match placement.locations.as_slice() {
        [] => Ok(AlphaResultPassing::NoneOrZeroSized),
        [
            ValueLocation::Register {
                register: MachineRegister::Alpha(0),
                value_byte_offset: 0,
                byte_size,
            },
        ] if (1..=8).contains(byte_size) => Ok(AlphaResultPassing::DirectWord {
            byte_size: *byte_size,
        }),
        [
            ValueLocation::Indirect {
                pointer: IndirectPointerLocation::Register(MachineRegister::Alpha(0)),
                copy_stack_byte_offset: None,
                byte_size,
                ..
            },
        ] => Ok(AlphaResultPassing::IndirectSret {
            byte_size: *byte_size,
        }),
        _ => Err("invalid Alpha function calling convention".into()),
    }
}

pub(super) fn plain_scalar_type(field: &StructuralFieldDeclaration) -> Option<ClosedScalarType> {
    let is_plain_scalar = matches!(
        field.field_type,
        StructuralFieldType::Scalar(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_)
            | StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
    );
    if !is_plain_scalar {
        return None;
    }
    if field.storage.as_ref().is_some_and(|authored| {
        matches!(
            authored,
            semantic_vocabulary::AuthoredFieldStorage::Fragmented(_)
        ) || authored.stored_scalar().is_some()
    }) {
        return None;
    }
    let closed = ClosedScalarType::try_from(field.field_type.scalar_type()?).ok()?;
    let supported = match closed {
        ClosedScalarType::UnsizedBoolean => false,
        ClosedScalarType::BooleanBits(_)
        | ClosedScalarType::Callable(_)
        | ClosedScalarType::IeeeFloat(_) => true,
        ClosedScalarType::Integer(int) => integer::width(int.as_checking()).is_ok(),
    };
    supported.then_some(closed)
}

pub(super) fn collect_record_fields(
    resolver: &StructuralLayoutResolver<'_>,
    place: PlaceId,
    record_type: StructuralTypeId,
    out: &mut Vec<(FieldKey, FieldLayout)>,
) -> Result<(), String> {
    let declaration = resolver
        .declaration(record_type)
        .map_err(|error| format!("unknown Alpha local record type {record_type:?}: {error:?}"))?;
    let StructuralTypeShape::Record { fields, storage } = &declaration.shape else {
        return Err(format!(
            "expected record shape for Alpha local {record_type:?}"
        ));
    };
    if !matches!(
        storage,
        StructuralRecordStorage::Packed
            | StructuralRecordStorage::Authored(_)
            | StructuralRecordStorage::AccessView(_)
    ) {
        return Err(format!(
            "unsupported Alpha local record storage {storage:?}"
        ));
    }
    let mut conventional_offset = 0u32;
    for field in fields {
        if field.relevance.is_erased()
            || matches!(field.field_type, StructuralFieldType::Erased { .. })
        {
            continue;
        }
        let field_shape = resolver
            .field_shape(&field.field_type, record_type)
            .map_err(|error| format!("invalid Alpha record field shape: {error:?}"))?;
        let next_conventional = calling_conventions::terminal_layout::checked_align_up_u32(
            conventional_offset,
            u32::from(field_shape.alignment),
        )
        .and_then(|aligned| aligned.checked_add(field_shape.byte_size))
        .ok_or("Alpha record field offset overflow")?;
        if let Ok(placement) = resolver.field_placement(field, record_type, conventional_offset) {
            if let Some(closed) = plain_scalar_type(field)
                && matches!(placement.shape.byte_size, 1 | 2 | 4 | 8 | 16)
            {
                out.push((
                    (place, None, field.id),
                    FieldLayout {
                        offset: placement.byte_offset,
                        byte_size: placement.shape.byte_size,
                        scalar_type: Some(closed),
                    },
                ));
            } else if matches!(
                field.field_type,
                StructuralFieldType::Structural(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
            ) && field.storage.is_none()
            {
                out.push((
                    (place, None, field.id),
                    FieldLayout {
                        offset: placement.byte_offset,
                        byte_size: placement.shape.byte_size,
                        scalar_type: None,
                    },
                ));
            }
        }
        conventional_offset = next_conventional;
    }
    Ok(())
}

pub(super) fn collect_sum_fields(
    resolver: &StructuralLayoutResolver<'_>,
    place: PlaceId,
    sum_type: StructuralTypeId,
    layout: &ConventionalSumLayout,
    fields_out: &mut Vec<(FieldKey, FieldLayout)>,
    cases_out: &mut Vec<((PlaceId, StructuralCaseId), usize)>,
) -> Result<(), String> {
    let declaration = resolver
        .declaration(sum_type)
        .map_err(|error| format!("unknown Alpha local sum type {sum_type:?}: {error:?}"))?;
    let (common_decls, case_decls) = declaration
        .shape
        .sum_members()
        .ok_or_else(|| format!("expected sum shape for Alpha local {sum_type:?}"))?;
    if case_decls.len() != layout.cases.len() {
        return Err("Alpha local sum case count mismatch".into());
    }
    let relevant_common: Vec<_> = common_decls
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .collect();
    if relevant_common.len() != layout.common_fields.len() {
        return Err("Alpha local sum common field count mismatch".into());
    }
    for (field, packed) in relevant_common.into_iter().zip(&layout.common_fields) {
        let scalar_type = plain_scalar_type(field)
            .filter(|_| matches!(packed.shape.byte_size, 1 | 2 | 4 | 8 | 16));
        if scalar_type.is_some()
            || (matches!(
                field.field_type,
                StructuralFieldType::Structural(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
            ) && field.storage.is_none())
        {
            fields_out.push((
                (place, None, field.id),
                FieldLayout {
                    offset: packed.byte_offset,
                    byte_size: packed.shape.byte_size,
                    scalar_type,
                },
            ));
        }
    }
    for (ordinal, (case_decl, case_layout)) in case_decls.iter().zip(&layout.cases).enumerate() {
        cases_out.push(((place, case_decl.id), ordinal));
        let relevant_case: Vec<_> = case_decl
            .fields
            .iter()
            .filter(|field| !field.relevance.is_erased())
            .collect();
        if relevant_case.len() != case_layout.fields.len() {
            return Err("Alpha local sum payload field count mismatch".into());
        }
        for (field, packed) in relevant_case.into_iter().zip(&case_layout.fields) {
            let scalar_type = plain_scalar_type(field)
                .filter(|_| matches!(packed.shape.byte_size, 1 | 2 | 4 | 8 | 16));
            if scalar_type.is_some()
                || (matches!(
                    field.field_type,
                    StructuralFieldType::Structural(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                ) && field.storage.is_none())
            {
                fields_out.push((
                    (place, Some(case_decl.id), field.id),
                    FieldLayout {
                        offset: packed.byte_offset,
                        byte_size: packed.shape.byte_size,
                        scalar_type,
                    },
                ));
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ResolvedField {
    pub(super) offset: u32, // Byte offset from the enclosing record or sum base.
    pub(super) byte_size: u32, // Storage width in bytes; 1/2/4/8 when `scalar_type` is `Some`.
    pub(super) scalar_type: Option<ClosedScalarType>, // Set only for plain unfragmented scalars with direct load/store.
    pub(super) structural_type: Option<StructuralTypeId>, // Set for nested records, sums, arrays, or views.
    pub(super) byte_carrier: Option<ByteSequenceCarrier>, // Set for inline bounded or borrowed byte-sequence fields.
}

pub(super) fn resolve_record_field(
    resolver: &StructuralLayoutResolver<'_>,
    record_type: StructuralTypeId,
    matcher: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> Result<ResolvedField, String> {
    let declaration = resolver
        .declaration(record_type)
        .map_err(|error| format!("unknown Alpha record type {record_type:?}: {error:?}"))?;
    let StructuralTypeShape::Record { fields, storage } = &declaration.shape else {
        return Err(format!("expected record shape for Alpha {record_type:?}"));
    };
    if !matches!(
        storage,
        StructuralRecordStorage::Packed
            | StructuralRecordStorage::Authored(_)
            | StructuralRecordStorage::AccessView(_)
    ) {
        return Err(format!("unsupported Alpha record storage {storage:?}"));
    }
    let mut conventional_offset = 0u32;
    for field in fields {
        if field.relevance.is_erased()
            || matches!(field.field_type, StructuralFieldType::Erased { .. })
        {
            continue;
        }
        let field_shape = resolver
            .field_shape(&field.field_type, record_type)
            .map_err(|error| format!("invalid Alpha record field shape: {error:?}"))?;
        let next_conventional = calling_conventions::terminal_layout::checked_align_up_u32(
            conventional_offset,
            u32::from(field_shape.alignment),
        )
        .and_then(|aligned| aligned.checked_add(field_shape.byte_size))
        .ok_or("Alpha record field offset overflow")?;
        if matcher(field) {
            let placement = resolver
                .field_placement(field, record_type, conventional_offset)
                .map_err(|error| format!("invalid Alpha record field placement: {error:?}"))?;
            let scalar_type = plain_scalar_type(field)
                .filter(|_| matches!(placement.shape.byte_size, 1 | 2 | 4 | 8 | 16));
            let structural_type = match field.field_type {
                StructuralFieldType::Structural(ty)
                    if matches!(
                        field.storage,
                        None | Some(semantic_vocabulary::AuthoredFieldStorage::Direct { .. })
                    ) =>
                {
                    Some(ty)
                }
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Structural(_)
                | StructuralFieldType::Erased { .. } => None,
            };
            let byte_carrier = match field.field_type {
                StructuralFieldType::ByteSequence(carrier)
                | StructuralFieldType::PredicateByteSequence { carrier, .. }
                    if field.storage.is_none() =>
                {
                    Some(carrier)
                }
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Structural(_)
                | StructuralFieldType::Erased { .. } => None,
            };
            if scalar_type.is_none() && structural_type.is_none() && byte_carrier.is_none() {
                return Err(format!("unsupported Alpha record field {:?}", field.id));
            }
            return Ok(ResolvedField {
                offset: placement.byte_offset,
                byte_size: placement.shape.byte_size,
                scalar_type,
                structural_type,
                byte_carrier,
            });
        }
        conventional_offset = next_conventional;
    }
    Err(format!("unknown Alpha record field in {record_type:?}"))
}

pub(super) fn resolve_sum_field(
    resolver: &StructuralLayoutResolver<'_>,
    sum_type: StructuralTypeId,
    case: Option<StructuralCaseId>,
    matcher: impl Fn(&StructuralFieldDeclaration) -> bool,
) -> Result<ResolvedField, String> {
    let declaration = resolver
        .declaration(sum_type)
        .map_err(|error| format!("unknown Alpha sum type {sum_type:?}: {error:?}"))?;
    let (common_decls, case_decls) = declaration
        .shape
        .sum_members()
        .ok_or_else(|| format!("expected sum shape for Alpha {sum_type:?}"))?;
    let layout = resolver
        .sum_layout(sum_type)
        .map_err(|error| format!("invalid Alpha sum layout for {sum_type:?}: {error:?}"))?;
    let (field_decls, packed_fields): (
        Vec<&StructuralFieldDeclaration>,
        &[calling_conventions::PackedFieldLayout],
    ) = match case {
        None => (
            common_decls
                .iter()
                .filter(|field| !field.relevance.is_erased())
                .collect(),
            layout.common_fields.as_slice(),
        ),
        Some(case_id) => {
            let index = case_decls
                .iter()
                .position(|entry| entry.id == case_id)
                .ok_or_else(|| format!("unknown Alpha sum case {case_id:?} in {sum_type:?}"))?;
            (
                case_decls[index]
                    .fields
                    .iter()
                    .filter(|field| !field.relevance.is_erased())
                    .collect(),
                layout.cases[index].fields.as_slice(),
            )
        }
    };
    if field_decls.len() != packed_fields.len() {
        return Err("Alpha sum field count mismatch".into());
    }
    for (field, packed) in field_decls.into_iter().zip(packed_fields) {
        if matcher(field) {
            let scalar_type = plain_scalar_type(field)
                .filter(|_| matches!(packed.shape.byte_size, 1 | 2 | 4 | 8 | 16));
            let structural_type = match field.field_type {
                StructuralFieldType::Structural(ty) if field.storage.is_none() => Some(ty),
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Structural(_)
                | StructuralFieldType::Erased { .. } => None,
            };
            let byte_carrier = match field.field_type {
                StructuralFieldType::ByteSequence(carrier)
                | StructuralFieldType::PredicateByteSequence { carrier, .. }
                    if field.storage.is_none() =>
                {
                    Some(carrier)
                }
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Structural(_)
                | StructuralFieldType::Erased { .. } => None,
            };
            if scalar_type.is_none() && structural_type.is_none() && byte_carrier.is_none() {
                return Err(format!("unsupported Alpha sum field {:?}", field.id));
            }
            return Ok(ResolvedField {
                offset: packed.byte_offset,
                byte_size: packed.shape.byte_size,
                scalar_type,
                structural_type,
                byte_carrier,
            });
        }
    }
    Err(format!("unknown Alpha sum field in {sum_type:?}"))
}

pub(super) fn register_local_structural_metadata(
    meta: &mut super::PlaceMeta,
    fallback_access: Option<StructuralAccess>,
    structural_geometry: Option<&(StructuralLayoutResolver<'_>, StructuralLayouts<'_>)>,
    record_fields: &mut Vec<(FieldKey, FieldLayout)>,
    sum_cases: &mut Vec<((PlaceId, StructuralCaseId), usize)>,
) -> Result<(), String> {
    let Some((resolver, layouts)) = structural_geometry else {
        return Ok(());
    };
    let place = meta.place;
    let Some(structural_type) = meta.structural_type else {
        return Ok(());
    };
    if let Some(storage) = layouts.scalar_array_storage(structural_type) {
        meta.array_local = Some(storage);
    } else if let Ok(decl) = resolver.declaration(structural_type) {
        if decl.shape.sum_members().is_some() {
            if let Ok(layout) = resolver.sum_layout(structural_type) {
                collect_sum_fields(
                    resolver,
                    place,
                    structural_type,
                    &layout,
                    record_fields,
                    sum_cases,
                )?;
            }
        } else {
            match decl.shape {
                StructuralTypeShape::Record { .. } => {
                    collect_record_fields(resolver, place, structural_type, record_fields)?;
                }
                StructuralTypeShape::FixedArray { .. } => {
                    if let Ok(layout) = resolve_structural_array_layout(resolver, structural_type) {
                        meta.structural_array = Some(layout);
                    }
                }
                StructuralTypeShape::ElementView { .. } => {
                    if let Ok(view) = resolve_local_element_view_with_access(
                        resolver,
                        structural_type,
                        fallback_access,
                    ) {
                        meta.element_view = Some(view);
                    }
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned {
                    capacity,
                }) => {
                    meta.byte_local = Some(LocalByteSequence::BoundedOwned { capacity });
                }
                StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
                    meta.byte_local = Some(LocalByteSequence::ViewSlot {
                        writable: access.or(fallback_access)
                            == Some(StructuralAccess::MutableBorrow),
                    });
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {}
            }
        }
    }
    Ok(())
}

pub(super) fn byte_sequence_access_width(scalar_type: ClosedScalarType) -> Result<u8, String> {
    match scalar_type {
        ClosedScalarType::Integer(integer) if integer.sign() == IntegerSign::Unsigned => {
            match integer.bits() {
                8 => Ok(1),
                32 => Ok(4),
                64 => Ok(8),
                bits => Err(format!("unsupported Alpha byte sequence width {bits}")),
            }
        }
        other @ ClosedScalarType::UnsizedBoolean
        | other @ ClosedScalarType::BooleanBits(_)
        | other @ ClosedScalarType::Integer(_)
        | other @ ClosedScalarType::IeeeFloat(_)
        | other @ ClosedScalarType::Callable(_) => {
            Err(format!("unsupported Alpha byte sequence scalar {other:?}"))
        }
    }
}

#[cfg(test)]
pub(super) fn resolve_local_element_view(
    resolver: &StructuralLayoutResolver<'_>,
    view_type: StructuralTypeId,
) -> Result<LocalElementView, String> {
    resolve_local_element_view_with_access(resolver, view_type, None)
}

pub(super) fn resolve_local_element_view_with_access(
    resolver: &StructuralLayoutResolver<'_>,
    view_type: StructuralTypeId,
    fallback_access: Option<StructuralAccess>,
) -> Result<LocalElementView, String> {
    let declaration = resolver
        .declaration(view_type)
        .map_err(|error| format!("unknown Alpha element view type {view_type:?}: {error:?}"))?;
    if let StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) =
        declaration.shape
    {
        let u8_scalar = ClosedScalarType::try_from(semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 8).expect("u8"),
        ))
        .expect("u8 is a closed scalar");
        return Ok(LocalElementView {
            stride: 1,
            element_width: Some(1),
            element_scalar: Some(u8_scalar),
            writable: access.or(fallback_access) == Some(StructuralAccess::MutableBorrow),
        });
    }
    let StructuralTypeShape::ElementView { element, access } = declaration.shape else {
        return Err(format!(
            "unsupported Alpha element view shape {view_type:?}: {:?}",
            declaration.shape
        ));
    };
    let access = access
        .or(fallback_access)
        .ok_or_else(|| format!("unsupported Alpha element view shape {view_type:?}"))?;
    let element_declaration = resolver
        .declaration(element)
        .map_err(|error| format!("unknown Alpha element view element {element:?}: {error:?}"))?;
    let elem_shape = resolver
        .shape(element)
        .map_err(|error| format!("invalid Alpha element view element shape: {error:?}"))?;
    let (element_width, element_scalar) =
        if let StructuralTypeShape::PrimitiveScalar(scalar) = element_declaration.shape {
            let closed = ClosedScalarType::try_from(scalar)
                .map_err(|_| format!("unclosed Alpha element view scalar {scalar:?}"))?;
            let supported = match closed {
                ClosedScalarType::UnsizedBoolean => false,
                ClosedScalarType::BooleanBits(_)
                | ClosedScalarType::Callable(_)
                | ClosedScalarType::IeeeFloat(_) => true,
                ClosedScalarType::Integer(int) => integer::width(int.as_checking()).is_ok(),
            };
            if !supported {
                return Err(format!("unsupported Alpha element view scalar {closed:?}"));
            }
            let width = u8::try_from(elem_shape.byte_size)
                .ok()
                .filter(|width| matches!(width, 1 | 2 | 4 | 8 | 16))
                .ok_or("unsupported Alpha element view width")?;
            (Some(width), Some(closed))
        } else {
            (None, None)
        };
    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
        elem_shape.byte_size,
        u32::from(elem_shape.alignment),
    )
    .filter(|&stride| stride != 0)
    .ok_or("invalid Alpha element view stride")?;
    Ok(LocalElementView {
        stride,
        element_width,
        element_scalar,
        writable: access == StructuralAccess::MutableBorrow,
    })
}

pub(super) fn resolve_structural_array_layout(
    resolver: &StructuralLayoutResolver<'_>,
    array_type: StructuralTypeId,
) -> Result<StructuralArrayLayout, String> {
    let declaration = resolver.declaration(array_type).map_err(|error| {
        format!("unknown Alpha structural array type {array_type:?}: {error:?}")
    })?;
    let StructuralTypeShape::FixedArray { element, length } = declaration.shape else {
        return Err(format!(
            "unsupported Alpha non-fixed structural array {array_type:?}"
        ));
    };
    let length = length
        .literal()
        .ok_or("unclosed Alpha structural array extent")?;
    let elem_shape = resolver
        .shape(element)
        .map_err(|error| format!("invalid Alpha structural array element shape: {error:?}"))?;
    let stride = calling_conventions::terminal_layout::checked_align_up_u32(
        elem_shape.byte_size,
        u32::from(elem_shape.alignment),
    )
    .ok_or("Alpha structural array stride overflow")?;
    Ok(StructuralArrayLayout {
        stride,
        element_byte_size: elem_shape.byte_size,
        length,
    })
}

pub(super) fn scalar_codec_for_closed(scalar: ClosedScalarType) -> Result<u64, String> {
    runtime_abi::ScalarStorageCodec::from_closed_scalar(scalar)
        .and_then(runtime_abi::ScalarStorageCodec::encode)
        .ok_or_else(|| format!("unsupported Alpha scalar storage codec for {scalar:?}"))
}

pub(super) fn scalar_storage_byte_size(scalar: ClosedScalarType) -> Result<u8, String> {
    if integer::is_wide_integer(scalar) {
        return Ok(16);
    }
    let codec = runtime_abi::ScalarStorageCodec::from_closed_scalar(scalar)
        .ok_or_else(|| format!("unsupported Alpha primitive local scalar {scalar:?}"))?;
    let byte_size = codec.byte_size();
    if matches!(byte_size, 1 | 2 | 4 | 8) {
        Ok(byte_size)
    } else {
        Err(format!(
            "unsupported Alpha primitive local byte width {byte_size}"
        ))
    }
}
