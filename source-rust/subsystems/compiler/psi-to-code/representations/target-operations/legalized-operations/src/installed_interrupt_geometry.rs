// Derives and validates x86-64 byte extents, strides, field offsets, and case tags for installed interrupt operands.

use crate::structural_inputs::structural_reference_input as geometry;
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, StructuralTypeId};
use terminal_psi::{
    StructuralFieldType, StructuralPathSegment, StructuralTypeDeclaration, StructuralTypeShape,
};
fn failure(reason: &'static str) -> &'static str {
    reason
}
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InstalledInterruptOperandLayout {
    pub table_bytes: u32, // IDT byte size: nonzero multiple of 16, at most 4096 (256 x 16-byte gates).
    pub gdt_bytes: u32,   // GDT byte size: 16..=65536, multiple of 8-byte descriptors.
    pub stack_stride: u32, // Aligned stride of one stack-lease row in bytes.
    pub stack_words: u32, // Byte offset of the exclusive 64-bit word view inside a stack-lease row.
    pub stack_ist: u32,   // Byte offset of the 8-bit IST index inside a stack-lease row.
    pub arrival_stride: u32, // Aligned stride of one arrival-table row in bytes.
    pub arrival_vector: u32, // Byte offset of the 16-bit vector field inside an arrival row.
    pub arrival_frame: u32, // Byte offset of the frame-sum discriminant tag inside an arrival row.
    pub frame_bytes: u32, // Discriminant tag width in bytes; must match `runtime_abi::CASE_TAG_BYTE_SIZE`.
    pub no_error_tag: u64,
    pub error_tag: u64,
    pub opaque_fatal_tag: u64,
}
fn scalar(bits: u8) -> Result<ScalarType, &'static str> {
    Ok(ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, bits.into())
            .map_err(|_| failure("invalid compiler scalar width"))?,
    ))
}

fn fields(
    declarations: &[StructuralTypeDeclaration],
    type_id: StructuralTypeId,
) -> Result<&[terminal_psi::StructuralFieldDeclaration], &'static str> {
    let Some(StructuralTypeShape::Record { fields, .. }) =
        terminal_psi::find_structural_type(declarations, type_id).map(|row| &row.shape)
    else {
        return Err(failure("sealed installation row is not a record"));
    };
    if fields.len() != 2 || fields.iter().any(|field| field.relevance.is_erased()) {
        return Err(failure(
            "sealed installation row lost its two runtime fields",
        ));
    }
    Ok(fields)
}

fn element(
    declarations: &[StructuralTypeDeclaration],
    type_id: StructuralTypeId,
) -> Result<StructuralTypeId, &'static str> {
    match terminal_psi::find_structural_type(declarations, type_id).map(|row| &row.shape) {
        Some(StructuralTypeShape::ElementView { element, .. }) => Ok(*element),
        _ => Err(failure(
            "installation collection lost its element descriptor",
        )),
    }
}

impl InstalledInterruptOperandLayout {
    pub fn derive(
        declarations: &crate::native_geometry::NativeGeometry<'_>,
        types: [StructuralTypeId; 6],
    ) -> Result<Self, &'static str> {
        let table = geometry::shape(types[0], declarations)
            .ok_or_else(|| failure("table has no selected storage layout"))?;
        let gdt = geometry::shape(types[1], declarations)
            .ok_or_else(|| failure("GDT has no selected storage layout"))?;
        let task = geometry::shape(types[2], declarations)
            .ok_or_else(|| failure("TSS has no selected storage layout"))?;
        // Architectural x86-64 limits: 16-byte IDT entries (up to 256 vectors =
        // 4096 B), 8-byte GDT entries (at least null + 1 descriptor, up to 64 KiB),
        // and the fixed 104-byte 64-bit TSS.
        if table.byte_size == 0
            || table.byte_size > 4096
            || table.byte_size % 16 != 0
            || gdt.byte_size < 16
            || gdt.byte_size > 65536
            || gdt.byte_size % 8 != 0
            || task.byte_size != 104
        {
            return Err(failure(
                "installation table, GDT or TSS extent is outside x86 geometry",
            ));
        }
        let stack = element(declarations, types[3])?;
        let stack_fields = fields(declarations, stack)?;
        let StructuralFieldType::Structural(words) = stack_fields[0].field_type else {
            return Err(failure("stack lease has no typed word view"));
        };
        let StructuralTypeShape::ElementView {
            element: word,
            access: Some(terminal_psi::StructuralAccess::MutableBorrow),
        } = terminal_psi::find_structural_type(declarations, words)
            .ok_or_else(|| failure("stack word view declaration is missing"))?
            .shape
        else {
            return Err(failure("stack lease must retain exclusive word backing"));
        };
        if terminal_psi::find_structural_type(declarations, word).map(|row| &row.shape)
            != Some(&StructuralTypeShape::PrimitiveScalar(scalar(64)?))
        {
            return Err(failure("stack lease element is not a 64-bit word"));
        }
        let (_, stack_words) = geometry::project(
            stack,
            &[StructuralPathSegment::Field(stack_fields[0].identity)],
            declarations,
        )
        .ok_or_else(|| failure("stack word descriptor has no target offset"))?;
        let (stack_ist, _, _) = geometry::primitive_geometry(
            stack,
            &[StructuralPathSegment::Field(stack_fields[1].identity)],
            scalar(8)?,
            declarations,
        )
        .ok_or_else(|| failure("stack IST field has no target byte layout"))?;
        let arrival = element(declarations, types[4])?;
        let arrival_fields = fields(declarations, arrival)?;
        let (arrival_vector, _, _) = geometry::primitive_geometry(
            arrival,
            &[StructuralPathSegment::Field(arrival_fields[0].identity)],
            scalar(16)?,
            declarations,
        )
        .ok_or_else(|| failure("arrival vector has no target word layout"))?;
        let (frame, arrival_frame) = geometry::project(
            arrival,
            &[StructuralPathSegment::Field(arrival_fields[1].identity)],
            declarations,
        )
        .ok_or_else(|| failure("arrival frame has no target offset"))?;
        let Some(StructuralTypeShape::Sum { cases }) =
            terminal_psi::find_structural_type(declarations, frame).map(|row| &row.shape)
        else {
            return Err(failure("arrival frame is not the sealed sum"));
        };
        if cases.len() != 3 || cases.iter().any(|case| !case.fields.is_empty()) {
            return Err(failure("arrival frame lost its three empty cases"));
        }
        let frame_layout = geometry::case_layout(frame, declarations)
            .ok_or_else(|| failure("arrival frame has no selected tag layout"))?;
        if frame_layout.tag_byte_offset != 0
            || u64::from(frame_layout.tag_shape.byte_size) != runtime_abi::CASE_TAG_BYTE_SIZE
            || frame_layout.cases.len() != 3
            || frame_layout
                .cases
                .iter()
                .any(|case| !case.fields.is_empty())
        {
            return Err(failure(
                "installed arrival frame lost its conventional case tag",
            ));
        }
        Ok(Self {
            table_bytes: table.byte_size,
            gdt_bytes: gdt.byte_size,
            stack_stride: geometry::shape(stack, declarations)
                .and_then(|shape| geometry::align(shape.byte_size, shape.alignment))
                .ok_or_else(|| failure("stack row stride is unavailable"))?,
            stack_words,
            stack_ist,
            arrival_stride: geometry::shape(arrival, declarations)
                .and_then(|shape| geometry::align(shape.byte_size, shape.alignment))
                .ok_or_else(|| failure("arrival row stride is unavailable"))?,
            arrival_vector,
            arrival_frame: arrival_frame
                .checked_add(frame_layout.tag_byte_offset)
                .ok_or_else(|| failure("arrival frame offset overflows"))?,
            frame_bytes: frame_layout.tag_shape.byte_size,
            no_error_tag: 0,
            error_tag: 1,
            opaque_fatal_tag: 2,
        })
    }
}
