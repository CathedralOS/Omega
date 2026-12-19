// We join a typed scalar payload to native integer-word record geometry,
// traversing single-field records to verify byte size, alignment, and non-cyclic
// scalar leaf paths without accepting atomic or encoded storage.

use calling_conventions::{BoundarySignatureGeometry, BoundaryValueClass};
use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
use terminal_psi::StructuralFieldType;

pub(in crate::execution::host_imports) struct NativeWordEnvelope {
    pub(in crate::execution::host_imports) byte_size: u16,
    pub(in crate::execution::host_imports) alignment: u16,
    pub(in crate::execution::host_imports) contains_record: bool, // True when unwrapping traversed a single-field record (affects C aggregate ABI).
}

pub(in crate::execution::host_imports) fn native_word_envelope(
    signature: &BoundarySignatureGeometry,
    mut root: u16,
) -> Result<NativeWordEnvelope, &'static str> {
    let initial = signature
        .shapes
        .get(usize::from(root))
        .ok_or("internal compiler error: native word wrapper references a missing root type")?;
    let mut result = NativeWordEnvelope {
        byte_size: initial.byte_size,
        alignment: initial.alignment,
        contains_record: false,
    };
    for _ in 0..signature.shapes.len() {
        let shape = signature
            .shapes
            .get(usize::from(root))
            .ok_or("internal compiler error: native word wrapper references a missing type")?;
        if shape.byte_size != result.byte_size || shape.alignment != result.alignment {
            return Err(
                "internal compiler error: native word wrapper types disagree on size or alignment",
            );
        }
        match shape.class {
            BoundaryValueClass::Integer => return Ok(result),
            BoundaryValueClass::Record {
                first_field,
                field_count: 1,
            } => {
                let field = signature.fields.get(usize::from(first_field)).ok_or(
                    "internal compiler error: native word wrapper references a missing field",
                )?;
                if field.byte_offset != 0 {
                    return Err("native word wrapper field must start at byte offset 0");
                }
                root = field.shape;
                result.contains_record = true;
            }
            BoundaryValueClass::Float
            | BoundaryValueClass::Reference
            | BoundaryValueClass::FixedArray { .. }
            | BoundaryValueClass::Record { .. } => {
                return Err(
                    "native word wrapper must unwrap through single-field records to an integer",
                );
            }
        }
    }
    Err("native word wrapper type is cyclic")
}

pub(in crate::execution::host_imports) fn scalar_payload_path(
    program: &terminal_interpreter::TerminalProgram,
    root: semantic_vocabulary::StructuralTypeId,
    scalar: semantic_vocabulary::ScalarType,
) -> Result<Vec<Path>, super::super::TerminalRuntimeError> {
    let mut path = Vec::new();
    scalar_payload(program, root, scalar, &mut Vec::new(), &mut path)?;
    Ok(path)
}

fn scalar_payload(
    program: &terminal_interpreter::TerminalProgram,
    root: semantic_vocabulary::StructuralTypeId,
    scalar: semantic_vocabulary::ScalarType,
    visiting: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    path: &mut Vec<Path>,
) -> Result<(), super::super::TerminalRuntimeError> {
    let invalid = super::super::TerminalRuntimeError::InvalidProvision;
    if visiting.contains(&root) {
        return Err(invalid("native word payload contains a recursive value"));
    }
    visiting.push(root);
    let declaration = program
        .structural_type(root)
        .ok_or(invalid("native word payload type is absent"))?;
    match &declaration.shape {
        terminal_psi::StructuralTypeShape::PrimitiveScalar(value) if *value == scalar => {}
        terminal_psi::StructuralTypeShape::Record { fields, .. } => {
            let mut relevant = fields.iter().filter(|field| !field.relevance.is_erased());
            let Some(field) = relevant.next() else {
                return Err(invalid(
                    "native owned value must contain exactly one scalar payload",
                ));
            };
            if relevant.next().is_some() {
                return Err(invalid(
                    "native owned value must contain exactly one scalar payload",
                ));
            }
            if field.storage.is_some() || matches!(field.field_type, StructuralFieldType::Atomic(_))
            {
                return Err(invalid(
                    "native word payload cannot use atomic or encoded storage",
                ));
            }
            path.push(Path::Field(field.id));
            if let Some(child) = field.field_type.as_structural() {
                scalar_payload(program, child, scalar, visiting, path)?;
            } else if field.field_type.scalar_type() != Some(scalar) {
                return Err(invalid("free owned payload is not the exact scalar type"));
            }
        }
        terminal_psi::StructuralTypeShape::Opaque
        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
        | terminal_psi::StructuralTypeShape::Reference { .. }
        | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
        | terminal_psi::StructuralTypeShape::ByteSequence(_)
        | terminal_psi::StructuralTypeShape::ElementView { .. }
        | terminal_psi::StructuralTypeShape::FixedArray { .. }
        | terminal_psi::StructuralTypeShape::Sum { .. }
        | terminal_psi::StructuralTypeShape::Mixed { .. }
        | terminal_psi::StructuralTypeShape::TargetSum { .. }
        | terminal_psi::StructuralTypeShape::AtomicCell(_)
        | terminal_psi::StructuralTypeShape::TypeParameter => {
            return Err(invalid("native owned value is not a public scalar payload"));
        }
    }
    visiting.pop();
    Ok(())
}
