// We join a typed scalar payload to native integer-word record geometry,
// traversing single-field records to verify byte size, alignment, and non-cyclic
// scalar leaf paths without accepting atomic or encoded storage.

use calling_conventions::{BoundarySignatureGeometry, BoundaryValueClass};
use semantic_vocabulary::CanonicalStructuralPathSegment as Path;
use terminal_psi::{StructuralFieldType, StructuralRecordStorage};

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
    scalar_payload_in(
        &|id| program.structural_type(id),
        root,
        scalar,
        &mut Vec::new(),
        &mut path,
    )?;
    Ok(path)
}

fn scalar_payload_in<'a>(
    lookup: &impl Fn(
        semantic_vocabulary::StructuralTypeId,
    ) -> Option<&'a terminal_psi::StructuralTypeDeclaration>,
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
    let declaration = lookup(root).ok_or(invalid("native word payload type is absent"))?;
    if declaration.quotient_carrier.is_some() {
        return Err(invalid(
            "native word payload cannot carry a quotient representation",
        ));
    }
    match &declaration.shape {
        terminal_psi::StructuralTypeShape::PrimitiveScalar(value) if *value == scalar => {}
        terminal_psi::StructuralTypeShape::Record { fields, storage } => {
            if matches!(
                storage,
                StructuralRecordStorage::AccessView(_) | StructuralRecordStorage::Accessor(_)
            ) {
                return Err(invalid(
                    "native word payload cannot use access-view or accessor storage",
                ));
            }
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
            if field.storage.is_some()
                || matches!(
                    field.field_type,
                    StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_)
                )
            {
                return Err(invalid(
                    "native word payload cannot use atomic or encoded storage",
                ));
            }
            path.push(Path::Field(field.id));
            if let Some(child) = field.field_type.as_structural() {
                scalar_payload_in(lookup, child, scalar, visiting, path)?;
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        AuthoredRecordStorage, BoundedIntegerType, IntegerSign, IntegerType, IntegerValue,
        ScalarType, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralMultiplicity,
        StructuralTypeDeclaration, StructuralTypeShape,
    };

    fn record_decl(
        id: StructuralTypeId,
        field_type: StructuralFieldType,
        storage: StructuralRecordStorage,
        quotient_carrier: Option<StructuralTypeId>,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier,
            id,
            identity: terminal_psi::TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: terminal_psi::TerminalIdentityIndex(1),
                    relevance: BindingRelevance::Relevant,
                    field_type,
                    storage: None,
                }],
                storage,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn scalar_payload_path_rejects_atomic_bounded_access_view_and_quotient_records() {
        let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u32_scalar = ScalarType::Integer(u32_ty);
        let root_ok = StructuralTypeId::new(1).unwrap();
        let root_atomic_bounded = StructuralTypeId::new(2).unwrap();
        let root_access_view = StructuralTypeId::new(3).unwrap();
        let root_quotient = StructuralTypeId::new(4).unwrap();
        let bounded = BoundedIntegerType::new(
            u32_ty,
            IntegerValue::Unsigned(0),
            IntegerValue::Unsigned(100),
        )
        .unwrap();

        let declarations = [
            record_decl(
                root_ok,
                StructuralFieldType::Scalar(u32_scalar),
                StructuralRecordStorage::Packed,
                None,
            ),
            record_decl(
                root_atomic_bounded,
                StructuralFieldType::AtomicBoundedInteger(std::sync::Arc::new(bounded)),
                StructuralRecordStorage::Packed,
                None,
            ),
            record_decl(
                root_access_view,
                StructuralFieldType::Scalar(u32_scalar),
                StructuralRecordStorage::AccessView(AuthoredRecordStorage {
                    byte_size: 4,
                    byte_alignment: 4,
                }),
                None,
            ),
            record_decl(
                root_quotient,
                StructuralFieldType::Scalar(u32_scalar),
                StructuralRecordStorage::Packed,
                Some(root_ok),
            ),
        ];
        let lookup = |id| declarations.iter().find(|decl| decl.id == id);

        let mut path = Vec::new();
        scalar_payload_in(&lookup, root_ok, u32_scalar, &mut Vec::new(), &mut path).unwrap();
        assert_eq!(path, vec![Path::Field(StructuralFieldId::new(1).unwrap())]);

        for rejected in [root_atomic_bounded, root_access_view, root_quotient] {
            let mut path = Vec::new();
            assert!(
                scalar_payload_in(&lookup, rejected, u32_scalar, &mut Vec::new(), &mut path)
                    .is_err()
            );
        }
    }
}
