// Decodes materialized byte images back into staged `ConstructorStorage`
// according to a lifecycle placement plan or structural type geometry.

use super::geometry::ImageGeometry;
use super::{field_schema, record_layout, require_runtime_fields, zeroed};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::engine::execution::TerminalExecution;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::record::storage::ConstructorStorage;
use layout_plans::ByteOrder;
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use terminal_psi::{
    StructuralFieldDeclaration, StructuralPathSegment, StructuralTypeShape,
    TerminalAccessLifecyclePlan,
};

pub(crate) fn restore(
    execution: &TerminalExecution<'_>,
    plan: &TerminalAccessLifecyclePlan,
    image: &[u8],
    destination: &StructuralRuntimePlace,
) -> Result<ConstructorStorage, TerminalInterpretError> {
    let types = execution.structural_types();
    let Some(StructuralTypeShape::Record { fields, .. }) =
        types.get(&plan.schema).map(|row| &row.shape)
    else {
        return Err(malformed());
    };
    let geometry = ImageGeometry::new(execution, plan.target.as_ref())?;
    require_runtime_fields(&geometry, fields)?;
    let entries = plan.placement.access().plan().entries();
    if entries.len() != plan.image_fields.len() {
        return Err(malformed());
    }
    let mut decoder = ValueImageDecoder {
        execution,
        storage: ConstructorStorage::new(execution.account.as_ref()),
        home: destination.clone(),
        active: Vec::new(),
        geometry,
        byte_order: super::byte_order(execution, plan.target.as_ref()),
    };
    for (identity, entry) in plan.image_fields.iter().zip(entries) {
        let field = fields
            .iter()
            .find(|field| field.id == *identity)
            .ok_or(malformed())?;
        let layout_entry = plan
            .placement
            .layout()
            .entries
            .iter()
            .find(|layout| layout.field == entry.field())
            .ok_or(malformed())?;
        let schema = field_schema(
            execution,
            &geometry,
            field,
            entry.field(),
            layout_entry.member_identity,
        )?;
        // Fields up to 16 bytes decode into a stack scratch buffer to avoid a
        // metered `ByteSequenceStorage` allocation on every scalar or small field.
        if schema.byte_size <= 16 {
            let len = schema.byte_size as usize;
            let mut stack_buf = [0_u8; 16];
            crate::storage_materialization::decode_aggregate_field_into(
                plan.placement.layout(),
                &schema,
                decoder.byte_order,
                image,
                &mut stack_buf[..len],
            )
            .map_err(TerminalInterpretError::ValueImage)?;
            decoder.field(field, &stack_buf[..len], None)?;
        } else {
            let mut bytes = zeroed(schema.byte_size, execution.account.as_ref())?;
            crate::storage_materialization::decode_aggregate_field_into(
                plan.placement.layout(),
                &schema,
                decoder.byte_order,
                image,
                bytes.bytes_mut(),
            )
            .map_err(TerminalInterpretError::ValueImage)?;
            decoder.field(field, bytes.bytes(), None)?;
        }
    }
    Ok(decoder.storage)
}

pub(crate) fn restore_structure(
    execution: &TerminalExecution<'_>,
    target: Option<&terminal_psi::TargetLayoutInput>,
    ty: StructuralTypeId,
    image: &[u8],
    home: StructuralRuntimePlace,
) -> Result<ConstructorStorage, TerminalInterpretError> {
    let geometry = match target {
        Some(_) => ImageGeometry::new(execution, target)?,
        None => ImageGeometry::for_execution(execution),
    };
    let mut decoder = ValueImageDecoder {
        execution,
        storage: ConstructorStorage::new(execution.account.as_ref()),
        home,
        active: Vec::new(),
        geometry,
        byte_order: super::byte_order(execution, target),
    };
    decoder.structure(ty, image)?;
    Ok(decoder.storage)
}

struct ValueImageDecoder<'execution, 'program> {
    execution: &'execution TerminalExecution<'program>,
    storage: ConstructorStorage,
    home: StructuralRuntimePlace, // Mutated in place as recursion descends and pops segments.
    active: Vec<StructuralTypeId>, // Ancestor stack for cycle and depth-128 detection.
    geometry: ImageGeometry<'execution, 'program>,
    byte_order: ByteOrder,
}

pub(in crate::memory::providers) fn decode_scalar(
    scalar: ScalarType,
    bytes: &[u8],
    byte_order: ByteOrder,
) -> Result<TerminalScalarValue, TerminalInterpretError> {
    let width = terminal_semantics::reference_storage_byte_width(scalar).ok_or(malformed())?;
    if bytes.len() != usize::from(width) || bytes.len() > 16 {
        return Err(malformed());
    }
    let mut encoded = [0_u8; 16];
    let bits = match byte_order {
        ByteOrder::LittleEndian => {
            encoded[..bytes.len()].copy_from_slice(bytes);
            u128::from_le_bytes(encoded)
        }
        ByteOrder::BigEndian => {
            encoded[16 - bytes.len()..].copy_from_slice(bytes);
            u128::from_be_bytes(encoded)
        }
    };
    crate::storage::primitive_storage::encoding::decode(scalar, bits)
}

impl ValueImageDecoder<'_, '_> {
    fn field(
        &mut self,
        field: &StructuralFieldDeclaration,
        bytes: &[u8],
        case: Option<semantic_vocabulary::StructuralCaseId>,
    ) -> Result<(), TerminalInterpretError> {
        if let Some(carrier) = field.field_type.scalar_type() {
            let value = decode_scalar(carrier, bytes, self.byte_order)?;
            if !value.satisfies_field(&field.field_type) {
                return Err(malformed());
            }
            self.storage.stage_scalar_endpoint(
                &PrimitiveStorageEndpoint::ScalarField(match case {
                    Some(_) => {
                        StructuralScalarRuntimeField::case_payload(self.home.clone(), field.id)
                    }
                    None => StructuralScalarRuntimeField::member(self.home.clone(), field.id),
                }),
                value,
            )
        } else {
            if let Some(case) = case {
                self.home.path.push(StructuralPathSegment::Case(case));
            }
            self.home
                .path
                .push(StructuralPathSegment::Field(field.identity));
            self.structure(field.field_type.as_structural().ok_or(malformed())?, bytes)?;
            self.home.path.pop();
            if case.is_some() {
                self.home.path.pop();
            }
            Ok(())
        }
    }

    fn structure(
        &mut self,
        root: StructuralTypeId,
        bytes: &[u8],
    ) -> Result<(), TerminalInterpretError> {
        if self.active.contains(&root) || self.active.len() >= 128 {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "resident image has cyclic or excessive structural depth",
            ));
        }
        self.active.push(root);
        let types = self.execution.structural_types();
        let declaration = types.declaration(&root)?;
        let (size, alignment) = self.geometry.layout(root)?;
        if u64::try_from(bytes.len()).ok() != Some(size) {
            return Err(malformed());
        }
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(carrier) => {
                let value = decode_scalar(*carrier, bytes, self.byte_order)?;
                if declaration
                    .scalar_restriction
                    .as_ref()
                    .is_some_and(|restriction| !value.satisfies_field(restriction))
                {
                    return Err(malformed());
                }
                self.storage.stage_scalar_endpoint(
                    &PrimitiveStorageEndpoint::Scalar(self.home.clone()),
                    value,
                )?;
            }
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let (stride, _) = self.geometry.layout(*element)?;
                let stride = usize::try_from(stride).map_err(|_| malformed())?;
                if stride == 0 {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "resident zero-runtime elements require authored custody",
                    ));
                }
                let expected_count = usize::try_from(*length).map_err(|_| malformed())?;
                if expected_count.checked_mul(stride) != Some(bytes.len()) {
                    return Err(malformed());
                }
                if let Some(element_decl) = types.get(element)
                    && let StructuralTypeShape::PrimitiveScalar(carrier) = element_decl.shape
                {
                    let mut values = Vec::with_capacity(expected_count);
                    for chunk in bytes.chunks_exact(stride) {
                        let value = decode_scalar(carrier, chunk, self.byte_order)?;
                        if element_decl
                            .scalar_restriction
                            .as_ref()
                            .is_some_and(|restriction| !value.satisfies_field(restriction))
                        {
                            return Err(malformed());
                        }
                        values.push(value);
                    }
                    self.storage
                        .stage_array(self.execution, root, &values, &self.home)?;
                } else {
                    for element_index in 0..*length {
                        let start = usize::try_from(element_index)
                            .ok()
                            .and_then(|index| index.checked_mul(stride))
                            .ok_or(malformed())?;
                        let end = start.checked_add(stride).ok_or(malformed())?;
                        self.home
                            .path
                            .push(StructuralPathSegment::FixedIndex(element_index));
                        self.structure(*element, bytes.get(start..end).ok_or(malformed())?)?;
                        self.home.path.pop();
                    }
                }
            }
            StructuralTypeShape::Record { fields, storage } => {
                require_runtime_fields(&self.geometry, fields)?;
                let layout = record_layout(
                    self.execution,
                    &self.geometry,
                    root,
                    fields,
                    storage,
                    size,
                    alignment,
                )?;
                for field in fields {
                    let name = format!("field:{:?}", field.id);
                    let schema = field_schema(self.execution, &self.geometry, field, &name, None)?;
                    // Fields up to 16 bytes decode into a stack scratch buffer to avoid a
                    // metered `ByteSequenceStorage` allocation on every scalar or small field.
                    if schema.byte_size <= 16 {
                        let len = schema.byte_size as usize;
                        let mut stack_buf = [0_u8; 16];
                        crate::storage_materialization::decode_aggregate_field_into(
                            &layout,
                            &schema,
                            self.byte_order,
                            bytes,
                            &mut stack_buf[..len],
                        )
                        .map_err(TerminalInterpretError::ValueImage)?;
                        self.field(field, &stack_buf[..len], None)?;
                    } else {
                        let mut contents =
                            zeroed(schema.byte_size, self.execution.account.as_ref())?;
                        crate::storage_materialization::decode_aggregate_field_into(
                            &layout,
                            &schema,
                            self.byte_order,
                            bytes,
                            contents.bytes_mut(),
                        )
                        .map_err(TerminalInterpretError::ValueImage)?;
                        self.field(field, contents.bytes(), None)?;
                    }
                }
            }
            StructuralTypeShape::Sum { cases } => self.sum(root, &[], cases, bytes)?,
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                self.sum(root, fields, cases, bytes)?
            }
            StructuralTypeShape::Reference { .. } => {
                // A reference codec does not reconstruct custody from address bytes.
                self.storage.require_resident_reference(self.home.clone())?;
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "resident image is outside the retained schema reflection contract",
                ));
            }
        }
        self.active.pop();
        Ok(())
    }

    fn sum(
        &mut self,
        root: StructuralTypeId,
        common: &[StructuralFieldDeclaration],
        cases: &[terminal_psi::StructuralCaseDeclaration],
        bytes: &[u8],
    ) -> Result<(), TerminalInterpretError> {
        let layout = self.geometry.sum_layout(root)?;
        match layout.discriminant {
            layout_plans::SumDiscriminantEncoding::Tagged => {
                let case_position =
                    layout
                        .read_tag(bytes, self.byte_order)
                        .map_err(|error| match error {
                            layout_plans::TagImageError::UnknownCase => {
                                TerminalInterpretError::ContentTransformationMismatch(
                                    "resident image contains an invalid case tag",
                                )
                            }
                            layout_plans::TagImageError::InvalidPlacement => malformed(),
                        })?;
                let case = cases.get(case_position).ok_or(malformed())?;
                let case_offsets = layout
                    .case_field_offsets
                    .get(case_position)
                    .ok_or(malformed())?;
                self.storage.stage_case(self.home.clone(), root, case.id)?;
                self.sum_fields(common, &layout.common_field_offsets, bytes, None)?;
                self.sum_fields(&case.fields, case_offsets, bytes, Some(case.id))
            }
            layout_plans::SumDiscriminantEncoding::ZeroSentinel => {
                let width = usize::try_from(layout.storage.byte_size).map_err(|_| malformed())?;
                if !common.is_empty() || cases.len() != 2 || bytes.len() != width {
                    return Err(malformed());
                }
                let case_position = usize::from(!bytes.iter().all(|&byte| byte == 0));
                let case = cases.get(case_position).ok_or(malformed())?;
                self.storage.stage_case(self.home.clone(), root, case.id)?;
                if case_position == 1 {
                    let case_offsets = layout
                        .case_field_offsets
                        .get(case_position)
                        .ok_or(malformed())?;
                    self.sum_fields(&case.fields, case_offsets, bytes, Some(case.id))?;
                }
                Ok(())
            }
        }
    }

    fn sum_fields(
        &mut self,
        fields: &[StructuralFieldDeclaration],
        offsets: &[u64],
        bytes: &[u8],
        case: Option<semantic_vocabulary::StructuralCaseId>,
    ) -> Result<(), TerminalInterpretError> {
        require_runtime_fields(&self.geometry, fields)?;
        if fields.len() != offsets.len() {
            return Err(malformed());
        }
        for (field, offset) in fields.iter().zip(offsets) {
            let schema = field_schema(self.execution, &self.geometry, field, "", None)?;
            let start = usize::try_from(*offset).map_err(|_| malformed())?;
            let length = usize::try_from(schema.byte_size).map_err(|_| malformed())?;
            let end = start.checked_add(length).ok_or(malformed())?;
            self.field(field, bytes.get(start..end).ok_or(malformed())?, case)?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType};

    #[test]
    fn resident_payload_uses_the_selected_byte_order() {
        let carrier = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 24).unwrap());
        for (order, bytes, expected) in [
            (ByteOrder::LittleEndian, [0xc3, 0xb2, 0xa1], 0xa1b2c3),
            (ByteOrder::BigEndian, [0xa1, 0xb2, 0xc3], 0xa1b2c3),
            (ByteOrder::BigEndian, [0xc3, 0xb2, 0xa1], 0xc3b2a1),
        ] {
            let value = decode_scalar(carrier, &bytes, order).unwrap();
            assert_eq!(
                crate::storage::primitive_storage::encoding::encode(carrier, value).unwrap(),
                expected
            );
            assert!(decode_scalar(carrier, &bytes[..2], order).is_err());
        }
    }

    #[test]
    fn restore_structure_enforces_scalar_and_field_restrictions_across_scalars_arrays_and_records()
    {
        use crate::engine::calls::frames::tests::empty_program;
        use semantic_vocabulary::{BoundedIntegerType, IntegerValue, StructuralFieldId};
        use terminal_psi::{
            ArrayExtent, BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
            StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
        };

        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let bounded = StructuralFieldType::BoundedInteger(Box::new(
            BoundedIntegerType::new(
                u8_type,
                IntegerValue::Unsigned(1),
                IntegerValue::Unsigned(10),
            )
            .unwrap(),
        ));
        let restricted_scalar_id = StructuralTypeId::new(10).unwrap();
        let restricted_array_id = StructuralTypeId::new(11).unwrap();
        let restricted_record_id = StructuralTypeId::new(12).unwrap();

        let make_decl = |id, shape, scalar_restriction| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id,
            identity: Default::default(),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction,
            requires: Vec::new(),
        };

        let mut program = empty_program();
        let module = std::sync::Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut();
        module.types.structural_types.push(make_decl(
            restricted_scalar_id,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u8_type)),
            Some(bounded.clone()),
        ));
        module.types.structural_types.push(make_decl(
            restricted_array_id,
            StructuralTypeShape::FixedArray {
                element: restricted_scalar_id,
                length: ArrayExtent::Literal(2),
            },
            None,
        ));
        module.types.structural_types.push(make_decl(
            restricted_record_id,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: Default::default(),
                    field_type: bounded,
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
            None,
        ));

        let execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let home = StructuralRuntimePlace {
            opaque_identity: 1,
            path: Vec::new(),
        };

        assert!(
            restore_structure(&execution, None, restricted_scalar_id, &[5], home.clone()).is_ok()
        );
        assert!(
            restore_structure(&execution, None, restricted_scalar_id, &[0], home.clone()).is_err()
        );
        assert!(
            restore_structure(&execution, None, restricted_scalar_id, &[11], home.clone()).is_err()
        );

        assert!(
            restore_structure(
                &execution,
                None,
                restricted_array_id,
                &[1, 10],
                home.clone()
            )
            .is_ok()
        );
        assert!(
            restore_structure(
                &execution,
                None,
                restricted_array_id,
                &[1, 11],
                home.clone()
            )
            .is_err()
        );
        assert!(
            restore_structure(
                &execution,
                None,
                restricted_array_id,
                &[1, 2, 3],
                home.clone()
            )
            .is_err()
        );

        assert!(
            restore_structure(&execution, None, restricted_record_id, &[10], home.clone()).is_ok()
        );
        assert!(restore_structure(&execution, None, restricted_record_id, &[0], home).is_err());
    }
}
