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
            self.storage.stage_scalar_endpoint(
                &PrimitiveStorageEndpoint::ScalarField(match case {
                    Some(_) => {
                        StructuralScalarRuntimeField::case_payload(self.home.clone(), field.id)
                    }
                    None => StructuralScalarRuntimeField::member(self.home.clone(), field.id),
                }),
                decode_scalar(carrier, bytes, self.byte_order)?,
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
                self.storage.stage_scalar_endpoint(
                    &PrimitiveStorageEndpoint::Scalar(self.home.clone()),
                    decode_scalar(*carrier, bytes, self.byte_order)?,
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
                if let Some(StructuralTypeShape::PrimitiveScalar(carrier)) =
                    types.get(element).map(|row| &row.shape)
                {
                    let mut values = Vec::with_capacity(bytes.len() / stride);
                    for chunk in bytes.chunks_exact(stride) {
                        values.push(decode_scalar(*carrier, chunk, self.byte_order)?);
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
                self.storage.stage_case(self.home.clone(), root, case.id)?;
                self.sum_fields(common, &layout.common_field_offsets, bytes, None)?;
                self.sum_fields(
                    &case.fields,
                    &layout.case_field_offsets[case_position],
                    bytes,
                    Some(case.id),
                )
            }
            layout_plans::SumDiscriminantEncoding::ZeroSentinel => {
                let width = usize::try_from(layout.storage.byte_size).map_err(|_| malformed())?;
                let slice = bytes.get(..width).ok_or(malformed())?;
                let case_position = usize::from(!slice.iter().all(|&byte| byte == 0));
                let case = cases.get(case_position).ok_or(malformed())?;
                self.storage.stage_case(self.home.clone(), root, case.id)?;
                if case_position == 1 {
                    self.sum_fields(
                        &case.fields,
                        &layout.case_field_offsets[case_position],
                        bytes,
                        Some(case.id),
                    )?;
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
}
