// Decodes materialized byte images back into staged `ConstructorStorage`
// according to structural type geometry.

use super::geometry::ImageGeometry;
use super::{field_schema, record_layout, require_runtime_fields, zeroed};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::byte_arrays::byte_array_length;
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::flat_ordered_map::FlatOrderedMap;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::record::storage::ConstructorStorage;
use layout_plans::{AggregateFieldSchema, ByteOrder, ConventionalSumGeometry, LayoutPlanReport};
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use std::sync::Arc;
use terminal_psi::{StructuralFieldDeclaration, StructuralPathSegment, StructuralTypeShape};

pub(crate) fn restore_structure(
    execution: &TerminalExecution<'_>,
    target: Option<&terminal_psi::TargetLayoutInput>,
    type_id: StructuralTypeId,
    image: &[u8],
    home: StructuralRuntimePlace,
) -> Result<ConstructorStorage, TerminalInterpretError> {
    let mut storage = ConstructorStorage::new(execution.account.as_ref());
    restore_structure_into(execution, target, type_id, image, home, &mut storage)?;
    Ok(storage)
}

pub(crate) fn restore_structure_into(
    execution: &TerminalExecution<'_>,
    target: Option<&terminal_psi::TargetLayoutInput>,
    type_id: StructuralTypeId,
    image: &[u8],
    home: StructuralRuntimePlace,
    storage: &mut ConstructorStorage,
) -> Result<(), TerminalInterpretError> {
    let geometry = match target {
        Some(_) => ImageGeometry::new(execution, target)?,
        None => ImageGeometry::for_execution(execution),
    };
    DecodePlans::default().decode(
        geometry,
        type_id,
        image,
        home,
        Some(storage),
        super::byte_order(execution, target),
    )
}

// Keep the cache local to one program and carrier layout. Explicit target
// overrides above always get their own plans.
#[derive(Default)]
pub(in crate::memory::providers) struct DecodePlans {
    sizes: FlatOrderedMap<StructuralTypeId, (u64, u64)>,
    declared_zero_arrays: FlatOrderedMap<StructuralTypeId, bool>,
    records: FlatOrderedMap<StructuralTypeId, Arc<RecordPlan>>,
    sums: FlatOrderedMap<StructuralTypeId, Arc<ConventionalSumGeometry>>,
}

struct RecordPlan {
    layout: LayoutPlanReport,
    schemas: Arc<[AggregateFieldSchema]>,
}

impl DecodePlans {
    pub(in crate::memory::providers) fn decode(
        &mut self,
        geometry: ImageGeometry<'_, '_>,
        type_id: StructuralTypeId,
        image: &[u8],
        home: StructuralRuntimePlace,
        storage: Option<&mut ConstructorStorage>,
        byte_order: ByteOrder,
    ) -> Result<(), TerminalInterpretError> {
        ValueImageDecoder {
            execution: geometry.execution,
            storage,
            plans: self,
            home,
            active: Vec::new(),
            geometry,
            byte_order,
        }
        .structure(type_id, image)
    }
}

struct ValueImageDecoder<'execution, 'program, 'storage> {
    execution: &'execution TerminalExecution<'program>,
    storage: Option<&'storage mut ConstructorStorage>,
    plans: &'storage mut DecodePlans,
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

impl ValueImageDecoder<'_, '_, '_> {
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
            let Some(storage) = &mut self.storage else {
                return Ok(());
            };
            storage.stage_scalar_endpoint(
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

    fn use_declared_zeroes(&mut self, root: StructuralTypeId) -> bool {
        if let Some(eligible) = self.plans.declared_zero_arrays.get(&root) {
            return *eligible;
        }
        let eligible = terminal_semantics::zeroed_structural_storage(
            self.execution.structural_types().values(), root, &[],
        ).is_some_and(|storage| {
            matches!(storage.arrays.as_slice(), [array] if array.path.is_empty() && array.array_type == root)
        });
        self.plans.declared_zero_arrays.insert(root, eligible);
        eligible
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
        let (size, alignment) = match self.plans.sizes.get(&root) {
            Some(size) => *size,
            None => {
                let size = self.geometry.layout(root)?;
                self.plans.sizes.insert(root, size);
                size
            }
        };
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
                if let Some(storage) = &mut self.storage {
                    storage.stage_scalar_endpoint(
                        &PrimitiveStorageEndpoint::Scalar(self.home.clone()),
                        value,
                    )?;
                }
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
                if expected_count != 0
                    && stride == 1
                    && byte_array_length(&types, root) == Some(*length)
                    && types.declaration(element)?.scalar_restriction.is_none()
                {
                    // Every bit pattern is valid for unrestricted u8.
                    if let Some(storage) = &mut self.storage {
                        storage.stage_byte_array(
                            self.home.clone(),
                            root,
                            ByteSequenceStorage::copy(bytes, self.execution.account.as_ref())?,
                        )?;
                    }
                } else if expected_count > 1
                    && bytes.iter().all(|byte| *byte == 0)
                    && (self.storage.is_none() || self.use_declared_zeroes(root))
                {
                    // Validate one identical element before using the ordinary
                    // lazy zeroed-array backing for a nested resident array.
                    let destination = self.storage.take();
                    let validation = self.structure(*element, &bytes[..stride]);
                    self.storage = destination;
                    validation?;
                    if let Some(storage) = &mut self.storage {
                        storage.stage_zeroed_elements(self.home.clone(), root)?;
                    }
                } else if let Some(element_decl) = types.get(element)
                    && let StructuralTypeShape::PrimitiveScalar(carrier) = element_decl.shape
                {
                    let mut values = self
                        .storage
                        .as_ref()
                        .map(|_| Vec::with_capacity(expected_count));
                    for chunk in bytes.chunks_exact(stride) {
                        let value = decode_scalar(carrier, chunk, self.byte_order)?;
                        if element_decl
                            .scalar_restriction
                            .as_ref()
                            .is_some_and(|restriction| !value.satisfies_field(restriction))
                        {
                            return Err(malformed());
                        }
                        if let Some(values) = &mut values {
                            values.push(value);
                        }
                    }
                    if let (Some(storage), Some(values)) = (&mut self.storage, values) {
                        storage.stage_array(self.execution, root, &values, &self.home)?;
                    }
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
                let plan = match self.plans.records.get(&root) {
                    Some(plan) => Arc::clone(plan),
                    None => {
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
                        let schemas = fields
                            .iter()
                            .map(|field| {
                                let name = format!("field:{:?}", field.id);
                                field_schema(self.execution, &self.geometry, field, &name, None)
                            })
                            .collect::<Result<_, _>>()?;
                        let plan = Arc::new(RecordPlan { layout, schemas });
                        self.plans.records.insert(root, Arc::clone(&plan));
                        plan
                    }
                };
                for (field, schema) in fields.iter().zip(plan.schemas.iter()) {
                    // Fields up to 16 bytes decode into a stack scratch buffer to avoid a
                    // metered `ByteSequenceStorage` allocation on every scalar or small field.
                    if schema.byte_size <= 16 {
                        let len = schema.byte_size as usize;
                        let mut stack_buf = [0_u8; 16];
                        crate::storage_materialization::decode_aggregate_field_into(
                            &plan.layout,
                            schema,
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
                            &plan.layout,
                            schema,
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
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "resident pointer slot has no retained reference",
                ));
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
        let layout = match self.plans.sums.get(&root) {
            Some(layout) => Arc::clone(layout),
            None => {
                let layout = Arc::new(self.geometry.sum_layout(root)?);
                self.plans.sums.insert(root, Arc::clone(&layout));
                layout
            }
        };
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
                if let Some(storage) = &mut self.storage {
                    storage.stage_case(self.home.clone(), root, case.id)?;
                }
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
                if let Some(storage) = &mut self.storage {
                    storage.stage_case(self.home.clone(), root, case.id)?;
                }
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

    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{BoundedIntegerType, IntegerValue, StructuralFieldId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralRecordStorage, StructuralTypeDeclaration,
    };

    fn make_decl(
        id: StructuralTypeId,
        shape: StructuralTypeShape,
        scalar_restriction: Option<StructuralFieldType>,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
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
        }
    }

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
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let bounded = StructuralFieldType::BoundedInteger(std::sync::Arc::new(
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
        let mut plans = DecodePlans::default();
        let geometry = ImageGeometry::for_execution(&execution);
        let order = super::super::byte_order(&execution, None);
        plans
            .decode(
                geometry,
                restricted_record_id,
                &[10],
                home.clone(),
                None,
                order,
            )
            .unwrap();
        let original = Arc::clone(plans.records.get(&restricted_record_id).unwrap());
        assert!(
            plans
                .decode(
                    geometry,
                    restricted_record_id,
                    &[0],
                    home.clone(),
                    None,
                    order
                )
                .is_err()
        );
        let mut stored = ConstructorStorage::new(None);
        plans
            .decode(
                geometry,
                restricted_record_id,
                &[6],
                home.clone(),
                Some(&mut stored),
                order,
            )
            .unwrap();
        assert!(Arc::ptr_eq(
            &original,
            plans.records.get(&restricted_record_id).unwrap()
        ));
        assert!(
            restore_structure(&execution, None, restricted_array_id, &[0, 0], home.clone())
                .is_err()
        );
        assert!(restore_structure(&execution, None, restricted_record_id, &[0], home).is_err());
    }

    #[test]
    fn image_arrays_use_byte_storage_and_lazy_zeroed_records() {
        let byte = StructuralTypeId::new(10).unwrap();
        let bytes = StructuralTypeId::new(11).unwrap();
        let record = StructuralTypeId::new(12).unwrap();
        let array = StructuralTypeId::new(13).unwrap();
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let carrier = ScalarType::Integer(u8_type);
        let mut program = empty_program();
        let types = &mut Arc::get_mut(&mut program)
            .unwrap()
            .fixture_module_mut()
            .types
            .structural_types;
        types.push(make_decl(
            byte,
            StructuralTypeShape::PrimitiveScalar(carrier),
            None,
        ));
        types.push(make_decl(
            bytes,
            StructuralTypeShape::FixedArray {
                element: byte,
                length: ArrayExtent::Literal(2),
            },
            None,
        ));
        types.push(make_decl(
            record,
            StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: Default::default(),
                    field_type: StructuralFieldType::Scalar(carrier),
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: StructuralRecordStorage::Packed,
            },
            None,
        ));
        types.push(make_decl(
            array,
            StructuralTypeShape::FixedArray {
                element: record,
                length: ArrayExtent::Literal(128),
            },
            None,
        ));
        let mut execution = TerminalExecution::start_with_program(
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

        let bytes_home = StructuralRuntimePlace {
            opaque_identity: 2,
            path: Vec::new(),
        };
        restore_structure(&execution, None, bytes, &[0, 255], bytes_home.clone())
            .unwrap()
            .into_detached()
            .unwrap()
            .install(&mut execution)
            .unwrap();
        let stored = execution.structural_byte_storage.get(&bytes_home).unwrap();
        assert_eq!(stored.read(0).unwrap(), 0);
        assert_eq!(stored.read(1).unwrap(), 255);
        let storage = restore_structure(&execution, None, array, &[0; 128], home.clone()).unwrap();
        storage
            .into_detached()
            .unwrap()
            .install(&mut execution)
            .unwrap();
        assert!(execution.structural_scalar_fields.is_empty());
        let mut selected = home;
        selected.path.push(StructuralPathSegment::FixedIndex(127));
        let field =
            StructuralScalarRuntimeField::member(selected, StructuralFieldId::new(1).unwrap());
        assert_eq!(
            execution.scalar_field_contents(&field).unwrap(),
            TerminalScalarValue::zero(ScalarType::Integer(u8_type))
        );
    }
}
