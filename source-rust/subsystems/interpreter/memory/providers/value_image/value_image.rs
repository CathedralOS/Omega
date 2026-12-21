// Value-image materialization and reflection for provider-backed residents.
//
// When an owned guest value is placed into provider storage (or written into a
// resident structural field), we walk its live interpreter storage and pack its
// scalars, arrays, records, and sums into a flat byte buffer according to the
// target's byte order and layout plan. `decoding` reverses that walk when a
// resident is read or extracted back into staged `ConstructorStorage`, and
// `geometry` supplies the target carrier sizes (pointers, descriptors, case tags)
// shared by both directions.
//
// Every byte buffer we allocate goes through `ByteSequenceStorage` under the
// invocation's storage account so oversized images fail cleanly against the
// caller's live-storage budget. Carried references occupy zeroed pointer-sized
// slots in the byte image; their actual runtime referents stay in
// `StagedOwnedValue.storage.references` and are reattached on extraction.

// Scope boundary: this module only reflects runtime-represented shapes
// (primitives, literal-length fixed arrays, packed/authored records, sums, and
// carried reference slots). Erased fields, zero-sized structural fields, and
// non-reflected shapes are refused upfront unless an authored custody agreement
// handles them outside the image codec.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::engine::execution::TerminalExecution;
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use build_model::accounting::EvaluationInvocationAccount;
use layout_plans::{
    AggregateFieldSchema, AggregateFieldValue, ByteOrder, LayoutFieldEntryReport,
    LayoutPlacementReport, LayoutPlanReport,
};
use semantic_vocabulary::{AuthoredFieldStorage, ScalarType, StructuralTypeId};
use terminal_psi::{
    StructuralArgument, StructuralFieldDeclaration, StructuralPathSegment, StructuralRecordStorage,
    StructuralTypeShape, TerminalAccessLifecyclePlan,
};

pub(crate) mod decoding;
pub(crate) mod geometry;

pub(crate) use decoding::restore;
use geometry::ImageGeometry;

pub(super) fn byte_order(
    execution: &TerminalExecution<'_>,
    target: Option<&terminal_psi::TargetLayoutInput>,
) -> ByteOrder {
    let little_endian = target.map(|input| input.little_endian).or_else(|| {
        execution
            .program
            .target_layouts
            .as_ref()
            .map(|layout| layout.target_facts().little_endian)
    });
    match little_endian {
        Some(false) => ByteOrder::BigEndian,
        _ => ByteOrder::LittleEndian,
    }
}

pub(crate) fn prepare(
    execution: &TerminalExecution<'_>,
    plan: &TerminalAccessLifecyclePlan,
    source: &StructuralArgument,
) -> Result<ByteSequenceStorage, TerminalInterpretError> {
    let value = execution.resolve_live_projection(source.place, &source.path, source.access)?;
    if source.access != terminal_psi::StructuralAccess::Owned
        || value.structural_type != plan.schema
    {
        return Err(TerminalInterpretError::ContentTransformationMismatch(
            "placement image requires its exact owned schema value",
        ));
    }
    let types = execution.structural_types();
    let Some(StructuralTypeShape::Record { fields, .. }) = types
        .get(&plan.schema)
        .map(|declaration| &declaration.shape)
    else {
        return Err(malformed());
    };
    let byte_order = byte_order(execution, plan.target.as_ref());
    let geometry = ImageGeometry::new(execution, plan.target.as_ref())?;
    require_runtime_fields(&geometry, fields)?;
    let mut reader = ValueImageReader {
        execution,
        source,
        byte_order,
        path: source.path.clone(),
        active: Vec::new(),
        geometry,
    };
    let mut schemas = Vec::with_capacity(plan.image_fields.len());
    let mut values = Vec::with_capacity(plan.image_fields.len());
    let entries = plan.placement.access().plan().entries();
    if entries.len() != plan.image_fields.len() {
        return Err(malformed());
    }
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
        let (schema, value) = reader.field(field, entry.field(), layout_entry.member_identity)?;
        schemas.push(schema);
        values.push(value);
    }
    materialize(
        plan.placement.layout(),
        &schemas,
        &values,
        byte_order,
        execution.account.as_ref(),
    )
}

pub(super) fn prepare_structure(
    execution: &TerminalExecution<'_>,
    target: Option<&terminal_psi::TargetLayoutInput>,
    source: &StructuralArgument,
    ty: StructuralTypeId,
) -> Result<ByteSequenceStorage, TerminalInterpretError> {
    let value = execution.resolve_live_projection(source.place, &source.path, source.access)?;
    if source.access != terminal_psi::StructuralAccess::Owned || value.structural_type != ty {
        return Err(malformed());
    }
    ValueImageReader {
        execution,
        source,
        byte_order: byte_order(execution, target),
        path: source.path.clone(),
        active: Vec::new(),
        geometry: ImageGeometry::new(execution, target)?,
    }
    .structure(ty)
}

struct ValueImageReader<'execution, 'program, 'source> {
    execution: &'execution TerminalExecution<'program>,
    source: &'source StructuralArgument,
    byte_order: ByteOrder,
    path: Vec<StructuralPathSegment>, // Current projection from `source.place`; pushed/popped during recursion.
    active: Vec<StructuralTypeId>,    // Ancestor stack for cycle and depth-128 detection.
    geometry: ImageGeometry<'execution, 'program>,
}

impl ValueImageReader<'_, '_, '_> {
    fn scalar(&self, scalar: ScalarType) -> Result<ByteSequenceStorage, TerminalInterpretError> {
        let value = self
            .execution
            .read_primitive_place(self.source.place, &self.path, scalar)?;
        let bits = crate::storage::primitive_storage::encoding::encode(scalar, value)?;
        let width = usize::from(
            terminal_semantics::reference_storage_byte_width(scalar).ok_or(malformed())?,
        );
        if width > 16 {
            return Err(malformed());
        }
        let encoded = match self.byte_order {
            ByteOrder::LittleEndian => bits.to_le_bytes(),
            ByteOrder::BigEndian => bits.to_be_bytes(),
        };
        let bytes = match self.byte_order {
            ByteOrder::LittleEndian => &encoded[..width],
            ByteOrder::BigEndian => &encoded[16 - width..],
        };
        ByteSequenceStorage::copy(bytes, self.execution.account.as_ref())
    }

    fn field(
        &mut self,
        field: &StructuralFieldDeclaration,
        name: &str,
        member_identity: Option<u64>,
    ) -> Result<
        (
            AggregateFieldSchema,
            AggregateFieldValue<ByteSequenceStorage>,
        ),
        TerminalInterpretError,
    > {
        let schema = field_schema(self.execution, &self.geometry, field, name, member_identity)?;
        self.path.push(StructuralPathSegment::Field(field.identity));
        let bytes = match field.field_type.scalar_type() {
            Some(scalar) => self.scalar(scalar),
            None => self.structure(field.field_type.as_structural().ok_or(malformed())?),
        }?;
        self.path.pop();
        let value = AggregateFieldValue::from_storage(name, bytes)
            .map_err(TerminalInterpretError::ValueImage)?;
        Ok((schema, value))
    }

    fn structure(
        &mut self,
        root: StructuralTypeId,
    ) -> Result<ByteSequenceStorage, TerminalInterpretError> {
        if self.active.contains(&root) || self.active.len() >= 128 {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "owned image has cyclic or excessive structural depth",
            ));
        }
        self.active.push(root);
        let types = self.execution.structural_types();
        let declaration = types.declaration(&root)?;
        let (size, alignment) = self.geometry.layout(root)?;
        let result = match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => self.scalar(*scalar),
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } => {
                let (stride, _) = self.geometry.layout(*element)?;
                if stride == 0 {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "resident zero-runtime elements require authored custody",
                    ));
                }
                if length.checked_mul(stride) != Some(size) {
                    return Err(malformed());
                }
                let mut bytes = zeroed(size, self.execution.account.as_ref())?;
                for index in 0..*length {
                    self.path.push(StructuralPathSegment::FixedIndex(index));
                    let element = self.structure(*element)?;
                    self.path.pop();
                    let start = usize::try_from(index.checked_mul(stride).ok_or(malformed())?)
                        .map_err(|_| malformed())?;
                    let end = start
                        .checked_add(element.bytes().len())
                        .ok_or(malformed())?;
                    bytes
                        .bytes_mut()
                        .get_mut(start..end)
                        .ok_or(malformed())?
                        .copy_from_slice(element.bytes());
                }
                Ok(bytes)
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
                let mut schemas = Vec::with_capacity(fields.len());
                let mut values = Vec::with_capacity(fields.len());
                for field in fields {
                    let name = format!("field:{:?}", field.id);
                    let (schema, value) = self.field(field, &name, None)?;
                    schemas.push(schema);
                    values.push(value);
                }
                materialize(
                    &layout,
                    &schemas,
                    &values,
                    self.byte_order,
                    self.execution.account.as_ref(),
                )
            }
            StructuralTypeShape::Sum { cases } => self.sum(root, &[], cases),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => self.sum(root, fields, cases),
            StructuralTypeShape::Reference { .. } => {
                // Carried references are retained in `StagedOwnedValue.storage.references`
                // and forwarded on extraction; occupy their pointer-sized slot in the image.
                zeroed(size, self.execution.account.as_ref())
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {
                Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "owned image shape is outside the retained schema reflection contract",
                ))
            }
        };
        self.active.pop();
        result
    }

    fn sum(
        &mut self,
        root: StructuralTypeId,
        common: &[StructuralFieldDeclaration],
        cases: &[terminal_psi::StructuralCaseDeclaration],
    ) -> Result<ByteSequenceStorage, TerminalInterpretError> {
        let layout = self.geometry.sum_layout(root)?;
        let selected = self.execution.resolve_live_projection(
            self.source.place,
            &self.path,
            self.source.access,
        )?;
        let contents =
            self.execution
                .require_case(&crate::boundary::values::StructuralRuntimePlace::from(
                    &selected,
                ))?;
        if contents.structural_type != root {
            return Err(malformed());
        }
        let case_position = cases
            .iter()
            .position(|case| case.id == contents.case)
            .ok_or(malformed())?;
        let case = &cases[case_position];
        let mut bytes = zeroed(layout.storage.byte_size, self.execution.account.as_ref())?;
        match layout.discriminant {
            layout_plans::SumDiscriminantEncoding::Tagged => {
                let case_offsets = layout
                    .case_field_offsets
                    .get(case_position)
                    .ok_or(malformed())?;
                layout
                    .write_tag(bytes.bytes_mut(), self.byte_order, case_position)
                    .map_err(|_| malformed())?;
                self.sum_fields(common, &layout.common_field_offsets, &mut bytes)?;
                self.path.push(StructuralPathSegment::Case(case.id));
                self.sum_fields(&case.fields, case_offsets, &mut bytes)?;
                self.path.pop();
            }
            layout_plans::SumDiscriminantEncoding::ZeroSentinel => {
                if !common.is_empty() || cases.len() != 2 || case_position > 1 {
                    return Err(malformed());
                }
                if case_position == 1 {
                    let case_offsets = layout
                        .case_field_offsets
                        .get(case_position)
                        .ok_or(malformed())?;
                    self.path.push(StructuralPathSegment::Case(case.id));
                    self.sum_fields(&case.fields, case_offsets, &mut bytes)?;
                    self.path.pop();
                    if bytes.bytes().iter().all(|&byte| byte == 0) {
                        return Err(malformed());
                    }
                }
            }
        }
        Ok(bytes)
    }

    fn sum_fields(
        &mut self,
        fields: &[StructuralFieldDeclaration],
        offsets: &[u64],
        bytes: &mut ByteSequenceStorage,
    ) -> Result<(), TerminalInterpretError> {
        require_runtime_fields(&self.geometry, fields)?;
        if fields.len() != offsets.len() {
            return Err(malformed());
        }
        for (field, offset) in fields.iter().zip(offsets) {
            self.path.push(StructuralPathSegment::Field(field.identity));
            let value = match field.field_type.scalar_type() {
                Some(scalar) => self.scalar(scalar),
                None => self.structure(field.field_type.as_structural().ok_or(malformed())?),
            }?;
            self.path.pop();
            let start = usize::try_from(*offset).map_err(|_| malformed())?;
            let end = start.checked_add(value.bytes().len()).ok_or(malformed())?;
            bytes
                .bytes_mut()
                .get_mut(start..end)
                .ok_or(malformed())?
                .copy_from_slice(value.bytes());
        }
        Ok(())
    }
}

fn field_schema(
    execution: &TerminalExecution<'_>,
    geometry: &ImageGeometry<'_, '_>,
    field: &StructuralFieldDeclaration,
    name: &str,
    member_identity: Option<u64>,
) -> Result<AggregateFieldSchema, TerminalInterpretError> {
    let types = execution.structural_types();
    let size = match field.field_type.scalar_type() {
        Some(scalar) => terminal_semantics::reference_storage_byte_width(scalar).map(u64::from),
        None => Some(
            geometry
                .layout(field.field_type.as_structural().ok_or(malformed())?)?
                .0,
        ),
    }
    .ok_or(malformed())?;
    let repeated =
        field
            .field_type
            .as_structural()
            .and_then(|child| match types.get(&child)?.shape {
                StructuralTypeShape::FixedArray {
                    element,
                    length: terminal_psi::ArrayExtent::Literal(length),
                } => {
                    let (size, alignment) = geometry.layout(element).ok()?;
                    Some((size, alignment, length))
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => None,
            });
    match (repeated, member_identity) {
        (Some((size, alignment, count)), Some(identity)) => {
            AggregateFieldSchema::new_repeated_numbered(name, identity, size, alignment, count)
        }
        (Some((size, alignment, count)), None) => {
            AggregateFieldSchema::new_repeated(name, size, alignment, count)
        }
        (None, Some(identity)) => AggregateFieldSchema::new_numbered(name, identity, size),
        (None, None) => AggregateFieldSchema::new(name, size),
    }
    .map_err(TerminalInterpretError::ValueImage)
}

fn record_layout(
    execution: &TerminalExecution<'_>,
    geometry: &ImageGeometry<'_, '_>,
    root: StructuralTypeId,
    fields: &[StructuralFieldDeclaration],
    storage: &StructuralRecordStorage,
    size: u64,
    alignment: u64,
) -> Result<LayoutPlanReport, TerminalInterpretError> {
    let types = execution.structural_types();
    let mut layout = LayoutPlanReport {
        schema_report_fingerprint: 0,
        entries: Vec::with_capacity(fields.len()),
        offsets: None,
        size: Some(size),
        align: alignment,
    };
    for field in fields {
        let name = format!("field:{:?}", field.id);
        match (storage, &field.storage) {
            (StructuralRecordStorage::Packed, _) => {
                let region = geometry
                    .region(root, &[StructuralPathSegment::Field(field.identity)])
                    .ok_or(malformed())?;
                layout.entries.push(LayoutFieldEntryReport {
                    field: name,
                    member_identity: None,
                    placement: LayoutPlacementReport::At {
                        offset: region.byte_offset,
                    },
                });
            }
            (
                StructuralRecordStorage::Authored(_),
                Some(AuthoredFieldStorage::Fragmented(fragments)),
            ) => {
                for fragment in fragments.fragments() {
                    layout.entries.push(LayoutFieldEntryReport {
                        field: name.clone(),
                        member_identity: None,
                        placement: LayoutPlacementReport::Bits {
                            container: fragment.container_byte_offset,
                            container_width: fragment.container_width_bits,
                            destination_lsb: fragment.destination_lsb,
                            source_lsb: fragment.source_lsb,
                            width: fragment.width,
                        },
                    });
                }
            }
            (
                StructuralRecordStorage::Authored(_),
                Some(AuthoredFieldStorage::Repeated {
                    byte_offset,
                    element_stride,
                }),
            ) => {
                let child = field
                    .field_type
                    .as_structural()
                    .and_then(|child| types.get(&child))
                    .ok_or(malformed())?;
                let StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(length),
                    ..
                } = child.shape
                else {
                    return Err(malformed());
                };
                for index in 0..length {
                    let offset = byte_offset
                        .checked_add(index.checked_mul(*element_stride).ok_or(malformed())?)
                        .ok_or(malformed())?;
                    layout.entries.push(LayoutFieldEntryReport {
                        field: name.clone(),
                        member_identity: None,
                        placement: LayoutPlacementReport::At { offset },
                    });
                }
            }
            (StructuralRecordStorage::Authored(_), Some(placement)) => {
                layout.entries.push(LayoutFieldEntryReport {
                    field: name,
                    member_identity: None,
                    placement: LayoutPlacementReport::At {
                        offset: placement.byte_offset().ok_or(malformed())?,
                    },
                });
            }
            _ => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "owned image record has no resolved storage recipe",
                ));
            }
        }
    }
    Ok(layout)
}

fn require_runtime_fields(
    geometry: &ImageGeometry<'_, '_>,
    fields: &[StructuralFieldDeclaration],
) -> Result<(), TerminalInterpretError> {
    for field in fields {
        if field.relevance.is_erased()
            || field
                .field_type
                .as_structural()
                .map(|child| geometry.layout(child))
                .transpose()?
                .is_some_and(|(size, _)| size == 0)
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "placement with non-runtime fields requires an authored custody agreement",
            ));
        }
    }
    Ok(())
}

fn zeroed(
    size: u64,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<ByteSequenceStorage, TerminalInterpretError> {
    let length = usize::try_from(size).map_err(|_| malformed())?;
    ByteSequenceStorage::zeroed(length, account)
}

fn materialize(
    layout: &LayoutPlanReport,
    schemas: &[AggregateFieldSchema],
    values: &[AggregateFieldValue<ByteSequenceStorage>],
    byte_order: ByteOrder,
    account: Option<&EvaluationInvocationAccount>,
) -> Result<ByteSequenceStorage, TerminalInterpretError> {
    let mut bytes = zeroed(layout.size.ok_or(malformed())?, account)?;
    crate::storage_materialization::stage_aggregate_layout(
        layout,
        schemas,
        values,
        byte_order,
        bytes.bytes_mut(),
    )
    .map_err(TerminalInterpretError::ValueImage)?;
    Ok(bytes)
}
