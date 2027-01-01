// We classify Terminal structural types into target ABI `ValueClass`es by walking scalar leaves over the native geometry owned by `terminal_layout`.

use crate::terminal_layout::{
    NativeGeometry, StructuralLayoutResolver, checked_align_up_u32, scalar_shape,
};
use crate::{CallingPolicy, SystemVEightbyteClass, ValueClass, ValueShape};
use semantic_vocabulary::{ScalarType, StructuralTypeId};
use terminal_psi::{ByteSequenceCarrier, StructuralFieldType, StructuralTypeShape};

#[derive(Debug, PartialEq, Eq)]
pub struct InvalidStructuralShape;

pub fn classified_boundary_shape(
    structural_type: StructuralTypeId,
    geometry: &NativeGeometry<'_>,
    policy: CallingPolicy,
) -> Result<ValueShape, InvalidStructuralShape> {
    let layouts = &geometry.resolver;
    let declaration = layouts
        .declaration(structural_type)
        .map_err(|_| InvalidStructuralShape)?;
    let referent = layouts
        .shape(structural_type)
        .map_err(|_| InvalidStructuralShape)?;
    let class = match &declaration.shape {
        terminal_psi::record_or_fixed_array_shape_pattern!()
        | StructuralTypeShape::TargetSum {
            storage: terminal_psi::StructuralSumStorage::Resolved(_),
            ..
        } => {
            let mut classifier = LeafClassifier::new(referent, policy);
            collect_scalar_leaves(structural_type, 0, layouts, &mut classifier, 0, None)?;
            classifier.finish().map_err(|_| InvalidStructuralShape)?
        }
        StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        | StructuralTypeShape::ElementView { .. } => referent.class,
        terminal_psi::StructuralTypeShape::Opaque
        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
        | terminal_psi::StructuralTypeShape::ByteSequence(_)
        | terminal_psi::StructuralTypeShape::Sum { .. }
        | terminal_psi::StructuralTypeShape::Mixed { .. }
        | terminal_psi::StructuralTypeShape::TargetSum { .. }
        | terminal_psi::StructuralTypeShape::AtomicCell(_)
        | terminal_psi::StructuralTypeShape::TypeParameter => return Err(InvalidStructuralShape),
    };
    Ok(ValueShape { class, ..referent })
}

trait ScalarLeafSink {
    fn push_leaf(&mut self, offset: u32, byte_size: u32, is_float: bool);
    fn push_byte_run(&mut self, offset: u32, byte_size: u32) -> Result<(), InvalidStructuralShape>;
    fn collapses_large_fixed_array(&self) -> bool {
        false
    }
    fn note_repeated_elements(&mut self) {}
}

impl ScalarLeafSink for LeafClassifier {
    fn push_leaf(&mut self, offset: u32, byte_size: u32, is_float: bool) {
        self.push(offset, byte_size, is_float);
    }

    fn push_byte_run(&mut self, offset: u32, byte_size: u32) -> Result<(), InvalidStructuralShape> {
        if byte_size == 0 {
            return Ok(());
        }
        let last = offset
            .checked_add(byte_size - 1)
            .ok_or(InvalidStructuralShape)?;
        self.push_integer_byte_run(offset, last);
        Ok(())
    }

    fn collapses_large_fixed_array(&self) -> bool {
        self.policy != CallingPolicy::SystemVAMD64 || self.referent.byte_size > 16
    }

    fn note_repeated_elements(&mut self) {
        if self.hfa_count > 0 {
            self.hfa_possible = false;
        }
    }
}

#[cfg(test)]
impl ScalarLeafSink for Vec<(u32, u32, bool)> {
    fn push_leaf(&mut self, offset: u32, byte_size: u32, is_float: bool) {
        self.push((offset, byte_size, is_float));
    }

    fn push_byte_run(&mut self, offset: u32, byte_size: u32) -> Result<(), InvalidStructuralShape> {
        for delta in 0..byte_size {
            self.push((
                offset.checked_add(delta).ok_or(InvalidStructuralShape)?,
                1,
                false,
            ));
        }
        Ok(())
    }
}

fn collect_scalar_leaves<S: ScalarLeafSink>(
    structural_type: StructuralTypeId,
    base_offset: u32,
    layouts: &StructuralLayoutResolver<'_>,
    leaves: &mut S,
    depth: usize,
    authored_stride: Option<u32>,
) -> Result<(), InvalidStructuralShape> {
    if depth > 32 {
        return Err(InvalidStructuralShape);
    }
    let declaration = layouts
        .declaration(structural_type)
        .map_err(|_| InvalidStructuralShape)?;
    match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => {
            leaves.push_leaf(
                base_offset,
                scalar_shape(*scalar)
                    .map_err(|_| InvalidStructuralShape)?
                    .byte_size,
                matches!(scalar, ScalarType::IeeeFloat(_)),
            );
        }
        StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { .. })
        | StructuralTypeShape::ElementView { .. } => {
            let referent = layouts
                .shape(structural_type)
                .map_err(|_| InvalidStructuralShape)?;
            leaves.push_leaf(base_offset, referent.byte_size, false);
        }
        StructuralTypeShape::Record { fields, .. } => {
            let mut local_offset = 0;
            for field in fields.iter().filter(|field| {
                !field.relevance.is_erased()
                    && !matches!(field.field_type, StructuralFieldType::Erased { .. })
            }) {
                let placement = layouts
                    .field_placement(field, structural_type, local_offset)
                    .map_err(|_| InvalidStructuralShape)?;
                let offset = base_offset
                    .checked_add(placement.byte_offset)
                    .ok_or(InvalidStructuralShape)?;
                if let Some(stored) = field
                    .storage
                    .as_ref()
                    .and_then(|storage| storage.stored_scalar())
                {
                    leaves.push_leaf(
                        offset,
                        placement.shape.byte_size,
                        matches!(stored, ScalarType::IeeeFloat(_)),
                    );
                } else {
                    collect_field_leaves(
                        &field.field_type,
                        structural_type,
                        offset,
                        layouts,
                        leaves,
                        depth + 1,
                        placement.element_stride,
                    )?;
                }
                local_offset = placement
                    .byte_offset
                    .checked_add(placement.shape.byte_size)
                    .ok_or(InvalidStructuralShape)?;
            }
        }
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } => {
            let element_shape = layouts
                .shape(*element)
                .map_err(|_| InvalidStructuralShape)?;
            let stride = authored_stride
                .or_else(|| {
                    checked_align_up_u32(
                        element_shape.byte_size,
                        u32::from(element_shape.alignment),
                    )
                })
                .ok_or(InvalidStructuralShape)?;
            // An array with > 4 elements can never qualify as a 1..=4 member
            // HFA, and outside <= 16-byte System V aggregates we only need the
            // first and last element to validate nesting and offset bounds
            // without walking every element of a large fixed array.
            if *length > 4 && leaves.collapses_large_fixed_array() {
                let last_offset = u64::from(stride)
                    .checked_mul(*length - 1)
                    .and_then(|offset| u64::from(base_offset).checked_add(offset))
                    .and_then(|offset| u32::try_from(offset).ok())
                    .ok_or(InvalidStructuralShape)?;
                collect_scalar_leaves(*element, base_offset, layouts, leaves, depth + 1, None)?;
                leaves.note_repeated_elements();
                collect_scalar_leaves(*element, last_offset, layouts, leaves, depth + 1, None)?;
            } else {
                for ordinal in 0..*length {
                    let offset = u64::from(stride)
                        .checked_mul(ordinal)
                        .and_then(|offset| u64::from(base_offset).checked_add(offset))
                        .and_then(|offset| u32::try_from(offset).ok())
                        .ok_or(InvalidStructuralShape)?;
                    collect_scalar_leaves(*element, offset, layouts, leaves, depth + 1, None)?;
                }
            }
        }
        StructuralTypeShape::Sum { .. } => {
            let tag = declaration
                .shape
                .sole_case_tag(|id| layouts.declaration(id).ok())
                .ok_or(InvalidStructuralShape)?;
            let tag_shape = scalar_shape(tag).map_err(|_| InvalidStructuralShape)?;
            let actual = layouts
                .shape(structural_type)
                .map_err(|_| InvalidStructuralShape)?;
            if tag_shape.byte_size != actual.byte_size || tag_shape.alignment != actual.alignment {
                return Err(InvalidStructuralShape);
            }
            leaves.push_leaf(base_offset, tag_shape.byte_size, false);
        }
        StructuralTypeShape::TargetSum {
            fields,
            cases,
            storage: terminal_psi::StructuralSumStorage::Resolved(geometry),
        } => {
            if geometry.discriminant != layout_plans::SumDiscriminantEncoding::Tagged {
                return Err(InvalidStructuralShape);
            }
            let sum_shape = layouts
                .shape(structural_type)
                .map_err(|_| InvalidStructuralShape)?;
            let tag_relative =
                u32::try_from(geometry.tag_byte_offset).map_err(|_| InvalidStructuralShape)?;
            let tag_size =
                u32::try_from(geometry.tag.byte_size).map_err(|_| InvalidStructuralShape)?;
            if !(1..=8).contains(&tag_size)
                || tag_relative
                    .checked_add(tag_size)
                    .is_none_or(|end| end > sum_shape.byte_size)
            {
                return Err(InvalidStructuralShape);
            }
            let tag_offset = base_offset
                .checked_add(tag_relative)
                .ok_or(InvalidStructuralShape)?;
            // Emit the integer tag first so HFA candidacy is unconditionally
            // poisoned and overlapping case payloads merge per psABI eightbytes.
            leaves.push_leaf(tag_offset, tag_size, false);
            let push_sum_field = |field: &terminal_psi::StructuralFieldDeclaration,
                                      geometry_offset: u64,
                                      leaves: &mut S|
             -> Result<(), InvalidStructuralShape> {
                let (relative_offset, field_size, stored_scalar, element_stride) =
                    if let Some(storage) = &field.storage {
                        let placement = layouts
                            .field_placement(field, structural_type, 0)
                            .map_err(|_| InvalidStructuralShape)?;
                        if u64::from(placement.byte_offset) != geometry_offset {
                            return Err(InvalidStructuralShape);
                        }
                        (
                            placement.byte_offset,
                            placement.shape.byte_size,
                            storage.stored_scalar(),
                            placement.element_stride,
                        )
                    } else {
                        let relative =
                            u32::try_from(geometry_offset).map_err(|_| InvalidStructuralShape)?;
                        let shape = layouts
                            .field_shape(&field.field_type, structural_type)
                            .map_err(|_| InvalidStructuralShape)?;
                        if relative
                            .checked_add(shape.byte_size)
                            .is_none_or(|end| end > sum_shape.byte_size)
                        {
                            return Err(InvalidStructuralShape);
                        }
                        (relative, shape.byte_size, None, None)
                    };
                let offset = base_offset
                    .checked_add(relative_offset)
                    .ok_or(InvalidStructuralShape)?;
                if let Some(stored) = stored_scalar {
                    leaves.push_leaf(
                        offset,
                        field_size,
                        matches!(stored, ScalarType::IeeeFloat(_)),
                    );
                } else {
                    collect_field_leaves(
                        &field.field_type,
                        structural_type,
                        offset,
                        layouts,
                        leaves,
                        depth + 1,
                        element_stride,
                    )?;
                }
                Ok(())
            };
            for (ordinal, field) in fields
                .iter()
                .filter(|field| {
                    !field.relevance.is_erased()
                        && !matches!(field.field_type, StructuralFieldType::Erased { .. })
                })
                .enumerate()
            {
                let geometry_offset = geometry
                    .common_field_offsets
                    .get(ordinal)
                    .copied()
                    .ok_or(InvalidStructuralShape)?;
                push_sum_field(field, geometry_offset, leaves)?;
            }
            for (case_ordinal, case) in cases.iter().enumerate() {
                let case_offsets = geometry
                    .case_field_offsets
                    .get(case_ordinal)
                    .ok_or(InvalidStructuralShape)?;
                for (field_ordinal, field) in case
                    .fields
                    .iter()
                    .filter(|field| {
                        !field.relevance.is_erased()
                            && !matches!(field.field_type, StructuralFieldType::Erased { .. })
                    })
                    .enumerate()
                {
                    let geometry_offset = case_offsets
                        .get(field_ordinal)
                        .copied()
                        .ok_or(InvalidStructuralShape)?;
                    push_sum_field(field, geometry_offset, leaves)?;
                }
            }
        }
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return Err(InvalidStructuralShape),
    }
    Ok(())
}

fn collect_field_leaves<S: ScalarLeafSink>(
    field: &StructuralFieldType,
    owner: StructuralTypeId,
    base_offset: u32,
    layouts: &StructuralLayoutResolver<'_>,
    leaves: &mut S,
    depth: usize,
    authored_stride: Option<u32>,
) -> Result<(), InvalidStructuralShape> {
    if let StructuralFieldType::Structural(nested) = field {
        return collect_scalar_leaves(
            *nested,
            base_offset,
            layouts,
            leaves,
            depth + 1,
            authored_stride,
        );
    }
    let leaf = layouts
        .field_shape(field, owner)
        .map_err(|_| InvalidStructuralShape)?;
    match field {
        StructuralFieldType::RefinedScalar(refinement)
            if matches!(refinement.carrier(), ScalarType::IeeeFloat(_)) =>
        {
            leaves.push_leaf(base_offset, leaf.byte_size, true);
        }
        StructuralFieldType::Scalar(ScalarType::IeeeFloat(_))
        | StructuralFieldType::IeeeFloat(_) => {
            leaves.push_leaf(base_offset, leaf.byte_size, true);
        }
        StructuralFieldType::ByteSequence(ByteSequenceCarrier::BoundedOwned { .. })
        | StructuralFieldType::PredicateByteSequence {
            carrier: ByteSequenceCarrier::BoundedOwned { .. },
            ..
        } => {
            leaves.push_byte_run(base_offset, leaf.byte_size)?;
        }
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::BoundedInteger(_)
        | StructuralFieldType::RefinedScalar(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Structural(_)
        | StructuralFieldType::Erased { .. } => {
            leaves.push_leaf(base_offset, leaf.byte_size, false)
        }
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
pub(crate) struct LeafClassifier {
    referent: ValueShape,
    policy: CallingPolicy,
    hfa_possible: bool, // Cleared on any non-float leaf, gap, mismatched width, or 5th member.
    hfa_member_size: u32, // Shared element size (4 or 8) once `hfa_count >= 1`.
    hfa_count: u8,      // Number of contiguous matching float leaves seen so far (max 4).
    classes: [Option<bool>; 2], // Per-eightbyte SysV classification: `Some(true)` = SSE, `Some(false)` = Integer.
    sysv_error: Option<&'static str>, // First SysV eightbyte violation; deferred to `finish` so HFA/non-SysV paths ignore it.
}

impl LeafClassifier {
    pub(crate) const fn new(referent: ValueShape, policy: CallingPolicy) -> Self {
        Self {
            referent,
            policy,
            hfa_possible: matches!(
                policy,
                CallingPolicy::Aapcs64
                    | CallingPolicy::DarwinAapcs64
                    | CallingPolicy::SystemVAMD64
                    | CallingPolicy::RiscvLp64d
            ),
            hfa_member_size: 0,
            hfa_count: 0,
            classes: [None, None],
            sysv_error: None,
        }
    }

    pub(crate) fn push(&mut self, offset: u32, byte_size: u32, is_float: bool) {
        if self.hfa_possible {
            if self.hfa_count == 0 {
                if is_float && offset == 0 && matches!(byte_size, 4 | 8) {
                    self.hfa_member_size = byte_size;
                    self.hfa_count = 1;
                } else {
                    self.hfa_possible = false;
                }
            } else if self.hfa_count < 4
                && is_float
                && byte_size == self.hfa_member_size
                && offset == u32::from(self.hfa_count) * self.hfa_member_size
            {
                self.hfa_count += 1;
            } else {
                self.hfa_possible = false;
            }
        }

        if self.policy == CallingPolicy::SystemVAMD64
            && self.referent.byte_size <= 16
            && self.sysv_error.is_none()
        {
            let Some(last) = offset
                .checked_add(byte_size)
                .and_then(|end| end.checked_sub(1))
            else {
                self.sysv_error = Some("aggregate contains a zero-width scalar leaf");
                return;
            };
            let eightbyte = offset / 8;
            if eightbyte > 1 || last / 8 != eightbyte {
                self.sysv_error =
                    Some("aggregate has a scalar leaf crossing a SysV eightbyte boundary");
                return;
            }
            let eightbyte = eightbyte as usize;
            self.classes[eightbyte] = Some(match self.classes[eightbyte] {
                Some(existing_is_sse) => existing_is_sse && is_float,
                None => is_float,
            });
        }
    }

    pub(crate) fn push_integer_byte_run(&mut self, start_offset: u32, last_offset: u32) {
        self.hfa_possible = false;
        if self.policy == CallingPolicy::SystemVAMD64
            && self.referent.byte_size <= 16
            && self.sysv_error.is_none()
        {
            let first_eightbyte = start_offset / 8;
            let last_eightbyte = last_offset / 8;
            if first_eightbyte > 1 || last_eightbyte > 1 {
                self.sysv_error =
                    Some("aggregate has a scalar leaf crossing a SysV eightbyte boundary");
                return;
            }
            for eightbyte in first_eightbyte..=last_eightbyte {
                self.classes[eightbyte as usize] = Some(false);
            }
        }
    }

    pub(crate) fn finish(self) -> Result<ValueClass, &'static str> {
        if self.policy == CallingPolicy::MicrosoftX64 {
            return Ok(ValueClass::Integer);
        }
        if self.hfa_possible
            && (1..=4).contains(&self.hfa_count)
            && matches!(self.hfa_member_size, 4 | 8)
            && self.referent.byte_size == self.hfa_member_size * u32::from(self.hfa_count)
            && u32::from(self.referent.alignment) == self.hfa_member_size
        {
            let members = self.hfa_count;
            if self.policy.is_aapcs64()
                || (self.policy == CallingPolicy::SystemVAMD64
                    && members > 1
                    && self.referent.byte_size <= 16)
                || (self.policy == CallingPolicy::RiscvLp64d && members == 2)
            {
                return Ok(ValueClass::HomogeneousFloatAggregate { members });
            }
            if matches!(
                self.policy,
                CallingPolicy::SystemVAMD64 | CallingPolicy::RiscvLp64d
            ) && members == 1
            {
                return Ok(ValueClass::Float);
            }
        }
        if self.policy == CallingPolicy::DarwinAapcs64 {
            return Ok(ValueClass::IntegerAggregate);
        }
        if self.policy != CallingPolicy::SystemVAMD64 || self.referent.byte_size > 16 {
            return Ok(ValueClass::Integer);
        }
        if let Some(error) = self.sysv_error {
            return Err(error);
        }
        let first = self.classes[0].ok_or("aggregate has no scalar leaves")?;
        let second = if self.referent.byte_size > 8 {
            self.classes[1].ok_or("aggregate leaves do not cover its second eightbyte")?
        } else {
            false
        };
        if !first && !second {
            return Ok(ValueClass::Integer);
        }
        if self.referent.byte_size <= 8 {
            return Err(
                "one-eightbyte non-homogeneous SSE aggregates are not representable in the closed ABI vocabulary",
            );
        }
        Ok(ValueClass::SystemVAggregate {
            first: if first {
                SystemVEightbyteClass::Sse
            } else {
                SystemVEightbyteClass::Integer
            },
            second: if second {
                SystemVEightbyteClass::Sse
            } else {
                SystemVEightbyteClass::Integer
            },
        })
    }
}

#[cfg(test)]
pub(crate) fn classify_scalar_leaves(
    leaves: &[(u32, u32, bool)],
    referent: ValueShape,
    policy: CallingPolicy,
) -> Result<ValueClass, &'static str> {
    let mut classifier = LeafClassifier::new(referent, policy);
    for &(offset, byte_size, is_float) in leaves {
        classifier.push(offset, byte_size, is_float);
    }
    classifier.finish()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::terminal_layout::{StructuralLayouts, TerminalLayoutError};
    use semantic_vocabulary::{
        AuthoredFieldStorage, AuthoredRecordStorage, IntegerSign, IntegerType, StructuralFieldId,
    };
    use terminal_psi::{
        ArrayExtent, BindingRelevance, LayoutApplicationId, StructuralAccess,
        StructuralFieldDeclaration, StructuralRecordStorage, StructuralTypeDeclaration,
        TerminalIdentityIndex,
    };

    fn declaration(id: u32, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id),
            shape,
            requires: Vec::new(),
            quotient_carrier: None,
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Affine,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
        }
    }

    fn field(
        id: u32,
        scalar: ScalarType,
        offset: u64,
        stored: Option<ScalarType>,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(u64::from(id)).unwrap(),
            identity: TerminalIdentityIndex(id),
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(scalar),
            storage: Some(AuthoredFieldStorage::Scalar {
                byte_offset: offset,
                stored_scalar: stored,
            }),
        }
    }

    #[test]
    fn darwin_record_classification_keeps_composite_identity_at_scalar_size() {
        let root = StructuralTypeId::new(1).unwrap();
        let declarations = [declaration(
            1,
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 4,
                    byte_alignment: 2,
                }),
                fields: vec![
                    field(
                        1,
                        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap()),
                        0,
                        None,
                    ),
                    field(
                        2,
                        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap()),
                        2,
                        None,
                    ),
                ],
            },
        )];
        let geometry = NativeGeometry::new(&declarations).unwrap();
        assert_eq!(
            classified_boundary_shape(root, &geometry, CallingPolicy::DarwinAapcs64).unwrap(),
            ValueShape::integer_aggregate(4, 2)
        );
        assert_eq!(
            classified_boundary_shape(root, &geometry, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(4, 2)
        );
    }

    #[test]
    fn shared_geometry_is_demand_driven_and_matches_materialized_results() {
        let root = StructuralTypeId::new(1).unwrap();
        let deferred = StructuralTypeId::new(2).unwrap();
        let opaque = StructuralTypeId::new(3).unwrap();
        let declarations = [
            declaration(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                )),
            ),
            declaration(
                2,
                StructuralTypeShape::Record {
                    fields: Vec::new(),
                    storage: StructuralRecordStorage::TargetLayout(LayoutApplicationId(1)),
                },
            ),
            declaration(3, StructuralTypeShape::Opaque),
        ];
        let query = StructuralLayoutResolver::new(declarations.iter()).unwrap();
        let table = StructuralLayouts::new(declarations.iter()).unwrap();
        assert_eq!(query.shape(root), Ok(ValueShape::integer(1, 1)));
        assert_eq!(query.shape(root), table.shape(root));
        let missing = StructuralTypeId::new(u64::MAX).unwrap();
        assert_eq!(
            query.shape(missing),
            Err(TerminalLayoutError::UnknownStructuralType(missing))
        );
        assert_eq!(
            query.shape(deferred),
            Err(TerminalLayoutError::UnclosedTargetLayout(deferred))
        );
        // A supplied value does not imply a size. Leaving its representation
        // unresolved must still allow unrelated, fully specified queries.
        assert_eq!(
            query.shape(opaque),
            Err(TerminalLayoutError::UnclosedOpaqueRepresentation(opaque))
        );
        assert_eq!(query.shape(opaque), table.shape(opaque));
    }

    #[test]
    fn shared_geometry_refuses_missing_recursive_and_invalid_storage() {
        let root = StructuralTypeId::new(1).unwrap();
        let missing = StructuralTypeId::new(2).unwrap();
        for shape in [
            StructuralTypeShape::Reference {
                referent: missing,
                access: StructuralAccess::SharedBorrow,
            },
            StructuralTypeShape::FixedArray {
                element: missing,
                length: ArrayExtent::Literal(0),
            },
            StructuralTypeShape::FixedArray {
                element: root,
                length: ArrayExtent::Literal(0),
            },
            StructuralTypeShape::Record {
                fields: Vec::new(),
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 8,
                    byte_alignment: 0,
                }),
            },
        ] {
            let declarations = [declaration(1, shape)];
            let query = StructuralLayoutResolver::new(declarations.iter()).unwrap();
            assert!(query.shape(root).is_err());
            assert!(
                query.shape(root).is_err(),
                "failed queries must not leave an accepted cached shape"
            );
        }
        assert_eq!(checked_align_up_u32(4, 0), None);
        let mut high = declaration(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        );
        high.id = StructuralTypeId::new(u64::MAX).unwrap();
        let query = StructuralLayoutResolver::new([&high]).unwrap();
        assert_eq!(query.shape(high.id), Ok(ValueShape::integer(1, 1)));
    }

    #[test]
    fn boundary_geometry_uses_authored_offsets_and_stored_widths() {
        let root = StructuralTypeId::new(1).unwrap();
        let integer =
            |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
        let declarations = [declaration(
            1,
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 16,
                    byte_alignment: 8,
                }),
                fields: vec![
                    field(
                        1,
                        ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary64),
                        8,
                        None,
                    ),
                    field(2, integer(64), 0, Some(integer(32))),
                ],
            },
        )];
        let query = StructuralLayoutResolver::new(declarations.iter()).unwrap();
        let mut leaves = Vec::new();
        collect_scalar_leaves(root, 0, &query, &mut leaves, 0, None).unwrap();
        assert_eq!(leaves, [(8, 8, true), (0, 4, false)]);
        assert_eq!(
            classified_boundary_shape(
                root,
                &NativeGeometry::new(&declarations).unwrap(),
                CallingPolicy::SystemVAMD64
            )
            .unwrap()
            .class,
            ValueClass::SystemVAggregate {
                first: SystemVEightbyteClass::Integer,
                second: SystemVEightbyteClass::Sse
            }
        );
    }

    #[test]
    fn boundary_geometry_repeats_aligned_element_footprints() {
        let root = StructuralTypeId::new(1).unwrap();
        let element = StructuralTypeId::new(2).unwrap();
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let declarations = [
            declaration(
                1,
                StructuralTypeShape::FixedArray {
                    element,
                    length: ArrayExtent::Literal(2),
                },
            ),
            declaration(
                2,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                        byte_size: 12,
                        byte_alignment: 8,
                    }),
                    fields: vec![field(1, scalar, 0, None)],
                },
            ),
        ];
        let query = StructuralLayoutResolver::new(declarations.iter()).unwrap();
        let mut leaves = Vec::new();
        collect_scalar_leaves(root, 0, &query, &mut leaves, 0, None).unwrap();
        assert_eq!(query.shape(root), Ok(ValueShape::integer(32, 8)));
        assert_eq!(leaves, [(0, 8, false), (16, 8, false)]);
    }

    #[test]
    fn boundary_geometry_refuses_noncontiguous_scalar_placement() {
        let root = StructuralTypeId::new(1).unwrap();
        let scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).unwrap());
        let mut fragmented = field(1, scalar, 0, None);
        fragmented.storage = Some(AuthoredFieldStorage::Fragmented(
            semantic_vocabulary::AuthoredBitFragments::new([
                semantic_vocabulary::AuthoredBitFragment {
                    container_byte_offset: 0,
                    container_width_bits: 8,
                    destination_lsb: 0,
                    source_lsb: 0,
                    width: 8,
                },
                semantic_vocabulary::AuthoredBitFragment {
                    container_byte_offset: 2,
                    container_width_bits: 8,
                    destination_lsb: 0,
                    source_lsb: 8,
                    width: 8,
                },
            ]),
        ));
        let declarations = [declaration(
            1,
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Authored(AuthoredRecordStorage {
                    byte_size: 4,
                    byte_alignment: 1,
                }),
                fields: vec![fragmented],
            },
        )];
        assert!(
            classified_boundary_shape(
                root,
                &NativeGeometry::new(&declarations).unwrap(),
                CallingPolicy::SystemVAMD64
            )
            .is_err()
        );
    }

    #[test]
    fn leaf_classifier_byte_run_matches_per_byte_classification() {
        let shape16 = ValueShape::integer(16, 8);
        let mut by_run = LeafClassifier::new(shape16, CallingPolicy::SystemVAMD64);
        by_run.push_byte_run(0, 6).unwrap();
        by_run.push(8, 8, true);
        let mut by_byte = LeafClassifier::new(shape16, CallingPolicy::SystemVAMD64);
        for offset in 0..6 {
            by_byte.push(offset, 1, false);
        }
        by_byte.push(8, 8, true);
        assert_eq!(by_run.finish(), by_byte.finish());
        assert_eq!(
            by_run.finish(),
            Ok(ValueClass::SystemVAggregate {
                first: SystemVEightbyteClass::Integer,
                second: SystemVEightbyteClass::Sse,
            })
        );

        let large_shape = ValueShape::integer(4096, 8);
        let mut large = LeafClassifier::new(large_shape, CallingPolicy::SystemVAMD64);
        large.push_byte_run(0, 4096).unwrap();
        assert_eq!(large.finish(), Ok(ValueClass::Integer));
    }

    #[test]
    fn riscv_lp64d_leaf_classifier_distinguishes_one_two_and_three_float_aggregates() {
        assert_eq!(
            classify_scalar_leaves(
                &[(0, 8, true)],
                ValueShape::integer(8, 8),
                CallingPolicy::RiscvLp64d
            ),
            Ok(ValueClass::Float)
        );
        assert_eq!(
            classify_scalar_leaves(
                &[(0, 4, true), (4, 4, true)],
                ValueShape::integer(8, 4),
                CallingPolicy::RiscvLp64d
            ),
            Ok(ValueClass::HomogeneousFloatAggregate { members: 2 })
        );
        assert_eq!(
            classify_scalar_leaves(
                &[(0, 4, true), (4, 4, true), (8, 4, true)],
                ValueShape::integer(12, 4),
                CallingPolicy::RiscvLp64d
            ),
            Ok(ValueClass::Integer)
        );
    }

    #[test]
    fn resolved_target_sum_classification_matches_foreign_abi_and_fails_closed() {
        use semantic_vocabulary::{
            AuthoredBitFragment, AuthoredBitFragments, IeeeFloatFormat, StructuralCaseId,
        };
        use terminal_psi::{StructuralCaseDeclaration, StructuralSumStorage};

        let f32_scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
        let f64_scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        // 1. 8B TargetSum: u8 tag at 0, f32 payload at 4 (eightbyte 0 -> INTEGER on SysV, never HFA).
        let sum8 = declaration(
            1,
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(1),
                        fields: Vec::new(),
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(2),
                        fields: vec![field(1, f32_scalar, 4, None)],
                    },
                ],
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(
                    layout_plans::ConventionalSumGeometry {
                        tag_byte_offset: 0,
                        tag: layout_plans::StorageGeometry {
                            byte_size: 1,
                            byte_alignment: 1,
                        },
                        storage: layout_plans::StorageGeometry {
                            byte_size: 8,
                            byte_alignment: 4,
                        },
                        common_field_offsets: Vec::new(),
                        payload_byte_offset: 4,
                        case_field_offsets: vec![Vec::new(), vec![4]],
                        discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
                        case_tag_values: Some(vec![0, 1]),
                    },
                )),
            },
        );

        // 2. 16B TargetSum: u8 tag at 0, f64 payload at 8 -> [INTEGER, SSE] on SysV, never HFA on AAPCS64.
        let sum16_float = declaration(
            2,
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(3),
                        fields: Vec::new(),
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(4),
                        fields: vec![field(2, f64_scalar, 8, None)],
                    },
                ],
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(
                    layout_plans::ConventionalSumGeometry {
                        tag_byte_offset: 0,
                        tag: layout_plans::StorageGeometry {
                            byte_size: 1,
                            byte_alignment: 1,
                        },
                        storage: layout_plans::StorageGeometry {
                            byte_size: 16,
                            byte_alignment: 8,
                        },
                        common_field_offsets: Vec::new(),
                        payload_byte_offset: 8,
                        case_field_offsets: vec![Vec::new(), vec![8]],
                        discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
                        case_tag_values: Some(vec![0, 1]),
                    },
                )),
            },
        );

        // 3. 16B TargetSum: u8 tag at 0, Case 0 f64 at 8, Case 1 u64 at 8 -> INTEGER on SysV.
        let sum16_mixed = declaration(
            3,
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: vec![
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(5),
                        fields: vec![field(3, f64_scalar, 8, None)],
                    },
                    StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(2).unwrap(),
                        identity: TerminalIdentityIndex(6),
                        fields: vec![field(4, u64_scalar, 8, None)],
                    },
                ],
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(
                    layout_plans::ConventionalSumGeometry {
                        tag_byte_offset: 0,
                        tag: layout_plans::StorageGeometry {
                            byte_size: 1,
                            byte_alignment: 1,
                        },
                        storage: layout_plans::StorageGeometry {
                            byte_size: 16,
                            byte_alignment: 8,
                        },
                        common_field_offsets: Vec::new(),
                        payload_byte_offset: 8,
                        case_field_offsets: vec![vec![8], vec![8]],
                        discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
                        case_tag_values: Some(vec![0, 1]),
                    },
                )),
            },
        );

        // Negative 1: unresolved TargetSum fails closed.
        let unresolved = declaration(
            4,
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: Vec::new(),
                storage: StructuralSumStorage::Target(LayoutApplicationId(1)),
            },
        );

        // Negative 2: Fragmented payload field fails closed.
        let mut frag_field = field(5, u64_scalar, 8, None);
        frag_field.storage = Some(AuthoredFieldStorage::Fragmented(AuthoredBitFragments::new(
            [AuthoredBitFragment {
                container_byte_offset: 8,
                container_width_bits: 8,
                destination_lsb: 0,
                source_lsb: 0,
                width: 8,
            }],
        )));
        let fragmented = declaration(
            5,
            StructuralTypeShape::TargetSum {
                fields: Vec::new(),
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(7),
                    fields: vec![frag_field],
                }],
                storage: StructuralSumStorage::Resolved(std::sync::Arc::new(
                    layout_plans::ConventionalSumGeometry {
                        tag_byte_offset: 0,
                        tag: layout_plans::StorageGeometry {
                            byte_size: 1,
                            byte_alignment: 1,
                        },
                        storage: layout_plans::StorageGeometry {
                            byte_size: 16,
                            byte_alignment: 8,
                        },
                        common_field_offsets: Vec::new(),
                        payload_byte_offset: 8,
                        case_field_offsets: vec![vec![8]],
                        discriminant: layout_plans::SumDiscriminantEncoding::Tagged,
                        case_tag_values: Some(vec![0]),
                    },
                )),
            },
        );

        let declarations = [sum8, sum16_float, sum16_mixed, unresolved, fragmented];
        let geometry = NativeGeometry::new(&declarations).unwrap();

        let id = |value| StructuralTypeId::new(value).unwrap();
        assert_eq!(
            classified_boundary_shape(id(1), &geometry, CallingPolicy::SystemVAMD64).unwrap(),
            ValueShape::integer(8, 4)
        );
        assert_eq!(
            classified_boundary_shape(id(1), &geometry, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(8, 4)
        );
        assert_eq!(
            classified_boundary_shape(id(1), &geometry, CallingPolicy::DarwinAapcs64).unwrap(),
            ValueShape::integer_aggregate(8, 4)
        );
        assert_eq!(
            classified_boundary_shape(id(1), &geometry, CallingPolicy::MicrosoftX64).unwrap(),
            ValueShape::integer(8, 4)
        );

        assert_eq!(
            classified_boundary_shape(id(2), &geometry, CallingPolicy::SystemVAMD64).unwrap(),
            ValueShape {
                class: ValueClass::SystemVAggregate {
                    first: SystemVEightbyteClass::Integer,
                    second: SystemVEightbyteClass::Sse,
                },
                byte_size: 16,
                alignment: 8,
            }
        );
        assert_eq!(
            classified_boundary_shape(id(2), &geometry, CallingPolicy::Aapcs64).unwrap(),
            ValueShape::integer(16, 8)
        );
        assert_eq!(
            classified_boundary_shape(id(3), &geometry, CallingPolicy::SystemVAMD64).unwrap(),
            ValueShape::integer(16, 8)
        );

        assert_eq!(
            classified_boundary_shape(id(4), &geometry, CallingPolicy::SystemVAMD64),
            Err(InvalidStructuralShape)
        );
        assert_eq!(
            classified_boundary_shape(id(5), &geometry, CallingPolicy::SystemVAMD64),
            Err(InvalidStructuralShape)
        );
    }
}
