// Validates and derives the native union/field byte layout of `Ready | Rejected` outcomes for `View` lifecycles.

use super::{StructuralTypeDeclaration, StructuralTypeId, StructuralTypeShape, failure, offset};
use crate::instruction_selection::{
    SelectedInstructionError, structural_inputs::structural_reference_input,
};
use calling_conventions::{PackedFieldLayout, ValueShape};
use terminal_psi::{
    StructuralCaseDeclaration, StructuralFieldDeclaration, TerminalAccessLifecyclePlan,
};

pub(crate) struct ResultLayout {
    pub shape: ValueShape, // Overall size/alignment of the outcome sum.
    pub tag: u32,          // Byte offset of the 4-byte Ready(0) / Rejected(1) discriminant.
    pub ready_owner: PackedFieldLayout, // Ready borrowed view reference payload.
    pub failure_tag: u32,  // Byte offset of the 4-byte rejection-reason discriminant.
    pub range: [u32; 2],   // Byte offsets of `[required, available]` u64 words for OutOfRange.
    pub alignment: [u32; 2], // Byte offsets of `[modulus, residue]` u64 words for Misaligned.
}

fn declaration<'input>(
    types: &'input crate::instruction_selection::native_geometry::NativeGeometry<'input>,
    identity: StructuralTypeId,
) -> Result<&'input StructuralTypeDeclaration, SelectedInstructionError> {
    types
        .declaration(identity)
        .ok()
        .ok_or_else(|| failure("placement result lost a retained declaration"))
}

fn cases<'input>(
    types: &'input crate::instruction_selection::native_geometry::NativeGeometry<'input>,
    identity: StructuralTypeId,
) -> Result<&'input [StructuralCaseDeclaration], SelectedInstructionError> {
    match &declaration(types, identity)?.shape {
        StructuralTypeShape::Sum { cases } => Ok(cases),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            Err(failure("placement outcome must retain its core sum"))
        }
    }
}

fn structural(
    field: &StructuralFieldDeclaration,
) -> Result<StructuralTypeId, SelectedInstructionError> {
    field
        .field_type
        .as_structural()
        .ok_or_else(|| failure("placement role lost its structural type"))
}

impl ResultLayout {
    pub(crate) fn derive(
        types: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
        result: StructuralTypeId,
        plan: &TerminalAccessLifecyclePlan,
    ) -> Result<Self, SelectedInstructionError> {
        let terminal_psi::TerminalAccessLifecycleOperation::View = plan.operation;
        let terminal_psi::TerminalAccessOwner::Extent = plan.storage.owner;
        let [ready, rejected] = cases(types, result)? else {
            return Err(failure("placement outcome must retain Ready and Rejected"));
        };
        let ([ready_owner], [returned, reason]) =
            (ready.fields.as_slice(), rejected.fields.as_slice())
        else {
            return Err(failure(
                "placement outcome changed its custody or reason roles",
            ));
        };
        if !matches!(
            declaration(types, structural(ready_owner)?)?.shape,
            StructuralTypeShape::Reference {
                access: terminal_psi::reading_borrow_pair_pattern!(),
                ..
            }
        ) {
            return Err(failure(
                "borrowed placement Ready must retain its borrowed reference",
            ));
        }
        let result_layout = structural_reference_input::case_layout(result, types)
            .ok_or_else(|| failure("placement outcome has no native layout"))?;
        let [ready_layout, rejected_layout] = result_layout.cases.as_slice() else {
            return Err(failure("placement outcome layout changed cases"));
        };
        let ([ready_owner], [_returned_layout, reason_layout]) = (
            ready_layout.fields.as_slice(),
            rejected_layout.fields.as_slice(),
        ) else {
            return Err(failure("placement outcome layout changed fields"));
        };
        let returned_type = structural(returned)?;
        let StructuralTypeShape::Record { fields, .. } = &declaration(types, returned_type)?.shape
        else {
            return Err(failure(
                "placement return carrier is not its retained record",
            ));
        };
        if !fields.is_empty() {
            return Err(failure(
                "placement rejection changed its operation's returned custody",
            ));
        }
        let reason_type = structural(reason)?;
        let reason_layouts = structural_reference_input::case_layout(reason_type, types)
            .ok_or_else(|| failure("placement failure has no native layout"))?;
        let [range, alignment, incompatible] = reason_layouts.cases.as_slice() else {
            return Err(failure("placement failure changed its three core cases"));
        };
        if !incompatible.fields.is_empty() {
            return Err(failure("IncompatibleSupply must have no runtime payload"));
        }
        let pair = |fields: &[PackedFieldLayout]| {
            let [left, right] = fields else {
                return Err(failure("placement failure lost its two geometry words"));
            };
            if left.shape.byte_size != 8 || right.shape.byte_size != 8 {
                return Err(failure(
                    "placement failure geometry must be native u64 words",
                ));
            }
            Ok([
                offset(reason_layout.byte_offset, u64::from(left.byte_offset))?,
                offset(reason_layout.byte_offset, u64::from(right.byte_offset))?,
            ])
        };
        Ok(Self {
            shape: result_layout.shape,
            tag: result_layout.tag_byte_offset,
            ready_owner: *ready_owner,
            failure_tag: offset(
                reason_layout.byte_offset,
                u64::from(reason_layouts.tag_byte_offset),
            )?,
            range: pair(&range.fields)?,
            alignment: pair(&alignment.fields)?,
        })
    }
}
