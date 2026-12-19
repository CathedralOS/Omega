// Validates and derives the native union/field byte layout of `Ready | Rejected` outcomes for `Initialize`, `View`, and `Relocate` lifecycles.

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
    pub ready_owner: PackedFieldLayout, // Ready payload (owner extent/run or borrowed view reference).
    pub ready_backing: PackedFieldLayout, // Backing extent sub-field inside `ready_owner` (equals `ready_owner` for Extent).
    pub ready_count: Option<u32>, // Byte offset of the 8-byte run count field for Run owners.
    pub ready_vacated: Option<PackedFieldLayout>, // Vacated source backing payload in `Relocate`'s Ready record.
    pub returned: ReturnedLayout, // Rejected custody-return slots (`Owned` for Initialize/Relocate, `Borrowed` for View).
    pub failure_tag: u32,         // Byte offset of the 4-byte rejection-reason discriminant.
    pub range: [u32; 2], // Byte offsets of `[required, available]` u64 words for OutOfRange.
    pub alignment: [u32; 2], // Byte offsets of `[modulus, residue]` u64 words for Misaligned.
}

pub(crate) enum ReturnedLayout {
    Owned {
        owner: PackedFieldLayout,
        value: PackedFieldLayout,
    },
    Borrowed,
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
        let relocation_fields = match plan.operation {
            terminal_psi::TerminalAccessLifecycleOperation::Relocate => {
                let ready_type = structural(ready_owner)?;
                let StructuralTypeShape::Record { fields, .. } =
                    &declaration(types, ready_type)?.shape
                else {
                    return Err(failure(
                        "relocation Ready must contain its run and vacated backing",
                    ));
                };
                let [run, vacated] = fields.as_slice() else {
                    return Err(failure("relocation Ready changed its two custody roles"));
                };
                if structural(run)? != plan.storage.owner_carrier()
                    || structural(vacated)? != plan.storage.carrier
                {
                    return Err(failure("relocation Ready changed its run or backing type"));
                }
                Some((ready_type, run, vacated))
            }
            terminal_psi::TerminalAccessLifecycleOperation::Initialize => {
                if structural(ready_owner)? != plan.storage.owner_carrier() {
                    return Err(failure(
                        "initialization Ready no longer retains the original owner",
                    ));
                }
                None
            }
            terminal_psi::TerminalAccessLifecycleOperation::View => {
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
                None
            }
            terminal_psi::TerminalAccessLifecycleOperation::MoveOut => {
                return Err(failure(
                    "extraction does not have a placement establishment outcome",
                ));
            }
        };
        let result_layout = structural_reference_input::case_layout(result, types)
            .ok_or_else(|| failure("placement outcome has no native layout"))?;
        let [ready_layout, rejected_layout] = result_layout.cases.as_slice() else {
            return Err(failure("placement outcome layout changed cases"));
        };
        let ([ready_owner], [returned_layout, reason_layout]) = (
            ready_layout.fields.as_slice(),
            rejected_layout.fields.as_slice(),
        ) else {
            return Err(failure("placement outcome layout changed fields"));
        };
        let mut ready_owner = *ready_owner;
        let ready_vacated = if let Some((ready_type, run, vacated)) = relocation_fields {
            let packed = |field: &StructuralFieldDeclaration| -> Result<PackedFieldLayout, SelectedInstructionError> {
                let region = super::field_region(types, ready_type, field)?;
                Ok(PackedFieldLayout {
                    shape: structural_reference_input::field_storage_shape(field, types, ready_type)
                        .ok_or_else(|| failure("relocation result field has no native shape"))?,
                    byte_offset: offset(ready_owner.byte_offset, u64::from(region.byte_offset))?,
                })
            };
            let vacated = packed(vacated)?;
            ready_owner = packed(run)?;
            Some(vacated)
        } else {
            None
        };
        let returned_type = structural(returned)?;
        let StructuralTypeShape::Record { fields, .. } = &declaration(types, returned_type)?.shape
        else {
            return Err(failure(
                "placement return carrier is not its retained record",
            ));
        };
        let returned_field = |field: &StructuralFieldDeclaration| {
            let region = super::field_region(types, returned_type, field)?;
            let shape =
                structural_reference_input::field_storage_shape(field, types, returned_type)
                    .ok_or_else(|| failure("placement returned field has no storage shape"))?;
            Ok(PackedFieldLayout {
                shape,
                byte_offset: offset(returned_layout.byte_offset, u64::from(region.byte_offset))?,
            })
        };
        let returned = match (plan.operation, fields.as_slice()) {
            (terminal_psi::TerminalAccessLifecycleOperation::Relocate, [run, destination])
                if structural(run)? == plan.storage.owner_carrier()
                    && structural(destination)? == plan.storage.carrier =>
            {
                ReturnedLayout::Owned {
                    owner: returned_field(run)?,
                    value: returned_field(destination)?,
                }
            }
            (terminal_psi::TerminalAccessLifecycleOperation::Initialize, [owner, value])
                if structural(owner)? == plan.storage.carrier
                    && structural(value)? == plan.schema =>
            {
                ReturnedLayout::Owned {
                    owner: returned_field(owner)?,
                    value: returned_field(value)?,
                }
            }
            (terminal_psi::TerminalAccessLifecycleOperation::View, []) => ReturnedLayout::Borrowed,
            _ => {
                return Err(failure(
                    "placement rejection changed its operation's returned custody",
                ));
            }
        };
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
        let (ready_backing, ready_count) = match plan.storage.owner {
            terminal_psi::TerminalAccessOwner::Extent => (ready_owner, None),
            terminal_psi::TerminalAccessOwner::Run {
                carrier,
                storage,
                count,
                ..
            } => {
                let StructuralTypeShape::Record { fields, .. } =
                    &declaration(types, carrier)?.shape
                else {
                    return Err(failure("run owner lost its record layout"));
                };
                let backing = fields
                    .iter()
                    .find(|field| field.id == storage)
                    .ok_or_else(|| failure("run backing field is absent"))?;
                let count = fields
                    .iter()
                    .find(|field| field.id == count)
                    .ok_or_else(|| failure("run count field is absent"))?;
                let backing_region = super::field_region(types, carrier, backing)?;
                let count_region = super::field_region(types, carrier, count)?;
                let shape =
                    structural_reference_input::field_storage_shape(backing, types, carrier)
                        .ok_or_else(|| failure("run backing field has no physical shape"))?;
                (
                    PackedFieldLayout {
                        shape,
                        byte_offset: offset(
                            ready_owner.byte_offset,
                            u64::from(backing_region.byte_offset),
                        )?,
                    },
                    Some(offset(
                        ready_owner.byte_offset,
                        u64::from(count_region.byte_offset),
                    )?),
                )
            }
        };
        Ok(Self {
            shape: result_layout.shape,
            tag: result_layout.tag_byte_offset,
            ready_owner,
            ready_backing,
            ready_count,
            ready_vacated,
            returned,
            failure_tag: offset(
                reason_layout.byte_offset,
                u64::from(reason_layouts.tag_byte_offset),
            )?,
            range: pair(&range.fields)?,
            alignment: pair(&alignment.fields)?,
        })
    }
}
