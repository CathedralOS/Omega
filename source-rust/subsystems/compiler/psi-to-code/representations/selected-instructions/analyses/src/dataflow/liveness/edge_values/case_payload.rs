// Recovers the underlying `StructuralObservation` register for a case-payload value,
// unwrapping an edge-transfer `SignExtendI{8,16,32}` or `BitsToFloat{32,64}` normalization when present.

use super::FunctionIndex;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlockOrigin, SelectedInstructionKind, SelectedSuccessor, VirtualRegister,
    VirtualRegisterOrigin,
};
use semantic_vocabulary::{IeeeFloatFormat, IntegerSign, ScalarType};

pub(super) fn observed_source<'a>(
    index: &FunctionIndex<'a>,
    successor: &SelectedSuccessor,
    value: &'a VirtualRegister,
) -> Option<&'a VirtualRegister> {
    let psi_edge = successor.psi_edge?;
    if matches!(
        value.origin,
        VirtualRegisterOrigin::StructuralObservation { .. }
    ) {
        return Some(value);
    }
    let VirtualRegisterOrigin::AbiTransport {
        instruction,
        place,
        byte_offset,
    } = value.origin
    else {
        return None;
    };
    let (kind, expected_load_bytes, cross_class) = match value.scalar_type {
        ScalarType::Integer(integer) => {
            if integer.sign() != IntegerSign::Signed {
                return None;
            }
            match integer.bits() {
                Some(8) => (SelectedInstructionKind::SignExtendI8, 1u64, false),
                Some(16) => (SelectedInstructionKind::SignExtendI16, 2u64, false),
                Some(32) => (SelectedInstructionKind::SignExtendI32, 4u64, false),
                _ => return None,
            }
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => {
            (SelectedInstructionKind::BitsToFloat32, 4u64, true)
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => {
            (SelectedInstructionKind::BitsToFloat64, 8u64, true)
        }
        ScalarType::Boolean | ScalarType::Callable(_) => return None,
    };
    let (owner, normalization, position) = index.unique_instruction(instruction)?;
    if normalization.kind != kind
        || !matches!(owner.origin, SelectedBlockOrigin::EdgeTransfer { edge, target }
            if edge == psi_edge && target == successor.source_target)
        || normalization.provenance.edges != [psi_edge]
        || !normalization.provenance.operations.is_empty()
        || !normalization.provenance.work.is_empty()
    {
        return None;
    }
    let [input, output] = normalization.operands.as_slice() else {
        return None;
    };
    let class_ok = if cross_class {
        input.class != value.class && output.class == value.class
    } else {
        input.class == value.class && output.class == value.class
    };
    if input.access != RegisterOperandAccess::Use
        || output.access != RegisterOperandAccess::Def
        || output.virtual_register != value.id
        || input.virtual_register == value.id
        || !class_ok
    {
        return None;
    }
    let observed = index.unique_register(input.virtual_register)?;
    if observed.scalar_type != value.scalar_type
        || observed.class != input.class
        || observed.definition_site.is_some()
    {
        return None;
    }
    let VirtualRegisterOrigin::StructuralObservation {
        instruction: load_id,
        place: load_place,
        byte_offset: load_offset,
    } = observed.origin
    else {
        return None;
    };
    if load_place != place || load_offset != byte_offset {
        return None;
    }
    let (load_owner, load, load_position) = index.unique_instruction(load_id)?;
    let [address, loaded] = load.operands.as_slice() else {
        return None;
    };
    #[allow(clippy::wildcard_enum_match_arm)]
    let load_kind_ok = matches!(
        (expected_load_bytes, load.kind),
        (1, SelectedInstructionKind::Load8 { .. })
            | (2, SelectedInstructionKind::Load16 { .. })
            | (4, SelectedInstructionKind::Load32 { .. })
            | (8, SelectedInstructionKind::Load64 { .. })
    );
    if !std::ptr::eq(load_owner, owner)
        || load_position >= position
        || load.provenance.edges != [psi_edge]
        || !load_kind_ok
        || address.access != RegisterOperandAccess::Use
        || loaded.access != RegisterOperandAccess::Def
        || loaded.virtual_register != observed.id
        || loaded.class != observed.class
    {
        return None;
    }
    Some(observed)
}
