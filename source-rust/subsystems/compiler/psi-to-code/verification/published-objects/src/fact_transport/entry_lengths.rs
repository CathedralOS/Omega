// Verifies hoisted entry-block descriptor length loads (`byte_offset: 8`) on immutable borrowed slice parameters for fact-transport auditing.

use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    LegalizedStructuralContract,
};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlock, SelectedFunction, SelectedInstructionKind, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, OperationId, PlaceId, ScalarType, StructuralPlaceKind, ValueId,
};
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};

pub(super) fn observed_length(
    instruction: &LegalizedScalarInstruction,
    elements: bool,
) -> Option<(PlaceId, ValueId)> {
    use LegalizedScalarInstructionKind as Kind;
    let (source, indices) = match (&instruction.kind, elements) {
        (
            Kind::ByteSequenceLength {
                source,
                indices,
                length_byte_offset: 8,
            },
            false,
        )
        | (
            Kind::ElementViewLength {
                source,
                indices,
                length_byte_offset: 8,
            },
            true,
        ) => (source, indices),
        _ => return None,
    };
    let result = instruction.result?;
    let word = semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64).ok()?;
    (result.scalar_type == ClosedScalarType::Integer(word)
        && source.path.is_empty()
        && indices.is_empty()
        && source.access == StructuralAccess::SharedBorrow
        && instruction.ownership.is_empty())
    .then_some((source.place, result.value))
}

pub(super) fn fixed_shape<'a>(
    module: &'a TerminalModule,
    contract: &LegalizedStructuralContract,
    place: PlaceId,
) -> Option<&'a StructuralTypeShape> {
    let declaration = contract.structural_place(place)?;
    let StructuralPlaceKind::Parameter { position } = declaration.kind else {
        return None;
    };
    let mut matches = contract
        .parameters
        .iter()
        .filter(|row| row.semantic.place == place);
    let (Some(parameter), None) = (matches.next(), matches.next()) else {
        return None;
    };
    let semantic = &parameter.semantic;
    let target = &parameter.target;
    let ty = module.structural_type(semantic.structural_type)?;
    (contract.structural_type(semantic.structural_type) == Some(ty)
        && semantic.position == position
        && target.place == place
        && target.structural_type == semantic.structural_type
        && target.access == semantic.access
        && target.multiplicity == semantic.multiplicity
        && (ty.shape.is_canonical_view_descriptor()
            || semantic.access == StructuralAccess::SharedBorrow)
        && terminal_semantics::view_descriptor_parameter(semantic, std::iter::once(ty)))
    .then_some(&ty.shape)
}

/// Verify that `block.instructions[at]` is a `Load64 { byte_offset: 8 }` or a
/// `Load64Pair { byte_offset: 0 | 8 }` reading the unsigned 64-bit length word
/// at byte offset 8 of an original borrowed parameter descriptor, with matching
/// memory access record(s) and unique single-definition registers.
///
/// Any changed descriptor, load offset, operand index, or conflicting access
/// record is rejected fail-closed.
pub(super) fn verified_descriptor_length_load(
    function: &SelectedFunction,
    block: &SelectedBlock,
    at: usize,
    contract: &LegalizedStructuralContract,
    allowed_inlined_place: Option<(OperationId, PlaceId)>,
) -> Option<(PlaceId, VirtualRegisterId)> {
    let load = &block.instructions[at];
    // Only Load64/Load64Pair at the descriptor length offset carry a view length.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (length_operand, expected_outputs, paired_offset) = match load.kind {
        SelectedInstructionKind::Load64 { byte_offset: 8 } => (1usize, 1usize, None),
        SelectedInstructionKind::Load64Pair { byte_offset: 0 } => (2usize, 2usize, Some(0u32)),
        SelectedInstructionKind::Load64Pair { byte_offset: 8 } => (1usize, 2usize, Some(16u32)),
        _ => return None,
    };
    let mut inputs = load.vreg_uses();
    let base = inputs.next()?;
    if inputs.next().is_some() {
        return None;
    }
    let mut outputs = load.vreg_defs();
    let first_output = outputs.next()?;
    let second_output = outputs.next();
    if outputs.next().is_some() {
        return None;
    }
    match expected_outputs {
        1 => {
            if second_output.is_some() {
                return None;
            }
        }
        2 => {
            let second = second_output?;
            if first_output == second {
                return None;
            }
        }
        _ => return None,
    }
    let length_def = load.operands.get(length_operand)?;
    if length_def.access != RegisterOperandAccess::Def {
        return None;
    }
    let result = length_def.virtual_register;
    let VirtualRegisterOrigin::StructuralParameter {
        place,
        parameter_index,
    } = function.virtual_register(base)?.origin
    else {
        return None;
    };
    let register = function.virtual_register(result)?;
    let ScalarType::Integer(word) = register.scalar_type else {
        return None;
    };
    if contract.parameters.get(parameter_index)?.semantic.place != place
        || word.bits() != Some(64)
        || word.sign() != IntegerSign::Unsigned
        || word.is_address()
        || !matches!(
            register.origin,
            VirtualRegisterOrigin::InstructionScratch { instruction, operand }
                if instruction == load.id && operand == length_operand as u16
        )
    {
        return None;
    }
    let matches_descriptor_origin = |row: &selected_instructions::SelectedMemoryAccess| -> bool {
        if row.byte_count != 8 || row.role != SelectedMemoryAccessRole::ReadPlace {
            return false;
        }
        let caller_owned = row.place == place
            && row.origin == SelectedMemoryAccessOrigin::Block(block.source_block());
        let inlined_owned = allowed_inlined_place.is_some_and(|(call_op, callee_place)| {
            row.place == callee_place
                && row.origin == SelectedMemoryAccessOrigin::Operation(call_op)
        });
        caller_owned || inlined_owned
    };
    let mut length_reads = 0usize;
    let mut paired_reads = 0usize;
    let mut total_records = 0usize;
    for row in function
        .memory_accesses
        .iter()
        .filter(|row| row.instruction == load.id)
    {
        total_records += 1;
        if !matches_descriptor_origin(row) {
            return None;
        }
        if row.byte_offset == 8 {
            length_reads += 1;
        } else if paired_offset.is_some_and(|offset| row.byte_offset == offset) {
            paired_reads += 1;
        } else {
            return None;
        }
    }
    let expected_max_records = if paired_offset.is_some() { 2 } else { 1 };
    if length_reads != 1
        || paired_reads > usize::from(paired_offset.is_some())
        || total_records == 0
        || total_records > expected_max_records
    {
        return None;
    }
    // Reject any use before the load or any second definition of `base` or `result`
    // anywhere in the function so the entry load dominates every use of the length word.
    if block.instructions[..at]
        .iter()
        .any(|row| row.vreg_uses().any(|id| id == result))
    {
        return None;
    }
    for candidate_block in &function.blocks {
        for row in
            candidate_block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(
                    &candidate_block.terminator,
                )))
        {
            if !std::ptr::eq(row, load) && row.vreg_defs().any(|id| id == base || id == result) {
                return None;
            }
        }
    }
    Some((place, result))
}

/// On canonical slices, the parameter carries the borrow and the shape
/// carries no access. Only use this after `fixed_shape` has checked that
/// parameter against the lowered contract and descriptor type.
pub(super) fn matching_length(
    shape: &StructuralTypeShape,
    instruction: &LegalizedScalarInstruction,
) -> Option<(PlaceId, ValueId)> {
    let elements = match shape {
        StructuralTypeShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => false,
        StructuralTypeShape::ElementView {
            access: None | Some(StructuralAccess::SharedBorrow),
            ..
        } => true,
        StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView {
            access:
                Some(
                    StructuralAccess::MutableBorrow
                    | StructuralAccess::Owned
                    | StructuralAccess::WriteOnlyBorrow,
                ),
            ..
        }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return None,
    };
    observed_length(instruction, elements)
}

/// Return the canonical first legal observation of an immutable borrowed
/// parameter's length in `function`.
pub(super) fn canonical_parameter_length(
    module: &TerminalModule,
    function: &LegalizedScalarFunction,
    place: PlaceId,
) -> Option<ValueId> {
    let contract = function.structural.as_ref()?;
    let shape = fixed_shape(module, contract, place)?;
    function.instructions().find_map(|row| {
        let (source, value) = matching_length(shape, row)?;
        (source == place).then_some(value)
    })
}

/// The only extra identities here are immutable length words that were
/// actually hoisted. Use the first legal observation of each word as its
/// name in the audit. The entry load itself dominates every use.
pub(super) fn collect_hoisted(
    module: &TerminalModule,
    function: &LegalizedScalarFunction,
    plan: &selected_instructions::SelectedInstructionPlan,
    definitions: &mut super::OperandDefinitions,
) {
    let Some(contract) = &function.structural else {
        return;
    };
    let Some(selected) = plan.function(function.machine) else {
        // Pruned inlined callees still have immutable borrowed slice parameters
        // whose repeated legal length observations share one canonical identity.
        for parameter in &contract.parameters {
            let place = parameter.semantic.place;
            let Some(shape) = fixed_shape(module, contract, place) else {
                continue;
            };
            let mut names = function.instructions().filter_map(|row| {
                let (source, value) = matching_length(shape, row)?;
                (source == place).then_some(value)
            });
            let Some(first) = names.next() else {
                continue;
            };
            definitions
                .forwarded
                .extend(names.map(|value| (function.machine, value, first)));
        }
        return;
    };
    let Some(entry) = selected.block(selected.entry_block) else {
        return;
    };
    if entry.source_block() != function.entry_block {
        return;
    }
    for at in 0..entry.instructions.len() {
        let Some((place, register)) =
            verified_descriptor_length_load(selected, entry, at, contract, None)
        else {
            continue;
        };
        let Some(shape) = fixed_shape(module, contract, place) else {
            continue;
        };
        let mut names = function.instructions().filter_map(|row| {
            let (source, value) = matching_length(shape, row)?;
            (source == place).then_some(value)
        });
        let Some(first) = names.next() else { continue };
        definitions
            .hoisted
            .push((function.machine, register, first));
        definitions
            .forwarded
            .extend(names.map(|value| (function.machine, value, first)));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use legalized_operations::LegalizedValueDefinition;
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{BlockId, ClosedIntegerType, OperationId, StructuralTypeId};
    use terminal_psi::{ByteSequenceCarrier, StructuralArgument, StructuralPathSegment};

    #[test]
    fn only_shared_observations_of_the_same_whole_view_are_entry_extents() {
        let place = PlaceId::new(1).unwrap();
        let value = ValueId::new(3).unwrap();
        let length = |path, access, length_byte_offset, bits| LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            result: Some(LegalizedValueDefinition {
                value,
                scalar_type: ClosedScalarType::Integer(
                    ClosedIntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
                ),
                definition_site: ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: 0,
                },
            }),
            kind: LegalizedScalarInstructionKind::ByteSequenceLength {
                source: StructuralArgument {
                    place,
                    path,
                    access,
                },
                indices: Vec::new(),
                length_byte_offset,
            },
            work: Vec::new(),
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: Vec::new(),
        };
        let shared = StructuralAccess::SharedBorrow;
        let bytes = |access| {
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access })
        };
        let elements = |access| StructuralTypeShape::ElementView {
            element: StructuralTypeId::new(1).unwrap(),
            access,
        };
        let byte_length = length(vec![], shared, 8, 64);
        let mut element_length = byte_length.clone();
        element_length.kind = LegalizedScalarInstructionKind::ElementViewLength {
            source: StructuralArgument {
                place,
                path: Vec::new(),
                access: shared,
            },
            indices: Vec::new(),
            length_byte_offset: 8,
        };
        for access in [None, Some(shared)] {
            assert_eq!(
                matching_length(&bytes(access), &byte_length),
                Some((place, value))
            );
            assert_eq!(
                matching_length(&elements(access), &element_length),
                Some((place, value))
            );
            assert_eq!(matching_length(&bytes(access), &element_length), None);
            assert_eq!(matching_length(&elements(access), &byte_length), None);
        }
        let mutable = Some(StructuralAccess::MutableBorrow);
        assert_eq!(matching_length(&bytes(mutable), &byte_length), None);
        assert_eq!(matching_length(&elements(mutable), &element_length), None);
        let observe = |path, access, offset, bits| {
            matching_length(&bytes(None), &length(path, access, offset, bits))
        };
        assert_eq!(observe(vec![], shared, 8, 64), Some((place, value)));
        assert_eq!(
            observe(vec![StructuralPathSegment::Referent], shared, 8, 64),
            None
        );
        assert_eq!(
            observe(vec![], StructuralAccess::MutableBorrow, 8, 64),
            None
        );
        assert_eq!(observe(vec![], shared, 0, 64), None);
        assert_eq!(observe(vec![], shared, 8, 32), None);
    }
}
