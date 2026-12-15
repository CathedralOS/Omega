//! Immutable extents of borrowed byte views. Selection can keep the entry
//! length in a register across a loop even if the loop writes individual
//! bytes. This does not apply to a writable slot holding a descriptor.

use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    LegalizedStructuralContract,
};
use selected_instructions::{
    SelectedBlock, SelectedFunction, SelectedInstructionKind, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, MachineId, PlaceId, ScalarType, StructuralPlaceKind, ValueId,
};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape, TerminalModule};

fn length(instruction: &LegalizedScalarInstruction) -> Option<(PlaceId, ValueId)> {
    observed_length(instruction, false)
}

fn observed_length(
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
    let ClosedScalarType::Integer(word) = result.scalar_type else {
        return None;
    };
    (word.sign() == IntegerSign::Unsigned
        && word.bits() == 64
        && source.path.is_empty()
        && indices.is_empty()
        && source.access == StructuralAccess::SharedBorrow
        && instruction.ownership.is_empty())
    .then_some((source.place, result.value))
}

fn fixed_shape<'a>(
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
    (semantic.position == position
        && target.place == place
        && target.structural_type == semantic.structural_type
        && target.access == semantic.access
        && target.multiplicity == semantic.multiplicity
        && (ty.shape.is_canonical_view_descriptor()
            || semantic.access == StructuralAccess::SharedBorrow)
        && terminal_semantics::view_descriptor_parameter(semantic, std::iter::once(ty)))
    .then_some(&ty.shape)
}

pub(super) fn collect(
    module: &TerminalModule,
    function: &LegalizedScalarFunction,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    let (Some(contract), Some(entry)) = (
        function.structural.as_ref(),
        function.block(function.entry_block),
    ) else {
        return;
    };
    // Use only the first length in the entry block. It dominates all later
    // observations. No relation is inferred between two arbitrary reads.
    let mut first: Vec<_> = entry.instructions.iter().filter_map(length).collect();
    first.sort_by_key(|&(place, _)| place);
    first.dedup_by_key(|row| row.0);
    first.retain(|&(place, _)| {
        matches!(
            fixed_shape(module, contract, place),
            Some(StructuralTypeShape::ByteSequence(
                ByteSequenceCarrier::BorrowedView { access: None }
            ))
        )
    });
    if first.is_empty() {
        return;
    }
    for (place, value) in function.instructions().filter_map(length) {
        if let Ok(at) = first.binary_search_by_key(&place, |row| row.0)
            && first[at].1 != value
        {
            forwarded.push((function.machine, value, first[at].1));
        }
    }
}

/// Selection can move an invariant descriptor read to entry before any
/// source-level length is evaluated. Only a load of the length word from
/// the original borrowed parameter, with its own memory record, qualifies.
fn hoisted_length(
    function: &SelectedFunction,
    entry: &SelectedBlock,
    at: usize,
    contract: &LegalizedStructuralContract,
) -> Option<(PlaceId, VirtualRegisterId)> {
    let load = &entry.instructions[at];
    if !matches!(
        load.kind,
        SelectedInstructionKind::Load64 { byte_offset: 8 }
    ) {
        return None;
    }
    let mut inputs = load.vreg_uses();
    let mut outputs = load.vreg_defs();
    let base = inputs.next()?;
    let result = outputs.next()?;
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
    if inputs.next().is_some()
        || outputs.next().is_some()
        || contract.parameters.get(parameter_index)?.semantic.place != place
        || word.bits() != Some(64)
        || word.sign() != IntegerSign::Unsigned
        || word.is_address()
        || !matches!(register.origin, VirtualRegisterOrigin::InstructionScratch { instruction, operand: 1 } if instruction == load.id)
    {
        return None;
    }
    let mut records = function
        .memory_accesses
        .iter()
        .filter(|row| row.instruction == load.id);
    let read = records.next()?;
    if records.next().is_some()
        || read.place != place
        || read.byte_offset != 8
        || read.byte_count != 8
        || read.role != SelectedMemoryAccessRole::ReadPlace
        || read.origin != SelectedMemoryAccessOrigin::Block(entry.source_block())
        || entry.instructions[..at]
            .iter()
            .any(|row| row.vreg_uses().any(|id| id == result))
    {
        return None;
    }
    for block in &function.blocks {
        for row in block
            .instructions
            .iter()
            .chain(std::iter::once(terminator_instruction(&block.terminator)))
        {
            if !std::ptr::eq(row, load) && row.vreg_defs().any(|id| id == base || id == result) {
                return None;
            }
        }
    }
    Some((place, result))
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
        return;
    };
    let Some(entry) = selected.block(selected.entry_block) else {
        return;
    };
    if entry.source_block() != function.entry_block {
        return;
    }
    for at in 0..entry.instructions.len() {
        let Some((place, register)) = hoisted_length(selected, entry, at, contract) else {
            continue;
        };
        let Some(shape) = fixed_shape(module, contract, place) else {
            continue;
        };
        let elements = match shape {
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::SharedBorrow),
            }) => false,
            StructuralTypeShape::ElementView {
                access: Some(StructuralAccess::SharedBorrow),
                ..
            } => true,
            _ => continue,
        };
        let mut names = function.instructions().filter_map(|row| {
            let (source, value) = observed_length(row, elements)?;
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
    use semantic_vocabulary::{BlockId, ClosedIntegerType, OperationId};
    use terminal_psi::{StructuralArgument, StructuralPathSegment};

    #[test]
    fn only_a_shared_whole_byte_length_is_an_entry_extent() {
        let place = PlaceId::new(1).unwrap();
        let value = ValueId::new(3).unwrap();
        let observe = |path, access, length_byte_offset, bits| {
            length(&LegalizedScalarInstruction {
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
            })
        };
        let shared = StructuralAccess::SharedBorrow;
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
