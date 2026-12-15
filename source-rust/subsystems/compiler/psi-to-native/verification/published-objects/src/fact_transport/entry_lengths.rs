//! Immutable extents of borrowed byte views. Selection can keep the entry
//! length in a register across a loop even if the loop writes individual
//! bytes. This does not apply to a writable slot holding a descriptor.

use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
    LegalizedStructuralContract,
};
use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, MachineId, PlaceId, StructuralPlaceKind, ValueId,
};
use terminal_psi::{ByteSequenceCarrier, StructuralAccess, StructuralTypeShape, TerminalModule};

fn length(instruction: &LegalizedScalarInstruction) -> Option<(PlaceId, ValueId)> {
    let LegalizedScalarInstructionKind::ByteSequenceLength {
        source,
        indices,
        length_byte_offset: 8,
    } = &instruction.kind
    else {
        return None;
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

fn fixed_view(
    module: &TerminalModule,
    contract: &LegalizedStructuralContract,
    place: PlaceId,
) -> bool {
    let Some(declaration) = contract.structural_place(place) else {
        return false;
    };
    let StructuralPlaceKind::Parameter { position } = declaration.kind else {
        return false;
    };
    let mut matches = contract
        .parameters
        .iter()
        .filter(|row| row.semantic.place == place);
    let (Some(parameter), None) = (matches.next(), matches.next()) else {
        return false;
    };
    let semantic = &parameter.semantic;
    let target = &parameter.target;
    let Some(ty) = module.structural_type(semantic.structural_type) else {
        return false;
    };
    semantic.position == position
        && target.place == place
        && target.structural_type == semantic.structural_type
        && target.access == semantic.access
        && target.multiplicity == semantic.multiplicity
        && matches!(
            ty.shape,
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None })
        )
        && terminal_semantics::view_descriptor_parameter(semantic, std::iter::once(ty))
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
    first.retain(|&(place, _)| fixed_view(module, contract, place));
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
