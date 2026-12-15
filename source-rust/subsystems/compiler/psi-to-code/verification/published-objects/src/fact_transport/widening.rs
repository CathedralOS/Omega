//! Selection can bind an IntegerWiden result directly to the normalized
//! source register. A proved exact cast can also supply its input during
//! optimization. A raw external entry may contain unknown upper bits.

use super::{build_vreg_source_value_table, extract_selected_exact_instruction};
use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
};
use selected_instructions::{SelectedInstructionPlan, VirtualRegisterOrigin};
use semantic_vocabulary::{ClosedScalarType, MachineId, ObligationId, OperationId, ValueId};

type VerifiedSite = (MachineId, OperationId, ObligationId, [u8; 32]);

fn widening(row: &LegalizedScalarInstruction) -> Option<(ValueId, ValueId, ClosedScalarType)> {
    let LegalizedScalarInstructionKind::IntegerWiden {
        operand,
        source_type,
    } = row.kind
    else {
        return None;
    };
    let result = row.result?;
    let ClosedScalarType::Integer(target) = result.scalar_type else {
        return None;
    };
    (row.ownership.is_empty()
        && operand != result.value
        && source_type.bits() < target.bits()
        && target.bits() <= 64
        && source_type.as_checking().can_widen_to(target.as_checking()))
    .then_some((
        result.value,
        operand,
        ClosedScalarType::Integer(source_type),
    ))
}

pub(super) fn collect(
    function: &LegalizedScalarFunction,
    plan: &SelectedInstructionPlan,
    single_edge: &[(MachineId, ValueId, ValueId)],
    evidence: &[VerifiedSite],
) -> Vec<(MachineId, ValueId, ValueId)> {
    let machine = function.machine;
    if plan.contracts.requires_entry_integer_normalization(machine)
        || !function.instructions().any(|row| {
            matches!(
                row.kind,
                LegalizedScalarInstructionKind::IntegerWiden { .. }
                    | LegalizedScalarInstructionKind::IntegerExactCast { .. }
            )
        })
    {
        return Vec::new();
    }
    let Some(selected) = plan.function(machine) else {
        return Vec::new();
    };
    // The audit indexes operands by SSA value. Check every register actually
    // read by an exact instruction for that value, including propagated copies.
    let sources = build_vreg_source_value_table(selected);
    let mut uses = Vec::new();
    for instruction in selected.blocks.iter().flat_map(|block| &block.instructions) {
        if extract_selected_exact_instruction(instruction.kind).is_none() {
            continue;
        }
        for id in instruction.vreg_uses() {
            let Some(&Some(value)) = sources.get(id.0 as usize) else {
                continue;
            };
            let carrier =
                selected
                    .virtual_register(id)
                    .and_then(|register| match register.origin {
                        VirtualRegisterOrigin::EntryParameter { source_value, .. }
                        | VirtualRegisterOrigin::BlockParameter { source_value, .. }
                        | VirtualRegisterOrigin::InstructionResult { source_value, .. }
                            if source_value == value =>
                        {
                            Some((register.scalar_type, register.definition_site?))
                        }
                        _ => None,
                    });
            uses.push((value, carrier));
        }
    }
    if uses.is_empty() {
        return Vec::new();
    }
    uses.sort_unstable_by_key(|row| row.0);
    let mut definitions: Vec<_> = function
        .parameters
        .iter()
        .map(|row| (row.value, row.scalar_type, row.definition_site))
        .chain(
            function
                .block_parameters()
                .chain(
                    function
                        .instructions()
                        .filter_map(|row| row.result.as_ref()),
                )
                .map(|row| (row.value, row.scalar_type, row.definition_site)),
        )
        .collect();
    definitions.sort_unstable_by_key(|row| row.0);
    let definition = |value| {
        let start = definitions.partition_point(|row| row.0 < value);
        let &(found, scalar, site) = definitions.get(start)?;
        (found == value && definitions.get(start + 1).is_none_or(|row| row.0 != value))
            .then_some((scalar, site))
    };

    let present = |value, scalar: ClosedScalarType| {
        let Some((ty, site)) = definition(value) else {
            return false;
        };
        let start = uses.partition_point(|row| row.0 < value);
        let mut reads = uses[start..]
            .iter()
            .take_while(|row| row.0 == value)
            .peekable();
        ty == scalar
            && reads.peek().is_some()
            && reads.all(|row| row.1 == Some((ty.as_checking(), site)))
    };

    let mut aliases = Vec::new();
    for (result, operand, source) in function.instructions().filter_map(widening) {
        if definition(operand).is_none_or(|(ty, _)| ty != source) {
            continue;
        }
        // A policy removal can pass a captured value through a single
        // successor parameter. Follow at most that one parallel binding.
        let incoming = single_edge
            .binary_search_by_key(&operand, |row| row.1)
            .ok()
            .map(|position| single_edge[position].2);
        for origin in [Some(operand), incoming].into_iter().flatten() {
            if present(origin, source) {
                aliases.push((machine, result, origin));
            }
        }
    }
    // Replacing an input with the result of a narrowing cast is legal only
    // with the checked cast at this very site. An unchecked mask or a
    // representation view is not evidence of an unchanged integer.
    for row in function.instructions() {
        let LegalizedScalarInstructionKind::IntegerExactCast {
            operand,
            source_type,
            obligation,
            accepted_fact,
        } = row.kind
        else {
            continue;
        };
        let Some(result) = row.result else { continue };
        let ClosedScalarType::Integer(target) = result.scalar_type else {
            continue;
        };
        if source_type.bits() <= 64
            && target.bits() <= 64
            && operand != result.value
            && row.ownership.is_empty()
            && accepted_fact.bytes() != [0; 32]
            && evidence
                .binary_search(&(machine, row.operation, obligation, accepted_fact.bytes()))
                .is_ok()
            && definition(operand)
                .is_some_and(|(ty, _)| ty == ClosedScalarType::Integer(source_type))
            && present(result.value, result.scalar_type)
        {
            aliases.push((machine, operand, result.value));
        }
    }
    aliases
}

#[cfg(test)]
mod tests {
    use super::*;
    use legalized_operations::LegalizedValueDefinition;
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{BlockId, ClosedIntegerType, IntegerSign, OperationId};

    #[test]
    fn widening_requires_a_value_preserving_single_register_conversion() {
        use IntegerSign::{Signed, Unsigned};
        let input = ValueId::new(1).unwrap();
        let result = ValueId::new(2).unwrap();
        let integer = |sign, bits| ClosedIntegerType::new(sign, bits).unwrap();
        let conversion = |source_type, target| {
            widening(&LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: Some(LegalizedValueDefinition {
                    value: result,
                    scalar_type: ClosedScalarType::Integer(target),
                    definition_site: ValueDefinitionSite::Node {
                        block: BlockId::new(1).unwrap(),
                        node: 0,
                    },
                }),
                kind: LegalizedScalarInstructionKind::IntegerWiden {
                    operand: input,
                    source_type,
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                ownership: Vec::new(),
            })
        };
        for sign in [Unsigned, Signed] {
            let narrow = integer(sign, 32);
            let wide = integer(sign, 64);
            assert_eq!(
                conversion(narrow, wide),
                Some((result, input, ClosedScalarType::Integer(narrow)))
            );
            assert_eq!(conversion(wide, narrow), None);
            assert_eq!(conversion(narrow, narrow), None);
            assert_eq!(conversion(wide, integer(sign, 128)), None);
        }
        assert_eq!(conversion(integer(Signed, 32), integer(Unsigned, 64)), None);
    }
}
