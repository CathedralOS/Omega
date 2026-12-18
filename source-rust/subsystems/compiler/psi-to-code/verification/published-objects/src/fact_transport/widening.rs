// Verifies value-preserving integer widenings and sealed exact casts so selected exact operands can alias their normalized source registers.

#![deny(clippy::wildcard_enum_match_arm)]
use super::{build_vreg_source_value_table, extract_selected_exact_instruction};
use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarInstructionKind,
};
use operation_evidence::provenance::ValueDefinitionSite;
use selected_instructions::{SelectedInstructionPlan, VirtualRegisterOrigin};
use semantic_vocabulary::{
    ClosedScalarType, IntegerCarrier, MachineId, ObligationId, OperationId, ScalarType, ValueId,
};

type VerifiedSite = (MachineId, OperationId, ObligationId, [u8; 32]);

type SelectedRead = (ValueId, Option<(ScalarType, ValueDefinitionSite)>);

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
    // Raw external entries may arrive with unnormalized upper bits, so we cannot
    // treat narrow source registers as equivalent to widened values there.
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
    // The audit indexes operands by SSA value. Check every register actually
    // read by an exact instruction for that value, including propagated copies.
    // When `machine` has been inlined into one or more callers, also scan those
    // callers for exact instructions owned by `machine` whose operand registers
    // are defined by instructions owned by `machine`.
    let is_inlined = plan
        .contracts
        .inlined_callees()
        .binary_search_by_key(&machine, |row| row.callee)
        .is_ok();
    let mut uses = Vec::new();
    if let Some(selected) = plan.function(machine) {
        let sources = build_vreg_source_value_table(selected);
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
                            VirtualRegisterOrigin::EntryParameter { .. }
                            | VirtualRegisterOrigin::BlockParameter { .. }
                            | VirtualRegisterOrigin::InstructionResult { .. }
                            | VirtualRegisterOrigin::ActivationOwner
                            | VirtualRegisterOrigin::InstructionScratch { .. }
                            | VirtualRegisterOrigin::StructuralObservation { .. }
                            | VirtualRegisterOrigin::ScalarAbiAddress { .. }
                            | VirtualRegisterOrigin::SpillAddress { .. }
                            | VirtualRegisterOrigin::StructuralParameter { .. }
                            | VirtualRegisterOrigin::AbiTransport { .. } => None,
                        });
                uses.push((value, carrier));
            }
        }
    }
    if is_inlined {
        for caller in &plan.functions {
            for instruction in caller.blocks.iter().flat_map(|block| &block.instructions) {
                if instruction.provenance.inlined_machine() != Some(machine)
                    || extract_selected_exact_instruction(instruction.kind).is_none()
                {
                    continue;
                }
                for id in instruction.vreg_uses() {
                    let Some(register) = caller.virtual_register(id) else {
                        continue;
                    };
                    if let VirtualRegisterOrigin::InstructionResult {
                        instruction: def_id,
                        source_value,
                    } = register.origin
                        && caller
                            .blocks
                            .iter()
                            .flat_map(|block| &block.instructions)
                            .find(|inst| inst.id == def_id)
                            .is_some_and(|def_inst| {
                                def_inst.provenance.inlined_machine() == Some(machine)
                            })
                    {
                        uses.push((
                            source_value,
                            register
                                .definition_site
                                .map(|site| (register.scalar_type, site)),
                        ));
                    }
                }
            }
        }
    }
    if uses.is_empty() {
        return Vec::new();
    }
    super::sort_by_key_if_needed(&mut uses, |row| row.0);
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
    super::sort_by_key_if_needed(&mut definitions, |row| row.0);
    // Every use collected above (both local and inlined `InstructionResult`
    // reads owned by `machine`) carries the register's verified `(scalar_type,
    // definition_site)`.
    verified_aliases(
        machine,
        function.instructions(),
        single_edge,
        evidence,
        &definitions,
        &uses,
        true,
    )
}

fn verified_aliases<'a>(
    machine: MachineId,
    instructions: impl Iterator<Item = &'a LegalizedScalarInstruction>,
    single_edge: &[(MachineId, ValueId, ValueId)],
    evidence: &[VerifiedSite],
    definitions: &[(ValueId, ClosedScalarType, ValueDefinitionSite)],
    uses: &[SelectedRead],
    local: bool,
) -> Vec<(MachineId, ValueId, ValueId)> {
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
    let mut widen_edges: Vec<(ValueId, ValueId, ClosedScalarType)> = Vec::new();
    for row in instructions {
        if let Some((result, operand, source)) = widening(row) {
            if definition(operand).is_none_or(|(ty, _)| ty != source) {
                continue;
            }
            widen_edges.push((result, operand, source));
            continue;
        }
        // Only the checked exact conversion at this site proves that
        // either register can stand for the same mathematical integer.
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
            && definition(result.value) == Some((result.scalar_type, result.definition_site))
        {
            if present(result.value, result.scalar_type) {
                aliases.push((machine, operand, result.value));
            }
            if local
                && source_type.carrier() == IntegerCarrier::Fixed
                && target.carrier() == IntegerCarrier::Fixed
                && present(operand, ClosedScalarType::Integer(source_type))
            {
                aliases.push((machine, result.value, operand));
            }
        }
    }
    super::sort_by_key_if_needed(&mut widen_edges, |edge| edge.0);
    // Selection can bind a chain of value-preserving widenings (e.g.
    // `i16 -> i32 -> i64` or `u8 -> u16 -> u32 -> u64`) directly to the
    // normalized source register; follow verified widening hops transitively.
    for &(result, initial_operand, initial_source) in &widen_edges {
        let mut current_operand = initial_operand;
        let mut current_source = initial_source;
        // Cap transitive widening chains at 8 hops to guard against cyclic synthetic IR.
        for _ in 0..8 {
            // A policy removal can pass a captured value through a single
            // successor parameter. Follow at most that one parallel binding.
            let incoming = single_edge
                .binary_search_by_key(&current_operand, |row| row.1)
                .ok()
                .map(|position| single_edge[position].2);
            for origin in [Some(current_operand), incoming].into_iter().flatten() {
                if present(origin, current_source) {
                    aliases.push((machine, result, origin));
                }
            }
            let next_edge = widen_edges
                .binary_search_by_key(&current_operand, |edge| edge.0)
                .ok()
                .map(|position| widen_edges[position]);
            let Some((_, parent_operand, parent_source)) = next_edge else {
                break;
            };
            if parent_operand == current_operand || parent_operand == result {
                break;
            }
            current_operand = parent_operand;
            current_source = parent_source;
        }
    }
    aliases
}

#[cfg(test)]
mod tests {
    use super::*;
    use legalized_operations::LegalizedValueDefinition;
    use operation_evidence::provenance::EffectLink;
    use optimization_core::AcceptedObligationFactIdentity;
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

    #[test]
    fn elided_exact_cast_requires_its_seal_and_its_actual_typed_input() {
        let machine = MachineId::new(1).unwrap();
        let operation = OperationId::new(5).unwrap();
        let obligation = ObligationId::new(6).unwrap();
        let operand = ValueId::new(5).unwrap();
        let result = ValueId::new(6).unwrap();
        let source_type = ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let source = ClosedScalarType::Integer(source_type);
        let target =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let input_site = ValueDefinitionSite::FunctionParameter(0);
        let result_site = ValueDefinitionSite::Node {
            block: BlockId::new(1).unwrap(),
            node: 0,
        };
        let cast = LegalizedScalarInstruction {
            operation,
            result: Some(LegalizedValueDefinition {
                value: result,
                scalar_type: target,
                definition_site: result_site,
            }),
            kind: LegalizedScalarInstructionKind::IntegerExactCast {
                operand,
                source_type,
                obligation,
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([1; 32]),
            },
            work: Vec::new(),
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: Vec::new(),
        };
        let seal = (machine, operation, obligation, [1; 32]);
        let input = (operand, Some((source.as_checking(), input_site)));
        let output = (result, Some((target.as_checking(), result_site)));
        let definitions = [(operand, source, input_site), (result, target, result_site)];
        let aliases = |seals: &[VerifiedSite], reads: &[SelectedRead], local| {
            verified_aliases(
                machine,
                std::iter::once(&cast),
                &[],
                seals,
                &definitions,
                reads,
                local,
            )
        };
        assert_eq!(
            aliases(&[seal], &[input], true),
            [(machine, result, operand)]
        );
        assert_eq!(
            aliases(&[seal], &[output], true),
            [(machine, operand, result)]
        );
        assert!(aliases(&[], &[input], true).is_empty());
        assert!(aliases(&[seal], &[], true).is_empty());
        assert!(aliases(&[seal], &[input], false).is_empty());
        for wrong in [
            (MachineId::new(2).unwrap(), operation, obligation, seal.3),
            (machine, OperationId::new(7).unwrap(), obligation, seal.3),
            (machine, operation, ObligationId::new(7).unwrap(), seal.3),
            (machine, operation, obligation, [2; 32]),
        ] {
            assert!(aliases(&[wrong], &[input], true).is_empty());
        }
        for wrong in [
            None,
            Some((target.as_checking(), input_site)),
            Some((source.as_checking(), result_site)),
        ] {
            assert!(aliases(&[seal], &[input, (operand, wrong)], true).is_empty());
        }
    }
}
