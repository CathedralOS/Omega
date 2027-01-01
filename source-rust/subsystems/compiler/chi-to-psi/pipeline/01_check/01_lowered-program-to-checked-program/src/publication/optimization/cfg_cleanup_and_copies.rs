// Control-flow simplification, dead-block compaction, and copy/algebraic propagation.

use super::*;

/// Collects values referenced by proof tables, contracts, or pre-indexed
/// scalar qualification records so optimization keeps their definitions intact
/// for re-checking.
pub(super) fn protected_values_with_qualification_slice(
    machine: &TerminalMachine,
    tables: &MachineTables,
    qualification_values: &[ValueId],
) -> IdSet<ValueId> {
    let mut protected = protected_values_without_qualifications(machine, tables);
    for &value_id in qualification_values {
        protected.insert(value_id);
    }
    protected
}

fn protected_values_without_qualifications(
    machine: &TerminalMachine,
    tables: &MachineTables,
) -> IdSet<ValueId> {
    let mut protected = IdSet::default();
    // Branch cleanup can unwrap the condition used to reach a crash. Its
    // original value still appears in the proof, outside runtime operands.
    for block in &machine.blocks {
        if let Terminator::Crash { site_guard, .. } = &block.terminator {
            for predicate in site_guard {
                predicate.proposition().visit_value_ids(|id| {
                    protected.insert(id);
                });
            }
        }
    }
    for (_, row) in tables.knowledge.iter() {
        if let Some((values, true)) = tables.propositions.value_inputs(row.proposition) {
            for &value in values {
                protected.insert(value);
            }
        } else if let Some(proposition) = tables.propositions.get(row.proposition) {
            proposition.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
    }
    for (_, row) in tables.obligations.iter() {
        match row.kind {
            ObligationKind::IntegerWidthPositive { parameter } => {
                protected.insert(parameter);
            }
            ObligationKind::RecordIndexCompatibility { index } => {
                if let Some(proposition) = tables.record_index_equalities.get(index as usize) {
                    proposition.visit_value_ids(|id| {
                        protected.insert(id);
                    });
                }
            }
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::OperationSafety { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => {}
        }
    }
    for clause in &machine.contract.requires {
        clause.visit_value_ids(|id| {
            protected.insert(id);
        });
    }
    for clause in &machine.contract.ensures {
        clause.proposition.visit_value_ids(|id| {
            protected.insert(id);
        });
    }
    for term in &tables.erased_field_terms {
        term.term.visit_value_ids(|id| {
            protected.insert(id);
            true
        });
    }
    for (_, invocation) in tables.invocations.iter() {
        if let Callee::Selected { callable } = invocation.callee {
            protected.insert(callable);
        }
        for actual in &invocation.actuals {
            if let Actual::Value(id) = *actual {
                protected.insert(id);
            }
        }
    }
    for (_, contract) in tables.collection_contracts.iter() {
        if let Some(length) = contract.collection_length {
            protected.insert(length);
        }
        if let Some(extent) = &contract.extent {
            extent.visit_value_ids(|id| {
                protected.insert(id);
                true
            });
        }
        for &actual in &contract.scalar_actuals {
            protected.insert(actual);
        }
        for clause in &contract.requires {
            clause.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
        for clause in &contract.ensures {
            clause.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
    }
    if let Some(terminal_psi::TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc {
        for cycle in cycles {
            for (_, observation) in cycle.observations.iter() {
                protected.insert(observation.value);
            }
        }
    }
    protected
}

pub(super) fn obligation_edges(machine: &TerminalMachine, tables: &MachineTables) -> IdSet<EdgeId> {
    let mut edges = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ProgramPoint::Edge(edge) = row.created_at {
            edges.insert(edge);
        }
        if let ObligationKind::TheoremRequirement { edge, .. }
        | ObligationKind::RankComparison { edge, .. } = row.kind
        {
            edges.insert(edge);
        }
    }
    match &machine.ranked_scc {
        Some(terminal_psi::TerminalRankedScc::Natural(cycles)) => {
            for cycle in cycles {
                for edge in &cycle.edges {
                    edges.insert(edge.edge);
                }
            }
        }
        Some(terminal_psi::TerminalRankedScc::SynchronizationRetry(cycles)) => {
            for cycle in cycles {
                for edge in &cycle.edges {
                    edges.insert(edge.edge);
                }
            }
        }
        None => {}
    }
    edges
}

pub(super) fn same_successor_effect(left: &SuccessorEdge, right: &SuccessorEdge) -> bool {
    left.target == right.target
        && left.arguments == right.arguments
        && left.erased_arguments == right.erased_arguments
        && left.erased_proof_arguments == right.erased_proof_arguments
        && left.structural_arguments == right.structural_arguments
        && left.cleanup_actions == right.cleanup_actions
}

pub(super) fn jump_from_successor(successor: SuccessorEdge) -> Terminator {
    Terminator::Jump {
        edge: successor.edge,
        target: successor.target,
        arguments: successor.arguments,
        erased_arguments: successor.erased_arguments,
        erased_proof_arguments: successor.erased_proof_arguments,
        structural_arguments: successor.structural_arguments,
        cleanup_actions: successor.cleanup_actions,
    }
}

pub(super) fn block_index(id: BlockId) -> usize {
    usize::try_from(id.get() - 1).expect("checked block ordinal")
}

/// Simplifies conditionals with negated conditions (swapping arms), constant
/// conditions, or identical arms when any dropped edge has no proof check and
/// its target stays reachable elsewhere.
#[cfg(test)]
pub(super) fn cleanup_control_flow(machine: &mut TerminalMachine, tables: &mut MachineTables) {
    let mut snapshot = LazyMachineSnapshot::default();
    cleanup_control_flow_lazy(machine, tables, &mut snapshot);
}

pub(super) fn cleanup_control_flow_lazy(
    machine: &mut TerminalMachine,
    tables: &mut MachineTables,
    snapshot: &mut LazyMachineSnapshot,
) {
    let mut boolean_constants: IdTable<ValueId, Option<bool>> =
        runtime_value_table(machine, tables, None);
    let mut boolean_unwraps: IdTable<ValueId, Option<(ValueId, bool)>> =
        runtime_value_table(machine, tables, None);
    let mut incoming_count = vec![0usize; machine.blocks.len()];
    if !machine.blocks.is_empty() {
        incoming_count[block_index(machine.entry)] += 1;
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            if let (Some(result), OperationKind::BooleanConstant { value }) =
                (operation.result.scalar(), &operation.kind)
                && let Some(slot) = boolean_constants.get_mut(result.id)
            {
                *slot = Some(*value);
            }
        }
        for target in block.terminator.successor_targets() {
            incoming_count[block_index(target)] += 1;
        }
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            let unwrap = match operation.kind {
                OperationKind::BooleanNot { operand } => Some((operand, true)),
                OperationKind::BooleanEqual { left, right } => {
                    if let Some(Some(value)) = boolean_constants.get(right).copied() {
                        Some((left, !value))
                    } else if let Some(Some(value)) = boolean_constants.get(left).copied() {
                        Some((right, !value))
                    } else {
                        None
                    }
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => None,
            };
            if let (Some(unwrap), Some(slot)) = (unwrap, boolean_unwraps.get_mut(result.id)) {
                *slot = Some(unwrap);
            }
        }
    }
    let owed_edges = obligation_edges(machine, tables);
    let mut swapped_pairs: Vec<(EdgeId, EdgeId)> = Vec::new();
    for block_slot in 0..machine.blocks.len() {
        let unwrap_edit = match &machine.blocks[block_slot].terminator {
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            }
            // Keep the branch condition when either outgoing edge forwards it
            // directly as a block argument (short-circuit `&&` / `||` joins).
            // Unwrapping cannot eliminate the defining op while the edge still
            // passes it, and would replace the direct `condition == true/false`
            // branch fact that join inference renames onto the join parameter.
            if !when_true.arguments.contains(condition)
                && !when_false.arguments.contains(condition) =>
            {
                let mut unwrapped = *condition;
                let mut flipped = false;
                let mut steps = 0usize;
                while let Some(Some((inner, flips))) = boolean_unwraps.get(unwrapped).copied() {
                    if inner == unwrapped || steps >= 16 {
                        break;
                    }
                    unwrapped = inner;
                    flipped ^= flips;
                    steps += 1;
                }
                (unwrapped != *condition).then_some((unwrapped, flipped))
            }
            Terminator::Conditional { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => None,
        };
        if let Some((unwrapped, flipped)) = unwrap_edit {
            snapshot.ensure_machine(machine);
            if let Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } = &mut machine.blocks[block_slot].terminator
            {
                *condition = unwrapped;
                if flipped {
                    swapped_pairs.push((when_true.edge, when_false.edge));
                    std::mem::swap(when_true, when_false);
                }
            }
        }
        let fold_target = match &machine.blocks[block_slot].terminator {
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let take_true =
                    if let Some(Some(value)) = boolean_constants.get(*condition).copied() {
                        Some(value)
                    } else if same_successor_effect(when_true, when_false) {
                        Some(true)
                    } else {
                        None
                    };
                take_true.and_then(|take_true| {
                    let (dead_edge, dead_target) = if take_true {
                        (when_false.edge, when_false.target)
                    } else {
                        (when_true.edge, when_true.target)
                    };
                    let target_slot = block_index(dead_target);
                    (!owed_edges.contains(dead_edge) && incoming_count[target_slot] > 1)
                        .then_some((take_true, dead_edge, target_slot))
                })
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => None,
        };
        let Some((take_true, dead_edge, target_slot)) = fold_target else {
            continue;
        };
        incoming_count[target_slot] -= 1;
        snapshot.ensure_machine(machine);
        let Terminator::Conditional {
            when_true,
            when_false,
            ..
        } = std::mem::replace(
            &mut machine.blocks[block_slot].terminator,
            Terminator::ReturnUnit {
                edge: dead_edge,
                cleanup_actions: terminal_psi::ThinList::new(),
            },
        )
        else {
            unreachable!()
        };
        machine.blocks[block_slot].terminator = jump_from_successor(if take_true {
            when_true.into_inner()
        } else {
            when_false.into_inner()
        });
    }
    if !swapped_pairs.is_empty()
        && let Some(mut ranked_scc) = machine.ranked_scc.take()
    {
        match &mut ranked_scc {
            terminal_psi::TerminalRankedScc::Natural(cycles) => {
                for cycle in cycles {
                    let old_id =
                        terminal_semantics::control_graph::control_cycle_identity(machine, cycle);
                    let mut changed = false;
                    for &(first, second) in &swapped_pairs {
                        if let (Some(first_index), Some(second_index)) = (
                            cycle.edges.iter().position(|edge| edge.edge == first),
                            cycle.edges.iter().position(|edge| edge.edge == second),
                        ) {
                            cycle.edges.swap(first_index, second_index);
                            changed = true;
                        }
                    }
                    if changed {
                        let new_id = terminal_semantics::control_graph::control_cycle_identity(
                            machine, cycle,
                        );
                        let mut needs_obligation_update = false;
                        for (_, row) in tables.obligations.iter() {
                            match &row.kind {
                                ObligationKind::WellFoundedness { component }
                                | ObligationKind::RankComparison { component, .. }
                                    if *component == old_id =>
                                {
                                    needs_obligation_update = true;
                                    break;
                                }
                                ObligationKind::Claim { .. }
                                | ObligationKind::Loan { .. }
                                | ObligationKind::RestorationWindow { .. }
                                | ObligationKind::DomainDebt { .. }
                                | ObligationKind::EstablishmentDebt { .. }
                                | ObligationKind::ExecutableMembership { .. }
                                | ObligationKind::IrrefutableCase { .. }
                                | ObligationKind::IntegerWidthPositive { .. }
                                | ObligationKind::RecordIndexCompatibility { .. }
                                | ObligationKind::TheoremRequirement { .. }
                                | ObligationKind::CallRequirement { .. }
                                | ObligationKind::CollectionRequirement { .. }
                                | ObligationKind::OperationSafety { .. }
                                | ObligationKind::AssemblyInstructionContract { .. }
                                | ObligationKind::DataDomain { .. }
                                | ObligationKind::ArrivalInvariant { .. }
                                | ObligationKind::NormalGuarantee { .. }
                                | ObligationKind::PublishedGuarantee { .. }
                                | ObligationKind::CrashCoverage { .. }
                                | ObligationKind::WellFoundedness { .. }
                                | ObligationKind::RankComparison { .. } => {}
                            }
                        }
                        if needs_obligation_update {
                            snapshot.ensure_obligations(tables);
                            for (_, row) in tables.obligations.iter_mut() {
                                match &mut row.kind {
                                    ObligationKind::WellFoundedness { component }
                                    | ObligationKind::RankComparison { component, .. }
                                        if *component == old_id =>
                                    {
                                        *component = new_id;
                                    }
                                    ObligationKind::Claim { .. }
                                    | ObligationKind::Loan { .. }
                                    | ObligationKind::RestorationWindow { .. }
                                    | ObligationKind::DomainDebt { .. }
                                    | ObligationKind::EstablishmentDebt { .. }
                                    | ObligationKind::ExecutableMembership { .. }
                                    | ObligationKind::IrrefutableCase { .. }
                                    | ObligationKind::IntegerWidthPositive { .. }
                                    | ObligationKind::RecordIndexCompatibility { .. }
                                    | ObligationKind::TheoremRequirement { .. }
                                    | ObligationKind::CallRequirement { .. }
                                    | ObligationKind::CollectionRequirement { .. }
                                    | ObligationKind::OperationSafety { .. }
                                    | ObligationKind::AssemblyInstructionContract { .. }
                                    | ObligationKind::DataDomain { .. }
                                    | ObligationKind::ArrivalInvariant { .. }
                                    | ObligationKind::NormalGuarantee { .. }
                                    | ObligationKind::PublishedGuarantee { .. }
                                    | ObligationKind::CrashCoverage { .. }
                                    | ObligationKind::WellFoundedness { .. }
                                    | ObligationKind::RankComparison { .. } => {}
                                }
                            }
                        }
                    }
                }
            }
            terminal_psi::TerminalRankedScc::SynchronizationRetry(cycles) => {
                for cycle in cycles {
                    for &(first, second) in &swapped_pairs {
                        if let (Some(first_index), Some(second_index)) = (
                            cycle.edges.iter().position(|edge| edge.edge == first),
                            cycle.edges.iter().position(|edge| edge.edge == second),
                        ) {
                            cycle.edges.swap(first_index, second_index);
                        }
                    }
                }
            }
        }
        machine.ranked_scc = Some(ranked_scc);
    }
}

pub(super) fn resolve_alias(
    mut value: ValueId,
    aliases: &IdTable<ValueId, Option<ValueId>>,
) -> ValueId {
    while let Some(Some(next)) = aliases.get(value).copied() {
        if next == value {
            break;
        }
        value = next;
    }
    value
}

pub(super) fn apply_substitutions_lazy(
    machine: &mut TerminalMachine,
    aliases: &IdTable<ValueId, Option<ValueId>>,
    has_aliases: bool,
    snapshot: &mut LazyMachineSnapshot,
) {
    if !has_aliases {
        return;
    }
    if !snapshot.has_machine() {
        let mut will_change = false;
        for block in &mut machine.blocks {
            for operation in &mut block.operations {
                operation.kind.map_scalar_uses(&mut |id| {
                    if resolve_alias(id, aliases) != id {
                        will_change = true;
                    }
                    id
                });
                if will_change {
                    break;
                }
            }
            if will_change {
                break;
            }
            block.terminator.visit_scalar_uses(&mut |id| {
                if resolve_alias(id, aliases) != id {
                    will_change = true;
                }
            });
            if will_change {
                break;
            }
        }
        if !will_change {
            return;
        }
        snapshot.ensure_machine(machine);
    }
    let mut substitute = |id: ValueId| resolve_alias(id, aliases);
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            operation.kind.map_scalar_uses(&mut substitute);
        }
        block.terminator.map_scalar_uses(&mut substitute);
    }
}

#[derive(Clone, Copy)]
pub(super) enum InvolutionDef {
    BooleanNot(ValueId),
    IntegerBitwiseNot(ValueId),
    SwapBytes(ValueId),
}

pub(super) fn is_int_zero(value: IntegerValue) -> bool {
    matches!(value, IntegerValue::Unsigned(0) | IntegerValue::Signed(0))
}

pub(super) fn is_int_one(value: IntegerValue) -> bool {
    matches!(value, IntegerValue::Unsigned(1) | IntegerValue::Signed(1))
}

pub(super) fn all_ones_value(scalar_type: ScalarType) -> Option<IntegerValue> {
    let value_type = scalar_type.as_integer()?;
    if !value_type.is_computational() || value_type.bits().is_none() {
        return None;
    }
    let value = match value_type.sign() {
        IntegerSign::Signed => IntegerValue::Signed(-1),
        IntegerSign::Unsigned => value_type.maximum_value()?,
    };
    value_type.admits(value).then_some(value)
}

pub(super) fn is_int_all_ones(scalar_type: ScalarType, value: IntegerValue) -> bool {
    all_ones_value(scalar_type) == Some(value)
}

/// Forwards trivial same-type scalar copies (identity views with no proof check,
/// involutions `!!b`, `~~x`, `swap_bytes(swap_bytes(x))`, bitwise idempotence
/// `x & x` / `x | x`, pure integer constant identities such as `x +% 0`,
/// `x *% 1`, `x & ~0`, `x | 0`, `x ^ 0`, `x <<% 0`, `x >>% 0`, and block
/// parameters receiving the same machine parameter on every edge).
pub(super) fn propagate_copies_lazy(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    snapshot: &mut LazyMachineSnapshot,
) {
    let mut value_types: IdTable<ValueId, Option<QualifiedScalarType>> =
        runtime_value_table(machine, tables, None);
    let mut involutions: IdTable<ValueId, Option<InvolutionDef>> =
        runtime_value_table(machine, tables, None);
    let mut int_consts: IdTable<ValueId, Option<IntegerValue>> =
        runtime_value_table(machine, tables, None);
    let mut bool_consts: IdTable<ValueId, Option<bool>> =
        runtime_value_table(machine, tables, None);
    let mut machine_parameters = IdSet::default();
    for parameter in &machine.parameters {
        machine_parameters.insert(parameter.id);
        if let Some(slot) = value_types.get_mut(parameter.id) {
            *slot = Some(parameter.value_type());
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = value_types.get_mut(parameter.id) {
                *slot = Some(parameter.value_type());
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                if let Some(slot) = value_types.get_mut(result.id) {
                    *slot = Some(result.value_type());
                }
                match operation.kind {
                    OperationKind::IntegerConstant { value } => {
                        if let Some(slot) = int_consts.get_mut(result.id) {
                            *slot = Some(value);
                        }
                    }
                    OperationKind::BooleanConstant { value } => {
                        if let Some(slot) = bool_consts.get_mut(result.id) {
                            *slot = Some(value);
                        }
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => {}
                }
                let def = match operation.kind {
                    OperationKind::BooleanNot { operand } => {
                        Some(InvolutionDef::BooleanNot(operand))
                    }
                    OperationKind::IntegerBitwiseNot { operand } => {
                        Some(InvolutionDef::IntegerBitwiseNot(operand))
                    }
                    OperationKind::IntegerBitOp {
                        operation: ScalarBitOperation::SwapBytes,
                        operand,
                    } => Some(InvolutionDef::SwapBytes(operand)),
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => None,
                };
                if let (Some(def), Some(slot)) = (def, involutions.get_mut(result.id)) {
                    *slot = Some(def);
                }
            }
        }
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO || result.secrecy.is_secret()
            {
                continue;
            }
            if let OperationKind::BooleanEqual { left, right } = operation.kind {
                let negated = if bool_consts.get(right).copied().flatten() == Some(false) {
                    Some(left)
                } else if bool_consts.get(left).copied().flatten() == Some(false) {
                    Some(right)
                } else {
                    None
                };
                if let (Some(operand), Some(slot)) = (negated, involutions.get_mut(result.id)) {
                    *slot = Some(InvolutionDef::BooleanNot(operand));
                }
            }
        }
    }

    let mut aliases: IdTable<ValueId, Option<ValueId>> = runtime_value_table(machine, tables, None);
    let mut has_aliases = false;
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.secrecy.is_secret() {
                continue;
            }
            let forwarded =
                match operation.kind {
                    OperationKind::ScalarRepresentationView {
                        operand,
                        landing_obligation: None,
                    } => Some(operand),
                    OperationKind::BooleanEqual { left, right }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let lhs = resolve_alias(left, &aliases);
                        let rhs = resolve_alias(right, &aliases);
                        if bool_consts.get(rhs).copied().flatten() == Some(true) {
                            Some(lhs)
                        } else if bool_consts.get(lhs).copied().flatten() == Some(true) {
                            Some(rhs)
                        } else if bool_consts.get(rhs).copied().flatten() == Some(false) {
                            match involutions.get(lhs).copied().flatten() {
                                Some(InvolutionDef::BooleanNot(inner)) => Some(inner),
                                _ => None,
                            }
                        } else if bool_consts.get(lhs).copied().flatten() == Some(false) {
                            match involutions.get(rhs).copied().flatten() {
                                Some(InvolutionDef::BooleanNot(inner)) => Some(inner),
                                _ => None,
                            }
                        } else {
                            None
                        }
                    }
                    OperationKind::BooleanNot { operand }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let resolved = resolve_alias(operand, &aliases);
                        match involutions.get(resolved).copied().flatten() {
                            Some(InvolutionDef::BooleanNot(inner)) => Some(inner),
                            _ => None,
                        }
                    }
                    OperationKind::IntegerBitwiseNot { operand }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let resolved = resolve_alias(operand, &aliases);
                        match involutions.get(resolved).copied().flatten() {
                            Some(InvolutionDef::IntegerBitwiseNot(inner)) => Some(inner),
                            _ => None,
                        }
                    }
                    OperationKind::IntegerBitOp {
                        operation: ScalarBitOperation::SwapBytes,
                        operand,
                    } if result.qualifications == ScalarQualificationSetId::ZERO => {
                        let resolved = resolve_alias(operand, &aliases);
                        match involutions.get(resolved).copied().flatten() {
                            Some(InvolutionDef::SwapBytes(inner)) => Some(inner),
                            _ => None,
                        }
                    }
                    OperationKind::IntegerBitwiseAnd { left, right }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let lhs = resolve_alias(left, &aliases);
                        let rhs = resolve_alias(right, &aliases);
                        if lhs == rhs
                            || int_consts.get(rhs).copied().flatten().is_some_and(
                                |constant_value| {
                                    is_int_all_ones(result.scalar_type, constant_value)
                                },
                            )
                        {
                            Some(lhs)
                        } else if int_consts.get(lhs).copied().flatten().is_some_and(
                            |constant_value| is_int_all_ones(result.scalar_type, constant_value),
                        ) {
                            Some(rhs)
                        } else {
                            None
                        }
                    }
                    OperationKind::IntegerBitwiseOr { left, right }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let lhs = resolve_alias(left, &aliases);
                        let rhs = resolve_alias(right, &aliases);
                        if lhs == rhs
                            || int_consts
                                .get(rhs)
                                .copied()
                                .flatten()
                                .is_some_and(is_int_zero)
                        {
                            Some(lhs)
                        } else if int_consts
                            .get(lhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero)
                        {
                            Some(rhs)
                        } else {
                            None
                        }
                    }
                    OperationKind::IntegerBitwiseXor { left, right }
                    | OperationKind::WrappingIntegerAdd { left, right }
                    | OperationKind::SaturatingIntegerAdd { left, right }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let lhs = resolve_alias(left, &aliases);
                        let rhs = resolve_alias(right, &aliases);
                        if int_consts
                            .get(rhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero)
                        {
                            Some(lhs)
                        } else if int_consts
                            .get(lhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero)
                        {
                            Some(rhs)
                        } else {
                            None
                        }
                    }
                    OperationKind::WrappingIntegerSubtract { left, right }
                    | OperationKind::SaturatingIntegerSubtract { left, right }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let lhs = resolve_alias(left, &aliases);
                        let rhs = resolve_alias(right, &aliases);
                        int_consts
                            .get(rhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero)
                            .then_some(lhs)
                    }
                    OperationKind::WrappingIntegerMultiply { left, right }
                    | OperationKind::SaturatingIntegerMultiply { left, right }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let lhs = resolve_alias(left, &aliases);
                        let rhs = resolve_alias(right, &aliases);
                        if int_consts
                            .get(rhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_one)
                        {
                            Some(lhs)
                        } else if int_consts
                            .get(lhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_one)
                        {
                            Some(rhs)
                        } else {
                            None
                        }
                    }
                    OperationKind::WrappingIntegerShiftLeft { value, count }
                    | OperationKind::WrappingIntegerShiftRight { value, count }
                        if result.qualifications == ScalarQualificationSetId::ZERO =>
                    {
                        let lhs = resolve_alias(value, &aliases);
                        let rhs = resolve_alias(count, &aliases);
                        int_consts
                            .get(rhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero)
                            .then_some(lhs)
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::ScalarSelect { .. }
                    | OperationKind::ScalarClassify { .. }
                    | OperationKind::ScalarDeclassify { .. }
                    | OperationKind::ReclassifyStorage { .. }
                    | OperationKind::AtomicFence { .. } => None,
                };
            if let Some(target) = forwarded {
                let resolved_target = resolve_alias(target, &aliases);
                if value_types.get(resolved_target).copied().flatten() == Some(result.value_type())
                    && resolved_target != result.id
                    && !protected_cache.get(machine, tables).contains(result.id)
                    && let Some(slot) = aliases.get_mut(result.id)
                {
                    *slot = Some(resolved_target);
                    has_aliases = true;
                }
            }
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum UniformArg {
        Unseen,
        Single(ValueId),
        NonUniform,
    }

    let mut param_offsets = Vec::with_capacity(machine.blocks.len() + 1);
    let mut total_block_params = 0usize;
    param_offsets.push(0);
    for block in &machine.blocks {
        if block.id != machine.entry {
            total_block_params += block.parameters.len();
        }
        param_offsets.push(total_block_params);
    }
    if total_block_params > 0 {
        let mut param_lattice = vec![UniformArg::Unseen; total_block_params];
        for block in &machine.blocks {
            for target in block.terminator.successor_targets() {
                let target_slot = block_index(target);
                let param_start = param_offsets[target_slot];
                let param_end = param_offsets[target_slot + 1];
                if param_start == param_end {
                    continue;
                }
                let param_count = param_end - param_start;
                for args in block.terminator.scalar_arguments_to(target) {
                    for position in 0..param_count {
                        let slot = &mut param_lattice[param_start + position];
                        if *slot == UniformArg::NonUniform {
                            continue;
                        }
                        match args.get(position) {
                            Some(&arg) => match *slot {
                                UniformArg::Unseen => *slot = UniformArg::Single(arg),
                                UniformArg::Single(prev) if prev == arg => {}
                                UniformArg::Single(_) | UniformArg::NonUniform => {
                                    *slot = UniformArg::NonUniform;
                                }
                            },
                            None => *slot = UniformArg::NonUniform,
                        }
                    }
                }
            }
        }
        for (block_slot, block) in machine.blocks.iter().enumerate() {
            let param_start = param_offsets[block_slot];
            let param_end = param_offsets[block_slot + 1];
            if param_start == param_end {
                continue;
            }
            for (position, formal) in block.parameters.iter().enumerate() {
                if let UniformArg::Single(source) = param_lattice[param_start + position]
                    && machine_parameters.contains(source)
                    && value_types.get(source).copied().flatten() == Some(formal.value_type())
                    && !protected_cache.get(machine, tables).contains(formal.id)
                    && let Some(slot) = aliases.get_mut(formal.id)
                {
                    *slot = Some(source);
                    has_aliases = true;
                }
            }
        }
    }

    apply_substitutions_lazy(machine, &aliases, has_aliases, snapshot);
}
