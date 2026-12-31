// Support module for `installed_stack`: derives `InstalledBodyFaultPremises`
// for an installed interrupt body by checking RAM/stack/CPL0 closure, verifying
// no floating-point state is touched, and auditing every placed instruction's
// trap behavior against its encoded or deferred-branch effects.

use crate::{FunctionFragmentObjectArtifactError as Error, ObjectArtifact};
use installation_conditions::InstalledBodyFaultPremises;
use selected_instructions::MachineEncodedTrapBehavior as Trap;

// Zero-allocation sorted lookup when rows are already ordered by `MachineId`
// (probing the dense 1-based slot first), falling back to a sorted `(id, idx)`
// index otherwise; both modes enforce uniqueness and refuse duplicates.
enum UniqueMachineLookup<'a, T> {
    DirectSorted(&'a [T]),
    SortedIndex {
        rows: &'a [T],
        order: Vec<(semantic_vocabulary::MachineId, usize)>,
    },
}

impl<'a, T> UniqueMachineLookup<'a, T> {
    fn new(rows: &'a [T], key: fn(&T) -> semantic_vocabulary::MachineId) -> Self {
        if rows.is_sorted_by_key(key) {
            Self::DirectSorted(rows)
        } else {
            let mut order: Vec<(semantic_vocabulary::MachineId, usize)> = rows
                .iter()
                .enumerate()
                .map(|(index, row)| (key(row), index))
                .collect();
            order.sort_unstable();
            Self::SortedIndex { rows, order }
        }
    }

    fn unique(
        &self,
        machine: semantic_vocabulary::MachineId,
        key: fn(&T) -> semantic_vocabulary::MachineId,
        missing: &'static str,
        duplicate: &'static str,
    ) -> Result<&'a T, Error> {
        match self {
            Self::DirectSorted(rows) => {
                let probe = machine.get().saturating_sub(1) as usize;
                if let Some(row) = rows.get(probe)
                    && key(row) == machine
                {
                    let has_dup = (probe > 0 && key(&rows[probe - 1]) == machine)
                        || rows.get(probe + 1).is_some_and(|next| key(next) == machine);
                    return if has_dup {
                        Err(Error::Mismatch(duplicate))
                    } else {
                        Ok(row)
                    };
                }
                let position = rows.partition_point(|row| key(row) < machine);
                let Some(row) = rows.get(position) else {
                    return Err(Error::Mismatch(missing));
                };
                if key(row) != machine {
                    return Err(Error::Mismatch(missing));
                }
                if rows
                    .get(position + 1)
                    .is_some_and(|next| key(next) == machine)
                {
                    return Err(Error::Mismatch(duplicate));
                }
                Ok(row)
            }
            Self::SortedIndex { rows, order } => {
                let position = order.partition_point(|&(candidate, _)| candidate < machine);
                match order.get(position) {
                    Some(&(candidate, row_index)) if candidate == machine => {
                        if order
                            .get(position + 1)
                            .is_some_and(|&(next_machine, _)| next_machine == machine)
                        {
                            return Err(Error::Mismatch(duplicate));
                        }
                        Ok(&rows[row_index])
                    }
                    _ => Err(Error::Mismatch(missing)),
                }
            }
        }
    }
}

fn placed_function_machine(placed: &crate::ObjectFunction) -> semantic_vocabulary::MachineId {
    placed.machine
}

pub(super) fn derive(body: &ObjectArtifact) -> Result<Option<InstalledBodyFaultPremises>, Error> {
    let execution = body.installed_entry_execution().ok_or(Error::Mismatch(
        "installed body stack demand has no exact execution domain",
    ))?;
    if execution.scope().fatal_entries().is_empty() {
        return Ok(None);
    }
    if execution.scope().interrupt_delivery_assumption().is_none() {
        return Err(Error::Mismatch(
            "installed fatal closure lacks its delivery condition",
        ));
    }
    if !body.foreign_calls.is_empty() || !body.private_functions.is_empty() {
        return Err(Error::Mismatch(
            "installed quiet closure has an unresolved foreign or private execution dependency",
        ));
    }
    let current = body.emission_input.readback();
    let origins = body
        .emission_input
        .emission_facts()
        .physical
        .faults
        .as_ref()
        .map_err(|detail| Error::PhysicalSourceObservation(std::sync::Arc::clone(detail)))?;
    if origins.psi != body.psi()
        || origins.entry != body.compiled_root_entry()
        || origins.target != body.target()
        || origins.post_allocation_machine != body.call_origins().post_allocation_machine
    {
        return Err(Error::Mismatch(
            "installed fault analysis changed its body or target",
        ));
    }
    let mut machines: Vec<_> = origins
        .functions
        .iter()
        .map(|function| function.machine)
        .collect();
    if !machines.is_sorted() {
        machines.sort_unstable();
    }
    if machines.windows(2).any(|pair| pair[0] == pair[1]) {
        return Err(Error::Mismatch(
            "installed fault analysis changed its exact function roster",
        ));
    }
    installation_admission::ram::validate(
        &body.emission_facts().program,
        body.call_origins(),
        body.emission_input
            .installation_authority()
            .installed_interrupts(),
        execution,
        &machines,
    )?;
    body.physical_facts()
        .entry_cpu
        .require(
            body.entry(),
            execution.entry().entry().inbound().state.preemption,
        )
        .map_err(|detail| Error::PhysicalSourceObservation(detail.into()))?
        .require_without_floating_state()?;
    let placed_lookup = UniqueMachineLookup::new(body.functions(), placed_function_machine);
    let layout_lookup =
        UniqueMachineLookup::new(&current.layout.functions, |laid_out| laid_out.machine);
    let mut encoded = current.instruction_effects.iter();
    let mut layout_rows = Vec::new();
    for function in &origins.functions {
        let placed = placed_lookup.unique(
            function.machine,
            placed_function_machine,
            "installed fault analysis has no exact placed function",
            "installed function has multiple object placements",
        )?;
        let function_bytes = placed
            .text_offset
            .checked_add(placed.byte_count)
            .and_then(|end| body.text_bytes().get(placed.text_offset..end))
            .ok_or(Error::Mismatch(
                "installed function bytes exceed the object text",
            ))?;
        let relative_branches = body
            .emission_input
            .publication()
            .body()
            .check_installed_branches(function.machine, function_bytes)
            .map_err(|source| Error::InstalledRelativeBranches {
                machine: function.machine,
                source: source.into(),
            })?;
        let layout_function = layout_lookup.unique(
            function.machine,
            |laid_out| laid_out.machine,
            "installed fault analysis has no exact laid-out function",
            "installed function has multiple layout placements",
        )?;
        layout_rows.clear();
        layout_rows.extend(
            layout_function
                .blocks
                .iter()
                .flat_map(|block| &block.instructions),
        );
        if !layout_rows.is_sorted_by_key(|row| row.instruction) {
            layout_rows.sort_unstable_by_key(|row| row.instruction);
        }
        if layout_rows
            .windows(2)
            .any(|pair| pair[0].instruction == pair[1].instruction)
        {
            return Err(Error::Mismatch(
                "installed layout repeats a physical instruction identity",
            ));
        }
        if layout_rows.len() != function.instructions.len() {
            return Err(Error::Mismatch(
                "installed physical closure differs from laid-out instruction count",
            ));
        }
        for instruction in &function.instructions {
            let machine = function.machine;
            let row = encoded
                .next()
                .filter(|row| row.machine == machine && row.instruction == instruction.instruction)
                .ok_or(Error::Mismatch(
                    "installed encoding differs from physical instruction order",
                ))?;
            let layout_row = layout_rows
                .binary_search_by_key(&instruction.instruction, |row| row.instruction)
                .ok()
                .map(|index| layout_rows[index])
                .ok_or(Error::Mismatch(
                    "installed layout lacks a physical instruction",
                ))?;
            let effects = resolve_instruction_effects(row.effects(), layout_row.branch.as_deref())?;
            let fail = |reason: &str| Error::InstalledFaultSurface {
                machine,
                instruction: instruction.instruction,
                detail: format!(
                    "{reason}; selected={:?}, encoded={effects:?}",
                    instruction.selected_kind
                )
                .into(),
            };
            if let machine_code::fault_origins::FaultOperation::Call(target) = instruction.operation
            {
                let Some(target) = target.machine() else {
                    return Err(fail("dynamic call has no closed fault analysis"));
                };
                if machines.binary_search(&target).is_err() {
                    return Err(fail("callee is outside the exact retained body closure"));
                }
            }
            match effects.trap {
                Trap::NeverV1 => {}
                // An architectural fault is only admissible inside a quiet
                // installed handler if it is discharged by checked RAM/stack
                // bounds, CPL0 privilege, a verified relative branch target,
                // or a closed internal call already checked above.
                Trap::MayArchitecturalFaultV1 => {
                    use machine_code::fault_origins::FaultOperation;
                    let memory = instruction.operation == FaultOperation::MemoryOrStack;
                    let privileged = instruction.operation == FaultOperation::Privileged;
                    let relative = relative_branches.contains(instruction.instruction);
                    if !memory
                        && !privileged
                        && !relative
                        && !matches!(instruction.operation, FaultOperation::Call(_))
                    {
                        return Err(fail(
                            "architectural fault source is not discharged by checked RAM/stack or CPL0",
                        ));
                    }
                }
                Trap::ExplicitCrashV1
                | Trap::TrappingIntegerV1
                | Trap::HostedExitReturnedV1
                | Trap::HostedWriteFailureV1 => {
                    return Err(fail(
                        "instruction retains an architectural trap or hosted failure route",
                    ));
                }
            }
        }
    }
    if encoded.next().is_some() {
        return Err(Error::Mismatch(
            "installed physical closure omits a selected instruction",
        ));
    }
    Ok(Some(InstalledBodyFaultPremises))
}

// Ordinary instructions carry their decoded effects in `instruction_effects`,
// whereas deferred relative branches/jumps record theirs on the layout row's
// `ResolvedBranchEvidence`. Having both or neither indicates corrupted readback.
fn resolve_instruction_effects<'a>(
    encoded: Option<&'a selected_instructions::MachineEncodedEffects>,
    branch: Option<&'a machine_code::ResolvedBranchEvidence>,
) -> Result<&'a selected_instructions::MachineEncodedEffects, Error> {
    match (encoded, branch) {
        (Some(effects), None) => Ok(effects),
        (None, Some(machine_code::ResolvedBranchEvidence::Conditional(branch))) => {
            Ok(&branch.decoded_effects)
        }
        (None, Some(machine_code::ResolvedBranchEvidence::Jump(branch))) => {
            Ok(&branch.decoded_effects)
        }
        (Some(_), Some(_)) => Err(Error::Mismatch(
            "installed instruction has competing encoded and branch effects",
        )),
        (None, None) => Err(Error::Mismatch(
            "installed instruction lacks encoded effects",
        )),
    }
}

#[cfg(test)]
mod tests {
    use super::resolve_instruction_effects;
    use crate::FunctionFragmentObjectArtifactError as Error;
    use machine_code::{
        ResolvedBranchEvidence, ResolvedConditionalBranchEvidence,
        ResolvedConditionalBranchPredicate, ResolvedJumpEvidence,
    };
    use selected_instructions::{
        MachineEncodedControlEffect, MachineEncodedEffects, MachineEncodedMemoryEffect,
        MachineEncodedStackEffect, MachineEncodedTrapBehavior, SelectedBlockId,
    };

    fn effects(control: MachineEncodedControlEffect) -> MachineEncodedEffects {
        MachineEncodedEffects {
            external_operand_reads: Vec::new(),
            external_operand_writes: Vec::new(),
            implicit_state: selected_instructions::ImplicitMachineState::None,
            implicit_unit_uses: Vec::new(),
            implicit_unit_defs: Vec::new(),
            implicit_unit_clobbers: Vec::new(),
            memory: MachineEncodedMemoryEffect::NoneV1,
            control,
            stack: MachineEncodedStackEffect::UnchangedV1,
            trap: MachineEncodedTrapBehavior::NeverV1,
        }
    }

    #[test]
    fn resolves_encoded_and_deferred_branch_effects_and_refuses_missing_or_competing() {
        let block = SelectedBlockId(1);
        let ordinary = effects(MachineEncodedControlEffect::FallThroughV1);
        let conditional_effects = effects(MachineEncodedControlEffect::ConditionalRelativeBranchV1);
        let jump_effects = effects(MachineEncodedControlEffect::UnconditionalRelativeBranchV1);
        let conditional = ResolvedBranchEvidence::Conditional(ResolvedConditionalBranchEvidence {
            predicate: ResolvedConditionalBranchPredicate::NonZeroV1,
            source_block: block,
            when_taken_edge: None,
            when_taken_block: block,
            when_taken_offset: 0,
            when_fallthrough_edge: None,
            when_fallthrough_block: block,
            when_fallthrough_offset: 0,
            byte_displacement: 0,
            decoded_register_reads: std::sync::Arc::from([]),
            decoded_effects: std::sync::Arc::new(conditional_effects.clone()),
        });
        let jump = ResolvedBranchEvidence::Jump(ResolvedJumpEvidence {
            source_block: block,
            target_edge: None,
            target_block: block,
            target_offset: 0,
            byte_displacement: 0,
            decoded_effects: std::sync::Arc::new(jump_effects.clone()),
        });

        assert_eq!(
            resolve_instruction_effects(Some(&ordinary), None).expect("ordinary effects"),
            &ordinary
        );
        assert_eq!(
            resolve_instruction_effects(None, Some(&conditional)).expect("conditional effects"),
            &conditional_effects
        );
        assert_eq!(
            resolve_instruction_effects(None, Some(&jump)).expect("jump effects"),
            &jump_effects
        );
        assert!(matches!(
            resolve_instruction_effects(None, None),
            Err(Error::Mismatch(
                "installed instruction lacks encoded effects"
            ))
        ));
        assert!(matches!(
            resolve_instruction_effects(Some(&ordinary), Some(&jump)),
            Err(Error::Mismatch(
                "installed instruction has competing encoded and branch effects"
            ))
        ));
    }

    #[test]
    fn unique_machine_lookup_handles_direct_probe_sparse_unsorted_and_duplicates() {
        use super::UniqueMachineLookup;
        use semantic_vocabulary::MachineId;

        fn m(id: u64) -> MachineId {
            MachineId::new(id).expect("nonzero machine id")
        }
        fn row_machine(row: &(MachineId, u32)) -> MachineId {
            row.0
        }

        let dense = vec![(m(1), 10), (m(2), 20), (m(3), 30), (m(5), 50)];
        let direct = UniqueMachineLookup::new(&dense, row_machine);
        assert!(matches!(direct, UniqueMachineLookup::DirectSorted(_)));
        assert_eq!(
            direct.unique(m(1), row_machine, "missing", "dup").unwrap(),
            &(m(1), 10)
        );
        assert_eq!(
            direct.unique(m(5), row_machine, "missing", "dup").unwrap(),
            &(m(5), 50)
        );
        assert!(matches!(
            direct.unique(m(4), row_machine, "missing", "dup"),
            Err(Error::Mismatch("missing"))
        ));

        let dense_dup = vec![(m(1), 10), (m(2), 20), (m(2), 21), (m(4), 40)];
        let direct_dup = UniqueMachineLookup::new(&dense_dup, row_machine);
        assert!(matches!(direct_dup, UniqueMachineLookup::DirectSorted(_)));
        assert!(matches!(
            direct_dup.unique(m(2), row_machine, "missing", "dup"),
            Err(Error::Mismatch("dup"))
        ));

        let unsorted = vec![(m(5), 50), (m(2), 20), (m(1), 10), (m(2), 21)];
        let indexed = UniqueMachineLookup::new(&unsorted, row_machine);
        assert!(matches!(indexed, UniqueMachineLookup::SortedIndex { .. }));
        assert_eq!(
            indexed.unique(m(1), row_machine, "missing", "dup").unwrap(),
            &(m(1), 10)
        );
        assert_eq!(
            indexed.unique(m(5), row_machine, "missing", "dup").unwrap(),
            &(m(5), 50)
        );
        assert!(matches!(
            indexed.unique(m(2), row_machine, "missing", "dup"),
            Err(Error::Mismatch("dup"))
        ));
        assert!(matches!(
            indexed.unique(m(9), row_machine, "missing", "dup"),
            Err(Error::Mismatch("missing"))
        ));
    }
}
