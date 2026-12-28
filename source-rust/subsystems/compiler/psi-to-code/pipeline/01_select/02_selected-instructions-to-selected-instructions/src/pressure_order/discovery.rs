// Support module for `pressure_order`: read-only census that scans block-local
// associative reduction chains and emits bounded `reduction_site` events when
// event reporting is enabled.
use super::{Kind, SelectedFunction, movable, reduction};
use selected_instructions::{
    compaction::{EdgeRegister, successor_registers},
    terminator_successors,
};

const NO_PRODUCER: (selected_instructions::SelectedBlockId, u32) =
    (selected_instructions::SelectedBlockId(u32::MAX), u32::MAX);

#[derive(Clone, Copy, Default)]
struct Chain {
    depth: u32,   // Longest same-kind associative reduction path ending at this instruction.
    shared: bool, // True if any intermediate result along the chain has more than one use.
    constrained: bool, // True if any instruction in the chain fails `movable`.
    extended: bool, // True once a later same-kind instruction consumes this row, so we report only roots.
}

pub(super) fn report(functions: &[SelectedFunction]) {
    let mut remaining = 262_144usize;
    let mut sites = 256usize;
    let mut uses = Vec::<u32>::new();
    let mut producers = Vec::<(selected_instructions::SelectedBlockId, u32)>::new();
    let mut chains = Vec::<Chain>::new();
    for function in functions {
        let machine = function.machine.get();
        let registers = function.virtual_registers.len();
        let Some(rest) = remaining.checked_sub(1 + registers + function.blocks.len()) else {
            worker_budget::record_event(machine, format_args!("reduction_scan extent_limit"));
            return;
        };
        let rows: usize = function
            .blocks
            .iter()
            .map(|block| block.instructions.len())
            .sum();
        let Some(rest) = rest.checked_sub(rows) else {
            worker_budget::record_event(machine, format_args!("reduction_scan extent_limit"));
            return;
        };
        remaining = rest;
        if rows < 2 {
            continue;
        }
        uses.clear();
        uses.resize(registers, 0);
        for row in function.instructions_and_terminators() {
            for value in row.vreg_uses() {
                let slot = &mut uses[value.0 as usize];
                *slot = slot.saturating_add(1);
            }
        }
        for block in &function.blocks {
            for edge in terminator_successors(&block.terminator) {
                successor_registers(edge, |role, value| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) {
                        let slot = &mut uses[value.0 as usize];
                        *slot = slot.saturating_add(1);
                    }
                });
            }
        }
        producers.clear();
        producers.resize(registers, NO_PRODUCER);
        for block in &function.blocks {
            chains.clear();
            let rows = &block.instructions;
            chains.reserve(rows.len());
            for (position, row) in rows.iter().enumerate() {
                let mut chain = Chain::default();
                if reduction(row) && row.kind != Kind::WrappingSubtractI64 {
                    chain.depth = 1;
                    chain.constrained = !movable(row, function);
                    for value in row.vreg_uses() {
                        let index = value.0 as usize;
                        let (source_block, source_position) = producers[index];
                        if source_position == u32::MAX || source_block != block.id {
                            continue;
                        }
                        let source = source_position as usize;
                        if rows[source].kind != row.kind {
                            continue;
                        }
                        let input = &mut chains[source];
                        input.extended = true;
                        chain.depth = chain.depth.max(input.depth + 1);
                        chain.shared |= input.shared || uses[index] > 1;
                        chain.constrained |= input.constrained;
                    }
                }
                chains.push(chain);
                for value in row.vreg_defs() {
                    producers[value.0 as usize] = (block.id, position as u32);
                }
            }
            for (row, chain) in rows.iter().zip(&chains) {
                if chain.depth < 2 || chain.extended {
                    continue;
                }
                if sites == 0 {
                    worker_budget::record_event(machine, format_args!("reduction_scan site_limit"));
                    return;
                }
                sites -= 1;
                worker_budget::record_event(
                    machine,
                    format_args!(
                        "reduction_site block={} root={} kind={:?} depth={} shared={} constrained={}",
                        block.id.0,
                        row.id.0,
                        row.kind,
                        chain.depth,
                        chain.shared,
                        chain.constrained
                    ),
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pressure_order::tests::example;
    use selected_instructions::{VirtualRegisterId, terminator_instruction_mut};
    use target::NativeTarget;

    fn observe(functions: &[SelectedFunction]) -> Vec<String> {
        worker_budget::ExecutionBudget::with_workers(1)
            .unwrap()
            .run(|| {
                let events = worker_budget::begin_event_report().unwrap();
                report(functions);
                events
                    .counts()
                    .into_keys()
                    .map(|(_, event)| event.to_string())
                    .collect()
            })
    }

    #[test]
    fn counts_connected_paths_and_excludes_subtraction() {
        let mut function = example(NativeTarget::windows_x64(), [0, 1, 2, 3]);
        for kind in [
            Kind::BitwiseXorI64,
            Kind::BitwiseOrI64,
            Kind::BitwiseAndI64,
            Kind::WrappingAddI64,
            Kind::WrappingMultiplyI64,
        ] {
            for row in &mut function.blocks[0].instructions[8..] {
                row.kind = kind;
            }
            assert_eq!(
                observe(std::slice::from_ref(&function)),
                [format!(
                    "reduction_site block=0 root=10 kind={kind:?} depth=3 shared=false constrained=false"
                )]
            );
        }
        function.blocks[0].instructions[9].kind = Kind::WrappingSubtractI64;
        assert!(observe(&[function]).is_empty());
    }

    #[test]
    fn detects_external_uses_and_constraints_on_either_branch() {
        let mut function = example(NativeTarget::windows_x64(), [0, 1, 2, 3]);
        let block = &mut function.blocks[0];
        block.instructions[9].operands[0].virtual_register = VirtualRegisterId(7);
        block.instructions[10].operands[1].virtual_register = VirtualRegisterId(8);
        block.instructions[9].operands[1].tied_to = Some(0);
        terminator_instruction_mut(&mut block.terminator).operands[0].virtual_register =
            VirtualRegisterId(8);
        assert_eq!(
            observe(&[function]),
            [
                "reduction_site block=0 root=10 kind=BitwiseXorI64 depth=2 shared=true constrained=true"
            ]
        );
    }

    #[test]
    fn stops_at_block_boundaries_and_tracks_overwrites() {
        let mut function = example(NativeTarget::windows_x64(), [0, 1, 2, 3]);
        let mut second = function.blocks[0].clone();
        second.id = selected_instructions::SelectedBlockId(1);
        second.instructions = function.blocks[0].instructions.split_off(9);
        function.blocks = vec![function.blocks[0].clone(), second].into();
        let events = observe(std::slice::from_ref(&function));
        assert_eq!(events.len(), 1);
        assert!(events[0].contains("block=1 root=10 kind=BitwiseXorI64 depth=2"));
        let mut overwrite = function.blocks[0].instructions[1].clone();
        overwrite.operands[1].virtual_register = VirtualRegisterId(9);
        function.blocks[1].instructions.insert(1, overwrite);
        assert!(observe(&[function]).is_empty());
    }

    #[test]
    fn truncated_census_is_explicit() {
        let function = example(NativeTarget::windows_x64(), [0, 1, 2, 3]);
        let events = observe(&vec![function; 257]);
        assert!(
            events
                .iter()
                .any(|event| event == "reduction_scan site_limit")
        );
    }

    #[test]
    fn scans_chains_above_sixty_four_registers_and_reuses_scratch() {
        let mut function = example(NativeTarget::windows_x64(), [0, 1, 2, 3]);
        let template_row = function.blocks[0].instructions[9].clone();
        let template_vreg = function.virtual_registers[10].clone();
        let base_len = function.blocks[0].instructions.len() as u32;
        for step in 0..70u32 {
            let next_reg = VirtualRegisterId(base_len + step);
            let previous_register = VirtualRegisterId(base_len + step - 1);
            let mut virtual_register = template_vreg.clone();
            virtual_register.id = next_reg;
            function.virtual_registers.push(virtual_register);
            let mut row = template_row.clone();
            row.id = selected_instructions::SelectedInstructionId(base_len + step);
            row.operands[0].virtual_register = previous_register;
            row.operands[1].virtual_register = VirtualRegisterId(1);
            row.operands[2].virtual_register = next_reg;
            function.blocks[0].instructions.push(row);
        }
        let final_id = base_len + 69;
        terminator_instruction_mut(&mut function.blocks[0].terminator).operands[0]
            .virtual_register = VirtualRegisterId(final_id);
        let mut constrained = function.clone();
        constrained.blocks[0].instructions[40].operands[1].tied_to = Some(0);
        let events = observe(&[function, constrained]);
        assert_eq!(
            events,
            [
                format!(
                    "reduction_site block=0 root={final_id} kind=BitwiseXorI64 depth=73 shared=false constrained=false"
                ),
                format!(
                    "reduction_site block=0 root={final_id} kind=BitwiseXorI64 depth=73 shared=false constrained=true"
                ),
            ]
        );
    }
}
