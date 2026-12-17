//! Read-only census of block-local associative dataflow before rewriting.
use super::{Kind, SelectedFunction, movable, reduction};
use selected_instructions::{
    compaction::{EdgeRegister, successor_registers},
    terminator_successors,
};

#[derive(Default)]
struct Chain {
    depth: usize,
    shared: bool,
    constrained: bool,
    extended: bool,
}

pub(super) fn report(functions: &[SelectedFunction]) {
    let mut remaining = 262_144usize;
    let mut sites = 256usize;
    let mut uses = Vec::<usize>::new();
    let mut producers = Vec::<Option<(selected_instructions::SelectedBlockId, usize)>>::new();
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
                uses[value.0 as usize] += 1;
            }
        }
        for block in &function.blocks {
            for edge in terminator_successors(&block.terminator) {
                successor_registers(edge, |role, value| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Structural | EdgeRegister::Case
                    ) {
                        uses[value.0 as usize] += 1;
                    }
                });
            }
        }
        producers.clear();
        producers.resize(registers, None);
        for block in &function.blocks {
            chains.clear();
            let rows = &block.instructions;
            for (position, row) in rows.iter().enumerate() {
                let mut chain = Chain::default();
                if reduction(row) && row.kind != Kind::WrappingSubtractI64 {
                    chain.depth = 1;
                    chain.constrained = !movable(row, function);
                    for value in row.vreg_uses() {
                        let index = value.0 as usize;
                        let Some((source_block, source)): Option<(_, usize)> = producers[index]
                        else {
                            continue;
                        };
                        if source_block != block.id || rows[source].kind != row.kind {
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
                    producers[value.0 as usize] = Some((block.id, position));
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
                    .map(|(_, event)| event)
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
}
