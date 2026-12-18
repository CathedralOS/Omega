// We replay the straight-line call-path entry over selected instruction IDs and
// physical register units to verify operand bindings and call inputs.
use super::*;

impl Expected {
    pub(super) fn trace(
        &self,
        profile: TargetProfile,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        bindings: &[PostAllocationMachineInstruction],
    ) -> Result<Vec<SelectedInstructionId>, &'static str> {
        let model = program.physical().model();
        let abi = call_abi(profile).map(|(name, _)| model.view_named(name).unwrap());
        let mut units = vec![None; model.units.len()];
        let block = &selected.blocks[0];
        if selected.blocks.len() != 1
            || block.id != selected.entry_block
            || bindings.len() != block.instructions.len() + 1
            || !bindings.last().unwrap().operands.is_empty()
            || bindings.last().unwrap().address.is_some()
            || bindings.last().unwrap().alternative.key.family != Family::ReturnUnit
            || bindings.last().unwrap().instruction
                != selected_instructions::terminator_instruction(&block.terminator).id
            || selected_instructions::terminator_instruction(&block.terminator).kind
                != Kind::ReturnUnit
        {
            return Err("entry block");
        }
        let mut values = vec![None; selected.virtual_registers.len()];
        let mut defined = vec![false; values.len()];
        let mut arguments = self.arguments.iter();
        let mut sites = Vec::new();
        for (instruction, physical) in block.instructions.iter().zip(bindings) {
            let (family, uses) = match instruction.kind {
                Kind::MaterializeI64 { .. } => (Family::MaterializeI64, 0),
                Kind::CopyI64 => (Family::CopyI64, 1),
                Kind::CallScalar { .. } => (Family::CallScalar, 2),
                _ => return Err("instruction"),
            };
            if physical.address.is_some()
                || physical.instruction != instruction.id
                || physical.alternative.key.family != family
                || instruction.operands.len() != uses + 1
                || physical.operands.len() != uses + 1
            {
                return Err("form");
            }
            for (index, (operand, placed)) in instruction
                .operands
                .iter()
                .zip(&physical.operands)
                .enumerate()
            {
                let slot = defined
                    .get_mut(operand.virtual_register.0 as usize)
                    .ok_or("register range")?;
                if *slot != (index < uses) {
                    return Err("definition");
                }
                *slot = true;
                let view = model.view(placed.view).ok_or("view")?;
                let register = selected
                    .virtual_registers
                    .iter()
                    .find(|row| row.id == operand.virtual_register)
                    .ok_or("register")?;
                if operand.operand as usize != index
                    || placed.operand != operand.operand
                    || placed.virtual_register != operand.virtual_register
                    || operand.access.reads() != (index < uses)
                    || operand.access.writes() != (index == uses)
                    || placed.access != operand.access
                    || register.scalar_type != word()
                    || register.class != abi[0].class
                    || operand.class != register.class
                    || operand.fixed_view.is_some_and(|fixed| fixed != view.id)
                    || view.bits != 64
                    || placed.write_semantics != (index == uses).then_some(view.write_semantics)
                    || placed.class != operand.class
                    || view.class != placed.class
                    || placed.storage_units != view.units
                    || (index < uses
                        && (placed.read_units != view.units || !placed.write_units.is_empty()))
                    || (index == uses
                        && (placed.write_units != view.units || !placed.read_units.is_empty()))
                    || (family == Family::CallScalar
                        && (view.id != abi[index].id || operand.fixed_view != Some(view.id)))
                {
                    return Err("physical operand");
                }
            }
            let register_index =
                |index: usize| instruction.operands[index].virtual_register.0 as usize;
            // This fixture has no spill or edge transfers. Every read
            // must see its definition in every occupied register unit.
            for (index, read) in physical.operands[..uses].iter().enumerate() {
                if read
                    .read_units
                    .iter()
                    .any(|unit| units[unit.0 as usize] != Some(values[register_index(index)]))
                {
                    return Err("register contents");
                }
            }
            if let Kind::CallScalar {
                target: SelectedCallTarget::Machine(callee),
            } = instruction.kind
            {
                // Direct internal calls may keep live values in volatile
                // registers. Compute a conservative write set over *all*
                // blocks of this leaf. No allocator liveness queries.
                let leaf = program.machine.function(callee).ok_or("callee")?;
                let function = program.function(callee).ok_or("leaf")?;
                if !function.calls.is_empty()
                    || !function.normalized_foreign_calls.is_empty()
                    || !function.boundary_settlements.is_empty()
                {
                    return Err("nested leaf");
                }
                for row in leaf.instructions() {
                    for unit in row
                        .unit_defs
                        .iter()
                        .chain(row.unit_clobbers.iter())
                        .chain(row.implicit_unit_defs.iter())
                        .chain(row.implicit_unit_clobbers.iter())
                        .chain(
                            row.operands
                                .iter()
                                .flat_map(|operand| operand.write_units.iter()),
                        )
                    {
                        units[unit.0 as usize] = None;
                    }
                }
                for name in ["x16", "x17", "x30"] {
                    if let Some(view) = model.view_named(name) {
                        for unit in &view.units {
                            units[unit.0 as usize] = None;
                        }
                    }
                }
            } else {
                for unit in physical
                    .unit_defs
                    .iter()
                    .chain(physical.unit_clobbers.iter())
                    .chain(physical.implicit_unit_clobbers.iter())
                    .chain(physical.implicit_unit_defs.iter())
                {
                    units[unit.0 as usize] = None;
                }
            }
            let result = match instruction.kind {
                Kind::MaterializeI64 { value } => {
                    let [operation] = instruction.provenance.operations[..] else {
                        return Err("literal operation");
                    };
                    let [id] = instruction.provenance.values[..] else {
                        return Err("literal value");
                    };
                    if !self.literals.contains(&(operation, id, value)) {
                        return Err("constant");
                    }
                    Some(id)
                }
                Kind::CopyI64 => {
                    let source = values[register_index(0)];
                    if instruction.provenance.operations.is_empty() && source.is_some() {
                        // The selector shares one materialization for equal
                        // literals within a call. Anchor each ABI copy at the
                        // next original argument, then track its own identity.
                        let &(id, first) = arguments.next().ok_or("extra argument")?;
                        if instruction.provenance.values != [id] || source != Some(first) {
                            return Err("argument copy");
                        }
                        Some(id)
                    } else {
                        source
                    }
                }
                Kind::CallScalar { target } => {
                    let expected = self.calls.get(sites.len()).ok_or("extra call")?;
                    if target != SelectedCallTarget::Machine(expected.target)
                        || instruction.provenance.operations != [expected.path[0].1]
                        || !expected
                            .inputs
                            .iter()
                            .copied()
                            .map(Some)
                            .eq([values[register_index(0)], values[register_index(1)]])
                    {
                        return Err("call inputs");
                    }
                    sites.push(instruction.id);
                    None
                }
                _ => unreachable!(),
            };
            values[register_index(uses)] = result;
            for unit in physical.operands[uses].write_units.iter() {
                units[unit.0 as usize] = Some(result);
            }
        }
        if arguments.next().is_some() || sites.len() != self.calls.len() {
            return Err("incomplete calls");
        }
        Ok(sites)
    }
}
