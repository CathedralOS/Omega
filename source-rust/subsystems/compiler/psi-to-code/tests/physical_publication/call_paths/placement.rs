// We replay the straight-line call-path entry over selected instruction IDs and
// physical register units to verify operand bindings and call inputs.
use super::*;

// The wrapper is straight-line code over integer literals, copies and
// direct calls. Decode only those forms before indexing physical operands.
enum Transfer {
    Literal(IntegerValue),
    Copy,
    Call(MachineId),
}

impl Transfer {
    fn decode(kind: &Kind) -> Result<(Family, usize, Self), &'static str> {
        if let Kind::MaterializeI64 { value } = kind {
            return Ok((
                Family::MaterializeI64,
                0,
                Self::Literal(value.into_integer_value()),
            ));
        }
        if *kind == Kind::CopyI64 {
            return Ok((Family::CopyI64, 1, Self::Copy));
        }
        if let Kind::CallScalar {
            target: SelectedCallTarget::Machine(callee),
        } = kind
        {
            return Ok((Family::CallScalar, 2, Self::Call(*callee)));
        }
        Err("instruction")
    }
}

// Copies keep the original argument identity, even for equal constants.
// A call result is defined but cannot stand in for a literal argument.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Contents {
    Empty,
    Literal(ValueId),
    CallResult,
}

impl Expected {
    pub(super) fn trace(
        &self,
        entry: MachineId,
        inlined_origins: &InlinedProvenanceOrigins,
        target: ScalarTarget,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        bindings: &[EditableInstruction],
    ) -> Result<Vec<(SelectedInstructionId, OperationId)>, &'static str> {
        let model = program.physical().model();
        let abi = target
            .registers
            .map(|(name, _)| model.view_named(name).unwrap());
        if selected.blocks.len() != 1 {
            return Err("entry block");
        }
        let block = &selected.blocks[0];
        let Some((return_binding, body)) = bindings.split_last() else {
            return Err("entry block");
        };
        let terminator = selected_instructions::terminator_instruction(&block.terminator);
        if block.id != selected.entry_block
            || body.len() != block.instructions.len()
            || !return_binding.operands.is_empty()
            || return_binding.address.is_some()
            || return_binding.alternative.key.family != Family::ReturnUnit
            || return_binding.instruction != terminator.id
            || terminator.kind != Kind::ReturnUnit
        {
            return Err("entry block");
        }
        let mut units = vec![Contents::Empty; model.units.len()];
        let mut values = vec![Contents::Empty; selected.virtual_registers.len()];
        let mut sites: Vec<(SelectedInstructionId, OperationId)> =
            Vec::with_capacity(self.calls.len());
        for (instruction, physical) in block.instructions.iter().zip(body) {
            let (family, uses, transfer) = Transfer::decode(&instruction.kind)?;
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
                let register = selected
                    .virtual_register(operand.virtual_register)
                    .ok_or("register")?;
                let defined = values[register.id.0 as usize] != Contents::Empty;
                if defined != (index < uses) {
                    return Err("definition");
                }
                let view = model.view(placed.view).ok_or("view")?;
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
                    .any(|unit| units[unit.0 as usize] != values[register_index(index)])
                {
                    return Err("register contents");
                }
            }
            if let Transfer::Call(callee) = transfer {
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
                        units[unit.0 as usize] = Contents::Empty;
                    }
                }
                for name in ["x16", "x17", "x30"] {
                    if let Some(view) = model.view_named(name) {
                        for unit in &view.units {
                            units[unit.0 as usize] = Contents::Empty;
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
                    units[unit.0 as usize] = Contents::Empty;
                }
            }
            let result = match transfer {
                Transfer::Literal(value) => {
                    let [operation] = instruction.provenance.operations_slice()[..] else {
                        return Err("literal operation");
                    };
                    let [id] = instruction.provenance.values_slice()[..] else {
                        return Err("literal value");
                    };
                    if !self.literals.contains(&(operation, id, value)) {
                        return Err("constant");
                    }
                    Contents::Literal(id)
                }
                Transfer::Copy => {
                    let source = values[register_index(0)];
                    if !instruction.provenance.values_slice().is_empty()
                        && let Contents::Literal(actual) = source
                        && instruction.provenance.values_slice() != [actual]
                    {
                        return Err("argument copy");
                    }
                    source
                }
                Transfer::Call(callee) => {
                    let expected = self.calls.get(sites.len()).ok_or("extra call")?;
                    let [op_id] = instruction.provenance.operations_slice()[..] else {
                        return Err("call inputs");
                    };
                    let innermost = *expected.path.last().unwrap();
                    if callee != expected.target
                        || sites.iter().any(|&(_, prev)| prev == op_id)
                        || inlined_origins.resolve_operation(entry, op_id) != innermost
                        || (expected.path.len() == 1 && op_id != innermost.1)
                        || (expected.path.len() > 1 && op_id == innermost.1)
                        || !expected
                            .inputs
                            .iter()
                            .copied()
                            .map(Contents::Literal)
                            .eq([values[register_index(0)], values[register_index(1)]])
                    {
                        return Err("call inputs");
                    }
                    sites.push((instruction.id, op_id));
                    Contents::CallResult
                }
            };
            values[register_index(uses)] = result;
            for unit in physical.operands[uses].write_units.iter() {
                units[unit.0 as usize] = result;
            }
        }
        if sites.len() != self.calls.len() {
            return Err("incomplete calls");
        }
        Ok(sites)
    }
}
