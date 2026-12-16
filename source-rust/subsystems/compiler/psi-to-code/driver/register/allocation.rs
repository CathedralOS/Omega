//! Bind selected Alpha values to the physical registers admitted by its ISA.

use allocation::ScalarBlock;
use calling_conventions::MachineRegister;
use register_environment::{alpha_register, validated_alpha_physical_register_model};
use semantic_vocabulary::{MachineId, ValueId};

pub(crate) fn allocate_alpha_registers(
    machine: MachineId,
    blocks: &[ScalarBlock],
) -> Result<Vec<(ValueId, u8)>, String> {
    allocation::assign_scalar_homes(machine, blocks, validated_alpha_physical_register_model())?
        .into_iter()
        .map(|(value, view)| match alpha_register(view) {
            Some(MachineRegister::Alpha(register)) => Ok((value, register)),
            _ => Err(format!("invalid Alpha register view {view:?}")),
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use allocation::ScalarInstruction;
    use calling_conventions::ALPHA_ARGUMENT_REGISTERS;
    use semantic_vocabulary::BlockId;

    fn value(index: u64) -> ValueId {
        ValueId::new(index).unwrap()
    }

    fn block(index: u64) -> ScalarBlock {
        ScalarBlock {
            source: BlockId::new(index).unwrap(),
            parameters: Vec::new(),
            instructions: Vec::new(),
            successors: Vec::new(),
        }
    }

    #[test]
    fn alpha_reuses_dying_inputs_for_a_long_chain_of_definitions() {
        let mut entry = block(1);
        entry.parameters.push(value(1));
        for index in 2..=300 {
            entry.instructions.push(ScalarInstruction {
                reads: vec![value(index - 1)],
                write: Some(value(index)),
            });
        }
        let homes = allocate_alpha_registers(MachineId::new(1).unwrap(), &[entry]).unwrap();
        assert_eq!(homes.len(), 300);
        assert!(
            homes
                .iter()
                .all(|(_, register)| ALPHA_ARGUMENT_REGISTERS.contains(register))
        );
    }

    #[test]
    fn alpha_preserves_live_values_across_a_loop_and_parallel_entry_copies() {
        let mut entry = block(1);
        let mut header = block(2);
        let mut body = block(3);
        entry.parameters.push(value(1));
        entry.instructions.push(ScalarInstruction {
            reads: vec![value(1), value(1)],
            write: None,
        });
        entry.successors.push(header.source);
        header.parameters.extend([value(2), value(3)]);
        header.instructions.push(ScalarInstruction {
            reads: vec![value(1)],
            write: None,
        });
        header.successors.push(body.source);
        body.instructions.push(ScalarInstruction {
            reads: vec![],
            write: Some(value(4)),
        });
        body.instructions.push(ScalarInstruction {
            reads: vec![value(4), value(4)],
            write: None,
        });
        body.successors.push(header.source);
        let homes =
            allocate_alpha_registers(MachineId::new(1).unwrap(), &[entry, header, body]).unwrap();
        assert_ne!(homes[0].1, homes[1].1);
        assert_ne!(homes[0].1, homes[2].1);
        assert_ne!(homes[1].1, homes[2].1);
        assert_ne!(homes[0].1, homes[3].1);
    }

    #[test]
    fn alpha_reports_pressure_when_simultaneous_arguments_exceed_the_bank() {
        let mut entry = block(1);
        let capacity = ALPHA_ARGUMENT_REGISTERS.len() as u64;
        entry.parameters.extend((1..=capacity + 1).map(value));
        let error = allocate_alpha_registers(MachineId::new(1).unwrap(), &[entry]).unwrap_err();
        assert!(error.contains("exceeds"), "{error}");
    }
}
