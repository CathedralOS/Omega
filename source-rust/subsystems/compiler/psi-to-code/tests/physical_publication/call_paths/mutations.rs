// We apply targeted negative mutations to validated call-path traces and object
// call origins while holding the original Psi fixed.
use super::*;

impl Expected {
    pub(super) fn challenge_trace(
        &self,
        target: ScalarTarget,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        bindings: &[EditableInstruction],
    ) {
        let mut wrong = selected.clone();
        let literal = &mut wrong.blocks[0].instructions[0];
        assert!(matches!(literal.kind, Kind::MaterializeI64 { .. }));
        literal.kind = Kind::MaterializeI64 {
            value: IntegerValue::Unsigned(20),
        };
        assert_eq!(
            self.trace(target, program, &wrong, bindings),
            Err("constant")
        );
        for unsupported in [Kind::Bmi1AndnI64, Kind::Vpternlogd128 { imm8: 0 }] {
            wrong.blocks[0].instructions[0].kind = unsupported;
            assert_eq!(
                self.trace(target, program, &wrong, bindings),
                Err("instruction")
            );
        }

        let mut wrong = selected.clone();
        let copies: Vec<_> = selected.blocks[0]
            .instructions
            .iter()
            .enumerate()
            .filter(|(_, row)| row.kind == Kind::CopyI64 && row.provenance.operations.is_empty())
            .map(|(index, _)| index)
            .collect();
        let (left, right) = (copies[2], copies[3]);
        assert_ne!(self.arguments[2].0, self.arguments[3].0);
        assert_eq!(self.arguments[2].1, self.arguments[3].1);
        let rows = &mut wrong.blocks[0].instructions;
        rows[right].provenance.values = rows[left].provenance.values.clone();
        assert_eq!(
            self.trace(target, program, &wrong, bindings),
            Err("argument copy")
        );

        // Substitute the other register and its entire footprint. Only
        // replaying the contents of the units distinguishes this from
        // a consistent relocation.
        let mut rerouted = bindings.to_vec();
        let mut other = bindings[copies[1]].operands[0];
        other.virtual_register = bindings[copies[0]].operands[0].virtual_register;
        rerouted[copies[0]].operands[0] = other;
        rerouted[copies[0]].unit_uses = bindings[copies[1]].unit_uses;
        assert_eq!(
            self.trace(target, program, selected, &rerouted),
            Err("register contents")
        );

        let mut damaged = program.clone();
        let after = bindings
            .iter()
            .position(|row| row.alternative.key.family == Family::CallScalar)
            .unwrap()
            + 2;
        let clobbered = bindings[after].operands[0].read_units;
        Arc::make_mut(&mut damaged.machine).rows.edit(|functions| {
            let leaf = functions
                .iter_mut()
                .find(|row| row.machine == self.calls[0].target)
                .unwrap();
            let first = &mut leaf.blocks[0].instructions[0];
            first.unit_clobbers = clobbered;
            first.implicit_unit_clobbers = clobbered;
        });
        assert_eq!(
            self.trace(target, &damaged, selected, bindings),
            Err("register contents")
        );
        let mut misplaced = bindings.to_vec();
        let call = misplaced
            .iter_mut()
            .find(|row| row.alternative.key.family == Family::CallScalar)
            .unwrap();
        call.operands[0].view = call.operands[1].view;
        assert_eq!(
            self.trace(target, program, selected, &misplaced),
            Err("physical operand")
        );

        // Change both layers consistently. Leave the ABI views and the
        // expected Psi fixed. Even two 37s have distinct uses after copying.
        let (first, second) = (left + 2, right + 2);
        let mut wrong = selected.clone();
        let mut replaced = bindings.to_vec();
        wrong.blocks[0].instructions[second].operands[0] =
            selected.blocks[0].instructions[first].operands[0];
        replaced[second].operands[0] = bindings[first].operands[0];
        assert_eq!(
            self.trace(target, program, &wrong, &replaced),
            Err("call inputs")
        );
    }

    pub(super) fn challenge_object(
        &self,
        selected: &SelectedFunction,
        sites: &[SelectedInstructionId],
        rows: &[PhysicalInternalCallOrigin],
    ) {
        let index = |id| rows.iter().position(|row| row.instruction == id).unwrap();
        let first = index(sites[0]);
        let second = index(sites[1]);
        let mut wrong = rows.to_vec();
        wrong[first].inline_path = rows[second].inline_path.clone();
        assert_eq!(
            self.verify_object(selected, sites, &wrong),
            Err("invocation path")
        );
        wrong[first] = rows[first].clone();
        std::sync::Arc::make_mut(&mut wrong[first].call)
            .arguments
            .swap(0, 1);
        assert_eq!(
            self.verify_object(selected, sites, &wrong),
            Err("local arguments")
        );
        wrong[first] = rows[first].clone();
        std::sync::Arc::make_mut(&mut wrong[first].call).requirement_obligations =
            rows[second].call.requirement_obligations.clone();
        assert_eq!(
            self.verify_object(selected, sites, &wrong),
            Err("local evidence")
        );
        wrong[first] = rows[first].clone();
        wrong[first].effect.output += 1;
        assert_eq!(
            self.verify_object(selected, sites, &wrong),
            Err("local evidence")
        );
        wrong[first] = rows[first].clone();
        std::sync::Arc::make_mut(&mut wrong[first].call)
            .call_plan
            .parameters
            .swap(0, 1);
        assert_eq!(
            self.verify_object(selected, sites, &wrong),
            Err("call placement")
        );
        wrong[first] = rows[first].clone();
        wrong[first].occurrence = None;
        assert_eq!(
            self.verify_object(selected, sites, &wrong),
            Err("missing instruction")
        );
    }
}
