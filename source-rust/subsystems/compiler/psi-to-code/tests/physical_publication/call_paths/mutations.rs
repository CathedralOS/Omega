// We apply targeted negative mutations to validated call-path traces and object
// call origins while holding the original Psi fixed.
use super::*;

impl Expected {
    pub(super) fn challenge_trace(
        &self,
        entry: MachineId,
        inlined_origins: &InlinedProvenanceOrigins,
        target: ScalarTarget,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        bindings: &[EditableInstruction],
    ) {
        let mut wrong = selected.clone();
        let literal = &mut wrong.blocks[0].instructions[0];
        assert!(matches!(literal.kind, Kind::MaterializeI64 { .. }));
        literal.kind = Kind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::unsigned(20),
        };
        assert_eq!(
            self.trace(entry, inlined_origins, target, program, &wrong, bindings),
            Err("constant")
        );
        for unsupported in [Kind::Bmi1AndnI64, Kind::Vpternlogd128 { imm8: 0 }] {
            wrong.blocks[0].instructions[0].kind = unsupported;
            assert_eq!(
                self.trace(entry, inlined_origins, target, program, &wrong, bindings),
                Err("instruction")
            );
        }

        let calls: Vec<_> = selected.blocks[0]
            .instructions
            .iter()
            .enumerate()
            .filter(|(_, row)| matches!(row.kind, Kind::CallScalar { .. }))
            .map(|(index, _)| index)
            .collect();
        assert_eq!(calls.len(), self.calls.len());

        // Corrupt a copy's physical read register when two distinct copies exist.
        let copies: Vec<_> = selected.blocks[0]
            .instructions
            .iter()
            .enumerate()
            .filter(|(_, row)| row.kind == Kind::CopyI64)
            .map(|(index, _)| index)
            .collect();
        if let Some((&first_copy, &second_copy)) = copies.first().zip(copies.get(1)) {
            let mut rerouted = bindings.to_vec();
            let mut other = bindings[second_copy].operands[0];
            other.virtual_register = bindings[first_copy].operands[0].virtual_register;
            if other.view != bindings[first_copy].operands[0].view {
                rerouted[first_copy].operands[0] = other;
                rerouted[first_copy].unit_uses = bindings[second_copy].unit_uses;
                assert_eq!(
                    self.trace(entry, inlined_origins, target, program, selected, &rerouted),
                    Err("register contents")
                );
            }
        }

        // Clobber a register that stays live across the first call.
        let defined_before_first_call = |vreg| {
            selected.blocks[0].instructions[..calls[0]]
                .iter()
                .any(|row| {
                    row.operands
                        .iter()
                        .any(|op| op.access.writes() && op.virtual_register == vreg)
                })
        };
        let live_across_first_call = bindings[calls[0] + 1..]
            .iter()
            .flat_map(|row| row.operands.iter())
            .find(|op| !op.read_units.is_empty() && defined_before_first_call(op.virtual_register));
        if let Some(read_op) = live_across_first_call {
            let mut damaged = program.clone();
            let clobbered = read_op.read_units;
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
                self.trace(entry, inlined_origins, target, &damaged, selected, bindings),
                Err("register contents")
            );
        }

        // Misplace a call's ABI argument register view.
        let mut misplaced = bindings.to_vec();
        let call = &mut misplaced[calls[0]];
        call.operands[0].view = call.operands[1].view;
        assert_eq!(
            self.trace(
                entry,
                inlined_origins,
                target,
                program,
                selected,
                &misplaced
            ),
            Err("physical operand")
        );

        // Swap the two arguments of the first call (`pick(37, 19)` -> `pick(19, 37)`),
        // keeping both selected and physical operands consistent with each other.
        let mut wrong = selected.clone();
        let mut replaced = bindings.to_vec();
        let call_index = calls[0];
        let arg0 = selected.blocks[0].instructions[call_index].operands[0].virtual_register;
        let arg1 = selected.blocks[0].instructions[call_index].operands[1].virtual_register;
        wrong.blocks[0].instructions[call_index].operands[0].virtual_register = arg1;
        wrong.blocks[0].instructions[call_index].operands[1].virtual_register = arg0;
        replaced[call_index].operands[0].virtual_register = arg1;
        replaced[call_index].operands[1].virtual_register = arg0;
        let result = self.trace(entry, inlined_origins, target, program, &wrong, &replaced);
        assert!(matches!(result, Err("register contents" | "call inputs")));

        // Swap call provenance operations between two distinct inlined sites.
        let mut wrong = selected.clone();
        let op0 = wrong.blocks[0].instructions[calls[0]]
            .provenance
            .operations_slice()
            .to_vec();
        let op1 = wrong.blocks[0].instructions[calls[1]]
            .provenance
            .operations_slice()
            .to_vec();
        wrong.blocks[0].instructions[calls[0]]
            .provenance
            .set_operations(op1);
        wrong.blocks[0].instructions[calls[1]]
            .provenance
            .set_operations(op0);
        assert_eq!(
            self.trace(entry, inlined_origins, target, program, &wrong, bindings),
            Err("call inputs")
        );
    }

    pub(super) fn challenge_object(
        &self,
        entry: MachineId,
        inlined_origins: &InlinedProvenanceOrigins,
        selected: &SelectedFunction,
        sites: &[(SelectedInstructionId, OperationId)],
        rows: &[PhysicalInternalCallOrigin],
    ) {
        let index = |id| rows.iter().position(|row| row.instruction == id).unwrap();
        let first = index(sites[0].0);
        let second = index(sites[1].0);
        let mut wrong = rows.to_vec();
        wrong[first].owner = rows[second].owner;
        assert_eq!(
            self.verify_object(entry, inlined_origins, selected, sites, &wrong),
            Err("invocation path")
        );
        wrong[first] = rows[first].clone();
        let call = std::sync::Arc::make_mut(&mut wrong[first].call);
        let mut arguments = call.arguments.to_vec();
        arguments.swap(0, 1);
        call.arguments = arguments.into();
        assert_eq!(
            self.verify_object(entry, inlined_origins, selected, sites, &wrong),
            Err("local arguments")
        );
        wrong[first] = rows[first].clone();
        std::sync::Arc::make_mut(&mut wrong[first].call).requirement_obligations =
            rows[second].call.requirement_obligations.clone();
        assert_eq!(
            self.verify_object(entry, inlined_origins, selected, sites, &wrong),
            Err("local evidence")
        );
        wrong[first] = rows[first].clone();
        wrong[first].effect.output += 1;
        assert_eq!(
            self.verify_object(entry, inlined_origins, selected, sites, &wrong),
            Err("local evidence")
        );
        wrong[first] = rows[first].clone();
        std::sync::Arc::make_mut(&mut wrong[first].call)
            .call_plan
            .parameters
            .swap(0, 1);
        assert_eq!(
            self.verify_object(entry, inlined_origins, selected, sites, &wrong),
            Err("call placement")
        );
        wrong[first] = rows[first].clone();
        wrong[first].occurrence = None;
        assert_eq!(
            self.verify_object(entry, inlined_origins, selected, sites, &wrong),
            Err("missing instruction")
        );
    }
}
