// We trace a noncommutative checked unsigned subtraction through ordered ABI
// live-ins, accepted obligation facts, physical bindings, and emitted machine bytes.

use super::scalar::ScalarTarget;
use super::*;
use optimization_core::AcceptedObligationFactIdentity;
use post_allocation_machine::PostAllocationMachineProgram;
use post_allocation_machine::editable::EditableInstruction;
use selected_instructions::{
    MachineAlternativeFamily, SelectedBlockOrigin, SelectedFunction,
    SelectedInstructionKind as Kind, SelectedTerminator, VirtualRegisterOrigin,
};
use semantic_vocabulary::ObligationId;

pub(super) struct Difference {
    pub(super) machine: MachineId,
    block: BlockId,
    operation: OperationId,
    parameters: [ValueId; 2], // `[minuend, subtrahend]` in ABI parameter order.
    result: ValueDeclaration,
    edge: EdgeId,
    obligation: ObligationId, // Discharged `minuend >= subtrahend` proof obligation.
    fingerprint: [u8; 32],    // Nonzero published evidence seal fingerprint for `obligation`.
}

impl Difference {
    pub(super) fn from_psi(
        artifact: &CanonicalTerminalArtifact,
        machine: &TerminalMachine,
    ) -> Self {
        let [minuend, subtrahend] = machine.parameters.as_slice() else {
            panic!("expected the two ABI parameters");
        };
        let [block] = machine.blocks.as_slice() else {
            panic!("expected one block");
        };
        assert_eq!(block.id, machine.entry);
        let [operation] = block.operations.as_slice() else {
            panic!("expected one checked difference");
        };
        let OperationKind::ExactIntegerSubtract {
            left,
            right,
            obligation,
        } = operation.kind
        else {
            panic!("expected exact subtraction");
        };
        assert_ne!(left, right);
        assert_eq!([left, right], [minuend.id, subtrahend.id]);
        let OperationResult::Scalar(result) = operation.result else {
            panic!("expected a scalar difference");
        };
        let unsigned = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        assert_eq!(minuend.scalar_type, unsigned);
        assert_eq!(subtrahend.scalar_type, unsigned);
        assert_eq!(result.scalar_type, unsigned);
        let Terminator::Return {
            edge,
            value,
            ref cleanup_actions,
        } = block.terminator
        else {
            panic!("expected scalar return");
        };
        assert_eq!(value, result.id);
        assert!(cleanup_actions.is_empty());
        let seals = &artifact
            .published_evidence()
            .expect("missing source evidence")
            .seals;
        let validator =
            terminal_codec::EvidenceSealValidator::new(artifact.semantic_module(), seals);
        let (_, fingerprint) = validator
            .fingerprint(machine.id, operation.id, obligation)
            .unwrap()
            .expect("missing proof seal for checked subtraction");
        assert_ne!(fingerprint, [0; 32]);
        Self {
            machine: machine.id,
            block: block.id,
            operation: operation.id,
            parameters: [left, right],
            result,
            edge,
            obligation,
            fingerprint,
        }
    }

    pub(super) fn fact(
        &self,
        artifact: &CanonicalTerminalArtifact,
        target: &target_lowering::TargetLoweringOutput,
    ) -> AcceptedObligationFactIdentity {
        let replay = target.replay.as_ref().unwrap().target_for_correspondence();
        let unit = replay.optimized().unit();
        let mut matching = unit.accepted_obligation_facts.iter().filter(|fact| {
            fact.machine == self.machine
                && fact.owner == self.operation.into()
                && fact.obligation == self.obligation
        });
        let fact = matching.next().expect("missing accepted fact");
        assert!(matching.next().is_none());
        assert_eq!(fact.psi, artifact.manifest().semantic());
        assert_eq!(fact.psi, unit.psi);
        assert_eq!(fact.proof_bundle_fingerprint, self.fingerprint);
        assert!(fact.has_canonical_identity());
        let mut unsealed = fact.clone();
        unsealed.proof_bundle_fingerprint = [0; 32];
        assert!(!unsealed.has_canonical_identity());
        fact.identity
    }

    fn verify(
        &self,
        target: ScalarTarget,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        binding: &[EditableInstruction],
        accepted_fact: AcceptedObligationFactIdentity,
    ) -> Result<(), &'static str> {
        let Some(block) = selected.blocks.first() else {
            return Err("block count");
        };
        let SelectedTerminator::Return {
            instruction: returned,
            psi_return_edge,
        } = &block.terminator
        else {
            return Err("missing return");
        };
        if selected.blocks.len() != 1
            || block.origin != SelectedBlockOrigin::Source(self.block)
            || selected.machine != self.machine
            || block.id != selected.entry_block
            || *psi_return_edge != self.edge
            || returned.kind != Kind::ReturnScalar
            || returned.provenance.values_slice() != [self.result.id]
            || returned.provenance.edges_slice() != [self.edge]
        {
            return Err("operation or evidence");
        }
        let Some((exit, body)) = binding.split_last() else {
            return Err("missing return binding");
        };
        if block.instructions.len() != body.len() {
            return Err("binding count");
        }
        let model = program.physical().model();
        let calling_convention_views = target
            .registers
            .map(|(name, _)| model.view_named(name).unwrap());
        let class = calling_convention_views[2].class;
        let values = [self.parameters[0], self.parameters[1], self.result.id];
        // Each Psi value has one current carrier in this straight-line fixture.
        // ABI copies can change its virtual register even if allocation coalesces
        // both ends into the same physical view.
        let mut live = [None; 3];
        let mut provenance = values;
        provenance.sort_unstable();
        for (index, &source_value) in self.parameters.iter().enumerate() {
            let origin = VirtualRegisterOrigin::EntryParameter {
                source_value,
                parameter_index: index,
            };
            let mut matches = selected
                .virtual_registers
                .iter()
                .filter(|row| row.origin == origin);
            let register = matches.next().ok_or("missing virtual input")?;
            if matches.next().is_some()
                || register.entry_fixed_view != Some(calling_convention_views[index].id)
                || register.class != class
                || register.scalar_type != self.result.scalar_type
            {
                return Err("ordered input");
            }
            live[index] = Some(register.id);
        }

        for (instruction, placed) in block.instructions.iter().zip(body) {
            let (destination_value_index, input_count, family) =
                if matches!(instruction.kind, Kind::CopyI64) {
                    let [value] = instruction.provenance.values_slice()[..] else {
                        return Err("copy provenance");
                    };
                    let index = values
                        .iter()
                        .position(|&value_id| value_id == value)
                        .ok_or("copy provenance")?;
                    if !instruction.provenance.operations_slice().is_empty()
                        || !instruction.provenance.obligations_slice().is_empty()
                        || !instruction.provenance.edges_slice().is_empty()
                        || (index == 2) != live[2].is_some()
                    {
                        return Err("copy provenance");
                    }
                    (index, 1, MachineAlternativeFamily::CopyI64)
                } else if let Kind::ExactSubtractI64 {
                    obligation,
                    accepted_fact: fact,
                } = instruction.kind
                    && live[2].is_none()
                    && obligation == self.obligation
                    && selected.payloads.exact_facts.get(fact) == Some(&accepted_fact)
                    && instruction.provenance.operations_slice() == [self.operation]
                    && instruction.provenance.values_slice() == provenance
                    && instruction.provenance.obligations_slice() == [self.obligation]
                {
                    (2, 2, MachineAlternativeFamily::ExactSubtractI64)
                } else {
                    return Err("operation or evidence");
                };
            if instruction.operands.len() != input_count + 1
                || placed.operands.len() != input_count + 1
                || placed.address.is_some()
                || placed.instruction != instruction.id
                || placed.alternative.key.family != family
            {
                return Err("operation or evidence");
            }

            let mut input_register_units = Vec::new();
            for (operand_index, (operand, footprint)) in instruction
                .operands
                .iter()
                .zip(&placed.operands)
                .enumerate()
            {
                let writes = operand_index == input_count;
                let value_index = if writes || input_count == 1 {
                    destination_value_index
                } else {
                    operand_index
                };
                let register = selected
                    .virtual_register(operand.virtual_register)
                    .ok_or("missing register")?;
                let view = model.view(footprint.view).ok_or("view")?;
                if !writes {
                    let expected_register = live[value_index].ok_or("ordered input")?;
                    if register.id != expected_register {
                        return Err("ordered input");
                    }
                    if view.id != calling_convention_views[value_index].id {
                        return Err("placed input");
                    }
                    input_register_units.extend_from_slice(&view.units);
                } else {
                    if register.origin
                        != (VirtualRegisterOrigin::InstructionResult {
                            instruction: instruction.id,
                            source_value: values[destination_value_index],
                        })
                        || register.entry_fixed_view.is_some()
                    {
                        return Err("virtual result");
                    }
                    if view.id != calling_convention_views[destination_value_index].id {
                        return Err("placed result");
                    }
                    live[destination_value_index] = Some(register.id);
                }
                if register.scalar_type != self.result.scalar_type
                    || register.class != class
                    || operand.operand as usize != operand_index
                    || operand.class != class
                    || operand.access.reads() == writes
                    || operand.access.writes() != writes
                    || operand.fixed_view.is_some_and(|fixed| fixed != view.id)
                    || footprint.operand != operand.operand
                    || footprint.virtual_register != register.id
                    || footprint.access != operand.access
                    || footprint.class != class
                    || view.class != class
                    || view.bits != 64
                    || footprint.storage_units != view.units
                    || footprint.write_semantics != writes.then_some(view.write_semantics)
                    || (writes
                        && (footprint.write_units != view.units
                            || !footprint.read_units.is_empty()))
                    || (!writes
                        && (footprint.read_units != view.units
                            || !footprint.write_units.is_empty()))
                {
                    return Err(if writes {
                        "placed result"
                    } else {
                        "placed input"
                    });
                }
            }
            input_register_units.sort_unstable();
            let mut effects = selected_instructions::MachineEncodedEffects::fallthrough_v1(
                (0..input_count as u16).collect(),
                vec![input_count as u16],
            );
            if family == MachineAlternativeFamily::ExactSubtractI64
                && target.profile.native_target().architecture == target::Architecture::X86_64
            {
                effects.implicit_unit_clobbers =
                    model.view_named("condition_flags").unwrap().units.to_vec();
            }
            if instruction.clobbers != effects.implicit_unit_clobbers
                || !instruction.implicit_uses.is_empty()
                || !instruction.implicit_defs.is_empty()
                || !placed.implicit_unit_uses.is_empty()
                || !placed.implicit_unit_defs.is_empty()
                || placed.implicit_unit_clobbers != effects.implicit_unit_clobbers
                || placed.alternative.encoded != effects
                || placed.unit_uses != input_register_units
                || placed.unit_defs != placed.operands[input_count].write_units
                || *placed.unit_clobbers != *instruction.clobbers
            {
                return Err("physical effects");
            }
        }
        let [operand] = &returned.operands[..] else {
            return Err("selected return");
        };
        let [read] = &exit.operands[..] else {
            return Err("placed return");
        };
        let result = calling_convention_views[2];
        if exit.instruction != returned.id
            || exit.alternative.key.family != MachineAlternativeFamily::ReturnScalar
            || exit.address.is_some()
            || live[2] != Some(operand.virtual_register)
            || operand.operand != 0
            || operand.class != class
            || !operand.access.reads()
            || operand.access.writes()
            || operand.fixed_view != Some(result.id)
            || read.operand != 0
            || read.class != class
            || read.virtual_register != operand.virtual_register
            || read.view != result.id
            || read.access != operand.access
            || read.storage_units != result.units
            || read.read_units != result.units
            || !read.write_units.is_empty()
            || read.write_semantics.is_some()
        {
            return Err("placed result");
        }
        let mut return_uses = result.units.clone();
        return_uses.extend_from_slice(&returned.implicit_uses);
        return_uses.sort_unstable();
        return_uses.dedup();
        if exit.unit_uses != return_uses
            || *exit.unit_defs != *returned.implicit_defs
            || *exit.unit_clobbers != *returned.clobbers
        {
            return Err("physical effects");
        }
        Ok(())
    }

    pub(super) fn inspect(
        &self,
        target: ScalarTarget,
        program: &PostAllocationMachineProgram,
        accepted_fact: AcceptedObligationFactIdentity,
    ) {
        let selected = program
            .machine
            .selected
            .functions
            .function(self.machine)
            .unwrap();
        let placed = program.machine.function(self.machine).unwrap();
        assert_eq!(placed.blocks.len(), 1, "unexpected physical block count");
        let block = placed.blocks.at(0);
        assert_eq!(block.block, selected.entry_block);
        let binding_rows: Vec<EditableInstruction> = block
            .instructions
            .iter()
            .map(EditableInstruction::from)
            .collect();
        let binding = &binding_rows;
        let subtract = selected.blocks[0]
            .instructions
            .iter()
            .position(|operation| matches!(operation.kind, Kind::ExactSubtractI64 { .. }))
            .unwrap();
        let profile = target.profile;
        self.verify(target, program, selected, binding, accepted_fact)
            .unwrap();
        eprintln!(
            "difference {profile:?} machine={:?} operation={:?} arguments={:?} result={:?} obligation={:?} fact={:?} fingerprint={:02x?} views={:?}",
            self.machine,
            self.operation,
            self.parameters,
            self.result.id,
            self.obligation,
            accepted_fact,
            self.fingerprint,
            binding[subtract]
                .operands
                .iter()
                .map(|operand| operand.view)
                .collect::<Vec<_>>()
        );
        let mut changed = selected.clone();
        let copy = changed.blocks[0]
            .instructions
            .iter_mut()
            .find(|operation| operation.kind == Kind::CopyI64)
            .unwrap();
        copy.provenance.clear_values();
        assert_eq!(
            self.verify(target, program, &changed, binding, accepted_fact),
            Err("copy provenance")
        );
        let mut changed = selected.clone();
        let operands = &mut changed.blocks[0].instructions[subtract].operands;
        let first = operands[0].virtual_register;
        operands[0].virtual_register = operands[1].virtual_register;
        operands[1].virtual_register = first;
        assert_eq!(
            self.verify(target, program, &changed, binding, accepted_fact),
            Err("ordered input")
        );
        let mut changed = selected.clone();
        changed.blocks[0].instructions[subtract].kind = Kind::WrappingSubtractI64;
        assert_eq!(
            self.verify(target, program, &changed, binding, accepted_fact),
            Err("operation or evidence")
        );
        let mut changed = selected.clone();
        changed.blocks[0].instructions[subtract].kind = Kind::ExactSubtractI64 {
            obligation: ObligationId::new(self.obligation.get() + 1).unwrap(),
            accepted_fact: std::sync::Arc::make_mut(&mut changed.contracts)
                .payloads
                .exact_facts
                .push(accepted_fact),
        };
        assert_eq!(
            self.verify(target, program, &changed, binding, accepted_fact),
            Err("operation or evidence")
        );
        let mut changed = selected.clone();
        changed.blocks[0].instructions[subtract].kind = Kind::ExactSubtractI64 {
            obligation: self.obligation,
            accepted_fact: std::sync::Arc::make_mut(&mut changed.contracts)
                .payloads
                .exact_facts
                .push(AcceptedObligationFactIdentity::from_canonical_bytes(
                    b"unrelated proof",
                )),
        };
        assert_eq!(
            self.verify(target, program, &changed, binding, accepted_fact),
            Err("operation or evidence")
        );
        let mut changed = binding.clone();
        let [first, second, _] = &mut changed[subtract].operands[..] else {
            unreachable!()
        };
        std::mem::swap(&mut first.view, &mut second.view);
        std::mem::swap(&mut first.storage_units, &mut second.storage_units);
        std::mem::swap(&mut first.read_units, &mut second.read_units);
        assert_eq!(
            self.verify(target, program, selected, &changed, accepted_fact),
            Err("placed input")
        );
        let mut changed = binding.clone();
        let wrong = changed[subtract].operands[1].view;
        changed[subtract].operands[2].view = wrong;
        changed.last_mut().unwrap().operands[0].view = wrong;
        assert_eq!(
            self.verify(target, program, selected, &changed, accepted_fact),
            Err("placed result")
        );
        let mut changed = binding.clone();
        changed[subtract].unit_uses = changed[subtract].operands[0].read_units;
        assert_eq!(
            self.verify(target, program, selected, &changed, accepted_fact),
            Err("physical effects")
        );
        eprintln!(
            "difference {profile:?} rejected missing copy provenance, input swap, wrapping operation, changed obligation, unrelated fact, placed input swap, wrong result and missing use"
        );
    }

    pub(super) fn check_bytes(&self, target: ScalarTarget, bytes: &[u8]) {
        // Arm64 SUB X0, X0, X1 followed by RET. On x86-64, move the first
        // ABI argument to RAX, subtract the second, return and pad to 16 bytes.
        let profile = target.profile;
        let expected = target.difference;
        assert_eq!(bytes, expected);
        for bit in 0..bytes.len() * 8 {
            let mut changed = bytes.to_vec();
            changed[bit / 8] ^= 1 << (bit % 8);
            assert_ne!(changed, expected);
        }
        eprintln!(
            "difference {profile:?} bytes={bytes:02x?} rejected {} bit flips",
            bytes.len() * 8
        );
    }
}
