// We trace a noncommutative checked unsigned subtraction through ordered ABI
// live-ins, accepted obligation facts, physical bindings, and emitted machine bytes.

use super::*;
use optimization_core::AcceptedObligationFactIdentity;
use post_allocation_machine::{PostAllocationMachineInstruction, PostAllocationMachineProgram};
use selected_instructions::{
    MachineAlternativeFamily, SelectedBlockOrigin, SelectedFunction,
    SelectedInstructionKind as Kind, SelectedTerminator, VirtualRegisterOrigin,
};
use semantic_vocabulary::ObligationId;
use target::TargetProfile;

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
        profile: TargetProfile,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        binding: &[PostAllocationMachineInstruction],
        accepted_fact: AcceptedObligationFactIdentity,
    ) -> Result<(), &'static str> {
        let [definition, returned] = binding else {
            return Err("binding count");
        };
        let Some(block) = selected.blocks.first() else {
            return Err("block count");
        };
        let [subtract] = &block.instructions[..] else {
            return Err("operation count");
        };
        let SelectedTerminator::Return {
            instruction,
            psi_return_edge,
        } = &block.terminator
        else {
            return Err("missing return");
        };
        if selected.blocks.len() != 1
            || block.origin != SelectedBlockOrigin::Source(self.block)
            || selected.machine != self.machine
            || block.id != selected.entry_block
            || subtract.provenance.operations != [self.operation]
            || subtract.provenance.values
                != [self.result.id, self.parameters[0], self.parameters[1]]
            || subtract.provenance.obligations != [self.obligation]
            || subtract.kind
                != (Kind::ExactSubtractI64 {
                    obligation: self.obligation,
                    accepted_fact,
                })
            || *psi_return_edge != self.edge
            || instruction.kind != Kind::ReturnScalar
            || instruction.provenance.values != [self.result.id]
            || instruction.provenance.edges != [self.edge]
            || definition.instruction != subtract.id
            || returned.instruction != instruction.id
            || definition.alternative.key.family != MachineAlternativeFamily::ExactSubtractI64
            || returned.alternative.key.family != MachineAlternativeFamily::ReturnScalar
        {
            return Err("operation or evidence");
        }
        let [left, right, destination] = &subtract.operands[..] else {
            return Err("selected operands");
        };
        let [return_source] = &instruction.operands[..] else {
            return Err("selected return");
        };
        let [first, second, written] = &definition.operands[..] else {
            return Err("placed operands");
        };
        let [read] = &returned.operands[..] else {
            return Err("placed return");
        };
        let model = program.physical().model();
        let (minuend, subtrahend, output) = match profile {
            TargetProfile::LinuxArm64 | TargetProfile::WindowsArm64 | TargetProfile::MacosArm64 => {
                ("x0", "x1", "x0")
            }
            TargetProfile::LinuxX64 | TargetProfile::MacosX64 => ("rdi", "rsi", "rax"),
            TargetProfile::WindowsX64 => ("rcx", "rdx", "rax"),
            TargetProfile::UefiX64
            | TargetProfile::CrossPlatformCli
            | TargetProfile::LocalUnchecked
            | TargetProfile::AlphaBootstrap
            | TargetProfile::Wasm32Wasi
            | TargetProfile::Wasm32Freestanding
            | TargetProfile::Wasm32WasiP2
            | TargetProfile::Wasm64Wasi
            | TargetProfile::Wasm64Freestanding
            | TargetProfile::LinuxRiscv64 => return Err("unsupported target"),
        };
        let result = model.view_named(output).unwrap();
        let class = result.class;
        for (index, (operand, physical, name)) in
            [(left, first, minuend), (right, second, subtrahend)]
                .into_iter()
                .enumerate()
        {
            let view = model.view_named(name).unwrap();
            let Some(register) = selected
                .virtual_registers
                .iter()
                .find(|register| register.id == operand.virtual_register)
            else {
                return Err("missing virtual input");
            };
            if register.scalar_type != self.result.scalar_type
                || register.class != class
                || register.origin
                    != (VirtualRegisterOrigin::EntryParameter {
                        source_value: self.parameters[index],
                        parameter_index: index,
                    })
                || register.entry_fixed_view != Some(view.id)
                || operand.operand as usize != index
                || !operand.access.reads()
                || operand.access.writes()
            {
                return Err("ordered input");
            }
            if physical.virtual_register != register.id
                || physical.operand != operand.operand
                || physical.view != view.id
                || physical.class != class
                || physical.access != operand.access
                || physical.storage_units != view.units
                || physical.read_units != view.units
                || !physical.write_units.is_empty()
            {
                return Err("placed input");
            }
        }
        let Some(register) = selected
            .virtual_registers
            .iter()
            .find(|register| register.id == destination.virtual_register)
        else {
            return Err("missing virtual destination");
        };

        if register.scalar_type != self.result.scalar_type
            || register.class != class
            || register.origin
                != (VirtualRegisterOrigin::InstructionResult {
                    instruction: subtract.id,
                    source_value: self.result.id,
                })
            || destination.class != class
            || return_source.class != class
            || read.class != class
            || written.class != class
            || written.operand != 2
            || read.operand != 0
            || destination.operand != 2
            || destination.access.reads()
            || !destination.access.writes()
            || return_source.operand != 0
            || !return_source.access.reads()
            || return_source.access.writes()
            || return_source.fixed_view != Some(result.id)
            || read.access != return_source.access
            || written.access != destination.access
            || read.storage_units != result.units
            || written.storage_units != result.units
            || return_source.virtual_register != register.id
            || written.virtual_register != register.id
            || read.virtual_register != register.id
            || written.view != result.id
            || read.view != result.id
            || written.write_units != result.units
            || read.read_units != result.units
            || !written.read_units.is_empty()
            || !read.write_units.is_empty()
            || written.write_semantics != Some(result.write_semantics)
        {
            return Err("placed result");
        }
        let mut uses = first.read_units.to_vec();
        uses.extend_from_slice(&second.read_units);
        uses.sort_unstable();
        let mut return_uses = result.units.clone();
        return_uses.extend_from_slice(&instruction.implicit_uses);
        return_uses.sort_unstable();
        return_uses.dedup();
        let mut effects =
            selected_instructions::MachineEncodedEffects::fallthrough_v1(vec![0, 1], vec![2]);
        if profile.native_target().architecture == target::Architecture::X86_64 {
            effects.implicit_unit_clobbers =
                model.view_named("condition_flags").unwrap().units.to_vec();
        }
        if subtract.clobbers != effects.implicit_unit_clobbers
            || !subtract.implicit_uses.is_empty()
            || !subtract.implicit_defs.is_empty()
            || !definition.implicit_unit_uses.is_empty()
            || !definition.implicit_unit_defs.is_empty()
            || definition.implicit_unit_clobbers != effects.implicit_unit_clobbers
            || definition.alternative.encoded != effects
            || definition.unit_uses != uses
            || definition.unit_defs != result.units
            || definition.unit_clobbers != subtract.clobbers
            || returned.unit_uses != return_uses
            || returned.unit_defs != instruction.implicit_defs
            || returned.unit_clobbers != instruction.clobbers
        {
            return Err("physical effects");
        }
        Ok(())
    }

    pub(super) fn inspect(
        &self,
        profile: TargetProfile,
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
        let [block] = placed.blocks.as_slice() else {
            panic!("unexpected physical block count")
        };
        assert_eq!(block.block, selected.entry_block);
        let binding = &block.instructions;
        self.verify(profile, program, selected, binding, accepted_fact)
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
            binding[0]
                .operands
                .iter()
                .map(|operand| operand.view)
                .collect::<Vec<_>>()
        );
        let mut changed = selected.clone();
        let operands = &mut changed.blocks[0].instructions[0].operands;
        let first = operands[0].virtual_register;
        operands[0].virtual_register = operands[1].virtual_register;
        operands[1].virtual_register = first;
        assert_eq!(
            self.verify(profile, program, &changed, binding, accepted_fact),
            Err("ordered input")
        );
        let mut changed = selected.clone();
        changed.blocks[0].instructions[0].kind = Kind::WrappingSubtractI64;
        assert_eq!(
            self.verify(profile, program, &changed, binding, accepted_fact),
            Err("operation or evidence")
        );
        let mut changed = selected.clone();
        changed.blocks[0].instructions[0].kind = Kind::ExactSubtractI64 {
            obligation: ObligationId::new(self.obligation.get() + 1).unwrap(),
            accepted_fact,
        };
        assert_eq!(
            self.verify(profile, program, &changed, binding, accepted_fact),
            Err("operation or evidence")
        );
        let mut changed = selected.clone();
        changed.blocks[0].instructions[0].kind = Kind::ExactSubtractI64 {
            obligation: self.obligation,
            accepted_fact: AcceptedObligationFactIdentity::from_canonical_bytes(b"unrelated proof"),
        };
        assert_eq!(
            self.verify(profile, program, &changed, binding, accepted_fact),
            Err("operation or evidence")
        );
        let mut changed = binding.clone();
        let [first, second, _] = &mut changed[0].operands[..] else {
            unreachable!()
        };
        std::mem::swap(&mut first.view, &mut second.view);
        std::mem::swap(&mut first.storage_units, &mut second.storage_units);
        std::mem::swap(&mut first.read_units, &mut second.read_units);
        assert_eq!(
            self.verify(profile, program, selected, &changed, accepted_fact),
            Err("placed input")
        );
        let mut changed = binding.clone();
        let wrong = changed[0].operands[1].view;
        changed[0].operands[2].view = wrong;
        changed[1].operands[0].view = wrong;
        assert_eq!(
            self.verify(profile, program, selected, &changed, accepted_fact),
            Err("placed result")
        );
        let mut changed = binding.clone();
        changed[0].unit_uses = changed[0].operands[0].read_units.clone();
        assert_eq!(
            self.verify(profile, program, selected, &changed, accepted_fact),
            Err("physical effects")
        );
        eprintln!(
            "difference {profile:?} rejected input swap, wrapping operation, changed obligation, unrelated fact, placed input swap, wrong result and missing use"
        );
    }

    pub(super) fn check_bytes(&self, profile: TargetProfile, bytes: &[u8]) {
        // Arm64 SUB X0, X0, X1 followed by RET. On x86-64, move the first
        // ABI argument to RAX, subtract the second, return and pad to 16 bytes.
        let expected: &[u8] = match profile {
            TargetProfile::LinuxArm64 | TargetProfile::WindowsArm64 | TargetProfile::MacosArm64 => {
                &[0, 0, 1, 0xcb, 0xc0, 3, 0x5f, 0xd6]
            }
            TargetProfile::LinuxX64 | TargetProfile::MacosX64 => &[
                0x48, 0x89, 0xf8, 0x48, 0x29, 0xf0, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
            ],
            TargetProfile::WindowsX64 => &[
                0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
            ],
            TargetProfile::UefiX64
            | TargetProfile::CrossPlatformCli
            | TargetProfile::LocalUnchecked
            | TargetProfile::AlphaBootstrap
            | TargetProfile::Wasm32Wasi
            | TargetProfile::Wasm32Freestanding
            | TargetProfile::Wasm32WasiP2
            | TargetProfile::Wasm64Wasi
            | TargetProfile::Wasm64Freestanding
            | TargetProfile::LinuxRiscv64 => unreachable!(),
        };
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
