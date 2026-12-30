// Verify the returned literal and checked difference through ABI placement
// and exact emitted bytes on every hosted profile.

use super::*;
use post_allocation_machine::PostAllocationMachineProgram;
use post_allocation_machine::editable::EditableInstruction;
use selected_instructions::{
    MachineAlternativeFamily, MachineEncodedEffects, SelectedBlockOrigin, SelectedFunction,
    SelectedInstructionKind as Kind, SelectedTerminator, VirtualRegisterOrigin,
};
use target::{Architecture, TargetProfile};

// Independent expectations for the two u64 parameters and u64 result used
// by both fixtures. The register names, placements and SUB bytes describe
// the same call, even when multiple platforms share its ABI.
#[derive(Clone, Copy)]
pub(super) struct ScalarTarget {
    pub(super) profile: TargetProfile,
    pub(super) registers: [(&'static str, calling_conventions::MachineRegister); 3],
    pub(super) difference: &'static [u8],
}

pub(super) const TARGETS: [ScalarTarget; 8] = {
    use TargetProfile::*;
    use calling_conventions::MachineRegister::*;
    let arm = ScalarTarget {
        profile: LinuxArm64,
        registers: [
            ("x0", Aarch64X(0)),
            ("x1", Aarch64X(1)),
            ("x0", Aarch64X(0)),
        ],
        difference: &[0, 0, 1, 0xcb, 0xc0, 3, 0x5f, 0xd6],
    };
    let sysv = ScalarTarget {
        profile: LinuxX64,
        registers: [("rdi", X86Rdi), ("rsi", X86Rsi), ("rax", X86Rax)],
        difference: &[
            0x48, 0x89, 0xf8, 0x48, 0x29, 0xf0, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
        ],
    };
    [
        sysv,
        arm,
        ScalarTarget {
            profile: MacosX64,
            ..sysv
        },
        ScalarTarget {
            profile: MacosArm64,
            ..arm
        },
        ScalarTarget {
            profile: IosArm64,
            ..arm
        },
        ScalarTarget {
            profile: IosArm64Simulator,
            ..arm
        },
        ScalarTarget {
            profile: WindowsX64,
            registers: [("rcx", X86Rcx), ("rdx", X86Rdx), ("rax", X86Rax)],
            difference: &[
                0x48, 0x89, 0xc8, 0x48, 0x29, 0xd0, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0,
            ],
        },
        ScalarTarget {
            profile: WindowsArm64,
            ..arm
        },
    ]
};

struct Literal {
    machine: MachineId,
    block: BlockId,
    operation: OperationId,
    result: ValueDeclaration,
    edge: EdgeId,
    bits: u16, // Immediate value constrained to 16 bits so AArch64 encodes it in one `MOVZ`.
}

impl Literal {
    fn from_psi(machine: &TerminalMachine) -> Self {
        let [block] = machine.blocks.as_slice() else {
            panic!("expected one block")
        };
        assert_eq!(block.id, machine.entry);
        let [operation] = block.operations.as_slice() else {
            panic!("expected one literal")
        };
        let OperationKind::IntegerConstant {
            value: IntegerValue::Unsigned(bits),
        } = operation.kind
        else {
            panic!("expected unsigned literal")
        };
        let OperationResult::Scalar(result) = operation.result else {
            panic!("expected scalar result")
        };
        assert_eq!(
            result.scalar_type,
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
        );
        let Terminator::Return {
            edge,
            value,
            ref cleanup_actions,
        } = block.terminator
        else {
            panic!("expected return")
        };
        assert!(cleanup_actions.is_empty());
        assert_eq!(value, result.id);
        Self {
            machine: machine.id,
            block: block.id,
            operation: operation.id,
            result,
            edge,
            bits: bits.try_into().unwrap(),
        }
    }

    // MOV EAX, imm32 zero-extends into RAX. MOVZ X0, imm16 clears the
    // other three halfwords. Both are followed immediately by RET.
    fn bytes(&self, architecture: Architecture) -> Vec<u8> {
        match architecture {
            Architecture::X86_64 => {
                // The x86-64 object aligns this six-byte function to 16
                // bytes with one nine-byte NOP followed by a one-byte NOP.
                let [low, high] = self.bits.to_le_bytes();
                vec![
                    0xb8, low, high, 0, 0, 0xc3, 0x66, 0x0f, 0x1f, 0x84, 0, 0, 0, 0, 0, 0x90,
                ]
            }
            Architecture::Aarch64 => {
                let move_word = 0xd280_0000 | (u32::from(self.bits) << 5);
                [move_word.to_le_bytes(), 0xd65f_03c0u32.to_le_bytes()].concat()
            }
            Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha => unreachable!(),
        }
    }

    fn verify(
        &self,
        program: &PostAllocationMachineProgram,
        selected: &SelectedFunction,
        binding: &[EditableInstruction],
    ) -> Result<(), &'static str> {
        let [write, read] = binding else {
            return Err("physical instruction count");
        };
        let Some(block) = selected.blocks.first() else {
            return Err("missing block");
        };
        if selected.machine != self.machine
            || selected.blocks.len() != 1
            || block.id != selected.entry_block
            || block.origin != SelectedBlockOrigin::Source(self.block)
        {
            return Err("function or block");
        }
        let [definition] = &block.instructions[..] else {
            return Err("selected instruction count");
        };
        let SelectedTerminator::Return {
            instruction: returned,
            psi_return_edge,
        } = &block.terminator
        else {
            return Err("missing return");
        };
        if definition.kind
            != (Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(self.bits.into()),
                )
                .expect("selected immediate fits 64 bits"),
            })
            || returned.kind != Kind::ReturnScalar
            || definition.id == returned.id
            || *psi_return_edge != self.edge
            || definition.provenance.operations_slice() != [self.operation]
            || definition.provenance.values_slice() != [self.result.id]
            || returned.provenance.values_slice() != [self.result.id]
            || returned.provenance.edges_slice() != [self.edge]
        {
            return Err("operation or value");
        }
        let [register] = &selected.virtual_registers[..] else {
            return Err("virtual register count");
        };
        if register.scalar_type != self.result.scalar_type
            || register.origin
                != (VirtualRegisterOrigin::InstructionResult {
                    instruction: definition.id,
                    source_value: self.result.id,
                })
        {
            return Err("origin or type");
        }
        let name = match program.machine.target.architecture {
            Architecture::X86_64 => "rax",
            Architecture::Aarch64 => "x0",
            Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64
            | Architecture::Alpha => {
                return Err("unsupported architecture");
            }
        };
        let result = program.physical().model().view_named(name).unwrap();
        if result.bits != 64 || result.class != register.class {
            return Err("wrong register class or width");
        }
        for (row, placed, defining) in [(definition, write, true), (returned, read, false)] {
            let [operand] = &row.operands[..] else {
                return Err("selected operand count");
            };
            let [footprint] = &placed.operands[..] else {
                return Err("physical operand count");
            };
            if operand.virtual_register != register.id
                || operand.operand != 0
                || operand.class != register.class
                || operand.access.reads() == defining
                || operand.access.writes() != defining
                || operand.fixed_view.is_some_and(|view| view != result.id)
                || (!defining && operand.fixed_view.is_none())
            {
                return Err("selected operand");
            }
            if placed.instruction != row.id
                || footprint.operand != 0
                || footprint.class != register.class
                || footprint.virtual_register != register.id
                || footprint.access != operand.access
                || footprint.view != result.id
                || footprint.storage_units != result.units
                || footprint.write_semantics != defining.then_some(result.write_semantics)
                || placed.address.is_some()
            {
                return Err("physical binding");
            }
            if (defining
                && (footprint.write_units != result.units || !footprint.read_units.is_empty()))
                || (!defining
                    && (footprint.read_units != result.units || !footprint.write_units.is_empty()))
            {
                return Err("register effects");
            }
        }
        let mut expected_reads = result.units.clone();
        expected_reads.extend_from_slice(&returned.implicit_uses);
        expected_reads.sort_unstable();
        expected_reads.dedup();
        if read.unit_uses != expected_reads
            || *read.unit_defs != *returned.implicit_defs
            || *read.unit_clobbers != *returned.clobbers
        {
            return Err("return effects");
        }
        if write.alternative.key.family != MachineAlternativeFamily::MaterializeI64
            || write.alternative.encoded != MachineEncodedEffects::fallthrough_v1(vec![], vec![0])
            || read.alternative.key.family != MachineAlternativeFamily::ReturnScalar
            || write.unit_defs != result.units
            || !write.implicit_unit_uses.is_empty()
            || !write.implicit_unit_defs.is_empty()
            || !write.implicit_unit_clobbers.is_empty()
            || !write.unit_uses.is_empty()
            || !write.unit_clobbers.is_empty()
        {
            return Err("literal effects");
        }
        Ok(())
    }

    fn inspect(&self, program: &PostAllocationMachineProgram) {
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
        self.verify(program, selected, binding).unwrap();

        let mut changed = selected.clone();
        changed.blocks[0].instructions[0].kind = Kind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                IntegerValue::Unsigned(u128::from(self.bits ^ 1)),
            )
            .expect("selected immediate fits 64 bits"),
        };
        assert_eq!(
            self.verify(program, &changed, binding),
            Err("operation or value")
        );
        let mut changed = selected.clone();
        changed.blocks[0].instructions[0]
            .provenance
            .clear_operations();
        assert_eq!(
            self.verify(program, &changed, binding),
            Err("operation or value")
        );
        let mut changed = selected.clone();
        Arc::make_mut(&mut changed.contracts).virtual_registers[0].scalar_type =
            ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());
        assert_eq!(
            self.verify(program, &changed, binding),
            Err("origin or type")
        );
        let mut changed = binding.clone();
        changed[1].operands[0].virtual_register.0 += 1;
        assert_eq!(
            self.verify(program, selected, &changed),
            Err("physical binding")
        );
        let alternate = if program.machine.target.architecture == Architecture::X86_64 {
            "rcx"
        } else {
            "x1"
        };
        let wrong = program.physical().model().view_named(alternate).unwrap();
        let mut changed = binding.clone();
        for row in &mut changed {
            row.operands[0].view = wrong.id;
        }
        assert_eq!(
            self.verify(program, selected, &changed),
            Err("physical binding")
        );
        let mut changed = binding.clone();
        changed[1].unit_uses = changed[1].implicit_unit_uses;
        assert_eq!(
            self.verify(program, selected, &changed),
            Err("return effects")
        );
        let mut changed = binding.clone();
        changed[0].operands[0].write_units = wrong.units.clone().into();
        assert_eq!(
            self.verify(program, selected, &changed),
            Err("register effects")
        );
    }
}

fn check_all_targets(
    artifact: &CanonicalTerminalArtifact,
    literal: &Literal,
    difference: Option<&super::difference::Difference>,
) {
    for target in TARGETS {
        let profile = target.profile;
        let (_, _, _, mut admitted) = admit_fixture(artifact, false, profile);
        // Direct test admission bypasses deployment selection. Retain the
        // original authorized seals just as published execution does.
        if let Some(evidence) = artifact.published_evidence() {
            admitted
                .input
                .attach_shared_evidence(evidence.clone())
                .unwrap();
        }
        // The checked source fixture stages its bundled functions too.
        let validation_limit = if artifact.publication_metadata().is_some() {
            50000
        } else {
            10000
        };
        let accepted = std::cell::Cell::new(None);
        let (body, _) = emit_body_with_target(
            admitted,
            profile,
            true,
            &optimization_core::PostTerminalOptimizationSelections::default(),
            validation_limit,
            |target| {
                accepted.set(difference.map(|operation| operation.fact(artifact, target)));
            },
            |physical| {
                let program = &physical.stage.program().frame.instructions;
                assert_eq!(program.psi, artifact.manifest().semantic());
                assert_eq!(program.machine.target, profile.native_target());
                literal.inspect(program);
                if let Some(operation) = difference {
                    operation.inspect(target, program, accepted.get().unwrap());
                }
            },
        );
        let object = body.projection.object();
        if let Some(operation) = difference {
            let function = object.function_on_machine(operation.machine).unwrap();
            operation.check_bytes(target, function.bytes(object));
        }
        let function = object.function_on_machine(literal.machine).unwrap();
        let bytes = function.bytes(object);
        let expected = literal.bytes(profile.native_target().architecture);
        let matches = |actual: &[u8]| actual == expected;
        assert!(
            matches(bytes),
            "{profile:?} {bytes:02x?} vs {expected:02x?}"
        );
        for bit in 0..bytes.len() * 8 {
            let mut corrupted = bytes.to_vec();
            corrupted[bit / 8] ^= 1 << (bit % 8);
            assert!(!matches(&corrupted), "{profile:?} bit {bit}");
        }
        eprintln!(
            "scalar {profile:?} machine={:?} operation={:?} result={:?} bytes={bytes:02x?}",
            literal.machine, literal.operation, literal.result.id
        );
    }
}

#[test]
fn scalar_return_preserves_the_materialized_value_and_abi_register() {
    let artifact = constant_artifact(false);
    let literal = Literal::from_psi(&artifact.semantic_module().machines[0]);
    check_all_targets(&artifact, &literal, None);
}

// Emit from the worktree root with OMEGA_LIBRARY_ROOT="$PWD/source/library":
// omega --emit-psi build/scalar.psi source-rust/subsystems/compiler/psi-to-code/tests/fixtures/physical_publication/positive/scalar_return/main.omg
// Set OMEGA_CHECKED_SCALAR_PSI to replay that file alongside the saved one.
#[test]
fn checked_difference_preserves_operands_and_proof_across_abi_transfers() {
    checked_scalar_return(include_bytes!(
        "../fixtures/physical_publication/positive/scalar_return/checked.psi"
    ));
    if let Some(path) = std::env::var_os("OMEGA_CHECKED_SCALAR_PSI") {
        checked_scalar_return(&std::fs::read(path).unwrap());
    }
}

fn checked_scalar_return(bytes: &[u8]) {
    let artifact = CanonicalTerminalArtifact::from_bytes(bytes).unwrap();
    assert!(artifact.publication_metadata().is_some());
    let module = artifact.semantic_module();
    let Some(terminal_psi::TargetMachineCallable::Machine(entry)) = module.entry else {
        panic!("missing entry")
    };
    let lookup = |id| {
        module
            .machines
            .iter()
            .find(|machine| machine.id == id)
            .unwrap()
    };
    let OperationKind::Call { callee, .. } = lookup(entry).blocks[0].operations[0].kind else {
        panic!("expected direct call")
    };
    let literal = Literal::from_psi(lookup(callee));
    assert_eq!(literal.bits, 0xabcd);
    let operation = lookup(entry).blocks[0].operations.last().unwrap();
    let OperationKind::Call { callee, .. } = operation.kind else {
        panic!("expected direct subtraction call")
    };
    let difference = super::difference::Difference::from_psi(&artifact, lookup(callee));
    check_all_targets(&artifact, &literal, Some(&difference));
}
