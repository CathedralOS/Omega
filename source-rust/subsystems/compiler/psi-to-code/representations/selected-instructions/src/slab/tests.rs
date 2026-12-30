use super::*;
use SelectedTerminator as Term;
use semantic_vocabulary::{MachineId, ObligationId, ValueId};
fn example(kind: SelectedInstructionKind) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(99),
        kind,
        constraint: RegisterConstraintKey::instruction(u32::MAX),
        operands: SelectedOperands::new(),
        implicit_uses: RegisterUnitList::EMPTY,
        implicit_defs: RegisterUnitList::EMPTY,
        clobbers: RegisterUnitList::EMPTY,
        provenance: SelectedInstructionProvenance::default(),
    }
}
pub(crate) fn round_trip_kinds(examples: &[SelectedInstructionKind]) {
    let mut slab = SelSlab::default();
    for kind in examples.iter().chain(&kinds::inline_examples()) {
        let instruction = example(*kind);
        let index = slab.push_instruction(&instruction);
        assert_eq!(
            slab.instruction(&slab.instructions[index as usize]),
            instruction
        );
    }
}
#[test]
fn wide_operands_and_provenance() {
    let mut slab = SelSlab::default();
    let mut instruction = example(SelectedInstructionKind::CopyI64);
    for operand in 0..300u16 {
        instruction.operands.push(SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(u32::from(operand)),
            access: match operand % 3 {
                0 => RegisterOperandAccess::Use,
                1 => RegisterOperandAccess::Def,
                2 => RegisterOperandAccess::UseDef,
                invalid => panic!("{invalid}"),
            },
            class: RegisterClassId(if operand == 8 { u16::MAX } else { 2 }),
            fixed_view: (operand != 0)
                .then_some(RegisterViewId(u16::MAX - operand.saturating_sub(1))),
            tied_to: operand.checked_sub(1),
            early_clobber: operand % 2 == 0,
        });
    }
    let machine = MachineId::new(1).unwrap();
    let obligation = ObligationId::new(3).unwrap();
    let mut provenance = SelectedInstructionProvenance::default();
    for step in 0..4 {
        if step == 1 {
            provenance.push_operation(OperationId::new(1).unwrap());
            provenance.push_edge(EdgeId::new(2).unwrap());
            provenance.push_value(ValueId::new(4).unwrap());
            provenance.push_obligation(obligation);
        }
        if step == 2 {
            provenance.set_inlined_machine(machine);
        }
        if step == 3 {
            provenance.push_inlined_obligation(machine, obligation);
        }
        instruction.provenance = provenance.clone();
        slab.push_instruction(&instruction);
        assert_eq!(slab.instruction(&slab.instructions[step]), instruction);
    }
    assert!(slab.operand_overflow.len() >= 284);
}
#[test]
fn all_terminators_origins_and_reuse() {
    let instruction = example(SelectedInstructionKind::Jump);
    let operation = OperationId::new(2).unwrap();
    let source = BlockId::new(3).unwrap();
    let psi_edge = EdgeId::new(5).unwrap();
    let edge = |target| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(psi_edge),
        block: SelectedBlockId(target),
        source_target: source,
        bindings: vec![SelectedValueBinding {
            semantic: operation_operands::values::ValueBinding {
                argument: ValueId::new(u64::from(target)).unwrap(),
                parameter: ValueId::new(9).unwrap(),
                scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                    semantic_vocabulary::BooleanWidth::BYTE,
                ),
            },
            transport: SelectedValueTransport::Registers {
                argument: VirtualRegisterId(target),
                parameter: VirtualRegisterId(9),
            },
        }],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![operation_evidence::provenance::WorkSettlement {
            site: operation.into(),
            units: u64::from(target),
        }],
    };
    let terms = [
        Term::EliminateEmpty {
            instruction: instruction.clone(),
            psi_edge,
        },
        Term::InvokeNoNormal {
            instruction: instruction.clone(),
            psi_edge,
        },
        Term::OperationInvokeNoNormal {
            instruction: instruction.clone(),
            operation,
        },
        Term::OperationTrap {
            instruction: instruction.clone(),
            operation,
        },
        Term::Crash {
            instruction: instruction.clone(),
            psi_edge,
            cause: terminal_psi::CrashCause::Trap,
            site_guard: vec![],
            frontier_lower_bound: vec![semantic_vocabulary::ClaimId::new(5).unwrap()],
        },
        Term::PrivilegeExit {
            instruction: instruction.clone(),
            psi_edge,
            kind: terminal_psi::PrivilegeExitKind::SystemReturn,
        },
        Term::HostedExitProcess {
            instruction: instruction.clone(),
            completion_edge: psi_edge,
        },
        Term::Jump {
            instruction: instruction.clone(),
            successor: edge(1),
        },
        Term::ConditionalBranch {
            instruction: instruction.clone(),
            when_nonzero: edge(1),
            when_zero: edge(2),
        },
        Term::ConditionalBranchZero {
            instruction: instruction.clone(),
            when_zero: edge(1),
            when_nonzero: edge(2),
        },
        Term::ConditionalBranchU64LessThan {
            instruction: instruction.clone(),
            when_less: edge(1),
            when_not_less: edge(2),
        },
        Term::ConditionalBranchI64LessThan {
            instruction: instruction.clone(),
            when_less: edge(1),
            when_not_less: edge(2),
        },
        Term::ConditionalBranchU64GreaterOrEqual {
            instruction: instruction.clone(),
            when_not_less: edge(1),
            when_less: edge(2),
        },
        Term::ConditionalBranchI64GreaterOrEqual {
            instruction: instruction.clone(),
            when_not_less: edge(1),
            when_less: edge(2),
        },
        Term::ConditionalBranchU64LessOrEqual {
            instruction: instruction.clone(),
            when_less_or_equal: edge(1),
            when_greater: edge(2),
        },
        Term::ConditionalBranchU64GreaterThan {
            instruction: instruction.clone(),
            when_greater: edge(1),
            when_less_or_equal: edge(2),
        },
        Term::Return {
            instruction: instruction.clone(),
            psi_return_edge: psi_edge,
        },
        Term::TailCall {
            instruction: instruction.clone(),
            psi_return_edge: psi_edge,
        },
    ];
    let origins = [
        SelectedBlockOrigin::Source(source),
        SelectedBlockOrigin::Operation { source, operation },
        SelectedBlockOrigin::CaseDispatch {
            source,
            case_ordinal: 9,
        },
        SelectedBlockOrigin::EdgeTransfer {
            edge: psi_edge,
            target: source,
        },
    ];
    let blocks = terms
        .into_iter()
        .enumerate()
        .map(|(index, terminator)| SelectedBlock {
            id: SelectedBlockId(index as u32),
            origin: origins[index % 4],
            instructions: vec![example(SelectedInstructionKind::WrappingMultiplyI64)],
            terminator,
        })
        .collect();
    let mut function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: vec![],
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![],
        }),
        entry_block: SelectedBlockId(0),
        blocks,
    };
    let mut slab = SelSlab::from_selected_function(&function);
    assert_eq!(slab.opt_flags, function.opt_flags());
    assert!(slab.opt_flags.contains(
        FunctionOptFlags::HAS_BACKEDGE
            | FunctionOptFlags::HAS_MULTI_BLOCK
            | FunctionOptFlags::HAS_COND_BRANCH
            | FunctionOptFlags::HAS_DIV_OR_MUL
    ));
    assert_eq!(slab.materialize_selected_function(), function);
    let mut emitted = function.blocks.clone();
    assert_eq!(emitted.opt_flags(), slab.opt_flags);
    emitted.truncate(0);
    assert_eq!(emitted.opt_flags(), FunctionOptFlags::default());
    let capacity = slab.instructions.capacity();
    slab.clear_retain_capacity();
    assert_eq!(capacity, slab.instructions.capacity());
    function.blocks.truncate(1);
    function.blocks[0].instructions.clear();
    assert_eq!(function.opt_flags(), FunctionOptFlags::default());
    slab.fill(&function);
    assert_eq!(slab.materialize_selected_function(), function);
}

#[test]
fn growing_a_scalar_operand_span_does_not_overwrite_the_next_instruction() {
    let mut slab = SelSlab::default();
    let instruction = example(SelectedInstructionKind::CopyI64);
    slab.push_instruction(&instruction);
    slab.push_instruction(&instruction);
    let second = slab.instruction(&slab.instructions[1]);
    let mut operands = instruction.operands.as_slice().to_vec();
    let extra = SelectedOperand {
        operand: operands.len() as u16,
        virtual_register: VirtualRegisterId(73),
        class: RegisterClassId(1),
        access: RegisterOperandAccess::Def,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    operands.push(extra);
    slab.rewrite_scalar(
        0,
        instruction.kind,
        None,
        &operands,
        [RegisterUnitList::EMPTY; 3],
    );
    assert_eq!(slab.instruction(&slab.instructions[0]).operands, operands);
    assert_eq!(slab.instruction(&slab.instructions[1]), second);
}
