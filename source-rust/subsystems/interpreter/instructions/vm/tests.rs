// Unit tests for fast-VM bytecode compilation and execution.

use super::*;
use crate::boundary::effects::{TerminalEffect, TerminalEffectHandler, TerminalEffectRejection};
use crate::boundary::results::{TerminalExecutionResult, TerminalExecutionStatus};
use crate::engine::calls::frames::tests::empty_program;
use semantic_vocabulary::{IntegerSign, OperationId};
use std::sync::Arc;
use terminal_psi::{Block, OperationResult, TerminalMachine, ValueDeclaration};
use terminal_work::WorkMeter;

struct RejectingHandler;
impl TerminalEffectHandler for RejectingHandler {
    fn handle_effect(
        &mut self,
        _: &TerminalEffect,
        _: crate::TerminalEffectMemory<'_>,
    ) -> Result<crate::TerminalEffectResult, TerminalEffectRejection> {
        unreachable!("pure test program emits no effects")
    }
}

fn u64_ty() -> IntegerType {
    IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
}

fn val_decl(id: u64) -> ValueDeclaration {
    ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type: ScalarType::Integer(u64_ty()),
        qualifications: Default::default(),
        secrecy: Default::default(),
    }
}

fn run_module(module: terminal_psi::TerminalModule) -> TerminalExecutionResult {
    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    ));
    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let mut meter = WorkMeter::with_budget(1_000);
    let mut handler = RejectingHandler;
    match execution.resume(&mut meter, &mut handler).unwrap() {
        TerminalExecutionStatus::Complete(result) => result,
        other @ TerminalExecutionStatus::SponsorExhausted(_)
        | other @ TerminalExecutionStatus::AwaitingEffect(_)
        | other @ TerminalExecutionStatus::HostComputationPending(_)
        | other @ TerminalExecutionStatus::Crashed(_)
        | other @ TerminalExecutionStatus::ExternalCompletion(_) => {
            panic!("expected Complete, got {other:?}")
        }
    }
}

#[test]
fn pure_scalar_call_returning_via_slow_return_advances_caller_once() {
    let mut module = (**empty_program().catalogs).clone();
    let callee_id = MachineId::new(2).unwrap();
    let mut callee = module.machines[0].clone();
    callee.id = callee_id;
    let argument = val_decl(1);
    let one = val_decl(2);
    // ValueId above DENSE_LIMIT keeps `callee` pure-scalar while forcing
    // its `Return` terminator onto the slow `settle_return` path.
    let sum = val_decl(100_000);
    callee.contract.parameters = vec![argument];
    callee.contract.result = TerminalMachineResult::Scalar(sum);
    callee.blocks = vec![Block {
        id: BlockId::new(1).unwrap(),
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(one),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(1),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(sum),
                OperationKind::WrappingIntegerAdd {
                    left: argument.id,
                    right: one.id,
                },
            ),
        ]
        .into(),
        terminator: Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: sum.id,
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();
    module.machines.push(callee);

    let five = val_decl(1);
    let called = val_decl(2);
    let ten = val_decl(3);
    let total = val_decl(4);
    let caller = &mut module.machines[0];
    caller.contract.result = TerminalMachineResult::Scalar(total);
    caller.blocks[0].operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(five),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(5),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(called),
            OperationKind::Call {
                callee: callee_id,
                arguments: vec![five.id].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ),
        Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Scalar(ten),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(10),
            },
        ),
        Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Scalar(total),
            OperationKind::WrappingIntegerAdd {
                left: called.id,
                right: ten.id,
            },
        ),
    ]
    .into();
    caller.blocks[0].terminator = Terminator::Return {
        edge: EdgeId::new(2).unwrap(),
        value: total.id,
        cleanup_actions: Vec::new().into(),
    };

    assert_eq!(
        run_module(module),
        TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(16),
        })
    );
}

#[test]
fn generic_call_returning_via_fast_return_does_not_skip_following_op() {
    let mut module = (**empty_program().catalogs).clone();
    let callee_id = MachineId::new(2).unwrap();
    let mut callee: TerminalMachine = module.machines[0].clone();
    callee.id = callee_id;
    callee.contract.result = TerminalMachineResult::Unit;
    callee.blocks = vec![Block {
        id: BlockId::new(1).unwrap(),
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: Default::default(),
        terminator: Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();
    module.machines.push(callee);

    let answer = val_decl(1);
    let caller = &mut module.machines[0];
    caller.contract.result = TerminalMachineResult::Scalar(answer);
    // `CallUnit` takes the generic call path
    // while the pure-unit callee returns via `try_execute_fast_return`.
    caller.blocks[0].operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Unit,
            OperationKind::CallUnit {
                callee: callee_id,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                claim_transfers: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(answer),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(42),
            },
        ),
    ]
    .into();
    caller.blocks[0].terminator = Terminator::Return {
        edge: EdgeId::new(2).unwrap(),
        value: answer.id,
        cleanup_actions: Vec::new().into(),
    };

    assert_eq!(
        run_module(module),
        TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(42),
        })
    );
}

#[test]
fn vm_checks_the_call_and_continuation_even_on_a_recursive_edge() {
    let mut program = empty_program();
    let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
    let mut other = module.machines[0].clone();
    other.id = MachineId::new(2).unwrap();
    module.machines.push(other);
    let target = module.machines[0].id;
    let r = val_decl(1);
    module.machines[0].contract.result = TerminalMachineResult::Scalar(r);
    module.machines[0].blocks[0]
        .operations
        .push(Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(r),
            OperationKind::Call {
                callee: target,
                arguments: vec![].into(),
                erased_arguments: vec![].into(),
                erased_proof_arguments: vec![].into(),
                requirement_obligations: vec![].into(),
                crash_continuations: vec![].into(),
            },
        ));
    module.machines[0].blocks[0].terminator = Terminator::Return {
        edge: EdgeId::new(1).unwrap(),
        value: r.id,
        cleanup_actions: vec![].into(),
    };
    let compiled = CompiledProgram::compile(&program);
    let checked = compiled.machine(&program, 0).unwrap();
    assert!(matches!(
        checked.blocks[0].ops.slice(&checked.pools.ops)[0],
        CompiledOp::PureScalarCall { callee_idx: 0, .. }
    ));
    assert!(compiled.machines[1].get().is_none());
    assert!(compiled.machine(&program, usize::MAX).is_err());

    let reject = |edit: fn(&mut CompiledMachine)| {
        let mut code = compiled.compile_machine(&program, 0);
        edit(&mut code);
        assert!(control::CheckedMachine::check(&program.catalogs, 0, code).is_none());
    };
    reject(|code| code.id = MachineId::new(2).unwrap());
    reject(|code| code.entry_block_id = BlockId::new(2).unwrap());
    reject(|code| code.blocks = std::sync::Arc::from([]));
    reject(|code| {
        std::sync::Arc::get_mut(&mut code.blocks).unwrap()[0].ops = VmPoolRange::EMPTY;
    });
    reject(|code| {
        let ops = std::sync::Arc::get_mut(&mut code.pools.ops).unwrap();
        ops[0] = CompiledOp::BooleanConstant {
            width: semantic_vocabulary::BooleanWidth::BYTE,
            dst: 0,
            value: true,
        }
    });
    reject(|code| {
        let ops = std::sync::Arc::get_mut(&mut code.pools.ops).unwrap();
        let CompiledOp::PureScalarCall { callee_idx, .. } = &mut ops[0] else {
            unreachable!()
        };
        *callee_idx = 1;
    });
    reject(|code| {
        let ops = std::sync::Arc::get_mut(&mut code.pools.ops).unwrap();
        let CompiledOp::PureScalarCall { dst, .. } = &mut ops[0] else {
            unreachable!()
        };
        *dst = Some((1, ValueId::new(2).unwrap()));
    });
    reject(|code| {
        let blocks = std::sync::Arc::get_mut(&mut code.blocks).unwrap();
        blocks[0].terminator = CompiledTerminator::FastReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            edge_units: 1,
            has_primitive_locals: false,
            cleanup_actions: VmPoolRange::EMPTY,
        }
    });

    let code = compiled.compile_machine(&program, 0);
    let mut source = (**program.catalogs).clone();
    source.machines[0].blocks[0].operations[0].suspension_crossing =
        Some(semantic_vocabulary::SuspensionCrossingId::new(1).unwrap());
    assert!(control::CheckedMachine::check(&source, 0, code).is_none());
}

#[test]
fn vm_caches_rejection_and_does_not_skip_return_cleanup() {
    let mut program = empty_program();
    let compiled = CompiledProgram::compile(&program);
    let code = compiled.compile_machine(&program, 0);
    let source = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
    let Terminator::ReturnUnit {
        cleanup_actions, ..
    } = &mut source.machines[0].blocks[0].terminator
    else {
        unreachable!()
    };
    cleanup_actions.push(terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
        PlaceId::new(1).unwrap(),
    ));
    assert!(control::CheckedMachine::check(source, 0, code).is_none());
    source.machines[0].entry = BlockId::new(2).unwrap();
    assert!(compiled.machine(&program, 0).is_err());
    assert!(matches!(compiled.machines[0].get(), Some(None)));
    assert!(compiled.machine(&program, 0).is_err());
}

#[test]
fn compiled_entry_and_dispatch_share_sparse_block_slots() {
    let mut program = empty_program();
    let machine = &mut Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut()
        .machines[0];
    let mut entry = machine.blocks[0].clone();
    let sparse = BlockId::new(u64::MAX).unwrap();
    entry.id = sparse;
    entry.terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(2).unwrap(),
        cleanup_actions: Default::default(),
    };
    machine.entry = sparse;
    machine.blocks = vec![machine.blocks[0].clone(), entry].into();
    let compiled = CompiledProgram::compile(&program);
    let translation = compiled.machine(&program, 0).unwrap();
    let source = &program.catalogs.machines[0];
    let body = program.machine_body_by_slot(0).unwrap();
    assert_eq!(translation.entry_block_idx, 1);
    assert_eq!(translation.block_index(body, sparse), Some(1));
    assert_eq!(translation.block_index(body, source.blocks[0].id), Some(0));
    assert_eq!(
        translation.block_index(body, BlockId::new(2).unwrap()),
        None
    );
}

#[test]
fn lazy_vm_compilation_compiles_only_visited_machines_and_handles_overflow_ids() {
    let mut program = empty_program();
    let module = std::sync::Arc::get_mut(&mut program)
        .unwrap()
        .fixture_module_mut();
    let overflow_id = MachineId::new(70_000).unwrap();
    let mut second: TerminalMachine = module.machines[0].clone();
    second.id = overflow_id;
    second.contract.result = TerminalMachineResult::Unit;
    second.blocks = vec![Block {
        id: BlockId::new(1).unwrap(),
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: Default::default(),
        terminator: Terminator::ReturnUnit {
            edge: EdgeId::new(1).unwrap(),
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();
    module.machines.push(second);

    let compiled = CompiledProgram::compile(&program);
    assert!(compiled.machines.iter().all(|slot| slot.get().is_none()));
    assert_eq!(compiled.machine_index(MachineId::new(1).unwrap()), Some(0));
    assert_eq!(compiled.machine_index(overflow_id), Some(1));
    assert_eq!(compiled.machine_index(MachineId::new(2).unwrap()), None);
    assert_eq!(
        compiled.machine_index(MachineId::new(70_001).unwrap()),
        None
    );

    let visited = compiled.machine(&program, 1).unwrap();
    assert_eq!(visited.id, overflow_id);
    assert!(compiled.machines[0].get().is_none());
    assert!(compiled.machines[1].get().is_some());
}

#[test]
fn fast_array_table_reuses_slots_across_version_turnover() {
    let mut table = FastArrayTable::default();
    table.set(1, 100, None, 26, 5, (0, 11));
    assert_eq!(table.get(1, 100, Some(0), 5), None);
    assert_eq!(table.get(1, 100, None, 5), Some((0, 11)));
    let dense_field = Some(1u32);
    let sparse_field = Some(u32::MAX);
    table.set(1, 100, dense_field, 26, 5, (0, 11));
    table.set(1, 100, dense_field, 26, 25, (1, 22));
    table.set(1, 100, sparse_field, 100, 2, (2, 33));
    assert_eq!(table.get(1, 100, dense_field, 5), Some((0, 11)));
    assert_eq!(table.get(1, 100, dense_field, 25), Some((1, 22)));
    assert_eq!(table.get(1, 100, sparse_field, 2), Some((2, 33)));
    let capacity = table.slots.capacity();

    table.set(2, 100, dense_field, 26, 1, (3, 44));
    assert_eq!(table.slots.capacity(), capacity);
    assert_eq!(table.get(2, 100, dense_field, 5), None);
    assert_eq!(table.get(2, 100, dense_field, 25), None);
    assert_eq!(table.get(2, 100, sparse_field, 2), None);
    assert_eq!(table.get(2, 100, dense_field, 1), Some((3, 44)));

    table.set(2, 101, sparse_field, 100, 2, (4, 55));
    assert_eq!(table.get(2, 101, dense_field, 1), None);
    assert_eq!(table.get(2, 101, sparse_field, 2), Some((4, 55)));
}

#[test]
fn fast_edge_distinguishes_self_rebind_swap_from_direct_binding() {
    let mut module = (**empty_program().catalogs).clone();
    let a0 = val_decl(1);
    let b0 = val_decl(2);
    let loop_a = val_decl(3);
    let loop_b = val_decl(4);
    let done_sum = val_decl(5);
    let cmp_flag = val_decl(6);
    let zero = val_decl(7);
    let entry = BlockId::new(1).unwrap();
    let swap_block = BlockId::new(2).unwrap();
    let done_block = BlockId::new(3).unwrap();
    let machine = &mut module.machines[0];
    machine.contract.result = TerminalMachineResult::Scalar(done_sum);
    machine.blocks = vec![
        Block {
            id: entry,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(a0),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(10),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(b0),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(30),
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: swap_block,
                arguments: vec![a0.id, b0.id].into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: Vec::new().into(),
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        },
        Block {
            id: swap_block,
            parameters: vec![loop_a, loop_b].into(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(3).unwrap(),
                    OperationResult::Scalar(zero),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(20),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(4).unwrap(),
                    OperationResult::Scalar(ValueDeclaration {
                        id: cmp_flag.id,
                        scalar_type: ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                        qualifications: Default::default(),
                        secrecy: Default::default(),
                    }),
                    OperationKind::IntegerLessThan {
                        left: loop_a.id,
                        right: zero.id,
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Conditional {
                condition: cmp_flag.id,
                when_true: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(2).unwrap(),
                    target: swap_block,
                    arguments: vec![loop_b.id, loop_a.id].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
                when_false: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(3).unwrap(),
                    target: done_block,
                    arguments: vec![loop_a.id, loop_b.id].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
            },
            assembly_exit: None,
        },
        Block {
            id: done_block,
            parameters: vec![
                ValueDeclaration {
                    id: ValueId::new(8).unwrap(),
                    scalar_type: ScalarType::Integer(u64_ty()),
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                },
                ValueDeclaration {
                    id: ValueId::new(9).unwrap(),
                    scalar_type: ScalarType::Integer(u64_ty()),
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                },
            ]
            .into(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(5).unwrap(),
                OperationResult::Scalar(done_sum),
                OperationKind::WrappingIntegerSubtract {
                    left: ValueId::new(8).unwrap(),
                    right: ValueId::new(9).unwrap(),
                },
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(4).unwrap(),
                value: done_sum.id,
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        },
    ]
    .into();

    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(
            module.clone(),
        )),
        None,
        None,
    ));
    let compiled = CompiledProgram::compile(&program);
    let compiled_machine = compiled.machine(&program, 0).unwrap();
    // Entry jump writes (3, 4) from (1, 2): disjoint, no self-rebind.
    match &compiled_machine.blocks[0].terminator {
        CompiledTerminator::FastJump(edge) => assert!(!edge.has_self_rebind),
        other @ CompiledTerminator::FastConditional { .. }
        | other @ CompiledTerminator::FastReturnScalar { .. }
        | other @ CompiledTerminator::FastReturnUnit { .. }
        | other @ CompiledTerminator::FastReturnStructural { .. }
        | other @ CompiledTerminator::Cold => panic!("expected FastJump, got {other:?}"),
    }
    // Conditional true edge swaps (3, 4) <- (4, 3): requires self-rebind staging.
    // Conditional false edge writes (8, 9) <- (3, 4): disjoint, no self-rebind.
    match &compiled_machine.blocks[1].terminator {
        CompiledTerminator::FastConditional {
            when_true,
            when_false,
            ..
        } => {
            assert!(when_true.has_self_rebind);
            assert!(!when_false.has_self_rebind);
            // Fixture execution normally uses the reference dispatcher. Drive
            // the checked fast edge explicitly, including a denied charge.
            let mut execution = TerminalExecution::start_with_program(
                program.clone(),
                &[],
                Default::default(),
                None,
                None,
            )
            .unwrap();
            execution.current = swap_block;
            let integer = |value| TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(value),
            };
            execution.values.insert(loop_a.id, integer(10)).unwrap();
            execution.values.insert(loop_b.id, integer(30)).unwrap();
            let mut exhausted = WorkMeter::with_budget(0);
            let denied = execution
                .try_execute_fast_edge(when_true, &compiled_machine.pools, &mut exhausted)
                .unwrap();
            assert!(matches!(
                denied,
                Some(crate::engine::execution::TerminatorFlow::Yield(_))
            ));
            assert_eq!(execution.values.get(&loop_a.id), Some(&integer(10)));
            let mut meter = WorkMeter::with_budget(1000);
            for expected in [30, 10, 30] {
                let flow = execution
                    .try_execute_fast_edge(when_true, &compiled_machine.pools, &mut meter)
                    .unwrap();
                assert!(matches!(
                    flow,
                    Some(crate::engine::execution::TerminatorFlow::Continue)
                ));
                assert!(execution.scratch.scalars.is_empty());
                assert_eq!(execution.values.get(&loop_a.id), Some(&integer(expected)));
                assert_eq!(
                    execution.values.get(&loop_b.id),
                    Some(&integer(40 - expected))
                );
            }
        }
        other @ CompiledTerminator::FastJump(_)
        | other @ CompiledTerminator::FastReturnScalar { .. }
        | other @ CompiledTerminator::FastReturnUnit { .. }
        | other @ CompiledTerminator::FastReturnStructural { .. }
        | other @ CompiledTerminator::Cold => {
            panic!("expected FastConditional, got {other:?}")
        }
    }

    let reject = |edit: fn(&mut CompiledMachine)| {
        let mut code = compiled.compile_machine(&program, 0);
        edit(&mut code);
        assert!(control::CheckedMachine::check(&module, 0, code).is_none());
    };
    reject(|code| {
        let blocks = std::sync::Arc::get_mut(&mut code.blocks).unwrap();
        let CompiledTerminator::FastJump(edge) = &mut blocks[0].terminator else {
            unreachable!()
        };
        edge.target_block_idx = 2;
    });
    reject(|code| {
        let blocks = std::sync::Arc::get_mut(&mut code.blocks).unwrap();
        let CompiledTerminator::FastConditional {
            when_true,
            when_false,
            ..
        } = &mut blocks[1].terminator
        else {
            unreachable!()
        };
        std::mem::swap(when_true, when_false);
    });
    reject(|code| {
        let blocks = std::sync::Arc::get_mut(&mut code.blocks).unwrap();
        let CompiledTerminator::FastConditional { cond_slot, .. } = &mut blocks[1].terminator
        else {
            unreachable!()
        };
        *cond_slot += 1;
    });
    let mut extra_cleanup = module.clone();
    let Terminator::Conditional { when_false, .. } =
        &mut extra_cleanup.machines[0].blocks[1].terminator
    else {
        unreachable!()
    };
    when_false
        .cleanup_actions
        .push(terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
            PlaceId::new(1).unwrap(),
        ));
    assert!(
        control::CheckedMachine::check(&extra_cleanup, 0, compiled.compile_machine(&program, 0))
            .is_none()
    );

    // After 1 swap, loop_a=30, loop_b=10 -> 30 - 10 = 20.
    assert_eq!(
        run_module(module),
        TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(20),
        })
    );
}

#[test]
fn fast_return_rejects_mismatched_scalar_type_and_result_kind() {
    let mut module = (**empty_program().catalogs).clone();
    let callee_id = MachineId::new(2).unwrap();
    let mut callee = module.machines[0].clone();
    callee.id = callee_id;
    let bad_bool = ValueDeclaration {
        id: ValueId::new(1).unwrap(),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    callee.contract.parameters = Vec::new();
    callee.contract.result = TerminalMachineResult::Scalar(val_decl(2));
    callee.blocks = vec![Block {
        id: callee.entry,
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(bad_bool),
            OperationKind::BooleanConstant { value: true },
        )]
        .into(),
        terminator: Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: bad_bool.id,
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();

    let caller_result = val_decl(1);
    module.machines[0].contract.parameters = Vec::new();
    module.machines[0].contract.result = TerminalMachineResult::Scalar(caller_result);
    module.machines[0].blocks = vec![Block {
        id: module.machines[0].entry,
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: vec![Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Scalar(caller_result),
            OperationKind::Call {
                callee: callee_id,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                requirement_obligations: Vec::new().into(),
                crash_continuations: Vec::new().into(),
            },
        )]
        .into(),
        terminator: Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: caller_result.id,
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();
    module.machines.push(callee);

    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(
            module.clone(),
        )),
        None,
        None,
    ));
    let compiled = CompiledProgram::compile(&program);
    let mut tampered = compiled.compile_machine(&program, 1);
    match &mut std::sync::Arc::get_mut(&mut tampered.blocks).unwrap()[0].terminator {
        CompiledTerminator::FastReturnScalar { expected_type, .. } => {
            assert_eq!(*expected_type, ScalarType::Integer(u64_ty()));
            *expected_type = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
        }
        other @ CompiledTerminator::FastJump(_)
        | other @ CompiledTerminator::FastConditional { .. }
        | other @ CompiledTerminator::FastReturnUnit { .. }
        | other @ CompiledTerminator::FastReturnStructural { .. }
        | other @ CompiledTerminator::Cold => {
            panic!("expected FastReturnScalar, got {other:?}")
        }
    }
    assert!(control::CheckedMachine::check(&module, 1, tampered).is_none());

    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let mut meter = WorkMeter::with_budget(1_000);
    let mut handler = RejectingHandler;
    assert!(matches!(
        execution.resume(&mut meter, &mut handler),
        Err(TerminalInterpretError::ExecutionSite { cause, .. })
            if matches!(
                cause.as_ref(),
                TerminalInterpretError::VerifiedOperationMalformed { .. }
            )
    ));

    // ReturnUnit in a scalar-returning machine and Return in a unit-returning
    // machine must stay on the generic terminator path.
    let mut mismatched_unit = module.clone();
    mismatched_unit.machines[1].blocks[0].terminator = Terminator::ReturnUnit {
        edge: EdgeId::new(1).unwrap(),
        cleanup_actions: Vec::new().into(),
    };
    mismatched_unit.machines[1].contract.result = TerminalMachineResult::Scalar(val_decl(2));
    let unit_prog = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&mismatched_unit).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(
            mismatched_unit,
        )),
        None,
        None,
    ));
    assert!(matches!(
        CompiledProgram::compile(&unit_prog)
            .machine(&unit_prog, 1)
            .unwrap()
            .blocks[0]
            .terminator,
        CompiledTerminator::Cold
    ));

    let mut mismatched_scalar = module;
    mismatched_scalar.machines[1].contract.result = TerminalMachineResult::Unit;
    let scalar_prog = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&mismatched_scalar).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(
            mismatched_scalar,
        )),
        None,
        None,
    ));
    assert!(matches!(
        CompiledProgram::compile(&scalar_prog)
            .machine(&scalar_prog, 1)
            .unwrap()
            .blocks[0]
            .terminator,
        CompiledTerminator::Cold
    ));
}

#[test]
fn integer_constant_rejects_out_of_range_literal_on_fast_and_slow_paths() {
    let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
    let make_module = |raw: u128| {
        let mut module = (**empty_program().catalogs).clone();
        let result = ValueDeclaration {
            id: ValueId::new(1).unwrap(),
            scalar_type: ScalarType::Integer(u8_ty),
            qualifications: Default::default(),
            secrecy: Default::default(),
        };
        module.machines[0].contract.parameters = Vec::new();
        module.machines[0].contract.result = TerminalMachineResult::Scalar(result);
        module.machines[0].blocks = vec![Block {
            id: module.machines[0].entry,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(result),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(raw),
                },
            )]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: result.id,
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        }]
        .into();
        module
    };

    let valid_module = make_module(255);
    assert_eq!(
        run_module(valid_module),
        TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: u8_ty,
            value: IntegerValue::Unsigned(255),
        })
    );

    let invalid_module = make_module(300);
    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&invalid_module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(
            invalid_module,
        )),
        None,
        None,
    ));
    let compiled = CompiledProgram::compile(&program);
    assert!(matches!(
        {
            let machine = compiled.machine(&program, 0).unwrap();
            &machine.blocks[0].ops.slice(&machine.pools.ops)[0]
        },
        CompiledOp::Cold
    ));
    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let mut meter = WorkMeter::with_budget(1_000);
    let mut handler = RejectingHandler;
    assert!(matches!(
        execution.resume(&mut meter, &mut handler),
        Err(TerminalInterpretError::ExecutionSite { cause, .. })
            if matches!(
                cause.as_ref(),
                TerminalInterpretError::VerifiedOperationMalformed { .. }
            )
    ));
}

#[test]
fn fast_record_paths_enforce_write_only_read_and_linear_store_custody() {
    let mut module = (**empty_program().catalogs).clone();
    let scalar_field_identity = terminal_psi::TerminalIdentityIndex(1);
    let array_field_identity = terminal_psi::TerminalIdentityIndex(2);
    let elem_type_id = StructuralTypeId::new(1).unwrap();
    let array_type_id = StructuralTypeId::new(2).unwrap();
    let record_type_id = StructuralTypeId::new(3).unwrap();
    let make_decl = |id, shape| terminal_psi::StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        quotient_carrier: None,
        id,
        identity: Default::default(),
        owns_linear_claim: false,
        multiplicity: StructuralMultiplicity::Unrestricted,
        no_code_affine_cleanup: true,
        descriptor_cleanup: true,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        shape,
        scalar_restriction: None,
        requires: Vec::new(),
    };
    module.types.structural_types.extend([
        make_decl(
            elem_type_id,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u64_ty())),
        ),
        make_decl(
            array_type_id,
            StructuralTypeShape::FixedArray {
                element: elem_type_id,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
        ),
        make_decl(
            record_type_id,
            StructuralTypeShape::Record {
                fields: vec![
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: scalar_field_identity,
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(
                            u64_ty(),
                        )),
                        storage: None,
                    },
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(2).unwrap(),
                        identity: array_field_identity,
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Structural(array_type_id),
                        storage: None,
                    },
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
        ),
    ]);

    let parameter_place = PlaceId::new(1).unwrap();
    let idx_val = val_decl(1);
    let read_field = val_decl(2);
    let read_elem = val_decl(3);
    module.machines[0].contract.parameters = vec![idx_val];
    module.machines[0].contract.structural_parameters =
        vec![terminal_psi::StructuralParameterDeclaration {
            position: 0,
            place: parameter_place,
            structural_type: record_type_id,
            access: StructuralAccess::WriteOnlyBorrow,
            multiplicity: StructuralMultiplicity::Linear,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        }];
    module.machines[0].contract.result = TerminalMachineResult::Scalar(read_field);
    module.machines[0].blocks = vec![Block {
        id: module.machines[0].entry,
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(read_field),
                OperationKind::PrimitiveScalarRead {
                    source: parameter_place,
                    path: vec![StructuralPathSegment::Field(scalar_field_identity)],
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(read_elem),
                OperationKind::PrimitiveScalarRead {
                    source: parameter_place,
                    path: vec![
                        StructuralPathSegment::Field(array_field_identity),
                        StructuralPathSegment::RuntimeIndex {
                            index: idx_val.id,
                            obligation: ObligationId::new(1).unwrap(),
                        },
                    ],
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Unit,
                OperationKind::WriteOnlyPrimitiveStore {
                    destination: parameter_place,
                    path: vec![
                        StructuralPathSegment::Field(array_field_identity),
                        StructuralPathSegment::RuntimeIndex {
                            index: idx_val.id,
                            obligation: ObligationId::new(2).unwrap(),
                        },
                    ],
                    value: idx_val.id,
                    range_obligation: None,
                },
            ),
        ]
        .into(),
        terminator: Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: read_field.id,
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();

    // The direct-array route needs the same admission checks as a record field.
    for (access, multiplicity, can_read, can_store) in [
        (
            StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Unrestricted,
            true,
            true,
        ),
        (
            StructuralAccess::SharedBorrow,
            StructuralMultiplicity::Unrestricted,
            true,
            false,
        ),
        (
            StructuralAccess::WriteOnlyBorrow,
            StructuralMultiplicity::Linear,
            false,
            false,
        ),
    ] {
        let mut direct = module.clone();
        let machine = &mut direct.machines[0];
        let parameter = &mut machine.contract.structural_parameters[0];
        parameter.structural_type = array_type_id;
        parameter.access = access;
        parameter.multiplicity = multiplicity;
        let block = &mut machine.blocks[0];
        let mut operations = block.operations[1..].to_vec();
        for operation in &mut operations {
            let (OperationKind::PrimitiveScalarRead { path, .. }
            | OperationKind::WriteOnlyPrimitiveStore { path, .. }) = &mut operation.kind
            else {
                panic!("expected an array access");
            };
            path.remove(0);
        }
        block.operations = operations.into();
        block.terminator = Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: read_elem.id,
            cleanup_actions: Vec::new().into(),
        };
        machine.contract.result = TerminalMachineResult::Scalar(read_elem);
        let direct_program = AdmittedTerminalProgram::new(
            terminal_codec::TerminalExecutionIdentity::portable(
                terminal_codec::terminal_psi_identity(&direct).unwrap(),
            ),
            Arc::new(crate::embedding::program::ProgramStorage::Fixture(direct)),
            None,
            None,
        );
        let compiled = CompiledProgram::compile(&direct_program);
        let compiled_machine = compiled.machine(&direct_program, 0).unwrap();
        let operations = compiled_machine.blocks[0]
            .ops
            .slice(&compiled_machine.pools.ops);
        assert_eq!(
            matches!(
                operations[0],
                CompiledOp::FastFixedArrayRead {
                    field_identity: None,
                    ..
                }
            ),
            can_read
        );
        assert_eq!(
            matches!(
                operations[1],
                CompiledOp::FastFixedArrayStore {
                    field_identity: None,
                    ..
                }
            ),
            can_store
        );
    }

    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    ));
    let compiled = CompiledProgram::compile(&program);
    let machine = compiled.machine(&program, 0).unwrap();
    let ops = machine.blocks[0].ops.slice(&machine.pools.ops);
    assert!(matches!(ops[0], CompiledOp::Cold));
    assert!(matches!(ops[1], CompiledOp::Cold));
    assert!(matches!(ops[2], CompiledOp::Cold));

    let arguments = [TerminalStructuralValue {
        opaque_identity: 1,
        structural_type: record_type_id,
        path: Vec::new(),
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
    }];
    let scalar_fields = [crate::TerminalStructuralScalarFieldValue {
        argument_index: 0,
        path: Vec::new(),
        field: StructuralFieldId::new(1).unwrap(),
        value: TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(42),
        },
    }];
    let mut execution = TerminalExecution::start_with_program(
        program,
        &[TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(0),
        }],
        crate::TerminalStructuralInputs {
            arguments: &arguments,
            scalar_fields: &scalar_fields,
            ..Default::default()
        },
        None,
        None,
    )
    .unwrap();
    let mut meter = WorkMeter::with_budget(1_000);
    let mut handler = RejectingHandler;
    assert!(matches!(
        execution.resume(&mut meter, &mut handler),
        Err(TerminalInterpretError::ExecutionSite { cause, .. })
            if matches!(
                cause.as_ref(),
                TerminalInterpretError::VerifiedOperationMalformed { .. }
            )
    ));
}

#[test]
fn fast_scalar_record_lifecycle_and_structural_call_match_semantics() {
    run_record_store(terminal_psi::StructuralStoreDisposition::ReplaceDiscardable);
}

#[test]
fn vacant_affine_local_takes_the_source_rows_and_keeps_its_frontier() {
    run_record_store(terminal_psi::StructuralStoreDisposition::Vacant);
}

fn run_record_store(disposition: terminal_psi::StructuralStoreDisposition) {
    let mut module = (**empty_program().catalogs).clone();
    let record_type_id = StructuralTypeId::new(1).unwrap();
    let left_identity = terminal_psi::TerminalIdentityIndex(1);
    let right_identity = terminal_psi::TerminalIdentityIndex(2);
    let left_field = StructuralFieldId::new(1).unwrap();
    let right_field = StructuralFieldId::new(2).unwrap();
    module
        .types
        .structural_types
        .push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: record_type_id,
            identity: Default::default(),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: left_field,
                        identity: left_identity,
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(
                            u64_ty(),
                        )),
                        storage: None,
                    },
                    terminal_psi::StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: right_field,
                        identity: right_identity,
                        relevance: terminal_psi::BindingRelevance::Relevant,
                        field_type: terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(
                            u64_ty(),
                        )),
                        storage: None,
                    },
                ],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });

    let make_struct_result = |place| {
        OperationResult::Structural(terminal_psi::SlabItem::new(
            terminal_psi::StructuralOperationResult {
                place,
                structural_type: record_type_id,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            },
        ))
    };
    let make_affine_param = |place| terminal_psi::StructuralParameterDeclaration {
        position: 0,
        place,
        structural_type: record_type_id,
        multiplicity: StructuralMultiplicity::Affine,
        access: StructuralAccess::Owned,
        qualifications: Vec::new().into(),
        additional_input_qualifications: Vec::new().into(),
        projected_qualifications: Vec::new().into(),
    };

    // Helper machine (id=2): takes Owned Affine Pair and scalar delta, returns Pair(left+delta, right).
    let helper_id = MachineId::new(2).unwrap();
    let helper_entry = BlockId::new(1).unwrap();
    let helper_param_place = PlaceId::new(1).unwrap();
    let helper_out_place = PlaceId::new(2).unwrap();
    let helper_delta = val_decl(1);
    let helper_left = val_decl(2);
    let helper_right = val_decl(3);
    let helper_sum = val_decl(4);
    let mut helper = module.machines[0].clone();
    helper.id = helper_id;
    helper.contract.parameters = vec![helper_delta];
    helper.contract.structural_parameters = vec![make_affine_param(helper_param_place)];
    helper.structural_places = vec![
        terminal_psi::StructuralPlaceDeclaration {
            id: helper_param_place,
            kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
        },
        terminal_psi::StructuralPlaceDeclaration {
            id: helper_out_place,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: OperationId::new(4).unwrap(),
                structural_type: record_type_id,
            },
        },
    ]
    .into();
    helper.entry = helper_entry;
    helper.blocks = vec![Block {
        id: helper_entry,
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(helper_left),
                OperationKind::PrimitiveScalarRead {
                    source: helper_param_place,
                    path: vec![StructuralPathSegment::Field(left_identity)],
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(helper_right),
                OperationKind::PrimitiveScalarRead {
                    source: helper_param_place,
                    path: vec![StructuralPathSegment::Field(right_identity)],
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Scalar(helper_sum),
                OperationKind::WrappingIntegerAdd {
                    left: helper_left.id,
                    right: helper_delta.id,
                },
            ),
            Operation::unsuspended(
                OperationId::new(4).unwrap(),
                make_struct_result(helper_out_place),
                OperationKind::EstablishRecord {
                    fields: vec![
                        terminal_psi::RecordFieldInitializer {
                            field: left_field,
                            value: terminal_psi::RecordFieldValue::Scalar {
                                value: helper_sum.id,
                                range_obligation: None,
                            },
                        },
                        terminal_psi::RecordFieldInitializer {
                            field: right_field,
                            value: terminal_psi::RecordFieldValue::Scalar {
                                value: helper_right.id,
                                range_obligation: None,
                            },
                        },
                    ],
                },
            ),
        ]
        .into(),
        terminator: Terminator::ReturnStructural {
            edge: EdgeId::new(1).unwrap(),
            source: helper_out_place,
            returned_claims: Vec::new(),
            cleanup_actions: vec![terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
                helper_param_place,
            )]
            .into(),
        },
        assembly_exit: None,
    }]
    .into();
    helper.contract.result =
        TerminalMachineResult::Structural(terminal_psi::StructuralResultDeclaration {
            place: PlaceId::new(99).unwrap(),
            structural_type: record_type_id,
            multiplicity: StructuralMultiplicity::Affine,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            reference_sources: Vec::new().into(),
        });
    module.machines.push(helper);

    // Entry machine (id=1): EstablishStructuralLocal -> EstablishRecord -> StoreStructuralField ->
    // CallStructuralWithScalarArguments(bump_pair) -> Jump(Owned Affine block arg) -> Read & Return.
    let main_b0 = BlockId::new(1).unwrap();
    let main_b1 = BlockId::new(2).unwrap();
    let p_local = PlaceId::new(1).unwrap();
    let p_init = PlaceId::new(2).unwrap();
    let p_called = PlaceId::new(3).unwrap();
    let p_block_argument = PlaceId::new(4).unwrap();
    let v_a = val_decl(1);
    let v_b = val_decl(2);
    let v_delta = val_decl(3);
    let v_out_l = val_decl(4);
    let v_out_r = val_decl(5);
    let v_total = val_decl(6);

    let main = &mut module.machines[0];
    main.contract.result = TerminalMachineResult::Scalar(v_total);
    main.structural_places = vec![
        terminal_psi::StructuralPlaceDeclaration {
            id: p_local,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: OperationId::new(4).unwrap(),
                structural_type: record_type_id,
            },
        },
        terminal_psi::StructuralPlaceDeclaration {
            id: p_init,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: OperationId::new(5).unwrap(),
                structural_type: record_type_id,
            },
        },
        terminal_psi::StructuralPlaceDeclaration {
            id: p_called,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: OperationId::new(7).unwrap(),
                structural_type: record_type_id,
            },
        },
        terminal_psi::StructuralPlaceDeclaration {
            id: p_block_argument,
            kind: semantic_vocabulary::StructuralPlaceKind::BlockParameter {
                block: main_b1,
                position: 0,
            },
        },
    ]
    .into();
    main.blocks = vec![
        Block {
            id: main_b0,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(v_a),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(10),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(v_b),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(20),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(3).unwrap(),
                    OperationResult::Scalar(v_delta),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(7),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(4).unwrap(),
                    make_struct_result(p_local),
                    OperationKind::EstablishStructuralLocal {},
                ),
                Operation::unsuspended(
                    OperationId::new(5).unwrap(),
                    make_struct_result(p_init),
                    OperationKind::EstablishRecord {
                        fields: vec![
                            terminal_psi::RecordFieldInitializer {
                                field: left_field,
                                value: terminal_psi::RecordFieldValue::Scalar {
                                    value: v_a.id,
                                    range_obligation: None,
                                },
                            },
                            terminal_psi::RecordFieldInitializer {
                                field: right_field,
                                value: terminal_psi::RecordFieldValue::Scalar {
                                    value: v_b.id,
                                    range_obligation: None,
                                },
                            },
                        ],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(6).unwrap(),
                    OperationResult::Unit,
                    OperationKind::StoreStructuralField {
                        disposition,
                        destination: p_local,
                        path: Vec::new(),
                        field: None,
                        value: terminal_psi::StructuralArgument {
                            place: p_init,
                            path: Vec::new().into(),
                            access: StructuralAccess::Owned,
                        },
                        streaming: false,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(7).unwrap(),
                    make_struct_result(p_called),
                    OperationKind::CallStructuralWithScalarArguments {
                        callee: helper_id,
                        arguments: vec![v_delta.id].into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        structural_arguments: vec![terminal_psi::StructuralArgument {
                            place: p_local,
                            path: Vec::new().into(),
                            access: StructuralAccess::Owned,
                        }]
                        .into(),
                        claim_transfers: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                        crash_continuations: Vec::new().into(),
                        selected_evidence: Vec::new().into(),
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Jump {
                edge: EdgeId::new(1).unwrap(),
                target: main_b1,
                arguments: Vec::new().into(),
                erased_arguments: Vec::new().into(),
                erased_proof_arguments: Vec::new().into(),
                structural_arguments: vec![terminal_psi::StructuralArgument {
                    place: p_called,
                    path: Vec::new().into(),
                    access: StructuralAccess::Owned,
                }]
                .into(),
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        },
        Block {
            id: main_b1,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: vec![make_affine_param(p_block_argument)].into(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(8).unwrap(),
                    OperationResult::Scalar(v_out_l),
                    OperationKind::PrimitiveScalarRead {
                        source: p_block_argument,
                        path: vec![StructuralPathSegment::Field(left_identity)],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(9).unwrap(),
                    OperationResult::Scalar(v_out_r),
                    OperationKind::PrimitiveScalarRead {
                        source: p_block_argument,
                        path: vec![StructuralPathSegment::Field(right_identity)],
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(10).unwrap(),
                    OperationResult::Scalar(v_total),
                    OperationKind::WrappingIntegerAdd {
                        left: v_out_l.id,
                        right: v_out_r.id,
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Return {
                edge: EdgeId::new(2).unwrap(),
                value: v_total.id,
                cleanup_actions: vec![terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
                    p_block_argument,
                )]
                .into(),
            },
            assembly_exit: None,
        },
    ]
    .into();

    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    ));
    let compiled = CompiledProgram::compile(&program);
    let main_compiled = compiled.machine(&program, 0).unwrap();
    let main_ops = main_compiled.blocks[0].ops.slice(&main_compiled.pools.ops);
    assert!(matches!(
        main_ops[3],
        CompiledOp::FastEstablishStructuralLocal {
            is_affine: true,
            ..
        }
    ));
    assert!(matches!(
        main_ops[4],
        CompiledOp::FastEstablishScalarRecord {
            is_affine: true,
            ..
        }
    ));
    if disposition == terminal_psi::StructuralStoreDisposition::Vacant {
        assert!(matches!(
            main_ops[5],
            CompiledOp::FastMovePlainValue {
                target: PlainMoveTarget::VacantLocal(place), ..
            } if place == p_local
        ));
        // Exercise compiled dispatch directly: resume alone could pass by
        // taking the generic store on every iteration.
        let mut probe = TerminalExecution::start_with_program(
            Arc::clone(&program),
            &[],
            Default::default(),
            None,
            None,
        )
        .unwrap();
        let body = program.machine_body_by_slot(0).unwrap();
        for (op_index, op) in main_ops[..5].iter().enumerate() {
            let mut plain_env_clean = false;
            let mut verified_place = None;
            if !probe
                .execute_hot_compiled_op(
                    op,
                    crate::embedding::program::body_view::LazyOperation::new(body, 0, op_index),
                    &mut plain_env_clean,
                    &mut verified_place,
                )
                .unwrap()
            {
                assert!(matches!(
                    probe
                        .try_execute_cold_compiled_op(op, &main_compiled.pools, &program)
                        .unwrap(),
                    Some(OperationFlow::Advance)
                ));
            }
        }
        probe.settle_storage_transfers();
        let initial = probe.structural_values.get(&p_init).unwrap().clone();
        let local = probe
            .structural_values
            .get(&p_local)
            .unwrap()
            .opaque_identity;
        let alias = PlaceId::new(100).unwrap();
        probe
            .structural_values
            .insert(alias, initial.clone())
            .unwrap();
        assert!(
            probe
                .try_execute_cold_compiled_op(&main_ops[5], &main_compiled.pools, &program)
                .unwrap()
                .is_none()
        );
        assert_eq!(
            probe
                .structural_values
                .get(&p_local)
                .unwrap()
                .opaque_identity,
            local
        );
        probe.structural_values.remove(&alias);
        assert!(matches!(
            probe
                .try_execute_cold_compiled_op(&main_ops[5], &main_compiled.pools, &program)
                .unwrap(),
            Some(OperationFlow::Advance)
        ));
        assert!(!probe.structural_values.contains_key(&p_init));
        assert_eq!(
            probe
                .structural_values
                .get(&p_local)
                .unwrap()
                .opaque_identity,
            initial.opaque_identity
        );
        let frontier = probe.live_affine_frontier.as_slice();
        assert_eq!(frontier.len(), 1);
        assert_eq!(frontier[0].place, p_local);
        assert!(frontier[0].path.is_empty());
    } else {
        assert!(matches!(
            main_ops[5],
            CompiledOp::FastStoreScalarRecord {
                source_is_affine: true,
                ..
            }
        ));
    }
    assert!(matches!(
        main_ops[6],
        CompiledOp::FastBorrowedCall {
            dst: FastCallDestination::Structural(_),
            ..
        }
    ));
    assert!(matches!(
        main_compiled.blocks[0].terminator,
        CompiledTerminator::FastJump(_)
    ));
    assert!(matches!(
        main_compiled.blocks[1].terminator,
        CompiledTerminator::FastReturnScalar { .. }
    ));
    let helper_compiled = compiled.machine(&program, 1).unwrap();
    assert!(matches!(
        helper_compiled.blocks[0].terminator,
        CompiledTerminator::FastReturnStructural { .. }
    ));

    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();
    let mut meter = WorkMeter::with_budget(10_000);
    let mut handler = RejectingHandler;
    let status = execution.resume(&mut meter, &mut handler).unwrap();
    assert_eq!(
        status,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(37),
            }
        ))
    );
}

#[test]
fn fast_establish_scalar_case_and_store_plain_inline_into_nested_record_and_array() {
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, ScalarCaseField, StructuralArgument,
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralOperationResult, StructuralPathSegment,
        StructuralPlaceDeclaration, StructuralRecordStorage, StructuralStoreDisposition,
        StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    let mut table = TerminalIdentityTableBuilder::for_invocation();
    let sum_name = table.intern("Choice");
    let array_name = table.intern("ChoiceArray");
    let rec_name = table.intern("Holder");
    let val_field_ident = table.intern("val");
    let items_field_ident = table.intern("items");
    let tag_field_ident = table.intern("tag");
    let case_empty_ident = table.intern("Empty");
    let case_full_ident = table.intern("Full");

    let sum_type = StructuralTypeId::new(1).unwrap();
    let array_type = StructuralTypeId::new(2).unwrap();
    let holder_type = StructuralTypeId::new(3).unwrap();
    let case_empty = StructuralCaseId::new(1).unwrap();
    let case_full = StructuralCaseId::new(2).unwrap();
    let payload_field_id = StructuralFieldId::new(1).unwrap();
    let items_field_id = StructuralFieldId::new(1).unwrap();
    let tag_field_id = StructuralFieldId::new(2).unwrap();

    let mut module = (**empty_program().catalogs).clone();
    module.identities = table.build();
    module.types.structural_types = vec![
        StructuralTypeDeclaration {
            declaration_identity: sum_name,
            quotient_carrier: None,
            id: sum_type,
            identity: sum_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Sum {
                cases: vec![
                    StructuralCaseDeclaration {
                        id: case_empty,
                        identity: case_empty_ident,
                        declaration_identity: case_empty_ident,
                        fields: Vec::new(),
                    },
                    StructuralCaseDeclaration {
                        id: case_full,
                        identity: case_full_ident,
                        declaration_identity: case_full_ident,
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: val_field_ident,
                            inline_carrier: None,
                            id: payload_field_id,
                            identity: val_field_ident,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Scalar(ScalarType::Integer(u64_ty())),
                            storage: None,
                        }],
                    },
                ],
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: array_name,
            quotient_carrier: None,
            id: array_type,
            identity: array_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: sum_type,
                length: ArrayExtent::Literal(2),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
        StructuralTypeDeclaration {
            declaration_identity: rec_name,
            quotient_carrier: None,
            id: holder_type,
            identity: rec_name,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![
                    StructuralFieldDeclaration {
                        declaration_identity: items_field_ident,
                        inline_carrier: None,
                        id: items_field_id,
                        identity: items_field_ident,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Structural(array_type),
                        storage: None,
                    },
                    StructuralFieldDeclaration {
                        declaration_identity: tag_field_ident,
                        inline_carrier: None,
                        id: tag_field_id,
                        identity: tag_field_ident,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(ScalarType::Integer(u64_ty())),
                        storage: None,
                    },
                ],
                storage: StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        },
    ];

    let val_decl = |id: u64| ValueDeclaration {
        id: ValueId::new(id).unwrap(),
        scalar_type: ScalarType::Integer(u64_ty()),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let v_val = val_decl(1);
    let v_tag = val_decl(2);
    let v_out = val_decl(3);
    let p_holder = PlaceId::new(1).unwrap();
    let p_choice = PlaceId::new(2).unwrap();

    let main = &mut module.machines[0];
    main.result = TerminalMachineResult::Scalar(v_out);
    main.structural_places = vec![
        StructuralPlaceDeclaration {
            id: p_holder,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: OperationId::new(1).unwrap(),
                structural_type: holder_type,
            },
        },
        StructuralPlaceDeclaration {
            id: p_choice,
            kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
                producer: OperationId::new(3).unwrap(),
                structural_type: sum_type,
            },
        },
    ]
    .into();
    main.blocks[0].operations = vec![
        Operation::unsuspended(
            OperationId::new(1).unwrap(),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: p_holder,
                structural_type: holder_type,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::EstablishZeroedStructural {},
        ),
        Operation::unsuspended(
            OperationId::new(2).unwrap(),
            OperationResult::Scalar(v_val),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(99),
            },
        ),
        Operation::unsuspended(
            OperationId::new(3).unwrap(),
            OperationResult::Structural(terminal_psi::SlabItem::new(StructuralOperationResult {
                place: p_choice,
                structural_type: sum_type,
                multiplicity: StructuralMultiplicity::Affine,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
                qualification_establishments: Vec::new().into(),
                claims: Vec::new().into(),
            })),
            OperationKind::EstablishScalarCase {
                result_case: case_full,
                fields: vec![ScalarCaseField {
                    field: payload_field_id,
                    value: v_val.id,
                    range_obligation: None,
                }],
            },
        ),
        Operation::unsuspended(
            OperationId::new(4).unwrap(),
            OperationResult::Unit,
            OperationKind::StoreStructuralField {
                destination: p_holder,
                path: vec![
                    StructuralPathSegment::Field(items_field_ident),
                    StructuralPathSegment::FixedIndex(1),
                ],
                field: None,
                value: StructuralArgument {
                    place: p_choice,
                    path: Vec::new().into(),
                    access: StructuralAccess::Owned,
                },
                disposition: StructuralStoreDisposition::ReplaceDiscardable,
                streaming: false,
            },
        ),
        Operation::unsuspended(
            OperationId::new(5).unwrap(),
            OperationResult::Scalar(v_tag),
            OperationKind::IntegerConstant {
                value: IntegerValue::Unsigned(7),
            },
        ),
        Operation::unsuspended(
            OperationId::new(6).unwrap(),
            OperationResult::Unit,
            OperationKind::StructuralScalarFieldStore {
                destination: p_holder,
                path: Vec::new(),
                field: tag_field_id,
                value: v_tag.id,
                range_obligation: None,
            },
        ),
        Operation::unsuspended(
            OperationId::new(7).unwrap(),
            OperationResult::Scalar(v_out),
            OperationKind::PrimitiveScalarRead {
                source: p_holder,
                path: vec![
                    StructuralPathSegment::Field(items_field_ident),
                    StructuralPathSegment::FixedIndex(1),
                    StructuralPathSegment::Case(case_full),
                    StructuralPathSegment::Field(val_field_ident),
                ],
            },
        ),
    ]
    .into();
    main.blocks[0].terminator = Terminator::Return {
        edge: EdgeId::new(1).unwrap(),
        value: v_out.id,
        cleanup_actions: vec![terminal_psi::TerminalAffineCleanupAction::DiscardRoot(
            p_holder,
        )]
        .into(),
    };

    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    ));
    let compiled = CompiledProgram::compile(&program);
    let main_compiled = compiled.machine(&program, 0).unwrap();
    let main_ops = main_compiled.blocks[0].ops.slice(&main_compiled.pools.ops);
    assert!(matches!(
        main_ops[2],
        CompiledOp::FastEstablishScalarCase {
            is_affine: true,
            ..
        }
    ));
    assert!(matches!(
        main_ops[3],
        CompiledOp::FastStorePlainInline {
            source_is_affine: true,
            ..
        }
    ));
    assert!(matches!(
        main_ops[5],
        CompiledOp::FastRecordFieldStore { .. }
    ));

    let mut execution = TerminalExecution::start_with_program(
        program,
        &[],
        crate::TerminalStructuralInputs::default(),
        None,
        None,
    )
    .unwrap();
    let mut meter = WorkMeter::with_budget(10_000);
    let mut handler = RejectingHandler;
    let status = execution.resume(&mut meter, &mut handler).unwrap();
    assert_eq!(
        status,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                scalar_type: u64_ty(),
                value: IntegerValue::Unsigned(99),
            }
        ))
    );
}

#[test]
fn wide_scalar_frames_preserve_caller_values_across_denied_returns() {
    let mut module = (**empty_program().catalogs).clone();
    let mut callee = module.machines[0].clone();
    callee.id = MachineId::new(2).unwrap();
    callee.contract.parameters = (1..=16).map(val_decl).collect();
    callee.contract.result = TerminalMachineResult::Scalar(val_decl(16));
    let terminator = Terminator::Return {
        edge: EdgeId::new(2).unwrap(),
        value: val_decl(16).id,
        cleanup_actions: Vec::new().into(),
    };
    callee.blocks[0].terminator = terminator.clone();
    module.machines.push(callee);
    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    ));
    let mut execution =
        TerminalExecution::start_with_program(program.clone(), &[], Default::default(), None, None)
            .unwrap();
    let compiled = CompiledProgram::compile(&program);
    let callee = compiled.machine(&program, 1).unwrap();
    let arguments: Vec<_> = (0..16).rev().collect();
    let integer = |value| TerminalScalarValue::Integer {
        scalar_type: u64_ty(),
        value: IntegerValue::Unsigned(value),
    };
    let destination = val_decl(17).id;
    for seed in [10, 100] {
        for slot in 0..16 {
            execution
                .values
                .set_dense(slot, integer(seed + slot as u128))
                .unwrap();
        }
        execution
            .enter_scalar_frame(callee, &arguments, Some((16, destination)))
            .unwrap()
            .unwrap();
        for slot in 0..16 {
            assert_eq!(
                execution.values.get_dense(slot),
                Some(&integer(seed + 15 - slot as u128))
            );
        }
        let mut exhausted = WorkMeter::with_budget(0);
        let Terminator::Return {
            edge: return_edge, ..
        } = terminator
        else {
            panic!("expected Return terminator");
        };
        let returned = Some((15, ScalarType::Integer(u64_ty())));
        let denied = execution
            .try_execute_fast_return(return_edge, 1, returned, false, &[], &[], &mut exhausted)
            .unwrap();
        assert!(matches!(
            denied,
            Some(crate::engine::execution::TerminatorFlow::Yield(_))
        ));
        assert_eq!(execution.values.get_dense(15), Some(&integer(seed)));
        let mut meter = WorkMeter::with_budget(1000);
        execution
            .try_execute_fast_return(return_edge, 1, returned, false, &[], &[], &mut meter)
            .unwrap()
            .unwrap();
        assert_eq!(execution.values.get(&destination), Some(&integer(seed)));
        assert_eq!(execution.values.get_dense(15), Some(&integer(seed + 15)));
        assert_eq!(execution.free_scalar_slabs.len(), 1);
    }
}

// Measure only frame entry, unit return and notification draining. No module
// decoding, host effects or storage-account setup in the measured interval.
#[cfg(target_os = "linux")]
#[test]
fn wide_round_trip() {
    let mut module = (**empty_program().catalogs).clone();
    let mut callee = module.machines[0].clone();
    callee.id = MachineId::new(2).unwrap();
    let scalar_type = u64_ty();
    callee.contract.parameters = (1..=16).map(val_decl).collect();
    let terminator = callee.blocks[0].terminator.clone();
    module.machines.push(callee);
    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(&module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(module)),
        None,
        None,
    ));
    let mut execution =
        TerminalExecution::start_with_program(program.clone(), &[], Default::default(), None, None)
            .unwrap();
    let mut meter = WorkMeter::with_budget(u64::MAX);
    execution
        .values
        .set_dense(
            0,
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(11),
            },
        )
        .unwrap();
    let compiled = CompiledProgram::compile(&program);
    let callee = compiled.machine(&program, 1).unwrap();
    let rounds = std::env::var("PSI_ROUNDS").map_or(16, |text| text.parse::<u64>().unwrap());
    assert!(rounds > 0);
    for count in [1000, rounds, rounds, rounds, rounds, rounds] {
        let stats = || {
            let row = std::fs::read_to_string("/proc/thread-self/stat").unwrap();
            let (_, counters) = row.rsplit_once(')').unwrap();
            let number = |index| {
                counters
                    .split_whitespace()
                    .nth(index)
                    .unwrap()
                    .parse::<u64>()
                    .unwrap()
            };
            // Linux proc_pid_stat fields 10, 14 and 15 after pid and comm.
            (number(7), number(11), number(12))
        };
        let before = stats();
        let start = std::time::Instant::now();
        for _ in 0..count {
            execution.next_operation = 0;
            execution
                .enter_scalar_frame(callee, std::hint::black_box(&[0; 16]), None)
                .unwrap()
                .unwrap();
            let Terminator::ReturnUnit {
                edge: return_edge, ..
            } = terminator
            else {
                panic!("expected ReturnUnit terminator");
            };
            execution
                .try_execute_fast_return(return_edge, 1, None, false, &[], &[], &mut meter)
                .unwrap()
                .unwrap();
            // Consume the frame notifications normally drained by storage transfer.
            while execution.call_stack.take_changed_slot().is_some() {}
        }
        let elapsed = start.elapsed();
        assert!(execution.call_stack.is_empty());
        assert_eq!(execution.free_scalar_slabs.len(), 1);
        assert!(execution.scratch.scalars.is_empty());
        let after = stats();
        eprintln!(
            "{} iterations {} ns/round trip minflt {} user {} sys {}",
            count,
            elapsed.as_nanos() / u128::from(count),
            after.0 - before.0,
            after.1 - before.1,
            after.2 - before.2
        );
    }
}

fn run_module_with_quantum(
    module: &terminal_psi::TerminalModule,
    quantum: u64,
) -> (
    Result<TerminalExecutionResult, TerminalInterpretError>,
    terminal_work::WorkUsage,
) {
    let program = Arc::new(AdmittedTerminalProgram::new(
        terminal_codec::TerminalExecutionIdentity::portable(
            terminal_codec::terminal_psi_identity(module).unwrap(),
        ),
        Arc::new(crate::embedding::program::ProgramStorage::Fixture(
            module.clone(),
        )),
        None,
        None,
    ));
    let mut execution =
        TerminalExecution::start_with_program(program, &[], Default::default(), None, None)
            .unwrap();
    let mut meter = WorkMeter::with_budget(quantum);
    let mut handler = RejectingHandler;
    loop {
        match execution.resume(&mut meter, &mut handler) {
            Ok(TerminalExecutionStatus::Complete(result)) => {
                return (Ok(result), meter.into_usage());
            }
            Ok(TerminalExecutionStatus::SponsorExhausted(_)) => {
                meter.replenish(quantum).unwrap();
            }
            Ok(other) => panic!("unexpected non-complete status: {other:?}"),
            Err(error) => return (Err(error), meter.into_usage()),
        }
    }
}

#[test]
fn straight_line_deferred_loop_matches_single_step_work_usage_and_trap() {
    let build_loop_module = |initial: u64, limit: u64, step: u64| {
        let mut module = (**empty_program().catalogs).clone();
        let entry = BlockId::new(1).unwrap();
        let loop_head = BlockId::new(2).unwrap();
        let loop_body = BlockId::new(3).unwrap();
        let done_block = BlockId::new(4).unwrap();
        let init_val = val_decl(1);
        let cur_val = val_decl(2);
        let lim_val = val_decl(3);
        let cond_val = ValueDeclaration {
            id: ValueId::new(4).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            qualifications: Default::default(),
            secrecy: Default::default(),
        };
        let step_val = val_decl(5);
        let next_val = val_decl(6);
        let done_val = val_decl(7);
        let overflow_obligation = ObligationId::new(9).unwrap();

        let machine = &mut module.machines[0];
        machine.contract.result = TerminalMachineResult::Scalar(done_val);
        machine.entry = entry;
        machine.blocks = vec![
            Block {
                id: entry,
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(init_val),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(u128::from(initial)),
                    },
                )]
                .into(),
                terminator: Terminator::Jump {
                    edge: EdgeId::new(1).unwrap(),
                    target: loop_head,
                    arguments: vec![init_val.id].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                },
                assembly_exit: None,
            },
            Block {
                id: loop_head,
                parameters: vec![cur_val].into(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(2).unwrap(),
                        OperationResult::Scalar(lim_val),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(u128::from(limit)),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(3).unwrap(),
                        OperationResult::Scalar(cond_val),
                        OperationKind::IntegerLessThan {
                            left: cur_val.id,
                            right: lim_val.id,
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Conditional {
                    condition: cond_val.id,
                    when_true: terminal_psi::SuccessorEdge {
                        edge: EdgeId::new(2).unwrap(),
                        target: loop_body,
                        arguments: Vec::new().into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        structural_arguments: Vec::new().into(),
                        cleanup_actions: Vec::new().into(),
                    }
                    .into(),
                    when_false: terminal_psi::SuccessorEdge {
                        edge: EdgeId::new(3).unwrap(),
                        target: done_block,
                        arguments: vec![cur_val.id].into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        structural_arguments: Vec::new().into(),
                        cleanup_actions: Vec::new().into(),
                    }
                    .into(),
                },
                assembly_exit: None,
            },
            Block {
                id: loop_body,
                parameters: Default::default(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: vec![
                    Operation::unsuspended(
                        OperationId::new(4).unwrap(),
                        OperationResult::Scalar(step_val),
                        OperationKind::IntegerConstant {
                            value: IntegerValue::Unsigned(u128::from(step)),
                        },
                    ),
                    Operation::unsuspended(
                        OperationId::new(5).unwrap(),
                        OperationResult::Scalar(next_val),
                        OperationKind::ExactIntegerAdd {
                            left: cur_val.id,
                            right: step_val.id,
                            obligation: overflow_obligation,
                        },
                    ),
                ]
                .into(),
                terminator: Terminator::Jump {
                    edge: EdgeId::new(4).unwrap(),
                    target: loop_head,
                    arguments: vec![next_val.id].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                },
                assembly_exit: None,
            },
            Block {
                id: done_block,
                parameters: vec![done_val].into(),
                erased_scalar_formals: Vec::new().into(),
                erased_proof_formals: Vec::new().into(),
                structural_parameters: Default::default(),
                operations: Vec::new().into(),
                terminator: Terminator::Return {
                    edge: EdgeId::new(5).unwrap(),
                    value: done_val.id,
                    cleanup_actions: Vec::new().into(),
                },
                assembly_exit: None,
            },
        ]
        .into();
        (module, overflow_obligation)
    };

    // Positive twin: deferred loop execution matches 1-unit-per-quantum execution bit-for-bit.
    let (ok_module, _) = build_loop_module(0, 25, 1);
    let (fast_res, fast_usage) = run_module_with_quantum(&ok_module, 100_000);
    let (step_res, step_usage) = run_module_with_quantum(&ok_module, 1);
    assert_eq!(
        fast_res.unwrap(),
        TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(25),
        })
    );
    assert_eq!(
        step_res.unwrap(),
        TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: u64_ty(),
            value: IntegerValue::Unsigned(25),
        })
    );
    assert_eq!(fast_usage, step_usage);
    assert_eq!(
        fast_usage.attribution().iter().collect::<Vec<_>>(),
        step_usage.attribution().iter().collect::<Vec<_>>()
    );

    // Negative twin: mid-block ExactIntegerAdd overflow charges exact prefix [0..=pc].
    let (trap_module, obligation) = build_loop_module(u64::MAX - 1, u64::MAX, 5);
    let (fast_trap, fast_trap_usage) = run_module_with_quantum(&trap_module, 100_000);
    let (step_trap, step_trap_usage) = run_module_with_quantum(&trap_module, 1);
    assert!(
        matches!(
            &fast_trap,
            Err(TerminalInterpretError::ExecutionSite {
                block,
                operation: Some(op_id),
                cause,
                ..
            }) if *block == BlockId::new(3).unwrap()
                && *op_id == OperationId::new(5).unwrap()
                && matches!(
                    cause.as_ref(),
                    TerminalInterpretError::ScalarObligationViolated { obligation: ob } if *ob == obligation
                )
        ),
        "unexpected fast_trap: {fast_trap:?}"
    );
    assert!(
        matches!(
            &step_trap,
            Err(TerminalInterpretError::ExecutionSite {
                block,
                operation: Some(op_id),
                cause,
                ..
            }) if *block == BlockId::new(3).unwrap()
                && *op_id == OperationId::new(5).unwrap()
                && matches!(
                    cause.as_ref(),
                    TerminalInterpretError::ScalarObligationViolated { obligation: ob } if *ob == obligation
                )
        ),
        "unexpected step_trap: {step_trap:?}"
    );
    assert_eq!(fast_trap_usage, step_trap_usage);
    assert_eq!(
        fast_trap_usage.attribution().iter().collect::<Vec<_>>(),
        step_trap_usage.attribution().iter().collect::<Vec<_>>()
    );
}

#[test]
fn tail_borrowed_call_preserves_lifo_return_metering_and_budget_resume() {
    let mut module = (**empty_program().catalogs).clone();
    let box_type_id = StructuralTypeId::new(1).unwrap();
    let count_identity = terminal_psi::TerminalIdentityIndex(1);
    let count_field = StructuralFieldId::new(1).unwrap();
    module
        .types
        .structural_types
        .push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: box_type_id,
            identity: Default::default(),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![terminal_psi::StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: count_field,
                    identity: count_identity,
                    relevance: terminal_psi::BindingRelevance::Relevant,
                    field_type: terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(
                        u64_ty(),
                    )),
                    storage: None,
                }],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });

    // Tail-recursive machine (id=2): mutates borrowed record `box.count += 1` `n` times via tail self-call.
    let step_id = MachineId::new(2).unwrap();
    let step_entry = BlockId::new(1).unwrap();
    let step_recurse = BlockId::new(2).unwrap();
    let step_done = BlockId::new(3).unwrap();
    let step_box_place = PlaceId::new(1).unwrap();
    let step_n = val_decl(1);
    let step_zero = val_decl(2);
    let step_is_zero = ValueDeclaration {
        id: ValueId::new(3).unwrap(),
        scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        qualifications: Default::default(),
        secrecy: Default::default(),
    };
    let step_cur = val_decl(4);
    let step_one = val_decl(5);
    let step_next_count = val_decl(6);
    let step_next_n = val_decl(7);

    let mut step_machine = module.machines[0].clone();
    step_machine.id = step_id;
    step_machine.contract.parameters = vec![step_n];
    step_machine.contract.structural_parameters =
        vec![terminal_psi::StructuralParameterDeclaration {
            position: 0,
            place: step_box_place,
            structural_type: box_type_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::MutableBorrow,
            qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
        }];
    step_machine.contract.result = TerminalMachineResult::Unit;
    step_machine.structural_places = vec![terminal_psi::StructuralPlaceDeclaration {
        id: step_box_place,
        kind: semantic_vocabulary::StructuralPlaceKind::Parameter { position: 0 },
    }]
    .into();
    step_machine.entry = step_entry;
    step_machine.blocks = vec![
        Block {
            id: step_entry,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(10).unwrap(),
                    OperationResult::Scalar(step_zero),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(0),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(11).unwrap(),
                    OperationResult::Scalar(step_is_zero),
                    OperationKind::IntegerEqual {
                        left: step_n.id,
                        right: step_zero.id,
                    },
                ),
            ]
            .into(),
            terminator: Terminator::Conditional {
                condition: step_is_zero.id,
                when_true: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(10).unwrap(),
                    target: step_done,
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
                when_false: terminal_psi::SuccessorEdge {
                    edge: EdgeId::new(11).unwrap(),
                    target: step_recurse,
                    arguments: Vec::new().into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: Vec::new().into(),
                    cleanup_actions: Vec::new().into(),
                }
                .into(),
            },
            assembly_exit: None,
        },
        Block {
            id: step_recurse,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: vec![
                Operation::unsuspended(
                    OperationId::new(12).unwrap(),
                    OperationResult::Scalar(step_cur),
                    OperationKind::ScalarStructuralField {
                        source: step_box_place,
                        path: Vec::new(),
                        field: count_field,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(13).unwrap(),
                    OperationResult::Scalar(step_one),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Unsigned(1),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(14).unwrap(),
                    OperationResult::Scalar(step_next_count),
                    OperationKind::WrappingIntegerAdd {
                        left: step_cur.id,
                        right: step_one.id,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(15).unwrap(),
                    OperationResult::Unit,
                    OperationKind::StructuralScalarFieldStore {
                        destination: step_box_place,
                        path: Vec::new(),
                        field: count_field,
                        value: step_next_count.id,
                        range_obligation: None,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(16).unwrap(),
                    OperationResult::Scalar(step_next_n),
                    OperationKind::WrappingIntegerSubtract {
                        left: step_n.id,
                        right: step_one.id,
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(17).unwrap(),
                    OperationResult::Unit,
                    OperationKind::CallUnit {
                        callee: step_id,
                        arguments: vec![step_next_n.id].into(),
                        erased_arguments: Vec::new().into(),
                        erased_proof_arguments: Vec::new().into(),
                        structural_arguments: vec![terminal_psi::StructuralArgument {
                            place: step_box_place,
                            path: Vec::new().into(),
                            access: StructuralAccess::MutableBorrow,
                        }]
                        .into(),
                        claim_transfers: Vec::new().into(),
                        requirement_obligations: Vec::new().into(),
                        crash_continuations: Vec::new().into(),
                    },
                ),
            ]
            .into(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(12).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        },
        Block {
            id: step_done,
            parameters: Default::default(),
            erased_scalar_formals: Vec::new().into(),
            erased_proof_formals: Vec::new().into(),
            structural_parameters: Default::default(),
            operations: Vec::new().into(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(13).unwrap(),
                cleanup_actions: Vec::new().into(),
            },
            assembly_exit: None,
        },
    ]
    .into();
    module.machines.push(step_machine);

    // Caller (id=1): creates record `{ count: 0 }`, calls `step(box, 12)`, returns `box.count`.
    let root_box_place = PlaceId::new(1).unwrap();
    let root_zero = val_decl(1);
    let root_iters = val_decl(2);
    let root_out = val_decl(3);
    let root = &mut module.machines[0];
    root.contract.result = TerminalMachineResult::Scalar(root_out);
    root.structural_places = vec![terminal_psi::StructuralPlaceDeclaration {
        id: root_box_place,
        kind: semantic_vocabulary::StructuralPlaceKind::OperationResult {
            producer: OperationId::new(3).unwrap(),
            structural_type: box_type_id,
        },
    }]
    .into();
    root.blocks = vec![Block {
        id: BlockId::new(1).unwrap(),
        parameters: Default::default(),
        erased_scalar_formals: Vec::new().into(),
        erased_proof_formals: Vec::new().into(),
        structural_parameters: Default::default(),
        operations: vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Scalar(root_zero),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(0),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(root_iters),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(12),
                },
            ),
            Operation::unsuspended(
                OperationId::new(3).unwrap(),
                OperationResult::Structural(terminal_psi::SlabItem::new(
                    terminal_psi::StructuralOperationResult {
                        place: root_box_place,
                        structural_type: box_type_id,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new().into(),
                        additional_input_qualifications: Vec::new().into(),
                        projected_qualifications: Vec::new().into(),
                        qualification_establishments: Vec::new().into(),
                        claims: Vec::new().into(),
                    },
                )),
                OperationKind::EstablishRecord {
                    fields: vec![terminal_psi::RecordFieldInitializer {
                        field: count_field,
                        value: terminal_psi::RecordFieldValue::Scalar {
                            value: root_zero.id,
                            range_obligation: None,
                        },
                    }],
                },
            ),
            Operation::unsuspended(
                OperationId::new(4).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: step_id,
                    arguments: vec![root_iters.id].into(),
                    erased_arguments: Vec::new().into(),
                    erased_proof_arguments: Vec::new().into(),
                    structural_arguments: vec![terminal_psi::StructuralArgument {
                        place: root_box_place,
                        path: Vec::new().into(),
                        access: StructuralAccess::MutableBorrow,
                    }]
                    .into(),
                    claim_transfers: Vec::new().into(),
                    requirement_obligations: Vec::new().into(),
                    crash_continuations: Vec::new().into(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(5).unwrap(),
                OperationResult::Scalar(root_out),
                OperationKind::ScalarStructuralField {
                    source: root_box_place,
                    path: Vec::new(),
                    field: count_field,
                },
            ),
        ]
        .into(),
        terminator: Terminator::Return {
            edge: EdgeId::new(1).unwrap(),
            value: root_out.id,
            cleanup_actions: Vec::new().into(),
        },
        assembly_exit: None,
    }]
    .into();

    let (fast_res, fast_usage) = run_module_with_quantum(&module, 100_000);
    let (step_res, step_usage) = run_module_with_quantum(&module, 1);
    let expected = TerminalExecutionResult::Scalar(TerminalScalarValue::Integer {
        scalar_type: u64_ty(),
        value: IntegerValue::Unsigned(12),
    });
    assert_eq!(fast_res.unwrap(), expected);
    assert_eq!(step_res.unwrap(), expected);
    assert_eq!(fast_usage, step_usage);
    // All 12 deferred tail-return edges (`EdgeId(12)`) must be charged exactly once each!
    assert_eq!(
        fast_usage
            .at(terminal_work::WorkChargeSite::Edge(
                EdgeId::new(12).unwrap()
            ))
            .unwrap()
            .executions(),
        12
    );
    assert_eq!(
        fast_usage.attribution().iter().collect::<Vec<_>>(),
        step_usage.attribution().iter().collect::<Vec<_>>()
    );
}

#[test]
fn retire_dense_mask_and_integer_fast_fixed_tag_invariants() {
    let p1 = PlaceId::new(1).unwrap();
    let p65 = PlaceId::new(65).unwrap();
    let p256 = PlaceId::new(256).unwrap();
    let p257 = PlaceId::new(257).unwrap();

    let mask = compute_retire_dense_mask(&[p1, p65, p256]).expect("within 1..=256");
    assert_eq!(mask, [1u64, 1u64, 0u64, 1u64 << 63]);
    assert_eq!(compute_retire_dense_mask(&[p1, p257]), None);

    let mut rows: crate::storage::runtime_rows::DensePlaceRows<u32> =
        crate::storage::runtime_rows::DensePlaceRows::new(None);
    assert!(!rows.intersects_dense_mask(mask));
    rows.insert(PlaceId::new(2).unwrap(), 10).unwrap();
    assert!(!rows.intersects_dense_mask(mask));
    rows.insert(p65, 20).unwrap();
    assert!(rows.intersects_dense_mask(mask));
    rows.remove(&p65);
    assert!(!rows.intersects_dense_mask(mask));

    let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let i64_ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
    let u32_ty = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
    let u64_ty_val = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
    let addr_ty = IntegerType::address(64).unwrap();
    let unbounded_ty = IntegerType::unbounded(IntegerSign::Signed);
    let param_ty = IntegerType::parameterized(
        IntegerSign::Unsigned,
        semantic_vocabulary::WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(1).unwrap(),
        },
    );
    assert_eq!(i32_ty.fast_fixed_tag(), 32);
    assert_eq!(i64_ty.fast_fixed_tag(), 64);
    assert_eq!(u32_ty.fast_fixed_tag(), 0x1_0020);
    assert_eq!(u64_ty_val.fast_fixed_tag(), 0x1_0040);
    assert_ne!(i32_ty.fast_fixed_tag(), u32_ty.fast_fixed_tag());
    assert_eq!(addr_ty.fast_fixed_tag(), 0);
    assert_eq!(unbounded_ty.fast_fixed_tag(), 0);
    assert_eq!(param_ty.fast_fixed_tag(), 0);
}

#[test]
fn single_engine_hot_ops_complete_cold_scalar_paths_and_fail_closed_with_exact_metering() {
    let i32_ty = IntegerType::new(IntegerSign::Signed, 32).unwrap();
    let u64_addr = IntegerType::address(64).unwrap();
    let bool_ty = ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE);
    let obl = ObligationId::new(77).unwrap();

    // Positive + negative twin 1: hot ExactAdd in a straight-line block succeeds
    // on in-range values and fails with ScalarObligationViolated + exact prefix
    // work units on overflow (zero OpFallback shuttle).
    let build_add_program = |lhs: i128, rhs: i128| {
        let mut fixture = crate::engine::calls::frames::tests::empty_program();
        {
            let module = Arc::get_mut(&mut fixture).unwrap().fixture_module_mut();
            let v1 = ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::Integer(i32_ty),
                qualifications: Default::default(),
                secrecy: Default::default(),
            };
            let v2 = ValueDeclaration {
                id: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::Integer(i32_ty),
                qualifications: Default::default(),
                secrecy: Default::default(),
            };
            let v3 = ValueDeclaration {
                id: ValueId::new(3).unwrap(),
                scalar_type: ScalarType::Integer(i32_ty),
                qualifications: Default::default(),
                secrecy: Default::default(),
            };
            module.machines[0].result = TerminalMachineResult::Scalar(v3);
            module.machines[0].blocks[0].operations = vec![
                Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(v1),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Signed(lhs),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(2).unwrap(),
                    OperationResult::Scalar(v2),
                    OperationKind::IntegerConstant {
                        value: IntegerValue::Signed(rhs),
                    },
                ),
                Operation::unsuspended(
                    OperationId::new(3).unwrap(),
                    OperationResult::Scalar(v3),
                    OperationKind::ExactIntegerAdd {
                        left: v1.id,
                        right: v2.id,
                        obligation: obl,
                    },
                ),
            ]
            .into();
            module.machines[0].blocks[0].terminator = Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: v3.id,
                cleanup_actions: Vec::new().into(),
            };
        }
        crate::engine::calls::frames::tests::publish_fixture(&fixture).program
    };

    // Positive twin: deferred straight-line execution agrees bit-for-bit with 1-unit stepping.
    let ok_program = build_add_program(10, 32);
    assert!(
        ok_program.compiled_machine(0).unwrap().blocks[0]
            .straight_line_op_units
            .is_some()
    );
    let mut ok_exec = TerminalExecution::start_with_program(
        Arc::clone(&ok_program),
        &[],
        Default::default(),
        None,
        None,
    )
    .unwrap();
    let mut ok_meter = terminal_work::WorkMeter::unbounded();
    let ok_status = ok_exec
        .resume(&mut ok_meter, &mut RejectingHandler)
        .unwrap();
    assert_eq!(
        ok_status,
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::Integer {
                scalar_type: i32_ty,
                value: IntegerValue::Signed(42),
            }
        ))
    );
    assert_eq!(ok_meter.usage().total_units(), 4);

    // Negative twin: exact overflow inside a deferred straight-line block reports
    // ScalarObligationViolated at op 3 and charges all 3 prefix ops (not the return edge).
    let overflow_program = build_add_program(i128::from(i32::MAX), 1);
    let mut ovf_exec = TerminalExecution::start_with_program(
        Arc::clone(&overflow_program),
        &[],
        Default::default(),
        None,
        None,
    )
    .unwrap();
    let mut ovf_meter = terminal_work::WorkMeter::unbounded();
    let err = ovf_exec
        .resume(&mut ovf_meter, &mut RejectingHandler)
        .unwrap_err();
    assert!(matches!(
        &err,
        TerminalInterpretError::ExecutionSite {
            operation: Some(op_id),
            cause,
            ..
        } if *op_id == OperationId::new(3).unwrap()
            && matches!(**cause, TerminalInterpretError::ScalarObligationViolated { obligation } if obligation == obl)
    ));
    assert_eq!(ovf_meter.usage().total_units(), 3);

    // Positive + negative twin 2: hot IntCmp / IntBinOp on HostAddress operands
    // inside a compiled machine completes comparison directly via cold helper and
    // refuses arithmetic with host-address provenance isolation.
    let build_addr_op_program = |is_cmp: bool| {
        let mut fixture = crate::engine::calls::frames::tests::empty_program();
        {
            let module = Arc::get_mut(&mut fixture).unwrap().fixture_module_mut();
            let p1 = ValueDeclaration {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::Integer(u64_addr),
                qualifications: Default::default(),
                secrecy: Default::default(),
            };
            let p2 = ValueDeclaration {
                id: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::Integer(u64_addr),
                qualifications: Default::default(),
                secrecy: Default::default(),
            };
            module.machines[0].parameters = vec![p1, p2];
            if is_cmp {
                let r = ValueDeclaration {
                    id: ValueId::new(3).unwrap(),
                    scalar_type: bool_ty,
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                };
                module.machines[0].result = TerminalMachineResult::Scalar(r);
                module.machines[0].blocks[0].operations = vec![Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(r),
                    OperationKind::IntegerLessThan {
                        left: p1.id,
                        right: p2.id,
                    },
                )]
                .into();
                module.machines[0].blocks[0].terminator = Terminator::Return {
                    edge: EdgeId::new(1).unwrap(),
                    value: r.id,
                    cleanup_actions: Vec::new().into(),
                };
            } else {
                let r = ValueDeclaration {
                    id: ValueId::new(3).unwrap(),
                    scalar_type: ScalarType::Integer(u64_addr),
                    qualifications: Default::default(),
                    secrecy: Default::default(),
                };
                module.machines[0].result = TerminalMachineResult::Scalar(r);
                module.machines[0].blocks[0].operations = vec![Operation::unsuspended(
                    OperationId::new(1).unwrap(),
                    OperationResult::Scalar(r),
                    OperationKind::WrappingIntegerAdd {
                        left: p1.id,
                        right: p2.id,
                    },
                )]
                .into();
                module.machines[0].blocks[0].terminator = Terminator::Return {
                    edge: EdgeId::new(1).unwrap(),
                    value: r.id,
                    cleanup_actions: Vec::new().into(),
                };
            }
        }
        crate::engine::calls::frames::tests::publish_fixture(&fixture).program
    };

    let host_args = [
        TerminalScalarValue::HostAddress {
            scalar_type: u64_addr,
            address: 0x1000,
        },
        TerminalScalarValue::HostAddress {
            scalar_type: u64_addr,
            address: 0x2000,
        },
    ];
    let cmp_program = build_addr_op_program(true);
    let mut cmp_exec = TerminalExecution::start_with_program(
        Arc::clone(&cmp_program),
        &host_args,
        Default::default(),
        None,
        None,
    )
    .unwrap();
    let mut cmp_meter = terminal_work::WorkMeter::unbounded();
    assert_eq!(
        cmp_exec
            .resume(&mut cmp_meter, &mut RejectingHandler)
            .unwrap(),
        TerminalExecutionStatus::Complete(TerminalExecutionResult::Scalar(
            TerminalScalarValue::BooleanBits(true, semantic_vocabulary::BooleanWidth::BYTE)
        ))
    );
    assert_eq!(cmp_meter.usage().total_units(), 2);

    let add_addr_program = build_addr_op_program(false);
    let mut add_addr_exec = TerminalExecution::start_with_program(
        Arc::clone(&add_addr_program),
        &host_args,
        Default::default(),
        None,
        None,
    )
    .unwrap();
    let mut add_addr_meter = terminal_work::WorkMeter::unbounded();
    let host_err = add_addr_exec
        .resume(&mut add_addr_meter, &mut RejectingHandler)
        .unwrap_err();
    assert!(matches!(
        &host_err,
        TerminalInterpretError::ExecutionSite { cause, .. }
            if matches!(**cause, TerminalInterpretError::HostAddressMixed)
    ));
    assert_eq!(add_addr_meter.usage().total_units(), 1);
}
