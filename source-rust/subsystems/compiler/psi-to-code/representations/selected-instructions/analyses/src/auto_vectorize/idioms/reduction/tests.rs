// Unit tests for 32-bit modular reduction vectorization, multi-accumulator
// folding, forwarded header base reloads, and rejection of dependent sums.

use crate::auto_vectorize::tests::{TestLoopKind, build_loop_fixture};
use crate::auto_vectorize::*;
use operation_operands::values::ValueBinding;
use selected_instructions::{
    PackedIntReduceOp, SelectedInstructionKind as Kind, SelectedValueBinding,
    SelectedValueTransport, compaction, verify_selected_function_invariants,
};
use semantic_vocabulary::ValueId;
use target::NativeTarget;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Term {
    Load,
    Product,
    Scaled,
}

struct Fixture {
    function: SelectedFunction,
    constraints: SelectedConstraintKeys,
    catalog: PreparedRegisterConstraintCatalog,
}

impl Fixture {
    // Keep the map fixture's addressing and induction. Replace its store
    // with a second header parameter fed by a normalized word and an edge copy.
    fn new(term: Term, sign: IntegerSign, end: Option<u64>) -> Self {
        let map = if term == Term::Product {
            TestLoopKind::I32Mul
        } else {
            TestLoopKind::I32Copy
        };
        let (mut function, mut structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), map);
        let mut params = structural.parameters.to_vec();
        params[0].semantic.access = StructuralAccess::SharedBorrow;
        params[0].target.access = StructuralAccess::SharedBorrow;
        structural.parameters = params.into();
        function.structural = Some(structural);
        function
            .memory_accesses
            .retain(|access| access.role == SelectedMemoryAccessRole::ReadPlace);
        let keys = &constraints;
        if let Some(end) = end {
            let compare = &mut function.blocks[0].instructions[0];
            *compare = build_inst(
                compare.id,
                Kind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        IntegerValue::Unsigned(end.into()),
                    )
                    .expect("selected immediate fits 64 bits"),
                },
                keys.compare_i64_immediate,
                &[compare.operands[0].virtual_register],
                &catalog,
                compare.provenance.clone(),
            )
            .unwrap();
        }

        let word = ScalarType::Integer(IntegerType::new(sign, 32).unwrap());
        let normalize = match sign {
            IntegerSign::Signed => Kind::SignExtendI32,
            IntegerSign::Unsigned => Kind::ZeroExtendU32,
        };
        let parameter = ValueId::new(4).unwrap();
        let argument = ValueId::new(5).unwrap();
        let mut new_word = |origin| {
            let id = VirtualRegisterId(function.virtual_registers.len() as u32);
            let class = function.virtual_registers[4].class;
            function.virtual_registers.push(VirtualRegister {
                id,
                scalar_type: word,
                class,
                origin,
                definition_site: None,
                entry_fixed_view: None,
            });
            id
        };
        let accumulator = new_word(VirtualRegisterOrigin::BlockParameter {
            block: SelectedBlockId(0),
            source_value: parameter,
            parameter_index: 1,
        });
        let factor = (term == Term::Scaled).then(|| {
            new_word(VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(6).unwrap(),
                parameter_index: 4,
            })
        });
        let mut next = function
            .instructions_and_terminators()
            .map(|row| row.id.0)
            .max()
            .unwrap()
            + 1;
        let mut body = std::mem::take(&mut function.blocks[1].instructions);
        let increment = body.pop().unwrap();
        let store = body.pop().unwrap();
        body.truncate(body.len() - 2); // drop the destination index scale and address
        let mut value = store.operands[1].virtual_register;
        for row in &body {
            if matches!(row.kind, Kind::Load32 { .. } | Kind::WrappingMultiplyI64) {
                let result = row.vreg_defs().next().unwrap();
                function.virtual_registers[result.0 as usize].scalar_type = word;
            }
        }
        let class = function.virtual_registers[accumulator.0 as usize].class;
        let mut emit = |kind, key, inputs: &[VirtualRegisterId]| {
            let instruction = alloc_inst(&mut next);
            let result =
                push_vreg(&mut function, class, word, instruction, inputs.len() as u16).unwrap();
            let mut registers = inputs.to_vec();
            registers.push(result);
            body.push(
                build_inst(
                    instruction,
                    kind,
                    key,
                    &registers,
                    &catalog,
                    store.provenance.clone(),
                )
                .unwrap(),
            );
            result
        };
        if let Some(factor) = factor {
            value = emit(
                Kind::WrappingMultiplyI64,
                keys.multiply_i64,
                &[value, factor],
            );
        }
        let contribution = emit(normalize, keys.copy_i64, &[value]);
        let sum = emit(
            Kind::WrappingAddI64,
            keys.add_i64,
            &[accumulator, contribution],
        );
        let normalized = emit(normalize, keys.copy_i64, &[sum]);
        // Selection snapshots even a loop-invariant coefficient on the edge,
        // then copies the snapshot again into the actual backedge argument.
        let forwarded = factor.map(|coefficient| {
            let snapshot = emit(Kind::CopyI64, keys.copy_i64, &[coefficient]);
            emit(Kind::CopyI64, keys.copy_i64, &[snapshot])
        });
        let output = emit(Kind::CopyI64, keys.copy_i64, &[normalized]);
        function.virtual_registers[output.0 as usize].origin =
            VirtualRegisterOrigin::InstructionResult {
                instruction: body.last().unwrap().id,
                source_value: argument,
            };
        body.push(increment);
        function.blocks[1].instructions = body;
        let SelectedTerminator::Jump { successor, .. } = &mut function.blocks[1].terminator else {
            unreachable!()
        };
        if let (Some(coefficient), Some(forwarded)) = (factor, forwarded) {
            successor.bindings.push(SelectedValueBinding {
                semantic: ValueBinding {
                    parameter: ValueId::new(6).unwrap(),
                    argument: ValueId::new(7).unwrap(),
                    scalar_type: word,
                },
                transport: SelectedValueTransport::Registers {
                    parameter: coefficient,
                    argument: forwarded,
                },
            });
        }
        successor.bindings.push(SelectedValueBinding {
            semantic: ValueBinding {
                parameter,
                argument,
                scalar_type: word,
            },
            transport: SelectedValueTransport::Registers {
                parameter: accumulator,
                argument: output,
            },
        });
        let SelectedTerminator::Return { instruction, .. } = &mut function.blocks[2].terminator
        else {
            unreachable!()
        };
        *instruction = build_inst(
            instruction.id,
            Kind::ReturnScalar,
            keys.return_i64,
            &[accumulator],
            &catalog,
            instruction.provenance.clone(),
        )
        .unwrap();
        compaction::prune_dead_metadata(&mut function);
        verify_selected_function_invariants(&function).unwrap();
        Self {
            function,
            constraints,
            catalog,
        }
    }

    fn select(mut self, neon: bool) -> SelectedFunction {
        let structural = self.function.structural.clone();
        vectorize_scalar_loops_with_policy(
            &mut self.function,
            structural.as_ref(),
            true,
            false,
            neon,
            &self.constraints,
            &self.catalog,
        )
        .unwrap();
        verify_selected_function_invariants(&self.function).unwrap();
        self.function
    }
}

#[test]
fn independent_accumulators_fold_once_before_the_original_scalar_tail() {
    for (term, sign, end, width) in [
        (Term::Load, IntegerSign::Unsigned, Some(4), 1),
        (Term::Product, IntegerSign::Signed, Some(9), 2),
        (Term::Scaled, IntegerSign::Unsigned, Some(256), 4),
        (Term::Scaled, IntegerSign::Signed, None, 4),
        (Term::Product, IntegerSign::Unsigned, None, 4),
        (Term::Load, IntegerSign::Signed, None, 4),
    ] {
        let fixture = Fixture::new(term, sign, end);
        let scalar = fixture.function.blocks[1].clone();
        let function = fixture.select(true);
        assert_eq!(function.blocks[1], scalar);
        assert!(
            function
                .memory_accesses
                .iter()
                .all(|access| access.role == SelectedMemoryAccessRole::ReadPlace)
        );
        let accumulators: Vec<_> = function
            .instructions()
            .filter(|row| row.kind == Kind::PackedMaterializeZero)
            .flat_map(SelectedInstruction::vreg_defs)
            .collect();
        assert_eq!(accumulators.len(), width);
        let update = if term == Term::Load {
            Kind::PackedAddU32x4Reg
        } else {
            Kind::PackedMulAddI32x4Reg
        };
        assert_eq!(
            function
                .instructions()
                .filter(|row| matches!(row.kind, Kind::PackedBroadcastGpr { .. }))
                .count(),
            usize::from(term == Term::Scaled)
        );
        let reduce = Kind::PackedReduceIntReg {
            op: PackedIntReduceOp::AddI32x4,
        };
        assert_eq!(
            function
                .instructions()
                .filter(|row| row.kind == reduce)
                .count(),
            1
        );
        let exit = function
            .blocks
            .iter()
            .find(|block| block.instructions.iter().any(|row| row.kind == reduce))
            .unwrap();
        let mut widest = 0;
        for block in function.blocks.iter().filter(|block| block.id != exit.id) {
            let mut written = Vec::new();
            for row in block.instructions.iter().filter(|row| row.kind == update) {
                let result = row.vreg_defs().next().unwrap();
                assert!(accumulators.contains(&result) && !written.contains(&result));
                if term == Term::Load {
                    assert!(row.vreg_uses().any(|input| input == result));
                } else {
                    assert_eq!(row.operands[2].virtual_register, result);
                }
                written.push(result);
            }
            widest = widest.max(written.len());
        }
        assert_eq!(widest, width);
        // A balanced tree must consume every partial sum exactly once.
        let mut partials = accumulators;
        for row in &exit.instructions {
            if row.kind == Kind::PackedAddU32x4Reg {
                for input in row.vreg_uses() {
                    let position = partials.iter().position(|&sum| sum == input).unwrap();
                    partials.swap_remove(position);
                }
                partials.push(row.vreg_defs().next().unwrap());
            } else if row.kind == reduce {
                assert_eq!(partials, [row.operands[0].virtual_register]);
            }
        }
        let seed =
            terminator_instruction(&function.blocks[2].terminator).operands[0].virtual_register;
        assert!(
            exit.instructions
                .iter()
                .any(|row| row.kind == Kind::WrappingAddI64
                    && row.vreg_uses().any(|input| input == seed))
        );
        let normalize = if sign == IntegerSign::Signed {
            Kind::SignExtendI32
        } else {
            Kind::ZeroExtendU32
        };
        assert!(
            exit.instructions
                .iter()
                .any(|row| row.kind == normalize && row.vreg_defs().any(|output| output == seed))
        );
    }
}

#[test]
fn only_the_same_borrowed_pointer_may_return_to_its_header_slot() {
    for changes_base in [false, true] {
        let mut fixture = Fixture::new(Term::Product, IntegerSign::Signed, None);
        let function = &mut fixture.function;
        let keys = &fixture.constraints;
        let local = LocalStorageSlotId::StructuralBlockParameter {
            block: semantic_vocabulary::BlockId::new(1).unwrap(),
            place: PlaceId::new(2).unwrap(),
        };
        function
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: local,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(local),
            });
        let slot = FrameStorageSlotId::Local(local);
        let provenance = function.blocks[0].instructions[0].provenance.clone();
        let source = function.virtual_registers[1].clone();
        let mut scratch = |instruction, operand| {
            push_vreg(
                function,
                source.class,
                source.scalar_type,
                SelectedInstructionId(instruction),
                operand,
            )
            .unwrap()
        };
        let address = scratch(101, 0);
        let pointer = scratch(102, 1);
        let temporary = scratch(103, 1);
        let make = |instruction, kind, key, operands: &[VirtualRegisterId]| {
            build_inst(
                SelectedInstructionId(instruction),
                kind,
                key,
                operands,
                &fixture.catalog,
                provenance.clone(),
            )
            .unwrap()
        };
        let reloads = [
            make(
                101,
                Kind::FrameAddress {
                    slot: slot.into(),
                    byte_offset: 0,
                },
                keys.frame_address.unwrap(),
                &[address],
            ),
            make(
                102,
                Kind::Load64 { byte_offset: 0 },
                keys.load64.unwrap(),
                &[address, pointer],
            ),
        ];
        function.blocks[0].instructions.splice(..0, reloads.clone());
        let body = &mut function.blocks[1].instructions;
        for operand in body.iter_mut().flat_map(|row| &mut row.operands) {
            if operand.virtual_register == source.id {
                operand.virtual_register = pointer;
            }
        }
        let returned = if changes_base {
            VirtualRegisterId(2)
        } else {
            pointer
        };
        body.push(make(
            103,
            Kind::Store64 {
                slot: slot.into(),
                byte_offset: 0,
            },
            keys.store64.unwrap(),
            &[returned, temporary],
        ));
        let original = function.clone();
        let selected = fixture.select(true);
        if changes_base {
            assert_eq!(selected, original);
        } else {
            assert_eq!(selected.blocks[0].instructions[..2], reloads);
            assert!(
                selected
                    .instructions()
                    .any(|row| matches!(row.kind, Kind::PackedReduceIntReg { .. }))
            );
        }
    }
}

#[test]
fn rejects_unsupported_or_dependent_reductions_without_changing_the_loop() {
    let reject = |neon, mutate: fn(&mut Fixture)| {
        // Substituting the seed for a live-in coefficient leaves no unused
        // load that might independently disqualify the dependent product.
        let mut fixture = Fixture::new(Term::Scaled, IntegerSign::Unsigned, None);
        mutate(&mut fixture);
        let original = fixture.function.clone();
        assert_eq!(fixture.select(neon), original);
    };
    reject(false, |_| {});
    reject(true, |fixture| {
        use selected_instructions::{
            SelectedBoundarySettlement, SelectedBoundarySettlementPayload,
        };
        fixture
            .function
            .boundary_settlements
            .push(SelectedBoundarySettlement {
                block: SelectedBlockId(1),
                instruction_index: 1,
                settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
            });
    });
    reject(true, |fixture| {
        fixture.constraints.packed_reduce_int_reg = None
    });
    reject(true, |fixture| {
        fixture.constraints.packed_fma_f32x4_reg = None
    });
    reject(true, |fixture| {
        let body = &mut fixture.function.blocks[1].instructions;
        let extension = body
            .iter_mut()
            .rfind(|row| row.kind == Kind::ZeroExtendU32)
            .unwrap();
        extension.kind = Kind::CopyI64;
    });
    reject(true, |fixture| {
        let body = &mut fixture.function.blocks[1].instructions;
        let update = body
            .iter_mut()
            .rfind(|row| row.kind == Kind::WrappingAddI64)
            .unwrap();
        update.kind = Kind::WrappingSubtractI64;
        update.constraint = fixture.constraints.subtract_i64;
    });
    reject(true, |fixture| {
        let seed = terminator_instruction(&fixture.function.blocks[2].terminator).operands[0]
            .virtual_register;
        let body = &mut fixture.function.blocks[1].instructions;
        let product = body
            .iter_mut()
            .find(|row| row.kind == Kind::WrappingMultiplyI64)
            .unwrap();
        product.operands[1].virtual_register = seed;
    });
    reject(true, |fixture| {
        let body = &mut fixture.function.blocks[1];
        let contribution = body
            .instructions
            .iter()
            .find(|row| row.kind == Kind::ZeroExtendU32)
            .unwrap()
            .operands[1]
            .virtual_register;
        let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
            unreachable!()
        };
        let SelectedValueTransport::Registers { argument, .. } =
            &mut successor.bindings[2].transport
        else {
            unreachable!()
        };
        *argument = contribution;
    });
    reject(true, |fixture| {
        let body = &mut fixture.function.blocks[1];
        let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
            unreachable!()
        };
        let SelectedValueTransport::Registers {
            argument: new_sum, ..
        } = successor.bindings[2].transport
        else {
            unreachable!()
        };
        let SelectedValueTransport::Registers { argument, .. } =
            &mut successor.bindings[1].transport
        else {
            unreachable!()
        };
        *argument = new_sum;
    });
}
