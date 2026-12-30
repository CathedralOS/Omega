// End-to-end fixture builders and unit tests for scalar-loop auto-vectorization
// across ARM64 NEON and x86-64 SSE/AVX2 (positive/negative twins, broadcasts,
// dynamic byte offsets, literal bounds, narrowing, signed field maps, and `SmallMap`).

mod bulk_slices;
mod multi_tap_and_select;
mod saturating_stores;

use super::*;
use operation_operands::values::ValueBinding;
use selected_instructions::{
    IeeeFloatArithmeticForm, SelectedFunctionContracts, SelectedInvariantScratch,
    SelectedValueBinding, SelectedValueTransport, verify_selected_function_invariants_with_scratch,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId, StructuralTypeId, ValueId};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::{
    LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
};
use terminal_psi::{StructuralMultiplicity, StructuralParameterDeclaration};

#[derive(Clone, Copy)]
pub(super) enum TestLoopKind {
    U8Add,
    I16Add,
    I32Mul,
    I32Copy,
    TruncatedCopy,
    F32Add,
    AliasingDstSrc,
    RecurrenceSubOne,
    NonUnitStride,
    CallInsideBody,
}

fn make_structural_param(
    place_id: u64,
    position: u32,
    access: StructuralAccess,
    ty_id: u64,
) -> LegalizedCallUnitParameter {
    let place = PlaceId::new(place_id).unwrap();
    let structural_type = StructuralTypeId::new(ty_id).unwrap();
    let shape = calling_conventions::ValueShape::for_integer(
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
    )
    .unwrap();
    LegalizedCallUnitParameter {
        semantic: StructuralParameterDeclaration {
            place,
            position,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        },
        target: TargetStructuralParameter {
            place,
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access,
            projected_qualifications: Default::default(),
            shape,
            placement: calling_conventions::ValuePlacement {
                shape,
                locations: Vec::new(),
            },
        },
    }
}

pub(super) type LoopFixture = (
    SelectedFunction,
    LegalizedStructuralContract,
    SelectedConstraintKeys,
    PreparedRegisterConstraintCatalog,
);

// Both fixture families have a header, a body and an exit. The indexed
// fixtures reserve the third instruction and place the return before the body.
enum LoopLayout {
    ScalarMap,
    Indexed,
}

struct LoopBody<'a> {
    contracts: &'a mut SelectedFunctionContracts,
    instructions: &'a mut Vec<SelectedInstruction>,
    keys: &'a SelectedConstraintKeys,
    catalog: &'a PreparedRegisterConstraintCatalog,
    provenance: SelectedInstructionProvenance,
    next_id: u32,
    index: VirtualRegisterId,
}

impl LoopBody<'_> {
    fn instruction(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        operands: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        build_inst(
            SelectedInstructionId(id),
            kind,
            key,
            operands,
            self.catalog,
            self.provenance.clone(),
        )
        .unwrap()
    }

    fn emit(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        operands: &[VirtualRegisterId],
    ) {
        let instruction = self.instruction(self.next_id, kind, key, operands);
        self.instructions.push(instruction);
        self.next_id += 1;
    }

    fn define(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        inputs: &[VirtualRegisterId],
    ) -> VirtualRegisterId {
        let registers = &mut self.contracts.virtual_registers;
        let id = VirtualRegisterId(registers.len() as u32);
        registers.push(VirtualRegister {
            id,
            scalar_type: registers[0].scalar_type,
            class: registers[0].class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(self.next_id),
                operand: inputs.len() as u16,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let mut operands = Vec::with_capacity(inputs.len() + 1);
        operands.extend_from_slice(inputs);
        operands.push(id);
        self.emit(kind, key, &operands);
        id
    }

    // The fixture's pointer parameters are numbered from zero, places from one.
    fn record_access(
        &mut self,
        pointer: VirtualRegisterId,
        width: u8,
        role: SelectedMemoryAccessRole,
    ) {
        self.contracts.memory_accesses.push(SelectedMemoryAccess {
            instruction: self.instructions.last().unwrap().id,
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
            place: PlaceId::new(u64::from(pointer.0) + 1).unwrap(),
            byte_offset: 0,
            byte_count: u32::from(width),
            role,
        });
    }

    fn advance(&mut self, offset: i32) -> VirtualRegisterId {
        self.define(
            SelectedInstructionKind::WrappingAddI64Immediate { offset },
            self.keys.add_i64_immediate,
            &[self.index],
        )
    }

    fn add(&mut self, left: VirtualRegisterId, right: VirtualRegisterId) -> VirtualRegisterId {
        self.define(
            SelectedInstructionKind::WrappingAddI64,
            self.keys.add_i64,
            &[left, right],
        )
    }
}

fn counted_loop(
    target: NativeTarget,
    layout: LoopLayout,
    alias_source: bool,
    constant_limit: Option<u64>,
    emit_body: impl FnOnce(&mut LoopBody<'_>) -> VirtualRegisterId,
) -> LoopFixture {
    use SelectedInstructionKind as Kind;
    let environment = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let catalog = environment.constraints().clone();
    let class = row(&catalog, keys.add_i64).unwrap().operands[0].class;
    let scalar_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let (pointer_count, first_body_id, backedge_value) = match layout {
        LoopLayout::ScalarMap => (3, 3, 3),
        LoopLayout::Indexed => (4, 5, 9),
    };
    let register = |id, origin| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type,
        class,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mut parameters = Vec::new();
    let mut virtual_registers = Vec::new();
    for parameter_index in 0..pointer_count {
        let place_id = u64::from(parameter_index) + 1;
        let (access, type_id) = if parameter_index == 0 {
            (StructuralAccess::MutableBorrow, 1)
        } else {
            (StructuralAccess::SharedBorrow, 2)
        };
        parameters.push(make_structural_param(
            place_id,
            parameter_index,
            access,
            type_id,
        ));
        let place = if alias_source && parameter_index == 1 {
            1
        } else {
            place_id
        };
        virtual_registers.push(register(
            parameter_index,
            VirtualRegisterOrigin::StructuralParameter {
                place: PlaceId::new(place).unwrap(),
                parameter_index: parameter_index as usize,
            },
        ));
    }
    let limit = VirtualRegisterId(pointer_count);
    let index = VirtualRegisterId(pointer_count + 1);
    virtual_registers.push(register(
        limit.0,
        VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(1).unwrap(),
            parameter_index: pointer_count as usize,
        },
    ));
    virtual_registers.push(register(
        index.0,
        VirtualRegisterOrigin::BlockParameter {
            block: SelectedBlockId(0),
            source_value: ValueId::new(2).unwrap(),
            parameter_index: 0,
        },
    ));

    let structural = LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        parameters: parameters.into(),
        structural_places: std::sync::Arc::from([]),
        entry_claims: std::sync::Arc::from([]),
        block_entry_claims: std::sync::Arc::from([]),
        published_service_ceiling: std::sync::Arc::from([]),
    };
    let mut contracts = SelectedFunctionContracts {
        payloads: Default::default(),
        machine: MachineId::new(1).unwrap(),
        attachment: None,
        provenance: Default::default(),
        structural: Some(structural.clone()),
        structural_block_parameters: Vec::new(),
        local_storage_slots: Vec::new(),
        outgoing_arguments: Vec::new(),
        calls: Vec::new(),
        normalized_foreign_calls: Vec::new(),
        memory_accesses: Vec::new(),
        boundary_settlements: Vec::new(),
        virtual_registers,
    };

    let mut instructions = Vec::new();
    let mut body = LoopBody {
        contracts: &mut contracts,
        instructions: &mut instructions,
        keys: &keys,
        catalog: &catalog,
        provenance: SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![OperationId::new(1).unwrap()],
            ..Default::default()
        }),
        next_id: first_body_id,
        index,
    };
    let source = |block: u32| BlockId::new(u64::from(block) + 1).unwrap();
    let successor = |block, edge| SelectedSuccessor {
        block: SelectedBlockId(block),
        source_target: source(block),
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        role: SelectedSuccessorRole::Semantic,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let compare = match constant_limit {
        Some(bound) => body.instruction(
            1,
            Kind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::unsigned(bound),
            },
            keys.compare_i64_immediate,
            &[index],
        ),
        None => body.instruction(1, Kind::CompareI64, keys.compare_i64, &[index, limit]),
    };
    let header = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(source(0)),
        instructions: vec![compare],
        terminator: SelectedTerminator::ConditionalBranchU64LessThan {
            instruction: body.instruction(
                2,
                Kind::ConditionalBranchU64LessThan,
                keys.conditional_branch,
                &[],
            ),
            when_less: successor(1, 1),
            when_not_less: successor(2, 2),
        },
    };
    let next_index = emit_body(&mut body);
    let mut backedge = successor(0, 3);
    backedge.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(2).unwrap(),
            argument: ValueId::new(backedge_value).unwrap(),
            scalar_type,
        },
        transport: SelectedValueTransport::Registers {
            parameter: index,
            argument: next_index,
        },
    });
    let jump = body.instruction(body.next_id, Kind::Jump, keys.jump, &[]);
    let return_id = match layout {
        LoopLayout::ScalarMap => body.next_id + 1,
        LoopLayout::Indexed => 4,
    };
    let exit = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(source(2)),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: body.instruction(return_id, Kind::ReturnUnit, keys.return_unit, &[]),
            psi_return_edge: EdgeId::new(4).unwrap(),
        },
    };
    let loop_block = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(source(1)),
        instructions,
        terminator: SelectedTerminator::Jump {
            instruction: jump,
            successor: backedge,
        },
    };
    let function = SelectedFunction {
        contracts: Arc::new(contracts),
        entry_block: SelectedBlockId(0),
        blocks: vec![header, loop_block, exit].into(),
    };
    (function, structural, keys, catalog)
}

pub(super) fn build_loop_fixture(target: NativeTarget, kind: TestLoopKind) -> LoopFixture {
    use SelectedInstructionKind as Kind;
    let alias = matches!(
        kind,
        TestLoopKind::AliasingDstSrc | TestLoopKind::RecurrenceSubOne
    );
    counted_loop(target, LoopLayout::ScalarMap, alias, None, |body| {
        let keys = body.keys;
        let (width, operation, key) = match kind {
            TestLoopKind::U8Add
            | TestLoopKind::AliasingDstSrc
            | TestLoopKind::CallInsideBody
            | TestLoopKind::RecurrenceSubOne
            | TestLoopKind::NonUnitStride => (1, Kind::WrappingAddI64, keys.add_i64),
            TestLoopKind::I16Add => (2, Kind::WrappingAddI64, keys.add_i64),
            TestLoopKind::I32Mul | TestLoopKind::I32Copy | TestLoopKind::TruncatedCopy => {
                (4, Kind::WrappingMultiplyI64, keys.multiply_i64)
            }
            TestLoopKind::F32Add => (
                4,
                Kind::NearestIeeeFloatArithmetic {
                    form: IeeeFloatArithmeticForm {
                        operation: IeeeFloatArithmeticOperation::Add,
                        format: IeeeFloatFormat::Binary32,
                    },
                },
                keys.ieee_float_arithmetic.unwrap(),
            ),
        };
        let (load_kind, load_key, shift) = match width {
            1 => (Kind::Load8 { byte_offset: 0 }, keys.load8.unwrap(), 0),
            2 => (Kind::Load16 { byte_offset: 0 }, keys.load16.unwrap(), 1),
            4 => (Kind::Load32 { byte_offset: 0 }, keys.load32.unwrap(), 2),
            _ => unreachable!(),
        };

        let byte_offset = |body: &mut LoopBody<'_>, index| {
            if shift == 0 {
                index
            } else {
                body.define(
                    Kind::ShiftLeftI64Immediate { shift },
                    keys.extend_integer_word,
                    &[index],
                )
            }
        };
        let index = body.index;
        let source_index = if matches!(kind, TestLoopKind::RecurrenceSubOne) {
            body.define(
                Kind::WrappingSubtractI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::unsigned(1),
                },
                keys.subtract_i64_immediate,
                &[index],
            )
        } else {
            index
        };
        let offset = byte_offset(body, source_index);
        let load = |body: &mut LoopBody<'_>, pointer| {
            let address = body.add(pointer, offset);
            let value = body.define(load_kind, load_key, &[address]);
            body.record_access(pointer, width, SelectedMemoryAccessRole::ReadPlace);
            value
        };
        let destination = VirtualRegisterId(0);
        let left = load(
            body,
            if alias {
                destination
            } else {
                VirtualRegisterId(1)
            },
        );
        let result = if matches!(kind, TestLoopKind::I32Copy) {
            left
        } else if matches!(kind, TestLoopKind::TruncatedCopy) {
            body.define(Kind::ZeroExtendU8, keys.extend_integer_word, &[left])
        } else {
            let right = load(body, VirtualRegisterId(2));
            if matches!(kind, TestLoopKind::CallInsideBody) {
                body.emit(
                    Kind::CallUnit {
                        target: selected_instructions::SelectedCallTarget::Machine(
                            MachineId::new(99).unwrap(),
                        ),
                    },
                    keys.call_unit[0],
                    &[],
                );
            }
            body.define(operation, key, &[left, right])
        };
        // Keep a separate destination offset, even when the source uses the same index.
        let destination_offset = byte_offset(body, index);
        let address = body.add(destination, destination_offset);
        body.emit(
            Kind::Store {
                byte_offset: 0,
                byte_size: width,
            },
            keys.store.unwrap(),
            &[address, result],
        );
        body.record_access(destination, width, SelectedMemoryAccessRole::WritePlace);
        body.advance(if matches!(kind, TestLoopKind::NonUnitStride) {
            2
        } else {
            1
        })
    })
}

fn has_instruction(
    function: &SelectedFunction,
    predicate: impl Fn(SelectedInstructionKind) -> bool,
) -> bool {
    function
        .instructions()
        .any(|instruction| predicate(instruction.kind))
}

#[test]
fn vectorizes_positive_twins_on_macos_arm64_and_linux_x86_64() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for (kind, expected_op) in [
            (
                TestLoopKind::U8Add,
                SelectedInstructionKind::PackedAddU8x16Reg,
            ),
            (
                TestLoopKind::I16Add,
                SelectedInstructionKind::PackedAddI16x8Reg,
            ),
            (
                TestLoopKind::I32Mul,
                SelectedInstructionKind::PackedMulI32x4Reg,
            ),
            (
                TestLoopKind::F32Add,
                SelectedInstructionKind::PackedAddF32x4Reg,
            ),
        ] {
            let (mut function, structural, constraints, catalog) = build_loop_fixture(target, kind);
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                true,
                target == NativeTarget::macos_arm64(),
                &constraints,
                &catalog,
            )
            .unwrap();
            assert!(
                function.ids_are_positions(),
                "IDs must stay dense positions after vectorization"
            );
            let mut scratch = SelectedInvariantScratch::new();
            verify_selected_function_invariants_with_scratch(&function, &mut scratch)
                .expect("vectorized function must satisfy all selected-function invariants");
            let (scale, operation) = if target == NativeTarget::linux_x64() {
                use SelectedInstructionKind::PackedSseBinary128Reg;
                use selected_instructions::instructions::SseIntegerOp;
                match kind {
                    TestLoopKind::U8Add => (
                        1,
                        PackedSseBinary128Reg {
                            operation: SseIntegerOp::AddBytes,
                        },
                    ),
                    TestLoopKind::I16Add => (
                        2,
                        PackedSseBinary128Reg {
                            operation: SseIntegerOp::AddWords,
                        },
                    ),
                    TestLoopKind::I32Mul => (
                        4,
                        PackedSseBinary128Reg {
                            operation: SseIntegerOp::MulLowDoublewords,
                        },
                    ),
                    TestLoopKind::F32Add => (
                        4,
                        PackedSseBinary128Reg {
                            operation: SseIntegerOp::AddFloat32,
                        },
                    ),
                    TestLoopKind::I32Copy
                    | TestLoopKind::TruncatedCopy
                    | TestLoopKind::AliasingDstSrc
                    | TestLoopKind::RecurrenceSubOne
                    | TestLoopKind::NonUnitStride
                    | TestLoopKind::CallInsideBody => unreachable!(),
                }
            } else {
                (1, expected_op)
            };
            for expected in [
                SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale,
                },
                operation,
                SelectedInstructionKind::PackedStore128Indexed {
                    byte_offset: 0,
                    scale,
                },
            ] {
                assert!(
                    has_instruction(&function, |kind| kind == expected),
                    "expected {expected:?} on {target:?}"
                );
            }
        }
    }
}

#[test]
fn rejects_negative_twins_on_macos_arm64_and_linux_x86_64() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for kind in [
            TestLoopKind::AliasingDstSrc,
            TestLoopKind::RecurrenceSubOne,
            TestLoopKind::NonUnitStride,
            TestLoopKind::CallInsideBody,
        ] {
            let (mut function, structural, constraints, catalog) = build_loop_fixture(target, kind);
            let before = function.clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                true,
                target == NativeTarget::macos_arm64(),
                &constraints,
                &catalog,
            )
            .unwrap();
            assert_eq!(
                function, before,
                "negative twin must remain untouched on {target:?}"
            );
            assert!(!has_instruction(&function, |k| {
                matches!(
                    k,
                    SelectedInstructionKind::PackedLoad128 { .. }
                        | SelectedInstructionKind::PackedStore128 { .. }
                )
            }));
        }

        // Policy negative twin: opportunistic vector registers disabled (e.g. UefiX64).
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(target, TestLoopKind::U8Add);
        let before = function.clone();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            false,
            false,
            false,
            &constraints,
            &catalog,
        )
        .unwrap();
        assert_eq!(
            function, before,
            "disabled vector-register policy must leave scalar loop untouched"
        );

        // Exclusive-parameter precheck: a shared-only structural contract exits early.
        let (mut function, mut shared_only, constraints, catalog) =
            build_loop_fixture(target, TestLoopKind::U8Add);
        let mut params = shared_only.parameters.to_vec();
        for parameter in &mut params {
            parameter.semantic.access = StructuralAccess::SharedBorrow;
        }
        shared_only.parameters = params.into();
        assert!(!has_exclusive_structural_parameter(Some(&shared_only)));
        let before = function.clone();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&shared_only),
            true,
            true,
            false,
            &constraints,
            &catalog,
        )
        .unwrap();
        assert_eq!(
            function, before,
            "shared-only structural contract must exit early without transforming"
        );
    }
}

pub(super) fn stored_operation(function: &mut SelectedFunction) -> &mut SelectedInstruction {
    let body = &mut function.blocks[1].instructions;
    let store = body
        .iter()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
        .unwrap();
    let result = store.operands[1].virtual_register;
    body.iter_mut()
        .find(|inst| inst.vreg_defs().any(|id| id == result))
        .unwrap()
}

// Substitute the live-in scalar bound for an array operand. The index
// still comes from the loop's backedge and the scalar tail is unchanged.
pub(super) fn set_uniform_operand(
    function: &mut SelectedFunction,
    side: usize,
    source: VirtualRegisterId,
) -> &mut SelectedInstruction {
    let instruction = stored_operation(function);
    instruction.operands[side].virtual_register = source;
    let operation = instruction.provenance.operations_slice()[0];
    instruction
        .provenance
        .push_work(operation_evidence::provenance::WorkSettlement {
            site: operation_evidence::provenance::PsiProvenance::Operation(operation),
            units: 1,
        });
    instruction
}

#[test]
fn broadcast_is_guarded_and_preserves_operand_order_and_tail() {
    for (kind, lane_bytes, operation) in [
        (
            TestLoopKind::U8Add,
            1,
            SelectedInstructionKind::PackedAddU8x16Reg,
        ),
        (
            TestLoopKind::I16Add,
            2,
            SelectedInstructionKind::PackedAddI16x8Reg,
        ),
        (
            TestLoopKind::I32Mul,
            4,
            SelectedInstructionKind::PackedMulI32x4Reg,
        ),
        (
            TestLoopKind::F32Add,
            4,
            SelectedInstructionKind::PackedAddF32x4Reg,
        ),
    ] {
        for side in [0, 1] {
            let (mut function, structural, constraints, catalog) =
                build_loop_fixture(NativeTarget::macos_arm64(), kind);
            let coefficient = VirtualRegisterId(3);
            set_uniform_operand(&mut function, side, coefficient);
            let scalar = function.blocks[1].clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                false,
                true,
                &constraints,
                &catalog,
            )
            .unwrap();
            verify_selected_function_invariants_with_scratch(
                &function,
                &mut SelectedInvariantScratch::new(),
            )
            .unwrap();
            assert_eq!(function.blocks[1], scalar);
            assert_eq!(
                function
                    .instructions()
                    .map(|inst| inst.provenance.work_slice().len())
                    .sum::<usize>(),
                1
            );
            let mut splats = function.instructions().filter(|inst| {
                matches!(
                    inst.kind,
                    SelectedInstructionKind::PackedBroadcastGpr { .. }
                )
            });
            let splat = splats.next().expect("a uniform scalar should be broadcast");
            assert!(splats.next().is_none());
            assert_eq!(
                splat.kind,
                SelectedInstructionKind::PackedBroadcastGpr {
                    lane_bytes,
                    half_width: false,
                }
            );
            assert_eq!(splat.operands[0].virtual_register, coefficient);
            let preheader = function
                .blocks
                .iter()
                .find(|block| block.instructions.iter().any(|inst| inst.id == splat.id))
                .unwrap();
            let SelectedTerminator::Jump { successor, .. } = &preheader.terminator else {
                panic!("the broadcast must precede the vector loop")
            };
            // A group guard can now separate the broadcast from both
            // bodies. Every copy and the cleanup must use that one splat.
            let entry = function.block(successor.block).unwrap();
            let check_body = |body: &SelectedBlock| {
                let mut operations = body
                    .instructions
                    .iter()
                    .filter(|inst| inst.kind == operation)
                    .peekable();
                assert!(operations.peek().is_some());
                for binary in operations {
                    assert_eq!(
                        binary.operands[side].virtual_register,
                        splat.operands[1].virtual_register
                    );
                }
            };
            if let SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            } = &entry.terminator
                && when_less.block != entry.id
            {
                check_body(function.block(when_less.block).unwrap());
                check_body(function.block(when_not_less.block).unwrap());
            } else {
                check_body(entry);
            }
        }
    }
}

#[test]
fn x86_unrolls_float_maps_and_broadcasts_scalar_coefficients() {
    use selected_instructions::instructions::SseIntegerOp;
    for broadcast in [false, true] {
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::linux_x64(), TestLoopKind::F32Add);
        if broadcast {
            set_uniform_operand(&mut function, 1, VirtualRegisterId(3));
        }
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            true,
            false,
            false,
            &constraints,
            &catalog,
        )
        .unwrap();
        let mut scratch = SelectedInvariantScratch::new();
        verify_selected_function_invariants_with_scratch(&function, &mut scratch).unwrap();
        assert!(
            function
                .instructions()
                .filter(|instruction| instruction.kind
                    == SelectedInstructionKind::PackedSseBinary128Reg {
                        operation: SseIntegerOp::AddFloat32,
                    })
                .count()
                >= 2
        );
        if broadcast {
            assert_eq!(
                function
                    .instructions()
                    .filter(|instruction| matches!(
                        instruction.kind,
                        SelectedInstructionKind::PackedBroadcastGpr {
                            lane_bytes: 4,
                            half_width: false,
                        }
                    ))
                    .count(),
                1
            );
        }
    }
}

#[test]
fn neon_broadcasts_a_live_float_once_and_requires_the_bit_transfer() {
    use IeeeFloatArithmeticOperation as Arithmetic;
    use SelectedInstructionKind as Kind;
    for (operation, packed) in [
        (Arithmetic::Add, Kind::PackedAddF32x4Reg),
        (Arithmetic::Subtract, Kind::PackedSubF32x4Reg),
        (Arithmetic::Multiply, Kind::PackedMulF32x4Reg),
    ] {
        for (neon, transfer) in [(true, true), (false, true), (true, false)] {
            let (mut function, structural, mut constraints, catalog) =
                build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::F32Add);
            let format = IeeeFloatFormat::Binary32;
            let bridge_key = constraints.float32_to_bits.unwrap();
            let bridge_row = row(&catalog, bridge_key).unwrap();
            let mut coefficient = function.virtual_registers[3].clone();
            let source = VirtualRegisterId(function.virtual_registers.len() as u32);
            coefficient.id = source;
            coefficient.class = bridge_row.operands[0].class;
            coefficient.scalar_type = ScalarType::IeeeFloat(format);
            coefficient.origin = VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(99).unwrap(),
                parameter_index: 4,
            };
            function.virtual_registers.push(coefficient);
            let bridge_id = SelectedInstructionId(100);
            let bits = push_vreg(
                &mut function,
                bridge_row.operands[1].class,
                ScalarType::IeeeFloat(format),
                bridge_id,
                1,
            )
            .unwrap();
            let bridge = build_inst(
                bridge_id,
                Kind::Float32ToBits,
                bridge_key,
                &[source, bits],
                &catalog,
                function.blocks[1].instructions[0].provenance.clone(),
            )
            .unwrap();
            function.blocks[1].instructions.insert(0, bridge);
            let binary = set_uniform_operand(&mut function, 0, bits);
            binary.kind = Kind::NearestIeeeFloatArithmetic {
                form: IeeeFloatArithmeticForm { operation, format },
            };
            if !transfer {
                constraints.float32_to_bits = None;
            }
            let original = function.clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                false,
                neon,
                &constraints,
                &catalog,
            )
            .unwrap();
            if !neon || !transfer {
                assert_eq!(function, original);
                continue;
            }
            assert_eq!(function.blocks[1], original.blocks[1]);
            verify_selected_function_invariants_with_scratch(
                &function,
                &mut SelectedInvariantScratch::new(),
            )
            .unwrap();
            let mut copies = function
                .instructions()
                .filter(|inst| inst.kind == Kind::Float32ToBits && inst.id != bridge_id);
            let copy = copies.next().unwrap();
            assert!(copies.next().is_none());
            assert_eq!(copy.operands[0].virtual_register, source);
            let splat = function
                .instructions()
                .find(|inst| {
                    matches!(
                        inst.kind,
                        Kind::PackedBroadcastGpr {
                            lane_bytes: 4,
                            half_width: false
                        }
                    )
                })
                .unwrap();
            assert_eq!(
                copy.operands[1].virtual_register,
                splat.operands[0].virtual_register
            );
            let mut operations = 0;
            for binary in function.instructions().filter(|inst| inst.kind == packed) {
                assert_eq!(
                    binary.operands[0].virtual_register,
                    splat.operands[1].virtual_register
                );
                operations += 1;
            }
            assert_eq!(operations, 5, "four independent vectors and one cleanup");
        }
    }
}

#[test]
fn unavailable_broadcasts_and_changing_coefficients_keep_the_scalar_loop() {
    for (enabled, has_key, source, changes_on_entry) in [
        (false, true, 3, false),
        (true, false, 3, false),
        (true, true, 4, false), // loop index
        (true, true, 5, false), // locally scaled index
        (true, true, 3, true),
    ] {
        let (mut function, structural, mut constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
        if !has_key {
            constraints.packed_broadcast_gpr = None;
        }
        let coefficient = VirtualRegisterId(source);
        set_uniform_operand(&mut function, 1, coefficient);
        if changes_on_entry {
            let SelectedTerminator::Jump { successor, .. } = &function.blocks[1].terminator else {
                unreachable!()
            };
            let mut binding = successor.bindings[0].clone();
            binding.transport = SelectedValueTransport::Registers {
                argument: VirtualRegisterId(4),
                parameter: coefficient,
            };
            let SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. } =
                &mut function.blocks[0].terminator
            else {
                unreachable!()
            };
            when_less.bindings.push(binding);
        }
        let original = function.clone();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            true,
            true,
            enabled,
            &constraints,
            &catalog,
        )
        .unwrap();
        assert_eq!(function, original);
    }
}

#[test]
fn broadcast_rejects_unclaimed_work_obligations_and_updated_indices() {
    use semantic_vocabulary::ObligationId;
    #[derive(Debug)]
    enum Hazard {
        UnclaimedWork,
        InlinedObligation,
        UpdatedIndex,
    }
    for hazard in [
        Hazard::UnclaimedWork,
        Hazard::InlinedObligation,
        Hazard::UpdatedIndex,
    ] {
        let (mut function, structural, constraints, catalog) =
            build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
        let arithmetic = set_uniform_operand(&mut function, 1, VirtualRegisterId(3));
        match hazard {
            Hazard::UnclaimedWork => arithmetic.provenance.clear_operations(),
            Hazard::InlinedObligation => arithmetic
                .provenance
                .push_inlined_obligation(MachineId::new(1).unwrap(), ObligationId::new(1).unwrap()),
            Hazard::UpdatedIndex => {
                let body = &mut function.blocks[1];
                let mut increment = body.instructions.pop().unwrap();
                increment.operands[1].virtual_register = VirtualRegisterId(4);
                body.instructions.insert(0, increment);
                let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
                    unreachable!()
                };
                successor.bindings.clear();
            }
        }
        let original = function.clone();
        vectorize_scalar_loops_with_policy(
            &mut function,
            Some(&structural),
            true,
            true,
            true,
            &constraints,
            &catalog,
        )
        .unwrap();
        assert_eq!(function, original, "{hazard:?}");
    }
}

#[test]
fn forwarded_and_literal_coefficients_must_have_one_reaching_definition() {
    for literal in [false, true] {
        for overwritten in [false, true] {
            let (mut function, structural, constraints, catalog) =
                build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
            let index = VirtualRegisterId(4);
            let factor = VirtualRegisterId(3);
            let temporary = VirtualRegisterId(function.virtual_registers.len() as u32);
            let instruction = SelectedInstructionId(
                function
                    .instructions_and_terminators()
                    .map(|inst| inst.id.0)
                    .max()
                    .unwrap()
                    + 1,
            );
            let provenance = function.blocks[1].instructions[0].provenance.clone();
            let mut register = function.virtual_registers[factor.0 as usize].clone();
            register.id = temporary;
            register.origin = VirtualRegisterOrigin::InstructionScratch {
                instruction,
                operand: u16::from(!literal),
            };
            function.virtual_registers.push(register);
            let definition = if literal {
                build_inst(
                    instruction,
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::signed(-10923),
                    },
                    constraints.materialize_i64,
                    &[temporary],
                    &catalog,
                    provenance.clone(),
                )
            } else {
                build_inst(
                    instruction,
                    SelectedInstructionKind::CopyI64,
                    constraints.copy_i64,
                    &[factor, temporary],
                    &catalog,
                    provenance.clone(),
                )
            }
            .unwrap();
            let body = &mut function.blocks[1].instructions;
            body.insert(0, definition);
            if overwritten {
                body.insert(
                    1,
                    build_inst(
                        SelectedInstructionId(instruction.0 + 1),
                        SelectedInstructionKind::CopyI64,
                        constraints.copy_i64,
                        &[index, temporary],
                        &catalog,
                        provenance,
                    )
                    .unwrap(),
                );
            }
            set_uniform_operand(&mut function, 1, temporary);
            let original = function.clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                true,
                true,
                &constraints,
                &catalog,
            )
            .unwrap();
            if overwritten {
                assert_eq!(function, original);
            } else {
                verify_selected_function_invariants_with_scratch(
                    &function,
                    &mut SelectedInvariantScratch::new(),
                )
                .unwrap();
                let splat = function
                    .instructions()
                    .find(|inst| {
                        matches!(
                            inst.kind,
                            SelectedInstructionKind::PackedBroadcastGpr {
                                lane_bytes: 4,
                                half_width: false
                            }
                        )
                    })
                    .expect("coefficient available on vector entry");
                assert_ne!(splat.operands[0].virtual_register, temporary);
            }
        }
    }
}

pub(super) fn packed_body(function: &SelectedFunction) -> &SelectedBlock {
    function
        .blocks
        .iter()
        .find(|block| {
            block.instructions.iter().any(|instruction| {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore128Indexed { .. }
                )
            })
        })
        .expect("vector loop with a packed store")
}

fn assert_byte_induction(function: &SelectedFunction, shift: u8) {
    let body = packed_body(function);
    let SelectedTerminator::ConditionalBranchU64LessThan {
        when_less,
        when_not_less,
        ..
    } = &body.terminator
    else {
        panic!("the byte index must take the unsigned backedge")
    };
    assert_eq!(when_less.block, body.id);
    let offset = body.instructions.last().unwrap().operands[0].virtual_register;
    for instruction in &body.instructions {
        // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog in test assertion.
        #[allow(clippy::wildcard_enum_match_arm)]
        match instruction.kind {
            SelectedInstructionKind::PackedLoad128Indexed { byte_offset, scale }
            | SelectedInstructionKind::PackedStore128Indexed { byte_offset, scale } => {
                assert_eq!((byte_offset, scale), (0, 1));
                assert_eq!(instruction.operands[1].virtual_register, offset);
            }
            SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::PackedLoad128 { .. }
            | SelectedInstructionKind::PackedStore128 { .. } => {
                panic!("every packed access must share the unscaled byte counter");
            }
            _ => {}
        }
    }
    let exit = function.block(when_not_less.block).unwrap();
    let [restore, ..] = exit.instructions.as_slice() else {
        panic!("convert to elements exactly once on the vector exit")
    };
    assert_eq!(
        restore.kind,
        SelectedInstructionKind::ShiftRightU64Immediate { shift }
    );
    assert!(restore.vreg_uses().eq([offset]));
    assert!(restore.vreg_defs().eq([VirtualRegisterId(4)]));
    let successor = match &exit.terminator {
        SelectedTerminator::Jump { successor, .. } => successor,
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            when_not_less,
            when_less,
            ..
        } => {
            let rewind = function.block(when_less.block).unwrap();
            assert!(
                matches!(rewind.instructions[0].kind, SelectedInstructionKind::WrappingSubtractI64Immediate { immediate } if immediate.into_integer_value() == IntegerValue::Unsigned(16 >> shift))
            );
            when_not_less
        }
        SelectedTerminator::EliminateEmpty { .. }
        | SelectedTerminator::InvokeNoNormal { .. }
        | SelectedTerminator::OperationInvokeNoNormal { .. }
        | SelectedTerminator::OperationTrap { .. }
        | SelectedTerminator::Crash { .. }
        | SelectedTerminator::PrivilegeExit { .. }
        | SelectedTerminator::HostedExitProcess { .. }
        | SelectedTerminator::ConditionalBranch { .. }
        | SelectedTerminator::ConditionalBranchZero { .. }
        | SelectedTerminator::ConditionalBranchU64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64LessThan { .. }
        | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
        | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
        | SelectedTerminator::Return { .. }
        | SelectedTerminator::TailCall { .. } => panic!("expected scalar or overlapping cleanup"),
    };
    let SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_not_less, .. } =
        &function.blocks[0].terminator
    else {
        panic!("expected an element count guard")
    };
    assert_eq!(successor.block, when_not_less.block);
}

#[test]
fn dynamic_byte_offsets_require_indexed_rows_and_a_representable_end() {
    for (kind, shift) in [
        (TestLoopKind::I16Add, 1),
        (TestLoopKind::I32Mul, 2),
        (TestLoopKind::F32Add, 2),
    ] {
        for (load, store) in [(true, true), (false, true), (true, false)] {
            let (mut function, structural, mut constraints, catalog) =
                build_loop_fixture(NativeTarget::macos_arm64(), kind);
            if !load {
                constraints.packed_load32_indexed = None;
            }
            if !store {
                constraints.packed_store32_indexed = None;
            }
            let scalar_body = function.blocks[1].clone();
            vectorize_scalar_loops_with_policy(
                &mut function,
                Some(&structural),
                true,
                true,
                true,
                &constraints,
                &catalog,
            )
            .unwrap();
            verify_selected_function_invariants_with_scratch(
                &function,
                &mut SelectedInvariantScratch::new(),
            )
            .unwrap();
            assert_eq!(function.blocks[1], scalar_body);
            if load && store {
                assert_byte_induction(&function, shift);
                let overflow = IntegerValue::Unsigned(1u128 << (64 - shift));
                let guard = function
                    .blocks
                    .iter()
                    .find(|block| {
                        block.instructions.iter().any(|instruction| {
                            instruction.kind
                                == SelectedInstructionKind::MaterializeI64 { value: selected_instructions::SelectedInt64Immediate::from_integer_value(overflow).expect("selected immediate fits 64 bits") }
                        })
                    })
                    .expect("the entire byte extent must be representable");
                let [threshold, compare] = guard.instructions.as_slice() else {
                    panic!("expected an unsigned comparison with the overflow threshold")
                };
                assert_eq!(compare.kind, SelectedInstructionKind::CompareI64);
                assert!(
                    compare
                        .vreg_uses()
                        .eq([VirtualRegisterId(3), threshold.operands[0].virtual_register])
                );
                let scalar_target = |block: &SelectedBlock| {
                    let SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        when_not_less,
                        ..
                    } = &block.terminator
                    else {
                        panic!("expected an unsigned skip edge")
                    };
                    when_not_less.block
                };
                assert_eq!(scalar_target(guard), scalar_target(&function.blocks[0]));
            } else {
                assert!(
                    packed_body(&function)
                        .instructions
                        .iter()
                        .any(|instruction| instruction.kind
                            == SelectedInstructionKind::ShiftLeftI64Immediate { shift })
                );
            }
        }
    }
}

fn check_constant_loop(
    kind: TestLoopKind,
    limit: u64,
    enabled: bool,
    expected: Option<SelectedInstructionKind>,
) {
    let (mut function, structural, constraints, catalog) =
        build_loop_fixture(NativeTarget::macos_arm64(), kind);
    let limit_value = IntegerValue::Unsigned(u128::from(limit));
    if limit <= 4095 {
        let compare = &mut function.blocks[0].instructions[0];
        *compare = build_inst(
            compare.id,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    limit_value,
                )
                .expect("selected immediate fits 64 bits"),
            },
            constraints.compare_i64_immediate,
            &[compare.operands[0].virtual_register],
            &catalog,
            compare.provenance.clone(),
        )
        .unwrap();
    } else {
        let instruction = SelectedInstructionId(
            function
                .instructions_and_terminators()
                .map(|inst| inst.id.0)
                .max()
                .unwrap()
                + 1,
        );
        let compare = &function.blocks[0].instructions[0];
        let setup = build_inst(
            instruction,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    limit_value,
                )
                .expect("selected immediate fits 64 bits"),
            },
            constraints.materialize_i64,
            &[compare.operands[1].virtual_register],
            &catalog,
            compare.provenance.clone(),
        )
        .unwrap();
        function.blocks[0].instructions.insert(0, setup);
    }
    let before = function.clone();
    vectorize_scalar_loops_with_policy(
        &mut function,
        Some(&structural),
        enabled,
        enabled,
        true,
        &constraints,
        &catalog,
    )
    .unwrap();
    if let Some(expected) = expected {
        verify_selected_function_invariants_with_scratch(
            &function,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
        assert!(has_instruction(&function, |kind| kind == expected));
        let body = packed_body(&function);
        let shift = match kind {
            TestLoopKind::U8Add => 0,
            TestLoopKind::I16Add => 1,
            TestLoopKind::I32Mul
            | TestLoopKind::I32Copy
            | TestLoopKind::TruncatedCopy
            | TestLoopKind::F32Add
            | TestLoopKind::AliasingDstSrc
            | TestLoopKind::RecurrenceSubOne
            | TestLoopKind::NonUnitStride
            | TestLoopKind::CallInsideBody => 2,
        };
        let lanes = 16 >> shift;
        if limit < 2 * lanes {
            assert!(!has_instruction(&function, |kind| matches!(
                kind,
                SelectedInstructionKind::PackedLoad128Pair { .. }
                    | SelectedInstructionKind::PackedStore128Pair { .. }
            )));
        }
        if shift != 0 && limit >= 2 * lanes && limit <= u64::MAX >> shift {
            let cutoff = (limit - lanes + 1) << shift;
            let compare = body.instructions.last().unwrap();
            if cutoff <= 4095 {
                assert_eq!(
                    compare.kind,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: selected_instructions::SelectedInt64Immediate::unsigned(cutoff),
                    }
                );
            } else {
                let bound = compare.operands[1].virtual_register;
                assert!(function.instructions().any(|instruction| instruction.kind
                    == SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(cutoff)
                    }
                    && instruction.vreg_defs().eq([bound])));
            }
            assert_byte_induction(&function, shift);
        } else {
            assert!(!has_instruction(&function, |kind| matches!(
                kind,
                SelectedInstructionKind::ShiftRightU64Immediate { .. }
            )));
        }
        match &body.terminator {
            SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            } => {
                assert_eq!(when_less.block, body.id);
                assert_ne!(when_not_less.block, body.id);
            }
            SelectedTerminator::Jump { successor, .. } => assert_ne!(successor.block, body.id),
            SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::PrivilegeExit { .. }
            | SelectedTerminator::HostedExitProcess { .. }
            | SelectedTerminator::ConditionalBranch { .. }
            | SelectedTerminator::ConditionalBranchZero { .. }
            | SelectedTerminator::ConditionalBranchI64LessThan { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
            | SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
            | SelectedTerminator::Return { .. }
            | SelectedTerminator::TailCall { .. } => {
                panic!("the vector loop must take its backedge and fall through to the tail")
            }
        }
    } else {
        assert_eq!(function, before);
    }
}

#[test]
fn literal_bounds_require_at_least_one_complete_vector() {
    for (kind, lanes, expected) in [
        (
            TestLoopKind::U8Add,
            16,
            SelectedInstructionKind::PackedAddU8x16Reg,
        ),
        (
            TestLoopKind::I16Add,
            8,
            SelectedInstructionKind::PackedAddI16x8Reg,
        ),
        (
            TestLoopKind::I32Mul,
            4,
            SelectedInstructionKind::PackedMulI32x4Reg,
        ),
        (
            TestLoopKind::F32Add,
            4,
            SelectedInstructionKind::PackedAddF32x4Reg,
        ),
    ] {
        check_constant_loop(kind, lanes - 1, true, None);
        for limit in [
            lanes,
            lanes + 1,
            2 * lanes - 1,
            2 * lanes,
            256,
            4095,
            4096,
            8192,
            u64::MAX >> 2,
            (u64::MAX >> 2) + 1,
            u64::MAX >> 1,
            (u64::MAX >> 1) + 1,
            u64::MAX,
        ] {
            check_constant_loop(kind, limit, true, Some(expected));
        }
    }
}

#[test]
fn fixed_identity_copies_respect_the_vector_copy_policy() {
    check_constant_loop(
        TestLoopKind::I32Copy,
        8,
        true,
        Some(SelectedInstructionKind::PackedStore128Indexed {
            byte_offset: 0,
            scale: 1,
        }),
    );
    let (mut function, structural, constraints, catalog) =
        build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Copy);
    let before = function.clone();
    vectorize_scalar_loops_with_policy(
        &mut function,
        Some(&structural),
        true,
        false,
        false,
        &constraints,
        &catalog,
    )
    .unwrap();
    assert_eq!(function, before);
}

fn conversion_targets() -> impl Iterator<Item = (NativeTarget, LoopIsa)> {
    use target::{TargetProfile, X86FeatureSet, X86TargetFeature};
    let profiles = [
        TargetProfile::LinuxX64,
        TargetProfile::MacosX64,
        TargetProfile::WindowsX64,
    ];
    std::iter::once((NativeTarget::macos_arm64(), LoopIsa::Neon)).chain(
        profiles.into_iter().flat_map(|profile| {
            [X86TargetFeature::Sse4_1, X86TargetFeature::Avx2].map(|feature| {
                (
                    profile.native_target(),
                    LoopIsa::for_target(Some(profile), X86FeatureSet::from_feature(feature)),
                )
            })
        }),
    )
}

#[test]
fn narrowing_shares_one_index_and_requires_a_proved_shift_and_distinct_parameters() {
    for (target, isa) in conversion_targets() {
        check_narrowing(target, isa);
    }
}

fn check_narrowing(target: NativeTarget, isa: LoopIsa) {
    use SelectedInstructionKind as Kind;
    let (mut original, structural, constraints, catalog) =
        build_loop_fixture(target, TestLoopKind::TruncatedCopy);
    let keys = &constraints;
    let destination = VirtualRegisterId(0);
    let source = VirtualRegisterId(1);
    let limit = VirtualRegisterId(3);
    let index = VirtualRegisterId(4);
    let count = VirtualRegisterId(5);
    let loaded = VirtualRegisterId(6);
    let shifted = VirtualRegisterId(7);
    let next = VirtualRegisterId(8);
    let provenance = original.blocks[0].instructions[0].provenance.clone();
    let make = |id, kind, key, operands: &[VirtualRegisterId]| {
        build_inst(
            SelectedInstructionId(id),
            kind,
            key,
            operands,
            &catalog,
            provenance.clone(),
        )
        .unwrap()
    };
    let mut entry = original.blocks[1].clone();
    entry.id = SelectedBlockId(3);
    let SelectedTerminator::Jump {
        instruction,
        successor,
    } = &mut entry.terminator
    else {
        unreachable!()
    };
    successor.bindings.clear();
    instruction.id = SelectedInstructionId(100);
    entry.instructions = vec![make(
        101,
        Kind::BitwiseAndI64Mask { width: 5 },
        keys.extend_integer_word,
        &[limit, count],
    )];
    original.entry_block = entry.id;
    original.blocks.push(entry);
    original.virtual_registers.truncate(9);
    for (register, instruction, operand) in [
        (count, 101, 1),
        (loaded, 102, 2),
        (shifted, 103, 2),
        (next, 105, 1),
    ] {
        original.virtual_registers[register.0 as usize].origin =
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(instruction),
                operand,
            };
    }
    let body = &mut original.blocks[1];
    body.instructions = vec![
        make(
            102,
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 4,
                scale: 4,
                signed: true,
            },
            keys.load_indexed.unwrap(),
            &[source, index, loaded],
        ),
        make(
            103,
            Kind::WrappingShiftLeftI64,
            keys.shift_i64,
            &[loaded, count, shifted],
        ),
        make(
            104,
            Kind::StoreIndexed {
                byte_offset: 0,
                byte_size: 2,
                scale: 2,
            },
            keys.store_indexed.unwrap(),
            &[destination, index, shifted],
        ),
        make(
            105,
            Kind::WrappingAddI64Immediate { offset: 1 },
            keys.add_i64_immediate,
            &[index, next],
        ),
    ];
    let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
        unreachable!()
    };
    successor.bindings[0].transport = SelectedValueTransport::Registers {
        parameter: index,
        argument: next,
    };
    original.memory_accesses[0].instruction = SelectedInstructionId(102);
    original.memory_accesses[1].instruction = SelectedInstructionId(104);
    original.memory_accesses[1].byte_count = 2;
    // Deliberately stale inlined place numbers cannot prove alias freedom.
    original.memory_accesses[0].place = PlaceId::new(1).unwrap();
    original.memory_accesses[1].place = PlaceId::new(2).unwrap();

    let run = |function: &mut SelectedFunction, available: &SelectedConstraintKeys| {
        vectorize_scalar_loops(
            function,
            Some(&structural),
            LoopPass::PromotedConversions { isa },
            target,
            available,
            &catalog,
        )
        .unwrap();
    };
    let mut packed = original.clone();
    run(&mut packed, &constraints);
    verify_selected_function_invariants_with_scratch(&packed, &mut SelectedInvariantScratch::new())
        .unwrap();
    let x86 = matches!(isa, LoopIsa::X86(_));
    let wide =
        matches!(isa, LoopIsa::X86(features) if features.contains(target::X86TargetFeature::Avx2));
    let shift = if x86 {
        Kind::PackedShiftLeftUniformI16x8Reg
    } else {
        Kind::PackedShiftLanesI16x8Reg
    };
    let body = packed
        .blocks
        .iter()
        .find(|block| block.instructions.iter().any(|inst| inst.kind == shift))
        .unwrap();
    assert_eq!(packed.blocks[1], original.blocks[1]);
    let load = &body.instructions[0];
    let (shift_index, width) = if wide {
        assert_eq!(
            load.kind,
            Kind::PackedLoad256Indexed {
                byte_offset: 0,
                scale: 4
            }
        );
        assert_eq!(
            body.instructions[1].kind,
            Kind::PackedSllI32x8Reg { count: 16 }
        );
        assert_eq!(
            body.instructions[2].kind,
            Kind::PackedSraI32x8Reg { count: 16 }
        );
        assert_eq!(body.instructions[3].kind, Kind::PackedPackI32x8ToI16x16Reg);
        assert_eq!(body.instructions[4].kind, Kind::PackedExtractLow128Of256Reg);
        (5, 32)
    } else {
        assert_eq!(
            load.kind,
            Kind::PackedLoad128Indexed {
                byte_offset: 0,
                scale: if x86 { 4 } else { 16 }
            }
        );
        assert_eq!(
            body.instructions[1].kind,
            Kind::PackedNarrowI32x4ToI16x4WrappingReg
        );
        (2, 16)
    };
    let shifted = &body.instructions[shift_index];
    assert_eq!(shifted.kind, shift);
    if x86 {
        let amount = shifted.operands[1].virtual_register;
        assert!(packed.instructions().any(|instruction| instruction.kind
            == Kind::PackedFromGpr64ZeroExtend
            && instruction.vreg_uses().eq([count])
            && instruction.vreg_defs().eq([amount])));
        assert_eq!(load.operands[1].virtual_register, index);
    }
    let store = &body.instructions[shift_index + 1];
    assert_eq!(
        store.kind,
        if wide {
            Kind::PackedStore128Indexed {
                byte_offset: 0,
                scale: 2,
            }
        } else {
            Kind::PackedStore64Indexed {
                byte_offset: 0,
                scale: if x86 { 2 } else { 8 },
            }
        }
    );
    assert_eq!(
        load.operands[1].virtual_register,
        store.operands[1].virtual_register
    );
    for (instruction, place, width) in [(load, 2, width), (store, 1, width / 2)] {
        let access = packed
            .memory_accesses
            .iter()
            .find(|access| access.instruction == instruction.id)
            .unwrap();
        assert_eq!(
            (access.place, access.byte_count),
            (PlaceId::new(place).unwrap(), width)
        );
    }
    let unchanged = |mut function: SelectedFunction, available: &SelectedConstraintKeys| {
        let before = function.clone();
        run(&mut function, available);
        assert_eq!(function, before);
    };
    let mut alias = original.clone();
    alias.blocks[1].instructions[0].operands[0].virtual_register = destination;
    unchanged(alias, &constraints);
    let mut stale = original.clone();
    // A second assignment outside the loop means the declared parameter
    // alone no longer justifies independent read and write addresses.
    stale.blocks[2].instructions.push(make(
        106,
        Kind::CopyI64,
        keys.copy_i64,
        &[destination, source],
    ));
    unchanged(stale, &constraints);
    let mut transferred = original.clone();
    let SelectedTerminator::Jump { successor, .. } = &mut transferred.blocks[1].terminator else {
        unreachable!()
    };
    let mut binding = successor.bindings[0].clone();
    binding.transport = SelectedValueTransport::Registers {
        parameter: source,
        argument: destination,
    };
    successor.bindings.push(binding);
    unchanged(transferred, &constraints);

    let mut body_mask = original.clone();
    let mask = body_mask.blocks[3].instructions.remove(0);
    body_mask.blocks[1].instructions.insert(1, mask);
    run(&mut body_mask, &constraints);
    assert!(has_instruction(&body_mask, |kind| kind == shift));
    if x86 {
        let count_move = body_mask
            .instructions()
            .find(|instruction| instruction.kind == Kind::PackedFromGpr64ZeroExtend)
            .unwrap();
        let masked = count_move.operands[0].virtual_register;
        assert!(body_mask.instructions().any(|instruction| instruction.kind
            == Kind::BitwiseAndI64Mask { width: 5 }
            && instruction.vreg_uses().eq([limit])
            && instruction.vreg_defs().eq([masked])));
    }
    for mask_in_body in [false, true] {
        let mut copy = original.clone();
        let register = &copy.virtual_registers[count.0 as usize];
        let (class, scalar_type) = (register.class, register.scalar_type);
        let pinned =
            push_vreg(&mut copy, class, scalar_type, SelectedInstructionId(106), 1).unwrap();
        copy.blocks[1].instructions[1].operands[1].virtual_register = pinned;
        copy.blocks[1]
            .instructions
            .insert(1, make(106, Kind::CopyI64, keys.copy_i64, &[count, pinned]));
        if mask_in_body {
            let mask = copy.blocks[3].instructions.remove(0);
            copy.blocks[1].instructions.insert(1, mask);
        }
        let mut wrong_mask = copy.clone();
        let mask = wrong_mask
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.instructions)
            .find(|instruction| instruction.id == SelectedInstructionId(101))
            .unwrap();
        mask.kind = Kind::BitwiseAndI64Mask { width: 4 };
        unchanged(wrong_mask, &constraints);
        run(&mut copy, &constraints);
        assert!(has_instruction(&copy, |kind| kind == shift));
    }
    let mut varying = original.clone();
    varying.blocks[1].instructions[1].operands[1].virtual_register = index;
    unchanged(varying, &constraints);
    let mut unmasked = original.clone();
    unmasked.blocks[1].instructions[1].operands[1].virtual_register = limit;
    unchanged(unmasked, &constraints);
    let mut unavailable = constraints.clone();
    unavailable.packed_store64_indexed = None;
    unchanged(original.clone(), &unavailable);
    let mut unavailable = constraints.clone();
    unavailable.packed_narrow_i32x4_to_i16x4_wrapping_reg = None;
    unchanged(original, &unavailable);
}

#[test]
fn signed_field_maps_need_two_disjoint_bounded_ranges_and_packed_shifts() {
    for (target, isa) in conversion_targets() {
        check_signed_fields(target, isa);
    }
}

fn check_signed_fields(target: NativeTarget, isa: LoopIsa) {
    use SelectedInstructionKind as Kind;
    let (mut original, structural, constraints, catalog) =
        build_loop_fixture(target, TestLoopKind::TruncatedCopy);
    let projected = VirtualRegisterId(1);
    let root = VirtualRegisterId(0);
    let place = PlaceId::new(1).unwrap();
    let index = ValueId::new(2).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]);
    let source_offset = 12;
    let end = 19;
    let adjacent = source_offset + 4 * end;

    // The simplifier puts the read field's projection before the loop
    // and keeps the write displacement on the scalar store.
    let mut entry = original.blocks[1].clone();
    entry.id = SelectedBlockId(3);
    let SelectedTerminator::Jump {
        instruction,
        successor,
    } = &mut entry.terminator
    else {
        unreachable!()
    };
    successor.bindings.clear();
    instruction.id = SelectedInstructionId(101);
    let address = SelectedInstructionId(100);
    entry.instructions = vec![
        build_inst(
            address,
            Kind::AddressOffset {
                byte_offset: source_offset,
            },
            constraints.address_offset.unwrap(),
            &[root, projected],
            &catalog,
            instruction.provenance.clone(),
        )
        .unwrap(),
    ];
    original.virtual_registers[1].origin = VirtualRegisterOrigin::AbiTransport {
        instruction: address,
        place,
        byte_offset: source_offset,
    };
    original.entry_block = entry.id;
    original.blocks.push(entry);
    let compare = &mut original.blocks[0].instructions[0];
    *compare = build_inst(
        compare.id,
        Kind::CompareI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::unsigned(end.into()),
        },
        constraints.compare_i64_immediate,
        &[VirtualRegisterId(4)],
        &catalog,
        compare.provenance.clone(),
    )
    .unwrap();
    original.blocks[0].origin = SelectedBlockOrigin::Operation {
        source: BlockId::new(1).unwrap(),
        operation: OperationId::new(1).unwrap(),
    };
    let read = &mut original.memory_accesses[0];
    read.byte_offset = source_offset;
    read.place = place;
    read.role = SelectedMemoryAccessRole::ReadIndexedPrimitive {
        index,
        stride: 4,
        extent: Some(u64::from(end)),
        obligation,
        accepted_fact,
    };
    if matches!(isa, LoopIsa::X86(_)) {
        // The x86 address fold absorbs the write-side shift and add
        // into the scalar SIB address before the conversion pass.
        let body = &mut original.blocks[1].instructions;
        let position = body
            .iter()
            .position(|instruction| matches!(instruction.kind, Kind::Store { .. }))
            .unwrap();
        let store = &body[position];
        let indexed = build_inst(
            store.id,
            Kind::StoreIndexed {
                byte_offset: 0,
                byte_size: 4,
                scale: 4,
            },
            constraints.store_indexed.unwrap(),
            &[
                root,
                VirtualRegisterId(4),
                store.operands[1].virtual_register,
            ],
            &catalog,
            store.provenance.clone(),
        )
        .unwrap();
        body.splice(position - 2..=position, [indexed]);
    }
    for (conversion, displacement, capacity, shift_available, expected) in [
        (Kind::SignExtendI16, adjacent, end, true, Some(16)),
        (Kind::SignExtendI8, adjacent + 8, end, true, Some(24)),
        (Kind::SignExtendI16, adjacent - 1, end, true, None),
        (Kind::SignExtendI16, adjacent, end - 1, true, None),
        (Kind::SignExtendI16, adjacent, end, false, None),
        (Kind::ZeroExtendU8, adjacent, end, true, None),
    ] {
        let mut function = original.clone();
        let mut available = constraints.clone();
        if !shift_available {
            available.packed_shift_right_i32x4_reg = None;
        }
        for instruction in &mut function.blocks[1].instructions {
            // Subset dispatch over the 600+ variant ISA `SelectedInstructionKind` catalog in test mutation.
            #[allow(clippy::wildcard_enum_match_arm)]
            match &mut instruction.kind {
                Kind::ZeroExtendU8 => instruction.kind = conversion,
                Kind::Store { byte_offset, .. } => *byte_offset = displacement,
                Kind::StoreIndexed { byte_offset, .. } => {
                    *byte_offset = displacement.try_into().unwrap()
                }
                _ => {}
            }
        }
        let write = &mut function.memory_accesses[1];
        write.byte_offset = displacement;
        write.role = SelectedMemoryAccessRole::WriteIndexedPrimitive {
            index,
            value: ValueId::new(3).unwrap(),
            stride: 4,
            extent: Some(u64::from(capacity)),
            obligation,
            accepted_fact,
        };
        let before = function.clone();
        vectorize_scalar_loops(
            &mut function,
            Some(&structural),
            LoopPass::PromotedConversions { isa },
            target,
            &available,
            &catalog,
        )
        .unwrap();
        if let Some(count) = expected {
            verify_selected_function_invariants_with_scratch(
                &function,
                &mut SelectedInvariantScratch::new(),
            )
            .unwrap();
            assert_eq!(function.blocks[1], before.blocks[1]);
            let wide = matches!(isa, LoopIsa::X86(features) if features.contains(target::X86TargetFeature::Avx2));
            let body = if wide {
                function
                    .blocks
                    .iter()
                    .find(|block| {
                        block.instructions.iter().any(|instruction| {
                            matches!(instruction.kind, Kind::PackedStore256Indexed { .. })
                        })
                    })
                    .unwrap()
            } else {
                packed_body(&function)
            };
            let (left, right) = if wide {
                (
                    Kind::PackedSllI32x8Reg { count },
                    Kind::PackedSraI32x8Reg { count },
                )
            } else {
                (
                    Kind::PackedShiftLeftU32x4Reg { count },
                    Kind::PackedShiftRightArithmeticI32x4Reg { count },
                )
            };
            assert_eq!(body.instructions[1].kind, left);
            assert_eq!(body.instructions[2].kind, right);
            if isa == LoopIsa::Neon {
                assert_byte_induction(&function, 2);
            } else {
                assert!(matches!(
                    body.instructions[0].kind,
                    Kind::PackedLoad128Indexed {
                        scale: 4,
                        byte_offset: 0
                    } | Kind::PackedLoad256Indexed {
                        scale: 4,
                        byte_offset: 0
                    }
                ));
                let store = &body.instructions[3];
                let byte_offset = displacement.try_into().unwrap();
                assert_eq!(
                    store.kind,
                    if wide {
                        Kind::PackedStore256Indexed {
                            scale: 4,
                            byte_offset,
                        }
                    } else {
                        Kind::PackedStore128Indexed {
                            scale: 4,
                            byte_offset,
                        }
                    }
                );
                assert_eq!(store.operands[0].virtual_register, root);
                assert_eq!(store.operands[1].virtual_register, VirtualRegisterId(4));
            }
            assert_eq!(
                function
                    .memory_access(body.instructions[0].id)
                    .unwrap()
                    .byte_offset,
                source_offset
            );
            assert_eq!(
                function
                    .memory_access(body.instructions[3].id)
                    .unwrap()
                    .byte_offset,
                displacement
            );
            assert!(has_instruction(&function, |kind| kind == conversion));
        } else {
            assert_eq!(function, before);
        }
    }
}

#[test]
fn literal_bounds_keep_safety_and_target_checks() {
    for kind in [
        TestLoopKind::AliasingDstSrc,
        TestLoopKind::RecurrenceSubOne,
        TestLoopKind::NonUnitStride,
        TestLoopKind::CallInsideBody,
    ] {
        check_constant_loop(kind, 32, true, None);
    }
    check_constant_loop(TestLoopKind::U8Add, 32, false, None);
    check_constant_loop(TestLoopKind::TruncatedCopy, 32, true, None);
}

#[test]
fn small_map_rehashes_and_overwrites_past_inline_limit() {
    let mut map: SmallMap<u64, u64> = SmallMap::new();
    for step in (1u64..=36).rev() {
        map.insert(step * 13, step);
        map.insert(step * 13, step + 100);
    }
    assert!(map.entries.is_promoted());
    assert_eq!(map.entries.len(), 36);
    for step in 1u64..=36 {
        assert_eq!(map.get(&(step * 13)), Some(&(step + 100)));
    }
    assert_eq!(map.get(&9999), None);
}

#[test]
fn map_loop_rejects_boundary_settlements_and_escaping_exit_edge_arguments() {
    let target = NativeTarget::macos_arm64();
    let (base_fn, structural, constraints, catalog) =
        build_loop_fixture(target, TestLoopKind::U8Add);
    let pass = LoopPass::Selection {
        isa: LoopIsa::Neon,
        allow_vector128_copy: false,
    };

    // Control: the unmodified U8Add loop vectorizes cleanly.
    let mut control = base_fn.clone();
    vectorize_scalar_loops(
        &mut control,
        Some(&structural),
        pass,
        target,
        &constraints,
        &catalog,
    )
    .unwrap();
    assert_ne!(control, base_fn, "control U8Add loop must vectorize");

    // 1. A boundary settlement anchored in the loop body must block vectorization.
    let mut with_settlement = base_fn.clone();
    let body_block_id = with_settlement.blocks[1].id;
    with_settlement
        .boundary_settlements
        .push(selected_instructions::SelectedBoundarySettlement {
            block: body_block_id,
            instruction_index: 0,
            settlement:
                selected_instructions::SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                    operation: OperationId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
        });
    let before_settlement = with_settlement.clone();
    vectorize_scalar_loops(
        &mut with_settlement,
        Some(&structural),
        pass,
        target,
        &constraints,
        &catalog,
    )
    .unwrap();
    assert_eq!(with_settlement, before_settlement);

    // 2. An escaping loop-defined temporary on a non-loop outgoing edge must block vectorization.
    let mut with_escape = base_fn;
    let loop_temp = with_escape.blocks[1]
        .instructions
        .iter()
        .find_map(|inst| inst.vreg_defs().next())
        .expect("loop body defines a temporary");
    let SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. } =
        &mut with_escape.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchU64LessThan header terminator");
    };
    when_not_less
        .bindings
        .push(selected_instructions::SelectedValueBinding {
            semantic: target_vocabulary::ValueBinding {
                parameter: ValueId::new(99).unwrap(),
                argument: ValueId::new(98).unwrap(),
                scalar_type: ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
            },
            transport: SelectedValueTransport::Registers {
                argument: loop_temp,
                parameter: VirtualRegisterId(0),
            },
        });
    let before_escape = with_escape.clone();
    vectorize_scalar_loops(
        &mut with_escape,
        Some(&structural),
        pass,
        target,
        &constraints,
        &catalog,
    )
    .unwrap();
    assert_eq!(with_escape, before_escape);
}
