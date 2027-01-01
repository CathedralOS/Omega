// Selects legalized scalar, F/D floating-point, and aggregate/slice operations
// into symbolic RV64GC instructions and dual-bank register-allocation graphs.
//
// For each function we run three passes over the legalized IR:
//   1. Partition all `ValueId`s into integer (`x`) vs. float (`fpr64`) banks
//      so register allocation colors the two register files independently.
//   2. Reserve frame slots (`locals` + `local_layouts`) for structural
//      parameters, block structural parameters, local places, and an optional
//      `sret` pointer slot (`a0`), rounding 1..=8-byte owned slots up to 8
//      bytes so word-sized `LoadLocal`/`StoreLocal` transfers stay in bounds.
//   3. Emit the prologue (`Enter`, `sret` save, parameter unpacking) and each
//      block's instructions/terminators, allocating parallel-copy staging
//      slots on demand only when an edge has >1 non-identity scalar binding.

// Scope boundary: `linux_riscv64` selection admits LP64D functions over
// Boolean, 1..=64-bit integer, and f32/f64 values, a parameterless unit entry
// with no installations, direct callees, and Linux `write`/`exit`/`exit_group`
// syscalls; indirect calls, callbacks, and suspensions fail closed.

mod calls;
mod float;
mod integer;
mod structural;
mod vector;

use super::{
    A0, A7, Access, Alu, Block, Condition, FA0, FP, FT0, FloatBinaryOp, FloatCompareOp,
    FloatConvertOp, FloatMoveOp, FloatPrecision, Function, Label, MachineId, Operation, Register,
    Register::{Fixed, FixedFloat, Parameter, Value},
    RoundingMode, SP, Selected, VectorBinaryOp, VectorElementWidth, VectorTailPolicy, ZERO,
};
use allocation::{ScalarBlock, ScalarInstruction};
use calling_conventions::{
    CallingPolicy,
    terminal_layout::{StructuralLayoutResolver, StructuralLayouts},
};
use legalized_operations::{
    LegalizedScalarInstructionKind as Kind, LegalizedScalarReturnValue as Returned,
    LegalizedScalarSuccessor, LegalizedScalarTerminator as Terminator, LegalizedSlab,
    native_geometry::NativeRow,
};
use semantic_vocabulary::{ClosedScalarType, IntegerSign, PlaceId, StructuralTypeId, ValueId};
use target_vocabulary::{
    BoundaryExecutionBinding, CompilerBuiltinExecution, ExternalCompletionBinding,
};

const NONE: Register = Fixed(ZERO);
const TEMP: Register = Fixed(5); // t0
const SECOND: Register = Fixed(6); // t1
const THIRD: Register = Fixed(7); // t2
const AUX: Register = Fixed(16); // a6 (leaf helpers only, never across call arg setup)
const AUX2: Register = Fixed(17); // a7 (leaf helpers only, never across call arg setup)

const F_TEMP0: Register = FixedFloat(FT0);

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PlaceKind {
    /// Frame slot holds the raw value bytes directly (`AddressLocal(slot)`).
    Owned,
    /// Frame slot is an 8-byte pointer to caller/borrowed storage (`LoadLocal(slot)`).
    IndirectPointer,
}

#[derive(Clone, Copy, Debug)]
struct LocalSlot {
    place: PlaceId,
    slot_index: usize, // Index into `Selector::local_layouts`.
    byte_size: u32,    // Logical value size (0 for zero-sized locals).
    alignment: u32,    // Minimum 1; owned slots align to at least 8 in the frame.
    kind: PlaceKind,   // Direct frame bytes vs. 8-byte pointer to caller storage.
    structural_type: Option<StructuralTypeId>, // Needed for path projection and view-descriptor detection.
}

pub(super) struct Selector<'a> {
    machine: MachineId,
    code: Vec<Selected>, // Scratch buffer drained into `prologue` or each `Block::code`.
    /// Sorted by `PlaceId`.
    locals: Vec<LocalSlot>,
    /// Frame `(byte_size, alignment)` for each local slot (user places + sret + parallel staging).
    local_layouts: Vec<(u64, u64)>,
    /// Optional 8-byte frame slot holding the incoming `a0` indirect-return (`sret`) pointer.
    sret_slot: Option<usize>,
    /// Parallel-copy staging slots allocated on demand (word-sized or byte-sized).
    parallel_scalar_slots: Vec<usize>, // Reused across edges; grown monotonically as needed.
    parallel_structural_slots: Vec<(u32, usize)>, // `(byte_size, slot_index)` reused for structural edge copies.
    /// Sorted list of `ValueId`s that live in the floating-point register bank (`fpr64`).
    float_values: Vec<ValueId>,
    /// Sorted list of `(ValueId, ClosedScalarType)` for operand type queries.
    value_types: Vec<(ValueId, ClosedScalarType)>,
    resolver: Option<StructuralLayoutResolver<'a>>,
    layouts: Option<StructuralLayouts<'a>>,
    data: &'a mut Vec<Vec<u8>>, // Range-local interned `.rodata` byte blobs.
    label_count: usize,         // Monotonic counter for `Label::Local(machine, id)`.
}

pub(super) fn validate(plan: &legalized_operations::LegalizedOperationPlan) -> Result<(), String> {
    let entry = plan
        .entry_function()
        .map(legalized_operations::LegalizedSlab::header)
        .ok_or("missing RISC-V entry")?;
    if plan.target != target::NativeTarget::linux_riscv64()
        || !plan.installation_operations.is_empty()
        || !entry.call_plan.parameters.is_empty()
        || entry.call_plan.result.is_some()
    {
        return Err(
            "linux_riscv64 requires a parameterless unit entry without installations".into(),
        );
    }
    Ok(())
}

fn is_float_type(value_type: ClosedScalarType) -> bool {
    matches!(value_type, ClosedScalarType::IeeeFloat(_))
}

const fn owned_local_slot_layout(byte_size: u32, alignment: u32) -> (u64, u64) {
    let align = if alignment > 8 { alignment as u64 } else { 8 };
    let bytes = if byte_size > 0 && byte_size <= 8 {
        8
    } else {
        byte_size as u64
    };
    (bytes, align)
}

fn is_trivial_edge(edge: &LegalizedScalarSuccessor) -> bool {
    edge.cleanup_calls.is_empty() && edge.structural_bindings.is_empty() && edge.bindings.is_empty()
}

impl<'a> Selector<'a> {
    pub(super) fn function(
        slab: &'a LegalizedSlab,
        data: &'a mut Vec<Vec<u8>>,
    ) -> Result<Function, String> {
        let function = slab.header();
        if function.call_plan.policy != CallingPolicy::RiscvLp64d {
            return Err("linux_riscv64 requires LP64D calling convention".into());
        }
        let mut supported = true;
        slab.visit_closed_types(|ty| {
            supported &= match ty {
                ClosedScalarType::UnsizedBoolean => true,
                ClosedScalarType::BooleanBits(width) => matches!(width.bytes(), 1 | 2 | 4 | 8),
                ClosedScalarType::Integer(integer) => (1..=64).contains(&integer.bits()),
                ClosedScalarType::IeeeFloat(_) | ClosedScalarType::Callable(_) => true,
            }
        });
        if !supported {
            return Err(
                "linux_riscv64 supports Boolean, 1..64 bit integer, and f32/f64 values".into(),
            );
        }

        let (resolver, layouts) = match function.structural.as_ref() {
            Some(contract) => {
                let declarations = contract.structural_types.as_slice();
                let inputs = contract.structural_types.storage_inputs();
                let resolver = StructuralLayoutResolver::with_storage_inputs(declarations, inputs)
                    .map_err(|error| {
                        format!("invalid RISC-V structural type catalog: {error:?}")
                    })?;
                let layouts = StructuralLayouts::with_storage_inputs(declarations, inputs)
                    .map_err(|error| format!("invalid RISC-V structural layouts: {error:?}"))?;
                (Some(resolver), Some(layouts))
            }
            None => (None, None),
        };

        // Collect all ValueId types so we partition integer vs float register banks accurately.
        let mut value_types: Vec<(ValueId, ClosedScalarType)> = Vec::new();
        for parameter in &function.parameters {
            value_types.push((parameter.value, parameter.scalar_type));
        }
        for (block_index, block) in function.blocks.iter().enumerate() {
            for parameter in &block.parameters {
                value_types.push((parameter.value, parameter.scalar_type));
            }
            for row in slab.rows(block_index).iter() {
                if let Some(result) = row.result {
                    value_types.push((result.value, result.scalar_type));
                }
            }
            if let Terminator::StructuralCase { cases, .. } = &block.terminator {
                for case in cases.iter() {
                    for payload in case.payloads.iter() {
                        value_types.push((payload.parameter.value, payload.parameter.scalar_type));
                    }
                }
            }
        }
        value_types.sort_unstable_by_key(|&(id, _)| id);
        value_types.dedup_by_key(|&mut (id, _)| id);
        let float_values: Vec<ValueId> = value_types
            .iter()
            .filter_map(|&(id, ty)| is_float_type(ty).then_some(id))
            .collect();

        // Discover all local & parameter structural/primitive places and allocate frame slots.
        let mut locals: Vec<LocalSlot> = Vec::new();
        let mut local_layouts: Vec<(u64, u64)> = Vec::new();
        let mut reserve_place =
            |place: PlaceId,
             byte_size: u32,
             alignment: u32,
             kind: PlaceKind,
             structural_type: Option<StructuralTypeId>| {
                if locals.iter().any(|slot| slot.place == place) {
                    return;
                }
                let slot_index = local_layouts.len();
                let (slot_bytes, slot_align) = match kind {
                    PlaceKind::Owned => {
                        // Primitive scalar locals reserve at least 8 bytes so LoadLocal/StoreLocal
                        // word transfers stay in bounds; larger aggregates keep their exact layout.
                        owned_local_slot_layout(byte_size, alignment)
                    }
                    PlaceKind::IndirectPointer => (8, 8),
                };
                local_layouts.push((slot_bytes, slot_align));
                locals.push(LocalSlot {
                    place,
                    slot_index,
                    byte_size,
                    alignment: alignment.max(1),
                    kind,
                    structural_type,
                });
            };

        // 1. Structural function parameters (owned & borrowed).
        if let Some(contract) = &function.structural {
            for param in contract.parameters.iter() {
                let shape = param.target.placement.shape;
                let is_indirect = matches!(
                    param.target.placement.locations.as_slice(),
                    [calling_conventions::ValueLocation::Indirect { .. }]
                );
                reserve_place(
                    param.semantic.place,
                    shape.byte_size,
                    u32::from(shape.alignment),
                    if is_indirect {
                        PlaceKind::IndirectPointer
                    } else {
                        PlaceKind::Owned
                    },
                    Some(param.semantic.structural_type),
                );
            }
        }

        // 2. Block structural parameters.
        for block in &function.blocks {
            for param in block.structural_parameters.iter() {
                let is_view_descriptor = matches!(
                    resolver
                        .as_ref()
                        .and_then(|resolver| resolver.declaration(param.structural_type).ok())
                        .map(|declaration| &declaration.shape),
                    Some(
                        terminal_psi::StructuralTypeShape::ElementView { .. }
                            | terminal_psi::StructuralTypeShape::ByteSequence(
                                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                                    | terminal_psi::ByteSequenceCarrier::BoundedView { .. }
                            )
                    )
                );
                let shape = if is_view_descriptor {
                    calling_conventions::ValueShape::integer(16, 8)
                } else {
                    resolver
                        .as_ref()
                        .and_then(|resolver| resolver.shape(param.structural_type).ok())
                        .unwrap_or_else(|| calling_conventions::ValueShape::integer(8, 8))
                };
                let kind = if matches!(
                    param.access,
                    terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow
                ) && !is_view_descriptor
                {
                    PlaceKind::IndirectPointer
                } else {
                    PlaceKind::Owned
                };
                reserve_place(
                    param.place,
                    shape.byte_size,
                    u32::from(shape.alignment),
                    kind,
                    Some(param.structural_type),
                );
            }
        }

        // 3. Local places established by instructions.
        for row in slab.instructions() {
            match row.kind().as_ref() {
                Kind::EstablishPrimitiveLocal { result, shape, .. } => {
                    reserve_place(
                        result.place,
                        shape.byte_size,
                        u32::from(shape.alignment),
                        PlaceKind::Owned,
                        Some(result.structural_type),
                    );
                }
                Kind::EstablishStructuralLocal { result, shape }
                | Kind::EstablishZeroedStructural { result, shape }
                | Kind::EstablishRecord { result, shape, .. }
                | Kind::EstablishStructuralArray { result, shape, .. }
                | Kind::EstablishReference { result, shape, .. }
                | Kind::EstablishAccessReference { result, shape, .. }
                | Kind::ElementViewFixedArray { result, shape, .. }
                | Kind::BorrowAt { result, shape, .. }
                | Kind::UpgradeMutability { result, shape, .. }
                | Kind::StructuralLeafCopy { result, shape, .. } => {
                    reserve_place(
                        result.place,
                        shape.byte_size,
                        u32::from(shape.alignment),
                        PlaceKind::Owned,
                        Some(result.structural_type),
                    );
                }
                Kind::EstablishScalarArray {
                    result, storage, ..
                } => {
                    let shape = storage.shape();
                    reserve_place(
                        result.place,
                        shape.byte_size,
                        u32::from(shape.alignment),
                        PlaceKind::Owned,
                        Some(result.structural_type),
                    );
                }
                Kind::EstablishCase { result, layout, .. }
                | Kind::IeeeFloatClassify { result, layout, .. } => {
                    let shape = layout.shape;
                    reserve_place(
                        result.place,
                        shape.byte_size,
                        u32::from(shape.alignment),
                        PlaceKind::Owned,
                        Some(result.structural_type),
                    );
                }
                Kind::EstablishByteSequenceLiteral {
                    destination,
                    structural_type,
                    ..
                } => {
                    // Canonical 16-byte (ptr, len) descriptor pointing to .rodata.
                    reserve_place(
                        destination.id,
                        16,
                        8,
                        PlaceKind::Owned,
                        Some(structural_type.id),
                    );
                }
                Kind::EstablishTrivialAffineLocal {
                    place,
                    structural_type,
                } => {
                    reserve_place(place.id, 0, 1, PlaceKind::Owned, Some(structural_type.id));
                }
                Kind::ByteSequenceSubslice { result, .. }
                | Kind::EstablishElementView { result, .. }
                | Kind::ElementViewSubslice { result, .. } => {
                    reserve_place(
                        result.place,
                        16,
                        8,
                        PlaceKind::Owned,
                        Some(result.structural_type),
                    );
                }
                Kind::EstablishByteSequenceConcatenation { result, .. } => {
                    let shape = resolver
                        .as_ref()
                        .and_then(|resolver| resolver.shape(result.structural_type).ok())
                        .unwrap_or_else(|| calling_conventions::ValueShape::integer(16, 8));
                    reserve_place(
                        result.place,
                        shape.byte_size,
                        u32::from(shape.alignment),
                        PlaceKind::Owned,
                        Some(result.structural_type),
                    );
                }
                Kind::Call(call) => {
                    if let Some(structural_result) = &call.structural_result {
                        let shape = call
                            .result_placement
                            .as_ref()
                            .map(|placement| placement.shape)
                            .or_else(|| {
                                resolver.as_ref().and_then(|resolver| {
                                    resolver.shape(structural_result.structural_type).ok()
                                })
                            })
                            .unwrap_or_else(|| calling_conventions::ValueShape::integer(0, 1));
                        reserve_place(
                            structural_result.place,
                            shape.byte_size,
                            u32::from(shape.alignment),
                            PlaceKind::Owned,
                            Some(structural_result.structural_type),
                        );
                    }
                }
                Kind::InstallStaticInterrupt { .. }
                | Kind::StaticInterrupt { .. }
                | Kind::AccessLifecycle { .. }
                | Kind::EstablishActivationClaim { .. }
                | Kind::ReleaseActivationClaim { .. }
                | Kind::SplitActivationClaim { .. }
                | Kind::MergeActivationClaim { .. }
                | Kind::CoreResidentStore { .. }
                | Kind::CoreResidentLoad { .. }
                | Kind::CoreResidentProject { .. }
                | Kind::EstablishNativeCodeLayout { .. }
                | Kind::ProgramImageAddress { .. }
                | Kind::MachineAddress { .. }
                | Kind::ObserveStorageLocation { .. }
                | Kind::ActivateTaskRegister { .. }
                | Kind::ReloadSegmentDescriptors { .. }
                | Kind::ReadSegmentSelector { .. }
                | Kind::ReadTaskRegister { .. }
                | Kind::GlobalDescriptorTable { .. }
                | Kind::FxState { .. }
                | Kind::RegisterAccess { .. }
                | Kind::PortWrite { .. }
                | Kind::AccessorScalarAccess { .. }
                | Kind::AtomicFence { .. }
                | Kind::SelectMachine { .. }
                | Kind::FloatResultPolicy { .. }
                | Kind::AtomicAccess { .. }
                | Kind::IeeeFloatCompare { .. }
                | Kind::NearestIeeeFloatArithmetic { .. }
                | Kind::PackedIntegerUnary { .. }
                | Kind::PackedIntegerBinary { .. }
                | Kind::PackedFloatUnary { .. }
                | Kind::PackedFloatBinary { .. }
                | Kind::PackedIntegerTernary { .. }
                | Kind::PackedFloatTernary { .. }
                | Kind::ReleaseReference { .. }
                | Kind::PrimitiveLocalStore { .. }
                | Kind::PrimitiveScalarRead { .. }
                | Kind::StructuralScalarFieldRead { .. }
                | Kind::StructuralByteSequenceFieldRead { .. }
                | Kind::StructuralByteSequenceFieldLength { .. }
                | Kind::ByteSequenceStore { .. }
                | Kind::StructuralByteSequenceFieldStore { .. }
                | Kind::StructuralByteViewFieldStore { .. }
                | Kind::StructuralByteSequenceFieldByteStore { .. }
                | Kind::StructuralCaseMembership { .. }
                | Kind::StoreStructuralField { .. }
                | Kind::DecomposeStructuralValue { .. }
                | Kind::WriteOnlyPrimitiveStore { .. }
                | Kind::HostedWriteByteI32 { .. }
                | Kind::AlphaConsoleReadByte { .. }
                | Kind::AlphaConsoleWriteByte { .. }
                | Kind::StructuralScalarFieldStore { .. }
                | Kind::ByteSequenceWrite { .. }
                | Kind::ByteSequenceRead { .. }
                | Kind::ByteSequenceLength { .. }
                | Kind::ByteSequencePredicate { .. }
                | Kind::ByteSequenceEqual { .. }
                | Kind::ElementViewWrite { .. }
                | Kind::ElementViewRead { .. }
                | Kind::ElementViewLength { .. }
                | Kind::Constant(_)
                | Kind::WideIntegerConstant { .. }
                | Kind::BooleanNot { .. }
                | Kind::IntegerWiden { .. }
                | Kind::ScalarRepresentationView { .. }
                | Kind::ScalarSelect { .. }
                | Kind::ScalarClassify { .. }
                | Kind::ScalarDeclassify { .. }
                | Kind::IntegerExactCast { .. }
                | Kind::BoundarySettlement(_)
                | Kind::NormalizedForeignCall(_)
                | Kind::SaturatingBinary { .. }
                | Kind::TrappingBinary { .. }
                | Kind::TrappingConvert { .. }
                | Kind::WrappingRemainder { .. }
                | Kind::WrappingDivide { .. }
                | Kind::WrappingAdd { .. }
                | Kind::WrappingSubtract { .. }
                | Kind::WrappingMultiply { .. }
                | Kind::WrappingShiftLeft { .. }
                | Kind::WrappingShiftRight { .. }
                | Kind::ExactShiftLeft { .. }
                | Kind::ExactShiftRight { .. }
                | Kind::ExactBinary { .. }
                | Kind::BitwiseAnd { .. }
                | Kind::BitwiseOr { .. }
                | Kind::BitwiseXor { .. }
                | Kind::BitwiseNot { .. }
                | Kind::BitOp { .. }
                | Kind::Compare { .. } => {
                    if let Some(structural_result) = row.structural_result() {
                        let shape = resolver
                            .as_ref()
                            .and_then(|resolver| {
                                resolver.shape(structural_result.structural_type).ok()
                            })
                            .unwrap_or_else(|| calling_conventions::ValueShape::integer(8, 8));
                        reserve_place(
                            structural_result.place,
                            shape.byte_size,
                            u32::from(shape.alignment),
                            PlaceKind::Owned,
                            Some(structural_result.structural_type),
                        );
                    }
                }
            }
        }
        locals.sort_unstable_by_key(|slot| slot.place);

        // Reserve an 8-byte frame slot if this function returns an aggregate indirectly in `a0`.
        let sret_slot = function
            .call_plan
            .result
            .as_ref()
            .filter(|placement| {
                matches!(
                    placement.locations.as_slice(),
                    [calling_conventions::ValueLocation::Indirect { .. }]
                )
            })
            .map(|_| {
                let index = local_layouts.len();
                local_layouts.push((8, 8));
                index
            });

        let machine = function.machine;
        let mut selector = Selector {
            machine,
            code: Vec::new(),
            locals,
            local_layouts,
            sret_slot,
            parallel_scalar_slots: Vec::new(),
            parallel_structural_slots: Vec::new(),
            float_values,
            value_types,
            resolver,
            layouts,
            data,
            label_count: 0,
        };

        selector.simple(Operation::Label(Label::Function(machine)));
        selector.simple(Operation::Enter);
        if let Some(sret) = selector.sret_slot {
            selector.emit(Operation::StoreLocal(sret), NONE, NONE, Fixed(A0));
        }
        for parameter in &function.parameters {
            selector.parameter(parameter)?;
        }
        if let Some(contract) = &function.structural {
            for parameter in contract.parameters.iter() {
                selector.structural_parameter(parameter)?;
            }
        }
        if function
            .blocks
            .first()
            .is_none_or(|block| block.id != function.entry_block)
        {
            selector.simple(Operation::Jump(Label::Block(machine, function.entry_block)));
        }
        let prologue = std::mem::take(&mut selector.code);

        let body = legalized_operations::native_geometry::NativeBody::from_slab(slab);
        let rvv_loops = vector::detect_rvv_loops(&selector, &body);
        let mut blocks = Vec::with_capacity(function.blocks.len());
        for (block_index, block) in body.blocks.iter().enumerate() {
            if rvv_loops
                .iter()
                .any(|plan| plan.body_blocks.contains(&block.id))
            {
                continue;
            }
            let mut int_parameters = Vec::new();
            let mut float_parameters = Vec::new();
            if block.id == function.entry_block {
                for parameter in &function.parameters {
                    if selector.is_float_value(parameter.value) {
                        float_parameters.push(parameter.value);
                    } else {
                        int_parameters.push(parameter.value);
                    }
                }
            }
            for parameter in &block.parameters {
                if selector.is_float_value(parameter.value) {
                    float_parameters.push(parameter.value);
                } else {
                    int_parameters.push(parameter.value);
                }
            }
            selector.simple(Operation::Label(Label::Block(machine, block.id)));
            if let Some(plan) = rvv_loops.iter().find(|plan| plan.header_block == block.id) {
                selector.emit_rvv_loop(block, plan)?;
            } else {
                for row in slab.rows(block_index).iter() {
                    selector.operation(row)?;
                }
                selector.terminator(&block.terminator, function.call_plan.result.as_ref())?;
            }
            let code = std::mem::take(&mut selector.code);

            let mut int_allocation = ScalarBlock {
                source: block.id,
                parameters: int_parameters,
                instructions: Vec::new(),
                successors: Vec::new(),
            };
            let mut float_allocation = ScalarBlock {
                source: block.id,
                parameters: float_parameters,
                instructions: Vec::new(),
                successors: Vec::new(),
            };
            for instruction in &code {
                if let Operation::Jump(Label::Block(_, target))
                | Operation::Branch(_, Label::Block(_, target)) = instruction.operation
                    && !int_allocation.successors.contains(&target)
                {
                    int_allocation.successors.push(target);
                    float_allocation.successors.push(target);
                }
                let call = matches!(instruction.operation, Operation::Call(_) | Operation::Ecall);
                let mut int_reads = Vec::new();
                let mut float_reads = Vec::new();
                for operand in [instruction.left, instruction.right, instruction.third] {
                    if let Value(value) = operand {
                        if selector.is_float_value(value) {
                            float_reads.push(value);
                        } else {
                            int_reads.push(value);
                        }
                    }
                }
                let (int_write, float_write) = match instruction.destination {
                    Value(value) => {
                        if selector.is_float_value(value) {
                            (None, Some(value))
                        } else {
                            (Some(value), None)
                        }
                    }
                    Fixed(_) | FixedFloat(_) | Register::FixedVector(_) | Parameter(_) => {
                        (None, None)
                    }
                };
                if call || int_write.is_some() || !int_reads.is_empty() {
                    int_allocation.instructions.push(ScalarInstruction {
                        reads: int_reads,
                        write: int_write,
                        call,
                    });
                }
                if call || float_write.is_some() || !float_reads.is_empty() {
                    float_allocation.instructions.push(ScalarInstruction {
                        reads: float_reads,
                        write: float_write,
                        call,
                    });
                }
            }
            blocks.push(Block {
                int_allocation,
                float_allocation,
                code,
            });
        }
        Ok(Function {
            machine,
            local_layouts: selector.local_layouts,
            float_values: selector.float_values,
            prologue,
            blocks,
        })
    }

    pub(super) fn is_float_value(&self, value: ValueId) -> bool {
        !self.float_values.is_empty() && self.float_values.binary_search(&value).is_ok()
    }

    pub(super) fn value_type(&self, value: ValueId) -> Option<ClosedScalarType> {
        self.value_types
            .binary_search_by_key(&value, |&(id, _)| id)
            .ok()
            .map(|index| self.value_types[index].1)
    }

    fn local_slot(&self, place: PlaceId) -> Result<LocalSlot, String> {
        self.locals
            .binary_search_by_key(&place, |slot| slot.place)
            .map(|index| self.locals[index])
            .map_err(|_| format!("unsupported linux_riscv64 storage for {place:?}"))
    }

    pub(super) fn local(&self, place: PlaceId) -> Result<usize, String> {
        Ok(self.local_slot(place)?.slot_index)
    }

    pub(super) fn intern_data(&mut self, bytes: &[u8]) -> usize {
        if let Some(index) = self
            .data
            .iter()
            .position(|existing| existing.as_slice() == bytes)
        {
            return index;
        }
        let index = self.data.len();
        self.data.push(bytes.to_vec());
        index
    }

    fn ensure_parallel_scalar_slot(&mut self, position: usize) -> usize {
        while self.parallel_scalar_slots.len() <= position {
            let slot = self.local_layouts.len();
            self.local_layouts.push((8, 8));
            self.parallel_scalar_slots.push(slot);
        }
        self.parallel_scalar_slots[position]
    }

    fn ensure_parallel_structural_slot(
        &mut self,
        position: usize,
        byte_size: u32,
        alignment: u32,
    ) -> usize {
        let needed_bytes = u64::from(byte_size.max(8));
        let needed_align = u64::from(alignment.max(8));
        while self.parallel_structural_slots.len() <= position {
            let slot = self.local_layouts.len();
            self.local_layouts.push((needed_bytes, needed_align));
            self.parallel_structural_slots
                .push((byte_size.max(8), slot));
        }
        let (existing_size, slot) = self.parallel_structural_slots[position];
        if existing_size >= byte_size && self.local_layouts[slot].1 >= needed_align {
            return slot;
        }
        let new_slot = self.local_layouts.len();
        self.local_layouts.push((needed_bytes, needed_align));
        self.parallel_structural_slots[position] = (byte_size.max(8), new_slot);
        new_slot
    }

    fn alloc_temp_structural_slot(&mut self, byte_size: u32, alignment: u32) -> usize {
        self.ensure_parallel_structural_slot(0, byte_size, alignment)
    }

    pub(super) fn label(&mut self) -> Label {
        self.label_count += 1;
        Label::Local(self.machine, self.label_count)
    }

    pub(super) fn emit(
        &mut self,
        operation: Operation,
        destination: Register,
        left: Register,
        right: Register,
    ) {
        self.emit4(operation, destination, left, right, NONE);
    }

    pub(super) fn emit4(
        &mut self,
        operation: Operation,
        destination: Register,
        left: Register,
        right: Register,
        third: Register,
    ) {
        self.code.push(Selected {
            operation,
            destination,
            left,
            right,
            third,
        });
    }

    pub(super) fn simple(&mut self, operation: Operation) {
        self.emit(operation, NONE, NONE, NONE);
    }

    pub(super) fn unary(&mut self, operation: Operation, destination: Register, source: Register) {
        self.emit(operation, destination, source, NONE);
    }

    pub(super) fn copy(&mut self, destination: Register, source: Register) {
        self.unary(Operation::AddImmediate(0), destination, source);
    }

    pub(super) fn constant(&mut self, destination: Register, bits: i64) {
        self.unary(Operation::Constant(bits), destination, NONE);
    }

    fn operation(&mut self, instruction: NativeRow<'_>) -> Result<(), String> {
        let result = instruction.result;
        match instruction.kind().as_ref() {
            Kind::Call(call) => self.call(call, result)?,
            Kind::NormalizedForeignCall(call) => self.syscall(call, result)?,
            Kind::IeeeFloatCompare {
                comparison,
                format,
                left,
                right,
            } => {
                let result = result.ok_or("missing float compare result")?;
                self.float_compare(
                    Value(result.value),
                    *format,
                    *comparison,
                    Value(*left),
                    Value(*right),
                );
            }
            Kind::IeeeFloatClassify {
                format,
                argument,
                result: structural_result,
                ..
            } => {
                self.emit_float_classify_word(*format, Value(*argument), TEMP);
                let slot = self.local(structural_result.place)?;
                self.emit(Operation::StoreLocal(slot), NONE, NONE, TEMP);
            }
            Kind::FloatResultPolicy { format, policy } => {
                let result = result.ok_or("missing float result policy result")?;
                self.float_result_policy(*format, *policy, result)?;
            }
            Kind::NearestIeeeFloatArithmetic {
                realization,
                arguments,
                ..
            } => {
                let result = result.ok_or("missing float arithmetic result")?;
                self.nearest_float_arithmetic(*realization, arguments, result)?;
            }
            Kind::HostedWriteByteI32 {
                source,
                execution:
                    BoundaryExecutionBinding::CompilerBuiltin(
                        CompilerBuiltinExecution::HostedWriteByteI32,
                    ),
                ..
            } if result.is_none() => {
                self.unary(Operation::AddImmediate(-16), Fixed(SP), Fixed(SP));
                self.emit(
                    Operation::Store(Access::Byte, 0),
                    NONE,
                    Fixed(SP),
                    Value(*source),
                );
                self.constant(Fixed(A0), 1);
                self.copy(Fixed(A0 + 1), Fixed(SP));
                self.constant(Fixed(A0 + 2), 1);
                self.constant(Fixed(A7), 64);
                self.simple(Operation::Ecall);
                self.unary(Operation::AddImmediate(16), Fixed(SP), Fixed(SP));
            }
            kind @ Kind::InstallStaticInterrupt { .. }
            | kind @ Kind::StaticInterrupt { .. }
            | kind @ Kind::AccessLifecycle { .. }
            | kind @ Kind::EstablishActivationClaim { .. }
            | kind @ Kind::ReleaseActivationClaim { .. }
            | kind @ Kind::SplitActivationClaim { .. }
            | kind @ Kind::MergeActivationClaim { .. }
            | kind @ Kind::CoreResidentStore { .. }
            | kind @ Kind::CoreResidentLoad { .. }
            | kind @ Kind::CoreResidentProject { .. }
            | kind @ Kind::EstablishNativeCodeLayout { .. }
            | kind @ Kind::ProgramImageAddress { .. }
            | kind @ Kind::MachineAddress { .. }
            | kind @ Kind::ObserveStorageLocation { .. }
            | kind @ Kind::ActivateTaskRegister { .. }
            | kind @ Kind::ReloadSegmentDescriptors { .. }
            | kind @ Kind::ReadSegmentSelector { .. }
            | kind @ Kind::ReadTaskRegister { .. }
            | kind @ Kind::GlobalDescriptorTable { .. }
            | kind @ Kind::FxState { .. }
            | kind @ Kind::RegisterAccess { .. }
            | kind @ Kind::PortWrite { .. }
            | kind @ Kind::AccessorScalarAccess { .. }
            | kind @ Kind::AtomicFence { .. }
            | kind @ Kind::SelectMachine { .. }
            | kind @ Kind::AtomicAccess { .. }
            | kind @ Kind::EstablishByteSequenceConcatenation { .. }
            | kind @ Kind::PackedIntegerUnary { .. }
            | kind @ Kind::PackedIntegerBinary { .. }
            | kind @ Kind::PackedFloatUnary { .. }
            | kind @ Kind::PackedFloatBinary { .. }
            | kind @ Kind::PackedIntegerTernary { .. }
            | kind @ Kind::PackedFloatTernary { .. }
            | kind @ Kind::EstablishStructuralArray { .. }
            | kind @ Kind::EstablishScalarArray { .. }
            | kind @ Kind::EstablishRecord { .. }
            | kind @ Kind::EstablishZeroedStructural { .. }
            | kind @ Kind::EstablishStructuralLocal { .. }
            | kind @ Kind::EstablishCase { .. }
            | kind @ Kind::EstablishAccessReference { .. }
            | kind @ Kind::ElementViewFixedArray { .. }
            | kind @ Kind::BorrowAt { .. }
            | kind @ Kind::UpgradeMutability { .. }
            | kind @ Kind::EstablishReference { .. }
            | kind @ Kind::ReleaseReference { .. }
            | kind @ Kind::EstablishPrimitiveLocal { .. }
            | kind @ Kind::PrimitiveLocalStore { .. }
            | kind @ Kind::PrimitiveScalarRead { .. }
            | kind @ Kind::StructuralScalarFieldRead { .. }
            | kind @ Kind::StructuralByteSequenceFieldRead { .. }
            | kind @ Kind::StructuralByteSequenceFieldLength { .. }
            | kind @ Kind::ByteSequenceStore { .. }
            | kind @ Kind::StructuralByteSequenceFieldStore { .. }
            | kind @ Kind::StructuralByteViewFieldStore { .. }
            | kind @ Kind::StructuralByteSequenceFieldByteStore { .. }
            | kind @ Kind::StructuralCaseMembership { .. }
            | kind @ Kind::StructuralLeafCopy { .. }
            | kind @ Kind::StoreStructuralField { .. }
            | kind @ Kind::DecomposeStructuralValue { .. }
            | kind @ Kind::EstablishTrivialAffineLocal { .. }
            | kind @ Kind::WriteOnlyPrimitiveStore { .. }
            | kind @ Kind::HostedWriteByteI32 { .. }
            | kind @ Kind::AlphaConsoleReadByte { .. }
            | kind @ Kind::AlphaConsoleWriteByte { .. }
            | kind @ Kind::StructuralScalarFieldStore { .. }
            | kind @ Kind::EstablishByteSequenceLiteral { .. }
            | kind @ Kind::ByteSequenceSubslice { .. }
            | kind @ Kind::ByteSequenceWrite { .. }
            | kind @ Kind::ByteSequenceRead { .. }
            | kind @ Kind::ByteSequenceLength { .. }
            | kind @ Kind::ByteSequencePredicate { .. }
            | kind @ Kind::ByteSequenceEqual { .. }
            | kind @ Kind::EstablishElementView { .. }
            | kind @ Kind::ElementViewWrite { .. }
            | kind @ Kind::ElementViewSubslice { .. }
            | kind @ Kind::ElementViewRead { .. }
            | kind @ Kind::ElementViewLength { .. }
            | kind @ Kind::Constant(_)
            | kind @ Kind::WideIntegerConstant { .. }
            | kind @ Kind::BooleanNot { .. }
            | kind @ Kind::IntegerWiden { .. }
            | kind @ Kind::ScalarRepresentationView { .. }
            | kind @ Kind::ScalarSelect { .. }
            | kind @ Kind::ScalarClassify { .. }
            | kind @ Kind::ScalarDeclassify { .. }
            | kind @ Kind::IntegerExactCast { .. }
            | kind @ Kind::BoundarySettlement(_)
            | kind @ Kind::SaturatingBinary { .. }
            | kind @ Kind::TrappingBinary { .. }
            | kind @ Kind::TrappingConvert { .. }
            | kind @ Kind::WrappingRemainder { .. }
            | kind @ Kind::WrappingDivide { .. }
            | kind @ Kind::WrappingAdd { .. }
            | kind @ Kind::WrappingSubtract { .. }
            | kind @ Kind::WrappingMultiply { .. }
            | kind @ Kind::WrappingShiftLeft { .. }
            | kind @ Kind::WrappingShiftRight { .. }
            | kind @ Kind::ExactShiftLeft { .. }
            | kind @ Kind::ExactShiftRight { .. }
            | kind @ Kind::ExactBinary { .. }
            | kind @ Kind::BitwiseAnd { .. }
            | kind @ Kind::BitwiseOr { .. }
            | kind @ Kind::BitwiseXor { .. }
            | kind @ Kind::BitwiseNot { .. }
            | kind @ Kind::BitOp { .. }
            | kind @ Kind::Compare { .. } => {
                if !self.try_structural(kind, result)? {
                    self.integer(
                        kind,
                        result
                            .ok_or_else(|| format!("unsupported linux_riscv64 effect {kind:?}"))?,
                    )?;
                }
            }
        }
        Ok(())
    }

    pub(super) fn successor(&mut self, edge: &LegalizedScalarSuccessor) -> Result<(), String> {
        for (_, call) in edge.cleanup_calls.iter() {
            self.call(call, None)?;
        }
        // Stage structural block bindings before overwriting any successor place.
        self.apply_structural_bindings(&edge.structural_bindings)?;
        // Elide parallel staging for identity self-copies, but emit a no-op
        // register copy (elided by `binding.rs` after allocation) so loop-carried
        // invariant parameters stay live across backedges.
        let mut non_identity_count = 0usize;
        let mut single_binding = None;
        for binding in &edge.bindings {
            if binding.argument == binding.parameter {
                if self.is_float_value(binding.parameter) {
                    self.float_copy(Parameter(binding.parameter), Value(binding.argument));
                } else {
                    self.copy(Parameter(binding.parameter), Value(binding.argument));
                }
            } else {
                non_identity_count += 1;
                single_binding = Some(binding);
            }
        }
        if non_identity_count == 1
            && let Some(binding) = single_binding
        {
            if self.is_float_value(binding.parameter) {
                self.float_copy(Parameter(binding.parameter), Value(binding.argument));
            } else {
                self.copy(Parameter(binding.parameter), Value(binding.argument));
            }
        } else if non_identity_count > 1 {
            // A backedge can permute the homes of loop-carried values. Stage all
            // non-identity scalar arguments before touching any successor home.
            let mut stage_pos = 0usize;
            for binding in &edge.bindings {
                if binding.argument == binding.parameter {
                    continue;
                }
                let slot = self.ensure_parallel_scalar_slot(stage_pos);
                stage_pos += 1;
                if self.is_float_value(binding.argument) {
                    self.emit(
                        Operation::StoreFloatLocal(slot),
                        NONE,
                        NONE,
                        Value(binding.argument),
                    );
                } else {
                    self.emit(
                        Operation::StoreLocal(slot),
                        NONE,
                        NONE,
                        Value(binding.argument),
                    );
                }
            }
            stage_pos = 0;
            for binding in &edge.bindings {
                if binding.argument == binding.parameter {
                    continue;
                }
                let slot = self.ensure_parallel_scalar_slot(stage_pos);
                stage_pos += 1;
                if self.is_float_value(binding.parameter) {
                    self.unary(
                        Operation::LoadFloatLocal(slot),
                        Parameter(binding.parameter),
                        NONE,
                    );
                } else {
                    self.unary(
                        Operation::LoadLocal(slot),
                        Parameter(binding.parameter),
                        NONE,
                    );
                }
            }
        }
        self.simple(Operation::Jump(Label::Block(self.machine, edge.target)));
        Ok(())
    }

    fn terminator(
        &mut self,
        terminator: &Terminator,
        result_placement: Option<&calling_conventions::ValuePlacement>,
    ) -> Result<(), String> {
        match terminator {
            Terminator::Jump { successor, .. } => self.successor(successor)?,
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                if is_trivial_edge(when_false) {
                    self.emit(
                        Operation::Branch(
                            Condition::Equal,
                            Label::Block(self.machine, when_false.target),
                        ),
                        NONE,
                        Value(*condition),
                        NONE,
                    );
                    self.successor(when_true)?;
                } else if is_trivial_edge(when_true) {
                    self.emit(
                        Operation::Branch(
                            Condition::NotEqual,
                            Label::Block(self.machine, when_true.target),
                        ),
                        NONE,
                        Value(*condition),
                        NONE,
                    );
                    self.successor(when_false)?;
                } else {
                    let otherwise = self.label();
                    self.emit(
                        Operation::Branch(Condition::Equal, otherwise),
                        NONE,
                        Value(*condition),
                        NONE,
                    );
                    self.successor(when_true)?;
                    self.simple(Operation::Label(otherwise));
                    self.successor(when_false)?;
                }
            }
            Terminator::StructuralCase {
                source,
                path,
                indices,
                byte_offset,
                layout,
                cases,
                ..
            } => {
                self.structural_case(source, path, indices, *byte_offset, layout, cases)?;
            }
            Terminator::Return(returned) | Terminator::ReturnCleanup { returned, .. } => {
                if let Terminator::ReturnCleanup { calls, .. } = terminator {
                    for (_, call) in calls.iter() {
                        self.call(call, None)?;
                    }
                }
                self.return_value(&returned.value, result_placement)?;
                self.simple(Operation::Leave);
                self.simple(Operation::Return);
            }
            Terminator::InvokeNoNormal { call, .. } => {
                self.call(call, None)?;
                self.simple(Operation::Trap);
            }
            Terminator::ExternalCompletion {
                binding: ExternalCompletionBinding::Checked { .. },
                structural_arguments,
                ..
            } if structural_arguments.is_empty() => {
                let call = terminator
                    .checked_completion_call()
                    .ok_or("missing checked process completion")?;
                self.call(&call, None)?;
                self.simple(Operation::Trap);
            }
            Terminator::ExternalCompletion {
                binding: ExternalCompletionBinding::Boundary(binding),
                arguments,
                structural_arguments,
                ..
            } if binding.execution
                == BoundaryExecutionBinding::CompilerBuiltin(
                    CompilerBuiltinExecution::HostedExitProcessI32,
                )
                && arguments.len() == 1
                && structural_arguments.is_empty() =>
            {
                self.copy(Fixed(A0), Value(arguments[0].source_value()));
                self.constant(Fixed(A7), 94);
                self.simple(Operation::Ecall);
                self.simple(Operation::Trap);
            }
            Terminator::Crash {
                cause: terminal_psi::CrashCause::Trap,
                ..
            }
            | Terminator::EliminateEmpty { .. } => self.simple(Operation::Trap),
            Terminator::ExternalCompletion { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {
                return Err(format!(
                    "unsupported linux_riscv64 terminator {terminator:?}"
                ));
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BlockId, MachineId, ValueId};

    #[test]
    fn slot_layout_data_interning_and_single_edge_copy_work() {
        assert_eq!(owned_local_slot_layout(0, 1), (0, 8));
        assert_eq!(owned_local_slot_layout(1, 1), (8, 8));
        assert_eq!(owned_local_slot_layout(4, 4), (8, 8));
        assert_eq!(owned_local_slot_layout(8, 8), (8, 8));
        assert_eq!(owned_local_slot_layout(24, 16), (24, 16));

        let mut data = Vec::new();
        let machine = MachineId::new(1).unwrap();
        let mut selector = Selector {
            machine,
            code: Vec::new(),
            locals: Vec::new(),
            local_layouts: Vec::new(),
            sret_slot: None,
            parallel_scalar_slots: Vec::new(),
            parallel_structural_slots: Vec::new(),
            float_values: Vec::new(),
            value_types: Vec::new(),
            resolver: None,
            layouts: None,
            data: &mut data,
            label_count: 0,
        };
        let i0 = selector.intern_data(b"hello");
        let i1 = selector.intern_data(b"world");
        let i2 = selector.intern_data(b"hello");
        assert_eq!(i0, 0);
        assert_eq!(i1, 1);
        assert_eq!(i2, 0);
        assert_eq!(selector.data.len(), 2);

        // Single non-identity binding emits direct copy + jump without allocating a staging slot.
        let edge = LegalizedScalarSuccessor {
            edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
            target: BlockId::new(2).unwrap(),
            bindings: vec![target_vocabulary::ValueBinding {
                parameter: ValueId::new(10).unwrap(),
                argument: ValueId::new(11).unwrap(),
                scalar_type: ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                    .into(),
            }],
            structural_bindings: Vec::new(),
            work: Vec::new().into(),
            cleanup_calls: Vec::new().into(),
        };
        selector.successor(&edge).unwrap();
        assert!(selector.parallel_scalar_slots.is_empty());
        assert_eq!(selector.code.len(), 2);
        assert_eq!(selector.code[0].operation, Operation::AddImmediate(0));
        assert_eq!(
            selector.code[0].destination,
            Parameter(ValueId::new(10).unwrap())
        );
        assert_eq!(selector.code[0].left, Value(ValueId::new(11).unwrap()));
    }
}
