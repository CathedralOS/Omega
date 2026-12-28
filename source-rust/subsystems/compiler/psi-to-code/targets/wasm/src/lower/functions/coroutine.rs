// Lowers `suspends?` worker coroutines into resumable `worker_step(ctrl_ptr) -> i32` state machines and handles `FixedActivation` boundary calls (`Prepare`, `Step`, `StepSplit`, `OpenLease`, `LeaseGet`, `Resume`, `ResumeLease`).

use crate::wasm::id_table::FlatIdMap;

use abstract_operations::{
    AbstractBoundaryResult, AbstractCallTarget, AbstractFunction, AbstractFunctionResult,
    AbstractOperation, AbstractStructuralCallResult,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, InvocationSite, MachineId, PlaceId, ScalarType, StructuralCaseId,
    StructuralTypeId, ValueId,
};
use target_vocabulary::{FixedActivationAction, FixedActivationCall};
use terminal_psi::StructuralArgument;

use crate::wasm::cfg::{
    CfgBlock, CfgBlockId, CfgEdge, CfgTerminator, emit_structured_cfg, structure_cfg,
};
use crate::wasm::codec::{BlockType, DefinedFunction, FuncType, Instruction, MemArg, ValType};
use crate::wasm::lower::activation::{
    ANCHOR_OFFSET, CORO_EXEC_LEN_OFFSET, CORO_EXEC_PTR_OFFSET, CORO_HEADER_BYTES,
    CORO_REPLY_BYTES_OFFSET, CORO_REPLY_TYPE_OFFSET, CORO_RETAINED_LEN_OFFSET,
    CORO_RETAINED_PTR_OFFSET, LEASE_LEN_OFFSET, LEASE_PTR_OFFSET, MINIMUM_EXECUTION_BUFFER_BYTES,
    OUTCOME_PARKED, OUTCOME_RETURNED, OUTCOME_TAG_OFFSET, REPLY_SLOT_OFFSET, STATE_TAG_OFFSET,
    WorkerCoroutineLayout, emit_copy_bytes, emit_init_coro_header, emit_load_uint_to_i64,
    emit_store_addr_field, emit_store_scalar_to_mem, emit_store_slice_field, emit_zero_struct,
};
use crate::wasm::lower::imports_exports::WasmImportPlan;
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::lower::storage::{
    FrameAllocator, emit_addr_add, emit_addr_const, emit_addr_load, emit_addr_store,
    emit_memory_copy_const_len, emit_scalar_load, emit_write_sum_tag,
};
use crate::wasm::memory::{MemoryArena, WasmLayouts, WasmTypeLayoutKind, align_up};

use crate::wasm::lower::function::{
    CompiledFunctionMeta, CoroCtx, FnLowerCtx, try_lower_terminator_op,
};

pub(in crate::wasm::lower) fn lower_worker_coroutine(
    function: &AbstractFunction,
    meta: &CompiledFunctionMeta,
    step_func_idx: u32,
    step_type_index: u32,
    body_plan: &target_lowering::stack::StackBodyPlan<'_>,
    import_plan: &WasmImportPlan,
    fixed_activations: &FlatIdMap<BoundaryMachineId, FixedActivationCall>,
    compiler_builtins: &FlatIdMap<BoundaryMachineId, target_vocabulary::CompilerBuiltinExecution>,
    installed_calls: &FlatIdMap<MachineId, Vec<(InvocationSite, BoundaryMachineId, MachineId)>>,
    fn_metas: &FlatIdMap<MachineId, CompiledFunctionMeta>,
    table_slots: &FlatIdMap<MachineId, u32>,
    worker_layouts: &FlatIdMap<MachineId, WorkerCoroutineLayout>,
    layouts: &WasmLayouts,
    arena: &mut MemoryArena,
    stack_limit: u64,
    is_memory64: bool,
    addr_ty: ValType,
    types: &mut Vec<FuncType>,
) -> Result<(DefinedFunction, WorkerCoroutineLayout), Vec<Diagnostic>> {
    // Control-block layout in linear memory (embedded inside the caller's retained slice):
    // `[0..96) header | scalar args (8B each) | struct args (8B aligned) | result | reply area |
    //  spilled locals (8B each) | embedded shadow frame (16B aligned)`.
    let ctrl_ptr_local = 0u32;
    let mut argument_cursor = CORO_HEADER_BYTES;
    let mut scalar_arg_offsets = Vec::with_capacity(function.parameters.len());
    for parameter in function.parameters.iter() {
        scalar_arg_offsets.push((argument_cursor, parameter.scalar_type));
        argument_cursor += 8;
    }
    let mut struct_arg_offsets = Vec::with_capacity(function.structural_parameters.len());
    for structural_parameter in function.structural_parameters.iter() {
        let argument_size = layouts
            .get(structural_parameter.structural_type)
            .map_or(layouts.pointer_size, |layout| layout.size);
        struct_arg_offsets.push((argument_cursor, argument_size));
        argument_cursor += align_up(argument_size.max(8), 8);
    }
    let res_offset = argument_cursor;
    let res_bytes = match &function.result {
        AbstractFunctionResult::Unit => 0,
        AbstractFunctionResult::Scalar(_) => 8,
        AbstractFunctionResult::Structural(_) => align_up(meta.sret_size.unwrap_or(0).max(8), 8),
    };
    let reply_offset = res_offset + res_bytes;

    let mut ctx = FnLowerCtx {
        meta,
        body_plan,
        import_plan,
        fixed_activations,
        compiler_builtins,
        installed_calls,
        fn_metas,
        table_slots,
        worker_layouts,
        coro: Some(CoroCtx {
            ctrl_ptr_local,
            res_offset,
            max_reply_bytes: 8,
            next_park_id: 1,
            resume_blocks: Vec::new(),
            spill_sites: Vec::new(),
        }),
        layouts,
        arena,
        types,
        is_memory64,
        addr_ty,
        stack_limit,
        param_count: 1,
        extra_locals: Vec::new(),
        value_locals: FlatIdMap::new(),
        value_scalars: FlatIdMap::new(),
        place_types: FlatIdMap::new(),
        place_scalars: FlatIdMap::new(),
        place_ptr_locals: FlatIdMap::new(),
        frame: FrameAllocator::default(),
        frame_ptr_local: 0,
        sret_param_local: None,
        tmp_i32_a: 0,
        tmp_i32_b: 0,
        tmp_i64_a: 0,
        tmp_i64_b: 0,
        tmp_addr_a: 0,
        tmp_addr_b: 0,
    };

    ctx.frame_ptr_local = ctx.alloc_local(addr_ty);
    ctx.tmp_i32_a = ctx.alloc_local(ValType::I32);
    ctx.tmp_i32_b = ctx.alloc_local(ValType::I32);
    ctx.tmp_i64_a = ctx.alloc_local(ValType::I64);
    ctx.tmp_i64_b = ctx.alloc_local(ValType::I64);
    ctx.tmp_addr_a = ctx.alloc_local(addr_ty);
    ctx.tmp_addr_b = ctx.alloc_local(addr_ty);

    let mut scalar_param_locals = Vec::with_capacity(function.parameters.len());
    for parameter in function.parameters.iter() {
        let vt = scalar_to_val_type(parameter.scalar_type, is_memory64);
        let loc = ctx.alloc_local(vt);
        ctx.value_locals.insert(parameter.value, (loc, vt));
        ctx.value_scalars
            .insert(parameter.value, parameter.scalar_type);
        scalar_param_locals.push((loc, parameter.scalar_type));
    }
    let mut struct_param_locals = Vec::with_capacity(function.structural_parameters.len());
    for structural_parameter in function.structural_parameters.iter() {
        let loc = ctx.alloc_local(addr_ty);
        ctx.place_ptr_locals.insert(structural_parameter.place, loc);
        ctx.place_types.insert(
            structural_parameter.place,
            structural_parameter.structural_type,
        );
        struct_param_locals.push(loc);
    }
    if meta.sret_size.is_some() {
        ctx.sret_param_local = Some(ctx.alloc_local(addr_ty));
    }

    let block_idx_map: FlatIdMap<BlockId, CfgBlockId> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.block, CfgBlockId(i)))
        .collect();

    let mut cfg_blocks: Vec<CfgBlock<Instruction>> = Vec::with_capacity(function.blocks.len());
    let mut extra_cfg_blocks: Vec<CfgBlock<Instruction>> = Vec::new();
    let mut next_cfg_id = function.blocks.len();
    let mut block_param_locals =
        crate::wasm::lower::function::BlockParamLocals::with_block_capacity(function.blocks.len());
    let mut block_borrowed_places =
        crate::wasm::lower::function::BlockBorrowedPlaces::with_block_capacity(
            function.blocks.len(),
        );
    for block in &function.blocks {
        for bp in &block.parameters {
            let vt = scalar_to_val_type(bp.scalar_type, is_memory64);
            let loc = ctx.bind_value(bp.value, vt);
            ctx.value_scalars.insert(bp.value, bp.scalar_type);
            block_param_locals.push_local(loc, vt);
        }
        for structural_parameter in &block.structural_parameters {
            ctx.place_types.or_insert(
                structural_parameter.place,
                structural_parameter.structural_type,
            );
            if structural_parameter.access != terminal_psi::StructuralAccess::Owned {
                let parameter_pointer_local = ctx.alloc_local(addr_ty);
                ctx.place_ptr_locals
                    .insert(structural_parameter.place, parameter_pointer_local);
                block_param_locals.push_local(parameter_pointer_local, addr_ty);
                block_borrowed_places.push_place(structural_parameter.place);
            }
        }
        block_param_locals.finish_block();
        block_borrowed_places.finish_block();
    }

    for (block_index, block) in function.blocks.iter().enumerate() {
        let mut cur_id = block_idx_map[&block.block];
        let mut cur_params = block_param_locals.for_block_vec(block_index);
        let mut block_instructions = Vec::new();
        let mut term_opt = None;

        for operation in &block.operations {
            // 1. Check direct Park / ParkLease boundary calls inside this worker.
            if let AbstractOperation::BoundaryCall {
                boundary,
                structural_arguments,
                result,
                ..
            } = operation
                && let Some(fc) = fixed_activations.get(boundary).cloned()
                && let FixedActivationAction::Park {
                    anchor,
                    reply_type,
                    reply_bytes,
                }
                | FixedActivationAction::ParkLease {
                    anchor,
                    reply_type,
                    reply_bytes,
                    ..
                } = fc.action
            {
                let (publication_pointer, _) = crate::wasm::lower::ops_ext::resolve_sa_ptr(
                    &mut ctx,
                    &structural_arguments[0],
                    &mut block_instructions,
                );
                // Store anchor directly into `[ctrl_ptr + ANCHOR_OFFSET]` without a temp local.
                block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                emit_load_uint_to_i64(
                    publication_pointer,
                    u64::from(anchor.offset),
                    anchor.bytes,
                    &mut block_instructions,
                );
                block_instructions.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: ANCHOR_OFFSET,
                }));

                let lease_meta_u64 =
                    if let FixedActivationAction::ParkLease {
                        mode, payload_type, ..
                    } = fc.action
                    {
                        let payload_ptr = crate::wasm::lower::ops_ext::resolve_borrowed_target_ptr(
                            &mut ctx,
                            &structural_arguments[1],
                            &mut block_instructions,
                        );
                        block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                        block_instructions.push(Instruction::LocalGet(payload_ptr));
                        if !is_memory64 {
                            block_instructions.push(Instruction::I64ExtendI32U);
                        }
                        block_instructions.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: LEASE_PTR_OFFSET,
                        }));
                        (u64::from(mode) << 32) | u64::from(payload_type.0)
                    } else {
                        block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                        block_instructions.push(Instruction::I64Const(0));
                        block_instructions.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: LEASE_PTR_OFFSET,
                        }));
                        0u64
                    };

                let park_id = {
                    let coro = ctx.coro.as_mut().unwrap();
                    let pid = coro.next_park_id;
                    coro.next_park_id += 1;
                    coro.max_reply_bytes = coro.max_reply_bytes.max(u64::from(reply_bytes));
                    pid
                };

                block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                block_instructions.push(Instruction::I64Const(lease_meta_u64 as i64));
                block_instructions.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: LEASE_LEN_OFFSET,
                }));
                block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                block_instructions.push(Instruction::I64Const(i64::from(reply_type.0)));
                block_instructions.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_REPLY_TYPE_OFFSET,
                }));
                block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                block_instructions.push(Instruction::I64Const(i64::from(reply_bytes)));
                block_instructions.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_REPLY_BYTES_OFFSET,
                }));
                emit_coro_mark_parked(ctrl_ptr_local, park_id, &mut block_instructions);

                cfg_blocks.push(CfgBlock {
                    id: cur_id,
                    param_locals: std::mem::take(&mut cur_params),
                    ops: std::mem::take(&mut block_instructions),
                    terminator: CfgTerminator::Terminal(vec![
                        Instruction::I32Const(OUTCOME_PARKED),
                        Instruction::Return,
                    ]),
                });
                let resume_id = CfgBlockId(next_cfg_id);
                next_cfg_id += 1;
                {
                    let coro = ctx.coro.as_mut().unwrap();
                    coro.spill_sites.push(cur_id);
                    coro.resume_blocks.push((park_id, resume_id));
                }
                cur_id = resume_id;
                match result {
                    AbstractBoundaryResult::Scalar(res) => {
                        let vt = scalar_to_val_type(res.scalar_type, is_memory64);
                        let destination_value = ctx.bind_value(res.value, vt);
                        ctx.value_scalars.insert(res.value, res.scalar_type);
                        block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                        emit_scalar_load(
                            res.scalar_type,
                            reply_offset,
                            is_memory64,
                            &mut block_instructions,
                        );
                        block_instructions.push(Instruction::LocalSet(destination_value));
                    }
                    AbstractBoundaryResult::Structural(sret) => {
                        ctx.place_types.insert(sret.place, sret.structural_type);
                        if reply_bytes > 0 {
                            ctx.record_place_ptr(sret.place, &mut block_instructions);
                            block_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
                            if reply_offset > 0 {
                                emit_addr_const(reply_offset, is_memory64, &mut block_instructions);
                                emit_addr_add(is_memory64, &mut block_instructions);
                            }
                            emit_memory_copy_const_len(
                                u64::from(reply_bytes),
                                is_memory64,
                                &mut block_instructions,
                            );
                        }
                    }
                    AbstractBoundaryResult::Unit => {}
                }
                continue;
            }

            // 2. Check nested `suspends?` calls whose callee is also a worker coroutine.
            let nested_coroutine = match operation {
                AbstractOperation::Call {
                    callee,
                    arguments,
                    result,
                    scalar_type,
                    suspension_crossing: Some(_),
                    ..
                } => worker_layouts.get(callee).map(|sub| {
                    (
                        sub.clone(),
                        arguments.as_slice(),
                        &[][..],
                        Some((*result, *scalar_type)),
                        None::<(PlaceId, StructuralTypeId)>,
                    )
                }),
                AbstractOperation::CallStructural {
                    callee: AbstractCallTarget::Machine(callee),
                    arguments,
                    structural_arguments,
                    result,
                    suspension_crossing: Some(_),
                    ..
                } => worker_layouts.get(callee).map(|sub| {
                    let (scalar_result, structural_result) = match result {
                        AbstractStructuralCallResult::Scalar(r) => {
                            (Some((r.value, r.scalar_type)), None)
                        }
                        AbstractStructuralCallResult::Structural { result: sret, .. } => {
                            (None, Some((sret.place, sret.structural_type)))
                        }
                        AbstractStructuralCallResult::Unit => (None, None),
                    };
                    (
                        sub.clone(),
                        arguments.as_slice(),
                        structural_arguments.as_slice(),
                        scalar_result,
                        structural_result,
                    )
                }),
                AbstractOperation::BoundaryCall {
                    psi_operation,
                    boundary,
                    arguments,
                    structural_arguments,
                    result,
                    suspension_crossing: Some(_),
                    ..
                } => crate::wasm::lower::ops_ext::lookup_installed_call(
                    installed_calls,
                    function.machine,
                    InvocationSite::Operation(*psi_operation),
                    *boundary,
                )
                .and_then(|callee| worker_layouts.get(&callee))
                .map(|sub| {
                    let (scalar_result, structural_result) = match result {
                        AbstractBoundaryResult::Scalar(r) => (Some((r.value, r.scalar_type)), None),
                        AbstractBoundaryResult::Structural(s) => {
                            (None, Some((s.place, s.structural_type)))
                        }
                        AbstractBoundaryResult::Unit => (None, None),
                    };
                    (
                        sub.clone(),
                        arguments.as_slice(),
                        structural_arguments.as_slice(),
                        scalar_result,
                        structural_result,
                    )
                }),
                AbstractOperation::EstablishActivationClaim { .. }
                | AbstractOperation::ReleaseActivationClaim { .. }
                | AbstractOperation::SplitActivationClaim { .. }
                | AbstractOperation::MergeActivationClaim { .. }
                | AbstractOperation::EstablishNativeCodeLayout { .. }
                | AbstractOperation::MachineAddress { .. }
                | AbstractOperation::ActivateTaskRegister { .. }
                | AbstractOperation::ReloadSegmentDescriptors { .. }
                | AbstractOperation::ReadSegmentSelector { .. }
                | AbstractOperation::ReadTaskRegister { .. }
                | AbstractOperation::GlobalDescriptorTable { .. }
                | AbstractOperation::FxState { .. }
                | AbstractOperation::ObserveStorageLocation { .. }
                | AbstractOperation::EstablishScalarArray { .. }
                | AbstractOperation::EstablishStructuralArray { .. }
                | AbstractOperation::EstablishPrimitiveLocal { .. }
                | AbstractOperation::PrimitiveLocalStore { .. }
                | AbstractOperation::PrimitiveScalarRead { .. }
                | AbstractOperation::StructuralCaseMembership { .. }
                | AbstractOperation::ByteSequenceSubslice { .. }
                | AbstractOperation::ByteSequenceRead { .. }
                | AbstractOperation::ByteSequencePredicate { .. }
                | AbstractOperation::ByteSequenceEqual { .. }
                | AbstractOperation::ByteSequenceWrite { .. }
                | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
                | AbstractOperation::ByteSequenceStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                | AbstractOperation::StructuralByteViewFieldStore { .. }
                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                | AbstractOperation::ByteSequenceLength { .. }
                | AbstractOperation::EstablishElementView { .. }
                | AbstractOperation::ElementViewLength { .. }
                | AbstractOperation::ElementViewRead { .. }
                | AbstractOperation::ElementViewWrite { .. }
                | AbstractOperation::ElementViewSubslice { .. }
                | AbstractOperation::ElementViewFixedArray { .. }
                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                | AbstractOperation::StructuralScalarFieldStore { .. }
                | AbstractOperation::MoveStructuralField { .. }
                | AbstractOperation::MoveStructuralValue { .. }
                | AbstractOperation::DecomposeStructuralValue { .. }
                | AbstractOperation::TransformContent { .. }
                | AbstractOperation::PackedIntegerUnary { .. }
                | AbstractOperation::PackedIntegerBinary { .. }
                | AbstractOperation::PackedFloatUnary { .. }
                | AbstractOperation::PackedFloatBinary { .. }
                | AbstractOperation::PackedIntegerTernary { .. }
                | AbstractOperation::PackedFloatTernary { .. }
                | AbstractOperation::StructuralLeafCopy { .. }
                | AbstractOperation::StoreStructuralField { .. }
                | AbstractOperation::AtomicEvent { .. }
                | AbstractOperation::EstablishCase { .. }
                | AbstractOperation::EstablishByteSequenceConcatenation { .. }
                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                | AbstractOperation::EstablishZeroedStructural { .. }
                | AbstractOperation::EstablishStructuralLocal { .. }
                | AbstractOperation::EstablishRecord { .. }
                | AbstractOperation::CallStructural { .. }
                | AbstractOperation::SelectMachine { .. }
                | AbstractOperation::BoundaryCall { .. }
                | AbstractOperation::PortWrite { .. }
                | AbstractOperation::RegisterAccess { .. }
                | AbstractOperation::Call { .. }
                | AbstractOperation::IntegerConstant { .. }
                | AbstractOperation::IeeeFloatConstant { .. }
                | AbstractOperation::FloatResultPolicy { .. }
                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | AbstractOperation::IeeeFloatCompare { .. }
                | AbstractOperation::BooleanConstant { .. }
                | AbstractOperation::StructuralScalarFieldRead { .. }
                | AbstractOperation::BooleanNot { .. }
                | AbstractOperation::BooleanEqual { .. }
                | AbstractOperation::IntegerEqual { .. }
                | AbstractOperation::IntegerLessThan { .. }
                | AbstractOperation::IntegerLessOrEqual { .. }
                | AbstractOperation::IntegerBitwiseNot { .. }
                | AbstractOperation::IntegerBitOp { .. }
                | AbstractOperation::IntegerWiden { .. }
                | AbstractOperation::IntegerExactCast { .. }
                | AbstractOperation::ScalarRepresentationView { .. }
                | AbstractOperation::IntegerBitwiseAnd { .. }
                | AbstractOperation::IntegerBitwiseOr { .. }
                | AbstractOperation::IntegerBitwiseXor { .. }
                | AbstractOperation::IntegerShift { .. }
                | AbstractOperation::IntegerArithmetic { .. }
                | AbstractOperation::TrappingInteger { .. }
                | AbstractOperation::Jump { .. }
                | AbstractOperation::Conditional { .. }
                | AbstractOperation::StructuralCase { .. }
                | AbstractOperation::Return { .. }
                | AbstractOperation::ReturnUnit { .. }
                | AbstractOperation::ReturnStructural { .. }
                | AbstractOperation::EstablishAccessReference { .. }
                | AbstractOperation::BorrowAt { .. }
                | AbstractOperation::UpgradeMutability { .. }
                | AbstractOperation::EstablishReference { .. }
                | AbstractOperation::ReleaseReference { .. }
                | AbstractOperation::EliminateEmpty { .. }
                | AbstractOperation::InvokeNoNormal { .. }
                | AbstractOperation::ExternalCompletion { .. }
                | AbstractOperation::Crash { .. }
                | AbstractOperation::PrivilegeExit { .. } => None,
            };

            if let Some((
                nested_plan,
                scalar_arguments,
                structural_arguments,
                scalar_result,
                structural_result,
            )) = nested_coroutine
            {
                let nested_frame_offset = ctx
                    .frame
                    .alloc_scratch(nested_plan.total_retained_bytes, 16);
                let nested_control_pointer = ctx.alloc_local(addr_ty);
                block_instructions.push(Instruction::LocalGet(ctx.frame_ptr_local));
                if nested_frame_offset > 0 {
                    emit_addr_const(nested_frame_offset, is_memory64, &mut block_instructions);
                    emit_addr_add(is_memory64, &mut block_instructions);
                }
                block_instructions.push(Instruction::LocalSet(nested_control_pointer));
                let retained_length_local = ctx.alloc_local(addr_ty);
                emit_addr_const(
                    nested_plan.total_retained_bytes,
                    is_memory64,
                    &mut block_instructions,
                );
                block_instructions.push(Instruction::LocalSet(retained_length_local));
                emit_init_coro_header(
                    nested_control_pointer,
                    nested_control_pointer,
                    retained_length_local,
                    nested_plan.reply_offset,
                    is_memory64,
                    &mut block_instructions,
                );
                for (argument_index, &(argument_offset, scalar_type)) in
                    nested_plan.scalar_arg_offsets.iter().enumerate()
                {
                    if let Some(&argument_value) = scalar_arguments.get(argument_index) {
                        let value_type = scalar_to_val_type(scalar_type, is_memory64);
                        let argument_local = ctx.ensure_value_as_type(
                            argument_value,
                            value_type,
                            &mut block_instructions,
                        );
                        emit_store_scalar_to_mem(
                            nested_control_pointer,
                            argument_offset,
                            argument_local,
                            scalar_type,
                            is_memory64,
                            &mut block_instructions,
                        );
                    }
                }
                for (argument_index, &(argument_offset, argument_byte_count)) in
                    nested_plan.struct_arg_offsets.iter().enumerate()
                {
                    if let Some(structural_argument) = structural_arguments.get(argument_index) {
                        let (source_pointer, _) = crate::wasm::lower::ops_ext::resolve_sa_ptr(
                            &mut ctx,
                            structural_argument,
                            &mut block_instructions,
                        );
                        emit_copy_bytes(
                            nested_control_pointer,
                            argument_offset,
                            source_pointer,
                            0,
                            argument_byte_count,
                            is_memory64,
                            &mut block_instructions,
                        );
                    }
                }

                let loop_id = CfgBlockId(next_cfg_id);
                next_cfg_id += 1;
                let park_yield_id = CfgBlockId(next_cfg_id);
                next_cfg_id += 1;
                let resume_id = CfgBlockId(next_cfg_id);
                next_cfg_id += 1;
                let done_id = CfgBlockId(next_cfg_id);
                next_cfg_id += 1;

                let park_id = {
                    let coro = ctx.coro.as_mut().unwrap();
                    let next_park_id = coro.next_park_id;
                    coro.next_park_id += 1;
                    coro.max_reply_bytes = coro.max_reply_bytes.max(nested_plan.reply_area_bytes);
                    coro.spill_sites.push(park_yield_id);
                    coro.resume_blocks.push((next_park_id, resume_id));
                    next_park_id
                };

                cfg_blocks.push(CfgBlock {
                    id: cur_id,
                    param_locals: std::mem::take(&mut cur_params),
                    ops: std::mem::take(&mut block_instructions),
                    terminator: CfgTerminator::Goto(CfgEdge {
                        target: loop_id,
                        arg_locals: Vec::new(),
                    }),
                });

                cfg_blocks.push(CfgBlock {
                    id: loop_id,
                    param_locals: Vec::new(),
                    ops: Vec::new(),
                    terminator: CfgTerminator::Branch {
                        cond_ops: vec![
                            Instruction::LocalGet(nested_control_pointer),
                            Instruction::Call(nested_plan.step_func_idx),
                            Instruction::I32Eqz,
                        ],
                        then_edge: CfgEdge {
                            target: done_id,
                            arg_locals: Vec::new(),
                        },
                        else_edge: CfgEdge {
                            target: park_yield_id,
                            arg_locals: Vec::new(),
                        },
                    },
                });

                let mut yield_ops = Vec::new();
                for hdr_off in [
                    ANCHOR_OFFSET,
                    LEASE_PTR_OFFSET,
                    LEASE_LEN_OFFSET,
                    CORO_REPLY_TYPE_OFFSET,
                    CORO_REPLY_BYTES_OFFSET,
                ] {
                    yield_ops.push(Instruction::LocalGet(ctrl_ptr_local));
                    yield_ops.push(Instruction::LocalGet(nested_control_pointer));
                    yield_ops.push(Instruction::I64Load(MemArg {
                        align: 0,
                        offset: hdr_off,
                    }));
                    yield_ops.push(Instruction::I64Store(MemArg {
                        align: 0,
                        offset: hdr_off,
                    }));
                }
                emit_coro_mark_parked(ctrl_ptr_local, park_id, &mut yield_ops);
                cfg_blocks.push(CfgBlock {
                    id: park_yield_id,
                    param_locals: Vec::new(),
                    ops: yield_ops,
                    terminator: CfgTerminator::Terminal(vec![
                        Instruction::I32Const(OUTCOME_PARKED),
                        Instruction::Return,
                    ]),
                });

                let mut resume_ops = Vec::new();
                resume_ops.push(Instruction::LocalGet(nested_control_pointer));
                if nested_plan.reply_offset > 0 {
                    emit_addr_const(nested_plan.reply_offset, is_memory64, &mut resume_ops);
                    emit_addr_add(is_memory64, &mut resume_ops);
                }
                resume_ops.push(Instruction::LocalGet(ctrl_ptr_local));
                if reply_offset > 0 {
                    emit_addr_const(reply_offset, is_memory64, &mut resume_ops);
                    emit_addr_add(is_memory64, &mut resume_ops);
                }
                resume_ops.push(Instruction::LocalGet(ctrl_ptr_local));
                resume_ops.push(Instruction::I64Load(MemArg {
                    align: 0,
                    offset: CORO_REPLY_BYTES_OFFSET,
                }));
                if !is_memory64 {
                    resume_ops.push(Instruction::I32WrapI64);
                }
                resume_ops.push(Instruction::MemoryCopy {
                    dst_mem: 0,
                    src_mem: 0,
                });
                resume_ops.push(Instruction::LocalGet(nested_control_pointer));
                resume_ops.push(Instruction::I32Const(OUTCOME_RETURNED));
                resume_ops.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: OUTCOME_TAG_OFFSET,
                }));
                cfg_blocks.push(CfgBlock {
                    id: resume_id,
                    param_locals: Vec::new(),
                    ops: resume_ops,
                    terminator: CfgTerminator::Goto(CfgEdge {
                        target: loop_id,
                        arg_locals: Vec::new(),
                    }),
                });

                cur_id = done_id;
                if let Some((result_value, scalar_type)) = scalar_result {
                    let value_type = scalar_to_val_type(scalar_type, is_memory64);
                    let destination_value = ctx.bind_value(result_value, value_type);
                    ctx.value_scalars.insert(result_value, scalar_type);
                    block_instructions.push(Instruction::LocalGet(nested_control_pointer));
                    emit_scalar_load(
                        scalar_type,
                        nested_plan.res_offset,
                        is_memory64,
                        &mut block_instructions,
                    );
                    block_instructions.push(Instruction::LocalSet(destination_value));
                } else if let Some((result_place, result_type)) = structural_result {
                    ctx.place_types.insert(result_place, result_type);
                    if nested_plan.res_bytes > 0 {
                        let result_byte_count = layouts
                            .get(result_type)
                            .map_or(nested_plan.res_bytes, |layout| layout.size);
                        if result_byte_count > 0 {
                            ctx.record_place_ptr(result_place, &mut block_instructions);
                            block_instructions.push(Instruction::LocalGet(nested_control_pointer));
                            if nested_plan.res_offset > 0 {
                                emit_addr_const(
                                    nested_plan.res_offset,
                                    is_memory64,
                                    &mut block_instructions,
                                );
                                emit_addr_add(is_memory64, &mut block_instructions);
                            }
                            emit_memory_copy_const_len(
                                result_byte_count,
                                is_memory64,
                                &mut block_instructions,
                            );
                        }
                    }
                }
                continue;
            }

            if let Some(term) = try_lower_terminator_op(
                operation,
                block,
                &block_idx_map,
                &block_borrowed_places,
                &mut extra_cfg_blocks,
                &mut next_cfg_id,
                &mut ctx,
                &mut block_instructions,
            )? {
                term_opt = Some(term);
            } else {
                crate::wasm::lower::ops::lower_operation(
                    operation,
                    &mut ctx,
                    &mut block_instructions,
                )?;
            }
        }
        let terminator =
            term_opt.unwrap_or_else(|| CfgTerminator::Terminal(vec![Instruction::Unreachable]));
        cfg_blocks.push(CfgBlock {
            id: cur_id,
            param_locals: cur_params,
            ops: block_instructions,
            terminator,
        });
    }
    cfg_blocks.extend(extra_cfg_blocks);

    let coro_info = ctx.coro.take().unwrap();
    let total_extra = ctx.extra_locals.len() as u32;
    let frame_size = ctx.frame.total_frame_size();
    let reply_area_bytes = align_up(coro_info.max_reply_bytes.max(8), 8);
    let locals_offset = align_up(reply_offset + reply_area_bytes, 8);
    let frame_offset = align_up(locals_offset + u64::from(total_extra) * 8, 16);
    let total_retained_bytes = align_up(frame_offset + frame_size, 16);

    // Append spill instructions to each `Park` / `ParkLease` / nested yield block.
    let spill_insns = build_local_spill_insns(ctrl_ptr_local, locals_offset, &ctx.extra_locals);
    for spill_id in &coro_info.spill_sites {
        if let Some(block) = cfg_blocks.iter_mut().find(|b| b.id == *spill_id) {
            block.ops.extend_from_slice(&spill_insns);
        }
    }

    // Build initial entry block (`init_id`): point `frame_ptr_local` into `ctrl_ptr + frame_offset`,
    // load incoming worker args from `ctrl_ptr + arg_offset..`, and point `sret_param_local`.
    let init_id = CfgBlockId(next_cfg_id);
    next_cfg_id += 1;
    let mut init_ops = Vec::new();
    init_ops.push(Instruction::LocalGet(ctrl_ptr_local));
    if frame_offset > 0 {
        emit_addr_const(frame_offset, is_memory64, &mut init_ops);
        emit_addr_add(is_memory64, &mut init_ops);
    }
    init_ops.push(Instruction::LocalSet(ctx.frame_ptr_local));
    for (&(arg_off, _), &(param_loc, sc)) in scalar_arg_offsets.iter().zip(&scalar_param_locals) {
        init_ops.push(Instruction::LocalGet(ctrl_ptr_local));
        emit_scalar_load(sc, arg_off, is_memory64, &mut init_ops);
        init_ops.push(Instruction::LocalSet(param_loc));
    }
    for (&(arg_off, _), &param_loc) in struct_arg_offsets.iter().zip(&struct_param_locals) {
        init_ops.push(Instruction::LocalGet(ctrl_ptr_local));
        if arg_off > 0 {
            emit_addr_const(arg_off, is_memory64, &mut init_ops);
            emit_addr_add(is_memory64, &mut init_ops);
        }
        init_ops.push(Instruction::LocalSet(param_loc));
    }
    if let Some(sret_loc) = ctx.sret_param_local {
        init_ops.push(Instruction::LocalGet(ctrl_ptr_local));
        if res_offset > 0 {
            emit_addr_const(res_offset, is_memory64, &mut init_ops);
            emit_addr_add(is_memory64, &mut init_ops);
        }
        init_ops.push(Instruction::LocalSet(sret_loc));
    }
    let orig_entry_cfg_id = block_idx_map
        .get(&function.entry)
        .copied()
        .unwrap_or(CfgBlockId(0));
    cfg_blocks.push(CfgBlock {
        id: init_id,
        param_locals: Vec::new(),
        ops: init_ops,
        terminator: CfgTerminator::Goto(CfgEdge {
            target: orig_entry_cfg_id,
            arg_locals: Vec::new(),
        }),
    });

    // Build dispatcher + resume restore block.
    let dispatch_id = CfgBlockId(next_cfg_id);
    next_cfg_id += 1;

    let else_target_id = if coro_info.resume_blocks.is_empty() {
        let trap_id = CfgBlockId(next_cfg_id);
        cfg_blocks.push(CfgBlock {
            id: trap_id,
            param_locals: Vec::new(),
            ops: Vec::new(),
            terminator: CfgTerminator::Terminal(vec![Instruction::Unreachable]),
        });
        trap_id
    } else {
        let trap_id = CfgBlockId(next_cfg_id);
        next_cfg_id += 1;
        cfg_blocks.push(CfgBlock {
            id: trap_id,
            param_locals: Vec::new(),
            ops: Vec::new(),
            terminator: CfgTerminator::Terminal(vec![Instruction::Unreachable]),
        });
        let restore_id = CfgBlockId(next_cfg_id);
        let restore_ops =
            build_local_restore_insns(ctrl_ptr_local, locals_offset, &ctx.extra_locals);
        let switch_cases: Vec<(i64, CfgEdge)> = coro_info
            .resume_blocks
            .iter()
            .map(|&(pid, rid)| {
                (
                    i64::from(pid),
                    CfgEdge {
                        target: rid,
                        arg_locals: Vec::new(),
                    },
                )
            })
            .collect();
        cfg_blocks.push(CfgBlock {
            id: restore_id,
            param_locals: Vec::new(),
            ops: restore_ops,
            terminator: CfgTerminator::Switch {
                scrutinee_ops: vec![
                    Instruction::LocalGet(ctrl_ptr_local),
                    Instruction::I32Load(MemArg {
                        align: 0,
                        offset: STATE_TAG_OFFSET,
                    }),
                ],
                cases: switch_cases,
                default_edge: CfgEdge {
                    target: trap_id,
                    arg_locals: Vec::new(),
                },
            },
        });
        restore_id
    };

    cfg_blocks.push(CfgBlock {
        id: dispatch_id,
        param_locals: Vec::new(),
        ops: Vec::new(),
        terminator: CfgTerminator::Branch {
            cond_ops: vec![
                Instruction::LocalGet(ctrl_ptr_local),
                Instruction::I32Load(MemArg {
                    align: 0,
                    offset: STATE_TAG_OFFSET,
                }),
                Instruction::I32Eqz,
            ],
            then_edge: CfgEdge {
                target: init_id,
                arg_locals: Vec::new(),
            },
            else_edge: CfgEdge {
                target: else_target_id,
                arg_locals: Vec::new(),
            },
        },
    });

    let structured = structure_cfg(&cfg_blocks, dispatch_id, &mut |vt| {
        let loc = ctx.param_count + ctx.extra_locals.len() as u32;
        ctx.extra_locals.push(vt);
        loc
    });

    let mut final_body = Vec::new();
    emit_structured_cfg(
        &structured,
        &mut |vt| {
            let loc = ctx.param_count + ctx.extra_locals.len() as u32;
            ctx.extra_locals.push(vt);
            loc
        },
        &mut |ops, out| out.extend_from_slice(ops),
        &mut final_body,
    );
    if !matches!(
        final_body.last(),
        Some(Instruction::Return | Instruction::Unreachable)
    ) {
        final_body.push(Instruction::Unreachable);
    }

    let step_def = DefinedFunction {
        type_idx: step_type_index,
        name: Some(format!("worker_step_{}", function.machine.get()).into()),
        locals: ctx.extra_locals,
        body: final_body,
    };
    let layout = WorkerCoroutineLayout {
        machine_id: function.machine,
        step_func_idx,
        arg_offset: CORO_HEADER_BYTES,
        scalar_arg_offsets,
        struct_arg_offsets,
        res_offset,
        res_bytes,
        reply_offset,
        reply_area_bytes,
        locals_offset,
        frame_offset,
        total_retained_bytes,
    };
    Ok((step_def, layout))
}

/// Packs `park_id` (at `+0`, `STATE_TAG_OFFSET`) and `OUTCOME_PARKED` (`1i32`
/// at `+4`, `OUTCOME_TAG_OFFSET`) into a single little-endian `i64.store`.
fn emit_coro_mark_parked(
    ctrl_ptr_local: u32,
    park_id: i32,
    output_instructions: &mut Vec<Instruction>,
) {
    const {
        assert!(STATE_TAG_OFFSET == 0 && OUTCOME_TAG_OFFSET == 4);
    }
    let packed = u64::from(park_id as u32) | (u64::from(OUTCOME_PARKED as u32) << 32);
    output_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
    output_instructions.push(Instruction::I64Const(packed as i64));
    output_instructions.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: STATE_TAG_OFFSET,
    }));
}

// Spills all scalar non-param locals (`1..=extra_locals.len()`) into fixed 8-byte slots starting at
// `ctrl_ptr + locals_offset` right before returning `OUTCOME_PARKED`.
fn build_local_spill_insns(
    ctrl_ptr_local: u32,
    locals_offset: u64,
    extra_locals: &[ValType],
) -> Vec<Instruction> {
    let mut instructions = Vec::with_capacity(extra_locals.len() * 3);
    for (extra_local_index, vt) in extra_locals.iter().enumerate() {
        let off = locals_offset + (extra_local_index as u64) * 8;
        let store_op = match vt {
            ValType::I32 => Instruction::I32Store(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::I64 => Instruction::I64Store(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::F32 => Instruction::F32Store(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::F64 => Instruction::F64Store(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::V128 | ValType::FuncRef | ValType::ExternRef => continue,
        };
        let local_index = 1 + extra_local_index as u32;
        instructions.push(Instruction::LocalGet(ctrl_ptr_local));
        instructions.push(Instruction::LocalGet(local_index));
        instructions.push(store_op);
    }
    instructions
}

fn build_local_restore_insns(
    ctrl_ptr_local: u32,
    locals_offset: u64,
    extra_locals: &[ValType],
) -> Vec<Instruction> {
    let mut instructions = Vec::with_capacity(extra_locals.len() * 3);
    for (extra_local_index, vt) in extra_locals.iter().enumerate() {
        let off = locals_offset + (extra_local_index as u64) * 8;
        let load_op = match vt {
            ValType::I32 => Instruction::I32Load(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::I64 => Instruction::I64Load(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::F32 => Instruction::F32Load(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::F64 => Instruction::F64Load(MemArg {
                align: 0,
                offset: off,
            }),
            ValType::V128 | ValType::FuncRef | ValType::ExternRef => continue,
        };
        let local_index = 1 + extra_local_index as u32;
        instructions.push(Instruction::LocalGet(ctrl_ptr_local));
        instructions.push(load_op);
        instructions.push(Instruction::LocalSet(local_index));
    }
    instructions
}

pub(in crate::wasm::lower) fn lower_fixed_activation_boundary_call(
    fixed_call: &FixedActivationCall,
    boundary: BoundaryMachineId,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    ctx: &mut FnLowerCtx<'_>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let is_memory64 = ctx.is_memory64;
    let address_type = ctx.addr_ty;
    let declaration_scalar_parameters: Vec<ScalarType> = ctx
        .body_plan
        .boundary_machine(boundary)
        .map(|declaration| declaration.scalar_parameters.clone())
        .unwrap_or_default();

    let allocate_zeroed_structural_result = |ctx: &mut FnLowerCtx<'_>,
                                             out: &mut Vec<Instruction>|
     -> (u32, Option<StructuralTypeId>, u64) {
        if let Some(AbstractBoundaryResult::Structural(sret)) = result {
            ctx.place_types.insert(sret.place, sret.structural_type);
            let result_byte_count = ctx
                .layouts
                .get(sret.structural_type)
                .map_or(ctx.layouts.pointer_size, |layout| layout.size);
            let result_pointer_local = ctx.alloc_local(address_type);
            ctx.record_place_ptr(sret.place, out);
            out.push(Instruction::LocalSet(result_pointer_local));
            emit_zero_struct(result_pointer_local, result_byte_count, is_memory64, out);
            (
                result_pointer_local,
                Some(sret.structural_type),
                result_byte_count,
            )
        } else {
            let null_pointer_local = ctx.alloc_local(address_type);
            emit_addr_const(0, is_memory64, out);
            out.push(Instruction::LocalSet(null_pointer_local));
            (null_pointer_local, None, 0)
        }
    };

    let load_owner_ctrl_ptr =
        |ctx: &mut FnLowerCtx<'_>, sa: &StructuralArgument, out: &mut Vec<Instruction>| -> u32 {
            let (off, _, _) = ctx.resolve_projection_addr(sa.place, &sa.path, out);
            let control_pointer = ctx.alloc_local(address_type);
            emit_addr_load(off, is_memory64, out);
            out.push(Instruction::LocalSet(control_pointer));
            control_pointer
        };

    let worker_layouts = ctx.worker_layouts;
    match &fixed_call.action {
        FixedActivationAction::Prepare {
            worker,
            ready,
            rejected,
            ..
        } => {
            let layout = worker_layouts.get(worker).ok_or_else(|| {
                vec![Diagnostic::error(format!(
                    "FixedActivation::Prepare missing Wasm coroutine layout for worker {:?}",
                    worker
                ))]
            })?;
            let retained_sa = structural_arguments.last().ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::Prepare missing retained backing slice",
                )]
            })?;
            let (buffer_pointer, buffer_length) =
                crate::wasm::lower::ops_ext::resolve_slice_ptr_len(ctx, retained_sa, out);
            let structural_argument_pointer = if declaration_scalar_parameters.is_empty()
                && structural_arguments.len() >= 2
            {
                Some(
                    crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[0], out)
                        .0,
                )
            } else {
                None
            };
            let (result_pointer_local, optional_result_type, _) =
                allocate_zeroed_structural_result(ctx, out);
            let (ready_cid, ready_fields) = optional_result_type
                .and_then(|tid| wasm_sum_case_info(ctx, tid, ready.tag))
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Prepare missing Wasm sum layout for Ready case",
                    )]
                })?;
            let (rej_cid, rej_fields) = optional_result_type
                .and_then(|tid| wasm_sum_case_info(ctx, tid, rejected.tag))
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Prepare missing Wasm sum layout for Rejected case",
                    )]
                })?;
            let structural_result_type = optional_result_type.unwrap();

            out.push(Instruction::LocalGet(buffer_length));
            emit_addr_const(layout.total_retained_bytes, is_memory64, out);
            out.push(if is_memory64 {
                Instruction::I64LtU
            } else {
                Instruction::I32LtU
            });
            out.push(Instruction::If(BlockType::Empty));
            {
                // Rejected: write Wasm sum tag, original arguments, original retained slice.
                emit_write_sum_tag(
                    ctx.layouts,
                    structural_result_type,
                    rej_cid,
                    result_pointer_local,
                    out,
                );
                let (rej_arg_off, rej_arg_sz) = rej_fields[0];
                let (rej_ret_off, _) = rej_fields[1];
                if let (Some(&arg_v), Some(&arg_sc)) =
                    (arguments.first(), declaration_scalar_parameters.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(
                        result_pointer_local,
                        rej_arg_off,
                        vloc,
                        arg_sc,
                        is_memory64,
                        out,
                    );
                } else if let Some(sa0) = structural_argument_pointer {
                    emit_copy_bytes(
                        result_pointer_local,
                        rej_arg_off,
                        sa0,
                        0,
                        rej_arg_sz,
                        is_memory64,
                        out,
                    );
                }
                emit_store_slice_field(
                    result_pointer_local,
                    rej_ret_off,
                    buffer_pointer,
                    buffer_length,
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::Else);
            {
                // Ready: initialize header inside retained buffer, copy arguments, return Ready owner.
                emit_init_coro_header(
                    buffer_pointer,
                    buffer_pointer,
                    buffer_length,
                    layout.reply_offset,
                    is_memory64,
                    out,
                );
                if let (Some(&arg_v), Some(&(arg_off, arg_sc))) =
                    (arguments.first(), layout.scalar_arg_offsets.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(
                        buffer_pointer,
                        arg_off,
                        vloc,
                        arg_sc,
                        is_memory64,
                        out,
                    );
                } else if let (Some(sa0), Some(&(arg_off, arg_sz))) = (
                    structural_argument_pointer,
                    layout.struct_arg_offsets.first(),
                ) {
                    emit_copy_bytes(buffer_pointer, arg_off, sa0, 0, arg_sz, is_memory64, out);
                }
                emit_write_sum_tag(
                    ctx.layouts,
                    structural_result_type,
                    ready_cid,
                    result_pointer_local,
                    out,
                );
                emit_store_addr_field(
                    result_pointer_local,
                    ready_fields[0].0,
                    buffer_pointer,
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::End);
        }
        FixedActivationAction::Step {
            worker,
            returned,
            parked,
            ..
        } => {
            let layout = worker_layouts.get(worker).ok_or_else(|| {
                vec![Diagnostic::error(format!(
                    "FixedActivation::Step missing Wasm coroutine layout for worker {:?}",
                    worker
                ))]
            })?;
            let control_pointer = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (result_pointer_local, optional_result_type, _) =
                allocate_zeroed_structural_result(ctx, out);
            let structural_result_type = optional_result_type.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::Step missing Wasm sret type",
                )]
            })?;
            out.push(Instruction::LocalGet(control_pointer));
            out.push(Instruction::Call(layout.step_func_idx));

            emit_step_outcome_store(
                control_pointer,
                StepOutcomeLayout {
                    result_pointer_local,
                    structural_result_type,
                    returned_tag: returned.tag,
                    parked_tag: parked.tag,
                    result_byte_offset: layout.res_offset,
                },
                is_memory64,
                ctx,
                out,
            )?;
        }
        FixedActivationAction::StepSplit {
            worker,
            returned,
            parked,
            rejected,
            ..
        } => {
            let layout = worker_layouts.get(worker).ok_or_else(|| {
                vec![Diagnostic::error(format!(
                    "FixedActivation::StepSplit missing Wasm coroutine layout for worker {:?}",
                    worker
                ))]
            })?;
            let control_pointer = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (exec_pointer, exec_len) = crate::wasm::lower::ops_ext::resolve_slice_ptr_len(
                ctx,
                &structural_arguments[1],
                out,
            );
            let (result_pointer_local, optional_result_type, _) =
                allocate_zeroed_structural_result(ctx, out);
            let structural_result_type = optional_result_type.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::StepSplit missing Wasm sret type",
                )]
            })?;
            let (rej_cid, rej_fields) =
                wasm_sum_case_info(ctx, structural_result_type, rejected.tag).ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::StepSplit missing Wasm sum layout for Rejected case",
                    )]
                })?;

            out.push(Instruction::LocalGet(exec_len));
            emit_addr_const(MINIMUM_EXECUTION_BUFFER_BYTES, is_memory64, out);
            out.push(if is_memory64 {
                Instruction::I64LtU
            } else {
                Instruction::I32LtU
            });
            out.push(Instruction::If(BlockType::Empty));
            {
                emit_write_sum_tag(
                    ctx.layouts,
                    structural_result_type,
                    rej_cid,
                    result_pointer_local,
                    out,
                );
                emit_store_addr_field(
                    result_pointer_local,
                    rej_fields[0].0,
                    control_pointer,
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::Else);
            {
                out.push(Instruction::LocalGet(control_pointer));
                out.push(Instruction::LocalGet(exec_pointer));
                if !is_memory64 {
                    out.push(Instruction::I64ExtendI32U);
                }
                out.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_EXEC_PTR_OFFSET,
                }));
                out.push(Instruction::LocalGet(control_pointer));
                out.push(Instruction::LocalGet(exec_len));
                if !is_memory64 {
                    out.push(Instruction::I64ExtendI32U);
                }
                out.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_EXEC_LEN_OFFSET,
                }));
                out.push(Instruction::LocalGet(control_pointer));
                out.push(Instruction::Call(layout.step_func_idx));

                emit_step_outcome_store(
                    control_pointer,
                    StepOutcomeLayout {
                        result_pointer_local,
                        structural_result_type,
                        returned_tag: returned.tag,
                        parked_tag: parked.tag,
                        result_byte_offset: layout.res_offset,
                    },
                    is_memory64,
                    ctx,
                    out,
                )?;
            }
            out.push(Instruction::End);
        }
        FixedActivationAction::OpenLease {
            mode,
            anchor,
            payload_type,
            reply_type,
            leased,
            mismatch,
            ..
        } => {
            let control_pointer = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (permit_pointer, _) =
                crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[1], out);
            let permit_anchor = ctx.alloc_local(ValType::I64);
            emit_load_uint_to_i64(permit_pointer, u64::from(anchor.offset), anchor.bytes, out);
            out.push(Instruction::LocalSet(permit_anchor));
            let expected_lease_meta = (u64::from(*mode) << 32) | u64::from(payload_type.0);
            let (result_pointer_local, optional_result_type, _) =
                allocate_zeroed_structural_result(ctx, out);
            let structural_result_type = optional_result_type.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::OpenLease missing Wasm sret type",
                )]
            })?;
            let (leased_cid, leased_fields) =
                wasm_sum_case_info(ctx, structural_result_type, leased.tag).ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::OpenLease missing Wasm sum layout for Leased case",
                    )]
                })?;
            let (mis_cid, mis_fields) =
                wasm_sum_case_info(ctx, structural_result_type, mismatch.tag).ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::OpenLease missing Wasm sum layout for Mismatch case",
                    )]
                })?;

            // Check: ctrl_ptr != 0 && outcome == PARKED && anchor == permit_anchor
            //        && lease_meta == expected_lease_meta && reply_type == expected_reply_type
            emit_open_lease_guard(
                control_pointer,
                permit_anchor,
                expected_lease_meta,
                u64::from(reply_type.0),
                is_memory64,
                out,
            );

            out.push(Instruction::If(BlockType::Empty));
            {
                emit_write_sum_tag(
                    ctx.layouts,
                    structural_result_type,
                    leased_cid,
                    result_pointer_local,
                    out,
                );
                emit_store_addr_field(
                    result_pointer_local,
                    leased_fields[0].0,
                    control_pointer,
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::Else);
            {
                emit_write_sum_tag(
                    ctx.layouts,
                    structural_result_type,
                    mis_cid,
                    result_pointer_local,
                    out,
                );
                emit_store_addr_field(
                    result_pointer_local,
                    mis_fields[0].0,
                    control_pointer,
                    is_memory64,
                    out,
                );
                emit_copy_bytes(
                    result_pointer_local,
                    mis_fields[1].0,
                    permit_pointer,
                    0,
                    mis_fields[1].1,
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::End);
        }
        FixedActivationAction::LeaseGet { .. } => {
            let lease_holder_pointer = crate::wasm::lower::ops_ext::resolve_borrowed_target_ptr(
                ctx,
                &structural_arguments[0],
                out,
            );
            let (result_pointer_local, _, _) = allocate_zeroed_structural_result(ctx, out);
            out.push(Instruction::LocalGet(result_pointer_local));
            out.push(Instruction::LocalGet(lease_holder_pointer));
            emit_addr_load(0, is_memory64, out);
            out.push(Instruction::I64Load(MemArg {
                align: 0,
                offset: LEASE_PTR_OFFSET,
            }));
            if !is_memory64 {
                out.push(Instruction::I32WrapI64);
            }
            emit_addr_store(
                u64::from(ctx.layouts.reference_layout.address_byte_offset),
                is_memory64,
                out,
            );
        }
        FixedActivationAction::Resume {
            anchor,
            reply_type,
            reply_bytes,
            ready,
            mismatch,
            ..
        } => {
            let control_pointer = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (permit_pointer, _) =
                crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[1], out);
            let permit_anchor = ctx.alloc_local(ValType::I64);
            emit_load_uint_to_i64(permit_pointer, u64::from(anchor.offset), anchor.bytes, out);
            out.push(Instruction::LocalSet(permit_anchor));
            let structural_value_pointer = if declaration_scalar_parameters.is_empty()
                && structural_arguments.len() >= 3
            {
                Some(
                    crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[2], out)
                        .0,
                )
            } else {
                None
            };
            let (result_pointer_local, optional_result_type, _) =
                allocate_zeroed_structural_result(ctx, out);
            let structural_result_type = optional_result_type.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::Resume missing Wasm sret type",
                )]
            })?;
            let (ready_cid, ready_fields) =
                wasm_sum_case_info(ctx, structural_result_type, ready.tag).ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Resume missing Wasm sum layout for Ready case",
                    )]
                })?;
            let (mis_cid, mis_fields) =
                wasm_sum_case_info(ctx, structural_result_type, mismatch.tag).ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Resume missing Wasm sum layout for Mismatch case",
                    )]
                })?;

            emit_resume_guard(
                control_pointer,
                permit_anchor,
                u64::from(reply_type.0),
                u64::from(*reply_bytes),
                is_memory64,
                out,
            );

            out.push(Instruction::If(BlockType::Empty));
            {
                let reply_dst = ctx.alloc_local(address_type);
                out.push(Instruction::LocalGet(control_pointer));
                out.push(Instruction::I64Load(MemArg {
                    align: 0,
                    offset: REPLY_SLOT_OFFSET,
                }));
                if !is_memory64 {
                    out.push(Instruction::I32WrapI64);
                }
                out.push(Instruction::LocalSet(reply_dst));
                if let (Some(&arg_v), Some(&arg_sc)) =
                    (arguments.first(), declaration_scalar_parameters.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(reply_dst, 0, vloc, arg_sc, is_memory64, out);
                } else if let Some(sa2) = structural_value_pointer {
                    emit_copy_bytes(
                        reply_dst,
                        0,
                        sa2,
                        0,
                        u64::from(*reply_bytes),
                        is_memory64,
                        out,
                    );
                }
                out.push(Instruction::LocalGet(control_pointer));
                out.push(Instruction::I32Const(OUTCOME_RETURNED));
                out.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: OUTCOME_TAG_OFFSET,
                }));
                emit_write_sum_tag(
                    ctx.layouts,
                    structural_result_type,
                    ready_cid,
                    result_pointer_local,
                    out,
                );
                emit_store_addr_field(
                    result_pointer_local,
                    ready_fields[0].0,
                    control_pointer,
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::Else);
            {
                emit_write_sum_tag(
                    ctx.layouts,
                    structural_result_type,
                    mis_cid,
                    result_pointer_local,
                    out,
                );
                emit_store_addr_field(
                    result_pointer_local,
                    mis_fields[0].0,
                    control_pointer,
                    is_memory64,
                    out,
                );
                emit_copy_bytes(
                    result_pointer_local,
                    mis_fields[1].0,
                    permit_pointer,
                    0,
                    mis_fields[1].1,
                    is_memory64,
                    out,
                );
                if let (Some(&arg_v), Some(&arg_sc)) =
                    (arguments.first(), declaration_scalar_parameters.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(
                        result_pointer_local,
                        mis_fields[2].0,
                        vloc,
                        arg_sc,
                        is_memory64,
                        out,
                    );
                } else if let Some(sa2) = structural_value_pointer {
                    emit_copy_bytes(
                        result_pointer_local,
                        mis_fields[2].0,
                        sa2,
                        0,
                        mis_fields[2].1,
                        is_memory64,
                        out,
                    );
                }
            }
            out.push(Instruction::End);
        }
        FixedActivationAction::ResumeLease { reply_bytes, .. } => {
            let control_pointer = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let reply_dst = ctx.alloc_local(address_type);
            out.push(Instruction::LocalGet(control_pointer));
            out.push(Instruction::I64Load(MemArg {
                align: 0,
                offset: REPLY_SLOT_OFFSET,
            }));
            if !is_memory64 {
                out.push(Instruction::I32WrapI64);
            }
            out.push(Instruction::LocalSet(reply_dst));
            if let (Some(&arg_v), Some(&arg_sc)) =
                (arguments.first(), declaration_scalar_parameters.first())
            {
                let vt = scalar_to_val_type(arg_sc, is_memory64);
                let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                emit_store_scalar_to_mem(reply_dst, 0, vloc, arg_sc, is_memory64, out);
            } else if structural_arguments.len() >= 2 {
                let (sa1, _) =
                    crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[1], out);
                emit_copy_bytes(
                    reply_dst,
                    0,
                    sa1,
                    0,
                    u64::from(*reply_bytes),
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::LocalGet(control_pointer));
            out.push(Instruction::I32Const(OUTCOME_RETURNED));
            out.push(Instruction::I32Store(MemArg {
                align: 0,
                offset: OUTCOME_TAG_OFFSET,
            }));
            let (result_pointer_local, _, _) = allocate_zeroed_structural_result(ctx, out);
            emit_store_addr_field(result_pointer_local, 0, control_pointer, is_memory64, out);
        }
        FixedActivationAction::Park { .. } | FixedActivationAction::ParkLease { .. } => {
            return Err(vec![Diagnostic::error(
                "FixedActivation::Park/ParkLease is only callable inside a suspends? worker coroutine",
            )]);
        }
    }
    Ok(())
}

fn wasm_sum_case_info(
    context: &FnLowerCtx<'_>,
    structural_result_type: StructuralTypeId,
    case_tag: u64,
) -> Option<(StructuralCaseId, Vec<(u64, u64)>)> {
    let layout = context.layouts.get(structural_result_type)?;
    let WasmTypeLayoutKind::Sum { cases, .. } = &layout.kind else {
        return None;
    };
    let case_layout = cases
        .iter()
        .find(|c| c.tag_value == case_tag as i64)
        .or_else(|| cases.get(case_tag as usize))?;
    let declaration = context.body_plan.structural_type(structural_result_type)?;
    let declaration_cases = declaration.shape.cases();
    let declaration_case = declaration_cases.get(case_layout.ordinal)?;
    let fields = declaration_case
        .fields
        .iter()
        .zip(&case_layout.fields)
        .filter(|(df, _)| !df.relevance.is_erased())
        .map(|(_, lf)| (lf.offset, lf.size))
        .collect();
    Some((case_layout.id, fields))
}

fn emit_open_lease_guard(
    control_pointer: u32,
    permit_anchor: u32,
    expected_lease_meta: u64,
    expected_reply_type: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(control_pointer));
    if is_memory64 {
        output_instructions.push(Instruction::I64Const(0));
        output_instructions.push(Instruction::I64Ne);
    }
    output_instructions.push(Instruction::If(BlockType::Val(ValType::I32)));
    {
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I32Load(MemArg {
            align: 0,
            offset: OUTCOME_TAG_OFFSET,
        }));
        output_instructions.push(Instruction::I32Const(OUTCOME_PARKED));
        output_instructions.push(Instruction::I32Eq);
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: ANCHOR_OFFSET,
        }));
        output_instructions.push(Instruction::LocalGet(permit_anchor));
        output_instructions.push(Instruction::I64Eq);
        output_instructions.push(Instruction::I32And);
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: LEASE_LEN_OFFSET,
        }));
        output_instructions.push(Instruction::I64Const(expected_lease_meta as i64));
        output_instructions.push(Instruction::I64Eq);
        output_instructions.push(Instruction::I32And);
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_REPLY_TYPE_OFFSET,
        }));
        output_instructions.push(Instruction::I64Const(expected_reply_type as i64));
        output_instructions.push(Instruction::I64Eq);
        output_instructions.push(Instruction::I32And);
    }
    output_instructions.push(Instruction::Else);
    output_instructions.push(Instruction::I32Const(0));
    output_instructions.push(Instruction::End);
}

fn emit_resume_guard(
    control_pointer: u32,
    permit_anchor: u32,
    expected_reply_type: u64,
    expected_reply_bytes: u64,
    is_memory64: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    output_instructions.push(Instruction::LocalGet(control_pointer));
    if is_memory64 {
        output_instructions.push(Instruction::I64Const(0));
        output_instructions.push(Instruction::I64Ne);
    }
    output_instructions.push(Instruction::If(BlockType::Val(ValType::I32)));
    {
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I32Load(MemArg {
            align: 0,
            offset: OUTCOME_TAG_OFFSET,
        }));
        output_instructions.push(Instruction::I32Const(OUTCOME_PARKED));
        output_instructions.push(Instruction::I32Eq);
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: ANCHOR_OFFSET,
        }));
        output_instructions.push(Instruction::LocalGet(permit_anchor));
        output_instructions.push(Instruction::I64Eq);
        output_instructions.push(Instruction::I32And);
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: LEASE_LEN_OFFSET,
        }));
        output_instructions.push(Instruction::I64Eqz);
        output_instructions.push(Instruction::I32And);
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_REPLY_TYPE_OFFSET,
        }));
        output_instructions.push(Instruction::I64Const(expected_reply_type as i64));
        output_instructions.push(Instruction::I64Eq);
        output_instructions.push(Instruction::I32And);
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_REPLY_BYTES_OFFSET,
        }));
        output_instructions.push(Instruction::I64Const(expected_reply_bytes as i64));
        output_instructions.push(Instruction::I64Eq);
        output_instructions.push(Instruction::I32And);
    }
    output_instructions.push(Instruction::Else);
    output_instructions.push(Instruction::I32Const(0));
    output_instructions.push(Instruction::End);
}

#[derive(Clone, Copy)]
struct StepOutcomeLayout {
    result_pointer_local: u32,
    structural_result_type: StructuralTypeId,
    returned_tag: u64,
    parked_tag: u64,
    result_byte_offset: u64,
}

fn emit_step_outcome_store(
    control_pointer: u32,
    outcome: StepOutcomeLayout,
    is_memory64: bool,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let StepOutcomeLayout {
        result_pointer_local,
        structural_result_type,
        returned_tag,
        parked_tag,
        result_byte_offset,
    } = outcome;
    let (returned_case, returned_fields) =
        wasm_sum_case_info(context, structural_result_type, returned_tag).ok_or_else(|| {
            vec![Diagnostic::error(
                "FixedActivation::Step missing Wasm sum layout for Returned case",
            )]
        })?;
    let (parked_case, parked_fields) =
        wasm_sum_case_info(context, structural_result_type, parked_tag).ok_or_else(|| {
            vec![Diagnostic::error(
                "FixedActivation::Step missing Wasm sum layout for Parked case",
            )]
        })?;
    let pointer_byte_count = if is_memory64 { 8 } else { 4 };
    // Consumes top-of-stack `step_func` outcome directly (`0 == OUTCOME_RETURNED`).
    output_instructions.push(Instruction::I32Eqz);
    output_instructions.push(Instruction::If(BlockType::Empty));
    {
        emit_write_sum_tag(
            context.layouts,
            structural_result_type,
            returned_case,
            result_pointer_local,
            output_instructions,
        );
        emit_copy_bytes(
            result_pointer_local,
            returned_fields[0].0,
            control_pointer,
            result_byte_offset,
            returned_fields[0].1,
            is_memory64,
            output_instructions,
        );
        output_instructions.push(Instruction::LocalGet(result_pointer_local));
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_RETAINED_PTR_OFFSET,
        }));
        if !is_memory64 {
            output_instructions.push(Instruction::I32WrapI64);
        }
        emit_addr_store(returned_fields[1].0, is_memory64, output_instructions);
        output_instructions.push(Instruction::LocalGet(result_pointer_local));
        output_instructions.push(Instruction::LocalGet(control_pointer));
        output_instructions.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_RETAINED_LEN_OFFSET,
        }));
        if !is_memory64 {
            output_instructions.push(Instruction::I32WrapI64);
        }
        emit_addr_store(
            returned_fields[1].0 + pointer_byte_count,
            is_memory64,
            output_instructions,
        );
    }
    output_instructions.push(Instruction::Else);
    {
        emit_write_sum_tag(
            context.layouts,
            structural_result_type,
            parked_case,
            result_pointer_local,
            output_instructions,
        );
        emit_store_addr_field(
            result_pointer_local,
            parked_fields[0].0,
            control_pointer,
            is_memory64,
            output_instructions,
        );
    }
    output_instructions.push(Instruction::End);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coro_mark_parked_and_spill_restore_skip_non_scalar_locals_cleanly() {
        let mut parked = Vec::new();
        emit_coro_mark_parked(0, 5, &mut parked);
        assert_eq!(
            parked,
            vec![
                Instruction::LocalGet(0),
                Instruction::I64Const(0x0000_0001_0000_0005),
                Instruction::I64Store(MemArg {
                    align: 0,
                    offset: STATE_TAG_OFFSET,
                }),
            ]
        );

        let locals = [ValType::I32, ValType::V128, ValType::F32, ValType::F64];
        let spill = build_local_spill_insns(0, 128, &locals);
        assert_eq!(spill.len(), 9);
        assert_eq!(spill[4], Instruction::LocalGet(3));

        let restore = build_local_restore_insns(0, 128, &locals);
        assert_eq!(restore.len(), 9);
        assert_eq!(restore[5], Instruction::LocalSet(3));
    }

    #[test]
    fn open_lease_and_resume_guards_elide_wasm32_ne_zero_and_use_i64_eqz() {
        let mut olg32 = Vec::new();
        emit_open_lease_guard(0, 1, 7, 9, false, &mut olg32);
        assert_eq!(olg32.len(), 24);
        assert_eq!(olg32[1], Instruction::If(BlockType::Val(ValType::I32)));

        let mut olg64 = Vec::new();
        emit_open_lease_guard(0, 1, 7, 9, true, &mut olg64);
        assert_eq!(olg64.len(), 26);
        assert_eq!(olg64[2], Instruction::I64Ne);

        let mut rg32 = Vec::new();
        emit_resume_guard(0, 1, 9, 16, false, &mut rg32);
        assert_eq!(rg32.len(), 28);
        assert_eq!(rg32[13], Instruction::I64Eqz);
    }
}
