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
    func: &AbstractFunction,
    meta: &CompiledFunctionMeta,
    step_func_idx: u32,
    step_type_idx: u32,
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
    let mut arg_cursor = CORO_HEADER_BYTES;
    let mut scalar_arg_offsets = Vec::with_capacity(func.parameters.len());
    for p in func.parameters.iter() {
        scalar_arg_offsets.push((arg_cursor, p.scalar_type));
        arg_cursor += 8;
    }
    let mut struct_arg_offsets = Vec::with_capacity(func.structural_parameters.len());
    for sp in func.structural_parameters.iter() {
        let sz = layouts
            .get(sp.structural_type)
            .map_or(layouts.pointer_size, |l| l.size);
        struct_arg_offsets.push((arg_cursor, sz));
        arg_cursor += align_up(sz.max(8), 8);
    }
    let res_offset = arg_cursor;
    let res_bytes = match &func.result {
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

    let mut scalar_param_locals = Vec::with_capacity(func.parameters.len());
    for p in func.parameters.iter() {
        let vt = scalar_to_val_type(p.scalar_type, is_memory64);
        let loc = ctx.alloc_local(vt);
        ctx.value_locals.insert(p.value, (loc, vt));
        ctx.value_scalars.insert(p.value, p.scalar_type);
        scalar_param_locals.push((loc, p.scalar_type));
    }
    let mut struct_param_locals = Vec::with_capacity(func.structural_parameters.len());
    for sp in func.structural_parameters.iter() {
        let loc = ctx.alloc_local(addr_ty);
        ctx.place_ptr_locals.insert(sp.place, loc);
        ctx.place_types.insert(sp.place, sp.structural_type);
        struct_param_locals.push(loc);
    }
    if meta.sret_size.is_some() {
        ctx.sret_param_local = Some(ctx.alloc_local(addr_ty));
    }

    let block_idx_map: FlatIdMap<BlockId, CfgBlockId> = func
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.block, CfgBlockId(i)))
        .collect();

    let mut cfg_blocks: Vec<CfgBlock<Instruction>> = Vec::with_capacity(func.blocks.len());
    let mut extra_cfg_blocks: Vec<CfgBlock<Instruction>> = Vec::new();
    let mut next_cfg_id = func.blocks.len();
    let mut block_param_locals =
        crate::wasm::lower::function::BlockParamLocals::with_block_capacity(func.blocks.len());
    let mut block_borrowed_places =
        crate::wasm::lower::function::BlockBorrowedPlaces::with_block_capacity(func.blocks.len());
    for blk in &func.blocks {
        for bp in &blk.parameters {
            let vt = scalar_to_val_type(bp.scalar_type, is_memory64);
            let loc = ctx.bind_value(bp.value, vt);
            ctx.value_scalars.insert(bp.value, bp.scalar_type);
            block_param_locals.push_local(loc, vt);
        }
        for sp in &blk.structural_parameters {
            ctx.place_types.or_insert(sp.place, sp.structural_type);
            if sp.access != terminal_psi::StructuralAccess::Owned {
                let ptr_loc = ctx.alloc_local(addr_ty);
                ctx.place_ptr_locals.insert(sp.place, ptr_loc);
                block_param_locals.push_local(ptr_loc, addr_ty);
                block_borrowed_places.push_place(sp.place);
            }
        }
        block_param_locals.finish_block();
        block_borrowed_places.finish_block();
    }

    for (blk_idx, blk) in func.blocks.iter().enumerate() {
        let mut cur_id = block_idx_map[&blk.block];
        let mut cur_params = block_param_locals.for_block_vec(blk_idx);
        let mut cur_insns = Vec::new();
        let mut term_opt = None;

        for op in &blk.operations {
            // 1. Check direct Park / ParkLease boundary calls inside this worker.
            if let AbstractOperation::BoundaryCall {
                boundary,
                structural_arguments,
                result,
                ..
            } = op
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
                let (pub_ptr, _) = crate::wasm::lower::ops_ext::resolve_sa_ptr(
                    &mut ctx,
                    &structural_arguments[0],
                    &mut cur_insns,
                );
                // Store anchor directly into `[ctrl_ptr + ANCHOR_OFFSET]` without a temp local.
                cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                emit_load_uint_to_i64(
                    pub_ptr,
                    u64::from(anchor.offset),
                    anchor.bytes,
                    &mut cur_insns,
                );
                cur_insns.push(Instruction::I64Store(MemArg {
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
                            &mut cur_insns,
                        );
                        cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                        cur_insns.push(Instruction::LocalGet(payload_ptr));
                        if !is_memory64 {
                            cur_insns.push(Instruction::I64ExtendI32U);
                        }
                        cur_insns.push(Instruction::I64Store(MemArg {
                            align: 0,
                            offset: LEASE_PTR_OFFSET,
                        }));
                        (u64::from(mode) << 32) | u64::from(payload_type.0)
                    } else {
                        cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                        cur_insns.push(Instruction::I64Const(0));
                        cur_insns.push(Instruction::I64Store(MemArg {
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

                cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                cur_insns.push(Instruction::I64Const(lease_meta_u64 as i64));
                cur_insns.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: LEASE_LEN_OFFSET,
                }));
                cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                cur_insns.push(Instruction::I64Const(i64::from(reply_type.0)));
                cur_insns.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_REPLY_TYPE_OFFSET,
                }));
                cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                cur_insns.push(Instruction::I64Const(i64::from(reply_bytes)));
                cur_insns.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_REPLY_BYTES_OFFSET,
                }));
                emit_coro_mark_parked(ctrl_ptr_local, park_id, &mut cur_insns);

                cfg_blocks.push(CfgBlock {
                    id: cur_id,
                    param_locals: std::mem::take(&mut cur_params),
                    ops: std::mem::take(&mut cur_insns),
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
                        let dst = ctx.bind_value(res.value, vt);
                        ctx.value_scalars.insert(res.value, res.scalar_type);
                        cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                        emit_scalar_load(
                            res.scalar_type,
                            reply_offset,
                            is_memory64,
                            &mut cur_insns,
                        );
                        cur_insns.push(Instruction::LocalSet(dst));
                    }
                    AbstractBoundaryResult::Structural(sret) => {
                        ctx.place_types.insert(sret.place, sret.structural_type);
                        if reply_bytes > 0 {
                            ctx.record_place_ptr(sret.place, &mut cur_insns);
                            cur_insns.push(Instruction::LocalGet(ctrl_ptr_local));
                            if reply_offset > 0 {
                                emit_addr_const(reply_offset, is_memory64, &mut cur_insns);
                                emit_addr_add(is_memory64, &mut cur_insns);
                            }
                            emit_memory_copy_const_len(
                                u64::from(reply_bytes),
                                is_memory64,
                                &mut cur_insns,
                            );
                        }
                    }
                    AbstractBoundaryResult::Unit => {}
                }
                continue;
            }

            // 2. Check nested `suspends?` calls whose callee is also a worker coroutine.
            let nested_coro = match op {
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
                    let (sc_res, st_res) = match result {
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
                        sc_res,
                        st_res,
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
                    func.machine,
                    InvocationSite::Operation(*psi_operation),
                    *boundary,
                )
                .and_then(|callee| worker_layouts.get(&callee))
                .map(|sub| {
                    let (sc_res, st_res) = match result {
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
                        sc_res,
                        st_res,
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

            if let Some((sub, args, sargs, sc_res, st_res)) = nested_coro {
                let sub_off = ctx.frame.alloc_scratch(sub.total_retained_bytes, 16);
                let sub_ctrl = ctx.alloc_local(addr_ty);
                cur_insns.push(Instruction::LocalGet(ctx.frame_ptr_local));
                if sub_off > 0 {
                    emit_addr_const(sub_off, is_memory64, &mut cur_insns);
                    emit_addr_add(is_memory64, &mut cur_insns);
                }
                cur_insns.push(Instruction::LocalSet(sub_ctrl));
                let sub_len_loc = ctx.alloc_local(addr_ty);
                emit_addr_const(sub.total_retained_bytes, is_memory64, &mut cur_insns);
                cur_insns.push(Instruction::LocalSet(sub_len_loc));
                emit_init_coro_header(
                    sub_ctrl,
                    sub_ctrl,
                    sub_len_loc,
                    sub.reply_offset,
                    is_memory64,
                    &mut cur_insns,
                );
                for (i, &(arg_off, sc)) in sub.scalar_arg_offsets.iter().enumerate() {
                    if let Some(&v) = args.get(i) {
                        let vt = scalar_to_val_type(sc, is_memory64);
                        let vloc = ctx.ensure_value_as_type(v, vt, &mut cur_insns);
                        emit_store_scalar_to_mem(
                            sub_ctrl,
                            arg_off,
                            vloc,
                            sc,
                            is_memory64,
                            &mut cur_insns,
                        );
                    }
                }
                for (i, &(arg_off, sz)) in sub.struct_arg_offsets.iter().enumerate() {
                    if let Some(sa) = sargs.get(i) {
                        let (src_ptr, _) = crate::wasm::lower::ops_ext::resolve_sa_ptr(
                            &mut ctx,
                            sa,
                            &mut cur_insns,
                        );
                        emit_copy_bytes(
                            sub_ctrl,
                            arg_off,
                            src_ptr,
                            0,
                            sz,
                            is_memory64,
                            &mut cur_insns,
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
                    let pid = coro.next_park_id;
                    coro.next_park_id += 1;
                    coro.max_reply_bytes = coro.max_reply_bytes.max(sub.reply_area_bytes);
                    coro.spill_sites.push(park_yield_id);
                    coro.resume_blocks.push((pid, resume_id));
                    pid
                };

                cfg_blocks.push(CfgBlock {
                    id: cur_id,
                    param_locals: std::mem::take(&mut cur_params),
                    ops: std::mem::take(&mut cur_insns),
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
                            Instruction::LocalGet(sub_ctrl),
                            Instruction::Call(sub.step_func_idx),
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
                    yield_ops.push(Instruction::LocalGet(sub_ctrl));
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
                resume_ops.push(Instruction::LocalGet(sub_ctrl));
                if sub.reply_offset > 0 {
                    emit_addr_const(sub.reply_offset, is_memory64, &mut resume_ops);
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
                resume_ops.push(Instruction::LocalGet(sub_ctrl));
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
                if let Some((val_id, sc)) = sc_res {
                    let vt = scalar_to_val_type(sc, is_memory64);
                    let dst = ctx.bind_value(val_id, vt);
                    ctx.value_scalars.insert(val_id, sc);
                    cur_insns.push(Instruction::LocalGet(sub_ctrl));
                    emit_scalar_load(sc, sub.res_offset, is_memory64, &mut cur_insns);
                    cur_insns.push(Instruction::LocalSet(dst));
                } else if let Some((sret_place, sret_tid)) = st_res {
                    ctx.place_types.insert(sret_place, sret_tid);
                    if sub.res_bytes > 0 {
                        let sz = layouts.get(sret_tid).map_or(sub.res_bytes, |l| l.size);
                        if sz > 0 {
                            ctx.record_place_ptr(sret_place, &mut cur_insns);
                            cur_insns.push(Instruction::LocalGet(sub_ctrl));
                            if sub.res_offset > 0 {
                                emit_addr_const(sub.res_offset, is_memory64, &mut cur_insns);
                                emit_addr_add(is_memory64, &mut cur_insns);
                            }
                            emit_memory_copy_const_len(sz, is_memory64, &mut cur_insns);
                        }
                    }
                }
                continue;
            }

            if let Some(term) = try_lower_terminator_op(
                op,
                blk,
                &block_idx_map,
                &block_borrowed_places,
                &mut extra_cfg_blocks,
                &mut next_cfg_id,
                &mut ctx,
                &mut cur_insns,
            )? {
                term_opt = Some(term);
            } else {
                crate::wasm::lower::ops::lower_operation(op, &mut ctx, &mut cur_insns)?;
            }
        }
        let terminator =
            term_opt.unwrap_or_else(|| CfgTerminator::Terminal(vec![Instruction::Unreachable]));
        cfg_blocks.push(CfgBlock {
            id: cur_id,
            param_locals: cur_params,
            ops: cur_insns,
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
        if let Some(blk) = cfg_blocks.iter_mut().find(|b| b.id == *spill_id) {
            blk.ops.extend_from_slice(&spill_insns);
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
        .get(&func.entry)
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
        type_idx: step_type_idx,
        name: Some(format!("worker_step_{}", func.machine.get()).into()),
        locals: ctx.extra_locals,
        body: final_body,
    };
    let layout = WorkerCoroutineLayout {
        machine_id: func.machine,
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
fn emit_coro_mark_parked(ctrl_ptr_local: u32, park_id: i32, out: &mut Vec<Instruction>) {
    const {
        assert!(STATE_TAG_OFFSET == 0 && OUTCOME_TAG_OFFSET == 4);
    }
    let packed = u64::from(park_id as u32) | (u64::from(OUTCOME_PARKED as u32) << 32);
    out.push(Instruction::LocalGet(ctrl_ptr_local));
    out.push(Instruction::I64Const(packed as i64));
    out.push(Instruction::I64Store(MemArg {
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
    let mut insns = Vec::with_capacity(extra_locals.len() * 3);
    for (i, vt) in extra_locals.iter().enumerate() {
        let off = locals_offset + (i as u64) * 8;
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
        let local_idx = 1 + i as u32;
        insns.push(Instruction::LocalGet(ctrl_ptr_local));
        insns.push(Instruction::LocalGet(local_idx));
        insns.push(store_op);
    }
    insns
}

fn build_local_restore_insns(
    ctrl_ptr_local: u32,
    locals_offset: u64,
    extra_locals: &[ValType],
) -> Vec<Instruction> {
    let mut insns = Vec::with_capacity(extra_locals.len() * 3);
    for (i, vt) in extra_locals.iter().enumerate() {
        let off = locals_offset + (i as u64) * 8;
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
        let local_idx = 1 + i as u32;
        insns.push(Instruction::LocalGet(ctrl_ptr_local));
        insns.push(load_op);
        insns.push(Instruction::LocalSet(local_idx));
    }
    insns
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
    let addr_ty = ctx.addr_ty;
    let decl_scalar_params: Vec<ScalarType> = ctx
        .body_plan
        .boundary_machine(boundary)
        .map(|d| d.scalar_parameters.clone())
        .unwrap_or_default();

    let alloc_zeroed_sret = |ctx: &mut FnLowerCtx<'_>,
                             out: &mut Vec<Instruction>|
     -> (u32, Option<StructuralTypeId>, u64) {
        if let Some(AbstractBoundaryResult::Structural(sret)) = result {
            ctx.place_types.insert(sret.place, sret.structural_type);
            let sz = ctx
                .layouts
                .get(sret.structural_type)
                .map_or(ctx.layouts.pointer_size, |l| l.size);
            let ptr_loc = ctx.alloc_local(addr_ty);
            ctx.record_place_ptr(sret.place, out);
            out.push(Instruction::LocalSet(ptr_loc));
            emit_zero_struct(ptr_loc, sz, is_memory64, out);
            (ptr_loc, Some(sret.structural_type), sz)
        } else {
            let dummy = ctx.alloc_local(addr_ty);
            emit_addr_const(0, is_memory64, out);
            out.push(Instruction::LocalSet(dummy));
            (dummy, None, 0)
        }
    };

    let load_owner_ctrl_ptr =
        |ctx: &mut FnLowerCtx<'_>, sa: &StructuralArgument, out: &mut Vec<Instruction>| -> u32 {
            let (off, _, _) = ctx.resolve_projection_addr(sa.place, &sa.path, out);
            let ctrl_ptr = ctx.alloc_local(addr_ty);
            emit_addr_load(off, is_memory64, out);
            out.push(Instruction::LocalSet(ctrl_ptr));
            ctrl_ptr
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
            let (buf_ptr, buf_len) =
                crate::wasm::lower::ops_ext::resolve_slice_ptr_len(ctx, retained_sa, out);
            let arg_sa_ptr = if decl_scalar_params.is_empty() && structural_arguments.len() >= 2 {
                Some(
                    crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[0], out)
                        .0,
                )
            } else {
                None
            };
            let (sret_ptr, sret_tid_opt, _) = alloc_zeroed_sret(ctx, out);
            let (ready_cid, ready_fields) = sret_tid_opt
                .and_then(|tid| wasm_sum_case_info(ctx, tid, ready.tag))
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Prepare missing Wasm sum layout for Ready case",
                    )]
                })?;
            let (rej_cid, rej_fields) = sret_tid_opt
                .and_then(|tid| wasm_sum_case_info(ctx, tid, rejected.tag))
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Prepare missing Wasm sum layout for Rejected case",
                    )]
                })?;
            let sret_tid = sret_tid_opt.unwrap();

            out.push(Instruction::LocalGet(buf_len));
            emit_addr_const(layout.total_retained_bytes, is_memory64, out);
            out.push(if is_memory64 {
                Instruction::I64LtU
            } else {
                Instruction::I32LtU
            });
            out.push(Instruction::If(BlockType::Empty));
            {
                // Rejected: write Wasm sum tag, original arguments, original retained slice.
                emit_write_sum_tag(ctx.layouts, sret_tid, rej_cid, sret_ptr, out);
                let (rej_arg_off, rej_arg_sz) = rej_fields[0];
                let (rej_ret_off, _) = rej_fields[1];
                if let (Some(&arg_v), Some(&arg_sc)) =
                    (arguments.first(), decl_scalar_params.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(sret_ptr, rej_arg_off, vloc, arg_sc, is_memory64, out);
                } else if let Some(sa0) = arg_sa_ptr {
                    emit_copy_bytes(sret_ptr, rej_arg_off, sa0, 0, rej_arg_sz, is_memory64, out);
                }
                emit_store_slice_field(sret_ptr, rej_ret_off, buf_ptr, buf_len, is_memory64, out);
            }
            out.push(Instruction::Else);
            {
                // Ready: initialize header inside retained buffer, copy arguments, return Ready owner.
                emit_init_coro_header(
                    buf_ptr,
                    buf_ptr,
                    buf_len,
                    layout.reply_offset,
                    is_memory64,
                    out,
                );
                if let (Some(&arg_v), Some(&(arg_off, arg_sc))) =
                    (arguments.first(), layout.scalar_arg_offsets.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(buf_ptr, arg_off, vloc, arg_sc, is_memory64, out);
                } else if let (Some(sa0), Some(&(arg_off, arg_sz))) =
                    (arg_sa_ptr, layout.struct_arg_offsets.first())
                {
                    emit_copy_bytes(buf_ptr, arg_off, sa0, 0, arg_sz, is_memory64, out);
                }
                emit_write_sum_tag(ctx.layouts, sret_tid, ready_cid, sret_ptr, out);
                emit_store_addr_field(sret_ptr, ready_fields[0].0, buf_ptr, is_memory64, out);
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
            let ctrl_ptr = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (sret_ptr, sret_tid_opt, _) = alloc_zeroed_sret(ctx, out);
            let sret_tid = sret_tid_opt.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::Step missing Wasm sret type",
                )]
            })?;
            out.push(Instruction::LocalGet(ctrl_ptr));
            out.push(Instruction::Call(layout.step_func_idx));

            emit_step_outcome_store(
                ctrl_ptr,
                StepOutcomeLayout {
                    sret_ptr,
                    sret_tid,
                    returned_tag: returned.tag,
                    parked_tag: parked.tag,
                    res_offset: layout.res_offset,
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
            let ctrl_ptr = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (exec_ptr, exec_len) = crate::wasm::lower::ops_ext::resolve_slice_ptr_len(
                ctx,
                &structural_arguments[1],
                out,
            );
            let (sret_ptr, sret_tid_opt, _) = alloc_zeroed_sret(ctx, out);
            let sret_tid = sret_tid_opt.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::StepSplit missing Wasm sret type",
                )]
            })?;
            let (rej_cid, rej_fields) = wasm_sum_case_info(ctx, sret_tid, rejected.tag)
                .ok_or_else(|| {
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
                emit_write_sum_tag(ctx.layouts, sret_tid, rej_cid, sret_ptr, out);
                emit_store_addr_field(sret_ptr, rej_fields[0].0, ctrl_ptr, is_memory64, out);
            }
            out.push(Instruction::Else);
            {
                out.push(Instruction::LocalGet(ctrl_ptr));
                out.push(Instruction::LocalGet(exec_ptr));
                if !is_memory64 {
                    out.push(Instruction::I64ExtendI32U);
                }
                out.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_EXEC_PTR_OFFSET,
                }));
                out.push(Instruction::LocalGet(ctrl_ptr));
                out.push(Instruction::LocalGet(exec_len));
                if !is_memory64 {
                    out.push(Instruction::I64ExtendI32U);
                }
                out.push(Instruction::I64Store(MemArg {
                    align: 0,
                    offset: CORO_EXEC_LEN_OFFSET,
                }));
                out.push(Instruction::LocalGet(ctrl_ptr));
                out.push(Instruction::Call(layout.step_func_idx));

                emit_step_outcome_store(
                    ctrl_ptr,
                    StepOutcomeLayout {
                        sret_ptr,
                        sret_tid,
                        returned_tag: returned.tag,
                        parked_tag: parked.tag,
                        res_offset: layout.res_offset,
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
            let ctrl_ptr = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (permit_ptr, _) =
                crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[1], out);
            let permit_anchor = ctx.alloc_local(ValType::I64);
            emit_load_uint_to_i64(permit_ptr, u64::from(anchor.offset), anchor.bytes, out);
            out.push(Instruction::LocalSet(permit_anchor));
            let expected_lease_meta = (u64::from(*mode) << 32) | u64::from(payload_type.0);
            let (sret_ptr, sret_tid_opt, _) = alloc_zeroed_sret(ctx, out);
            let sret_tid = sret_tid_opt.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::OpenLease missing Wasm sret type",
                )]
            })?;
            let (leased_cid, leased_fields) = wasm_sum_case_info(ctx, sret_tid, leased.tag)
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::OpenLease missing Wasm sum layout for Leased case",
                    )]
                })?;
            let (mis_cid, mis_fields) = wasm_sum_case_info(ctx, sret_tid, mismatch.tag)
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::OpenLease missing Wasm sum layout for Mismatch case",
                    )]
                })?;

            // Check: ctrl_ptr != 0 && outcome == PARKED && anchor == permit_anchor
            //        && lease_meta == expected_lease_meta && reply_type == expected_reply_type
            emit_open_lease_guard(
                ctrl_ptr,
                permit_anchor,
                expected_lease_meta,
                u64::from(reply_type.0),
                is_memory64,
                out,
            );

            out.push(Instruction::If(BlockType::Empty));
            {
                emit_write_sum_tag(ctx.layouts, sret_tid, leased_cid, sret_ptr, out);
                emit_store_addr_field(sret_ptr, leased_fields[0].0, ctrl_ptr, is_memory64, out);
            }
            out.push(Instruction::Else);
            {
                emit_write_sum_tag(ctx.layouts, sret_tid, mis_cid, sret_ptr, out);
                emit_store_addr_field(sret_ptr, mis_fields[0].0, ctrl_ptr, is_memory64, out);
                emit_copy_bytes(
                    sret_ptr,
                    mis_fields[1].0,
                    permit_ptr,
                    0,
                    mis_fields[1].1,
                    is_memory64,
                    out,
                );
            }
            out.push(Instruction::End);
        }
        FixedActivationAction::LeaseGet { .. } => {
            let lease_holder_ptr = crate::wasm::lower::ops_ext::resolve_borrowed_target_ptr(
                ctx,
                &structural_arguments[0],
                out,
            );
            let (sret_ptr, _, _) = alloc_zeroed_sret(ctx, out);
            out.push(Instruction::LocalGet(sret_ptr));
            out.push(Instruction::LocalGet(lease_holder_ptr));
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
            let ctrl_ptr = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let (permit_ptr, _) =
                crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[1], out);
            let permit_anchor = ctx.alloc_local(ValType::I64);
            emit_load_uint_to_i64(permit_ptr, u64::from(anchor.offset), anchor.bytes, out);
            out.push(Instruction::LocalSet(permit_anchor));
            let val_sa_ptr = if decl_scalar_params.is_empty() && structural_arguments.len() >= 3 {
                Some(
                    crate::wasm::lower::ops_ext::resolve_sa_ptr(ctx, &structural_arguments[2], out)
                        .0,
                )
            } else {
                None
            };
            let (sret_ptr, sret_tid_opt, _) = alloc_zeroed_sret(ctx, out);
            let sret_tid = sret_tid_opt.ok_or_else(|| {
                vec![Diagnostic::error(
                    "FixedActivation::Resume missing Wasm sret type",
                )]
            })?;
            let (ready_cid, ready_fields) = wasm_sum_case_info(ctx, sret_tid, ready.tag)
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Resume missing Wasm sum layout for Ready case",
                    )]
                })?;
            let (mis_cid, mis_fields) = wasm_sum_case_info(ctx, sret_tid, mismatch.tag)
                .ok_or_else(|| {
                    vec![Diagnostic::error(
                        "FixedActivation::Resume missing Wasm sum layout for Mismatch case",
                    )]
                })?;

            emit_resume_guard(
                ctrl_ptr,
                permit_anchor,
                u64::from(reply_type.0),
                u64::from(*reply_bytes),
                is_memory64,
                out,
            );

            out.push(Instruction::If(BlockType::Empty));
            {
                let reply_dst = ctx.alloc_local(addr_ty);
                out.push(Instruction::LocalGet(ctrl_ptr));
                out.push(Instruction::I64Load(MemArg {
                    align: 0,
                    offset: REPLY_SLOT_OFFSET,
                }));
                if !is_memory64 {
                    out.push(Instruction::I32WrapI64);
                }
                out.push(Instruction::LocalSet(reply_dst));
                if let (Some(&arg_v), Some(&arg_sc)) =
                    (arguments.first(), decl_scalar_params.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(reply_dst, 0, vloc, arg_sc, is_memory64, out);
                } else if let Some(sa2) = val_sa_ptr {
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
                out.push(Instruction::LocalGet(ctrl_ptr));
                out.push(Instruction::I32Const(OUTCOME_RETURNED));
                out.push(Instruction::I32Store(MemArg {
                    align: 0,
                    offset: OUTCOME_TAG_OFFSET,
                }));
                emit_write_sum_tag(ctx.layouts, sret_tid, ready_cid, sret_ptr, out);
                emit_store_addr_field(sret_ptr, ready_fields[0].0, ctrl_ptr, is_memory64, out);
            }
            out.push(Instruction::Else);
            {
                emit_write_sum_tag(ctx.layouts, sret_tid, mis_cid, sret_ptr, out);
                emit_store_addr_field(sret_ptr, mis_fields[0].0, ctrl_ptr, is_memory64, out);
                emit_copy_bytes(
                    sret_ptr,
                    mis_fields[1].0,
                    permit_ptr,
                    0,
                    mis_fields[1].1,
                    is_memory64,
                    out,
                );
                if let (Some(&arg_v), Some(&arg_sc)) =
                    (arguments.first(), decl_scalar_params.first())
                {
                    let vt = scalar_to_val_type(arg_sc, is_memory64);
                    let vloc = ctx.ensure_value_as_type(arg_v, vt, out);
                    emit_store_scalar_to_mem(
                        sret_ptr,
                        mis_fields[2].0,
                        vloc,
                        arg_sc,
                        is_memory64,
                        out,
                    );
                } else if let Some(sa2) = val_sa_ptr {
                    emit_copy_bytes(
                        sret_ptr,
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
            let ctrl_ptr = load_owner_ctrl_ptr(ctx, &structural_arguments[0], out);
            let reply_dst = ctx.alloc_local(addr_ty);
            out.push(Instruction::LocalGet(ctrl_ptr));
            out.push(Instruction::I64Load(MemArg {
                align: 0,
                offset: REPLY_SLOT_OFFSET,
            }));
            if !is_memory64 {
                out.push(Instruction::I32WrapI64);
            }
            out.push(Instruction::LocalSet(reply_dst));
            if let (Some(&arg_v), Some(&arg_sc)) = (arguments.first(), decl_scalar_params.first()) {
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
            out.push(Instruction::LocalGet(ctrl_ptr));
            out.push(Instruction::I32Const(OUTCOME_RETURNED));
            out.push(Instruction::I32Store(MemArg {
                align: 0,
                offset: OUTCOME_TAG_OFFSET,
            }));
            let (sret_ptr, _, _) = alloc_zeroed_sret(ctx, out);
            emit_store_addr_field(sret_ptr, 0, ctrl_ptr, is_memory64, out);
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
    ctx: &FnLowerCtx<'_>,
    sret_tid: StructuralTypeId,
    case_tag: u64,
) -> Option<(StructuralCaseId, Vec<(u64, u64)>)> {
    let layout = ctx.layouts.get(sret_tid)?;
    let WasmTypeLayoutKind::Sum { cases, .. } = &layout.kind else {
        return None;
    };
    let case_layout = cases
        .iter()
        .find(|c| c.tag_value == case_tag as i64)
        .or_else(|| cases.get(case_tag as usize))?;
    let decl = ctx.body_plan.structural_type(sret_tid)?;
    let decl_cases = decl.shape.cases();
    let decl_case = decl_cases.get(case_layout.ordinal)?;
    let fields = decl_case
        .fields
        .iter()
        .zip(&case_layout.fields)
        .filter(|(df, _)| !df.relevance.is_erased())
        .map(|(_, lf)| (lf.offset, lf.size))
        .collect();
    Some((case_layout.id, fields))
}

fn emit_open_lease_guard(
    ctrl_ptr: u32,
    permit_anchor: u32,
    expected_lease_meta: u64,
    expected_reply_type: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(ctrl_ptr));
    if is_memory64 {
        out.push(Instruction::I64Const(0));
        out.push(Instruction::I64Ne);
    }
    out.push(Instruction::If(BlockType::Val(ValType::I32)));
    {
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I32Load(MemArg {
            align: 0,
            offset: OUTCOME_TAG_OFFSET,
        }));
        out.push(Instruction::I32Const(OUTCOME_PARKED));
        out.push(Instruction::I32Eq);
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: ANCHOR_OFFSET,
        }));
        out.push(Instruction::LocalGet(permit_anchor));
        out.push(Instruction::I64Eq);
        out.push(Instruction::I32And);
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: LEASE_LEN_OFFSET,
        }));
        out.push(Instruction::I64Const(expected_lease_meta as i64));
        out.push(Instruction::I64Eq);
        out.push(Instruction::I32And);
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_REPLY_TYPE_OFFSET,
        }));
        out.push(Instruction::I64Const(expected_reply_type as i64));
        out.push(Instruction::I64Eq);
        out.push(Instruction::I32And);
    }
    out.push(Instruction::Else);
    out.push(Instruction::I32Const(0));
    out.push(Instruction::End);
}

fn emit_resume_guard(
    ctrl_ptr: u32,
    permit_anchor: u32,
    expected_reply_type: u64,
    expected_reply_bytes: u64,
    is_memory64: bool,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(ctrl_ptr));
    if is_memory64 {
        out.push(Instruction::I64Const(0));
        out.push(Instruction::I64Ne);
    }
    out.push(Instruction::If(BlockType::Val(ValType::I32)));
    {
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I32Load(MemArg {
            align: 0,
            offset: OUTCOME_TAG_OFFSET,
        }));
        out.push(Instruction::I32Const(OUTCOME_PARKED));
        out.push(Instruction::I32Eq);
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: ANCHOR_OFFSET,
        }));
        out.push(Instruction::LocalGet(permit_anchor));
        out.push(Instruction::I64Eq);
        out.push(Instruction::I32And);
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: LEASE_LEN_OFFSET,
        }));
        out.push(Instruction::I64Eqz);
        out.push(Instruction::I32And);
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_REPLY_TYPE_OFFSET,
        }));
        out.push(Instruction::I64Const(expected_reply_type as i64));
        out.push(Instruction::I64Eq);
        out.push(Instruction::I32And);
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_REPLY_BYTES_OFFSET,
        }));
        out.push(Instruction::I64Const(expected_reply_bytes as i64));
        out.push(Instruction::I64Eq);
        out.push(Instruction::I32And);
    }
    out.push(Instruction::Else);
    out.push(Instruction::I32Const(0));
    out.push(Instruction::End);
}

#[derive(Clone, Copy)]
struct StepOutcomeLayout {
    sret_ptr: u32,
    sret_tid: StructuralTypeId,
    returned_tag: u64,
    parked_tag: u64,
    res_offset: u64,
}

fn emit_step_outcome_store(
    ctrl_ptr: u32,
    outcome: StepOutcomeLayout,
    is_memory64: bool,
    ctx: &mut FnLowerCtx<'_>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let StepOutcomeLayout {
        sret_ptr,
        sret_tid,
        returned_tag,
        parked_tag,
        res_offset,
    } = outcome;
    let (ret_cid, ret_fields) =
        wasm_sum_case_info(ctx, sret_tid, returned_tag).ok_or_else(|| {
            vec![Diagnostic::error(
                "FixedActivation::Step missing Wasm sum layout for Returned case",
            )]
        })?;
    let (parked_cid, parked_fields) =
        wasm_sum_case_info(ctx, sret_tid, parked_tag).ok_or_else(|| {
            vec![Diagnostic::error(
                "FixedActivation::Step missing Wasm sum layout for Parked case",
            )]
        })?;
    let ptr_sz = if is_memory64 { 8 } else { 4 };
    // Consumes top-of-stack `step_func` outcome directly (`0 == OUTCOME_RETURNED`).
    out.push(Instruction::I32Eqz);
    out.push(Instruction::If(BlockType::Empty));
    {
        emit_write_sum_tag(ctx.layouts, sret_tid, ret_cid, sret_ptr, out);
        emit_copy_bytes(
            sret_ptr,
            ret_fields[0].0,
            ctrl_ptr,
            res_offset,
            ret_fields[0].1,
            is_memory64,
            out,
        );
        out.push(Instruction::LocalGet(sret_ptr));
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_RETAINED_PTR_OFFSET,
        }));
        if !is_memory64 {
            out.push(Instruction::I32WrapI64);
        }
        emit_addr_store(ret_fields[1].0, is_memory64, out);
        out.push(Instruction::LocalGet(sret_ptr));
        out.push(Instruction::LocalGet(ctrl_ptr));
        out.push(Instruction::I64Load(MemArg {
            align: 0,
            offset: CORO_RETAINED_LEN_OFFSET,
        }));
        if !is_memory64 {
            out.push(Instruction::I32WrapI64);
        }
        emit_addr_store(ret_fields[1].0 + ptr_sz, is_memory64, out);
    }
    out.push(Instruction::Else);
    {
        emit_write_sum_tag(ctx.layouts, sret_tid, parked_cid, sret_ptr, out);
        emit_store_addr_field(sret_ptr, parked_fields[0].0, ctrl_ptr, is_memory64, out);
    }
    out.push(Instruction::End);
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
