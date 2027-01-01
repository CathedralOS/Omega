// Lowers `AbstractOperationPlan` functions into Wasm `DefinedFunction`s, manages per-function lowering state (`FnLowerCtx`), resolves structural paths, and lowers CFG terminators.

use crate::wasm::id_table::FlatIdMap;

use abstract_operations::{
    AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperation,
    AbstractOperationPlan,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, CanonicalStructuralPathSegment, IntegerSign, InvocationSite,
    MachineId, PlaceId, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId, ValueId,
};

use terminal_psi::{StructuralPathSegment, TerminalAffineCleanupAction};

use crate::wasm::cfg::{
    CfgBlock, CfgBlockId, CfgEdge, CfgTerminator, emit_structured_cfg, structure_cfg,
};
use crate::wasm::codec::{DefinedFunction, FuncType, Instruction, MemArg, ValType};
use crate::wasm::lower::activation::{
    OUTCOME_RETURNED, OUTCOME_TAG_OFFSET, STATE_DONE, STATE_TAG_OFFSET, WorkerCoroutineLayout,
};
use crate::wasm::lower::imports_exports::{WasmImportPlan, intern_type_ref, intern_type_vec};
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::lower::storage::{
    FrameAllocator, emit_addr_add, emit_addr_const, emit_addr_load, emit_memory_copy_const_len,
    emit_read_sum_tag_i32, emit_scalar_load, emit_scalar_store, emit_shadow_stack_epilogue,
    emit_shadow_stack_prologue, resolve_field_in_layout,
};
use crate::wasm::memory::{MemoryArena, WasmLayouts};

#[derive(Debug, Clone)]
pub struct CompiledFunctionMeta {
    pub machine_id: MachineId,
    pub wasm_func_idx: u32,     // Includes `imported_count` offset.
    pub type_idx: u32,          // Index into module `types` section.
    pub sig: FuncType,          // Params order: `[scalars..., struct_ptrs..., optional sret_ptr]`.
    pub sret_size: Option<u64>, // `Some` iff the function has an inhabited structural return.
    pub result_scalar: Option<ScalarType>,
    pub shadow_stack_frame_bytes: u64,
}

/// Lowers all functions in `AbstractOperationPlan` into Wasm `DefinedFunction`s plus
/// indirect-dispatch table slot assignments.
pub(crate) fn lower_plan_functions(
    plan: &target_lowering::stack::StackBodyPlan<'_>,
    import_plan: &WasmImportPlan,
    layouts: &WasmLayouts,
    static_constants: &crate::wasm::lower::const_data::ModuleStaticConstants,
    arena: &mut MemoryArena,
    stack_limit: u64,
    types: &mut Vec<FuncType>,
    selections: &optimization_core::OptimizationSelections,
) -> Result<
    (
        Vec<DefinedFunction>,
        FlatIdMap<MachineId, CompiledFunctionMeta>,
        Vec<u32>,
    ),
    Vec<Diagnostic>,
> {
    let is_memory64 = layouts.is_memory64;
    let address_type = arena.addr_val_type();
    let imported_count = import_plan.imports.len() as u32;

    let mut fn_metas = FlatIdMap::new();
    for (function_index, func) in plan.functions.iter().enumerate() {
        let meta = compute_function_meta(
            func,
            layouts,
            plan.abi()
                .function(func.machine)
                .ok_or_else(|| vec![Diagnostic::error("missing stack function ABI")])?
                .1,
            imported_count + function_index as u32,
            types,
        );
        fn_metas.insert(func.machine, meta);
    }

    // Collect indirect-call candidates (`SelectMachine`) into 1-based table 0 (slot 0 = null sentinel).
    let mut table_entries: Vec<u32> = Vec::new();
    let mut table_slot_by_machine: FlatIdMap<MachineId, u32> = FlatIdMap::new();
    for func in &plan.functions {
        for blk in &func.blocks {
            for op in &blk.operations {
                if let AbstractOperation::SelectMachine { descriptor, .. } = op {
                    if let Some(mid) = machine_for_descriptor(plan, *descriptor)
                        && !table_slot_by_machine.contains_key(&mid)
                        && let Some(meta) = fn_metas.get(&mid)
                    {
                        let slot = (table_entries.len() + 1) as u32;
                        table_entries.push(meta.wasm_func_idx);
                        table_slot_by_machine.insert(mid, slot);
                    }
                } else if let AbstractOperation::MachineAddress { machine, .. } = op
                    && !table_slot_by_machine.contains_key(machine)
                    && let Some(meta) = fn_metas.get(machine)
                {
                    let slot = (table_entries.len() + 1) as u32;
                    table_entries.push(meta.wasm_func_idx);
                    table_slot_by_machine.insert(*machine, slot);
                }
            }
        }
    }

    let mut fixed_activations = FlatIdMap::new();
    let mut compiler_builtins = FlatIdMap::new();
    for &(boundary, call) in plan.abi().fixed() {
        fixed_activations.insert(boundary, call);
    }
    for &(boundary, builtin) in plan.abi().builtins() {
        compiler_builtins.insert(boundary, builtin);
    }
    let mut installed_calls: FlatIdMap<
        MachineId,
        Vec<(InvocationSite, BoundaryMachineId, MachineId)>,
    > = FlatIdMap::new();
    for &(caller, site, boundary, candidate) in plan.abi().installed() {
        installed_calls
            .or_insert(caller, Vec::new())
            .push((site, boundary, candidate));
    }
    // Collect & topologically sort `suspends?` / `FixedActivation` worker coroutines so inner
    // workers are lowered before callers, producing exact `WorkerCoroutineLayout` sizes.
    let worker_order = crate::wasm::lower::ops_ext::collect_sorted_worker_machines(
        plan,
        &fixed_activations,
        &installed_calls,
    );
    let step_type_index = if worker_order.is_empty() {
        0
    } else {
        intern_type_vec(
            types,
            FuncType {
                params: vec![address_type],
                results: vec![ValType::I32],
            },
        )
    };
    let mut worker_step_fn_indices: FlatIdMap<MachineId, u32> = FlatIdMap::new();
    let mut worker_step_idx_list: Vec<(MachineId, u32)> = Vec::with_capacity(worker_order.len());
    for (k, &mid) in worker_order.iter().enumerate() {
        let step_index = imported_count + plan.functions.len() as u32 + k as u32;
        worker_step_fn_indices.insert(mid, step_index);
        worker_step_idx_list.push((mid, step_index));
    }

    let function_by_machine: FlatIdMap<MachineId, &AbstractFunction> =
        plan.functions.iter().map(|f| (f.machine, f)).collect();
    let mut worker_layouts: FlatIdMap<MachineId, WorkerCoroutineLayout> = FlatIdMap::new();
    let mut worker_step_defs: Vec<DefinedFunction> = Vec::with_capacity(worker_order.len());
    for (mid, step_index) in worker_step_idx_list {
        let func = function_by_machine[&mid];
        let meta = &fn_metas[&mid];
        let (step_def, layout) = crate::wasm::lower::coroutine::lower_worker_coroutine(
            func,
            meta,
            step_index,
            step_type_index,
            plan,
            import_plan,
            &fixed_activations,
            &compiler_builtins,
            &installed_calls,
            &fn_metas,
            &table_slot_by_machine,
            &worker_layouts,
            layouts,
            static_constants.for_machine(mid),
            arena,
            stack_limit,
            is_memory64,
            address_type,
            types,
        )?;
        worker_layouts.insert(mid, layout);
        worker_step_defs.push(step_def);
    }

    let vector_plan = (!is_memory64
        && !arena.is_shared
        && selections.contains(optimization_core::Optimization::AutoVectorize))
    .then_some(plan);
    let mut defined_funcs = Vec::with_capacity(plan.functions.len() + worker_step_defs.len());
    let mut lowered_frame_sizes: Vec<(MachineId, u64)> = Vec::with_capacity(plan.functions.len());
    for func in &plan.functions {
        let meta = &fn_metas[&func.machine];
        if worker_step_fn_indices.contains_key(&func.machine) {
            // `suspends?` worker functions are stepped solely via `worker_step_fn(ctrl_ptr)`.
            defined_funcs.push(DefinedFunction {
                type_idx: meta.type_idx,
                name: Some(format!("fn_{}", func.machine.get()).into()),
                locals: Vec::new(),
                body: vec![Instruction::Unreachable],
            });
            continue;
        }
        let (def, frame_size) = lower_single_function(
            func,
            vector_plan.map(|body| &**body),
            meta,
            plan,
            import_plan,
            &fixed_activations,
            &compiler_builtins,
            &installed_calls,
            &fn_metas,
            &table_slot_by_machine,
            &worker_layouts,
            layouts,
            static_constants.for_machine(func.machine),
            arena,
            stack_limit,
            is_memory64,
            address_type,
            types,
        )?;
        lowered_frame_sizes.push((func.machine, frame_size));
        defined_funcs.push(def);
    }
    for (machine_id, frame_size) in lowered_frame_sizes {
        if let Some(meta) = fn_metas.get_mut(&machine_id) {
            meta.shadow_stack_frame_bytes = frame_size;
        }
    }
    defined_funcs.extend(worker_step_defs);
    if selections.contains(optimization_core::Optimization::WasmPostLoweringOptimizations) {
        crate::wasm::lower::rotate::select_rotates(&mut defined_funcs, types, imported_count);
        crate::wasm::lower::arithmetic::expose_arithmetic(
            &mut defined_funcs,
            types,
            imported_count,
        );
        crate::wasm::lower::reductions::lower_reductions(
            &mut defined_funcs,
            types,
            arena.is_shared,
        );
    }

    Ok((defined_funcs, fn_metas, table_entries))
}

pub(in crate::wasm::lower) fn machine_for_descriptor(
    body_plan: &AbstractOperationPlan,
    descriptor: semantic_vocabulary::MachineDescriptorId,
) -> Option<MachineId> {
    body_plan
        .callables
        .descriptors
        .iter()
        .find(|d| d.id == descriptor)
        .map(|d| d.machine)
}

pub(in crate::wasm::lower) fn compute_function_meta(
    function: &AbstractFunction,
    layouts: &WasmLayouts,
    uninhabited: bool,
    wasm_func_idx: u32,
    types: &mut Vec<FuncType>,
) -> CompiledFunctionMeta {
    let is_memory64 = layouts.is_memory64;
    let address_type = if is_memory64 {
        ValType::I64
    } else {
        ValType::I32
    };

    let mut params = Vec::with_capacity(
        function.parameters.len()
            + function.structural_parameters.len()
            + usize::from(matches!(
                function.result,
                AbstractFunctionResult::Structural(_)
            )),
    );
    for parameter in function.parameters.iter() {
        params.push(scalar_to_val_type(parameter.scalar_type, is_memory64));
    }
    for _ in function.structural_parameters.iter() {
        params.push(address_type);
    }

    let (results, result_scalar, sret_size) = match &function.result {
        AbstractFunctionResult::Unit => (Vec::new(), None, None),
        AbstractFunctionResult::Scalar(r) => (
            vec![scalar_to_val_type(r.scalar_type, is_memory64)],
            Some(r.scalar_type),
            None,
        ),
        AbstractFunctionResult::Structural(s) => {
            if uninhabited {
                (Vec::new(), None, None)
            } else {
                let sz = layouts
                    .get(s.structural_type)
                    .map_or(layouts.pointer_size, |l| l.size.max(1));
                params.push(address_type);
                (Vec::new(), None, Some(sz))
            }
        }
    };

    let sig = FuncType { params, results };
    let type_idx = intern_type_ref(types, &sig);

    CompiledFunctionMeta {
        machine_id: function.machine,
        wasm_func_idx,
        type_idx,
        sig,
        sret_size,
        result_scalar,
        shadow_stack_frame_bytes: 0,
    }
}

pub(in crate::wasm::lower) struct FnLowerCtx<'a> {
    // Module-level inputs shared across the function being lowered.
    pub(in crate::wasm::lower) meta: &'a CompiledFunctionMeta,
    pub(in crate::wasm::lower) body_plan: &'a AbstractOperationPlan,
    pub(in crate::wasm::lower) import_plan: &'a WasmImportPlan,
    pub(in crate::wasm::lower) fixed_activations:
        &'a FlatIdMap<BoundaryMachineId, target_vocabulary::FixedActivationCall>,
    pub(in crate::wasm::lower) compiler_builtins:
        &'a FlatIdMap<BoundaryMachineId, target_vocabulary::CompilerBuiltinExecution>,
    pub(in crate::wasm::lower) installed_calls:
        &'a FlatIdMap<MachineId, Vec<(InvocationSite, BoundaryMachineId, MachineId)>>,
    pub(in crate::wasm::lower) fn_metas: &'a FlatIdMap<MachineId, CompiledFunctionMeta>,
    pub(in crate::wasm::lower) table_slots: &'a FlatIdMap<MachineId, u32>,
    pub(in crate::wasm::lower) worker_layouts: &'a FlatIdMap<MachineId, WorkerCoroutineLayout>,
    pub(in crate::wasm::lower) coro: Option<CoroCtx>, // `Some` only when lowering a `worker_step` coroutine.
    pub(in crate::wasm::lower) layouts: &'a WasmLayouts,
    pub(in crate::wasm::lower) static_constants:
        &'a crate::wasm::lower::const_data::FunctionStaticConstants,
    pub(in crate::wasm::lower) arena: &'a mut MemoryArena,
    pub(in crate::wasm::lower) types: &'a mut Vec<FuncType>,
    pub(in crate::wasm::lower) is_memory64: bool,
    pub(in crate::wasm::lower) addr_ty: ValType, // `I64` when `is_memory64`, else `I32`.
    pub(in crate::wasm::lower) stack_limit: u64, // Static data end; shadow stack traps if SP drops below this.

    // Per-function local, place, and shadow-frame allocation state.
    pub(in crate::wasm::lower) param_count: u32, // Local indices `0..param_count` are Wasm params; `extra_locals` start at `param_count`.
    pub(in crate::wasm::lower) extra_locals: Vec<ValType>,
    pub(in crate::wasm::lower) value_locals: FlatIdMap<ValueId, (u32, ValType)>,
    pub(in crate::wasm::lower) value_scalars: FlatIdMap<ValueId, ScalarType>,
    pub(in crate::wasm::lower) place_types: FlatIdMap<PlaceId, StructuralTypeId>,
    pub(in crate::wasm::lower) place_scalars: FlatIdMap<PlaceId, ScalarType>,
    pub(in crate::wasm::lower) place_ptr_locals: FlatIdMap<PlaceId, u32>, // Borrowed/param places backed by an address local instead of a frame slot.
    pub(in crate::wasm::lower) frame: FrameAllocator,
    pub(in crate::wasm::lower) frame_ptr_local: u32,
    pub(in crate::wasm::lower) sret_param_local: Option<u32>,

    // Pre-allocated scratch locals reused by short non-overlapping lowering sequences.
    pub(in crate::wasm::lower) tmp_i32_a: u32,
    pub(in crate::wasm::lower) tmp_i32_b: u32,
    pub(in crate::wasm::lower) tmp_i64_a: u32,
    pub(in crate::wasm::lower) tmp_i64_b: u32,
    pub(in crate::wasm::lower) tmp_addr_a: u32,
    pub(in crate::wasm::lower) tmp_addr_b: u32,
}

#[derive(Debug, Clone)]
pub(in crate::wasm::lower) struct CoroCtx {
    pub(in crate::wasm::lower) ctrl_ptr_local: u32,
    pub(in crate::wasm::lower) res_offset: u64,
    pub(in crate::wasm::lower) max_reply_bytes: u64,
    pub(in crate::wasm::lower) next_park_id: i32,
    pub(in crate::wasm::lower) resume_blocks: Vec<(i32, CfgBlockId)>,
    pub(in crate::wasm::lower) spill_sites: Vec<CfgBlockId>,
}

impl crate::wasm::simd::SimdScratchAlloc for FnLowerCtx<'_> {
    fn alloc_local(&mut self, value_type: ValType) -> u32 {
        FnLowerCtx::alloc_local(self, value_type)
    }

    fn is_memory64(&self) -> bool {
        self.is_memory64
    }
}

impl<'a> FnLowerCtx<'a> {
    pub(in crate::wasm::lower) fn alloc_local(&mut self, vt: ValType) -> u32 {
        let idx = self.param_count + self.extra_locals.len() as u32;
        self.extra_locals.push(vt);
        idx
    }

    pub(in crate::wasm::lower) fn value_val_type(
        &self,
        vid: ValueId,
        fallback: ValType,
    ) -> ValType {
        self.value_locals
            .get(&vid)
            .map(|&(_, vt)| vt)
            .unwrap_or(fallback)
    }

    pub(in crate::wasm::lower) fn push_value_as_i64(
        &mut self,
        vid: ValueId,
        output_instructions: &mut Vec<Instruction>,
    ) {
        let vt = self.value_val_type(vid, ValType::I64);
        let loc = self.get_value_local(vid, vt);
        output_instructions.push(Instruction::LocalGet(loc));
        if vt == ValType::I32 {
            let signed = self.value_scalars.get(&vid).is_some_and(
                |s| matches!(s, ScalarType::Integer(it) if it.sign() == IntegerSign::Signed),
            );
            output_instructions.push(if signed {
                Instruction::I64ExtendI32S
            } else {
                Instruction::I64ExtendI32U
            });
        }
    }

    pub(in crate::wasm::lower) fn push_value_as_addr_unchecked(
        &mut self,
        vid: ValueId,
        output_instructions: &mut Vec<Instruction>,
    ) {
        let vt = self.value_val_type(vid, self.addr_ty);
        let loc = self.get_value_local(vid, vt);
        output_instructions.push(Instruction::LocalGet(loc));
        match (vt, self.is_memory64) {
            (ValType::I64, false) => {
                output_instructions.push(Instruction::I32WrapI64);
            }
            (ValType::I32, true) => {
                output_instructions.push(Instruction::I64ExtendI32U);
            }
            (
                ValType::I32
                | ValType::I64
                | ValType::F32
                | ValType::F64
                | ValType::V128
                | ValType::FuncRef
                | ValType::ExternRef,
                _,
            ) => {}
        }
    }

    pub(in crate::wasm::lower) fn push_value_as_addr(
        &mut self,
        vid: ValueId,
        output_instructions: &mut Vec<Instruction>,
    ) {
        let vt = self.value_val_type(vid, self.addr_ty);
        let loc = self.get_value_local(vid, vt);
        output_instructions.push(Instruction::LocalGet(loc));
        match (vt, self.is_memory64) {
            (ValType::I64, false) => {
                crate::wasm::memory64::emit_checked_u64_to_addr(
                    false,
                    self.tmp_i64_b,
                    output_instructions,
                );
            }
            (ValType::I32, true) => {
                output_instructions.push(Instruction::I64ExtendI32U);
            }
            (
                ValType::I32
                | ValType::I64
                | ValType::F32
                | ValType::F64
                | ValType::V128
                | ValType::FuncRef
                | ValType::ExternRef,
                _,
            ) => {}
        }
    }

    pub(in crate::wasm::lower) fn push_arg_as_type(
        &mut self,
        vid: ValueId,
        target_vt: ValType,
        output_instructions: &mut Vec<Instruction>,
    ) {
        let vt = self.value_val_type(vid, target_vt);
        let loc = self.get_value_local(vid, vt);
        output_instructions.push(Instruction::LocalGet(loc));
        match (vt, target_vt) {
            (ValType::I32, ValType::I64) => {
                let signed = self.value_scalars.get(&vid).is_some_and(
                    |s| matches!(s, ScalarType::Integer(it) if it.sign() == IntegerSign::Signed),
                );
                output_instructions.push(if signed {
                    Instruction::I64ExtendI32S
                } else {
                    Instruction::I64ExtendI32U
                });
            }
            (ValType::I64, ValType::I32) => {
                crate::wasm::memory64::emit_checked_u64_to_i32(self.tmp_i64_b, output_instructions);
            }
            (
                ValType::I32
                | ValType::I64
                | ValType::F32
                | ValType::F64
                | ValType::V128
                | ValType::FuncRef
                | ValType::ExternRef,
                ValType::I32
                | ValType::I64
                | ValType::F32
                | ValType::F64
                | ValType::V128
                | ValType::FuncRef
                | ValType::ExternRef,
            ) => {}
        }
    }

    pub(in crate::wasm::lower) fn ensure_value_as_type(
        &mut self,
        vid: ValueId,
        target_vt: ValType,
        output_instructions: &mut Vec<Instruction>,
    ) -> u32 {
        if let Some(&(loc, actual_vt)) = self.value_locals.get(&vid) {
            if actual_vt == target_vt {
                return loc;
            }
            let cast_loc = self.alloc_local(target_vt);
            output_instructions.push(Instruction::LocalGet(loc));
            match (actual_vt, target_vt) {
                (ValType::I32, ValType::I64) => {
                    let signed = self.value_scalars.get(&vid).is_some_and(|s| {
                        matches!(s, ScalarType::Integer(it) if it.sign() == IntegerSign::Signed)
                    });
                    output_instructions.push(if signed {
                        Instruction::I64ExtendI32S
                    } else {
                        Instruction::I64ExtendI32U
                    });
                }
                (ValType::I64, ValType::I32) => {
                    crate::wasm::memory64::emit_checked_u64_to_i32(
                        self.tmp_i64_b,
                        output_instructions,
                    );
                }
                (
                    ValType::I32
                    | ValType::I64
                    | ValType::F32
                    | ValType::F64
                    | ValType::V128
                    | ValType::FuncRef
                    | ValType::ExternRef,
                    ValType::I32
                    | ValType::I64
                    | ValType::F32
                    | ValType::F64
                    | ValType::V128
                    | ValType::FuncRef
                    | ValType::ExternRef,
                ) => {}
            }
            output_instructions.push(Instruction::LocalSet(cast_loc));
            return cast_loc;
        }
        self.get_value_local(vid, target_vt)
    }

    pub(in crate::wasm::lower) fn resolve_structural_arg_ptr(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        output_instructions: &mut Vec<Instruction>,
    ) -> u32 {
        let (off, _, _) = self.resolve_projection_addr(place, path, output_instructions);
        if off > 0 {
            emit_addr_const(off, self.is_memory64, output_instructions);
            emit_addr_add(self.is_memory64, output_instructions);
        }
        let ptr_loc = self.alloc_local(self.addr_ty);
        output_instructions.push(Instruction::LocalSet(ptr_loc));
        ptr_loc
    }

    pub(in crate::wasm::lower) fn resolve_atomic_scalar(
        &self,
        tid: Option<StructuralTypeId>,
        scalar_opt: Option<ScalarType>,
    ) -> Option<ScalarType> {
        if let Some(tid) = tid
            && let Some(decl) =
                terminal_psi::find_structural_type(&self.body_plan.structural_types, tid)
            && let terminal_psi::StructuralTypeShape::AtomicCell(cell) = &decl.shape
        {
            return Some(cell.scalar_type());
        }
        scalar_opt
    }

    pub(in crate::wasm::lower) fn bind_value(&mut self, vid: ValueId, vt: ValType) -> u32 {
        if let Some(&(loc, existing_vt)) = self.value_locals.get(&vid)
            && existing_vt == vt
        {
            return loc;
        }
        let loc = self.alloc_local(vt);
        self.value_locals.insert(vid, (loc, vt));
        loc
    }

    pub(in crate::wasm::lower) fn get_value_local(
        &mut self,
        vid: ValueId,
        fallback_type: ValType,
    ) -> u32 {
        if let Some(&(loc, _)) = self.value_locals.get(&vid) {
            loc
        } else {
            self.bind_value(vid, fallback_type)
        }
    }

    pub(in crate::wasm::lower) fn record_place_ptr(
        &mut self,
        place: PlaceId,
        output_instructions: &mut Vec<Instruction>,
    ) {
        if let Some(static_address) = self.static_constants.read_only_address(place) {
            emit_addr_const(static_address, self.is_memory64, output_instructions);
            return;
        }
        if let Some(&param_ptr_loc) = self.place_ptr_locals.get(&place) {
            output_instructions.push(Instruction::LocalGet(param_ptr_loc));
            return;
        }
        let slot = if let Some(&s) = self.frame.slots.get(&place) {
            s
        } else {
            let (size, align, st, sc) = if let Some(&tid) = self.place_types.get(&place) {
                let l = self.layouts.get(tid);
                (
                    l.map_or(self.layouts.pointer_size, |x| x.size.max(1)),
                    l.map_or(self.layouts.pointer_align, |x| x.align.max(1)),
                    Some(tid),
                    None,
                )
            } else if let Some(&sc) = self.place_scalars.get(&place) {
                let (sz, al) = self.layouts.scalar_size_align(sc);
                (sz, al, None, Some(sc))
            } else {
                (
                    self.layouts.pointer_size * 2,
                    self.layouts.pointer_align,
                    None,
                    None,
                )
            };
            self.frame.alloc_place(place, size, align, st, sc)
        };
        output_instructions.push(Instruction::LocalGet(self.frame_ptr_local));
        if slot.offset > 0 {
            emit_addr_const(slot.offset, self.is_memory64, output_instructions);
            emit_addr_add(self.is_memory64, output_instructions);
        }
    }

    pub(in crate::wasm::lower) fn resolve_projection_addr(
        &mut self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        output_instructions: &mut Vec<Instruction>,
    ) -> (u64, Option<StructuralTypeId>, Option<ScalarType>) {
        self.record_place_ptr(place, output_instructions);
        let current_type = self.place_types.get(&place).copied();
        let cur_scalar = self.place_scalars.get(&place).copied();
        self.resolve_path_from(current_type, cur_scalar, path, output_instructions)
    }

    pub(in crate::wasm::lower) fn resolve_path_from(
        &mut self,
        mut current_type: Option<StructuralTypeId>,
        mut cur_scalar: Option<ScalarType>,
        path: &[StructuralPathSegment],
        output_instructions: &mut Vec<Instruction>,
    ) -> (u64, Option<StructuralTypeId>, Option<ScalarType>) {
        let mut cur_case: Option<StructuralCaseId> = None;
        let mut offset_acc = 0u64;

        for seg in path {
            match seg {
                StructuralPathSegment::Case(case_id) => {
                    cur_case = Some(*case_id);
                }
                StructuralPathSegment::Field(ident_idx) => {
                    if let Some(tid) = current_type
                        && let Some(decl) = terminal_psi::find_structural_type(
                            &self.body_plan.structural_types,
                            tid,
                        )
                        && let Some((_c, fdecl)) = decl.shape.fields_with_case().find(|(c, f)| {
                            f.identity == *ident_idx
                                && (cur_case.is_none()
                                    || c.map(|cd| cd.id) == cur_case
                                    || c.is_none())
                        })
                        && let Some((foff, _fsz, fty)) =
                            resolve_field_in_layout(self.layouts, tid, cur_case, fdecl.id)
                    {
                        offset_acc += foff;
                        current_type = fty.as_structural();
                        cur_scalar = fty.scalar_type();
                        cur_case = None;
                    }
                }
                StructuralPathSegment::FixedIndex(idx) => {
                    if let Some((
                        stride,
                        elem_ty,
                        elem_scalar,
                        is_indirect_view,
                        inline_data_offset,
                    )) = self.resolve_element_indexing(current_type)
                    {
                        if is_indirect_view {
                            emit_addr_load(offset_acc, self.is_memory64, output_instructions);
                            offset_acc = 0;
                        } else {
                            offset_acc += inline_data_offset;
                        }
                        offset_acc += idx.saturating_mul(stride);
                        current_type = elem_ty;
                        cur_scalar = elem_scalar;
                        cur_case = None;
                    }
                }
                StructuralPathSegment::RuntimeIndex { index, .. } => {
                    if let Some((
                        stride,
                        elem_ty,
                        elem_scalar,
                        is_indirect_view,
                        inline_data_offset,
                    )) = self.resolve_element_indexing(current_type)
                    {
                        if is_indirect_view {
                            emit_addr_load(offset_acc, self.is_memory64, output_instructions);
                            offset_acc = 0;
                        } else {
                            offset_acc += inline_data_offset;
                        }
                        self.push_value_as_addr_unchecked(*index, output_instructions);
                        crate::wasm::lower::ops::emit_stride_mul(
                            stride,
                            self.is_memory64,
                            output_instructions,
                        );
                        emit_addr_add(self.is_memory64, output_instructions);
                        current_type = elem_ty;
                        cur_scalar = elem_scalar;
                        cur_case = None;
                    }
                }
                StructuralPathSegment::Referent => {
                    emit_addr_load(
                        offset_acc + u64::from(self.layouts.reference_layout.address_byte_offset),
                        self.is_memory64,
                        output_instructions,
                    );
                    offset_acc = 0;
                    let (rty, rsc) = self.resolve_referent_type(current_type);
                    current_type = rty;
                    cur_scalar = rsc;
                    cur_case = None;
                }
                StructuralPathSegment::AllElements
                | StructuralPathSegment::FixedRange { .. }
                | StructuralPathSegment::RepresentationView { .. } => {}
            }
        }
        (offset_acc, current_type, cur_scalar)
    }

    pub(in crate::wasm::lower) fn resolve_referent_type(
        &self,
        current_type: Option<StructuralTypeId>,
    ) -> (Option<StructuralTypeId>, Option<ScalarType>) {
        let Some(tid) = current_type else {
            return (None, None);
        };
        let Some(decl) = terminal_psi::find_structural_type(&self.body_plan.structural_types, tid)
        else {
            return (None, None);
        };
        if let terminal_psi::StructuralTypeShape::Reference { referent, .. } = &decl.shape {
            let scalar = self.layouts.get(*referent).and_then(|l| match l.kind {
                crate::wasm::memory::WasmTypeLayoutKind::Scalar(sc) => Some(sc),
                crate::wasm::memory::WasmTypeLayoutKind::Empty
                | crate::wasm::memory::WasmTypeLayoutKind::PointerSized
                | crate::wasm::memory::WasmTypeLayoutKind::FatDescriptor
                | crate::wasm::memory::WasmTypeLayoutKind::Reference(_)
                | crate::wasm::memory::WasmTypeLayoutKind::FixedBytes { .. }
                | crate::wasm::memory::WasmTypeLayoutKind::Record { .. }
                | crate::wasm::memory::WasmTypeLayoutKind::Sum { .. } => None,
            });
            (Some(*referent), scalar)
        } else {
            (None, None)
        }
    }

    pub(in crate::wasm::lower) fn resolve_element_indexing(
        &self,
        current_type: Option<StructuralTypeId>,
    ) -> Option<(u64, Option<StructuralTypeId>, Option<ScalarType>, bool, u64)> {
        // Returns `(stride, elem_ty, elem_scalar, is_indirect_view, inline_data_offset)`
        let tid = current_type?;
        let declaration =
            terminal_psi::find_structural_type(&self.body_plan.structural_types, tid)?;
        match &declaration.shape {
            terminal_psi::StructuralTypeShape::FixedArray { element, .. } => {
                let (stride, elem_scalar) = self.layouts.get(*element).map_or((1, None), |l| {
                    let s = crate::wasm::memory::align_up(l.size.max(1), l.align.max(1));
                    let sc = match l.kind {
                        crate::wasm::memory::WasmTypeLayoutKind::Scalar(sc) => Some(sc),
                        crate::wasm::memory::WasmTypeLayoutKind::Empty
                        | crate::wasm::memory::WasmTypeLayoutKind::PointerSized
                        | crate::wasm::memory::WasmTypeLayoutKind::FatDescriptor
                        | crate::wasm::memory::WasmTypeLayoutKind::Reference(_)
                        | crate::wasm::memory::WasmTypeLayoutKind::FixedBytes { .. }
                        | crate::wasm::memory::WasmTypeLayoutKind::Record { .. }
                        | crate::wasm::memory::WasmTypeLayoutKind::Sum { .. } => None,
                    };
                    (s, sc)
                });
                Some((stride, Some(*element), elem_scalar, false, 0))
            }
            terminal_psi::StructuralTypeShape::ElementView { element, .. } => {
                let (stride, elem_scalar) = self.layouts.get(*element).map_or((1, None), |l| {
                    let s = crate::wasm::memory::align_up(l.size.max(1), l.align.max(1));
                    let sc = match l.kind {
                        crate::wasm::memory::WasmTypeLayoutKind::Scalar(sc) => Some(sc),
                        crate::wasm::memory::WasmTypeLayoutKind::Empty
                        | crate::wasm::memory::WasmTypeLayoutKind::PointerSized
                        | crate::wasm::memory::WasmTypeLayoutKind::FatDescriptor
                        | crate::wasm::memory::WasmTypeLayoutKind::Reference(_)
                        | crate::wasm::memory::WasmTypeLayoutKind::FixedBytes { .. }
                        | crate::wasm::memory::WasmTypeLayoutKind::Record { .. }
                        | crate::wasm::memory::WasmTypeLayoutKind::Sum { .. } => None,
                    };
                    (s, sc)
                });
                Some((stride, Some(*element), elem_scalar, true, 0))
            }
            terminal_psi::StructuralTypeShape::ByteSequence(carrier) => match carrier {
                terminal_psi::ByteSequenceCarrier::BoundedOwned { .. } => {
                    Some((1, None, None, false, self.layouts.pointer_size))
                }
                terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                | terminal_psi::ByteSequenceCarrier::BoundedView { .. } => {
                    Some((1, None, None, true, 0))
                }
            },
            terminal_psi::StructuralTypeShape::Opaque
            | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
            | terminal_psi::StructuralTypeShape::Reference { .. }
            | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
            | terminal_psi::StructuralTypeShape::Record { .. }
            | terminal_psi::StructuralTypeShape::Sum { .. }
            | terminal_psi::StructuralTypeShape::Mixed { .. }
            | terminal_psi::StructuralTypeShape::TargetSum { .. }
            | terminal_psi::StructuralTypeShape::AtomicCell(_)
            | terminal_psi::StructuralTypeShape::TypeParameter => None,
        }
    }

    pub(in crate::wasm::lower) fn resolve_canonical_projection_addr(
        &mut self,
        place: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        output_instructions: &mut Vec<Instruction>,
    ) -> (u64, Option<StructuralTypeId>) {
        self.record_place_ptr(place, output_instructions);
        let mut current_type = self.place_types.get(&place).copied();
        let mut cur_case: Option<StructuralCaseId> = None;
        let mut offset_acc = 0u64;
        for seg in path {
            match seg {
                CanonicalStructuralPathSegment::Case(case_id) => {
                    cur_case = Some(*case_id);
                }
                CanonicalStructuralPathSegment::Field(fid) => {
                    if let Some(tid) = current_type
                        && let Some((foff, _, fty)) =
                            resolve_field_in_layout(self.layouts, tid, cur_case, *fid)
                    {
                        offset_acc += foff;
                        current_type = fty.as_structural();
                        cur_case = None;
                    }
                }
                CanonicalStructuralPathSegment::FixedIndex(idx) => {
                    if let Some((stride, elem_ty, _, is_indirect_view, inline_data_offset)) =
                        self.resolve_element_indexing(current_type)
                    {
                        if is_indirect_view {
                            emit_addr_load(offset_acc, self.is_memory64, output_instructions);
                            offset_acc = 0;
                        } else {
                            offset_acc += inline_data_offset;
                        }
                        offset_acc += idx.saturating_mul(stride);
                        current_type = elem_ty;
                        cur_case = None;
                    }
                }
                CanonicalStructuralPathSegment::Referent => {
                    emit_addr_load(
                        offset_acc + u64::from(self.layouts.reference_layout.address_byte_offset),
                        self.is_memory64,
                        output_instructions,
                    );
                    offset_acc = 0;
                    let (rty, _) = self.resolve_referent_type(current_type);
                    current_type = rty;
                    cur_case = None;
                }
            }
        }
        (offset_acc, current_type)
    }

    pub(in crate::wasm::lower) fn field_offset_for_case(
        &self,
        tid: StructuralTypeId,
        case_hint: StructuralCaseId,
        field_id: StructuralFieldId,
    ) -> Option<(u64, u64)> {
        resolve_field_in_layout(self.layouts, tid, Some(case_hint), field_id)
            .map(|(off, sz, _)| (off, sz))
    }

    pub(in crate::wasm::lower) fn emit_cleanup_actions(
        &mut self,
        actions: &[TerminalAffineCleanupAction],
        output_instructions: &mut Vec<Instruction>,
    ) {
        for act in actions {
            if let TerminalAffineCleanupAction::InvokeOwned(inv) = act
                && let Some((wasm_func_idx, has_params, result_len)) =
                    self.fn_metas.get(&inv.cleanup_machine).map(|m| {
                        (
                            m.wasm_func_idx,
                            !m.sig.params.is_empty(),
                            m.sig.results.len(),
                        )
                    })
            {
                if has_params {
                    self.record_place_ptr(inv.subject.place, output_instructions);
                }
                output_instructions.push(Instruction::Call(wasm_func_idx));
                for _ in 0..result_len {
                    output_instructions.push(Instruction::Drop);
                }
            }
        }
    }
}

pub(in crate::wasm::lower) fn lower_single_function(
    function: &AbstractFunction,
    vector_plan: Option<&AbstractOperationPlan>,
    meta: &CompiledFunctionMeta,
    body_plan: &AbstractOperationPlan,
    import_plan: &WasmImportPlan,
    fixed_activations: &FlatIdMap<BoundaryMachineId, target_vocabulary::FixedActivationCall>,
    compiler_builtins: &FlatIdMap<BoundaryMachineId, target_vocabulary::CompilerBuiltinExecution>,
    installed_calls: &FlatIdMap<MachineId, Vec<(InvocationSite, BoundaryMachineId, MachineId)>>,
    fn_metas: &FlatIdMap<MachineId, CompiledFunctionMeta>,
    table_slots: &FlatIdMap<MachineId, u32>,
    worker_layouts: &FlatIdMap<MachineId, WorkerCoroutineLayout>,
    layouts: &WasmLayouts,
    static_constants: &crate::wasm::lower::const_data::FunctionStaticConstants,
    arena: &mut MemoryArena,
    stack_limit: u64,
    is_memory64: bool,
    addr_ty: ValType,
    types: &mut Vec<FuncType>,
) -> Result<(DefinedFunction, u64), Vec<Diagnostic>> {
    let param_count = meta.sig.params.len() as u32;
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
        coro: None,
        layouts,
        static_constants,
        arena,
        types,
        is_memory64,
        addr_ty,
        stack_limit,
        param_count,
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

    let mut parameter_cursor = 0u32;
    for parameter in function.parameters.iter() {
        let vt = scalar_to_val_type(parameter.scalar_type, is_memory64);
        ctx.value_locals
            .insert(parameter.value, (parameter_cursor, vt));
        ctx.value_scalars
            .insert(parameter.value, parameter.scalar_type);
        parameter_cursor += 1;
    }
    for structural_parameter in function.structural_parameters.iter() {
        ctx.place_ptr_locals
            .insert(structural_parameter.place, parameter_cursor);
        ctx.place_types.insert(
            structural_parameter.place,
            structural_parameter.structural_type,
        );
        parameter_cursor += 1;
    }
    if meta.sret_size.is_some() {
        ctx.sret_param_local = Some(parameter_cursor);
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
    let mut block_param_locals = BlockParamLocals::with_block_capacity(function.blocks.len());
    let mut block_borrowed_places = BlockBorrowedPlaces::with_block_capacity(function.blocks.len());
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
                let ptr_loc = ctx.alloc_local(addr_ty);
                ctx.place_ptr_locals
                    .insert(structural_parameter.place, ptr_loc);
                block_param_locals.push_local(ptr_loc, addr_ty);
                block_borrowed_places.push_place(structural_parameter.place);
            }
        }
        block_param_locals.finish_block();
        block_borrowed_places.finish_block();
    }

    for (block_index, block) in function.blocks.iter().enumerate() {
        let mut blk_insns = Vec::new();
        if let Some(plan) = vector_plan {
            crate::wasm::lower::vectorize::prepend(plan, function, block, &mut ctx, &mut blk_insns);
        }
        let mut term_opt = None;
        for operation in &block.operations {
            if let Some(term) = try_lower_terminator_op(
                operation,
                block,
                &block_idx_map,
                &block_borrowed_places,
                &mut extra_cfg_blocks,
                &mut next_cfg_id,
                &mut ctx,
                &mut blk_insns,
            )? {
                term_opt = Some(term);
            } else {
                crate::wasm::lower::ops::lower_operation(operation, &mut ctx, &mut blk_insns)?;
            }
        }
        let terminator =
            term_opt.unwrap_or_else(|| CfgTerminator::Terminal(vec![Instruction::Unreachable]));
        cfg_blocks.push(CfgBlock {
            id: block_idx_map[&block.block],
            param_locals: block_param_locals.for_block_vec(block_index),
            ops: blk_insns,
            terminator,
        });
    }
    cfg_blocks.extend(extra_cfg_blocks);

    let entry_cfg_id = block_idx_map
        .get(&function.entry)
        .copied()
        .unwrap_or(CfgBlockId(0));
    let first_ssa_local = param_count + 7;
    alias_single_predecessor_block_params(
        &mut cfg_blocks,
        entry_cfg_id,
        param_count,
        first_ssa_local,
    );

    let structured = structure_cfg(&cfg_blocks, entry_cfg_id, &mut |vt| {
        let loc = ctx.param_count + ctx.extra_locals.len() as u32;
        ctx.extra_locals.push(vt);
        loc
    });

    let frame_size = ctx.frame.total_frame_size();
    let mut final_body = Vec::new();
    emit_shadow_stack_prologue(
        frame_size,
        ctx.stack_limit,
        is_memory64,
        ctx.frame_ptr_local,
        &mut final_body,
    );

    let mut body_ops = Vec::new();
    emit_structured_cfg(
        &structured,
        &mut |vt| {
            let loc = ctx.param_count + ctx.extra_locals.len() as u32;
            ctx.extra_locals.push(vt);
            loc
        },
        &mut |ops, out| out.extend_from_slice(ops),
        &mut body_ops,
    );

    // Inject the shadow-stack epilogue immediately before every `Return` so early returns
    // cannot leak frame space; we defer this until after `emit_structured_cfg` because `frame_size`
    // is only finalized once all blocks are lowered.
    if frame_size > 0 {
        for instruction in body_ops {
            if matches!(instruction, Instruction::Return) {
                emit_shadow_stack_epilogue(frame_size, is_memory64, &mut final_body);
                final_body.push(Instruction::Return);
            } else {
                final_body.push(instruction);
            }
        }
    } else {
        final_body.extend(body_ops);
    }

    if !meta.sig.results.is_empty()
        && !matches!(
            final_body.last(),
            Some(Instruction::Return | Instruction::Unreachable)
        )
    {
        final_body.push(Instruction::Unreachable);
    }

    Ok((
        DefinedFunction {
            type_idx: meta.type_idx,
            name: Some(format!("fn_{}", function.machine.get()).into()),
            locals: ctx.extra_locals,
            body: final_body,
        },
        frame_size,
    ))
}

pub(in crate::wasm::lower) fn try_direct_borrowed_pass_through(
    target_borrowed_places: &[PlaceId],
    bindings: &[abstract_operations::AbstractStructuralBinding],
    context: &FnLowerCtx<'_>,
) -> Option<Vec<u32>> {
    if bindings.len() != target_borrowed_places.len() {
        return None;
    }
    let mut result = Vec::with_capacity(target_borrowed_places.len());
    for target_place in target_borrowed_places {
        let binding = bindings
            .iter()
            .find(|candidate| candidate.parameter == *target_place)?;
        if !binding.argument.path.is_empty() {
            return None;
        }
        let ptr_local = *context.place_ptr_locals.get(&binding.argument.place)?;
        result.push(ptr_local);
    }
    Some(result)
}

pub(in crate::wasm::lower) fn copy_structural_bindings(
    target_borrowed_places: &[PlaceId],
    bindings: &[abstract_operations::AbstractStructuralBinding],
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Vec<u32> {
    if let Some(direct_locals) =
        try_direct_borrowed_pass_through(target_borrowed_places, bindings, context)
    {
        return direct_locals;
    }
    let mut bound_ptrs: FlatIdMap<PlaceId, u32> = FlatIdMap::new();
    for sb in bindings {
        if target_borrowed_places.contains(&sb.parameter) {
            let ptr_loc = context.resolve_structural_arg_ptr(
                sb.argument.place,
                &sb.argument.path,
                output_instructions,
            );
            bound_ptrs.insert(sb.parameter, ptr_loc);
        } else {
            let (arg_off, arg_tid, _) = context.resolve_projection_addr(
                sb.argument.place,
                &sb.argument.path,
                output_instructions,
            );
            if arg_off > 0 {
                emit_addr_const(arg_off, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
            output_instructions.push(Instruction::LocalSet(context.tmp_addr_b));
            if let Some(tid) = arg_tid {
                context.place_types.or_insert(sb.parameter, tid);
            }
            context.record_place_ptr(sb.parameter, output_instructions);
            output_instructions.push(Instruction::LocalGet(context.tmp_addr_b));
            let sz = context
                .place_types
                .get(&sb.parameter)
                .and_then(|tid| context.layouts.get(*tid))
                .map_or(context.layouts.pointer_size, |l| l.size);
            emit_memory_copy_const_len(sz, context.is_memory64, output_instructions);
        }
    }
    target_borrowed_places
        .iter()
        .map(|p| {
            bound_ptrs.get(p).copied().unwrap_or_else(|| {
                let z = context.alloc_local(context.addr_ty);
                emit_addr_const(0, context.is_memory64, output_instructions);
                output_instructions.push(Instruction::LocalSet(z));
                z
            })
        })
        .collect()
}

/// Flat CSR of block parameter `(local, ValType)` entries per block index, avoiding
/// per-block `Vec` allocations during the initial pass (including empty allocations
/// for blocks with only owned structural parameters).
pub(in crate::wasm::lower) struct BlockParamLocals {
    offsets: Vec<u32>,
    locals: Vec<(u32, ValType)>,
}

impl BlockParamLocals {
    pub(in crate::wasm::lower) fn with_block_capacity(block_count: usize) -> Self {
        let mut offsets = Vec::with_capacity(block_count + 1);
        offsets.push(0);
        Self {
            offsets,
            locals: Vec::new(),
        }
    }

    #[inline]
    pub(in crate::wasm::lower) fn push_local(&mut self, local: u32, value_type: ValType) {
        self.locals.push((local, value_type));
    }

    #[inline]
    pub(in crate::wasm::lower) fn finish_block(&mut self) {
        let end = u32::try_from(self.locals.len()).expect("wasm block param local count fits u32");
        self.offsets.push(end);
    }

    #[inline]
    pub(in crate::wasm::lower) fn for_block_vec(&self, block_index: usize) -> Vec<(u32, ValType)> {
        let start = self.offsets[block_index] as usize;
        let end = self.offsets[block_index + 1] as usize;
        if start == end {
            Vec::new()
        } else {
            self.locals[start..end].to_vec()
        }
    }
}

/// Flat CSR of non-owned structural parameter places per `CfgBlockId`, avoiding
/// per-block `Vec<PlaceId>` heap allocations and `FlatIdMap` lookups on edges.
pub(in crate::wasm::lower) struct BlockBorrowedPlaces {
    offsets: Vec<u32>,
    places: Vec<PlaceId>,
}

impl BlockBorrowedPlaces {
    pub(in crate::wasm::lower) fn with_block_capacity(block_count: usize) -> Self {
        let mut offsets = Vec::with_capacity(block_count + 1);
        offsets.push(0);
        Self {
            offsets,
            places: Vec::new(),
        }
    }

    #[inline]
    pub(in crate::wasm::lower) fn push_place(&mut self, place: PlaceId) {
        self.places.push(place);
    }

    #[inline]
    pub(in crate::wasm::lower) fn finish_block(&mut self) {
        let end = u32::try_from(self.places.len()).expect("wasm borrowed place count fits u32");
        self.offsets.push(end);
    }

    #[inline]
    pub(in crate::wasm::lower) fn for_cfg_block(&self, id: CfgBlockId) -> &[PlaceId] {
        let offset_index = id.0;
        if offset_index + 1 >= self.offsets.len() {
            return &[];
        }
        let start = self.offsets[offset_index] as usize;
        let end = self.offsets[offset_index + 1] as usize;
        &self.places[start..end]
    }
}

pub(in crate::wasm::lower) fn try_lower_terminator_op(
    operation: &AbstractOperation,
    block: &AbstractBlock,
    block_idx_map: &FlatIdMap<BlockId, CfgBlockId>,
    block_borrowed_places: &BlockBorrowedPlaces,
    extra_cfg_blocks: &mut Vec<CfgBlock<Instruction>>,
    next_cfg_id: &mut usize,
    context: &mut FnLowerCtx<'_>,
    block_instructions: &mut Vec<Instruction>,
) -> Result<Option<CfgTerminator<Instruction>>, Vec<Diagnostic>> {
    match operation {
        AbstractOperation::Jump {
            target,
            structural_bindings,
            bindings,
            cleanup_actions,
            ..
        } => {
            let target_id = block_idx_map[target];
            let target_borrowed = block_borrowed_places.for_cfg_block(target_id);
            let extra_ptr_locs = copy_structural_bindings(
                target_borrowed,
                structural_bindings,
                context,
                block_instructions,
            );
            context.emit_cleanup_actions(cleanup_actions, block_instructions);
            let mut argument_locals: Vec<u32> = bindings
                .iter()
                .map(|b| {
                    let vt = scalar_to_val_type(b.scalar_type, context.is_memory64);
                    context.get_value_local(b.argument, vt)
                })
                .collect();
            argument_locals.extend(extra_ptr_locs);
            Ok(Some(CfgTerminator::Goto(CfgEdge {
                target: target_id,
                arg_locals: argument_locals,
            })))
        }
        AbstractOperation::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            let cond_loc = context.get_value_local(*condition, ValType::I32);
            let mut build_succ_edge = |succ: &abstract_operations::AbstractSuccessor| -> CfgEdge {
                let mut locs: Vec<u32> = succ
                    .bindings
                    .iter()
                    .map(|b| {
                        let vt = scalar_to_val_type(b.scalar_type, context.is_memory64);
                        context.get_value_local(b.argument, vt)
                    })
                    .collect();
                let target_id = block_idx_map[&succ.target];
                let target_borrowed = block_borrowed_places.for_cfg_block(target_id);
                if succ.cleanup_actions.is_empty()
                    && let Some(direct_ptrs) = try_direct_borrowed_pass_through(
                        target_borrowed,
                        &succ.structural_bindings,
                        context,
                    )
                {
                    locs.extend(direct_ptrs);
                    return CfgEdge {
                        target: target_id,
                        arg_locals: locs,
                    };
                }
                if succ.structural_bindings.is_empty()
                    && succ.cleanup_actions.is_empty()
                    && target_borrowed.is_empty()
                {
                    CfgEdge {
                        target: target_id,
                        arg_locals: locs,
                    }
                } else {
                    let tramp_id = CfgBlockId(*next_cfg_id);
                    *next_cfg_id += 1;
                    let mut tramp_ops = Vec::new();
                    let extra_ptr_locs = copy_structural_bindings(
                        target_borrowed,
                        &succ.structural_bindings,
                        context,
                        &mut tramp_ops,
                    );
                    context.emit_cleanup_actions(&succ.cleanup_actions, &mut tramp_ops);
                    locs.extend(extra_ptr_locs);
                    extra_cfg_blocks.push(CfgBlock {
                        id: tramp_id,
                        param_locals: Vec::new(),
                        ops: tramp_ops,
                        terminator: CfgTerminator::Goto(CfgEdge {
                            target: target_id,
                            arg_locals: locs,
                        }),
                    });
                    CfgEdge {
                        target: tramp_id,
                        arg_locals: Vec::new(),
                    }
                }
            };
            let then_edge = build_succ_edge(when_true);
            let else_edge = build_succ_edge(when_false);
            Ok(Some(CfgTerminator::Branch {
                cond_ops: vec![Instruction::LocalGet(cond_loc)],
                then_edge,
                else_edge,
            }))
        }
        AbstractOperation::StructuralCase {
            source,
            path,
            cases,
            ..
        } => {
            let mut tag_ops = Vec::new();
            let (src_off, tid_opt, _) =
                context.resolve_projection_addr(*source, path, &mut tag_ops);
            if src_off > 0 {
                emit_addr_const(src_off, context.is_memory64, &mut tag_ops);
                emit_addr_add(context.is_memory64, &mut tag_ops);
            }
            let source_pointer_location = context.alloc_local(context.addr_ty);
            tag_ops.push(Instruction::LocalSet(source_pointer_location));
            let tag_cases = tid_opt
                .and_then(|tid| {
                    emit_read_sum_tag_i32(
                        context.layouts,
                        tid,
                        source_pointer_location,
                        &mut tag_ops,
                    )
                })
                .unwrap_or(&[]);

            let mut switch_cases = Vec::with_capacity(cases.len());
            for edge in cases {
                let tag_val = tag_cases
                    .iter()
                    .find(|case_layout| case_layout.id == edge.case)
                    .map(|case_layout| case_layout.tag_value)
                    .unwrap_or(0);
                let target_id = block_idx_map[&edge.target];
                let target_borrowed = block_borrowed_places.for_cfg_block(target_id);
                if edge.payloads.is_empty()
                    && edge.structural_bindings.is_empty()
                    && edge.cleanup_actions.is_empty()
                    && target_borrowed.is_empty()
                {
                    switch_cases.push((
                        tag_val,
                        CfgEdge {
                            target: target_id,
                            arg_locals: Vec::new(),
                        },
                    ));
                } else {
                    let tramp_id = CfgBlockId(*next_cfg_id);
                    *next_cfg_id += 1;
                    let mut tramp_ops = Vec::new();
                    let mut argument_locals =
                        Vec::with_capacity(edge.payloads.len() + target_borrowed.len());
                    for payload in &edge.payloads {
                        let vt = scalar_to_val_type(payload.scalar_type, context.is_memory64);
                        let destination = context.alloc_local(vt);
                        if let Some(tid) = tid_opt
                            && let Some((off, _)) =
                                context.field_offset_for_case(tid, edge.case, payload.field)
                        {
                            tramp_ops.push(Instruction::LocalGet(source_pointer_location));
                            emit_scalar_load(
                                payload.scalar_type,
                                off,
                                context.is_memory64,
                                &mut tramp_ops,
                            );
                            tramp_ops.push(Instruction::LocalSet(destination));
                        }
                        argument_locals.push(destination);
                    }
                    let extra_ptr_locs = copy_structural_bindings(
                        target_borrowed,
                        &edge.structural_bindings,
                        context,
                        &mut tramp_ops,
                    );
                    context.emit_cleanup_actions(&edge.cleanup_actions, &mut tramp_ops);
                    argument_locals.extend(extra_ptr_locs);
                    extra_cfg_blocks.push(CfgBlock {
                        id: tramp_id,
                        param_locals: Vec::new(),
                        ops: tramp_ops,
                        terminator: CfgTerminator::Goto(CfgEdge {
                            target: target_id,
                            arg_locals: argument_locals,
                        }),
                    });
                    switch_cases.push((
                        tag_val,
                        CfgEdge {
                            target: tramp_id,
                            arg_locals: Vec::new(),
                        },
                    ));
                }
            }
            let default_edge = switch_cases
                .pop()
                .map(|(_, e)| e)
                .unwrap_or_else(|| CfgEdge {
                    target: block_idx_map[&block.block],
                    arg_locals: Vec::new(),
                });
            Ok(Some(CfgTerminator::Switch {
                scrutinee_ops: tag_ops,
                cases: switch_cases,
                default_edge,
            }))
        }
        AbstractOperation::Return {
            value,
            scalar_type,
            cleanup_actions,
            ..
        } => {
            let mut term_ops = Vec::new();
            context.emit_cleanup_actions(cleanup_actions, &mut term_ops);
            let res_vt = scalar_to_val_type(*scalar_type, context.is_memory64);
            let vloc = context.get_value_local(*value, res_vt);
            if let Some(coro) = context.coro.as_ref() {
                term_ops.push(Instruction::LocalGet(coro.ctrl_ptr_local));
                term_ops.push(Instruction::LocalGet(vloc));
                emit_scalar_store(
                    *scalar_type,
                    coro.res_offset,
                    context.is_memory64,
                    &mut term_ops,
                );
                emit_coro_mark_returned(coro.ctrl_ptr_local, &mut term_ops);
            } else {
                term_ops.push(Instruction::LocalGet(vloc));
            }
            term_ops.push(Instruction::Return);
            Ok(Some(CfgTerminator::Terminal(term_ops)))
        }
        AbstractOperation::ReturnUnit {
            cleanup_actions, ..
        } => {
            let mut term_ops = Vec::new();
            context.emit_cleanup_actions(cleanup_actions, &mut term_ops);
            if let Some(coro) = context.coro.as_ref() {
                emit_coro_mark_returned(coro.ctrl_ptr_local, &mut term_ops);
            }
            term_ops.push(Instruction::Return);
            Ok(Some(CfgTerminator::Terminal(term_ops)))
        }
        AbstractOperation::ReturnStructural {
            source,
            cleanup_actions,
            ..
        } => {
            let mut term_ops = Vec::new();
            if let (Some(sret_loc), Some(sret_sz)) =
                (context.sret_param_local, context.meta.sret_size)
            {
                term_ops.push(Instruction::LocalGet(sret_loc));
                context.record_place_ptr(*source, &mut term_ops);
                emit_memory_copy_const_len(sret_sz, context.is_memory64, &mut term_ops);
            }
            context.emit_cleanup_actions(cleanup_actions, &mut term_ops);
            if let Some(coro) = context.coro.as_ref() {
                emit_coro_mark_returned(coro.ctrl_ptr_local, &mut term_ops);
            }
            term_ops.push(Instruction::Return);
            Ok(Some(CfgTerminator::Terminal(term_ops)))
        }
        AbstractOperation::Crash { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::PrivilegeExit { .. } => Ok(Some(CfgTerminator::Terminal(vec![
            Instruction::Unreachable,
        ]))),
        AbstractOperation::InvokeNoNormal {
            callee,
            arguments,
            structural_arguments,
            ..
        } => {
            let mut term_ops = Vec::new();
            let fn_metas = context.fn_metas;
            if let Some(callee_meta) = fn_metas.get(callee) {
                for (i, &arg_v) in arguments.iter().enumerate() {
                    let vt = callee_meta
                        .sig
                        .params
                        .get(i)
                        .copied()
                        .unwrap_or(ValType::I32);
                    context.push_arg_as_type(arg_v, vt, &mut term_ops);
                }
                for sa in structural_arguments {
                    let (off, _, _) =
                        context.resolve_projection_addr(sa.place, &sa.path, &mut term_ops);
                    if off > 0 {
                        emit_addr_const(off, context.is_memory64, &mut term_ops);
                        emit_addr_add(context.is_memory64, &mut term_ops);
                    }
                }
                term_ops.push(Instruction::Call(callee_meta.wasm_func_idx));
                for _ in 0..callee_meta.sig.results.len() {
                    term_ops.push(Instruction::Drop);
                }
            }
            term_ops.push(Instruction::Unreachable);
            Ok(Some(CfgTerminator::Terminal(term_ops)))
        }
        AbstractOperation::ExternalCompletion {
            psi_edge,
            boundary,
            arguments,
            structural_arguments,
            ..
        } => {
            let mut term_ops = Vec::new();
            crate::wasm::lower::ops_ext::lower_boundary_call_inner(
                *boundary,
                Some(InvocationSite::ExternalCompletion(*psi_edge)),
                arguments,
                structural_arguments,
                None,
                context,
                &mut term_ops,
            )?;
            term_ops.push(Instruction::Unreachable);
            Ok(Some(CfgTerminator::Terminal(term_ops)))
        }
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
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::WideIntegerConstant { .. }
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
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. } => Ok(None),
    }
}

/// Packs `STATE_DONE` (`-1i32` at `+0`) and `OUTCOME_RETURNED` (`0i32` at `+4`)
/// into a single little-endian `i64.store`, then pushes `OUTCOME_RETURNED` (`0i32`).
fn emit_coro_mark_returned(ctrl_ptr_local: u32, output_instructions: &mut Vec<Instruction>) {
    const {
        assert!(STATE_TAG_OFFSET == 0 && OUTCOME_TAG_OFFSET == 4);
    }
    let packed = u64::from(STATE_DONE as u32) | (u64::from(OUTCOME_RETURNED as u32) << 32);
    output_instructions.push(Instruction::LocalGet(ctrl_ptr_local));
    output_instructions.push(Instruction::I64Const(packed as i64));
    output_instructions.push(Instruction::I64Store(MemArg {
        align: 0,
        offset: STATE_TAG_OFFSET,
    }));
    output_instructions.push(Instruction::I32Const(OUTCOME_RETURNED));
}

/// Aliases parameters of reachable non-entry blocks that have a single incoming
/// CFG edge to their unique incoming argument locals (excluding scratch temps).
/// Because single-predecessor blocks are strictly dominated by their predecessor,
/// forwarding these SSA/pointer locals eliminates redundant loop-entry and
/// loop-invariant backedge copies.
fn alias_single_predecessor_block_params(
    cfg_blocks: &mut [CfgBlock<Instruction>],
    entry_id: CfgBlockId,
    parameter_count: u32,
    first_ssa_local: u32,
) {
    let block_count = cfg_blocks.len();
    if block_count < 2 {
        return;
    }
    let by_id: FlatIdMap<CfgBlockId, usize> = cfg_blocks
        .iter()
        .enumerate()
        .map(|(index, block)| (block.id, index))
        .collect();
    let Some(&entry_index) = by_id.get(&entry_id) else {
        return;
    };

    let mut reachable = vec![false; block_count];
    reachable[entry_index] = true;
    let mut worklist = vec![entry_index];
    while let Some(block_index) = worklist.pop() {
        let mut visit = |edge: &CfgEdge| {
            if let Some(&target_index) = by_id.get(&edge.target)
                && !reachable[target_index]
            {
                reachable[target_index] = true;
                worklist.push(target_index);
            }
        };
        match &cfg_blocks[block_index].terminator {
            CfgTerminator::Goto(edge) => visit(edge),
            CfgTerminator::Branch {
                then_edge,
                else_edge,
                ..
            } => {
                visit(then_edge);
                visit(else_edge);
            }
            CfgTerminator::Switch {
                cases,
                default_edge,
                ..
            } => {
                for (_, edge) in cases {
                    visit(edge);
                }
                visit(default_edge);
            }
            CfgTerminator::Terminal(_) => {}
        }
    }

    // Record incoming edge counts and the unique incoming `(source_block_index, edge_slot)`
    // for every reachable non-entry block.
    let mut incoming_count = vec![0u32; block_count];
    let mut single_arguments: Vec<Option<Vec<u32>>> = vec![None; block_count];
    for (block_index, block) in cfg_blocks.iter().enumerate() {
        if !reachable[block_index] {
            continue;
        }
        let mut record_edge = |edge: &CfgEdge| {
            if let Some(&target_index) = by_id.get(&edge.target) {
                incoming_count[target_index] = incoming_count[target_index].saturating_add(1);
                if incoming_count[target_index] == 1 {
                    single_arguments[target_index] = Some(edge.arg_locals.clone());
                } else {
                    single_arguments[target_index] = None;
                }
            }
        };
        match &block.terminator {
            CfgTerminator::Goto(edge) => record_edge(edge),
            CfgTerminator::Branch {
                then_edge,
                else_edge,
                ..
            } => {
                record_edge(then_edge);
                record_edge(else_edge);
            }
            CfgTerminator::Switch {
                cases,
                default_edge,
                ..
            } => {
                for (_, edge) in cases {
                    record_edge(edge);
                }
                record_edge(default_edge);
            }
            CfgTerminator::Terminal(_) => {}
        }
    }

    // Track locals directly written by instructions inside block bodies so we
    // never alias a block parameter whose local is mutated imperatively.
    let mut written_in_body: FlatIdMap<u32, bool> = FlatIdMap::new();
    let mut scan_ops = |ops: &[Instruction]| {
        for instruction in ops {
            if let Instruction::LocalSet(local) | Instruction::LocalTee(local) = *instruction {
                written_in_body.insert(local, true);
            }
        }
    };
    for block in cfg_blocks.iter() {
        scan_ops(&block.ops);
        match &block.terminator {
            CfgTerminator::Branch { cond_ops, .. } => scan_ops(cond_ops),
            CfgTerminator::Switch { scrutinee_ops, .. } => scan_ops(scrutinee_ops),
            CfgTerminator::Terminal(ops) => scan_ops(ops),
            CfgTerminator::Goto(_) => {}
        }
    }

    let mut raw_alias: FlatIdMap<u32, u32> = FlatIdMap::new();
    let mut alias_count = 0usize;
    for (block_index, block) in cfg_blocks.iter().enumerate() {
        if block_index == entry_index || !reachable[block_index] || incoming_count[block_index] != 1
        {
            continue;
        }
        let Some(ref args) = single_arguments[block_index] else {
            continue;
        };
        if args.len() != block.param_locals.len() {
            continue;
        }
        for (&(param_local, _), &arg_local) in block.param_locals.iter().zip(args.iter()) {
            let argument_is_scratch = arg_local >= parameter_count && arg_local < first_ssa_local;
            if argument_is_scratch || arg_local == param_local {
                continue;
            }
            if written_in_body.get(&param_local).copied().unwrap_or(false) {
                continue;
            }
            raw_alias.insert(param_local, arg_local);
            alias_count += 1;
        }
    }

    if alias_count == 0 {
        return;
    }

    let max_chain = alias_count;
    let resolve = |local: u32| -> u32 {
        let mut current = local;
        for _ in 0..max_chain {
            match raw_alias.get(&current).copied() {
                Some(next) if next != current && next != local => current = next,
                _ => break,
            }
        }
        current
    };

    let rewrite_ops = |ops: &mut [Instruction]| {
        for instruction in ops {
            if let Instruction::LocalGet(local)
            | Instruction::LocalSet(local)
            | Instruction::LocalTee(local) = instruction
            {
                *local = resolve(*local);
            }
        }
    };
    let rewrite_edge = |edge: &mut CfgEdge| {
        for local in &mut edge.arg_locals {
            *local = resolve(*local);
        }
    };

    for block in cfg_blocks.iter_mut() {
        for (param_local, _) in &mut block.param_locals {
            *param_local = resolve(*param_local);
        }
        rewrite_ops(&mut block.ops);
        match &mut block.terminator {
            CfgTerminator::Goto(edge) => rewrite_edge(edge),
            CfgTerminator::Branch {
                cond_ops,
                then_edge,
                else_edge,
            } => {
                rewrite_ops(cond_ops);
                rewrite_edge(then_edge);
                rewrite_edge(else_edge);
            }
            CfgTerminator::Switch {
                scrutinee_ops,
                cases,
                default_edge,
            } => {
                rewrite_ops(scrutinee_ops);
                for (_, edge) in cases {
                    rewrite_edge(edge);
                }
                rewrite_edge(default_edge);
            }
            CfgTerminator::Terminal(ops) => rewrite_ops(ops),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn coro_mark_returned_packs_state_done_and_outcome_returned_in_one_i64_store() {
        let mut ops = Vec::new();
        emit_coro_mark_returned(7, &mut ops);
        assert_eq!(
            ops,
            vec![
                Instruction::LocalGet(7),
                Instruction::I64Const(0x0000_0000_FFFF_FFFF),
                Instruction::I64Store(MemArg {
                    align: 0,
                    offset: STATE_TAG_OFFSET,
                }),
                Instruction::I32Const(OUTCOME_RETURNED),
            ]
        );
    }
}
