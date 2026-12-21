// Lowers boundary calls (compiler builtins, admitted imports, installed providers, and fixed activations), atomic events, scalar IEEE-754 operations, and coroutine worker topological ordering.

use crate::wasm::id_table::FlatIdMap;

use abstract_operations::{
    AbstractAtomicEvent, AbstractAtomicReadModifyWrite, AbstractBoundaryResult, AbstractCallTarget,
    AbstractFunction, AbstractOperation, AbstractOperationPlan,
};
use diagnostics::Diagnostic;
use semantic_vocabulary::{
    BoundaryMachineId, IeeeFloatComparisonOperation, IeeeFloatFormat, IntegerSign, InvocationSite,
    MachineId, PlaceId, ScalarType, StructuralCaseId, StructuralTypeId, ValueId,
};
use target_vocabulary::{FixedActivationAction, FixedActivationCall};
use terminal_psi::{RecordFieldInitializer, RecordFieldValue, StructuralArgument};

use crate::wasm::codec::{BlockType, Instruction, MemArg, ValType};
use crate::wasm::lower::scalar::scalar_to_val_type;
use crate::wasm::lower::storage::{
    emit_addr_add, emit_addr_const, emit_addr_load, emit_addr_store, emit_memory_copy_const_len,
    emit_scalar_load, emit_scalar_store, resolve_field_in_layout,
};
use crate::wasm::memory::{WasmLayouts, WasmTypeLayoutKind};

use super::function::FnLowerCtx;
use target_lowering::stack::{RunAction, RunPlan};

pub(super) fn lower_boundary_call_inner(
    boundary: BoundaryMachineId,
    invocation_site: Option<InvocationSite>,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    ctx: &mut FnLowerCtx<'_>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    if let Some(builtin) = ctx.compiler_builtins.get(&boundary).copied() {
        match builtin {
            target_vocabulary::CompilerBuiltinExecution::WasmMemoryGrow => {
                let delta_local = ctx.alloc_local(ValType::I64);
                if let Some(&arg0) = arguments.first() {
                    ctx.push_value_as_i64(arg0, out);
                } else {
                    out.push(Instruction::I64Const(0));
                }
                out.push(Instruction::LocalSet(delta_local));
                let old_pages = ctx.tmp_i64_a;
                let new_end = ctx.tmp_addr_a;
                crate::wasm::memory64::emit_wasm_memory_grow(
                    ctx.is_memory64,
                    delta_local,
                    old_pages,
                    new_end,
                    out,
                );
                if let Some(AbstractBoundaryResult::Scalar(res)) = result {
                    let vt = scalar_to_val_type(res.scalar_type, ctx.is_memory64);
                    let dst = ctx.bind_value(res.value, vt);
                    ctx.value_scalars.insert(res.value, res.scalar_type);
                    if vt == ValType::I32 {
                        crate::wasm::memory64::emit_checked_u64_to_i32(ctx.tmp_i64_b, out);
                    }
                    out.push(Instruction::LocalSet(dst));
                } else {
                    out.push(Instruction::Drop);
                }
                return Ok(());
            }
            target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait32
            | target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait64
            | target_vocabulary::CompilerBuiltinExecution::WasmAtomicNotify => {
                let (addr_loc, scalar_arg_start) = if let Some(sa) = structural_arguments.first() {
                    (ctx.resolve_structural_arg_ptr(sa.place, &sa.path, out), 0)
                } else if let Some(&arg0) = arguments.first() {
                    ctx.push_value_as_addr(arg0, out);
                    let loc = ctx.alloc_local(ctx.addr_ty);
                    out.push(Instruction::LocalSet(loc));
                    (loc, 1)
                } else {
                    return Err(vec![Diagnostic::error(
                        "wasm threads builtin call missing target address operand",
                    )]);
                };
                match builtin {
                    target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait32 => {
                        let exp_loc = ctx.alloc_local(ValType::I32);
                        if let Some(&v) = arguments.get(scalar_arg_start) {
                            ctx.push_arg_as_type(v, ValType::I32, out);
                        } else {
                            out.push(Instruction::I32Const(0));
                        }
                        out.push(Instruction::LocalSet(exp_loc));
                        let to_loc = ctx.alloc_local(ValType::I64);
                        if let Some(&v) = arguments.get(scalar_arg_start + 1) {
                            ctx.push_arg_as_type(v, ValType::I64, out);
                        } else {
                            out.push(Instruction::I64Const(-1));
                        }
                        out.push(Instruction::LocalSet(to_loc));
                        crate::wasm::atomics::emit_atomic_wait32(
                            addr_loc,
                            exp_loc,
                            to_loc,
                            ctx.is_memory64,
                            out,
                        );
                    }
                    target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait64 => {
                        let exp_loc = ctx.alloc_local(ValType::I64);
                        if let Some(&v) = arguments.get(scalar_arg_start) {
                            ctx.push_arg_as_type(v, ValType::I64, out);
                        } else {
                            out.push(Instruction::I64Const(0));
                        }
                        out.push(Instruction::LocalSet(exp_loc));
                        let to_loc = ctx.alloc_local(ValType::I64);
                        if let Some(&v) = arguments.get(scalar_arg_start + 1) {
                            ctx.push_arg_as_type(v, ValType::I64, out);
                        } else {
                            out.push(Instruction::I64Const(-1));
                        }
                        out.push(Instruction::LocalSet(to_loc));
                        crate::wasm::atomics::emit_atomic_wait64(
                            addr_loc,
                            exp_loc,
                            to_loc,
                            ctx.is_memory64,
                            out,
                        );
                    }
                    target_vocabulary::CompilerBuiltinExecution::WasmAtomicNotify => {
                        let cnt_loc = ctx.alloc_local(ValType::I32);
                        if let Some(&v) = arguments.get(scalar_arg_start) {
                            ctx.push_arg_as_type(v, ValType::I32, out);
                        } else {
                            out.push(Instruction::I32Const(1));
                        }
                        out.push(Instruction::LocalSet(cnt_loc));
                        crate::wasm::atomics::emit_atomic_notify(
                            addr_loc,
                            cnt_loc,
                            ctx.is_memory64,
                            out,
                        );
                    }
                    target_vocabulary::CompilerBuiltinExecution::FixedActivation(_) | target_vocabulary::CompilerBuiltinExecution::EmptyRunRelease | target_vocabulary::CompilerBuiltinExecution::RunPartition(_) | target_vocabulary::CompilerBuiltinExecution::RunSlice(_) | target_vocabulary::CompilerBuiltinExecution::ByteRun(_) | target_vocabulary::CompilerBuiltinExecution::ZeroedRun | target_vocabulary::CompilerBuiltinExecution::CoreResident(_) | target_vocabulary::CompilerBuiltinExecution::CoreResidentPinnedFieldMut | target_vocabulary::CompilerBuiltinExecution::CoreEach(_) | target_vocabulary::CompilerBuiltinExecution::StaticInterrupt { .. } | target_vocabulary::CompilerBuiltinExecution::AccessLifecycle { .. } | target_vocabulary::CompilerBuiltinExecution::AccessorScalarAccess { .. } | target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32 | target_vocabulary::CompilerBuiltinExecution::ProgramImageRetainedSuffixStart | target_vocabulary::CompilerBuiltinExecution::ProgramStorageEntry | target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32 | target_vocabulary::CompilerBuiltinExecution::WasmMemoryGrow | target_vocabulary::CompilerBuiltinExecution::AlphaConsoleReadByte | target_vocabulary::CompilerBuiltinExecution::AlphaConsoleWriteByte | target_vocabulary::CompilerBuiltinExecution::NearestIeeeFloatArithmetic { .. } => unreachable!(),
                }
                if let Some(AbstractBoundaryResult::Scalar(res)) = result {
                    let vt = scalar_to_val_type(res.scalar_type, ctx.is_memory64);
                    let dst = ctx.bind_value(res.value, vt);
                    ctx.value_scalars.insert(res.value, res.scalar_type);
                    if vt == ValType::I64 {
                        out.push(Instruction::I64ExtendI32S);
                    }
                    out.push(Instruction::LocalSet(dst));
                } else {
                    out.push(Instruction::Drop);
                }
                return Ok(());
            }
            target_vocabulary::CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                operation,
                format,
            } => {
                emit_nearest_ieee_float_arithmetic(ctx, operation, format, arguments, result, out)?;
                return Ok(());
            }
            target_vocabulary::CompilerBuiltinExecution::CoreResident(_)
            | target_vocabulary::CompilerBuiltinExecution::CoreResidentPinnedFieldMut => {
                return Err(vec![Diagnostic::error(
                    "wasm target does not yet lower core::memory::resident operations",
                )]);
            }
            target_vocabulary::CompilerBuiltinExecution::CoreEach(_) => {
                return Err(vec![Diagnostic::error(
                    "wasm target does not yet lower core::memory::each operations",
                )]);
            }
            target_vocabulary::CompilerBuiltinExecution::ByteRun(_)
            | target_vocabulary::CompilerBuiltinExecution::ZeroedRun
            | target_vocabulary::CompilerBuiltinExecution::RunPartition(_)
            | target_vocabulary::CompilerBuiltinExecution::RunSlice(_)
            | target_vocabulary::CompilerBuiltinExecution::EmptyRunRelease => {
                let contract = ctx
                    .body_plan
                    .run(boundary)
                    .ok_or_else(|| vec![Diagnostic::error("missing lowered run contract")])?;
                let Some(AbstractBoundaryResult::Structural(place)) = result else {
                    return Err(vec![Diagnostic::error("missing structural run result")]);
                };
                if place.structural_type != contract.result.structural_type
                    || place.multiplicity != contract.result.multiplicity
                {
                    return Err(vec![Diagnostic::error(
                        "run result differs from its contract",
                    )]);
                }
                return match contract.action {
                    RunAction::Initialize(_) | RunAction::Retire => emit_wasm_byte_run(
                        ctx,
                        contract,
                        arguments,
                        structural_arguments,
                        result,
                        out,
                    ),
                    RunAction::Split(..) | RunAction::Merge => {
                        emit_partition(ctx, contract, arguments, structural_arguments, place, out)
                    }
                    RunAction::Slice(access) => emit_wasm_run_slice(
                        ctx,
                        contract,
                        access,
                        arguments,
                        structural_arguments,
                        result,
                        out,
                    ),
                    RunAction::Release(storage) => emit_wasm_empty_run_release(
                        ctx,
                        boundary,
                        storage,
                        arguments,
                        structural_arguments,
                        result,
                        out,
                    ),
                };
            }
            target_vocabulary::CompilerBuiltinExecution::FixedActivation(_)
                if ctx.fixed_activations.contains_key(&boundary) => {}
            other @ target_vocabulary::CompilerBuiltinExecution::FixedActivation(_)
            | other @ target_vocabulary::CompilerBuiltinExecution::StaticInterrupt { .. }
            | other @ target_vocabulary::CompilerBuiltinExecution::AccessLifecycle { .. }
            | other @ target_vocabulary::CompilerBuiltinExecution::AccessorScalarAccess { .. }
            | other @ target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32
            | other
            @ target_vocabulary::CompilerBuiltinExecution::ProgramImageRetainedSuffixStart
            | other @ target_vocabulary::CompilerBuiltinExecution::ProgramStorageEntry
            | other @ target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32
            | other @ target_vocabulary::CompilerBuiltinExecution::AlphaConsoleReadByte
            | other @ target_vocabulary::CompilerBuiltinExecution::AlphaConsoleWriteByte => {
                return Err(vec![Diagnostic::error(format!(
                    "compiler builtin {:?} is unsupported on Wasm target",
                    other
                ))]);
            }
        }
    }

    let fixed_activations = ctx.fixed_activations;
    let import_plan = ctx.import_plan;
    let fn_metas = ctx.fn_metas;
    if let Some(fixed_call) = fixed_activations.get(&boundary) {
        super::coroutine::lower_fixed_activation_boundary_call(
            fixed_call,
            boundary,
            arguments,
            structural_arguments,
            result,
            ctx,
            out,
        )?;
    } else if let Some(imp) = import_plan.get_by_boundary(boundary) {
        for (i, &arg_v) in arguments.iter().enumerate() {
            let vt = imp.sig.params.get(i).copied().unwrap_or(ValType::I32);
            ctx.push_arg_as_type(arg_v, vt, out);
        }
        for sa in structural_arguments {
            let (off, _, _) = ctx.resolve_projection_addr(sa.place, &sa.path, out);
            if off > 0 {
                emit_addr_const(off, ctx.is_memory64, out);
                emit_addr_add(ctx.is_memory64, out);
            }
        }
        out.push(Instruction::Call(imp.func_idx));
        if let Some(AbstractBoundaryResult::Scalar(res)) = result {
            let res_vt = imp.sig.results.first().copied().unwrap_or(ValType::I32);
            let dst = ctx.bind_value(res.value, res_vt);
            ctx.value_scalars.insert(res.value, res.scalar_type);
            out.push(Instruction::LocalSet(dst));
        } else {
            for _ in 0..imp.sig.results.len() {
                out.push(Instruction::Drop);
            }
        }
    } else if let Some(site) = invocation_site
        && let Some(callee_mid) =
            lookup_installed_call(ctx.installed_calls, ctx.meta.machine_id, site, boundary)
        && let Some(callee_meta) = fn_metas.get(&callee_mid)
    {
        for (i, &arg_v) in arguments.iter().enumerate() {
            let vt = callee_meta
                .sig
                .params
                .get(i)
                .copied()
                .unwrap_or(ValType::I32);
            ctx.push_arg_as_type(arg_v, vt, out);
        }
        for sa in structural_arguments {
            let (off, _, _) = ctx.resolve_projection_addr(sa.place, &sa.path, out);
            if off > 0 {
                emit_addr_const(off, ctx.is_memory64, out);
                emit_addr_add(ctx.is_memory64, out);
            }
        }
        if callee_meta.sret_size.is_some()
            && let Some(AbstractBoundaryResult::Structural(sret)) = result
        {
            ctx.place_types.insert(sret.place, sret.structural_type);
            ctx.record_place_ptr(sret.place, out);
        }
        out.push(Instruction::Call(callee_meta.wasm_func_idx));
        if let Some(AbstractBoundaryResult::Scalar(res)) = result {
            let vt = scalar_to_val_type(res.scalar_type, ctx.is_memory64);
            let dst = ctx.bind_value(res.value, vt);
            ctx.value_scalars.insert(res.value, res.scalar_type);
            out.push(Instruction::LocalSet(dst));
        } else {
            for _ in 0..callee_meta.sig.results.len() {
                out.push(Instruction::Drop);
            }
        }
    } else {
        let bm = ctx.body_plan.boundary_machine(boundary);
        return Err(vec![Diagnostic::error(format!(
            "wasm target cannot emit unadmitted boundary call {boundary:?} (zero ambient imports): decl={bm:?}"
        ))]);
    }
    Ok(())
}

struct WasmRunFieldLayout {
    extent_base_offset: u64,
    extent_base_scalar: ScalarType,
    extent_length_offset: u64,
    extent_length_scalar: ScalarType,
    run_storage_offset: u64,
    run_count_offset: u64,
    run_count_scalar: ScalarType,
}

fn resolve_wasm_run_fields(
    layouts: &WasmLayouts,
    run: terminal_semantics::RunDescriptorFields,
) -> Result<WasmRunFieldLayout, Vec<Diagnostic>> {
    let (extent_base_offset, _, extent_base_type) =
        resolve_field_in_layout(layouts, run.extent_type, None, run.base).ok_or_else(|| {
            vec![Diagnostic::error(
                "wasm run lowering could not resolve Extent.base field layout",
            )]
        })?;
    let terminal_psi::StructuralFieldType::Scalar(extent_base_scalar) = *extent_base_type else {
        return Err(vec![Diagnostic::error(
            "wasm run lowering requires scalar Extent.base field",
        )]);
    };
    let (extent_length_offset, _, extent_length_type) =
        resolve_field_in_layout(layouts, run.extent_type, None, run.length).ok_or_else(|| {
            vec![Diagnostic::error(
                "wasm run lowering could not resolve Extent.length field layout",
            )]
        })?;
    let terminal_psi::StructuralFieldType::Scalar(extent_length_scalar) = *extent_length_type
    else {
        return Err(vec![Diagnostic::error(
            "wasm run lowering requires scalar Extent.length field",
        )]);
    };
    let (run_storage_offset, _, _) =
        resolve_field_in_layout(layouts, run.run_type, None, run.storage_field).ok_or_else(
            || {
                vec![Diagnostic::error(
                    "wasm run lowering could not resolve Run.storage field layout",
                )]
            },
        )?;
    let (run_count_offset, _, run_count_type) =
        resolve_field_in_layout(layouts, run.run_type, None, run.count).ok_or_else(|| {
            vec![Diagnostic::error(
                "wasm run lowering could not resolve Run.count field layout",
            )]
        })?;
    let terminal_psi::StructuralFieldType::Scalar(run_count_scalar) = *run_count_type else {
        return Err(vec![Diagnostic::error(
            "wasm run lowering requires scalar Run.count field",
        )]);
    };
    Ok(WasmRunFieldLayout {
        extent_base_offset,
        extent_base_scalar,
        extent_length_offset,
        extent_length_scalar,
        run_storage_offset,
        run_count_offset,
        run_count_scalar,
    })
}

fn emit_local_as_addr(
    local_index: u32,
    local_type: ValType,
    ctx: &FnLowerCtx<'_>,
    out: &mut Vec<Instruction>,
) {
    out.push(Instruction::LocalGet(local_index));
    if local_type == ValType::I64 && ctx.addr_ty == ValType::I32 {
        crate::wasm::memory64::emit_checked_u64_to_i32(ctx.tmp_i64_b, out);
    } else if local_type == ValType::I32 && ctx.addr_ty == ValType::I64 {
        out.push(Instruction::I64ExtendI32U);
    }
}

fn emit_wasm_byte_run(
    ctx: &mut FnLowerCtx<'_>,
    contract: &RunPlan<'_>,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    match contract.action {
        RunAction::Initialize(element) => {
            let [source] = structural_arguments else {
                return Err(vec![Diagnostic::error(
                    "wasm byte-run initialization requires one owned extent",
                )]);
            };
            let Some(AbstractBoundaryResult::Structural(result_place)) = result else {
                return Err(vec![Diagnostic::error(
                    "wasm byte-run initialization requires a structural run result",
                )]);
            };
            if !arguments.is_empty() || source.access != terminal_psi::StructuralAccess::Owned {
                return Err(vec![Diagnostic::error(
                    "wasm byte-run initialization changed its admitted invocation",
                )]);
            }
            let fields = resolve_wasm_run_fields(
                ctx.layouts,
                contract
                    .run
                    .ok_or_else(|| vec![Diagnostic::error("missing run fields")])?,
            )?;
            let (source_offset, _, _) =
                ctx.resolve_projection_addr(source.place, &source.path, out);
            let source_pointer = ctx.alloc_local(ctx.addr_ty);
            out.push(Instruction::LocalSet(source_pointer));

            let base_val_type = scalar_to_val_type(fields.extent_base_scalar, ctx.is_memory64);
            let base_local = ctx.alloc_local(base_val_type);
            out.push(Instruction::LocalGet(source_pointer));
            emit_scalar_load(
                fields.extent_base_scalar,
                source_offset + fields.extent_base_offset,
                ctx.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(base_local));

            let length_val_type = scalar_to_val_type(fields.extent_length_scalar, ctx.is_memory64);
            let length_local = ctx.alloc_local(length_val_type);
            out.push(Instruction::LocalGet(source_pointer));
            emit_scalar_load(
                fields.extent_length_scalar,
                source_offset + fields.extent_length_offset,
                ctx.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(length_local));

            let count_local = if let Some(element) = element {
                let layout = ctx
                    .layouts
                    .get(element)
                    .ok_or_else(|| vec![Diagnostic::error("missing zeroed element layout")])?;
                let (size, align) = (layout.size, layout.align);
                let count = ctx.alloc_local(ValType::I64);
                out.push(Instruction::LocalGet(length_local));
                if length_val_type == ValType::I32 {
                    out.push(Instruction::I64ExtendI32U);
                }
                out.extend([
                    Instruction::I64Const(size as i64),
                    Instruction::I64GeU,
                    Instruction::LocalGet(base_local),
                ]);
                if base_val_type == ValType::I32 {
                    out.push(Instruction::I64ExtendI32U);
                }
                out.extend([
                    Instruction::I64Const(align as i64),
                    Instruction::I64RemU,
                    Instruction::I64Eqz,
                    Instruction::I32And,
                    Instruction::I64ExtendI32U,
                    Instruction::LocalSet(count),
                ]);
                if size != 0 {
                    out.extend([
                        Instruction::LocalGet(count),
                        Instruction::I64Eqz,
                        Instruction::I32Eqz,
                        Instruction::If(BlockType::Empty),
                    ]);
                    emit_local_as_addr(base_local, base_val_type, ctx, out);
                    out.push(Instruction::I32Const(0));
                    emit_addr_const(size, ctx.is_memory64, out);
                    out.extend([Instruction::MemoryFill(0), Instruction::End]);
                }
                count
            } else {
                // Zero `[base, base + length)` when `length > 0`. Guarding empty
                // extents avoids trapping on `memory.fill` with a sentinel base.
                out.push(Instruction::LocalGet(length_local));
                if length_val_type == ValType::I64 {
                    out.push(Instruction::I64Const(0));
                    out.push(Instruction::I64Ne);
                } else {
                    out.push(Instruction::I32Const(0));
                    out.push(Instruction::I32Ne);
                }
                out.push(Instruction::If(BlockType::Empty));
                emit_local_as_addr(base_local, base_val_type, ctx, out);
                out.push(Instruction::I32Const(0));
                emit_local_as_addr(length_local, length_val_type, ctx, out);
                out.push(Instruction::MemoryFill(0));
                out.push(Instruction::End);

                length_local
            };
            ctx.place_types
                .insert(result_place.place, result_place.structural_type);
            ctx.record_place_ptr(result_place.place, out);
            let destination_pointer = ctx.alloc_local(ctx.addr_ty);
            out.push(Instruction::LocalSet(destination_pointer));

            out.push(Instruction::LocalGet(destination_pointer));
            out.push(Instruction::LocalGet(base_local));
            emit_scalar_store(
                fields.extent_base_scalar,
                fields.run_storage_offset + fields.extent_base_offset,
                ctx.is_memory64,
                out,
            );

            out.push(Instruction::LocalGet(destination_pointer));
            out.push(Instruction::LocalGet(length_local));
            emit_scalar_store(
                fields.extent_length_scalar,
                fields.run_storage_offset + fields.extent_length_offset,
                ctx.is_memory64,
                out,
            );

            out.push(Instruction::LocalGet(destination_pointer));
            out.push(Instruction::LocalGet(count_local));
            let length_val_type = if element.is_some() {
                ValType::I64
            } else {
                length_val_type
            };
            let count_val_type = scalar_to_val_type(fields.run_count_scalar, ctx.is_memory64);
            if length_val_type == ValType::I64 && count_val_type == ValType::I32 {
                crate::wasm::memory64::emit_checked_u64_to_i32(ctx.tmp_i64_b, out);
            } else if length_val_type == ValType::I32 && count_val_type == ValType::I64 {
                out.push(Instruction::I64ExtendI32U);
            }
            emit_scalar_store(
                fields.run_count_scalar,
                fields.run_count_offset,
                ctx.is_memory64,
                out,
            );
            Ok(())
        }
        RunAction::Retire => {
            let [source] = structural_arguments else {
                return Err(vec![Diagnostic::error(
                    "wasm byte-run retirement requires one owned run",
                )]);
            };
            let Some(AbstractBoundaryResult::Structural(result_place)) = result else {
                return Err(vec![Diagnostic::error(
                    "wasm byte-run retirement requires a structural extent result",
                )]);
            };
            if !arguments.is_empty() || source.access != terminal_psi::StructuralAccess::Owned {
                return Err(vec![Diagnostic::error(
                    "wasm byte-run retirement changed its admitted invocation",
                )]);
            }
            let fields = resolve_wasm_run_fields(
                ctx.layouts,
                contract
                    .run
                    .ok_or_else(|| vec![Diagnostic::error("missing run fields")])?,
            )?;
            let (source_offset, _, _) =
                ctx.resolve_projection_addr(source.place, &source.path, out);
            let source_pointer = ctx.alloc_local(ctx.addr_ty);
            out.push(Instruction::LocalSet(source_pointer));

            let base_val_type = scalar_to_val_type(fields.extent_base_scalar, ctx.is_memory64);
            let base_local = ctx.alloc_local(base_val_type);
            out.push(Instruction::LocalGet(source_pointer));
            emit_scalar_load(
                fields.extent_base_scalar,
                source_offset + fields.run_storage_offset + fields.extent_base_offset,
                ctx.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(base_local));

            let length_val_type = scalar_to_val_type(fields.extent_length_scalar, ctx.is_memory64);
            let length_local = ctx.alloc_local(length_val_type);
            out.push(Instruction::LocalGet(source_pointer));
            emit_scalar_load(
                fields.extent_length_scalar,
                source_offset + fields.run_storage_offset + fields.extent_length_offset,
                ctx.is_memory64,
                out,
            );
            out.push(Instruction::LocalSet(length_local));

            ctx.place_types
                .insert(result_place.place, result_place.structural_type);
            ctx.record_place_ptr(result_place.place, out);
            let destination_pointer = ctx.alloc_local(ctx.addr_ty);
            out.push(Instruction::LocalSet(destination_pointer));

            out.push(Instruction::LocalGet(destination_pointer));
            out.push(Instruction::LocalGet(base_local));
            emit_scalar_store(
                fields.extent_base_scalar,
                fields.extent_base_offset,
                ctx.is_memory64,
                out,
            );

            out.push(Instruction::LocalGet(destination_pointer));
            out.push(Instruction::LocalGet(length_local));
            emit_scalar_store(
                fields.extent_length_scalar,
                fields.extent_length_offset,
                ctx.is_memory64,
                out,
            );
            Ok(())
        }
        RunAction::Split(..) | RunAction::Merge | RunAction::Release(_) | RunAction::Slice(_) => {
            Err(vec![Diagnostic::error(
                "invalid run initialization contract",
            )])
        }
    }
}

fn emit_wasm_run_slice(
    ctx: &mut FnLowerCtx<'_>,
    contract: &RunPlan<'_>,
    access: terminal_psi::StructuralAccess,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let [source] = structural_arguments else {
        return Err(vec![Diagnostic::error(
            "wasm run-slice requires one borrowed run",
        )]);
    };
    let Some(AbstractBoundaryResult::Structural(result_place)) = result else {
        return Err(vec![Diagnostic::error(
            "wasm run-slice requires a structural view result",
        )]);
    };
    if !arguments.is_empty() || source.access != access {
        return Err(vec![Diagnostic::error(
            "wasm run-slice changed its admitted invocation",
        )]);
    }
    let fields = resolve_wasm_run_fields(
        ctx.layouts,
        contract
            .run
            .ok_or_else(|| vec![Diagnostic::error("missing run fields")])?,
    )?;
    let (source_offset, _, _) = ctx.resolve_projection_addr(source.place, &source.path, out);
    let source_pointer = ctx.alloc_local(ctx.addr_ty);
    out.push(Instruction::LocalSet(source_pointer));

    let base_val_type = scalar_to_val_type(fields.extent_base_scalar, ctx.is_memory64);
    let base_local = ctx.alloc_local(base_val_type);
    out.push(Instruction::LocalGet(source_pointer));
    emit_scalar_load(
        fields.extent_base_scalar,
        source_offset + fields.run_storage_offset + fields.extent_base_offset,
        ctx.is_memory64,
        out,
    );
    out.push(Instruction::LocalSet(base_local));

    let count_val_type = scalar_to_val_type(fields.run_count_scalar, ctx.is_memory64);
    let count_local = ctx.alloc_local(count_val_type);
    out.push(Instruction::LocalGet(source_pointer));
    emit_scalar_load(
        fields.run_count_scalar,
        source_offset + fields.run_count_offset,
        ctx.is_memory64,
        out,
    );
    out.push(Instruction::LocalSet(count_local));

    ctx.place_types
        .insert(result_place.place, result_place.structural_type);
    ctx.record_place_ptr(result_place.place, out);
    let destination_pointer = ctx.alloc_local(ctx.addr_ty);
    out.push(Instruction::LocalSet(destination_pointer));

    out.push(Instruction::LocalGet(destination_pointer));
    emit_local_as_addr(base_local, base_val_type, ctx, out);
    emit_addr_store(0, ctx.is_memory64, out);

    out.push(Instruction::LocalGet(destination_pointer));
    emit_local_as_addr(count_local, count_val_type, ctx, out);
    emit_addr_store(ctx.layouts.pointer_size, ctx.is_memory64, out);
    Ok(())
}

fn emit_wasm_empty_run_release(
    ctx: &mut FnLowerCtx<'_>,
    boundary: BoundaryMachineId,
    storage: terminal_psi::TerminalIdentityIndex,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let declaration = ctx.body_plan.boundary_machine(boundary).ok_or_else(|| {
        vec![Diagnostic::error(
            "wasm empty-run release lowering missing boundary declaration",
        )]
    })?;
    let [source] = structural_arguments else {
        return Err(vec![Diagnostic::error(
            "wasm empty-run release requires one owned run",
        )]);
    };
    let Some(AbstractBoundaryResult::Structural(result_place)) = result else {
        return Err(vec![Diagnostic::error(
            "wasm empty-run release requires a structural extent result",
        )]);
    };
    if !arguments.is_empty() || source.access != terminal_psi::StructuralAccess::Owned {
        return Err(vec![Diagnostic::error(
            "wasm empty-run release changed its admitted invocation",
        )]);
    }
    let run_type = declaration.structural_parameters[0].structural_type;
    let storage_field = ctx
        .body_plan
        .structural_types
        .iter()
        .find(|row| row.id == run_type)
        .and_then(|row| {
            let terminal_psi::StructuralTypeShape::Record { fields, .. } = &row.shape else {
                return None;
            };
            fields
                .iter()
                .find(|field| field.identity == storage)
                .map(|field| field.id)
        })
        .ok_or_else(|| {
            vec![Diagnostic::error(
                "wasm empty-run release could not locate Run.storage field",
            )]
        })?;
    let (storage_offset, storage_size, _) =
        resolve_field_in_layout(ctx.layouts, run_type, None, storage_field).ok_or_else(|| {
            vec![Diagnostic::error(
                "wasm empty-run release could not resolve Run.storage layout",
            )]
        })?;
    let (source_offset, _, _) = ctx.resolve_projection_addr(source.place, &source.path, out);
    let source_pointer = ctx.alloc_local(ctx.addr_ty);
    out.push(Instruction::LocalSet(source_pointer));

    ctx.place_types
        .insert(result_place.place, result_place.structural_type);
    ctx.record_place_ptr(result_place.place, out);
    out.push(Instruction::LocalGet(source_pointer));
    if source_offset + storage_offset > 0 {
        emit_addr_const(source_offset + storage_offset, ctx.is_memory64, out);
        emit_addr_add(ctx.is_memory64, out);
    }
    emit_memory_copy_const_len(storage_size, ctx.is_memory64, out);
    Ok(())
}

fn atomic_scalar_geometry(scalar: Option<ScalarType>, is_memory64: bool) -> (u8, u32, bool, bool) {
    match scalar {
        Some(ScalarType::Boolean) => (1, 0, false, false),
        Some(ScalarType::Integer(it)) => {
            let signed = it.sign() == IntegerSign::Signed;
            let bits = crate::wasm::lower::scalar::integer_bit_width(it, is_memory64);
            match bits {
                8 => (1, 0, false, signed),
                16 => (2, 1, false, signed),
                32 => (4, 2, false, signed),
                _ => (8, 3, true, signed),
            }
        }
        Some(ScalarType::IeeeFloat(fmt)) => match fmt {
            IeeeFloatFormat::Binary32 => (4, 2, false, false),
            IeeeFloatFormat::Binary64 => (8, 3, true, false),
        },
        _ => (8, 3, true, false),
    }
}

fn sign_extend_subword_atomic(byte_size: u8, is_signed: bool, out: &mut Vec<Instruction>) {
    if !is_signed {
        return;
    }
    match byte_size {
        1 => out.push(Instruction::I32Extend8S),
        2 => out.push(Instruction::I32Extend16S),
        _ => {}
    }
}

fn adapt_atomic_result_type(
    byte_size: u8,
    is_64: bool,
    is_signed: bool,
    target_vt: ValType,
    tmp_i64: u32,
    out: &mut Vec<Instruction>,
) {
    sign_extend_subword_atomic(byte_size, is_signed, out);
    match (is_64, target_vt) {
        (false, ValType::I64) => out.push(if is_signed {
            Instruction::I64ExtendI32S
        } else {
            Instruction::I64ExtendI32U
        }),
        (true, ValType::I32) => crate::wasm::memory64::emit_checked_u64_to_i32(tmp_i64, out),
        _ => {}
    }
}

pub(super) fn lower_atomic_event(
    event: &AbstractAtomicEvent,
    ctx: &mut FnLowerCtx<'_>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use crate::wasm::atomics::*;
    if let AbstractAtomicEvent::Fence { .. } = event {
        out.push(atomic_fence());
        return Ok(());
    }
    let Some(location) = event.location() else {
        return Err(vec![Diagnostic::error(
            "atomic operation missing target location",
        )]);
    };
    let (off, tip_ty, tip_scalar) = ctx.resolve_projection_addr(location.root, &location.path, out);
    if off > 0 {
        emit_addr_const(off, ctx.is_memory64, out);
        emit_addr_add(ctx.is_memory64, out);
    }

    let fallback_scalar = match event {
        AbstractAtomicEvent::Load { result, .. } => Some(result.scalar_type),
        AbstractAtomicEvent::ReadModifyWrite { prior, .. } => Some(prior.scalar_type),
        AbstractAtomicEvent::Swap { prior, .. } => Some(prior.scalar_type),
        AbstractAtomicEvent::CompareExchange { observed, .. } => Some(observed.scalar_type),
        AbstractAtomicEvent::Store { value, .. } => ctx.value_scalars.get(value).copied(),
        AbstractAtomicEvent::CompareExchangeOnce { expected, .. } => {
            ctx.value_scalars.get(expected).copied()
        }
        AbstractAtomicEvent::Fence { .. } => None,
    };
    let scalar = ctx.resolve_atomic_scalar(tip_ty, tip_scalar.or(fallback_scalar));
    // Wasm Threads has no 128-bit atomic instructions; fail closed rather than emitting a
    // non-atomic or locking fallback.
    if matches!(scalar, Some(ScalarType::Integer(integer)) if integer.bits() == Some(128)) {
        return Err(vec![Diagnostic::error(
            "WebAssembly does not provide a lock-free 128-bit compare-exchange",
        )]);
    }
    let (byte_size, _align_log2, is_64, is_signed) =
        atomic_scalar_geometry(scalar, ctx.is_memory64);
    let memarg = Some(MemArg::new(u32::from(byte_size), 0));
    let op_vt = if is_64 { ValType::I64 } else { ValType::I32 };

    // Target address is already on top of the operand stack; consume it directly
    // without allocating a single-use `addr_loc` scratch local.
    match event {
        AbstractAtomicEvent::Load { result, .. } => {
            let res_vt = scalar_to_val_type(result.scalar_type, ctx.is_memory64);
            let dst = ctx.bind_value(result.value, res_vt);
            ctx.value_scalars.insert(result.value, result.scalar_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_LOAD8_U,
                2 => SUBOP_I32_ATOMIC_LOAD16_U,
                4 => SUBOP_I32_ATOMIC_LOAD,
                _ => SUBOP_I64_ATOMIC_LOAD,
            };
            out.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(byte_size, is_64, is_signed, res_vt, ctx.tmp_i64_b, out);
            out.push(Instruction::LocalSet(dst));
        }
        AbstractAtomicEvent::Store { value, .. } => {
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_STORE8,
                2 => SUBOP_I32_ATOMIC_STORE16,
                4 => SUBOP_I32_ATOMIC_STORE,
                _ => SUBOP_I64_ATOMIC_STORE,
            };
            ctx.push_arg_as_type(*value, op_vt, out);
            out.push(atomic_instruction(subop, memarg));
        }
        AbstractAtomicEvent::ReadModifyWrite {
            operation,
            operand,
            prior,
            ..
        } => {
            let res_vt = scalar_to_val_type(prior.scalar_type, ctx.is_memory64);
            let dst = ctx.bind_value(prior.value, res_vt);
            ctx.value_scalars.insert(prior.value, prior.scalar_type);
            let subop = match (operation, byte_size) {
                (AbstractAtomicReadModifyWrite::FetchAdd, 1) => SUBOP_I32_ATOMIC_RMW8_ADD_U,
                (AbstractAtomicReadModifyWrite::FetchAdd, 2) => SUBOP_I32_ATOMIC_RMW16_ADD_U,
                (AbstractAtomicReadModifyWrite::FetchAdd, 4) => SUBOP_I32_ATOMIC_RMW_ADD,
                (AbstractAtomicReadModifyWrite::FetchAdd, _) => SUBOP_I64_ATOMIC_RMW_ADD,
                (AbstractAtomicReadModifyWrite::FetchSub, 1) => SUBOP_I32_ATOMIC_RMW8_SUB_U,
                (AbstractAtomicReadModifyWrite::FetchSub, 2) => SUBOP_I32_ATOMIC_RMW16_SUB_U,
                (AbstractAtomicReadModifyWrite::FetchSub, 4) => SUBOP_I32_ATOMIC_RMW_SUB,
                (AbstractAtomicReadModifyWrite::FetchSub, _) => SUBOP_I64_ATOMIC_RMW_SUB,
                (AbstractAtomicReadModifyWrite::FetchAnd, 1) => SUBOP_I32_ATOMIC_RMW8_AND_U,
                (AbstractAtomicReadModifyWrite::FetchAnd, 2) => SUBOP_I32_ATOMIC_RMW16_AND_U,
                (AbstractAtomicReadModifyWrite::FetchAnd, 4) => SUBOP_I32_ATOMIC_RMW_AND,
                (AbstractAtomicReadModifyWrite::FetchAnd, _) => SUBOP_I64_ATOMIC_RMW_AND,
                (AbstractAtomicReadModifyWrite::FetchOr, 1) => SUBOP_I32_ATOMIC_RMW8_OR_U,
                (AbstractAtomicReadModifyWrite::FetchOr, 2) => SUBOP_I32_ATOMIC_RMW16_OR_U,
                (AbstractAtomicReadModifyWrite::FetchOr, 4) => SUBOP_I32_ATOMIC_RMW_OR,
                (AbstractAtomicReadModifyWrite::FetchOr, _) => SUBOP_I64_ATOMIC_RMW_OR,
                (AbstractAtomicReadModifyWrite::FetchXor, 1) => SUBOP_I32_ATOMIC_RMW8_XOR_U,
                (AbstractAtomicReadModifyWrite::FetchXor, 2) => SUBOP_I32_ATOMIC_RMW16_XOR_U,
                (AbstractAtomicReadModifyWrite::FetchXor, 4) => SUBOP_I32_ATOMIC_RMW_XOR,
                (AbstractAtomicReadModifyWrite::FetchXor, _) => SUBOP_I64_ATOMIC_RMW_XOR,
            };
            ctx.push_arg_as_type(*operand, op_vt, out);
            out.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(byte_size, is_64, is_signed, res_vt, ctx.tmp_i64_b, out);
            out.push(Instruction::LocalSet(dst));
        }
        AbstractAtomicEvent::Swap { value, prior, .. } => {
            let res_vt = scalar_to_val_type(prior.scalar_type, ctx.is_memory64);
            let dst = ctx.bind_value(prior.value, res_vt);
            ctx.value_scalars.insert(prior.value, prior.scalar_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_RMW8_XCHG_U,
                2 => SUBOP_I32_ATOMIC_RMW16_XCHG_U,
                4 => SUBOP_I32_ATOMIC_RMW_XCHG,
                _ => SUBOP_I64_ATOMIC_RMW_XCHG,
            };
            ctx.push_arg_as_type(*value, op_vt, out);
            out.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(byte_size, is_64, is_signed, res_vt, ctx.tmp_i64_b, out);
            out.push(Instruction::LocalSet(dst));
        }
        AbstractAtomicEvent::CompareExchange {
            expected,
            replacement,
            observed,
            ..
        } => {
            let res_vt = scalar_to_val_type(observed.scalar_type, ctx.is_memory64);
            let dst = ctx.bind_value(observed.value, res_vt);
            ctx.value_scalars
                .insert(observed.value, observed.scalar_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_RMW8_CMPXCHG_U,
                2 => SUBOP_I32_ATOMIC_RMW16_CMPXCHG_U,
                4 => SUBOP_I32_ATOMIC_RMW_CMPXCHG,
                _ => SUBOP_I64_ATOMIC_RMW_CMPXCHG,
            };
            ctx.push_arg_as_type(*expected, op_vt, out);
            ctx.push_arg_as_type(*replacement, op_vt, out);
            out.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(byte_size, is_64, is_signed, res_vt, ctx.tmp_i64_b, out);
            out.push(Instruction::LocalSet(dst));
        }
        AbstractAtomicEvent::CompareExchangeOnce {
            expected,
            replacement,
            outcome,
            ..
        } => {
            ctx.place_types
                .insert(outcome.place, outcome.structural_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_RMW8_CMPXCHG_U,
                2 => SUBOP_I32_ATOMIC_RMW16_CMPXCHG_U,
                4 => SUBOP_I32_ATOMIC_RMW_CMPXCHG,
                _ => SUBOP_I64_ATOMIC_RMW_CMPXCHG,
            };
            let (mismatched_tag, mismatched_off, exchanged_tag, exchanged_off, is_observing) =
                if let Some(layout) = ctx.layouts.get(outcome.structural_type)
                    && let crate::wasm::memory::WasmTypeLayoutKind::Sum { cases, .. } = &layout.kind
                {
                    let m_tag = cases.first().map_or(0i32, |c| c.tag_value as i32);
                    let m_off = cases
                        .first()
                        .and_then(|c| c.fields.first().map(|f| f.offset));
                    let e_tag = cases.get(1).map_or(1i32, |c| c.tag_value as i32);
                    let e_off = cases
                        .get(1)
                        .and_then(|c| c.fields.first().map(|f| f.offset));
                    let obs = cases.get(1).is_some_and(|c| c.fields.is_empty());
                    (m_tag, m_off, e_tag, e_off, obs)
                } else {
                    (0, Some(4), 1, None, true)
                };

            let out_ptr = ctx.alloc_local(ctx.addr_ty);
            ctx.record_place_ptr(outcome.place, out);
            out.push(Instruction::LocalSet(out_ptr));

            // Stack holds `[addr]`; push `expected` and tee into `exp_loc`, then push
            // `replacement` (teeing into `rep_loc` only if the mismatch branch stores it).
            let exp_loc = ctx.alloc_local(op_vt);
            ctx.push_arg_as_type(*expected, op_vt, out);
            if byte_size == 1 {
                out.push(Instruction::I32Const(0xFF));
                out.push(Instruction::I32And);
            } else if byte_size == 2 {
                out.push(Instruction::I32Const(0xFFFF));
                out.push(Instruction::I32And);
            }
            out.push(Instruction::LocalTee(exp_loc));

            let rep_loc = if !is_observing && mismatched_off.is_some() {
                let loc = ctx.alloc_local(op_vt);
                ctx.push_arg_as_type(*replacement, op_vt, out);
                out.push(Instruction::LocalTee(loc));
                Some(loc)
            } else {
                ctx.push_arg_as_type(*replacement, op_vt, out);
                None
            };

            out.push(atomic_instruction(subop, memarg));
            let prior_loc = if exchanged_off.is_some() || (is_observing && mismatched_off.is_some())
            {
                let loc = ctx.alloc_local(op_vt);
                out.push(Instruction::LocalTee(loc));
                Some(loc)
            } else {
                None
            };

            out.push(Instruction::LocalGet(exp_loc));
            out.push(if is_64 {
                Instruction::I64Eq
            } else {
                Instruction::I32Eq
            });
            out.push(Instruction::If(crate::wasm::codec::BlockType::Empty));
            out.push(Instruction::LocalGet(out_ptr));
            out.push(Instruction::I32Const(exchanged_tag));
            out.push(Instruction::I32Store(MemArg::new(4, 0)));
            if let (Some(off), Some(prior_loc)) = (exchanged_off, prior_loc) {
                out.push(Instruction::LocalGet(out_ptr));
                out.push(Instruction::LocalGet(prior_loc));
                sign_extend_subword_atomic(byte_size, is_signed, out);
                emit_scalar_store(
                    scalar.unwrap_or(ScalarType::Boolean),
                    off,
                    ctx.is_memory64,
                    out,
                );
            }
            out.push(Instruction::Else);
            out.push(Instruction::LocalGet(out_ptr));
            out.push(Instruction::I32Const(mismatched_tag));
            out.push(Instruction::I32Store(MemArg::new(4, 0)));
            if let Some(off) = mismatched_off {
                out.push(Instruction::LocalGet(out_ptr));
                if is_observing {
                    if let Some(prior_loc) = prior_loc {
                        out.push(Instruction::LocalGet(prior_loc));
                        sign_extend_subword_atomic(byte_size, is_signed, out);
                    }
                } else if let Some(rep_loc) = rep_loc {
                    out.push(Instruction::LocalGet(rep_loc));
                }
                emit_scalar_store(
                    scalar.unwrap_or(ScalarType::Boolean),
                    off,
                    ctx.is_memory64,
                    out,
                );
            }
            out.push(Instruction::End);
        }
        AbstractAtomicEvent::Fence { .. } => unreachable!(),
    }
    Ok(())
}

pub(super) fn emit_record_field_inits(
    dst_place: PlaceId,
    struct_ty: StructuralTypeId,
    case_hint: Option<semantic_vocabulary::StructuralCaseId>,
    fields: &[RecordFieldInitializer],
    ctx: &mut FnLowerCtx<'_>,
    out: &mut Vec<Instruction>,
) {
    for init in fields {
        let Some((off, sz, fty)) =
            resolve_field_in_layout(ctx.layouts, struct_ty, case_hint, init.field)
        else {
            continue;
        };
        match &init.value {
            RecordFieldValue::Uninitialized => {}
            RecordFieldValue::PendingScalar { value } | RecordFieldValue::Scalar { value, .. } => {
                if let Some(sc) = fty
                    .scalar_type()
                    .or_else(|| ctx.value_scalars.get(value).copied())
                {
                    let vt = scalar_to_val_type(sc, ctx.is_memory64);
                    let vloc = ctx.ensure_value_as_type(*value, vt, out);
                    ctx.record_place_ptr(dst_place, out);
                    out.push(Instruction::LocalGet(vloc));
                    emit_scalar_store(sc, off, ctx.is_memory64, out);
                }
            }
            RecordFieldValue::Structural(arg) => {
                if sz == 0 {
                    continue;
                }
                ctx.record_place_ptr(dst_place, out);
                if off > 0 {
                    emit_addr_const(off, ctx.is_memory64, out);
                    emit_addr_add(ctx.is_memory64, out);
                }
                let (soff, _, _) = ctx.resolve_projection_addr(arg.place, &arg.path, out);
                if soff > 0 {
                    emit_addr_const(soff, ctx.is_memory64, out);
                    emit_addr_add(ctx.is_memory64, out);
                }
                emit_memory_copy_const_len(sz, ctx.is_memory64, out);
            }
        }
    }
}

pub(super) fn emit_nearest_ieee_float_arithmetic(
    ctx: &mut FnLowerCtx<'_>,
    operation: target_vocabulary::IeeeFloatArithmeticOperation,
    format: IeeeFloatFormat,
    arguments: &[ValueId],
    result: Option<&AbstractBoundaryResult>,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use target_vocabulary::{
        IeeeFloatArithmeticOperation as Op, IeeeFloatIntegerCarrier as Carrier,
        IeeeFloatToIntegerDomain as Domain,
    };
    let fvt = match format {
        IeeeFloatFormat::Binary32 => ValType::F32,
        IeeeFloatFormat::Binary64 => ValType::F64,
    };
    let arg_at = |idx: usize| -> Result<ValueId, Vec<Diagnostic>> {
        arguments.get(idx).copied().ok_or_else(|| {
            vec![Diagnostic::error(format!(
                "missing operand {idx} for scalar IEEE float operation {operation:?}"
            ))]
        })
    };
    let store_scalar = |ctx: &mut FnLowerCtx<'_>, out: &mut Vec<Instruction>| {
        if let Some(AbstractBoundaryResult::Scalar(res)) = result {
            let vt = scalar_to_val_type(res.scalar_type, ctx.is_memory64);
            let dst = ctx.bind_value(res.value, vt);
            ctx.value_scalars.insert(res.value, res.scalar_type);
            out.push(Instruction::LocalSet(dst));
        } else {
            out.push(Instruction::Drop);
        }
    };

    match operation {
        Op::Add | Op::Subtract | Op::Multiply | Op::Divide => {
            let a = arg_at(0)?;
            let b = arg_at(1)?;
            ctx.push_arg_as_type(a, fvt, out);
            ctx.push_arg_as_type(b, fvt, out);
            out.push(match (format, operation) {
                (IeeeFloatFormat::Binary32, Op::Add) => Instruction::F32Add,
                (IeeeFloatFormat::Binary32, Op::Subtract) => Instruction::F32Sub,
                (IeeeFloatFormat::Binary32, Op::Multiply) => Instruction::F32Mul,
                (IeeeFloatFormat::Binary32, Op::Divide) => Instruction::F32Div,
                (IeeeFloatFormat::Binary64, Op::Add) => Instruction::F64Add,
                (IeeeFloatFormat::Binary64, Op::Subtract) => Instruction::F64Sub,
                (IeeeFloatFormat::Binary64, Op::Multiply) => Instruction::F64Mul,
                (IeeeFloatFormat::Binary64, Op::Divide) => Instruction::F64Div,
                _ => unreachable!(),
            });
            store_scalar(ctx, out);
        }
        Op::Minimum | Op::Maximum => {
            let a_loc = ctx.alloc_local(fvt);
            let b_loc = ctx.alloc_local(fvt);
            ctx.push_arg_as_type(arg_at(0)?, fvt, out);
            out.push(Instruction::LocalSet(a_loc));
            ctx.push_arg_as_type(arg_at(1)?, fvt, out);
            out.push(Instruction::LocalSet(b_loc));
            out.push(Instruction::LocalGet(a_loc));
            out.push(Instruction::LocalGet(b_loc));
            out.push(Instruction::LocalGet(a_loc));
            out.push(Instruction::LocalGet(b_loc));
            out.push(match (format, operation) {
                (IeeeFloatFormat::Binary32, Op::Minimum) => Instruction::F32Lt,
                (IeeeFloatFormat::Binary32, Op::Maximum) => Instruction::F32Gt,
                (IeeeFloatFormat::Binary64, Op::Minimum) => Instruction::F64Lt,
                (IeeeFloatFormat::Binary64, Op::Maximum) => Instruction::F64Gt,
                _ => unreachable!(),
            });
            out.push(Instruction::Select);
            store_scalar(ctx, out);
        }
        Op::Negate | Op::SquareRoot => {
            ctx.push_arg_as_type(arg_at(0)?, fvt, out);
            out.push(match (format, operation) {
                (IeeeFloatFormat::Binary32, Op::Negate) => Instruction::F32Neg,
                (IeeeFloatFormat::Binary32, Op::SquareRoot) => Instruction::F32Sqrt,
                (IeeeFloatFormat::Binary64, Op::Negate) => Instruction::F64Neg,
                (IeeeFloatFormat::Binary64, Op::SquareRoot) => Instruction::F64Sqrt,
                _ => unreachable!(),
            });
            store_scalar(ctx, out);
        }
        Op::MultiplyThenAdd => {
            ctx.push_arg_as_type(arg_at(0)?, fvt, out);
            ctx.push_arg_as_type(arg_at(1)?, fvt, out);
            out.push(if format == IeeeFloatFormat::Binary32 {
                Instruction::F32Mul
            } else {
                Instruction::F64Mul
            });
            ctx.push_arg_as_type(arg_at(2)?, fvt, out);
            out.push(if format == IeeeFloatFormat::Binary32 {
                Instruction::F32Add
            } else {
                Instruction::F64Add
            });
            store_scalar(ctx, out);
        }
        Op::ConvertFormat => {
            let src_vt = match format {
                IeeeFloatFormat::Binary32 => ValType::F64,
                IeeeFloatFormat::Binary64 => ValType::F32,
            };
            ctx.push_arg_as_type(arg_at(0)?, src_vt, out);
            out.push(match format {
                IeeeFloatFormat::Binary32 => Instruction::F32DemoteF64,
                IeeeFloatFormat::Binary64 => Instruction::F64PromoteF32,
            });
            store_scalar(ctx, out);
        }
        Op::FromInteger(carrier) => {
            let arg = arg_at(0)?;
            match carrier {
                Carrier::I8 | Carrier::I16 | Carrier::I32 => {
                    ctx.push_arg_as_type(arg, ValType::I32, out);
                    if carrier == Carrier::I8 {
                        out.push(Instruction::I32Extend8S);
                    } else if carrier == Carrier::I16 {
                        out.push(Instruction::I32Extend16S);
                    }
                    out.push(if format == IeeeFloatFormat::Binary32 {
                        Instruction::F32ConvertI32S
                    } else {
                        Instruction::F64ConvertI32S
                    });
                }
                Carrier::U8 | Carrier::U16 | Carrier::U32 => {
                    ctx.push_arg_as_type(arg, ValType::I32, out);
                    if carrier == Carrier::U8 {
                        out.push(Instruction::I32Const(0xFF));
                        out.push(Instruction::I32And);
                    } else if carrier == Carrier::U16 {
                        out.push(Instruction::I32Const(0xFFFF));
                        out.push(Instruction::I32And);
                    }
                    out.push(if format == IeeeFloatFormat::Binary32 {
                        Instruction::F32ConvertI32U
                    } else {
                        Instruction::F64ConvertI32U
                    });
                }
                Carrier::I64 => {
                    ctx.push_arg_as_type(arg, ValType::I64, out);
                    out.push(if format == IeeeFloatFormat::Binary32 {
                        Instruction::F32ConvertI64S
                    } else {
                        Instruction::F64ConvertI64S
                    });
                }
                Carrier::U64 => {
                    ctx.push_arg_as_type(arg, ValType::I64, out);
                    out.push(if format == IeeeFloatFormat::Binary32 {
                        Instruction::F32ConvertI64U
                    } else {
                        Instruction::F64ConvertI64U
                    });
                }
            }
            store_scalar(ctx, out);
        }
        Op::TruncateToInteger { target, domain } => {
            ctx.push_arg_as_type(arg_at(0)?, fvt, out);
            match (domain, format, target) {
                (
                    Domain::Exact | Domain::Saturating,
                    IeeeFloatFormat::Binary32,
                    Carrier::I8 | Carrier::I16 | Carrier::I32,
                ) => {
                    out.push(Instruction::I32TruncSatF32S);
                }
                (
                    Domain::Exact | Domain::Saturating,
                    IeeeFloatFormat::Binary64,
                    Carrier::I8 | Carrier::I16 | Carrier::I32,
                ) => {
                    out.push(Instruction::I32TruncSatF64S);
                }
                (
                    Domain::Exact | Domain::Saturating,
                    IeeeFloatFormat::Binary32,
                    Carrier::U8 | Carrier::U16 | Carrier::U32,
                ) => {
                    out.push(Instruction::I32TruncSatF32U);
                }
                (
                    Domain::Exact | Domain::Saturating,
                    IeeeFloatFormat::Binary64,
                    Carrier::U8 | Carrier::U16 | Carrier::U32,
                ) => {
                    out.push(Instruction::I32TruncSatF64U);
                }
                (Domain::Exact | Domain::Saturating, IeeeFloatFormat::Binary32, Carrier::I64) => {
                    out.push(Instruction::I64TruncSatF32S);
                }
                (Domain::Exact | Domain::Saturating, IeeeFloatFormat::Binary64, Carrier::I64) => {
                    out.push(Instruction::I64TruncSatF64S);
                }
                (Domain::Exact | Domain::Saturating, IeeeFloatFormat::Binary32, Carrier::U64) => {
                    out.push(Instruction::I64TruncSatF32U);
                }
                (Domain::Exact | Domain::Saturating, IeeeFloatFormat::Binary64, Carrier::U64) => {
                    out.push(Instruction::I64TruncSatF64U);
                }
                (
                    Domain::Trapping,
                    IeeeFloatFormat::Binary32,
                    Carrier::I8 | Carrier::I16 | Carrier::I32,
                ) => {
                    out.push(Instruction::I32TruncF32S);
                }
                (
                    Domain::Trapping,
                    IeeeFloatFormat::Binary64,
                    Carrier::I8 | Carrier::I16 | Carrier::I32,
                ) => {
                    out.push(Instruction::I32TruncF64S);
                }
                (
                    Domain::Trapping,
                    IeeeFloatFormat::Binary32,
                    Carrier::U8 | Carrier::U16 | Carrier::U32,
                ) => {
                    out.push(Instruction::I32TruncF32U);
                }
                (
                    Domain::Trapping,
                    IeeeFloatFormat::Binary64,
                    Carrier::U8 | Carrier::U16 | Carrier::U32,
                ) => {
                    out.push(Instruction::I32TruncF64U);
                }
                (Domain::Trapping, IeeeFloatFormat::Binary32, Carrier::I64) => {
                    out.push(Instruction::I64TruncF32S);
                }
                (Domain::Trapping, IeeeFloatFormat::Binary64, Carrier::I64) => {
                    out.push(Instruction::I64TruncF64S);
                }
                (Domain::Trapping, IeeeFloatFormat::Binary32, Carrier::U64) => {
                    out.push(Instruction::I64TruncF32U);
                }
                (Domain::Trapping, IeeeFloatFormat::Binary64, Carrier::U64) => {
                    out.push(Instruction::I64TruncF64U);
                }
            }
            match (domain, target) {
                (Domain::Exact | Domain::Saturating, Carrier::I8 | Carrier::I16) => {
                    let (min, max) = if target == Carrier::I8 {
                        (-128i32, 127i32)
                    } else {
                        (-32768i32, 32767i32)
                    };
                    let v = ctx.alloc_local(ValType::I32);
                    out.push(Instruction::LocalSet(v));
                    out.push(Instruction::I32Const(min));
                    out.push(Instruction::LocalGet(v));
                    out.push(Instruction::LocalGet(v));
                    out.push(Instruction::I32Const(min));
                    out.push(Instruction::I32LtS);
                    out.push(Instruction::Select);
                    out.push(Instruction::LocalSet(v));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::LocalGet(v));
                    out.push(Instruction::LocalGet(v));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::I32GtS);
                    out.push(Instruction::Select);
                }
                (Domain::Exact | Domain::Saturating, Carrier::U8 | Carrier::U16) => {
                    let max = if target == Carrier::U8 {
                        255i32
                    } else {
                        65535i32
                    };
                    let v = ctx.alloc_local(ValType::I32);
                    out.push(Instruction::LocalSet(v));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::LocalGet(v));
                    out.push(Instruction::LocalGet(v));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::I32GtU);
                    out.push(Instruction::Select);
                }
                (Domain::Trapping, Carrier::I8 | Carrier::I16) => {
                    // Single unsigned range check: v in [-128, 127] <=> (v + 128) <=_u 255.
                    let (bias, span) = if target == Carrier::I8 {
                        (128i32, 255i32)
                    } else {
                        (32768i32, 65535i32)
                    };
                    let v = ctx.alloc_local(ValType::I32);
                    out.push(Instruction::LocalTee(v));
                    out.push(Instruction::I32Const(bias));
                    out.push(Instruction::I32Add);
                    out.push(Instruction::I32Const(span));
                    out.push(Instruction::I32GtU);
                    out.push(Instruction::If(BlockType::Empty));
                    out.push(Instruction::Unreachable);
                    out.push(Instruction::End);
                    out.push(Instruction::LocalGet(v));
                }
                (Domain::Trapping, Carrier::U8 | Carrier::U16) => {
                    let max = if target == Carrier::U8 {
                        255i32
                    } else {
                        65535i32
                    };
                    let v = ctx.alloc_local(ValType::I32);
                    out.push(Instruction::LocalTee(v));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::I32GtU);
                    out.push(Instruction::If(BlockType::Empty));
                    out.push(Instruction::Unreachable);
                    out.push(Instruction::End);
                    out.push(Instruction::LocalGet(v));
                }
                _ => {}
            }
            store_scalar(ctx, out);
        }
        Op::Compare(cmp) => {
            ctx.push_arg_as_type(arg_at(0)?, fvt, out);
            ctx.push_arg_as_type(arg_at(1)?, fvt, out);
            out.push(match (format, cmp) {
                (IeeeFloatFormat::Binary32, IeeeFloatComparisonOperation::Equal) => {
                    Instruction::F32Eq
                }
                (IeeeFloatFormat::Binary32, IeeeFloatComparisonOperation::NotEqual) => {
                    Instruction::F32Ne
                }
                (IeeeFloatFormat::Binary32, IeeeFloatComparisonOperation::Less) => {
                    Instruction::F32Lt
                }
                (IeeeFloatFormat::Binary32, IeeeFloatComparisonOperation::LessOrEqual) => {
                    Instruction::F32Le
                }
                (IeeeFloatFormat::Binary32, IeeeFloatComparisonOperation::Greater) => {
                    Instruction::F32Gt
                }
                (IeeeFloatFormat::Binary32, IeeeFloatComparisonOperation::GreaterOrEqual) => {
                    Instruction::F32Ge
                }
                (IeeeFloatFormat::Binary64, IeeeFloatComparisonOperation::Equal) => {
                    Instruction::F64Eq
                }
                (IeeeFloatFormat::Binary64, IeeeFloatComparisonOperation::NotEqual) => {
                    Instruction::F64Ne
                }
                (IeeeFloatFormat::Binary64, IeeeFloatComparisonOperation::Less) => {
                    Instruction::F64Lt
                }
                (IeeeFloatFormat::Binary64, IeeeFloatComparisonOperation::LessOrEqual) => {
                    Instruction::F64Le
                }
                (IeeeFloatFormat::Binary64, IeeeFloatComparisonOperation::Greater) => {
                    Instruction::F64Gt
                }
                (IeeeFloatFormat::Binary64, IeeeFloatComparisonOperation::GreaterOrEqual) => {
                    Instruction::F64Ge
                }
            });
            store_scalar(ctx, out);
        }
        Op::IsNan | Op::IsInfinite | Op::IsFinite | Op::IsNormal | Op::IsSubnormal => {
            // Evaluate all five IEEE-754 bit predicates directly on the operand stack with
            // zero scratch locals, using single-range modular unsigned subtraction for
            // `IsNormal` (`(abs - min_norm) <_u (inf - min_norm)`) and `IsSubnormal`
            // (`(abs - 1) <_u (min_norm - 1)`).
            ctx.push_arg_as_type(arg_at(0)?, fvt, out);
            if format == IeeeFloatFormat::Binary32 {
                out.push(Instruction::I32ReinterpretF32);
                out.push(Instruction::I32Const(0x7FFF_FFFFu32 as i32));
                out.push(Instruction::I32And);
                match operation {
                    Op::IsNan => {
                        out.push(Instruction::I32Const(0x7F80_0000u32 as i32));
                        out.push(Instruction::I32GtU);
                    }
                    Op::IsInfinite => {
                        out.push(Instruction::I32Const(0x7F80_0000u32 as i32));
                        out.push(Instruction::I32Eq);
                    }
                    Op::IsFinite => {
                        out.push(Instruction::I32Const(0x7F80_0000u32 as i32));
                        out.push(Instruction::I32LtU);
                    }
                    Op::IsNormal => {
                        out.push(Instruction::I32Const(0x0080_0000u32 as i32));
                        out.push(Instruction::I32Sub);
                        out.push(Instruction::I32Const(0x7F00_0000u32 as i32));
                        out.push(Instruction::I32LtU);
                    }
                    Op::IsSubnormal => {
                        out.push(Instruction::I32Const(1));
                        out.push(Instruction::I32Sub);
                        out.push(Instruction::I32Const(0x007F_FFFFu32 as i32));
                        out.push(Instruction::I32LtU);
                    }
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                }
            } else {
                out.push(Instruction::I64ReinterpretF64);
                out.push(Instruction::I64Const(0x7FFF_FFFF_FFFF_FFFFu64 as i64));
                out.push(Instruction::I64And);
                match operation {
                    Op::IsNan => {
                        out.push(Instruction::I64Const(0x7FF0_0000_0000_0000u64 as i64));
                        out.push(Instruction::I64GtU);
                    }
                    Op::IsInfinite => {
                        out.push(Instruction::I64Const(0x7FF0_0000_0000_0000u64 as i64));
                        out.push(Instruction::I64Eq);
                    }
                    Op::IsFinite => {
                        out.push(Instruction::I64Const(0x7FF0_0000_0000_0000u64 as i64));
                        out.push(Instruction::I64LtU);
                    }
                    Op::IsNormal => {
                        out.push(Instruction::I64Const(0x0010_0000_0000_0000u64 as i64));
                        out.push(Instruction::I64Sub);
                        out.push(Instruction::I64Const(0x7FE0_0000_0000_0000u64 as i64));
                        out.push(Instruction::I64LtU);
                    }
                    Op::IsSubnormal => {
                        out.push(Instruction::I64Const(1));
                        out.push(Instruction::I64Sub);
                        out.push(Instruction::I64Const(0x000F_FFFF_FFFF_FFFFu64 as i64));
                        out.push(Instruction::I64LtU);
                    }
                    Op::DirectedBinary { .. }
                    | Op::DirectedSquareRoot { .. }
                    | Op::DirectedFusedMultiplyAdd { .. }
                    | Op::Add
                    | Op::Subtract
                    | Op::Multiply
                    | Op::Divide
                    | Op::Minimum
                    | Op::Maximum
                    | Op::Negate
                    | Op::SquareRoot
                    | Op::ConvertFormat
                    | Op::FromInteger(_)
                    | Op::TruncateToInteger { .. }
                    | Op::MultiplyThenAdd
                    | Op::FusedMultiplyAdd
                    | Op::Classify
                    | Op::Compare(_) => unreachable!(),
                }
            }
            store_scalar(ctx, out);
        }
        Op::Classify => {
            let Some(AbstractBoundaryResult::Structural(sret)) = result else {
                return Err(vec![Diagnostic::error(
                    "Float::classify requires structural result place",
                )]);
            };
            ctx.place_types.insert(sret.place, sret.structural_type);
            let sret_ptr = ctx.alloc_local(ctx.addr_ty);
            ctx.record_place_ptr(sret.place, out);
            out.push(Instruction::LocalSet(sret_ptr));

            let tag_loc = ctx.alloc_local(ValType::I32);
            let neg_loc = ctx.alloc_local(ValType::I32);
            ctx.push_arg_as_type(arg_at(0)?, fvt, out);
            if format == IeeeFloatFormat::Binary32 {
                let bits = ctx.alloc_local(ValType::I32);
                let abs = ctx.alloc_local(ValType::I32);
                out.push(Instruction::I32ReinterpretF32);
                out.push(Instruction::LocalTee(bits));
                out.push(Instruction::I32Const(31));
                out.push(Instruction::I32ShrU);
                out.push(Instruction::LocalSet(neg_loc));
                out.push(Instruction::LocalGet(bits));
                out.push(Instruction::I32Const(0x7FFF_FFFFu32 as i32));
                out.push(Instruction::I32And);
                out.push(Instruction::LocalTee(abs));
                out.push(Instruction::I32Const(0x7F80_0000u32 as i32));
                out.push(Instruction::I32GtU);
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(0)); // NaN
                out.push(Instruction::I32Const(0));
                out.push(Instruction::LocalSet(neg_loc));
                out.push(Instruction::Else);
                out.push(Instruction::LocalGet(abs));
                out.push(Instruction::I32Const(0x7F80_0000u32 as i32));
                out.push(Instruction::I32Eq);
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(1)); // Infinity
                out.push(Instruction::Else);
                out.push(Instruction::LocalGet(abs));
                out.push(Instruction::I32Const(0x0080_0000u32 as i32));
                out.push(Instruction::I32GeU);
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(2)); // Normal
                out.push(Instruction::Else);
                out.push(Instruction::LocalGet(abs));
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(3)); // Subnormal
                out.push(Instruction::Else);
                out.push(Instruction::I32Const(4)); // Zero
                out.push(Instruction::End);
                out.push(Instruction::End);
                out.push(Instruction::End);
                out.push(Instruction::End);
                out.push(Instruction::LocalSet(tag_loc));
            } else {
                let bits = ctx.alloc_local(ValType::I64);
                let abs = ctx.alloc_local(ValType::I64);
                out.push(Instruction::I64ReinterpretF64);
                out.push(Instruction::LocalTee(bits));
                out.push(Instruction::I64Const(63));
                out.push(Instruction::I64ShrU);
                out.push(Instruction::I32WrapI64);
                out.push(Instruction::LocalSet(neg_loc));
                out.push(Instruction::LocalGet(bits));
                out.push(Instruction::I64Const(0x7FFF_FFFF_FFFF_FFFFu64 as i64));
                out.push(Instruction::I64And);
                out.push(Instruction::LocalTee(abs));
                out.push(Instruction::I64Const(0x7FF0_0000_0000_0000u64 as i64));
                out.push(Instruction::I64GtU);
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(0)); // NaN
                out.push(Instruction::I32Const(0));
                out.push(Instruction::LocalSet(neg_loc));
                out.push(Instruction::Else);
                out.push(Instruction::LocalGet(abs));
                out.push(Instruction::I64Const(0x7FF0_0000_0000_0000u64 as i64));
                out.push(Instruction::I64Eq);
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(1)); // Infinity
                out.push(Instruction::Else);
                out.push(Instruction::LocalGet(abs));
                out.push(Instruction::I64Const(0x0010_0000_0000_0000u64 as i64));
                out.push(Instruction::I64GeU);
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(2)); // Normal
                out.push(Instruction::Else);
                out.push(Instruction::LocalGet(abs));
                out.push(Instruction::I64Const(0));
                out.push(Instruction::I64Ne);
                out.push(Instruction::If(BlockType::Val(ValType::I32)));
                out.push(Instruction::I32Const(3)); // Subnormal
                out.push(Instruction::Else);
                out.push(Instruction::I32Const(4)); // Zero
                out.push(Instruction::End);
                out.push(Instruction::End);
                out.push(Instruction::End);
                out.push(Instruction::End);
                out.push(Instruction::LocalSet(tag_loc));
            }
            out.push(Instruction::LocalGet(sret_ptr));
            out.push(Instruction::LocalGet(tag_loc));
            out.push(Instruction::I32Store(MemArg {
                align: 2,
                offset: 0,
            }));
            out.push(Instruction::LocalGet(sret_ptr));
            out.push(Instruction::LocalGet(neg_loc));
            out.push(Instruction::I32Store8(MemArg {
                align: 0,
                offset: 4,
            }));
        }
        Op::FusedMultiplyAdd
        | Op::DirectedBinary { .. }
        | Op::DirectedSquareRoot { .. }
        | Op::DirectedFusedMultiplyAdd { .. } => {
            return Err(vec![Diagnostic::error(format!(
                "scalar float operation {operation:?} is unsupported on Wasm target"
            ))]);
        }
    }
    Ok(())
}

pub(super) fn sum_case_field_offset(
    layouts: &WasmLayouts,
    struct_id: StructuralTypeId,
    case_id: StructuralCaseId,
    field_idx: usize,
) -> Option<u64> {
    let layout = layouts.get(struct_id)?;
    let WasmTypeLayoutKind::Sum { cases, .. } = &layout.kind else {
        return None;
    };
    cases
        .iter()
        .find(|c| c.id == case_id)
        .and_then(|c| c.fields.get(field_idx))
        .map(|f| f.offset)
}

pub(super) fn lookup_installed_call(
    installed_calls: &FlatIdMap<MachineId, Vec<(InvocationSite, BoundaryMachineId, MachineId)>>,
    caller: MachineId,
    site: InvocationSite,
    boundary: BoundaryMachineId,
) -> Option<MachineId> {
    installed_calls
        .get(&caller)?
        .iter()
        .find(|(s, b, _)| *s == site && *b == boundary)
        .map(|(_, _, callee)| *callee)
}

pub(super) fn collect_sorted_worker_machines(
    plan: &AbstractOperationPlan,
    fixed_activations: &FlatIdMap<BoundaryMachineId, FixedActivationCall>,
    installed_calls: &FlatIdMap<MachineId, Vec<(InvocationSite, BoundaryMachineId, MachineId)>>,
) -> Vec<MachineId> {
    let func_by_id: FlatIdMap<MachineId, &AbstractFunction> =
        plan.functions.iter().map(|f| (f.machine, f)).collect();
    let mut workers: FlatIdMap<MachineId, ()> = FlatIdMap::new();
    let mut worker_ids: Vec<MachineId> = Vec::new();
    let mut push_worker = |id: MachineId| {
        if !workers.contains_key(&id) {
            workers.insert(id, ());
            worker_ids.push(id);
        }
    };
    for (_, call) in fixed_activations.iter() {
        match call.action {
            FixedActivationAction::Prepare { worker, .. }
            | FixedActivationAction::Step { worker, .. }
            | FixedActivationAction::StepSplit { worker, .. }
            | FixedActivationAction::OpenLease { worker, .. }
            | FixedActivationAction::LeaseGet { worker, .. }
            | FixedActivationAction::Resume { worker, .. }
                if func_by_id.contains_key(&worker) =>
            {
                push_worker(worker);
            }
            FixedActivationAction::Prepare { .. }
            | FixedActivationAction::Step { .. }
            | FixedActivationAction::StepSplit { .. }
            | FixedActivationAction::Park { .. }
            | FixedActivationAction::Resume { .. }
            | FixedActivationAction::ParkLease { .. }
            | FixedActivationAction::OpenLease { .. }
            | FixedActivationAction::LeaseGet { .. }
            | FixedActivationAction::ResumeLease { .. } => {}
        }
    }
    for func in &plan.functions {
        for blk in &func.blocks {
            for op in &blk.operations {
                match op {
                    AbstractOperation::BoundaryCall {
                        boundary,
                        suspension_crossing,
                        ..
                    } => {
                        if let Some(fc) = fixed_activations.get(boundary)
                            && matches!(
                                fc.action,
                                FixedActivationAction::Park { .. }
                                    | FixedActivationAction::ParkLease { .. }
                            )
                        {
                            push_worker(func.machine);
                        }
                        if suspension_crossing.is_some() {
                            push_worker(func.machine);
                        }
                    }
                    AbstractOperation::Call {
                        callee,
                        suspension_crossing: Some(_),
                        ..
                    } => {
                        push_worker(func.machine);
                        if func_by_id.contains_key(callee) {
                            push_worker(*callee);
                        }
                    }
                    AbstractOperation::CallStructural {
                        callee: AbstractCallTarget::Machine(callee),
                        suspension_crossing: Some(_),
                        ..
                    } => {
                        push_worker(func.machine);
                        if func_by_id.contains_key(callee) {
                            push_worker(*callee);
                        }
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
                    | AbstractOperation::PrivilegeExit { .. } => {}
                }
            }
        }
    }
    if worker_ids.len() <= 1 {
        return worker_ids;
    }
    if !worker_ids.is_sorted() {
        worker_ids.sort_unstable();
    }

    // Build dependency edges: caller worker -> inner worker (callee or Prepare target).
    let mut deps: FlatIdMap<MachineId, Vec<MachineId>> = FlatIdMap::new();
    for &mid in &worker_ids {
        let mut set: Vec<MachineId> = Vec::new();
        if let Some(func) = func_by_id.get(&mid) {
            for blk in &func.blocks {
                for op in &blk.operations {
                    match op {
                        AbstractOperation::Call {
                            callee,
                            suspension_crossing: Some(_),
                            ..
                        } if workers.contains_key(callee) && *callee != mid => {
                            if !set.contains(callee) {
                                set.push(*callee);
                            }
                        }
                        AbstractOperation::CallStructural {
                            callee: AbstractCallTarget::Machine(callee),
                            suspension_crossing: Some(_),
                            ..
                        } if workers.contains_key(callee) && *callee != mid => {
                            if !set.contains(callee) {
                                set.push(*callee);
                            }
                        }
                        AbstractOperation::BoundaryCall {
                            psi_operation,
                            boundary,
                            suspension_crossing,
                            ..
                        } => {
                            if let Some(fc) = fixed_activations.get(boundary)
                                && let FixedActivationAction::Prepare { worker, .. } = fc.action
                                && workers.contains_key(&worker)
                                && worker != mid
                                && !set.contains(&worker)
                            {
                                set.push(worker);
                            }
                            if suspension_crossing.is_some()
                                && let Some(callee) = lookup_installed_call(
                                    installed_calls,
                                    mid,
                                    InvocationSite::Operation(*psi_operation),
                                    *boundary,
                                )
                                && workers.contains_key(&callee)
                                && callee != mid
                                && !set.contains(&callee)
                            {
                                set.push(callee);
                            }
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
                        | AbstractOperation::PrivilegeExit { .. } => {}
                    }
                }
            }
        }
        if set.len() > 1 && !set.is_sorted() {
            set.sort_unstable();
        }
        deps.insert(mid, set);
    }

    // Post-order DFS emits inner callee workers before outer caller workers so each outer
    // worker knows its nested workers' exact `total_retained_bytes` when allocating scratch.
    let mut ordered = Vec::with_capacity(worker_ids.len());
    // state: 0 = unvisited, 1 = visiting, 2 = visited
    let mut state: FlatIdMap<MachineId, u8> = FlatIdMap::new();
    fn visit(
        mid: MachineId,
        deps: &FlatIdMap<MachineId, Vec<MachineId>>,
        state: &mut FlatIdMap<MachineId, u8>,
        ordered: &mut Vec<MachineId>,
    ) {
        if matches!(state.get(&mid), Some(1 | 2)) {
            return;
        }
        state.insert(mid, 1);
        if let Some(children) = deps.get(&mid) {
            for &c in children {
                visit(c, deps, state, ordered);
            }
        }
        state.insert(mid, 2);
        ordered.push(mid);
    }
    for &mid in &worker_ids {
        visit(mid, &deps, &mut state, &mut ordered);
    }
    ordered
}

pub(super) fn resolve_sa_ptr(
    ctx: &mut FnLowerCtx<'_>,
    sa: &StructuralArgument,
    out: &mut Vec<Instruction>,
) -> (u32, Option<StructuralTypeId>) {
    let (off, tid, _) = ctx.resolve_projection_addr(sa.place, &sa.path, out);
    if off > 0 {
        emit_addr_const(off, ctx.is_memory64, out);
        emit_addr_add(ctx.is_memory64, out);
    }
    let ptr_loc = ctx.alloc_local(ctx.addr_ty);
    out.push(Instruction::LocalSet(ptr_loc));
    (ptr_loc, tid)
}

pub(super) fn resolve_borrowed_target_ptr(
    ctx: &mut FnLowerCtx<'_>,
    sa: &StructuralArgument,
    out: &mut Vec<Instruction>,
) -> u32 {
    let (off, tid_opt, _) = ctx.resolve_projection_addr(sa.place, &sa.path, out);
    let is_ref = tid_opt
        .and_then(|tid| ctx.layouts.get(tid))
        .is_some_and(|layout| matches!(layout.kind, WasmTypeLayoutKind::Reference(_)));
    if is_ref {
        emit_addr_load(
            off + u64::from(ctx.layouts.reference_layout.address_byte_offset),
            ctx.is_memory64,
            out,
        );
    } else if off > 0 {
        emit_addr_const(off, ctx.is_memory64, out);
        emit_addr_add(ctx.is_memory64, out);
    }
    let ptr_loc = ctx.alloc_local(ctx.addr_ty);
    out.push(Instruction::LocalSet(ptr_loc));
    ptr_loc
}

pub(super) fn resolve_slice_ptr_len(
    ctx: &mut FnLowerCtx<'_>,
    sa: &StructuralArgument,
    out: &mut Vec<Instruction>,
) -> (u32, u32) {
    let (off, _, _) = ctx.resolve_projection_addr(sa.place, &sa.path, out);
    let desc_loc = ctx.alloc_local(ctx.addr_ty);
    let ptr_loc = ctx.alloc_local(ctx.addr_ty);
    let len_loc = ctx.alloc_local(ctx.addr_ty);
    out.push(Instruction::LocalTee(desc_loc));
    emit_addr_load(off, ctx.is_memory64, out);
    out.push(Instruction::LocalSet(ptr_loc));
    out.push(Instruction::LocalGet(desc_loc));
    emit_addr_load(off + ctx.layouts.pointer_size, ctx.is_memory64, out);
    out.push(Instruction::LocalSet(len_loc));
    (ptr_loc, len_loc)
}

fn emit_partition(
    ctx: &mut FnLowerCtx<'_>,
    contract: &RunPlan<'_>,
    arguments: &[ValueId],
    sources: &[StructuralArgument],
    result: &terminal_psi::StructuralOperationResult,
    out: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let invalid = || vec![Diagnostic::error("invalid Wasm run partition")];
    let fields = resolve_wasm_run_fields(ctx.layouts, contract.run.ok_or_else(invalid)?)?;
    let offsets = [
        (
            fields.run_storage_offset + fields.extent_base_offset,
            fields.extent_base_scalar,
        ),
        (
            fields.run_storage_offset + fields.extent_length_offset,
            fields.extent_length_scalar,
        ),
        (fields.run_count_offset, fields.run_count_scalar),
    ];
    let load =
        |ctx: &mut FnLowerCtx<'_>, source: &StructuralArgument, out: &mut Vec<Instruction>| {
            let (offset, _, _) = ctx.resolve_projection_addr(source.place, &source.path, out);
            let pointer = ctx.alloc_local(ctx.addr_ty);
            out.push(Instruction::LocalSet(pointer));
            offsets.map(|(field, scalar)| {
                let local = ctx.alloc_local(ValType::I64);
                out.push(Instruction::LocalGet(pointer));
                emit_scalar_load(scalar, offset + field, ctx.is_memory64, out);
                if scalar_to_val_type(scalar, ctx.is_memory64) == ValType::I32 {
                    out.push(Instruction::I64ExtendI32U);
                }
                out.push(Instruction::LocalSet(local));
                local
            })
        };
    if sources
        .iter()
        .any(|source| source.access != terminal_psi::StructuralAccess::Owned)
    {
        return Err(invalid());
    }
    let destination = ctx.alloc_local(ctx.addr_ty);
    let store =
        |ctx: &FnLowerCtx<'_>, offset: u64, values: [u32; 3], out: &mut Vec<Instruction>| {
            for ((field, scalar), local) in offsets.into_iter().zip(values) {
                out.extend([
                    Instruction::LocalGet(destination),
                    Instruction::LocalGet(local),
                ]);
                if scalar_to_val_type(scalar, ctx.is_memory64) == ValType::I32 {
                    crate::wasm::memory64::emit_checked_u64_to_i32(ctx.tmp_i64_b, out);
                }
                emit_scalar_store(scalar, offset + field, ctx.is_memory64, out);
            }
        };
    let establish = |ctx: &mut FnLowerCtx<'_>, out: &mut Vec<Instruction>| {
        ctx.place_types.insert(result.place, result.structural_type);
        ctx.record_place_ptr(result.place, out);
        out.push(Instruction::LocalSet(destination));
    };
    match (&contract.action, sources, arguments) {
        (RunAction::Split(left, right), [source], [cut]) => {
            let left_offset =
                resolve_field_in_layout(ctx.layouts, result.structural_type, None, *left)
                    .ok_or_else(invalid)?
                    .0;
            let right_offset =
                resolve_field_in_layout(ctx.layouts, result.structural_type, None, *right)
                    .ok_or_else(invalid)?
                    .0;
            let [base, length, count] = load(ctx, source, out);
            let split = ctx.alloc_local(ValType::I64);
            let left_length = ctx.alloc_local(ValType::I64);
            let right_base = ctx.alloc_local(ValType::I64);
            ctx.push_value_as_i64(*cut, out);
            out.push(Instruction::LocalSet(split));
            // The empty descriptor has no stride. Preserve its sentinel base.
            out.extend([
                Instruction::LocalGet(length),
                Instruction::I64Const(1),
                Instruction::LocalGet(count),
                Instruction::LocalGet(count),
                Instruction::I64Eqz,
                Instruction::Select,
                Instruction::I64DivU,
                Instruction::LocalGet(split),
                Instruction::I64Mul,
                Instruction::LocalSet(left_length),
                Instruction::LocalGet(length),
                Instruction::LocalGet(left_length),
                Instruction::I64Sub,
                Instruction::LocalSet(length),
                Instruction::LocalGet(count),
                Instruction::LocalGet(split),
                Instruction::I64Sub,
                Instruction::LocalSet(count),
                Instruction::LocalGet(base),
                Instruction::LocalGet(base),
                Instruction::LocalGet(left_length),
                Instruction::I64Add,
                Instruction::LocalGet(length),
                Instruction::I64Eqz,
                Instruction::Select,
                Instruction::LocalSet(right_base),
            ]);
            establish(ctx, out);
            store(ctx, left_offset, [base, left_length, split], out);
            store(ctx, right_offset, [right_base, length, count], out);
        }
        (RunAction::Merge, [left, right], []) => {
            let [base, length, count] = load(ctx, left, out);
            let [other_base, other_length, other_count] = load(ctx, right, out);
            out.extend([
                Instruction::LocalGet(other_base),
                Instruction::LocalGet(base),
                Instruction::LocalGet(length),
                Instruction::I64Eqz,
                Instruction::Select,
                Instruction::LocalSet(base),
                Instruction::LocalGet(length),
                Instruction::LocalGet(other_length),
                Instruction::I64Add,
                Instruction::LocalSet(length),
                Instruction::LocalGet(count),
                Instruction::LocalGet(other_count),
                Instruction::I64Add,
                Instruction::LocalSet(count),
            ]);
            establish(ctx, out);
            store(ctx, 0, [base, length, count], out);
        }
        _ => return Err(invalid()),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    #[test]
    fn single_range_float_predicates_match_ieee754_boundaries() {
        let f32_cases: &[(f32, bool, bool)] = &[
            (0.0, false, false),
            (-0.0, false, false),
            (f32::from_bits(0x0000_0001), false, true),
            (f32::from_bits(0x8000_0001), false, true),
            (f32::from_bits(0x007F_FFFF), false, true),
            (f32::from_bits(0x0080_0000), true, false),
            (f32::from_bits(0x8080_0000), true, false),
            (1.0, true, false),
            (-f32::MAX, true, false),
            (f32::INFINITY, false, false),
            (f32::NEG_INFINITY, false, false),
            (f32::NAN, false, false),
            (f32::from_bits(0x7F80_0001), false, false),
            (f32::from_bits(0xFFFF_FFFF), false, false),
        ];
        for &(v, expect_normal, expect_subnormal) in f32_cases {
            let abs = v.to_bits() & 0x7FFF_FFFFu32;
            let is_normal = abs.wrapping_sub(0x0080_0000) < 0x7F00_0000;
            let is_subnormal = abs.wrapping_sub(1) < 0x007F_FFFF;
            assert_eq!(is_normal, expect_normal, "f32 normal mismatch for {v:?}");
            assert_eq!(
                is_subnormal, expect_subnormal,
                "f32 subnormal mismatch for {v:?}"
            );
        }

        let f64_cases: &[(f64, bool, bool)] = &[
            (0.0, false, false),
            (-0.0, false, false),
            (f64::from_bits(0x0000_0000_0000_0001), false, true),
            (f64::from_bits(0x8000_0000_0000_0001), false, true),
            (f64::from_bits(0x000F_FFFF_FFFF_FFFF), false, true),
            (f64::from_bits(0x0010_0000_0000_0000), true, false),
            (f64::from_bits(0x8010_0000_0000_0000), true, false),
            (1.0, true, false),
            (-f64::MAX, true, false),
            (f64::INFINITY, false, false),
            (f64::NEG_INFINITY, false, false),
            (f64::NAN, false, false),
            (f64::from_bits(0x7FF0_0000_0000_0001), false, false),
            (f64::from_bits(0xFFFF_FFFF_FFFF_FFFF), false, false),
        ];
        for &(v, expect_normal, expect_subnormal) in f64_cases {
            let abs = v.to_bits() & 0x7FFF_FFFF_FFFF_FFFFu64;
            let is_normal = abs.wrapping_sub(0x0010_0000_0000_0000) < 0x7FE0_0000_0000_0000;
            let is_subnormal = abs.wrapping_sub(1) < 0x000F_FFFF_FFFF_FFFF;
            assert_eq!(is_normal, expect_normal, "f64 normal mismatch for {v:?}");
            assert_eq!(
                is_subnormal, expect_subnormal,
                "f64 subnormal mismatch for {v:?}"
            );
        }
    }

    #[test]
    fn single_unsigned_range_check_matches_signed_subword_bounds() {
        for v in [
            i32::MIN,
            -32769,
            -32768,
            -129,
            -128,
            -1,
            0,
            127,
            128,
            32767,
            32768,
            i32::MAX,
        ] {
            assert_eq!(
                (v.wrapping_add(128) as u32) > 255,
                !(-128..=127).contains(&v),
                "i8 range check mismatch for {v}"
            );
            assert_eq!(
                (v.wrapping_add(32768) as u32) > 65535,
                !(-32768..=32767).contains(&v),
                "i16 range check mismatch for {v}"
            );
        }
    }
}
