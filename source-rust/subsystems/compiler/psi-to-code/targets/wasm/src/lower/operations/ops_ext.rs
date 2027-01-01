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

use crate::wasm::lower::function::FnLowerCtx;

fn diag_err<T>(message: impl Into<String>) -> Result<T, Vec<Diagnostic>> {
    Err(vec![Diagnostic::error(message)])
}

pub(in crate::wasm::lower) fn lower_boundary_call_inner(
    boundary: BoundaryMachineId,
    invocation_site: Option<InvocationSite>,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    if let Some(builtin) = context.compiler_builtins.get(&boundary).copied() {
        match builtin {
            target_vocabulary::CompilerBuiltinExecution::WasmMemoryGrow => {
                let delta_local = context.alloc_local(ValType::I64);
                if let Some(&arg0) = arguments.first() {
                    context.push_value_as_i64(arg0, output_instructions);
                } else {
                    output_instructions.push(Instruction::I64Const(0));
                }
                output_instructions.push(Instruction::LocalSet(delta_local));
                let old_pages = context.tmp_i64_a;
                let new_end = context.tmp_addr_a;
                crate::wasm::memory64::emit_wasm_memory_grow(
                    context.is_memory64,
                    delta_local,
                    old_pages,
                    new_end,
                    output_instructions,
                );
                if let Some(AbstractBoundaryResult::Scalar(scalar_result)) = result {
                    let vt = scalar_to_val_type(scalar_result.scalar_type, context.is_memory64);
                    let destination = context.bind_value(scalar_result.value, vt);
                    context
                        .value_scalars
                        .insert(scalar_result.value, scalar_result.scalar_type);
                    if vt == ValType::I32 {
                        crate::wasm::memory64::emit_checked_u64_to_i32(
                            context.tmp_i64_b,
                            output_instructions,
                        );
                    }
                    output_instructions.push(Instruction::LocalSet(destination));
                } else {
                    output_instructions.push(Instruction::Drop);
                }
                return Ok(());
            }
            target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait32
            | target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait64
            | target_vocabulary::CompilerBuiltinExecution::WasmAtomicNotify => {
                let (address_location, scalar_arg_start) = if let Some(sa) =
                    structural_arguments.first()
                {
                    (
                        context.resolve_structural_arg_ptr(sa.place, &sa.path, output_instructions),
                        0,
                    )
                } else if let Some(&arg0) = arguments.first() {
                    context.push_value_as_addr(arg0, output_instructions);
                    let loc = context.alloc_local(context.addr_ty);
                    output_instructions.push(Instruction::LocalSet(loc));
                    (loc, 1)
                } else {
                    return diag_err("wasm threads builtin call missing target address operand");
                };
                match builtin {
                    target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait32 => {
                        let exp_loc = context.alloc_local(ValType::I32);
                        if let Some(&arg_value) = arguments.get(scalar_arg_start) {
                            context.push_arg_as_type(arg_value, ValType::I32, output_instructions);
                        } else {
                            output_instructions.push(Instruction::I32Const(0));
                        }
                        output_instructions.push(Instruction::LocalSet(exp_loc));
                        let to_loc = context.alloc_local(ValType::I64);
                        if let Some(&arg_value) = arguments.get(scalar_arg_start + 1) {
                            context.push_arg_as_type(arg_value, ValType::I64, output_instructions);
                        } else {
                            output_instructions.push(Instruction::I64Const(-1));
                        }
                        output_instructions.push(Instruction::LocalSet(to_loc));
                        crate::wasm::atomics::emit_atomic_wait32(
                            address_location,
                            exp_loc,
                            to_loc,
                            context.is_memory64,
                            output_instructions,
                        );
                    }
                    target_vocabulary::CompilerBuiltinExecution::WasmAtomicWait64 => {
                        let exp_loc = context.alloc_local(ValType::I64);
                        if let Some(&arg_value) = arguments.get(scalar_arg_start) {
                            context.push_arg_as_type(arg_value, ValType::I64, output_instructions);
                        } else {
                            output_instructions.push(Instruction::I64Const(0));
                        }
                        output_instructions.push(Instruction::LocalSet(exp_loc));
                        let to_loc = context.alloc_local(ValType::I64);
                        if let Some(&arg_value) = arguments.get(scalar_arg_start + 1) {
                            context.push_arg_as_type(arg_value, ValType::I64, output_instructions);
                        } else {
                            output_instructions.push(Instruction::I64Const(-1));
                        }
                        output_instructions.push(Instruction::LocalSet(to_loc));
                        crate::wasm::atomics::emit_atomic_wait64(
                            address_location,
                            exp_loc,
                            to_loc,
                            context.is_memory64,
                            output_instructions,
                        );
                    }
                    target_vocabulary::CompilerBuiltinExecution::WasmAtomicNotify => {
                        let cnt_loc = context.alloc_local(ValType::I32);
                        if let Some(&arg_value) = arguments.get(scalar_arg_start) {
                            context.push_arg_as_type(arg_value, ValType::I32, output_instructions);
                        } else {
                            output_instructions.push(Instruction::I32Const(1));
                        }
                        output_instructions.push(Instruction::LocalSet(cnt_loc));
                        crate::wasm::atomics::emit_atomic_notify(
                            address_location,
                            cnt_loc,
                            context.is_memory64,
                            output_instructions,
                        );
                    }
                    target_vocabulary::CompilerBuiltinExecution::FixedActivation(_)
                    | target_vocabulary::CompilerBuiltinExecution::CoreResident(_)
                    | target_vocabulary::CompilerBuiltinExecution::CoreResidentPinnedFieldMut
                    | target_vocabulary::CompilerBuiltinExecution::CoreEach(_)
                    | target_vocabulary::CompilerBuiltinExecution::StaticInterrupt { .. }
                    | target_vocabulary::CompilerBuiltinExecution::AccessLifecycle { .. }
                    | target_vocabulary::CompilerBuiltinExecution::AccessorScalarAccess { .. }
                    | target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32
                    | target_vocabulary::CompilerBuiltinExecution::ProgramImageRetainedSuffixStart
                    | target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32
                    | target_vocabulary::CompilerBuiltinExecution::WasmMemoryGrow
                    | target_vocabulary::CompilerBuiltinExecution::AlphaConsoleReadByte
                    | target_vocabulary::CompilerBuiltinExecution::AlphaConsoleWriteByte
                    | target_vocabulary::CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                        ..
                    } => return diag_err(format!("unexpected builtin execution {builtin:?} in atomic builtin lowering")),
                }
                if let Some(AbstractBoundaryResult::Scalar(scalar_result)) = result {
                    let vt = scalar_to_val_type(scalar_result.scalar_type, context.is_memory64);
                    let destination = context.bind_value(scalar_result.value, vt);
                    context
                        .value_scalars
                        .insert(scalar_result.value, scalar_result.scalar_type);
                    if vt == ValType::I64 {
                        output_instructions.push(Instruction::I64ExtendI32S);
                    }
                    output_instructions.push(Instruction::LocalSet(destination));
                } else {
                    output_instructions.push(Instruction::Drop);
                }
                return Ok(());
            }
            target_vocabulary::CompilerBuiltinExecution::NearestIeeeFloatArithmetic {
                operation,
                format,
            } => {
                emit_nearest_ieee_float_arithmetic(
                    context,
                    operation,
                    format,
                    arguments,
                    result,
                    output_instructions,
                )?;
                return Ok(());
            }
            target_vocabulary::CompilerBuiltinExecution::CoreResident(operation) => {
                return super::ops_resident_each::lower_core_resident(
                    operation,
                    arguments,
                    structural_arguments,
                    result,
                    context,
                    output_instructions,
                );
            }
            target_vocabulary::CompilerBuiltinExecution::CoreResidentPinnedFieldMut => {
                return super::ops_resident_each::lower_core_resident_pinned_field_mut(
                    boundary,
                    arguments,
                    structural_arguments,
                    result,
                    context,
                    output_instructions,
                );
            }
            target_vocabulary::CompilerBuiltinExecution::CoreEach(operation) => {
                return super::ops_resident_each::lower_core_each(
                    operation,
                    structural_arguments,
                    result,
                    context,
                    output_instructions,
                );
            }
            target_vocabulary::CompilerBuiltinExecution::AccessLifecycle { operation, .. } => {
                return lower_access_lifecycle(
                    operation,
                    structural_arguments,
                    result,
                    context,
                    output_instructions,
                );
            }
            target_vocabulary::CompilerBuiltinExecution::AccessorScalarAccess {
                operation, ..
            } => {
                return lower_accessor_scalar_access(
                    operation,
                    arguments,
                    structural_arguments,
                    result,
                    context,
                    output_instructions,
                );
            }
            target_vocabulary::CompilerBuiltinExecution::FixedActivation(_)
                if context.fixed_activations.contains_key(&boundary) => {}
            other @ target_vocabulary::CompilerBuiltinExecution::FixedActivation(_)
            | other @ target_vocabulary::CompilerBuiltinExecution::StaticInterrupt { .. }
            | other @ target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32
            | other
            @ target_vocabulary::CompilerBuiltinExecution::ProgramImageRetainedSuffixStart
            | other @ target_vocabulary::CompilerBuiltinExecution::HostedWriteByteI32
            | other @ target_vocabulary::CompilerBuiltinExecution::AlphaConsoleReadByte
            | other @ target_vocabulary::CompilerBuiltinExecution::AlphaConsoleWriteByte => {
                return diag_err(format!(
                    "compiler builtin {:?} is unsupported on Wasm target",
                    other
                ));
            }
        }
    }

    let fixed_activations = context.fixed_activations;
    let import_plan = context.import_plan;
    let fn_metas = context.fn_metas;
    if let Some(fixed_call) = fixed_activations.get(&boundary) {
        crate::wasm::lower::coroutine::lower_fixed_activation_boundary_call(
            fixed_call,
            boundary,
            arguments,
            structural_arguments,
            result,
            context,
            output_instructions,
        )?;
    } else if let Some(imp) = import_plan.get_by_boundary(boundary) {
        for (arg_index, &arg_v) in arguments.iter().enumerate() {
            let vt = imp
                .sig
                .params
                .get(arg_index)
                .copied()
                .unwrap_or(ValType::I32);
            context.push_arg_as_type(arg_v, vt, output_instructions);
        }
        for sa in structural_arguments {
            let (field_offset, _, _) =
                context.resolve_projection_addr(sa.place, &sa.path, output_instructions);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
        }
        output_instructions.push(Instruction::Call(imp.func_idx));
        if let Some(AbstractBoundaryResult::Scalar(scalar_result)) = result {
            let res_vt = imp.sig.results.first().copied().unwrap_or(ValType::I32);
            let destination = context.bind_value(scalar_result.value, res_vt);
            context
                .value_scalars
                .insert(scalar_result.value, scalar_result.scalar_type);
            output_instructions.push(Instruction::LocalSet(destination));
        } else {
            for _ in 0..imp.sig.results.len() {
                output_instructions.push(Instruction::Drop);
            }
        }
    } else if let Some(site) = invocation_site
        && let Some(callee_mid) = lookup_installed_call(
            context.installed_calls,
            context.meta.machine_id,
            site,
            boundary,
        )
        && let Some(callee_meta) = fn_metas.get(&callee_mid)
    {
        for (arg_index, &arg_v) in arguments.iter().enumerate() {
            let vt = callee_meta
                .sig
                .params
                .get(arg_index)
                .copied()
                .unwrap_or(ValType::I32);
            context.push_arg_as_type(arg_v, vt, output_instructions);
        }
        for sa in structural_arguments {
            let (field_offset, _, _) =
                context.resolve_projection_addr(sa.place, &sa.path, output_instructions);
            if field_offset > 0 {
                emit_addr_const(field_offset, context.is_memory64, output_instructions);
                emit_addr_add(context.is_memory64, output_instructions);
            }
        }
        if callee_meta.sret_size.is_some()
            && let Some(AbstractBoundaryResult::Structural(sret)) = result
        {
            context.place_types.insert(sret.place, sret.structural_type);
            context.record_place_ptr(sret.place, output_instructions);
        }
        output_instructions.push(Instruction::Call(callee_meta.wasm_func_idx));
        if let Some(AbstractBoundaryResult::Scalar(scalar_result)) = result {
            let vt = scalar_to_val_type(scalar_result.scalar_type, context.is_memory64);
            let destination = context.bind_value(scalar_result.value, vt);
            context
                .value_scalars
                .insert(scalar_result.value, scalar_result.scalar_type);
            output_instructions.push(Instruction::LocalSet(destination));
        } else {
            for _ in 0..callee_meta.sig.results.len() {
                output_instructions.push(Instruction::Drop);
            }
        }
    } else {
        let bm = context.body_plan.boundary_machine(boundary);
        return diag_err(format!(
            "wasm target cannot emit unadmitted boundary call {boundary:?} (zero ambient imports): decl={bm:?}"
        ));
    }
    Ok(())
}

fn atomic_scalar_geometry(scalar: ScalarType, is_memory64: bool) -> Option<(u8, u32, bool, bool)> {
    match scalar {
        ScalarType::UnsizedBoolean => None,
        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) => {
            Some((1, 0, false, false))
        }
        ScalarType::Integer(integer) => {
            let signed = integer.sign() == IntegerSign::Signed;
            let bits = if integer.is_address() {
                if is_memory64 { 64 } else { 32 }
            } else {
                integer.bits()?
            };
            match bits {
                8 => Some((1, 0, false, signed)),
                16 => Some((2, 1, false, signed)),
                32 => Some((4, 2, false, signed)),
                64 => Some((8, 3, true, signed)),
                _ => None,
            }
        }
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => Some((4, 2, false, false)),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => Some((8, 3, true, false)),
        ScalarType::BooleanBits(_) | ScalarType::Callable(_) => None,
    }
}

fn sign_extend_subword_atomic(
    byte_size: u8,
    is_signed: bool,
    output_instructions: &mut Vec<Instruction>,
) {
    if !is_signed {
        return;
    }
    match byte_size {
        1 => output_instructions.push(Instruction::I32Extend8S),
        2 => output_instructions.push(Instruction::I32Extend16S),
        _ => {}
    }
}

fn adapt_atomic_result_type(
    byte_size: u8,
    is_64: bool,
    is_signed: bool,
    target_vt: ValType,
    tmp_i64: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    sign_extend_subword_atomic(byte_size, is_signed, output_instructions);
    match (is_64, target_vt) {
        (false, ValType::I64) => output_instructions.push(if is_signed {
            Instruction::I64ExtendI32S
        } else {
            Instruction::I64ExtendI32U
        }),
        (true, ValType::I32) => {
            crate::wasm::memory64::emit_checked_u64_to_i32(tmp_i64, output_instructions)
        }
        (
            _,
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

pub(in crate::wasm::lower) fn lower_atomic_event(
    event: &AbstractAtomicEvent,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    use crate::wasm::atomics::*;
    if let AbstractAtomicEvent::Fence { .. } = event {
        output_instructions.push(atomic_fence());
        return Ok(());
    }
    let Some(location) = event.location() else {
        return diag_err("atomic operation missing target location");
    };
    let (location_offset, tip_ty, tip_scalar) =
        context.resolve_projection_addr(location.root, &location.path, output_instructions);
    if location_offset > 0 {
        emit_addr_const(location_offset, context.is_memory64, output_instructions);
        emit_addr_add(context.is_memory64, output_instructions);
    }

    let event_scalar = match event {
        AbstractAtomicEvent::Load { result, .. } => Some(result.scalar_type),
        AbstractAtomicEvent::ReadModifyWrite { prior, .. } => Some(prior.scalar_type),
        AbstractAtomicEvent::Swap { prior, .. } => Some(prior.scalar_type),
        AbstractAtomicEvent::CompareExchange { observed, .. } => Some(observed.scalar_type),
        AbstractAtomicEvent::Store { value, .. } => context.value_scalars.get(value).copied(),
        AbstractAtomicEvent::CompareExchangeOnce { expected, .. } => {
            context.value_scalars.get(expected).copied()
        }
        AbstractAtomicEvent::Fence { .. } => None,
    };
    let Some(scalar) = context.resolve_atomic_scalar(tip_ty, tip_scalar.or(event_scalar)) else {
        return diag_err("atomic operation missing scalar type");
    };
    // Wasm Threads has no 128-bit atomic instructions; fail closed rather than emitting a
    // non-atomic or locking fallback.
    if matches!(scalar, ScalarType::Integer(integer) if integer.bits() == Some(128)) {
        return diag_err("WebAssembly does not provide a lock-free 128-bit compare-exchange");
    }
    let Some((byte_size, _align_log2, is_64, is_signed)) =
        atomic_scalar_geometry(scalar, context.is_memory64)
    else {
        return diag_err("unsupported WebAssembly atomic scalar type");
    };
    let memarg = Some(MemArg::new(u32::from(byte_size), 0));
    let op_vt = if is_64 { ValType::I64 } else { ValType::I32 };

    // Target address is already on top of the operand stack; consume it directly
    // without allocating a single-use `addr_loc` scratch local.
    match event {
        AbstractAtomicEvent::Load { result, .. } => {
            let res_vt = scalar_to_val_type(result.scalar_type, context.is_memory64);
            let destination = context.bind_value(result.value, res_vt);
            context
                .value_scalars
                .insert(result.value, result.scalar_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_LOAD8_U,
                2 => SUBOP_I32_ATOMIC_LOAD16_U,
                4 => SUBOP_I32_ATOMIC_LOAD,
                _ => SUBOP_I64_ATOMIC_LOAD,
            };
            output_instructions.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(
                byte_size,
                is_64,
                is_signed,
                res_vt,
                context.tmp_i64_b,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractAtomicEvent::Store { value, .. } => {
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_STORE8,
                2 => SUBOP_I32_ATOMIC_STORE16,
                4 => SUBOP_I32_ATOMIC_STORE,
                _ => SUBOP_I64_ATOMIC_STORE,
            };
            context.push_arg_as_type(*value, op_vt, output_instructions);
            output_instructions.push(atomic_instruction(subop, memarg));
        }
        AbstractAtomicEvent::ReadModifyWrite {
            operation,
            operand,
            prior,
            ..
        } => {
            let res_vt = scalar_to_val_type(prior.scalar_type, context.is_memory64);
            let destination = context.bind_value(prior.value, res_vt);
            context.value_scalars.insert(prior.value, prior.scalar_type);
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
            context.push_arg_as_type(*operand, op_vt, output_instructions);
            output_instructions.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(
                byte_size,
                is_64,
                is_signed,
                res_vt,
                context.tmp_i64_b,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractAtomicEvent::Swap { value, prior, .. } => {
            let res_vt = scalar_to_val_type(prior.scalar_type, context.is_memory64);
            let destination = context.bind_value(prior.value, res_vt);
            context.value_scalars.insert(prior.value, prior.scalar_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_RMW8_XCHG_U,
                2 => SUBOP_I32_ATOMIC_RMW16_XCHG_U,
                4 => SUBOP_I32_ATOMIC_RMW_XCHG,
                _ => SUBOP_I64_ATOMIC_RMW_XCHG,
            };
            context.push_arg_as_type(*value, op_vt, output_instructions);
            output_instructions.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(
                byte_size,
                is_64,
                is_signed,
                res_vt,
                context.tmp_i64_b,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractAtomicEvent::CompareExchange {
            expected,
            replacement,
            observed,
            ..
        } => {
            let res_vt = scalar_to_val_type(observed.scalar_type, context.is_memory64);
            let destination = context.bind_value(observed.value, res_vt);
            context
                .value_scalars
                .insert(observed.value, observed.scalar_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_RMW8_CMPXCHG_U,
                2 => SUBOP_I32_ATOMIC_RMW16_CMPXCHG_U,
                4 => SUBOP_I32_ATOMIC_RMW_CMPXCHG,
                _ => SUBOP_I64_ATOMIC_RMW_CMPXCHG,
            };
            context.push_arg_as_type(*expected, op_vt, output_instructions);
            context.push_arg_as_type(*replacement, op_vt, output_instructions);
            output_instructions.push(atomic_instruction(subop, memarg));
            adapt_atomic_result_type(
                byte_size,
                is_64,
                is_signed,
                res_vt,
                context.tmp_i64_b,
                output_instructions,
            );
            output_instructions.push(Instruction::LocalSet(destination));
        }
        AbstractAtomicEvent::CompareExchangeOnce {
            expected,
            replacement,
            outcome,
            ..
        } => {
            context
                .place_types
                .insert(outcome.place, outcome.structural_type);
            let subop = match byte_size {
                1 => SUBOP_I32_ATOMIC_RMW8_CMPXCHG_U,
                2 => SUBOP_I32_ATOMIC_RMW16_CMPXCHG_U,
                4 => SUBOP_I32_ATOMIC_RMW_CMPXCHG,
                _ => SUBOP_I64_ATOMIC_RMW_CMPXCHG,
            };
            let (mismatched_tag, mismatched_off, exchanged_tag, exchanged_off, is_observing) =
                if let Some(layout) = context.layouts.get(outcome.structural_type)
                    && let crate::wasm::memory::WasmTypeLayoutKind::Sum { cases, .. } = &layout.kind
                {
                    let m_tag = cases
                        .first()
                        .map_or(0i32, |case_layout| case_layout.tag_value as i32);
                    let m_off = cases.first().and_then(|case_layout| {
                        case_layout.fields.first().map(|field| field.offset)
                    });
                    let e_tag = cases
                        .get(1)
                        .map_or(1i32, |case_layout| case_layout.tag_value as i32);
                    let e_off = cases.get(1).and_then(|case_layout| {
                        case_layout.fields.first().map(|field| field.offset)
                    });
                    let obs = cases
                        .get(1)
                        .is_some_and(|case_layout| case_layout.fields.is_empty());
                    (m_tag, m_off, e_tag, e_off, obs)
                } else {
                    (0, Some(4), 1, None, true)
                };

            let out_pointer = context.alloc_local(context.addr_ty);
            context.record_place_ptr(outcome.place, output_instructions);
            output_instructions.push(Instruction::LocalSet(out_pointer));

            // Stack holds `[addr]`; push `expected` and tee into `exp_loc`, then push
            // `replacement` (teeing into `rep_loc` only if the mismatch branch stores it).
            let exp_loc = context.alloc_local(op_vt);
            context.push_arg_as_type(*expected, op_vt, output_instructions);
            if byte_size == 1 {
                output_instructions.push(Instruction::I32Const(0xFF));
                output_instructions.push(Instruction::I32And);
            } else if byte_size == 2 {
                output_instructions.push(Instruction::I32Const(0xFFFF));
                output_instructions.push(Instruction::I32And);
            }
            output_instructions.push(Instruction::LocalTee(exp_loc));

            let rep_loc = if !is_observing && mismatched_off.is_some() {
                let loc = context.alloc_local(op_vt);
                context.push_arg_as_type(*replacement, op_vt, output_instructions);
                output_instructions.push(Instruction::LocalTee(loc));
                Some(loc)
            } else {
                context.push_arg_as_type(*replacement, op_vt, output_instructions);
                None
            };

            output_instructions.push(atomic_instruction(subop, memarg));
            let prior_loc = if exchanged_off.is_some() || (is_observing && mismatched_off.is_some())
            {
                let loc = context.alloc_local(op_vt);
                output_instructions.push(Instruction::LocalTee(loc));
                Some(loc)
            } else {
                None
            };

            output_instructions.push(Instruction::LocalGet(exp_loc));
            output_instructions.push(if is_64 {
                Instruction::I64Eq
            } else {
                Instruction::I32Eq
            });
            output_instructions.push(Instruction::If(crate::wasm::codec::BlockType::Empty));
            output_instructions.push(Instruction::LocalGet(out_pointer));
            output_instructions.push(Instruction::I32Const(exchanged_tag));
            output_instructions.push(Instruction::I32Store(MemArg::new(4, 0)));
            if let (Some(field_offset), Some(prior_loc)) = (exchanged_off, prior_loc) {
                output_instructions.push(Instruction::LocalGet(out_pointer));
                output_instructions.push(Instruction::LocalGet(prior_loc));
                sign_extend_subword_atomic(byte_size, is_signed, output_instructions);
                emit_scalar_store(
                    scalar,
                    field_offset,
                    context.is_memory64,
                    output_instructions,
                );
            }
            output_instructions.push(Instruction::Else);
            output_instructions.push(Instruction::LocalGet(out_pointer));
            output_instructions.push(Instruction::I32Const(mismatched_tag));
            output_instructions.push(Instruction::I32Store(MemArg::new(4, 0)));
            if let Some(field_offset) = mismatched_off {
                output_instructions.push(Instruction::LocalGet(out_pointer));
                if is_observing {
                    if let Some(prior_loc) = prior_loc {
                        output_instructions.push(Instruction::LocalGet(prior_loc));
                        sign_extend_subword_atomic(byte_size, is_signed, output_instructions);
                    }
                } else if let Some(rep_loc) = rep_loc {
                    output_instructions.push(Instruction::LocalGet(rep_loc));
                }
                emit_scalar_store(
                    scalar,
                    field_offset,
                    context.is_memory64,
                    output_instructions,
                );
            }
            output_instructions.push(Instruction::End);
        }
        AbstractAtomicEvent::Fence { .. } => {
            return diag_err("unexpected atomic fence event in atomic lowering");
        }
    }
    Ok(())
}

pub(in crate::wasm::lower) fn emit_record_field_inits(
    destination_place: PlaceId,
    struct_type: StructuralTypeId,
    case_hint: Option<semantic_vocabulary::StructuralCaseId>,
    fields: &[RecordFieldInitializer],
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) {
    for init in fields {
        let Some((field_offset, field_size, fty)) =
            resolve_field_in_layout(context.layouts, struct_type, case_hint, init.field)
        else {
            continue;
        };
        match &init.value {
            RecordFieldValue::Uninitialized => {}
            RecordFieldValue::PendingScalar { value } | RecordFieldValue::Scalar { value, .. } => {
                if let Some(sc) = fty
                    .scalar_type()
                    .or_else(|| context.value_scalars.get(value).copied())
                {
                    let vt = scalar_to_val_type(sc, context.is_memory64);
                    let vloc = context.ensure_value_as_type(*value, vt, output_instructions);
                    context.record_place_ptr(destination_place, output_instructions);
                    output_instructions.push(Instruction::LocalGet(vloc));
                    emit_scalar_store(sc, field_offset, context.is_memory64, output_instructions);
                }
            }
            RecordFieldValue::Structural(arg) => {
                if field_size == 0 {
                    continue;
                }
                context.record_place_ptr(destination_place, output_instructions);
                if field_offset > 0 {
                    emit_addr_const(field_offset, context.is_memory64, output_instructions);
                    emit_addr_add(context.is_memory64, output_instructions);
                }
                let (soff, _, _) =
                    context.resolve_projection_addr(arg.place, &arg.path, output_instructions);
                if soff > 0 {
                    emit_addr_const(soff, context.is_memory64, output_instructions);
                    emit_addr_add(context.is_memory64, output_instructions);
                }
                emit_memory_copy_const_len(field_size, context.is_memory64, output_instructions);
            }
        }
    }
}

pub(in crate::wasm::lower) fn emit_nearest_ieee_float_arithmetic(
    context: &mut FnLowerCtx<'_>,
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
    let arg_at = |arg_index: usize| -> Result<ValueId, Vec<Diagnostic>> {
        arguments.get(arg_index).copied().ok_or_else(|| {
            vec![Diagnostic::error(format!(
                "missing operand {arg_index} for scalar IEEE float operation {operation:?}"
            ))]
        })
    };
    let store_scalar = |context: &mut FnLowerCtx<'_>, out: &mut Vec<Instruction>| {
        if let Some(AbstractBoundaryResult::Scalar(scalar_result)) = result {
            let vt = scalar_to_val_type(scalar_result.scalar_type, context.is_memory64);
            let destination = context.bind_value(scalar_result.value, vt);
            context
                .value_scalars
                .insert(scalar_result.value, scalar_result.scalar_type);
            out.push(Instruction::LocalSet(destination));
        } else {
            out.push(Instruction::Drop);
        }
    };

    match operation {
        Op::Add | Op::Subtract | Op::Multiply | Op::Divide => {
            let left_argument = arg_at(0)?;
            let right_argument = arg_at(1)?;
            context.push_arg_as_type(left_argument, fvt, out);
            context.push_arg_as_type(right_argument, fvt, out);
            out.push(match (format, operation) {
                (IeeeFloatFormat::Binary32, Op::Add) => Instruction::F32Add,
                (IeeeFloatFormat::Binary32, Op::Subtract) => Instruction::F32Sub,
                (IeeeFloatFormat::Binary32, Op::Multiply) => Instruction::F32Mul,
                (IeeeFloatFormat::Binary32, Op::Divide) => Instruction::F32Div,
                (IeeeFloatFormat::Binary64, Op::Add) => Instruction::F64Add,
                (IeeeFloatFormat::Binary64, Op::Subtract) => Instruction::F64Sub,
                (IeeeFloatFormat::Binary64, Op::Multiply) => Instruction::F64Mul,
                (IeeeFloatFormat::Binary64, Op::Divide) => Instruction::F64Div,
                other => return diag_err(format!("unexpected float operation {other:?}")),
            });
            store_scalar(context, out);
        }
        Op::Minimum | Op::Maximum => {
            let a_loc = context.alloc_local(fvt);
            let b_loc = context.alloc_local(fvt);
            context.push_arg_as_type(arg_at(0)?, fvt, out);
            out.push(Instruction::LocalSet(a_loc));
            context.push_arg_as_type(arg_at(1)?, fvt, out);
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
                other => return diag_err(format!("unexpected float operation {other:?}")),
            });
            out.push(Instruction::Select);
            store_scalar(context, out);
        }
        Op::Negate | Op::SquareRoot => {
            context.push_arg_as_type(arg_at(0)?, fvt, out);
            out.push(match (format, operation) {
                (IeeeFloatFormat::Binary32, Op::Negate) => Instruction::F32Neg,
                (IeeeFloatFormat::Binary32, Op::SquareRoot) => Instruction::F32Sqrt,
                (IeeeFloatFormat::Binary64, Op::Negate) => Instruction::F64Neg,
                (IeeeFloatFormat::Binary64, Op::SquareRoot) => Instruction::F64Sqrt,
                other => return diag_err(format!("unexpected float operation {other:?}")),
            });
            store_scalar(context, out);
        }
        Op::MultiplyThenAdd => {
            context.push_arg_as_type(arg_at(0)?, fvt, out);
            context.push_arg_as_type(arg_at(1)?, fvt, out);
            out.push(if format == IeeeFloatFormat::Binary32 {
                Instruction::F32Mul
            } else {
                Instruction::F64Mul
            });
            context.push_arg_as_type(arg_at(2)?, fvt, out);
            out.push(if format == IeeeFloatFormat::Binary32 {
                Instruction::F32Add
            } else {
                Instruction::F64Add
            });
            store_scalar(context, out);
        }
        Op::ConvertFormat => {
            let src_vt = match format {
                IeeeFloatFormat::Binary32 => ValType::F64,
                IeeeFloatFormat::Binary64 => ValType::F32,
            };
            context.push_arg_as_type(arg_at(0)?, src_vt, out);
            out.push(match format {
                IeeeFloatFormat::Binary32 => Instruction::F32DemoteF64,
                IeeeFloatFormat::Binary64 => Instruction::F64PromoteF32,
            });
            store_scalar(context, out);
        }
        Op::FromInteger(carrier) => {
            let argument = arg_at(0)?;
            match carrier {
                Carrier::I8 | Carrier::I16 | Carrier::I32 => {
                    context.push_arg_as_type(argument, ValType::I32, out);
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
                    context.push_arg_as_type(argument, ValType::I32, out);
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
                    context.push_arg_as_type(argument, ValType::I64, out);
                    out.push(if format == IeeeFloatFormat::Binary32 {
                        Instruction::F32ConvertI64S
                    } else {
                        Instruction::F64ConvertI64S
                    });
                }
                Carrier::U64 => {
                    context.push_arg_as_type(argument, ValType::I64, out);
                    out.push(if format == IeeeFloatFormat::Binary32 {
                        Instruction::F32ConvertI64U
                    } else {
                        Instruction::F64ConvertI64U
                    });
                }
            }
            store_scalar(context, out);
        }
        Op::TruncateToInteger { target, domain } => {
            context.push_arg_as_type(arg_at(0)?, fvt, out);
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
                    let value_local = context.alloc_local(ValType::I32);
                    out.push(Instruction::LocalSet(value_local));
                    out.push(Instruction::I32Const(min));
                    out.push(Instruction::LocalGet(value_local));
                    out.push(Instruction::LocalGet(value_local));
                    out.push(Instruction::I32Const(min));
                    out.push(Instruction::I32LtS);
                    out.push(Instruction::Select);
                    out.push(Instruction::LocalSet(value_local));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::LocalGet(value_local));
                    out.push(Instruction::LocalGet(value_local));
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
                    let value_local = context.alloc_local(ValType::I32);
                    out.push(Instruction::LocalSet(value_local));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::LocalGet(value_local));
                    out.push(Instruction::LocalGet(value_local));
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
                    let value_local = context.alloc_local(ValType::I32);
                    out.push(Instruction::LocalTee(value_local));
                    out.push(Instruction::I32Const(bias));
                    out.push(Instruction::I32Add);
                    out.push(Instruction::I32Const(span));
                    out.push(Instruction::I32GtU);
                    out.push(Instruction::If(BlockType::Empty));
                    out.push(Instruction::Unreachable);
                    out.push(Instruction::End);
                    out.push(Instruction::LocalGet(value_local));
                }
                (Domain::Trapping, Carrier::U8 | Carrier::U16) => {
                    let max = if target == Carrier::U8 {
                        255i32
                    } else {
                        65535i32
                    };
                    let value_local = context.alloc_local(ValType::I32);
                    out.push(Instruction::LocalTee(value_local));
                    out.push(Instruction::I32Const(max));
                    out.push(Instruction::I32GtU);
                    out.push(Instruction::If(BlockType::Empty));
                    out.push(Instruction::Unreachable);
                    out.push(Instruction::End);
                    out.push(Instruction::LocalGet(value_local));
                }
                (
                    Domain::Exact | Domain::Saturating | Domain::Trapping,
                    Carrier::I32 | Carrier::I64 | Carrier::U32 | Carrier::U64,
                ) => {}
            }
            store_scalar(context, out);
        }
        Op::Compare(cmp) => {
            context.push_arg_as_type(arg_at(0)?, fvt, out);
            context.push_arg_as_type(arg_at(1)?, fvt, out);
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
            store_scalar(context, out);
        }
        Op::IsNan | Op::IsInfinite | Op::IsFinite | Op::IsNormal | Op::IsSubnormal => {
            context.push_arg_as_type(arg_at(0)?, fvt, out);
            let is_f32 = format == IeeeFloatFormat::Binary32;
            let (abs_mask, inf, min_norm, norm_span, sub_span) = if is_f32 {
                out.push(Instruction::I32ReinterpretF32);
                (
                    0x7FFF_FFFFu64,
                    0x7F80_0000u64,
                    0x0080_0000u64,
                    0x7F00_0000u64,
                    0x007F_FFFFu64,
                )
            } else {
                out.push(Instruction::I64ReinterpretF64);
                (
                    0x7FFF_FFFF_FFFF_FFFFu64,
                    0x7FF0_0000_0000_0000u64,
                    0x0010_0000_0000_0000u64,
                    0x7FE0_0000_0000_0000u64,
                    0x000F_FFFF_FFFF_FFFFu64,
                )
            };
            let push_bits = |val: u64, out: &mut Vec<Instruction>| {
                out.push(if is_f32 {
                    Instruction::I32Const(val as u32 as i32)
                } else {
                    Instruction::I64Const(val as i64)
                });
            };
            let (sub_op, eq_op, lt_op, gt_op) = if is_f32 {
                (
                    Instruction::I32Sub,
                    Instruction::I32Eq,
                    Instruction::I32LtU,
                    Instruction::I32GtU,
                )
            } else {
                (
                    Instruction::I64Sub,
                    Instruction::I64Eq,
                    Instruction::I64LtU,
                    Instruction::I64GtU,
                )
            };
            push_bits(abs_mask, out);
            out.push(if is_f32 {
                Instruction::I32And
            } else {
                Instruction::I64And
            });
            match operation {
                Op::IsNan => {
                    push_bits(inf, out);
                    out.push(gt_op);
                }
                Op::IsInfinite => {
                    push_bits(inf, out);
                    out.push(eq_op);
                }
                Op::IsFinite => {
                    push_bits(inf, out);
                    out.push(lt_op);
                }
                Op::IsNormal => {
                    push_bits(min_norm, out);
                    out.push(sub_op);
                    push_bits(norm_span, out);
                    out.push(lt_op);
                }
                Op::IsSubnormal => {
                    push_bits(1, out);
                    out.push(sub_op);
                    push_bits(sub_span, out);
                    out.push(lt_op);
                }
                other @ Op::DirectedBinary { .. }
                | other @ Op::DirectedSquareRoot { .. }
                | other @ Op::DirectedFusedMultiplyAdd { .. }
                | other @ Op::Add
                | other @ Op::Subtract
                | other @ Op::Multiply
                | other @ Op::Divide
                | other @ Op::Minimum
                | other @ Op::Maximum
                | other @ Op::Negate
                | other @ Op::SquareRoot
                | other @ Op::ConvertFormat
                | other @ Op::FromInteger(_)
                | other @ Op::TruncateToInteger { .. }
                | other @ Op::MultiplyThenAdd
                | other @ Op::FusedMultiplyAdd
                | other @ Op::Classify
                | other @ Op::Compare(_) => {
                    return diag_err(format!("unexpected float predicate {other:?}"));
                }
            }
            store_scalar(context, out);
        }
        Op::Classify => {
            let Some(AbstractBoundaryResult::Structural(sret)) = result else {
                return diag_err("Float::classify requires structural result place");
            };
            context.place_types.insert(sret.place, sret.structural_type);
            let sret_pointer = context.alloc_local(context.addr_ty);
            context.record_place_ptr(sret.place, out);
            out.push(Instruction::LocalSet(sret_pointer));

            let tag_loc = context.alloc_local(ValType::I32);
            let neg_loc = context.alloc_local(ValType::I32);
            context.push_arg_as_type(arg_at(0)?, fvt, out);
            if format == IeeeFloatFormat::Binary32 {
                let bits = context.alloc_local(ValType::I32);
                let abs = context.alloc_local(ValType::I32);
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
                let bits = context.alloc_local(ValType::I64);
                let abs = context.alloc_local(ValType::I64);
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
            out.push(Instruction::LocalGet(sret_pointer));
            out.push(Instruction::LocalGet(tag_loc));
            out.push(Instruction::I32Store(MemArg {
                align: 2,
                offset: 0,
            }));
            out.push(Instruction::LocalGet(sret_pointer));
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
            return diag_err(format!(
                "scalar float operation {operation:?} is unsupported on Wasm target"
            ));
        }
    }
    Ok(())
}

pub(in crate::wasm::lower) fn sum_case_field_offset(
    layouts: &WasmLayouts,
    struct_id: StructuralTypeId,
    case_id: StructuralCaseId,
    field_index: usize,
) -> Option<u64> {
    let layout = layouts.get(struct_id)?;
    let WasmTypeLayoutKind::Sum { cases, .. } = &layout.kind else {
        return None;
    };
    cases
        .iter()
        .find(|case| case.id == case_id)
        .and_then(|case| case.fields.get(field_index))
        .map(|field| field.offset)
}

pub(in crate::wasm::lower) fn lookup_installed_call(
    installed_calls: &FlatIdMap<MachineId, Vec<(InvocationSite, BoundaryMachineId, MachineId)>>,
    caller: MachineId,
    site: InvocationSite,
    boundary: BoundaryMachineId,
) -> Option<MachineId> {
    installed_calls
        .get(&caller)?
        .iter()
        .find(|(entry_site, entry_boundary, _)| *entry_site == site && *entry_boundary == boundary)
        .map(|(_, _, callee)| *callee)
}

pub(in crate::wasm::lower) fn collect_sorted_worker_machines(
    plan: &AbstractOperationPlan,
    fixed_activations: &FlatIdMap<BoundaryMachineId, FixedActivationCall>,
    installed_calls: &FlatIdMap<MachineId, Vec<(InvocationSite, BoundaryMachineId, MachineId)>>,
) -> Vec<MachineId> {
    let func_by_id: FlatIdMap<MachineId, &AbstractFunction> = plan
        .functions
        .iter()
        .map(|func| (func.machine, func))
        .collect();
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
            for operation in &blk.operations {
                match operation {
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
                for operation in &blk.operations {
                    match operation {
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
            for &child in children {
                visit(child, deps, state, ordered);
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

pub(in crate::wasm::lower) fn resolve_sa_ptr(
    context: &mut FnLowerCtx<'_>,
    sa: &StructuralArgument,
    output_instructions: &mut Vec<Instruction>,
) -> (u32, Option<StructuralTypeId>) {
    let (field_offset, tid, _) =
        context.resolve_projection_addr(sa.place, &sa.path, output_instructions);
    if field_offset > 0 {
        emit_addr_const(field_offset, context.is_memory64, output_instructions);
        emit_addr_add(context.is_memory64, output_instructions);
    }
    let ptr_loc = context.alloc_local(context.addr_ty);
    output_instructions.push(Instruction::LocalSet(ptr_loc));
    (ptr_loc, tid)
}

pub(in crate::wasm::lower) fn resolve_borrowed_target_ptr(
    context: &mut FnLowerCtx<'_>,
    sa: &StructuralArgument,
    output_instructions: &mut Vec<Instruction>,
) -> u32 {
    let (field_offset, tid_opt, _) =
        context.resolve_projection_addr(sa.place, &sa.path, output_instructions);
    let is_ref = tid_opt
        .and_then(|tid| context.layouts.get(tid))
        .is_some_and(|layout| matches!(layout.kind, WasmTypeLayoutKind::Reference(_)));
    if is_ref {
        emit_addr_load(
            field_offset + u64::from(context.layouts.reference_layout.address_byte_offset),
            context.is_memory64,
            output_instructions,
        );
    } else if field_offset > 0 {
        emit_addr_const(field_offset, context.is_memory64, output_instructions);
        emit_addr_add(context.is_memory64, output_instructions);
    }
    let ptr_loc = context.alloc_local(context.addr_ty);
    output_instructions.push(Instruction::LocalSet(ptr_loc));
    ptr_loc
}

pub(in crate::wasm::lower) fn resolve_slice_ptr_len(
    context: &mut FnLowerCtx<'_>,
    sa: &StructuralArgument,
    output_instructions: &mut Vec<Instruction>,
) -> (u32, u32) {
    let (slice_offset, _, _) =
        context.resolve_projection_addr(sa.place, &sa.path, output_instructions);
    let desc_loc = context.alloc_local(context.addr_ty);
    let ptr_loc = context.alloc_local(context.addr_ty);
    let len_loc = context.alloc_local(context.addr_ty);
    output_instructions.push(Instruction::LocalTee(desc_loc));
    emit_addr_load(slice_offset, context.is_memory64, output_instructions);
    output_instructions.push(Instruction::LocalSet(ptr_loc));
    output_instructions.push(Instruction::LocalGet(desc_loc));
    emit_addr_load(
        slice_offset + context.layouts.pointer_size,
        context.is_memory64,
        output_instructions,
    );
    output_instructions.push(Instruction::LocalSet(len_loc));
    (ptr_loc, len_loc)
}

fn lower_access_lifecycle(
    operation: terminal_psi::TerminalAccessLifecycleOperation,
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    match operation {
        terminal_psi::TerminalAccessLifecycleOperation::View => {
            let Some(storage_argument) = structural_arguments.first() else {
                return diag_err("access lifecycle view missing storage argument on Wasm target");
            };
            let Some(AbstractBoundaryResult::Structural(view_result)) = result else {
                return diag_err(
                    "access lifecycle view requires a structural reference result on Wasm target",
                );
            };
            let storage_ptr = context.resolve_structural_arg_ptr(
                storage_argument.place,
                &storage_argument.path,
                output_instructions,
            );
            context
                .place_types
                .insert(view_result.place, view_result.structural_type);
            context.record_place_ptr(view_result.place, output_instructions);
            output_instructions.push(Instruction::LocalGet(storage_ptr));
            emit_addr_store(
                u64::from(context.layouts.reference_layout.address_byte_offset),
                context.is_memory64,
                output_instructions,
            );
            Ok(())
        }
    }
}

fn lower_accessor_scalar_access(
    operation: terminal_psi::TerminalAccessorKind,
    arguments: &[ValueId],
    structural_arguments: &[StructuralArgument],
    result: Option<&AbstractBoundaryResult>,
    context: &mut FnLowerCtx<'_>,
    output_instructions: &mut Vec<Instruction>,
) -> Result<(), Vec<Diagnostic>> {
    let Some((accessor_argument, replacement_arguments)) = structural_arguments.split_first()
    else {
        return diag_err("accessor access missing target carrier argument on Wasm target");
    };
    let field_address_local = context.resolve_structural_arg_ptr(
        accessor_argument.place,
        &accessor_argument.path,
        output_instructions,
    );

    let reads_old = match operation {
        terminal_psi::TerminalAccessorKind::Read
        | terminal_psi::TerminalAccessorKind::Take
        | terminal_psi::TerminalAccessorKind::Swap => true,
        terminal_psi::TerminalAccessorKind::Write => false,
    };
    let writes_new = match operation {
        terminal_psi::TerminalAccessorKind::Write | terminal_psi::TerminalAccessorKind::Swap => {
            true
        }
        terminal_psi::TerminalAccessorKind::Read | terminal_psi::TerminalAccessorKind::Take => {
            false
        }
    };

    match result {
        Some(AbstractBoundaryResult::Scalar(scalar_result)) => {
            if !reads_old || !replacement_arguments.is_empty() {
                return diag_err("invalid scalar accessor access operand shape on Wasm target");
            }
            let scalar_type = scalar_result.scalar_type;
            let result_val_type = scalar_to_val_type(scalar_type, context.is_memory64);
            let destination_local = context.bind_value(scalar_result.value, result_val_type);
            context
                .value_scalars
                .insert(scalar_result.value, scalar_type);
            output_instructions.push(Instruction::LocalGet(field_address_local));
            emit_scalar_load(scalar_type, 0, context.is_memory64, output_instructions);
            output_instructions.push(Instruction::LocalSet(destination_local));
            if writes_new {
                let [replacement_value] = arguments else {
                    return diag_err(
                        "scalar accessor swap missing replacement value on Wasm target",
                    );
                };
                output_instructions.push(Instruction::LocalGet(field_address_local));
                context.push_arg_as_type(*replacement_value, result_val_type, output_instructions);
                emit_scalar_store(scalar_type, 0, context.is_memory64, output_instructions);
            } else if !arguments.is_empty() {
                return diag_err(
                    "scalar accessor read received unexpected value arguments on Wasm target",
                );
            }
            Ok(())
        }
        Some(AbstractBoundaryResult::Structural(structural_result)) => {
            if !reads_old || !arguments.is_empty() {
                return diag_err("invalid structural accessor access operand shape on Wasm target");
            }
            let Some(layout) = context.layouts.get(structural_result.structural_type) else {
                return diag_err("structural accessor access missing result layout on Wasm target");
            };
            let byte_size = layout.size;
            context
                .place_types
                .insert(structural_result.place, structural_result.structural_type);
            if byte_size > 0 {
                context.record_place_ptr(structural_result.place, output_instructions);
                output_instructions.push(Instruction::LocalGet(field_address_local));
                emit_memory_copy_const_len(byte_size, context.is_memory64, output_instructions);
            }
            if writes_new {
                let [replacement_argument] = replacement_arguments else {
                    return diag_err(
                        "structural accessor swap missing replacement argument on Wasm target",
                    );
                };
                let replacement_ptr = context.resolve_structural_arg_ptr(
                    replacement_argument.place,
                    &replacement_argument.path,
                    output_instructions,
                );
                if byte_size > 0 {
                    output_instructions.push(Instruction::LocalGet(field_address_local));
                    output_instructions.push(Instruction::LocalGet(replacement_ptr));
                    emit_memory_copy_const_len(byte_size, context.is_memory64, output_instructions);
                }
            } else if !replacement_arguments.is_empty() {
                return diag_err(
                    "structural accessor read received unexpected replacement arguments on Wasm target",
                );
            }
            Ok(())
        }
        None | Some(AbstractBoundaryResult::Unit) => {
            if reads_old || !writes_new {
                return diag_err("accessor access missing required result on Wasm target");
            }
            match (arguments, replacement_arguments) {
                ([replacement_value], []) => {
                    let Some(&scalar_type) = context.value_scalars.get(replacement_value) else {
                        return diag_err(
                            "scalar accessor write missing replacement scalar type on Wasm target",
                        );
                    };
                    let val_type = scalar_to_val_type(scalar_type, context.is_memory64);
                    output_instructions.push(Instruction::LocalGet(field_address_local));
                    context.push_arg_as_type(*replacement_value, val_type, output_instructions);
                    emit_scalar_store(scalar_type, 0, context.is_memory64, output_instructions);
                    Ok(())
                }
                ([], [replacement_argument]) => {
                    let (replacement_offset, replacement_type, _) = context
                        .resolve_projection_addr(
                            replacement_argument.place,
                            &replacement_argument.path,
                            output_instructions,
                        );
                    if replacement_offset > 0 {
                        emit_addr_const(
                            replacement_offset,
                            context.is_memory64,
                            output_instructions,
                        );
                        emit_addr_add(context.is_memory64, output_instructions);
                    }
                    let replacement_ptr = context.alloc_local(context.addr_ty);
                    output_instructions.push(Instruction::LocalSet(replacement_ptr));
                    let Some(type_id) = replacement_type else {
                        return diag_err(
                            "structural accessor write missing replacement type on Wasm target",
                        );
                    };
                    let Some(layout) = context.layouts.get(type_id) else {
                        return diag_err(
                            "structural accessor write missing replacement layout on Wasm target",
                        );
                    };
                    if layout.size > 0 {
                        output_instructions.push(Instruction::LocalGet(field_address_local));
                        output_instructions.push(Instruction::LocalGet(replacement_ptr));
                        emit_memory_copy_const_len(
                            layout.size,
                            context.is_memory64,
                            output_instructions,
                        );
                    }
                    Ok(())
                }
                _ => diag_err(
                    "accessor write received invalid replacement operand shape on Wasm target",
                ),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn atomic_boolean_requires_byte_storage() {
        for width in [1, 8, 16, 64] {
            let scalar = super::ScalarType::boolean_storage_type(width).unwrap();
            assert_eq!(
                super::atomic_scalar_geometry(scalar, false),
                (width == 8).then_some((1, 0, false, false))
            );
        }
    }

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
