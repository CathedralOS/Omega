//! Pre-compiled flat VM representation for an `AdmittedTerminalProgram`.
//!
//! Lowers each admitted `TerminalMachine` once into integer-indexed blocks,
//! dense scalar register-slot instructions, pre-resolved call/jump targets,
//! and pre-validated scalar record field read/store descriptors. Execution
//! falls back to the general reference interpreter for any operation or
//! runtime state outside the fast paths, preserving exact Psi semantics.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::embedding::program::AdmittedTerminalProgram;
use crate::engine::execution::{OperationFlow, SuspendedCallResult, TerminalExecution};
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::scalar_slots::ScalarSlots;
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerType, IntegerValue, MachineId, ObligationId, PlaceId, ScalarType,
    StructuralFieldId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    Operation, OperationKind, StructuralAccess, StructuralMultiplicity, StructuralPathSegment,
    StructuralTypeShape, TerminalMachineResult, Terminator,
};

#[derive(Debug, Clone, Copy)]
pub(crate) enum FastIntBinOp {
    ExactAdd,
    WrappingAdd,
    ExactSub,
    WrappingSub,
    ExactMul,
    WrappingMul,
    ExactDiv,
    ExactRem,
    WrappingDiv,
    WrappingRem,
    SatDiv,
    SatRem,
    SatAdd,
    SatSub,
    SatMul,
    BitAnd,
    BitOr,
    BitXor,
    WrapShl,
    WrapShr,
    ExactShl,
    ExactShr,
}

#[derive(Debug, Clone, Copy)]
pub(crate) enum FastIntCmpOp {
    Eq,
    Lt,
    Le,
}

#[derive(Debug)]
pub(crate) enum CompiledOp {
    IntegerConstant {
        dst: usize,
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    BooleanConstant {
        dst: usize,
        value: bool,
    },
    IntBinOp {
        op: FastIntBinOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
        ty: IntegerType,
        obligation: Option<ObligationId>,
    },
    IntCmp {
        op: FastIntCmpOp,
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    IntBitNot {
        dst: usize,
        src: usize,
        ty: IntegerType,
    },
    IntCast {
        exact: bool,
        dst: usize,
        src: usize,
        dst_ty: IntegerType,
        obligation: Option<ObligationId>,
    },
    BoolNot {
        dst: usize,
        src: usize,
    },
    BoolEq {
        dst: usize,
        lhs: usize,
        rhs: usize,
    },
    /// Direct call to a pure-scalar machine (no structural parameters, claims,
    /// or services).
    PureScalarCall {
        callee_idx: usize,
        args: Box<[usize]>,
        dst: Option<(usize, ValueId)>,
    },
    /// Direct read of a single non-atomic scalar field of a record place.
    FastRecordFieldRead {
        dst: usize,
        source: PlaceId,
        expected_type: StructuralTypeId,
        field: StructuralFieldId,
        scalar_type: ScalarType,
    },
    /// Pre-validated write of a scalar field on a mutable/owned record parameter.
    FastRecordFieldStore {
        destination: PlaceId,
        expected_type: StructuralTypeId,
        field: StructuralFieldId,
        value_slot: usize,
        scalar_type: ScalarType,
    },
    /// Fallback to the general operation dispatcher.
    Generic,
}

#[derive(Debug)]
pub(crate) struct FastEdge {
    pub(crate) edge: EdgeId,
    pub(crate) target_id: BlockId,
    pub(crate) arg_slots: Box<[usize]>,
    pub(crate) param_slots: Box<[(usize, ScalarType)]>,
    /// Borrowed structural block parameters that rebind directly to the exact
    /// same `PlaceId` (`place <- place`, empty path, no qualifications).
    pub(crate) self_rebind_places: Box<[(PlaceId, StructuralTypeId)]>,
}

#[derive(Debug)]
pub(crate) enum CompiledTerminator {
    FastJump(FastEdge),
    FastConditional {
        cond_slot: usize,
        when_true: FastEdge,
        when_false: FastEdge,
    },
    FastReturnScalar {
        value_slot: usize,
    },
    FastReturnUnit,
    Generic,
}

#[derive(Debug)]
pub(crate) struct CompiledBlock {
    pub(crate) ops: Vec<CompiledOp>,
    pub(crate) terminator: CompiledTerminator,
}

#[derive(Debug)]
pub(crate) struct CompiledMachine {
    pub(crate) id: MachineId,
    pub(crate) entry_block_id: BlockId,
    pub(crate) blocks: Vec<CompiledBlock>,
    pub(crate) scalar_params: Box<[(usize, ScalarType)]>,
}

impl CompiledMachine {
    #[inline]
    pub(crate) fn block_index(
        &self,
        machine: &terminal_psi::TerminalMachine,
        id: BlockId,
    ) -> Option<usize> {
        let pos = usize::try_from(id.get().checked_sub(1)?).ok()?;
        if machine.blocks.get(pos).is_some_and(|b| b.id == id) {
            return Some(pos);
        }
        machine.blocks.iter().position(|b| b.id == id)
    }
}

#[derive(Debug)]
pub(crate) struct CompiledProgram {
    /// Lazily compiled per-machine bytecode, indexed in `module.machines` order.
    machines: Vec<std::sync::OnceLock<CompiledMachine>>,
    /// Dense lookup from `MachineId::get() - 1` -> index in `machines` (u32::MAX if absent).
    dense_machine_map: Vec<u32>,
    /// Sorted fallback map for machine IDs above the dense table cap.
    overflow_machine_map: Vec<(MachineId, usize)>,
    /// Precomputed pure-scalar eligibility for each machine in `module.machines` order.
    pure_scalar_flags: Vec<bool>,
}

impl CompiledProgram {
    pub(crate) fn compile(program: &AdmittedTerminalProgram<'_>) -> Self {
        let module = &*program.catalogs;

        // Build dense MachineId -> machine_idx table, plus sorted overflow for large IDs.
        let mut max_mid: u64 = 0;
        let mut overflow_machine_map = Vec::new();
        for m in &module.machines {
            if m.id.get() <= 65_536 {
                max_mid = max_mid.max(m.id.get());
            }
        }
        let mut dense_machine_map = vec![u32::MAX; max_mid as usize];
        for (idx, m) in module.machines.iter().enumerate() {
            if let Ok(pos) = usize::try_from(m.id.get() - 1)
                && pos < dense_machine_map.len()
            {
                dense_machine_map[pos] = idx as u32;
            } else {
                overflow_machine_map.push((m.id, idx));
            }
        }
        if overflow_machine_map.len() > 1 {
            overflow_machine_map.sort_unstable_by_key(|&(id, _)| id);
        }

        let pure_scalar_flags: Vec<bool> = module
            .machines
            .iter()
            .map(|m| {
                m.structural_parameters.is_empty()
                    && m.entry_claims.is_empty()
                    && m.content_entry_claims.is_empty()
                    && m.block_entry_claims.is_empty()
                    && matches!(
                        m.result,
                        TerminalMachineResult::Scalar(_) | TerminalMachineResult::Unit
                    )
                    && m.parameters
                        .iter()
                        .all(|p| ScalarSlots::dense_index(p.id).is_some())
            })
            .collect();

        let machines = (0..module.machines.len())
            .map(|_| std::sync::OnceLock::new())
            .collect();

        Self {
            machines,
            dense_machine_map,
            overflow_machine_map,
            pure_scalar_flags,
        }
    }

    /// Returns the compiled representation of `module.machines[idx]`,
    /// compiling it on first execution so short invocations (such as
    /// calling policies or layout policies) never compile unvisited machines.
    pub(crate) fn machine(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        idx: usize,
    ) -> &CompiledMachine {
        self.machines[idx].get_or_init(|| self.compile_machine(program, idx))
    }

    fn compile_machine(
        &self,
        program: &AdmittedTerminalProgram<'_>,
        idx: usize,
    ) -> CompiledMachine {
        let module = &*program.catalogs;
        let machine = &module.machines[idx];
        let types = program.structural_types();
        let needs_package_sites = machine.blocks.iter().any(|block| {
            block.operations.iter().any(|op| {
                matches!(
                    &op.kind,
                    OperationKind::StructuralScalarFieldStore { path, .. } if path.is_empty()
                )
            })
        });
        let package_sites = if needs_package_sites {
            program.package_sites().ok()
        } else {
            None
        };
        let lookup_machine = |id: MachineId| -> Option<usize> { self.machine_index(id) };

        // Precompute per-block metadata once so the dominance check avoids
        // rescanning operations for every block pair and skips dominator
        // construction entirely when no block carries structural state.
        let mut block_scalar_params: Vec<Box<[(usize, ScalarType)]>> =
            Vec::with_capacity(machine.blocks.len());
        let mut block_scalar_params_dense = Vec::with_capacity(machine.blocks.len());
        let mut block_has_structural_ops = Vec::with_capacity(machine.blocks.len());
        let mut structural_blocks: Vec<(usize, BlockId)> = Vec::new();
        let mut all_have_structural_ops = true;
        for (block_idx, block) in machine.blocks.iter().enumerate() {
            let mut sp = Vec::with_capacity(block.parameters.len());
            let mut all_dense = true;
            for p in &block.parameters {
                if let Some(slot) = ScalarSlots::dense_index(p.id) {
                    sp.push((slot, p.scalar_type));
                } else {
                    all_dense = false;
                }
            }
            block_scalar_params.push(sp.into_boxed_slice());
            block_scalar_params_dense.push(all_dense);
            let has_structural_ops = block
                .operations
                .iter()
                .any(|op| op.result.structural().is_some());
            if has_structural_ops || !block.structural_parameters.is_empty() {
                structural_blocks.push((block_idx, block.id));
            }
            if !has_structural_ops {
                all_have_structural_ops = false;
            }
            block_has_structural_ops.push(has_structural_ops);
        }

        let block_retires_structural = if structural_blocks.is_empty() || all_have_structural_ops {
            block_has_structural_ops
        } else {
            let dominators = terminal_semantics::control_graph::dominators(machine);
            let mut retires_vec = block_has_structural_ops;
            for (block_idx, block) in machine.blocks.iter().enumerate() {
                if !retires_vec[block_idx]
                    && structural_blocks.iter().any(|&(other_idx, other_id)| {
                        other_idx != block_idx && !dominators.dominates(other_id, block.id)
                    })
                {
                    retires_vec[block_idx] = true;
                }
            }
            retires_vec
        };

        let find_block_idx = |id: BlockId| -> Option<usize> {
            let pos = usize::try_from(id.get().checked_sub(1)?).ok()?;
            if machine.blocks.get(pos).is_some_and(|b| b.id == id) {
                return Some(pos);
            }
            machine.blocks.iter().position(|b| b.id == id)
        };

        let mut compiled_blocks = Vec::with_capacity(machine.blocks.len());
        for block in &machine.blocks {
            let ops = block
                .operations
                .iter()
                .map(|op| {
                    compile_op(
                        op,
                        machine,
                        module,
                        &types,
                        package_sites,
                        &self.pure_scalar_flags,
                        &lookup_machine,
                    )
                })
                .collect();

            let terminator = compile_terminator(
                &block.terminator,
                machine,
                &types,
                &find_block_idx,
                &block_scalar_params,
                &block_scalar_params_dense,
                &block_retires_structural,
            );

            compiled_blocks.push(CompiledBlock { ops, terminator });
        }

        let scalar_params = machine
            .parameters
            .iter()
            .filter_map(|p| Some((ScalarSlots::dense_index(p.id)?, p.scalar_type)))
            .collect::<Vec<_>>()
            .into_boxed_slice();

        CompiledMachine {
            id: machine.id,
            entry_block_id: machine.entry,
            blocks: compiled_blocks,
            scalar_params,
        }
    }

    #[inline]
    pub(crate) fn machine_index(&self, id: MachineId) -> Option<usize> {
        let pos = usize::try_from(id.get().checked_sub(1)?).ok()?;
        if let Some(&idx) = self.dense_machine_map.get(pos)
            && idx != u32::MAX
        {
            return Some(idx as usize);
        }
        self.overflow_machine_map
            .binary_search_by_key(&id, |&(candidate, _)| candidate)
            .ok()
            .map(|position| self.overflow_machine_map[position].1)
    }
}

fn compile_op(
    operation: &Operation,
    machine: &terminal_psi::TerminalMachine,
    module: &terminal_psi::TerminalModule,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    package_sites: Option<&terminal_semantics::packages::CheckedPackageSites>,
    pure_scalar_flags: &[bool],
    lookup_machine: &impl Fn(MachineId) -> Option<usize>,
) -> CompiledOp {
    let dense = ScalarSlots::dense_index;
    match &operation.kind {
        OperationKind::IntegerConstant { value } => {
            if let Some(res) = operation.result.scalar()
                && let Some(dst) = dense(res.id)
                && let Some(scalar_type) = res.scalar_type.as_integer()
            {
                return CompiledOp::IntegerConstant {
                    dst,
                    scalar_type,
                    value: *value,
                };
            }
        }
        OperationKind::BooleanConstant { value } => {
            if let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Boolean
                && let Some(dst) = dense(res.id)
            {
                return CompiledOp::BooleanConstant { dst, value: *value };
            }
        }
        OperationKind::BooleanNot { operand } => {
            if let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Boolean
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::BoolNot { dst, src };
            }
        }
        OperationKind::BooleanEqual { left, right } => {
            if let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Boolean
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::BoolEq { dst, lhs, rhs };
            }
        }
        OperationKind::IntegerEqual { left, right } => {
            if let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Boolean
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::IntCmp {
                    op: FastIntCmpOp::Eq,
                    dst,
                    lhs,
                    rhs,
                };
            }
        }
        OperationKind::IntegerLessThan { left, right } => {
            if let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Boolean
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::IntCmp {
                    op: FastIntCmpOp::Lt,
                    dst,
                    lhs,
                    rhs,
                };
            }
        }
        OperationKind::IntegerLessOrEqual { left, right } => {
            if let Some(res) = operation.result.scalar()
                && res.scalar_type == ScalarType::Boolean
                && let (Some(dst), Some(lhs), Some(rhs)) =
                    (dense(res.id), dense(*left), dense(*right))
            {
                return CompiledOp::IntCmp {
                    op: FastIntCmpOp::Le,
                    dst,
                    lhs,
                    rhs,
                };
            }
        }
        OperationKind::IntegerBitwiseNot { operand } => {
            if let Some(res) = operation.result.scalar()
                && let Some(ty) = res.scalar_type.as_integer()
                && ty.bits().is_some_and(|b| b <= 128)
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::IntBitNot { dst, src, ty };
            }
        }
        OperationKind::IntegerWiden { operand } => {
            if let Some(res) = operation.result.scalar()
                && let Some(dst_ty) = res.scalar_type.as_integer()
                && dst_ty.bits().is_some_and(|b| b <= 128)
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::IntCast {
                    exact: false,
                    dst,
                    src,
                    dst_ty,
                    obligation: None,
                };
            }
        }
        OperationKind::IntegerExactCast {
            operand,
            obligation,
        } => {
            if let Some(res) = operation.result.scalar()
                && let Some(dst_ty) = res.scalar_type.as_integer()
                && dst_ty.bits().is_some_and(|b| b <= 128)
                && let (Some(dst), Some(src)) = (dense(res.id), dense(*operand))
            {
                return CompiledOp::IntCast {
                    exact: true,
                    dst,
                    src,
                    dst_ty,
                    obligation: Some(*obligation),
                };
            }
        }
        OperationKind::ExactIntegerAdd {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactAdd,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerAdd { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::WrappingAdd, *left, *right, None);
        }
        OperationKind::ExactIntegerSubtract {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactSub,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerSubtract { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::WrappingSub, *left, *right, None);
        }
        OperationKind::ExactIntegerMultiply {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactMul,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerMultiply { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::WrappingMul, *left, *right, None);
        }
        OperationKind::ExactIntegerDivide {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactDiv,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::ExactIntegerRemainder {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactRem,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerDivide {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::WrappingDiv,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::WrappingIntegerRemainder {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::WrappingRem,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::SaturatingIntegerDivide {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::SatDiv,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::SaturatingIntegerRemainder {
            left,
            right,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::SatRem,
                *left,
                *right,
                Some(*obligation),
            );
        }
        OperationKind::SaturatingIntegerAdd { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::SatAdd, *left, *right, None);
        }
        OperationKind::SaturatingIntegerSubtract { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::SatSub, *left, *right, None);
        }
        OperationKind::SaturatingIntegerMultiply { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::SatMul, *left, *right, None);
        }
        OperationKind::IntegerBitwiseAnd { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::BitAnd, *left, *right, None);
        }
        OperationKind::IntegerBitwiseOr { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::BitOr, *left, *right, None);
        }
        OperationKind::IntegerBitwiseXor { left, right } => {
            return compile_int_binop(operation, FastIntBinOp::BitXor, *left, *right, None);
        }
        OperationKind::WrappingIntegerShiftLeft { value, count } => {
            return compile_int_binop(operation, FastIntBinOp::WrapShl, *value, *count, None);
        }
        OperationKind::WrappingIntegerShiftRight { value, count } => {
            return compile_int_binop(operation, FastIntBinOp::WrapShr, *value, *count, None);
        }
        OperationKind::ExactIntegerShiftLeft {
            value,
            count,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactShl,
                *value,
                *count,
                Some(*obligation),
            );
        }
        OperationKind::ExactIntegerShiftRight {
            value,
            count,
            obligation,
        } => {
            return compile_int_binop(
                operation,
                FastIntBinOp::ExactShr,
                *value,
                *count,
                Some(*obligation),
            );
        }
        OperationKind::Call {
            callee, arguments, ..
        } => {
            if !machine
                .loan_completions
                .iter()
                .any(|completion| completion.operation == operation.id)
                && let Some(callee_idx) = lookup_machine(*callee)
                && pure_scalar_flags[callee_idx]
                && let Some(arg_slots) = arguments
                    .iter()
                    .map(|a| dense(*a))
                    .collect::<Option<Vec<_>>>()
            {
                let callee_result = &module.machines[callee_idx].result;
                let dst = match (&operation.result, callee_result) {
                    (
                        terminal_psi::OperationResult::Scalar(res),
                        TerminalMachineResult::Scalar(expected),
                    ) if res.scalar_type == expected.scalar_type => {
                        let Some(slot) = dense(res.id) else {
                            return CompiledOp::Generic;
                        };
                        Some((slot, res.id))
                    }
                    (terminal_psi::OperationResult::Unit, TerminalMachineResult::Unit) => None,
                    _ => return CompiledOp::Generic,
                };
                return CompiledOp::PureScalarCall {
                    callee_idx,
                    args: arg_slots.into_boxed_slice(),
                    dst,
                };
            }
        }
        OperationKind::PrimitiveScalarRead { source, path } => {
            if let [StructuralPathSegment::Field(field_identity)] = path.as_slice()
                && let Some(res) = operation.result.scalar()
                // Callable fields can retain a narrower bound descriptor. The
                // general read checks its route against the field contract.
                && !matches!(res.scalar_type, ScalarType::Callable(_))
                && let Some(dst) = dense(res.id)
                && let Some(expected_type) = machine.structural_place_type(*source)
                && let Some(decl) = types.get(&expected_type)
                && let StructuralTypeShape::Record { fields, .. } = &decl.shape
                && let Some(field_decl) = fields.iter().find(|f| f.identity == *field_identity)
                && !matches!(
                    field_decl.field_type,
                    terminal_psi::StructuralFieldType::Atomic(_)
                        | terminal_psi::StructuralFieldType::AtomicBoundedInteger(_)
                )
                && field_decl.field_type.scalar_type() == Some(res.scalar_type)
            {
                return CompiledOp::FastRecordFieldRead {
                    dst,
                    source: *source,
                    expected_type,
                    field: field_decl.id,
                    scalar_type: res.scalar_type,
                };
            }
        }
        OperationKind::StructuralScalarFieldStore {
            destination,
            path,
            field,
            value,
            ..
        } => {
            if path.is_empty()
                && matches!(operation.result, terminal_psi::OperationResult::Unit)
                && let Some(value_slot) = dense(*value)
                && let Some(sites) = package_sites
                && sites.stored_field_type(machine.id, operation.id).is_none()
                && let Some(param) = machine.structural_parameter(*destination)
                && matches!(
                    param.access,
                    StructuralAccess::Owned
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                )
                && terminal_semantics::scalar_field_store_preserves_domain_content(
                    types.values(),
                    module.types.structural_domains.iter(),
                    &module.identities,
                    param.structural_type,
                    &param.qualifications,
                    &param.projected_qualifications,
                    path,
                    *field,
                )
                && terminal_semantics::scalar_field_store_preserves_content(
                    types.values(),
                    module.types.structural_domains.iter(),
                    &module.identities,
                    param.structural_type,
                    *destination,
                    machine.content_entry_claims.iter(),
                    path,
                    *field,
                )
                && let Some(decl) = types.get(&param.structural_type)
                && let StructuralTypeShape::Record { fields, .. } = &decl.shape
                && let Some(member) = fields.iter().find(|f| f.id == *field)
                && !member.relevance.is_erased()
                && let Some(scalar_type) = member.field_type.scalar_type()
                && !matches!(scalar_type, ScalarType::Callable(_))
            {
                return CompiledOp::FastRecordFieldStore {
                    destination: *destination,
                    expected_type: param.structural_type,
                    field: *field,
                    value_slot,
                    scalar_type,
                };
            }
        }
        _ => {}
    }
    CompiledOp::Generic
}

fn compile_int_binop(
    operation: &Operation,
    op: FastIntBinOp,
    left: ValueId,
    right: ValueId,
    obligation: Option<ObligationId>,
) -> CompiledOp {
    if let Some(res) = operation.result.scalar()
        && let Some(ty) = res.scalar_type.as_integer()
        && ty.bits().is_some_and(|b| b <= 128)
        && let (Some(dst), Some(lhs), Some(rhs)) = (
            ScalarSlots::dense_index(res.id),
            ScalarSlots::dense_index(left),
            ScalarSlots::dense_index(right),
        )
    {
        CompiledOp::IntBinOp {
            op,
            dst,
            lhs,
            rhs,
            ty,
            obligation,
        }
    } else {
        CompiledOp::Generic
    }
}

fn compile_fast_edge(
    edge: EdgeId,
    target: BlockId,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    cleanup_actions: &[terminal_psi::TerminalAffineCleanupAction],
    machine: &terminal_psi::TerminalMachine,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[Box<[(usize, ScalarType)]>],
    block_scalar_params_dense: &[bool],
    block_retires_structural: &[bool],
) -> Option<FastEdge> {
    if !cleanup_actions.is_empty() || !machine.block_entry_claims.is_empty() {
        return None;
    }
    let target_block = find_block_idx(target)?;
    if block_retires_structural[target_block] || !block_scalar_params_dense[target_block] {
        return None;
    }
    let target_decl = &machine.blocks[target_block];
    if arguments.len() != target_decl.parameters.len()
        || structural_arguments.len() != target_decl.structural_parameters.len()
    {
        return None;
    }
    let arg_slots = arguments
        .iter()
        .map(|a| ScalarSlots::dense_index(*a))
        .collect::<Option<Vec<_>>>()?;

    let mut self_rebind_places = Vec::with_capacity(structural_arguments.len());
    for (arg, param) in structural_arguments
        .iter()
        .zip(&target_decl.structural_parameters)
    {
        // Only allow self-rebinding an unchanged borrowed structural parameter
        // (`place <- place`, empty path, no qualifications/view descriptors).
        if arg.place != param.place
            || !arg.path.is_empty()
            || arg.access != param.access
            || !matches!(
                param.access,
                StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
            )
            || param.multiplicity != StructuralMultiplicity::Unrestricted
            || !param.qualifications.is_empty()
            || !param.projected_qualifications.is_empty()
        {
            return None;
        }
        let decl = types.get(&param.structural_type)?;
        if matches!(
            decl.shape,
            StructuralTypeShape::ByteSequence(_) | StructuralTypeShape::ElementView { .. }
        ) {
            return None;
        }
        self_rebind_places.push((param.place, param.structural_type));
    }

    Some(FastEdge {
        edge,
        target_id: target,
        arg_slots: arg_slots.into_boxed_slice(),
        param_slots: block_scalar_params[target_block].clone(),
        self_rebind_places: self_rebind_places.into_boxed_slice(),
    })
}

fn compile_terminator(
    terminator: &Terminator,
    machine: &terminal_psi::TerminalMachine,
    types: &crate::embedding::program::ProgramDeclarations<
        '_,
        terminal_psi::StructuralTypeDeclaration,
    >,
    find_block_idx: &impl Fn(BlockId) -> Option<usize>,
    block_scalar_params: &[Box<[(usize, ScalarType)]>],
    block_scalar_params_dense: &[bool],
    block_retires_structural: &[bool],
) -> CompiledTerminator {
    match terminator {
        Terminator::Jump {
            edge,
            target,
            arguments,
            structural_arguments,
            cleanup_actions,
            ..
        } => {
            if let Some(fast) = compile_fast_edge(
                *edge,
                *target,
                arguments,
                structural_arguments,
                cleanup_actions,
                machine,
                types,
                find_block_idx,
                block_scalar_params,
                block_scalar_params_dense,
                block_retires_structural,
            ) {
                return CompiledTerminator::FastJump(fast);
            }
        }
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } => {
            if let Some(cond_slot) = ScalarSlots::dense_index(*condition)
                && let Some(t) = compile_fast_edge(
                    when_true.edge,
                    when_true.target,
                    &when_true.arguments,
                    &when_true.structural_arguments,
                    &when_true.cleanup_actions,
                    machine,
                    types,
                    find_block_idx,
                    block_scalar_params,
                    block_scalar_params_dense,
                    block_retires_structural,
                )
                && let Some(f) = compile_fast_edge(
                    when_false.edge,
                    when_false.target,
                    &when_false.arguments,
                    &when_false.structural_arguments,
                    &when_false.cleanup_actions,
                    machine,
                    types,
                    find_block_idx,
                    block_scalar_params,
                    block_scalar_params_dense,
                    block_retires_structural,
                )
            {
                return CompiledTerminator::FastConditional {
                    cond_slot,
                    when_true: t,
                    when_false: f,
                };
            }
        }
        Terminator::Return {
            value,
            cleanup_actions,
            ..
        } => {
            if cleanup_actions.is_empty()
                && let Some(value_slot) = ScalarSlots::dense_index(*value)
            {
                return CompiledTerminator::FastReturnScalar { value_slot };
            }
        }
        Terminator::ReturnUnit {
            cleanup_actions, ..
        } if cleanup_actions.is_empty() => {
            return CompiledTerminator::FastReturnUnit;
        }
        _ => {}
    }
    CompiledTerminator::Generic
}

impl TerminalExecution<'_> {
    /// Execute a pre-compiled fast-path operation. Returns `Ok(Some(flow))` if
    /// handled by the fast path, or `Ok(None)` to fall back to the general
    /// dispatcher (e.g. for `WideInteger`, `HostAddress`, zeroed overlays, etc.).
    #[inline]
    pub(crate) fn try_execute_compiled_op(
        &mut self,
        compiled_op: &CompiledOp,
        compiled_program: &CompiledProgram,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        match compiled_op {
            CompiledOp::IntegerConstant {
                dst,
                scalar_type,
                value,
            } => {
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *scalar_type,
                        value: *value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BooleanConstant { dst, value } => {
                self.values
                    .set_dense(*dst, TerminalScalarValue::Boolean(*value))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BoolNot { dst, src } => {
                let Some(TerminalScalarValue::Boolean(v)) = self.values.get_dense(*src) else {
                    return Ok(None);
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::Boolean(!*v))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::BoolEq { dst, lhs, rhs } => {
                let (Some(TerminalScalarValue::Boolean(l)), Some(TerminalScalarValue::Boolean(r))) =
                    (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::Boolean(*l == *r))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntCmp { op, dst, lhs, rhs } => {
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: lt,
                        value: lv,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: rt,
                        value: rv,
                    }),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                let (lt, lv, rt, rv) = (*lt, *lv, *rt, *rv);
                let ordering = if lt == rt {
                    match (lv, rv) {
                        (IntegerValue::Unsigned(a), IntegerValue::Unsigned(b)) => a.cmp(&b),
                        (IntegerValue::Signed(a), IntegerValue::Signed(b)) => a.cmp(&b),
                        _ => return Err(malformed()),
                    }
                } else {
                    lt.compare_with(lv, rt, rv).ok_or(malformed())?
                };
                let res = match op {
                    FastIntCmpOp::Eq => ordering.is_eq(),
                    FastIntCmpOp::Lt => ordering.is_lt(),
                    FastIntCmpOp::Le => !ordering.is_gt(),
                };
                self.values
                    .set_dense(*dst, TerminalScalarValue::Boolean(res))?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntBitNot { dst, src, ty } => {
                let Some(TerminalScalarValue::Integer {
                    scalar_type: st,
                    value: sv,
                }) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                if *st != *ty {
                    return Err(malformed());
                }
                let val = ty.bitwise_not(*sv).ok_or(malformed())?;
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *ty,
                        value: val,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntCast {
                exact,
                dst,
                src,
                dst_ty,
                obligation,
            } => {
                let Some(TerminalScalarValue::Integer {
                    scalar_type: st,
                    value: sv,
                }) = self.values.get_dense(*src)
                else {
                    return Ok(None);
                };
                let result = if *exact {
                    st.exact_cast_value_to(*dst_ty, *sv)
                } else {
                    st.widen_value_to(*dst_ty, *sv)
                };
                let value = match result {
                    Some(v) => v,
                    None => {
                        return Err(match obligation {
                            Some(ob) => {
                                TerminalInterpretError::ScalarObligationViolated { obligation: *ob }
                            }
                            None => malformed(),
                        });
                    }
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *dst_ty,
                        value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::IntBinOp {
                op,
                dst,
                lhs,
                rhs,
                ty,
                obligation,
            } => {
                let (
                    Some(TerminalScalarValue::Integer {
                        scalar_type: lt,
                        value: lv,
                    }),
                    Some(TerminalScalarValue::Integer {
                        scalar_type: rt,
                        value: rv,
                    }),
                ) = (self.values.get_dense(*lhs), self.values.get_dense(*rhs))
                else {
                    return Ok(None);
                };
                let (lt, lv, rt, rv) = (*lt, *lv, *rt, *rv);
                let result = match op {
                    FastIntBinOp::ExactAdd => {
                        if !ty.admits_exact_add_operands(lt, rt) {
                            return Err(malformed());
                        }
                        ty.exact_add_values(lt, lv, rt, rv)
                    }
                    FastIntBinOp::ExactSub => {
                        if !ty.admits_exact_subtract_operands(lt, rt) {
                            return Err(malformed());
                        }
                        ty.exact_subtract_values(lt, lv, rt, rv)
                    }
                    FastIntBinOp::WrapShl => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.wrapping_shift_left(lv, rt, rv)
                    }
                    FastIntBinOp::WrapShr => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.wrapping_shift_right(lv, rt, rv)
                    }
                    FastIntBinOp::ExactShl => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.exact_shift_left(lv, rt, rv)
                    }
                    FastIntBinOp::ExactShr => {
                        if lt != *ty {
                            return Err(malformed());
                        }
                        ty.exact_shift_right(lv, rt, rv)
                    }
                    _ => {
                        if lt != *ty || rt != *ty {
                            return Err(malformed());
                        }
                        match op {
                            FastIntBinOp::WrappingAdd => ty.wrapping_add(lv, rv),
                            FastIntBinOp::WrappingSub => ty.wrapping_sub(lv, rv),
                            FastIntBinOp::ExactMul => ty.exact_mul(lv, rv),
                            FastIntBinOp::WrappingMul => ty.wrapping_mul(lv, rv),
                            FastIntBinOp::ExactDiv => ty.exact_div(lv, rv),
                            FastIntBinOp::ExactRem => ty.exact_rem(lv, rv),
                            FastIntBinOp::WrappingDiv => ty.wrapping_div(lv, rv),
                            FastIntBinOp::WrappingRem => ty.wrapping_rem(lv, rv),
                            FastIntBinOp::SatDiv => ty.saturating_div(lv, rv),
                            FastIntBinOp::SatRem => ty.saturating_rem(lv, rv),
                            FastIntBinOp::SatAdd => ty.saturating_add(lv, rv),
                            FastIntBinOp::SatSub => ty.saturating_sub(lv, rv),
                            FastIntBinOp::SatMul => ty.saturating_mul(lv, rv),
                            FastIntBinOp::BitAnd => ty.bitwise_and(lv, rv),
                            FastIntBinOp::BitOr => ty.bitwise_or(lv, rv),
                            FastIntBinOp::BitXor => ty.bitwise_xor(lv, rv),
                            _ => unreachable!(),
                        }
                    }
                };
                let value = match result {
                    Some(v) => v,
                    None => {
                        return Err(match obligation {
                            Some(ob) => {
                                TerminalInterpretError::ScalarObligationViolated { obligation: *ob }
                            }
                            None => malformed(),
                        });
                    }
                };
                self.values.set_dense(
                    *dst,
                    TerminalScalarValue::Integer {
                        scalar_type: *ty,
                        value,
                    },
                )?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::PureScalarCall {
                callee_idx,
                args,
                dst,
            } => {
                if self.account.is_some()
                    || self.call_observations.is_some()
                    || self.entry_results.is_some()
                    || self.scalar_entry_checks.is_some()
                {
                    return Ok(None);
                }
                let callee = compiled_program.machine(&self.program, *callee_idx);
                if args.len() != callee.scalar_params.len() {
                    return Ok(None);
                }
                let result = match dst {
                    Some((_, id)) => SuspendedCallResult::Scalar(*id),
                    None => SuspendedCallResult::Unit,
                };
                if args.len() <= 8 {
                    let mut inline: [Option<TerminalScalarValue>; 8] = Default::default();
                    for (slot_out, (&arg_slot, &(_, expected_ty))) in inline
                        .iter_mut()
                        .zip(args.iter().zip(callee.scalar_params.iter()))
                    {
                        let Some(val) = self.values.get_dense(arg_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty {
                            return Ok(None);
                        }
                        *slot_out = Some(val.clone());
                    }
                    let caller = self.suspend_with(result, Vec::new())?;
                    caller.next_operation += 1;
                    for ((param_slot, _), val) in callee
                        .scalar_params
                        .iter()
                        .zip(inline.into_iter().flatten())
                    {
                        self.values.set_dense(*param_slot, val)?;
                    }
                } else {
                    let mut arg_vals = Vec::with_capacity(args.len());
                    for (&arg_slot, &(_, expected_ty)) in
                        args.iter().zip(callee.scalar_params.iter())
                    {
                        let Some(val) = self.values.get_dense(arg_slot) else {
                            return Ok(None);
                        };
                        if val.scalar_type() != expected_ty {
                            return Ok(None);
                        }
                        arg_vals.push(val.clone());
                    }
                    let caller = self.suspend_with(result, Vec::new())?;
                    caller.next_operation += 1;
                    for ((param_slot, _), val) in callee.scalar_params.iter().zip(arg_vals) {
                        self.values.set_dense(*param_slot, val)?;
                    }
                }
                self.current_machine = callee.id;
                self.current = callee.entry_block_id;
                self.next_operation = 0;
                Ok(Some(OperationFlow::Redispatch))
            }
            CompiledOp::FastRecordFieldRead {
                dst,
                source,
                expected_type,
                field,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                {
                    return Ok(None);
                }
                let Some(sv) = self.structural_values.get(source) else {
                    return Ok(None);
                };
                if sv.structural_type != *expected_type {
                    return Ok(None);
                }
                let key =
                    StructuralScalarRuntimeField::member(StructuralRuntimePlace::from(sv), *field);
                let Some(cell) = self.structural_scalar_fields.get(&key) else {
                    return Ok(None);
                };
                let value = cell.read()?;
                if value.scalar_type() != *scalar_type {
                    return Err(malformed());
                }
                self.values.set_dense(*dst, value)?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::FastRecordFieldStore {
                destination,
                expected_type,
                field,
                value_slot,
                scalar_type,
            } => {
                if !self.aggregate_argument_backings.is_empty()
                    || !self.reference_referents.is_empty()
                    || !self.package_owner_storage.is_empty()
                    || !self.component_lent_host_atoms.is_empty()
                    || !self.structural_host_atoms.is_empty()
                    || !self.provider_storage.completed_profiles.is_empty()
                    || !self.array_initialization.rows.is_empty()
                {
                    return Ok(None);
                }
                let Some(parent) = self.structural_values.get(destination) else {
                    return Ok(None);
                };
                if parent.structural_type != *expected_type {
                    return Ok(None);
                }
                let Some(val) = self.values.get_dense(*value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
                    return Err(malformed());
                }
                let key = StructuralScalarRuntimeField::member(
                    StructuralRuntimePlace::from(parent),
                    *field,
                );
                let val = val.clone();
                self.structural_scalar_fields.insert(key, val)?;
                Ok(Some(OperationFlow::Advance))
            }
            CompiledOp::Generic => Ok(None),
        }
    }

    /// Execute a fast-path successor edge (no structural transfers, cleanups,
    /// or re-entered structural retirements; allows unchanged self-rebinding
    /// borrowed structural parameters).
    #[inline]
    pub(crate) fn try_execute_fast_edge(
        &mut self,
        edge: &FastEdge,
        terminator: &Terminator,
        meter: &mut dyn terminal_work::ExecutionMeter,
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.account.is_some()
            || !self.live_affine_frontier.is_empty()
            || !self.live_claims.is_empty()
        {
            return Ok(None);
        }
        // Verify any self-rebinding borrowed structural parameters are live
        // with matching type and no extra qualifications.
        for &(place, expected_ty) in edge.self_rebind_places.iter() {
            let Some(sv) = self.structural_values.get(&place) else {
                return Ok(None);
            };
            if sv.structural_type != expected_ty
                || !sv.qualifications.is_empty()
                || !sv.projected_qualifications.is_empty()
                || self.aggregate_argument_backings.contains_key(&place)
                || self.scalar_array_values.retains_retired(&place)
            {
                return Ok(None);
            }
        }
        // Read outgoing scalar arguments before overwriting parameters
        // (simultaneous binding). Avoid heap allocation for <= 8 arguments.
        if edge.arg_slots.is_empty() {
            if let Err(error) = meter.charge_edge(edge.edge, terminator) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
        } else if edge.arg_slots.len() <= 8 {
            let mut inline: [Option<TerminalScalarValue>; 8] = Default::default();
            for (slot_out, (&arg_slot, &(_, expected_ty))) in inline
                .iter_mut()
                .zip(edge.arg_slots.iter().zip(edge.param_slots.iter()))
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                *slot_out = Some(val.clone());
            }
            if let Err(error) = meter.charge_edge(edge.edge, terminator) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            for ((param_slot, _), val) in edge.param_slots.iter().zip(inline.into_iter().flatten())
            {
                self.values.set_dense(*param_slot, val)?;
            }
        } else {
            let mut staged = Vec::with_capacity(edge.arg_slots.len());
            for (&arg_slot, &(_, expected_ty)) in edge.arg_slots.iter().zip(edge.param_slots.iter())
            {
                let Some(val) = self.values.get_dense(arg_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty {
                    return Ok(None);
                }
                staged.push(val.clone());
            }
            if let Err(error) = meter.charge_edge(edge.edge, terminator) {
                return crate::boundary::results::meter_status(error)
                    .map(crate::engine::execution::TerminatorFlow::Yield)
                    .map(Some);
            }
            for ((param_slot, _), val) in edge.param_slots.iter().zip(staged) {
                self.values.set_dense(*param_slot, val)?;
            }
        }
        self.current = edge.target_id;
        self.next_operation = 0;
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }

    /// Execute a fast-path scalar/unit return back to an ordinary caller frame.
    #[inline]
    pub(crate) fn try_execute_fast_return(
        &mut self,
        value_slot: Option<usize>,
        terminator: &Terminator,
        meter: &mut dyn terminal_work::ExecutionMeter,
    ) -> Result<Option<crate::engine::execution::TerminatorFlow>, TerminalInterpretError> {
        if self.account.is_some()
            || self.entry_results.is_some()
            || self.scalar_entry_checks.is_some()
            || !self.live_affine_frontier.is_empty()
            || !self.live_claims.is_empty()
            || !self.structural_values.is_empty()
            || !self.linear_homes.is_empty()
            || self.call_stack.is_empty()
            || self.returning_owned_activation()
            || self.activation_storage.has_ledgers()
        {
            return Ok(None);
        }
        // Peek caller to ensure it's a plain Scalar/Unit return with no loan completions.
        let Some(caller_ref) = self.call_stack.last() else {
            return Ok(None);
        };
        if !caller_ref.loan_completions.is_empty() {
            return Ok(None);
        }
        let caller_dst = match (&caller_ref.result, value_slot) {
            (SuspendedCallResult::Scalar(id), Some(_)) => Some(*id),
            (SuspendedCallResult::Unit, None) => None,
            _ => return Ok(None),
        };
        let returned_val = match value_slot {
            Some(slot) => {
                let Some(val) = self.values.get_dense(slot) else {
                    return Ok(None);
                };
                Some(val.clone())
            }
            None => None,
        };
        if let Err(error) = meter.charge_terminator(terminator) {
            return crate::boundary::results::meter_status(error)
                .map(crate::engine::execution::TerminatorFlow::Yield)
                .map(Some);
        }
        let caller = self.call_stack.pop().expect("checked non-empty");
        let _expected = self.restore_return_caller(caller);
        if !self.retired_descriptor_homes.is_empty() || self.scalar_array_values.has_retired() {
            self.retired_storage_dirty = true;
        }
        if let (Some(dst_id), Some(val)) = (caller_dst, returned_val) {
            self.values.insert(dst_id, val)?;
        }
        Ok(Some(crate::engine::execution::TerminatorFlow::Continue))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::effects::{
        TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    };
    use crate::boundary::results::{TerminalExecutionResult, TerminalExecutionStatus};
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{IntegerSign, OperationId};
    use std::sync::Arc;
    use terminal_psi::{Block, OperationResult, TerminalMachine, ValueDeclaration};
    use terminal_work::WorkMeter;

    struct RejectingHandler;
    impl TerminalEffectHandler for RejectingHandler {
        fn handle_effect(&mut self, _: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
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
            other => panic!("expected Complete, got {other:?}"),
        }
    }

    #[test]
    fn pure_scalar_call_returning_via_slow_return_advances_caller_once() {
        let mut module = (**empty_program().catalogs).clone();
        let callee_id = MachineId::new(2).unwrap();
        let mut callee = module.machines[0].clone();
        callee.id = callee_id;
        let arg = val_decl(1);
        let one = val_decl(2);
        // ValueId above DENSE_LIMIT keeps `callee` pure-scalar while forcing
        // its `Return` terminator onto the slow `settle_return` path.
        let sum = val_decl(100_000);
        callee.contract.parameters = vec![arg];
        callee.contract.result = TerminalMachineResult::Scalar(sum);
        callee.blocks = vec![Block {
            id: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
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
                        left: arg.id,
                        right: one.id,
                    },
                ),
            ],
            terminator: Terminator::Return {
                edge: EdgeId::new(1).unwrap(),
                value: sum.id,
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];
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
                    arguments: vec![five.id],
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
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
        ];
        caller.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(2).unwrap(),
            value: total.id,
            cleanup_actions: Vec::new(),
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
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: Vec::new(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];
        module.machines.push(callee);

        let answer = val_decl(1);
        let caller = &mut module.machines[0];
        caller.contract.result = TerminalMachineResult::Scalar(answer);
        // `CallUnit` takes the generic call path (`caller.next_operation += 1`)
        // while the pure-unit callee returns via `try_execute_fast_return`.
        caller.blocks[0].operations = vec![
            Operation::unsuspended(
                OperationId::new(1).unwrap(),
                OperationResult::Unit,
                OperationKind::CallUnit {
                    callee: callee_id,
                    arguments: Vec::new(),
                    erased_arguments: Vec::new(),
                    erased_proof_arguments: Vec::new(),
                    structural_arguments: Vec::new(),
                    claim_transfers: Vec::new(),
                    requirement_obligations: Vec::new(),
                    crash_continuations: Vec::new(),
                },
            ),
            Operation::unsuspended(
                OperationId::new(2).unwrap(),
                OperationResult::Scalar(answer),
                OperationKind::IntegerConstant {
                    value: IntegerValue::Unsigned(42),
                },
            ),
        ];
        caller.blocks[0].terminator = Terminator::Return {
            edge: EdgeId::new(2).unwrap(),
            value: answer.id,
            cleanup_actions: Vec::new(),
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
            parameters: Vec::new(),
            erased_scalar_formals: Vec::new(),
            erased_proof_formals: Vec::new(),
            structural_parameters: Vec::new(),
            operations: Vec::new(),
            terminator: Terminator::ReturnUnit {
                edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
            assembly_exit: None,
        }];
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

        let visited = compiled.machine(&program, 1);
        assert_eq!(visited.id, overflow_id);
        assert!(compiled.machines[0].get().is_none());
        assert!(compiled.machines[1].get().is_some());
    }
}
