// Runs selected target-neutral Psi optimization passes over each machine of the
// already-checked root closure before Pass 2 re-verifies the rewritten IR from
// scratch. Passes execute in the caller's selection order (`ControlFlowCleanup`,
// `SparseConditionalConstantPropagation`, `CopyPropagation`, `GlobalValueNumbering`,
// `DeadPureScalarElimination`, `ProofCheckElision`, `LoopInvariantScalarMotion`,
// `StateSpecialization`, and `RepresentationSpecialization`). Every pass keeps
// dense `BlockId` / `OperationId` / `ValueId` tables intact and skips values
// pinned by `protected_values` (proof tables, contracts, coercions, rankings) or
// `hoist_protections`, so existing proof rows and source spans remain valid when
// Pass 2 re-checks the closure.
//
// Scope boundary: we only rewrite pure, check-free scalar operations and safe
// control-flow simplifications inside the executable root closure. We do not
// delete blocks, compact IDs, reorder structural storage writes, or touch
// generic forms, witnesses, or mathematical laws (which Pass 2 reuses verbatim
// from Pass 1).
//
// Why replace dead or folded scalar operations with constant `OperationKind`s in
// place instead of removing them from `block.operations`? Deleting operations
// would shift `OperationId` and `ValueId` indices and invalidate `tables.obligations`,
// `tables.knowledge`, and source-span maps that Pass 2 still needs; rewriting
// `operation.kind` in place preserves every ID and lets native lowering drop
// unused constants trivially.

mod specialization;
use ::optimization::{PsiOptimization, PsiOptimizationSelections};
use arena::{IdSet, IdTable};
use diagnostics::{CheckingRefusalKind, Diagnostic};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, OperationId, QualifiedScalarType,
    ScalarBitOperation, ScalarQualificationSetId, ScalarType, ValueId,
};
use std::cmp::Reverse;
use std::collections::VecDeque;
use terminal_check_tables::edges::{Actual, Callee};
use terminal_check_tables::obligations::ObligationKind;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::values::{Justification, ValueOrigin};
use terminal_check_tables::{MachineTables, ProgramPoint};
use terminal_psi::{Block, OperationKind, SuccessorEdge, TerminalMachine, Terminator};

/// Per-machine mutation summary produced by `apply_closure` so Pass 2 can
/// mechanically verify which machines remain untouched by optimization.
pub(super) struct OptimizationChangeReport {
    /// Indexed by dense `machine_id.get() - 1`; true when any pass or suspension
    /// frontier refresh mutated the machine or its obligations table.
    pub(super) changed_machines: Vec<bool>,
    /// Indexed by dense `machine_id.get() - 1`; true when any control-flow edge,
    /// non-pure-scalar operation, block/parameter shape, or suspension plan changed.
    pub(super) changed_cfg_or_non_scalar: Vec<bool>,
    /// Indexed by dense `machine_id.get() - 1`; true when CFG/non-scalar shape
    /// or obligations changed so `MachineStructure` must be rebuilt.
    pub(super) changed_structure: Vec<bool>,
    /// Indexed by dense `machine_id.get() - 1`; true when a scalar-only changed
    /// machine contains any `RuntimeIndex` segment so `plain_affine` index relations
    /// must be recomputed.
    pub(super) has_runtime_index: Vec<bool>,
}

fn obligations_equal(
    left: &terminal_check_tables::CheckingRows<
        semantic_vocabulary::ObligationId,
        terminal_check_tables::obligations::ObligationRow,
    >,
    right: &terminal_check_tables::CheckingRows<
        semantic_vocabulary::ObligationId,
        terminal_check_tables::obligations::ObligationRow,
    >,
) -> bool {
    left.len() == right.len() && left.iter().eq(right.iter())
}

fn is_pure_scalar_operation(kind: &OperationKind) -> bool {
    if pure_expr_key(kind, GvnOperand::Value).is_some() {
        return true;
    }
    matches!(
        kind,
        OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::TrappingInteger { .. }
    )
}

fn same_successor_edge_structure(before: &SuccessorEdge, after: &SuccessorEdge) -> bool {
    before.edge == after.edge
        && before.target == after.target
        && before.structural_arguments == after.structural_arguments
        && before.cleanup_actions == after.cleanup_actions
}

fn same_terminator_structure(before: &Terminator, after: &Terminator) -> bool {
    match before {
        Terminator::Jump {
            edge: before_edge,
            target: before_target,
            structural_arguments: before_struct,
            cleanup_actions: before_cleanup,
            ..
        } => matches!(
            after,
            Terminator::Jump {
                edge: after_edge,
                target: after_target,
                structural_arguments: after_struct,
                cleanup_actions: after_cleanup,
                ..
            } if before_edge == after_edge
                && before_target == after_target
                && before_struct == after_struct
                && before_cleanup == after_cleanup
        ),
        Terminator::Conditional {
            when_true: before_true,
            when_false: before_false,
            ..
        } => matches!(
            after,
            Terminator::Conditional {
                when_true: after_true,
                when_false: after_false,
                ..
            } if (same_successor_edge_structure(before_true, after_true)
                && same_successor_edge_structure(before_false, after_false))
                || (same_successor_edge_structure(before_true, after_false)
                    && same_successor_edge_structure(before_false, after_true))
        ),
        Terminator::Return {
            edge: before_edge,
            cleanup_actions: before_cleanup,
            ..
        } => matches!(
            after,
            Terminator::Return {
                edge: after_edge,
                cleanup_actions: after_cleanup,
                ..
            } if before_edge == after_edge && before_cleanup == after_cleanup
        ),
        Terminator::EliminateEmpty { .. }
        | Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::ReturnUnit { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => false,
    }
}

fn path_has_runtime_index(path: &[terminal_psi::StructuralPathSegment]) -> bool {
    path.iter().any(|segment| {
        matches!(
            segment,
            terminal_psi::StructuralPathSegment::RuntimeIndex { .. }
        )
    })
}

fn machine_has_runtime_index(machine: &mut TerminalMachine, tables: &MachineTables) -> bool {
    if tables.places.iter().any(|(_, row)| {
        matches!(
            row.origin,
            terminal_check_tables::bindings::PlaceOrigin::Projection {
                segment: terminal_check_tables::bindings::Segment::RuntimeIndex { .. },
                ..
            }
        )
    }) {
        return true;
    }
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            for path in operation.kind.structural_projection_paths_mut() {
                if path_has_runtime_index(path) {
                    return true;
                }
            }
        }
        let terminator_has = match &block.terminator {
            Terminator::Jump {
                structural_arguments,
                ..
            } => structural_arguments
                .iter()
                .any(|argument| path_has_runtime_index(&argument.path)),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => when_true
                .structural_arguments
                .iter()
                .chain(&when_false.structural_arguments)
                .any(|argument| path_has_runtime_index(&argument.path)),
            Terminator::StructuralCase { path, .. } => path_has_runtime_index(path),
            Terminator::ReturnStructural {
                returned_claims, ..
            } => returned_claims
                .iter()
                .any(|claim| path_has_runtime_index(&claim.path)),
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::PrivilegeExit { .. } => false,
        };
        if terminator_has {
            return true;
        }
    }
    false
}

fn same_cfg_and_non_scalar(before: &TerminalMachine, after: &TerminalMachine) -> bool {
    if before.blocks.len() != after.blocks.len()
        || before.ranked_scc != after.ranked_scc
        || before.parameters != after.parameters
        || before.structural_parameters != after.structural_parameters
        || before.entry != after.entry
    {
        return false;
    }
    for (before_block, after_block) in before.blocks.iter().zip(&after.blocks) {
        if before_block.id != after_block.id
            || before_block.parameters != after_block.parameters
            || before_block.structural_parameters != after_block.structural_parameters
            || before_block.operations.len() != after_block.operations.len()
        {
            return false;
        }
        for (before_op, after_op) in before_block.operations.iter().zip(&after_block.operations) {
            if before_op == after_op {
                continue;
            }
            if before_op.id != after_op.id
                || before_op.result != after_op.result
                || before_op.suspension_crossing != after_op.suspension_crossing
                || !is_pure_scalar_operation(&before_op.kind)
                || !is_pure_scalar_operation(&after_op.kind)
            {
                return false;
            }
        }
        if before_block.terminator != after_block.terminator
            && !same_terminator_structure(&before_block.terminator, &after_block.terminator)
        {
            return false;
        }
    }
    true
}

pub(super) fn apply_closure(
    mut closure: Elaboration,
    selections: &PsiOptimizationSelections,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Result<(Elaboration, OptimizationChangeReport), Vec<Diagnostic>> {
    let machine_count = closure.module.machines.len();
    let scalar_qualifications = &closure.module.types.scalar_qualifications;
    let passes = selections.as_slice();
    let workers = worker_budget::current_workers();
    let dense_ids = closure.module.machines.len() == closure.tables.machines.len()
        && closure
            .module
            .machines
            .iter()
            .enumerate()
            .zip(closure.tables.machines.keys())
            .all(|((slot, machine), table_id)| {
                machine.id == table_id && usize::try_from(machine.id.get() - 1) == Ok(slot)
            });
    let aligned_dense = workers > 1 && machine_count >= 16 && dense_ids;
    let mut changed_machines = vec![true; machine_count];
    let mut changed_cfg_or_non_scalar = vec![true; machine_count];
    let mut changed_structure = vec![true; machine_count];
    let mut has_runtime_index = vec![true; machine_count];

    if aligned_dense {
        use worker_budget::prelude::*;
        let _phase = monitor.phase("apply_passes");
        let mut paired: Vec<(
            &mut TerminalMachine,
            &mut MachineTables,
            &mut bool,
            &mut bool,
            &mut bool,
            &mut bool,
        )> = closure
            .module
            .machines
            .iter_mut()
            .zip(closure.tables.machines.iter_mut().map(|(_, tables)| tables))
            .zip(changed_machines.iter_mut())
            .zip(changed_cfg_or_non_scalar.iter_mut())
            .zip(changed_structure.iter_mut())
            .zip(has_runtime_index.iter_mut())
            .map(
                |(((((machine, tables), changed), cfg_changed), struct_changed), runtime_idx)| {
                    (
                        machine,
                        tables,
                        changed,
                        cfg_changed,
                        struct_changed,
                        runtime_idx,
                    )
                },
            )
            .collect();
        paired.par_iter_mut().for_each(
            |(machine, tables, changed, cfg_changed, struct_changed, runtime_idx)| {
                let before_machine = (*machine).clone();
                let before_obligations = tables.obligations.clone();
                for &pass in passes {
                    apply_pass_to_machine(pass, machine, tables, scalar_qualifications);
                }
                let obligations_same = obligations_equal(&tables.obligations, &before_obligations);
                let is_changed = **machine != before_machine || !obligations_same;
                let same_cfg = !is_changed || same_cfg_and_non_scalar(&before_machine, machine);
                **changed = is_changed;
                **cfg_changed = !same_cfg;
                **struct_changed = !same_cfg || !obligations_same;
                **runtime_idx = if is_changed && same_cfg {
                    machine_has_runtime_index(machine, tables)
                } else {
                    false
                };
            },
        );
    } else if dense_ids {
        let before_machines: Vec<TerminalMachine> = closure.module.machines.clone();
        let before_obligations: Vec<_> = closure
            .tables
            .machines
            .iter()
            .map(|(_, tables)| tables.obligations.clone())
            .collect();
        for &pass in passes {
            let _phase = monitor.phase(pass.name());
            for machine in &mut closure.module.machines {
                let tables = closure.tables.machines.get_mut(machine.id).ok_or_else(|| {
                    vec![
                        Diagnostic::error("compiler defect: checked machine lost its value table")
                            .with_refusal_kind(CheckingRefusalKind::CheckerDefect),
                    ]
                })?;
                apply_pass_to_machine(pass, machine, tables, scalar_qualifications);
            }
        }
        for (slot, machine) in closure.module.machines.iter_mut().enumerate() {
            let tables = closure
                .tables
                .machines
                .get(machine.id)
                .expect("dense table id checked above");
            let obligations_same =
                obligations_equal(&tables.obligations, &before_obligations[slot]);
            let is_changed = *machine != before_machines[slot] || !obligations_same;
            let same_cfg = !is_changed || same_cfg_and_non_scalar(&before_machines[slot], machine);
            changed_machines[slot] = is_changed;
            changed_cfg_or_non_scalar[slot] = !same_cfg;
            changed_structure[slot] = !same_cfg || !obligations_same;
            has_runtime_index[slot] = if is_changed && same_cfg {
                machine_has_runtime_index(machine, tables)
            } else {
                false
            };
        }
    } else {
        for &pass in passes {
            let _phase = monitor.phase(pass.name());
            for machine in &mut closure.module.machines {
                let tables = closure.tables.machines.get_mut(machine.id).ok_or_else(|| {
                    vec![
                        Diagnostic::error("compiler defect: checked machine lost its value table")
                            .with_refusal_kind(CheckingRefusalKind::CheckerDefect),
                    ]
                })?;
                apply_pass_to_machine(pass, machine, tables, scalar_qualifications);
            }
        }
    }
    let _phase = monitor.phase("refresh_suspension_frontiers");
    let before_suspension_plans = closure.module.execution.suspension_call_plans.clone();
    refresh_suspension_frontiers(&mut closure.module)?;
    if closure.module.execution.suspension_call_plans != before_suspension_plans {
        // Conservatively mark every machine with a suspension crossing as changed
        // whenever any refreshed frontier plan changed.
        for (slot, machine) in closure.module.machines.iter().enumerate() {
            if machine
                .operations()
                .any(|operation| operation.suspension_crossing.is_some())
            {
                if let Some(flag) = changed_machines.get_mut(slot) {
                    *flag = true;
                }
                if let Some(flag) = changed_cfg_or_non_scalar.get_mut(slot) {
                    *flag = true;
                }
                if let Some(flag) = changed_structure.get_mut(slot) {
                    *flag = true;
                }
            }
        }
    }
    Ok((
        closure,
        OptimizationChangeReport {
            changed_machines,
            changed_cfg_or_non_scalar,
            changed_structure,
            has_runtime_index,
        },
    ))
}

fn apply_pass_to_machine(
    pass: PsiOptimization,
    machine: &mut TerminalMachine,
    tables: &mut MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    match pass {
        PsiOptimization::ControlFlowCleanup => {
            cleanup_control_flow(machine, tables);
        }
        PsiOptimization::SparseConditionalConstantPropagation => {
            propagate_constants(machine, tables, scalar_qualifications);
        }
        PsiOptimization::CopyPropagation => {
            propagate_copies(machine, tables, scalar_qualifications);
        }
        PsiOptimization::GlobalValueNumbering => {
            number_global_values(machine, tables, scalar_qualifications);
        }
        PsiOptimization::DeadPureScalarElimination => {
            eliminate_dead_pure_scalars(machine, tables, scalar_qualifications);
        }
        PsiOptimization::ProofCheckElision => {
            elide_proof_checks(machine, tables, scalar_qualifications);
        }
        PsiOptimization::LoopInvariantScalarMotion => {
            hoist_loop_invariant_scalars(machine, tables, scalar_qualifications);
        }
        PsiOptimization::StateSpecialization => {
            specialization::apply(
                machine,
                tables,
                scalar_qualifications,
                specialization::Mode::State,
            );
        }
        PsiOptimization::RepresentationSpecialization => {
            specialization::apply(
                machine,
                tables,
                scalar_qualifications,
                specialization::Mode::Representation,
            );
        }
    }
}

/// Rewriting uses changes the values live across an existing suspension.
/// Keep each crossing and its operation identity for the independent recheck.
fn refresh_suspension_frontiers(
    module: &mut terminal_psi::TerminalModule,
) -> Result<(), Vec<Diagnostic>> {
    use terminal_semantics::suspension_frontier::{MachineFrontiers, call_site};

    if module.execution.suspension_call_plans.is_empty() {
        return Ok(());
    }
    let mut plans = Vec::with_capacity(module.execution.suspension_call_plans.len());
    for machine in &module.machines {
        let mut frontiers = None;
        for operation in machine.operations() {
            if let Some(crossing) = operation.suspension_crossing {
                let plan = frontiers
                    .get_or_insert_with(|| MachineFrontiers::new(module, machine))
                    .call_plan(operation.id, crossing)
                    .map_err(super::optimization_publication_failure)?;
                plans.push(plan);
            }
        }
    }
    if plans.len() != module.execution.suspension_call_plans.len() {
        return Err(super::optimization_publication_failure(
            "rewrite changed suspension crossing count",
        ));
    }
    plans.sort_by_key(|plan| (plan.operation, plan.crossing));
    module.execution.suspension_call_sites =
        plans.iter().map(|plan| call_site(module, plan)).collect();
    module.execution.suspension_call_plans = plans;

    // Caller storage and its fingerprint depend on every reachable frontier.
    // Keep the checked selection and leave runtime-owned reports intact.
    let mut demands = std::mem::take(&mut module.execution.task_activation_demands);
    for demand in &mut demands {
        if let terminal_psi::TerminalActivationOrigin::Caller(selection) = &demand.origin {
            *demand =
                terminal_semantics::calls::owned_activation::caller_demand(module, *selection)
                    .map_err(super::optimization_publication_failure)?;
        }
    }
    demands.sort_by_key(|demand| {
        (
            demand.report_fingerprint,
            demand.machine_callable_identity,
            demand.entry,
        )
    });
    module.execution.task_activation_demands = demands;
    Ok(())
}

#[derive(Clone, Copy, Default, PartialEq, Eq)]
enum Fact {
    /// Not yet supplied by any reachable predecessor or definition.
    #[default]
    Unseen,
    Boolean(bool),
    Integer(IntegerValue),
    Varying,
}

impl Fact {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unseen, value) | (value, Self::Unseen) => value,
            (left, right) if left == right => left,
            _ => Self::Varying,
        }
    }
}

/// Constant lattice state and dependent blocks for one SSA value. Re-queues
/// readers whenever a new reachable predecessor weakens the fact.
#[derive(Default)]
struct ValueState {
    fact: Fact, // Current lattice state (`Unseen` -> constant -> `Varying`); monotone under `join`.
    readers: IdSet<BlockId>, // Blocks that read this value; re-queued whenever `fact` weakens.
}

#[derive(Default)]
struct Worklist {
    queue: VecDeque<BlockId>, // FIFO propagation order.
    queued: IdSet<BlockId>,   // Membership mirror of `queue` so each block is queued at most once.
}

impl Worklist {
    fn push(&mut self, block: BlockId) {
        if self.queued.insert(block) {
            self.queue.push_back(block);
        }
    }

    fn pop(&mut self) -> Option<BlockId> {
        let block = self.queue.pop_front()?;
        self.queued.remove(block);
        Some(block)
    }
}

fn eval_integer_bit_op(
    scalar_type: IntegerType,
    operation: ScalarBitOperation,
    operand: IntegerValue,
) -> Option<IntegerValue> {
    if !scalar_type.is_computational()
        || scalar_type.sign() != IntegerSign::Unsigned
        || !scalar_type.admits(operand)
    {
        return None;
    }
    let IntegerValue::Unsigned(raw) = operand else {
        return None;
    };
    let bits = u64::try_from(raw).ok()?;
    let result = match (scalar_type.bits(), operation) {
        (Some(64), ScalarBitOperation::TrailingZeros) => u64::from(bits.trailing_zeros()),
        (Some(32), ScalarBitOperation::TrailingZeros) => u64::from((bits as u32).trailing_zeros()),
        (Some(64), ScalarBitOperation::LeadingZeros) => u64::from(bits.leading_zeros()),
        (Some(32), ScalarBitOperation::LeadingZeros) => u64::from((bits as u32).leading_zeros()),
        (Some(64), ScalarBitOperation::SwapBytes) => bits.swap_bytes(),
        (Some(32), ScalarBitOperation::SwapBytes) => u64::from((bits as u32).swap_bytes()),
        (Some(64), ScalarBitOperation::CountOnes) => u64::from(bits.count_ones()),
        (Some(32), ScalarBitOperation::CountOnes) => u64::from((bits as u32).count_ones()),
        _ => return None,
    };
    Some(IntegerValue::Unsigned(u128::from(result)))
}

struct Propagation<'a> {
    blocks: &'a [Block],
    reached: IdSet<BlockId>,
    pending: Worklist,
    values: IdTable<ValueId, ValueState>,
    integer_types: IdTable<ValueId, Option<IntegerType>>,
}

impl<'a> Propagation<'a> {
    fn block(&self, id: BlockId) -> &'a Block {
        // The first check verified dense 1-based block IDs.
        &self.blocks[usize::try_from(id.get() - 1).expect("checked block ordinal")]
    }

    fn read(&mut self, block: BlockId, value: ValueId) -> Fact {
        let state = self.values.get_mut(value).expect("checked scalar use");
        // Deduplicate reader blocks across repeated loop visits in O(1).
        state.readers.insert(block);
        state.fact
    }

    fn integer_type(&self, value: ValueId) -> Option<IntegerType> {
        self.integer_types.get(value).copied().flatten()
    }

    fn merge(&mut self, value: ValueId, incoming: Fact) {
        let state = self
            .values
            .get_mut(value)
            .expect("checked scalar definition");
        let joined = state.fact.join(incoming);
        if joined != state.fact {
            state.fact = joined;
            for reader in state.readers.iter() {
                self.pending.push(reader);
            }
        }
    }

    fn reach(&mut self, target: BlockId) {
        if self.reached.insert(target) {
            self.pending.push(target);
        }
    }

    fn arrive(&mut self, from: BlockId, target: BlockId, arguments: Option<&[ValueId]>) {
        self.reach(target);
        let destination = self.block(target);
        for (position, formal) in destination.parameters.iter().enumerate() {
            let incoming = arguments
                .and_then(|args| args.get(position))
                .map(|&argument| self.read(from, argument))
                .unwrap_or(Fact::Varying);
            self.merge(formal.id, incoming);
        }
    }

    fn evaluate(
        &mut self,
        block: BlockId,
        result_type: ScalarType,
        operation: &OperationKind,
    ) -> Fact {
        use OperationKind as Op;
        match *operation {
            Op::BooleanConstant { value } => Fact::Boolean(value),
            Op::IntegerConstant { value } => Fact::Integer(value),
            Op::BooleanNot { operand } => match self.read(block, operand) {
                Fact::Boolean(value) => Fact::Boolean(!value),
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(_) | Fact::Varying => Fact::Varying,
            },
            Op::BooleanEqual { left, right }
            | Op::IntegerEqual { left, right }
            | Op::IntegerLessThan { left, right }
            | Op::IntegerLessOrEqual { left, right } => {
                let lhs_fact = self.read(block, left);
                let rhs_fact = self.read(block, right);
                if left == right {
                    if matches!(lhs_fact, Fact::Unseen) {
                        return Fact::Unseen;
                    }
                    return Fact::Boolean(match operation {
                        Op::IntegerLessThan { .. } => false,
                        Op::BooleanEqual { .. }
                        | Op::IntegerEqual { .. }
                        | Op::IntegerLessOrEqual { .. } => true,
                        Op::CpuSupports { .. }
                        | Op::ActivateTaskRegister { .. }
                        | Op::PackedIntegerUnary { .. }
                        | Op::PackedIntegerBinary { .. }
                        | Op::PackedIntegerTernary { .. }
                        | Op::PackedFloatUnary { .. }
                        | Op::PackedFloatBinary { .. }
                        | Op::PackedFloatTernary { .. }
                        | Op::ReadTaskRegister { .. }
                        | Op::ReloadSegmentDescriptors { .. }
                        | Op::ReadSegmentSelector { .. }
                        | Op::ReadScalarApplication { .. }
                        | Op::EstablishNativeCodeLayout { .. }
                        | Op::MachineAddress { .. }
                        | Op::BorrowAt { .. }
                        | Op::UpgradeMutability { .. }
                        | Op::StorageAddress { .. }
                        | Op::StorageAlignment { .. }
                        | Op::FixedArrayLength { .. }
                        | Op::GlobalDescriptorTable { .. }
                        | Op::FxState { .. }
                        | Op::EstablishAccessReference { .. }
                        | Op::EstablishReference { .. }
                        | Op::ReleaseReference { .. }
                        | Op::EstablishScalarArray { .. }
                        | Op::EstablishActivationClaim { .. }
                        | Op::ReleaseActivationClaim { .. }
                        | Op::SplitActivationClaim { .. }
                        | Op::MergeActivationClaim { .. }
                        | Op::EstablishStructuralArray { .. }
                        | Op::EstablishZeroedStructural { .. }
                        | Op::EstablishStructuralLocal { .. }
                        | Op::EstablishPrimitiveLocal { .. }
                        | Op::PrimitiveScalarRead { .. }
                        | Op::StructuralByteSequenceFieldLength { .. }
                        | Op::StructuralByteSequenceFieldByteStore { .. }
                        | Op::WriteOnlyPrimitiveStore { .. }
                        | Op::ByteSequenceStore { .. }
                        | Op::StructuralByteSequenceFieldStore { .. }
                        | Op::StructuralByteViewFieldStore { .. }
                        | Op::StructuralByteSequenceFieldRead { .. }
                        | Op::StructuralScalarFieldStore { .. }
                        | Op::MoveStructuralField { .. }
                        | Op::StoreStructuralField { .. }
                        | Op::EstablishScalarCase { .. }
                        | Op::EstablishStructuralCase { .. }
                        | Op::StructuralCaseMembership { .. }
                        | Op::MoveStructuralValue { .. }
                        | Op::DecomposeStructuralValue { .. }
                        | Op::TransformContent { .. }
                        | Op::StructuralLeafCopy { .. }
                        | Op::StructuralCaseLeafCopy { .. }
                        | Op::EstablishByteSequenceConcatenation { .. }
                        | Op::EstablishByteSequenceLiteral { .. }
                        | Op::ByteSequenceLength { .. }
                        | Op::ByteSequenceRead { .. }
                        | Op::ByteSequenceWrite { .. }
                        | Op::ByteSequenceSubslice { .. }
                        | Op::ByteSequencePredicate { .. }
                        | Op::ByteSequenceEqual { .. }
                        | Op::EstablishElementView { .. }
                        | Op::EstablishMutableElementView { .. }
                        | Op::ElementViewLength { .. }
                        | Op::ElementViewRead { .. }
                        | Op::ElementViewSubslice { .. }
                        | Op::ElementViewFixedArray { .. }
                        | Op::ElementViewWrite { .. }
                        | Op::EstablishTrivialAffineLocal { .. }
                        | Op::EstablishRecord { .. }
                        | Op::SelectMachine { .. }
                        | Op::CallMachine { .. }
                        | Op::Call { .. }
                        | Op::CallUnit { .. }
                        | Op::CallStructuralScalar { .. }
                        | Op::CallStructural { .. }
                        | Op::CallStructuralWithScalarArguments { .. }
                        | Op::BoundaryCall { .. }
                        | Op::PortWrite { .. }
                        | Op::RegisterAccess { .. }
                        | Op::IntegerConstant { .. }
                        | Op::BooleanConstant { .. }
                        | Op::IeeeFloatConstant { .. }
                        | Op::FloatResultPolicy { .. }
                        | Op::IeeeFloatCompare { .. }
                        | Op::ScalarRepresentationView { .. }
                        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                        | Op::BooleanStructuralField { .. }
                        | Op::ScalarStructuralField { .. }
                        | Op::BooleanNot { .. }
                        | Op::IntegerBitwiseNot { .. }
                        | Op::IntegerBitOp { .. }
                        | Op::IntegerWiden { .. }
                        | Op::IntegerExactCast { .. }
                        | Op::IntegerBitwiseAnd { .. }
                        | Op::IntegerBitwiseOr { .. }
                        | Op::IntegerBitwiseXor { .. }
                        | Op::WrappingIntegerShiftLeft { .. }
                        | Op::WrappingIntegerShiftRight { .. }
                        | Op::ExactIntegerShiftLeft { .. }
                        | Op::ExactIntegerShiftRight { .. }
                        | Op::ExactIntegerAdd { .. }
                        | Op::ExactIntegerSubtract { .. }
                        | Op::ExactIntegerMultiply { .. }
                        | Op::ExactIntegerDivide { .. }
                        | Op::ExactIntegerRemainder { .. }
                        | Op::WrappingIntegerDivide { .. }
                        | Op::WrappingIntegerRemainder { .. }
                        | Op::SaturatingIntegerDivide { .. }
                        | Op::SaturatingIntegerRemainder { .. }
                        | Op::WrappingIntegerAdd { .. }
                        | Op::SaturatingIntegerAdd { .. }
                        | Op::WrappingIntegerSubtract { .. }
                        | Op::SaturatingIntegerSubtract { .. }
                        | Op::WrappingIntegerMultiply { .. }
                        | Op::SaturatingIntegerMultiply { .. }
                        | Op::TrappingInteger { .. }
                        | Op::AtomicAccess { .. }
                        | Op::AtomicFence { .. } => unreachable!(),
                    });
                }
                let ordering = match (lhs_fact, rhs_fact) {
                    (Fact::Varying, _) | (_, Fact::Varying) => return Fact::Varying,
                    (Fact::Unseen, _) | (_, Fact::Unseen) => return Fact::Unseen,
                    (Fact::Boolean(left), Fact::Boolean(right)) => left.cmp(&right),
                    (
                        Fact::Integer(IntegerValue::Signed(left)),
                        Fact::Integer(IntegerValue::Signed(right)),
                    ) => left.cmp(&right),
                    (
                        Fact::Integer(IntegerValue::Unsigned(left)),
                        Fact::Integer(IntegerValue::Unsigned(right)),
                    ) => left.cmp(&right),
                    _ => return Fact::Varying,
                };
                Fact::Boolean(match operation {
                    Op::IntegerLessThan { .. } => ordering.is_lt(),
                    Op::IntegerLessOrEqual { .. } => ordering.is_le(),
                    Op::CpuSupports { .. }
                    | Op::ActivateTaskRegister { .. }
                    | Op::PackedIntegerUnary { .. }
                    | Op::PackedIntegerBinary { .. }
                    | Op::PackedIntegerTernary { .. }
                    | Op::PackedFloatUnary { .. }
                    | Op::PackedFloatBinary { .. }
                    | Op::PackedFloatTernary { .. }
                    | Op::ReadTaskRegister { .. }
                    | Op::ReloadSegmentDescriptors { .. }
                    | Op::ReadSegmentSelector { .. }
                    | Op::ReadScalarApplication { .. }
                    | Op::EstablishNativeCodeLayout { .. }
                    | Op::MachineAddress { .. }
                    | Op::BorrowAt { .. }
                    | Op::UpgradeMutability { .. }
                    | Op::StorageAddress { .. }
                    | Op::StorageAlignment { .. }
                    | Op::FixedArrayLength { .. }
                    | Op::GlobalDescriptorTable { .. }
                    | Op::FxState { .. }
                    | Op::EstablishAccessReference { .. }
                    | Op::EstablishReference { .. }
                    | Op::ReleaseReference { .. }
                    | Op::EstablishScalarArray { .. }
                    | Op::EstablishActivationClaim { .. }
                    | Op::ReleaseActivationClaim { .. }
                    | Op::SplitActivationClaim { .. }
                    | Op::MergeActivationClaim { .. }
                    | Op::EstablishStructuralArray { .. }
                    | Op::EstablishZeroedStructural { .. }
                    | Op::EstablishStructuralLocal { .. }
                    | Op::EstablishPrimitiveLocal { .. }
                    | Op::PrimitiveScalarRead { .. }
                    | Op::StructuralByteSequenceFieldLength { .. }
                    | Op::StructuralByteSequenceFieldByteStore { .. }
                    | Op::WriteOnlyPrimitiveStore { .. }
                    | Op::ByteSequenceStore { .. }
                    | Op::StructuralByteSequenceFieldStore { .. }
                    | Op::StructuralByteViewFieldStore { .. }
                    | Op::StructuralByteSequenceFieldRead { .. }
                    | Op::StructuralScalarFieldStore { .. }
                    | Op::MoveStructuralField { .. }
                    | Op::StoreStructuralField { .. }
                    | Op::EstablishScalarCase { .. }
                    | Op::EstablishStructuralCase { .. }
                    | Op::StructuralCaseMembership { .. }
                    | Op::MoveStructuralValue { .. }
                    | Op::DecomposeStructuralValue { .. }
                    | Op::TransformContent { .. }
                    | Op::StructuralLeafCopy { .. }
                    | Op::StructuralCaseLeafCopy { .. }
                    | Op::EstablishByteSequenceConcatenation { .. }
                    | Op::EstablishByteSequenceLiteral { .. }
                    | Op::ByteSequenceLength { .. }
                    | Op::ByteSequenceRead { .. }
                    | Op::ByteSequenceWrite { .. }
                    | Op::ByteSequenceSubslice { .. }
                    | Op::ByteSequencePredicate { .. }
                    | Op::ByteSequenceEqual { .. }
                    | Op::EstablishElementView { .. }
                    | Op::EstablishMutableElementView { .. }
                    | Op::ElementViewLength { .. }
                    | Op::ElementViewRead { .. }
                    | Op::ElementViewSubslice { .. }
                    | Op::ElementViewFixedArray { .. }
                    | Op::ElementViewWrite { .. }
                    | Op::EstablishTrivialAffineLocal { .. }
                    | Op::EstablishRecord { .. }
                    | Op::SelectMachine { .. }
                    | Op::CallMachine { .. }
                    | Op::Call { .. }
                    | Op::CallUnit { .. }
                    | Op::CallStructuralScalar { .. }
                    | Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::BoundaryCall { .. }
                    | Op::PortWrite { .. }
                    | Op::RegisterAccess { .. }
                    | Op::IntegerConstant { .. }
                    | Op::BooleanConstant { .. }
                    | Op::IeeeFloatConstant { .. }
                    | Op::FloatResultPolicy { .. }
                    | Op::IeeeFloatCompare { .. }
                    | Op::ScalarRepresentationView { .. }
                    | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | Op::BooleanStructuralField { .. }
                    | Op::ScalarStructuralField { .. }
                    | Op::BooleanNot { .. }
                    | Op::BooleanEqual { .. }
                    | Op::IntegerEqual { .. }
                    | Op::IntegerBitwiseNot { .. }
                    | Op::IntegerBitOp { .. }
                    | Op::IntegerWiden { .. }
                    | Op::IntegerExactCast { .. }
                    | Op::IntegerBitwiseAnd { .. }
                    | Op::IntegerBitwiseOr { .. }
                    | Op::IntegerBitwiseXor { .. }
                    | Op::WrappingIntegerShiftLeft { .. }
                    | Op::WrappingIntegerShiftRight { .. }
                    | Op::ExactIntegerShiftLeft { .. }
                    | Op::ExactIntegerShiftRight { .. }
                    | Op::ExactIntegerAdd { .. }
                    | Op::ExactIntegerSubtract { .. }
                    | Op::ExactIntegerMultiply { .. }
                    | Op::ExactIntegerDivide { .. }
                    | Op::ExactIntegerRemainder { .. }
                    | Op::WrappingIntegerDivide { .. }
                    | Op::WrappingIntegerRemainder { .. }
                    | Op::SaturatingIntegerDivide { .. }
                    | Op::SaturatingIntegerRemainder { .. }
                    | Op::WrappingIntegerAdd { .. }
                    | Op::SaturatingIntegerAdd { .. }
                    | Op::WrappingIntegerSubtract { .. }
                    | Op::SaturatingIntegerSubtract { .. }
                    | Op::WrappingIntegerMultiply { .. }
                    | Op::SaturatingIntegerMultiply { .. }
                    | Op::TrappingInteger { .. }
                    | Op::AtomicAccess { .. }
                    | Op::AtomicFence { .. } => ordering.is_eq(),
                })
            }
            Op::ScalarRepresentationView {
                operand,
                landing_obligation: None,
            } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Boolean(value) if matches!(result_type, ScalarType::BooleanBits(_)) => {
                    Fact::Boolean(value)
                }
                Fact::Integer(value)
                    if result_type.as_integer().is_some()
                        && self.integer_type(operand) == result_type.as_integer() =>
                {
                    Fact::Integer(value)
                }
                Fact::Boolean(_) | Fact::Integer(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerWiden { operand } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(value) => self
                    .integer_type(operand)
                    .zip(result_type.as_integer())
                    .and_then(|(src, dst)| src.widen_value_to(dst, value))
                    .map_or(Fact::Varying, Fact::Integer),
                Fact::Boolean(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerBitwiseNot { operand } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(value) => result_type
                    .as_integer()
                    .filter(|&ty| self.integer_type(operand) == Some(ty))
                    .and_then(|ty| ty.bitwise_not(value))
                    .map_or(Fact::Varying, Fact::Integer),
                Fact::Boolean(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerBitOp {
                operation: bit_op,
                operand,
            } => match self.read(block, operand) {
                Fact::Unseen => Fact::Unseen,
                Fact::Integer(value) => result_type
                    .as_integer()
                    .filter(|&ty| self.integer_type(operand) == Some(ty))
                    .and_then(|ty| eval_integer_bit_op(ty, bit_op, value))
                    .map_or(Fact::Varying, Fact::Integer),
                Fact::Boolean(_) | Fact::Varying => Fact::Varying,
            },
            Op::IntegerBitwiseAnd { left, right }
            | Op::IntegerBitwiseOr { left, right }
            | Op::IntegerBitwiseXor { left, right }
            | Op::WrappingIntegerAdd { left, right }
            | Op::WrappingIntegerSubtract { left, right }
            | Op::WrappingIntegerMultiply { left, right }
            | Op::SaturatingIntegerAdd { left, right }
            | Op::SaturatingIntegerSubtract { left, right }
            | Op::SaturatingIntegerMultiply { left, right } => {
                let Some(ty) = result_type.as_integer() else {
                    return Fact::Varying;
                };
                if self.integer_type(left) != Some(ty) || self.integer_type(right) != Some(ty) {
                    return Fact::Varying;
                }
                let lhs_fact = self.read(block, left);
                let rhs_fact = self.read(block, right);
                let zero = match ty.sign() {
                    IntegerSign::Signed => IntegerValue::Signed(0),
                    IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                };
                if left == right
                    && matches!(
                        operation,
                        Op::IntegerBitwiseXor { .. }
                            | Op::WrappingIntegerSubtract { .. }
                            | Op::SaturatingIntegerSubtract { .. }
                    )
                {
                    return if matches!(lhs_fact, Fact::Unseen) {
                        Fact::Unseen
                    } else {
                        Fact::Integer(zero)
                    };
                }
                match operation {
                    Op::IntegerBitwiseAnd { .. }
                    | Op::WrappingIntegerMultiply { .. }
                    | Op::SaturatingIntegerMultiply { .. }
                        if matches!(lhs_fact, Fact::Integer(v) if is_int_zero(v))
                            || matches!(rhs_fact, Fact::Integer(v) if is_int_zero(v)) =>
                    {
                        return Fact::Integer(zero);
                    }
                    Op::IntegerBitwiseOr { .. }
                        if matches!(lhs_fact, Fact::Integer(v) if is_int_all_ones(result_type, v))
                            || matches!(
                                rhs_fact,
                                Fact::Integer(v) if is_int_all_ones(result_type, v)
                            ) =>
                    {
                        return all_ones_value(result_type).map_or(Fact::Varying, Fact::Integer);
                    }
                    Op::SaturatingIntegerAdd { .. }
                        if ty.sign() == IntegerSign::Unsigned
                            && (matches!(
                                lhs_fact,
                                Fact::Integer(v) if is_int_all_ones(result_type, v)
                            ) || matches!(
                                rhs_fact,
                                Fact::Integer(v) if is_int_all_ones(result_type, v)
                            )) =>
                    {
                        return all_ones_value(result_type).map_or(Fact::Varying, Fact::Integer);
                    }
                    Op::SaturatingIntegerSubtract { .. }
                        if ty.sign() == IntegerSign::Unsigned
                            && matches!(lhs_fact, Fact::Integer(v) if is_int_zero(v)) =>
                    {
                        return Fact::Integer(zero);
                    }
                    Op::CpuSupports { .. }
                    | Op::ActivateTaskRegister { .. }
                    | Op::PackedIntegerUnary { .. }
                    | Op::PackedIntegerBinary { .. }
                    | Op::PackedIntegerTernary { .. }
                    | Op::PackedFloatUnary { .. }
                    | Op::PackedFloatBinary { .. }
                    | Op::PackedFloatTernary { .. }
                    | Op::ReadTaskRegister { .. }
                    | Op::ReloadSegmentDescriptors { .. }
                    | Op::ReadSegmentSelector { .. }
                    | Op::ReadScalarApplication { .. }
                    | Op::EstablishNativeCodeLayout { .. }
                    | Op::MachineAddress { .. }
                    | Op::BorrowAt { .. }
                    | Op::UpgradeMutability { .. }
                    | Op::StorageAddress { .. }
                    | Op::StorageAlignment { .. }
                    | Op::FixedArrayLength { .. }
                    | Op::GlobalDescriptorTable { .. }
                    | Op::FxState { .. }
                    | Op::EstablishAccessReference { .. }
                    | Op::EstablishReference { .. }
                    | Op::ReleaseReference { .. }
                    | Op::EstablishScalarArray { .. }
                    | Op::EstablishActivationClaim { .. }
                    | Op::ReleaseActivationClaim { .. }
                    | Op::SplitActivationClaim { .. }
                    | Op::MergeActivationClaim { .. }
                    | Op::EstablishStructuralArray { .. }
                    | Op::EstablishZeroedStructural { .. }
                    | Op::EstablishStructuralLocal { .. }
                    | Op::EstablishPrimitiveLocal { .. }
                    | Op::PrimitiveScalarRead { .. }
                    | Op::StructuralByteSequenceFieldLength { .. }
                    | Op::StructuralByteSequenceFieldByteStore { .. }
                    | Op::WriteOnlyPrimitiveStore { .. }
                    | Op::ByteSequenceStore { .. }
                    | Op::StructuralByteSequenceFieldStore { .. }
                    | Op::StructuralByteViewFieldStore { .. }
                    | Op::StructuralByteSequenceFieldRead { .. }
                    | Op::StructuralScalarFieldStore { .. }
                    | Op::MoveStructuralField { .. }
                    | Op::StoreStructuralField { .. }
                    | Op::EstablishScalarCase { .. }
                    | Op::EstablishStructuralCase { .. }
                    | Op::StructuralCaseMembership { .. }
                    | Op::MoveStructuralValue { .. }
                    | Op::DecomposeStructuralValue { .. }
                    | Op::TransformContent { .. }
                    | Op::StructuralLeafCopy { .. }
                    | Op::StructuralCaseLeafCopy { .. }
                    | Op::EstablishByteSequenceConcatenation { .. }
                    | Op::EstablishByteSequenceLiteral { .. }
                    | Op::ByteSequenceLength { .. }
                    | Op::ByteSequenceRead { .. }
                    | Op::ByteSequenceWrite { .. }
                    | Op::ByteSequenceSubslice { .. }
                    | Op::ByteSequencePredicate { .. }
                    | Op::ByteSequenceEqual { .. }
                    | Op::EstablishElementView { .. }
                    | Op::EstablishMutableElementView { .. }
                    | Op::ElementViewLength { .. }
                    | Op::ElementViewRead { .. }
                    | Op::ElementViewSubslice { .. }
                    | Op::ElementViewFixedArray { .. }
                    | Op::ElementViewWrite { .. }
                    | Op::EstablishTrivialAffineLocal { .. }
                    | Op::EstablishRecord { .. }
                    | Op::SelectMachine { .. }
                    | Op::CallMachine { .. }
                    | Op::Call { .. }
                    | Op::CallUnit { .. }
                    | Op::CallStructuralScalar { .. }
                    | Op::CallStructural { .. }
                    | Op::CallStructuralWithScalarArguments { .. }
                    | Op::BoundaryCall { .. }
                    | Op::PortWrite { .. }
                    | Op::RegisterAccess { .. }
                    | Op::IntegerConstant { .. }
                    | Op::BooleanConstant { .. }
                    | Op::IeeeFloatConstant { .. }
                    | Op::FloatResultPolicy { .. }
                    | Op::IeeeFloatCompare { .. }
                    | Op::ScalarRepresentationView { .. }
                    | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | Op::BooleanStructuralField { .. }
                    | Op::ScalarStructuralField { .. }
                    | Op::BooleanNot { .. }
                    | Op::BooleanEqual { .. }
                    | Op::IntegerEqual { .. }
                    | Op::IntegerLessThan { .. }
                    | Op::IntegerLessOrEqual { .. }
                    | Op::IntegerBitwiseNot { .. }
                    | Op::IntegerBitOp { .. }
                    | Op::IntegerWiden { .. }
                    | Op::IntegerExactCast { .. }
                    | Op::IntegerBitwiseAnd { .. }
                    | Op::IntegerBitwiseOr { .. }
                    | Op::IntegerBitwiseXor { .. }
                    | Op::WrappingIntegerShiftLeft { .. }
                    | Op::WrappingIntegerShiftRight { .. }
                    | Op::ExactIntegerShiftLeft { .. }
                    | Op::ExactIntegerShiftRight { .. }
                    | Op::ExactIntegerAdd { .. }
                    | Op::ExactIntegerSubtract { .. }
                    | Op::ExactIntegerMultiply { .. }
                    | Op::ExactIntegerDivide { .. }
                    | Op::ExactIntegerRemainder { .. }
                    | Op::WrappingIntegerDivide { .. }
                    | Op::WrappingIntegerRemainder { .. }
                    | Op::SaturatingIntegerDivide { .. }
                    | Op::SaturatingIntegerRemainder { .. }
                    | Op::WrappingIntegerAdd { .. }
                    | Op::SaturatingIntegerAdd { .. }
                    | Op::WrappingIntegerSubtract { .. }
                    | Op::SaturatingIntegerSubtract { .. }
                    | Op::WrappingIntegerMultiply { .. }
                    | Op::SaturatingIntegerMultiply { .. }
                    | Op::TrappingInteger { .. }
                    | Op::AtomicAccess { .. }
                    | Op::AtomicFence { .. } => {}
                }
                match (lhs_fact, rhs_fact) {
                    (Fact::Varying, _) | (_, Fact::Varying) => Fact::Varying,
                    (Fact::Unseen, _) | (_, Fact::Unseen) => Fact::Unseen,
                    (Fact::Integer(lhs), Fact::Integer(rhs)) => {
                        let folded = match operation {
                            Op::IntegerBitwiseAnd { .. } => ty.bitwise_and(lhs, rhs),
                            Op::IntegerBitwiseOr { .. } => ty.bitwise_or(lhs, rhs),
                            Op::IntegerBitwiseXor { .. } => ty.bitwise_xor(lhs, rhs),
                            Op::WrappingIntegerAdd { .. } => ty.wrapping_add(lhs, rhs),
                            Op::WrappingIntegerSubtract { .. } => ty.wrapping_sub(lhs, rhs),
                            Op::WrappingIntegerMultiply { .. } => ty.wrapping_mul(lhs, rhs),
                            Op::SaturatingIntegerAdd { .. } => ty.saturating_add(lhs, rhs),
                            Op::SaturatingIntegerSubtract { .. } => ty.saturating_sub(lhs, rhs),
                            Op::SaturatingIntegerMultiply { .. } => ty.saturating_mul(lhs, rhs),
                            Op::CpuSupports { .. }
                            | Op::ActivateTaskRegister { .. }
                            | Op::PackedIntegerUnary { .. }
                            | Op::PackedIntegerBinary { .. }
                            | Op::PackedIntegerTernary { .. }
                            | Op::PackedFloatUnary { .. }
                            | Op::PackedFloatBinary { .. }
                            | Op::PackedFloatTernary { .. }
                            | Op::ReadTaskRegister { .. }
                            | Op::ReloadSegmentDescriptors { .. }
                            | Op::ReadSegmentSelector { .. }
                            | Op::ReadScalarApplication { .. }
                            | Op::EstablishNativeCodeLayout { .. }
                            | Op::MachineAddress { .. }
                            | Op::BorrowAt { .. }
                            | Op::UpgradeMutability { .. }
                            | Op::StorageAddress { .. }
                            | Op::StorageAlignment { .. }
                            | Op::FixedArrayLength { .. }
                            | Op::GlobalDescriptorTable { .. }
                            | Op::FxState { .. }
                            | Op::EstablishAccessReference { .. }
                            | Op::EstablishReference { .. }
                            | Op::ReleaseReference { .. }
                            | Op::EstablishScalarArray { .. }
                            | Op::EstablishActivationClaim { .. }
                            | Op::ReleaseActivationClaim { .. }
                            | Op::SplitActivationClaim { .. }
                            | Op::MergeActivationClaim { .. }
                            | Op::EstablishStructuralArray { .. }
                            | Op::EstablishZeroedStructural { .. }
                            | Op::EstablishStructuralLocal { .. }
                            | Op::EstablishPrimitiveLocal { .. }
                            | Op::PrimitiveScalarRead { .. }
                            | Op::StructuralByteSequenceFieldLength { .. }
                            | Op::StructuralByteSequenceFieldByteStore { .. }
                            | Op::WriteOnlyPrimitiveStore { .. }
                            | Op::ByteSequenceStore { .. }
                            | Op::StructuralByteSequenceFieldStore { .. }
                            | Op::StructuralByteViewFieldStore { .. }
                            | Op::StructuralByteSequenceFieldRead { .. }
                            | Op::StructuralScalarFieldStore { .. }
                            | Op::MoveStructuralField { .. }
                            | Op::StoreStructuralField { .. }
                            | Op::EstablishScalarCase { .. }
                            | Op::EstablishStructuralCase { .. }
                            | Op::StructuralCaseMembership { .. }
                            | Op::MoveStructuralValue { .. }
                            | Op::DecomposeStructuralValue { .. }
                            | Op::TransformContent { .. }
                            | Op::StructuralLeafCopy { .. }
                            | Op::StructuralCaseLeafCopy { .. }
                            | Op::EstablishByteSequenceConcatenation { .. }
                            | Op::EstablishByteSequenceLiteral { .. }
                            | Op::ByteSequenceLength { .. }
                            | Op::ByteSequenceRead { .. }
                            | Op::ByteSequenceWrite { .. }
                            | Op::ByteSequenceSubslice { .. }
                            | Op::ByteSequencePredicate { .. }
                            | Op::ByteSequenceEqual { .. }
                            | Op::EstablishElementView { .. }
                            | Op::EstablishMutableElementView { .. }
                            | Op::ElementViewLength { .. }
                            | Op::ElementViewRead { .. }
                            | Op::ElementViewSubslice { .. }
                            | Op::ElementViewFixedArray { .. }
                            | Op::ElementViewWrite { .. }
                            | Op::EstablishTrivialAffineLocal { .. }
                            | Op::EstablishRecord { .. }
                            | Op::SelectMachine { .. }
                            | Op::CallMachine { .. }
                            | Op::Call { .. }
                            | Op::CallUnit { .. }
                            | Op::CallStructuralScalar { .. }
                            | Op::CallStructural { .. }
                            | Op::CallStructuralWithScalarArguments { .. }
                            | Op::BoundaryCall { .. }
                            | Op::PortWrite { .. }
                            | Op::RegisterAccess { .. }
                            | Op::IntegerConstant { .. }
                            | Op::BooleanConstant { .. }
                            | Op::IeeeFloatConstant { .. }
                            | Op::FloatResultPolicy { .. }
                            | Op::IeeeFloatCompare { .. }
                            | Op::ScalarRepresentationView { .. }
                            | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | Op::BooleanStructuralField { .. }
                            | Op::ScalarStructuralField { .. }
                            | Op::BooleanNot { .. }
                            | Op::BooleanEqual { .. }
                            | Op::IntegerEqual { .. }
                            | Op::IntegerLessThan { .. }
                            | Op::IntegerLessOrEqual { .. }
                            | Op::IntegerBitwiseNot { .. }
                            | Op::IntegerBitOp { .. }
                            | Op::IntegerWiden { .. }
                            | Op::IntegerExactCast { .. }
                            | Op::WrappingIntegerShiftLeft { .. }
                            | Op::WrappingIntegerShiftRight { .. }
                            | Op::ExactIntegerShiftLeft { .. }
                            | Op::ExactIntegerShiftRight { .. }
                            | Op::ExactIntegerAdd { .. }
                            | Op::ExactIntegerSubtract { .. }
                            | Op::ExactIntegerMultiply { .. }
                            | Op::ExactIntegerDivide { .. }
                            | Op::ExactIntegerRemainder { .. }
                            | Op::WrappingIntegerDivide { .. }
                            | Op::WrappingIntegerRemainder { .. }
                            | Op::SaturatingIntegerDivide { .. }
                            | Op::SaturatingIntegerRemainder { .. }
                            | Op::TrappingInteger { .. }
                            | Op::AtomicAccess { .. }
                            | Op::AtomicFence { .. } => unreachable!(),
                        };
                        folded.map_or(Fact::Varying, Fact::Integer)
                    }
                    _ => Fact::Varying,
                }
            }
            Op::WrappingIntegerShiftLeft { value, count }
            | Op::WrappingIntegerShiftRight { value, count } => {
                let Some(ty) = result_type.as_integer() else {
                    return Fact::Varying;
                };
                let Some(count_ty) = self.integer_type(count) else {
                    return Fact::Varying;
                };
                if self.integer_type(value) != Some(ty) {
                    return Fact::Varying;
                }
                let lhs_fact = self.read(block, value);
                let rhs_fact = self.read(block, count);
                if matches!(lhs_fact, Fact::Integer(v) if is_int_zero(v)) {
                    return Fact::Integer(match ty.sign() {
                        IntegerSign::Signed => IntegerValue::Signed(0),
                        IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                    });
                }
                match (lhs_fact, rhs_fact) {
                    (Fact::Varying, _) | (_, Fact::Varying) => Fact::Varying,
                    (Fact::Unseen, _) | (_, Fact::Unseen) => Fact::Unseen,
                    (Fact::Integer(lhs), Fact::Integer(rhs)) => {
                        let folded = match operation {
                            Op::WrappingIntegerShiftLeft { .. } => {
                                ty.wrapping_shift_left(lhs, count_ty, rhs)
                            }
                            Op::WrappingIntegerShiftRight { .. } => {
                                ty.wrapping_shift_right(lhs, count_ty, rhs)
                            }
                            Op::CpuSupports { .. }
                            | Op::ActivateTaskRegister { .. }
                            | Op::PackedIntegerUnary { .. }
                            | Op::PackedIntegerBinary { .. }
                            | Op::PackedIntegerTernary { .. }
                            | Op::PackedFloatUnary { .. }
                            | Op::PackedFloatBinary { .. }
                            | Op::PackedFloatTernary { .. }
                            | Op::ReadTaskRegister { .. }
                            | Op::ReloadSegmentDescriptors { .. }
                            | Op::ReadSegmentSelector { .. }
                            | Op::ReadScalarApplication { .. }
                            | Op::EstablishNativeCodeLayout { .. }
                            | Op::MachineAddress { .. }
                            | Op::BorrowAt { .. }
                            | Op::UpgradeMutability { .. }
                            | Op::StorageAddress { .. }
                            | Op::StorageAlignment { .. }
                            | Op::FixedArrayLength { .. }
                            | Op::GlobalDescriptorTable { .. }
                            | Op::FxState { .. }
                            | Op::EstablishAccessReference { .. }
                            | Op::EstablishReference { .. }
                            | Op::ReleaseReference { .. }
                            | Op::EstablishScalarArray { .. }
                            | Op::EstablishActivationClaim { .. }
                            | Op::ReleaseActivationClaim { .. }
                            | Op::SplitActivationClaim { .. }
                            | Op::MergeActivationClaim { .. }
                            | Op::EstablishStructuralArray { .. }
                            | Op::EstablishZeroedStructural { .. }
                            | Op::EstablishStructuralLocal { .. }
                            | Op::EstablishPrimitiveLocal { .. }
                            | Op::PrimitiveScalarRead { .. }
                            | Op::StructuralByteSequenceFieldLength { .. }
                            | Op::StructuralByteSequenceFieldByteStore { .. }
                            | Op::WriteOnlyPrimitiveStore { .. }
                            | Op::ByteSequenceStore { .. }
                            | Op::StructuralByteSequenceFieldStore { .. }
                            | Op::StructuralByteViewFieldStore { .. }
                            | Op::StructuralByteSequenceFieldRead { .. }
                            | Op::StructuralScalarFieldStore { .. }
                            | Op::MoveStructuralField { .. }
                            | Op::StoreStructuralField { .. }
                            | Op::EstablishScalarCase { .. }
                            | Op::EstablishStructuralCase { .. }
                            | Op::StructuralCaseMembership { .. }
                            | Op::MoveStructuralValue { .. }
                            | Op::DecomposeStructuralValue { .. }
                            | Op::TransformContent { .. }
                            | Op::StructuralLeafCopy { .. }
                            | Op::StructuralCaseLeafCopy { .. }
                            | Op::EstablishByteSequenceConcatenation { .. }
                            | Op::EstablishByteSequenceLiteral { .. }
                            | Op::ByteSequenceLength { .. }
                            | Op::ByteSequenceRead { .. }
                            | Op::ByteSequenceWrite { .. }
                            | Op::ByteSequenceSubslice { .. }
                            | Op::ByteSequencePredicate { .. }
                            | Op::ByteSequenceEqual { .. }
                            | Op::EstablishElementView { .. }
                            | Op::EstablishMutableElementView { .. }
                            | Op::ElementViewLength { .. }
                            | Op::ElementViewRead { .. }
                            | Op::ElementViewSubslice { .. }
                            | Op::ElementViewFixedArray { .. }
                            | Op::ElementViewWrite { .. }
                            | Op::EstablishTrivialAffineLocal { .. }
                            | Op::EstablishRecord { .. }
                            | Op::SelectMachine { .. }
                            | Op::CallMachine { .. }
                            | Op::Call { .. }
                            | Op::CallUnit { .. }
                            | Op::CallStructuralScalar { .. }
                            | Op::CallStructural { .. }
                            | Op::CallStructuralWithScalarArguments { .. }
                            | Op::BoundaryCall { .. }
                            | Op::PortWrite { .. }
                            | Op::RegisterAccess { .. }
                            | Op::IntegerConstant { .. }
                            | Op::BooleanConstant { .. }
                            | Op::IeeeFloatConstant { .. }
                            | Op::FloatResultPolicy { .. }
                            | Op::IeeeFloatCompare { .. }
                            | Op::ScalarRepresentationView { .. }
                            | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
                            | Op::BooleanStructuralField { .. }
                            | Op::ScalarStructuralField { .. }
                            | Op::BooleanNot { .. }
                            | Op::BooleanEqual { .. }
                            | Op::IntegerEqual { .. }
                            | Op::IntegerLessThan { .. }
                            | Op::IntegerLessOrEqual { .. }
                            | Op::IntegerBitwiseNot { .. }
                            | Op::IntegerBitOp { .. }
                            | Op::IntegerWiden { .. }
                            | Op::IntegerExactCast { .. }
                            | Op::IntegerBitwiseAnd { .. }
                            | Op::IntegerBitwiseOr { .. }
                            | Op::IntegerBitwiseXor { .. }
                            | Op::ExactIntegerShiftLeft { .. }
                            | Op::ExactIntegerShiftRight { .. }
                            | Op::ExactIntegerAdd { .. }
                            | Op::ExactIntegerSubtract { .. }
                            | Op::ExactIntegerMultiply { .. }
                            | Op::ExactIntegerDivide { .. }
                            | Op::ExactIntegerRemainder { .. }
                            | Op::WrappingIntegerDivide { .. }
                            | Op::WrappingIntegerRemainder { .. }
                            | Op::SaturatingIntegerDivide { .. }
                            | Op::SaturatingIntegerRemainder { .. }
                            | Op::WrappingIntegerAdd { .. }
                            | Op::SaturatingIntegerAdd { .. }
                            | Op::WrappingIntegerSubtract { .. }
                            | Op::SaturatingIntegerSubtract { .. }
                            | Op::WrappingIntegerMultiply { .. }
                            | Op::SaturatingIntegerMultiply { .. }
                            | Op::TrappingInteger { .. }
                            | Op::AtomicAccess { .. }
                            | Op::AtomicFence { .. } => unreachable!(),
                        };
                        folded.map_or(Fact::Varying, Fact::Integer)
                    }
                    _ => Fact::Varying,
                }
            }
            Op::CpuSupports { .. }
            | Op::ActivateTaskRegister { .. }
            | Op::PackedIntegerUnary { .. }
            | Op::PackedIntegerBinary { .. }
            | Op::PackedIntegerTernary { .. }
            | Op::PackedFloatUnary { .. }
            | Op::PackedFloatBinary { .. }
            | Op::PackedFloatTernary { .. }
            | Op::ReadTaskRegister { .. }
            | Op::ReloadSegmentDescriptors { .. }
            | Op::ReadSegmentSelector { .. }
            | Op::ReadScalarApplication { .. }
            | Op::EstablishNativeCodeLayout { .. }
            | Op::MachineAddress { .. }
            | Op::BorrowAt { .. }
            | Op::UpgradeMutability { .. }
            | Op::StorageAddress { .. }
            | Op::StorageAlignment { .. }
            | Op::FixedArrayLength { .. }
            | Op::GlobalDescriptorTable { .. }
            | Op::FxState { .. }
            | Op::EstablishAccessReference { .. }
            | Op::EstablishReference { .. }
            | Op::ReleaseReference { .. }
            | Op::EstablishScalarArray { .. }
            | Op::EstablishActivationClaim { .. }
            | Op::ReleaseActivationClaim { .. }
            | Op::SplitActivationClaim { .. }
            | Op::MergeActivationClaim { .. }
            | Op::EstablishStructuralArray { .. }
            | Op::EstablishZeroedStructural { .. }
            | Op::EstablishStructuralLocal { .. }
            | Op::EstablishPrimitiveLocal { .. }
            | Op::PrimitiveScalarRead { .. }
            | Op::StructuralByteSequenceFieldLength { .. }
            | Op::StructuralByteSequenceFieldByteStore { .. }
            | Op::WriteOnlyPrimitiveStore { .. }
            | Op::ByteSequenceStore { .. }
            | Op::StructuralByteSequenceFieldStore { .. }
            | Op::StructuralByteViewFieldStore { .. }
            | Op::StructuralByteSequenceFieldRead { .. }
            | Op::StructuralScalarFieldStore { .. }
            | Op::MoveStructuralField { .. }
            | Op::StoreStructuralField { .. }
            | Op::EstablishScalarCase { .. }
            | Op::EstablishStructuralCase { .. }
            | Op::StructuralCaseMembership { .. }
            | Op::MoveStructuralValue { .. }
            | Op::DecomposeStructuralValue { .. }
            | Op::TransformContent { .. }
            | Op::StructuralLeafCopy { .. }
            | Op::StructuralCaseLeafCopy { .. }
            | Op::EstablishByteSequenceConcatenation { .. }
            | Op::EstablishByteSequenceLiteral { .. }
            | Op::ByteSequenceLength { .. }
            | Op::ByteSequenceRead { .. }
            | Op::ByteSequenceWrite { .. }
            | Op::ByteSequenceSubslice { .. }
            | Op::ByteSequencePredicate { .. }
            | Op::ByteSequenceEqual { .. }
            | Op::EstablishElementView { .. }
            | Op::EstablishMutableElementView { .. }
            | Op::ElementViewLength { .. }
            | Op::ElementViewRead { .. }
            | Op::ElementViewSubslice { .. }
            | Op::ElementViewFixedArray { .. }
            | Op::ElementViewWrite { .. }
            | Op::EstablishTrivialAffineLocal { .. }
            | Op::EstablishRecord { .. }
            | Op::SelectMachine { .. }
            | Op::CallMachine { .. }
            | Op::Call { .. }
            | Op::CallUnit { .. }
            | Op::CallStructuralScalar { .. }
            | Op::CallStructural { .. }
            | Op::CallStructuralWithScalarArguments { .. }
            | Op::BoundaryCall { .. }
            | Op::PortWrite { .. }
            | Op::RegisterAccess { .. }
            | Op::IeeeFloatConstant { .. }
            | Op::FloatResultPolicy { .. }
            | Op::IeeeFloatCompare { .. }
            | Op::ScalarRepresentationView { .. }
            | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
            | Op::BooleanStructuralField { .. }
            | Op::ScalarStructuralField { .. }
            | Op::IntegerExactCast { .. }
            | Op::ExactIntegerShiftLeft { .. }
            | Op::ExactIntegerShiftRight { .. }
            | Op::ExactIntegerAdd { .. }
            | Op::ExactIntegerSubtract { .. }
            | Op::ExactIntegerMultiply { .. }
            | Op::ExactIntegerDivide { .. }
            | Op::ExactIntegerRemainder { .. }
            | Op::WrappingIntegerDivide { .. }
            | Op::WrappingIntegerRemainder { .. }
            | Op::SaturatingIntegerDivide { .. }
            | Op::SaturatingIntegerRemainder { .. }
            | Op::TrappingInteger { .. }
            | Op::AtomicAccess { .. }
            | Op::AtomicFence { .. } => Fact::Varying,
        }
    }

    fn visit(&mut self, id: BlockId) {
        let block = self.block(id);
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                let value = self.evaluate(id, result.scalar_type, &operation.kind);
                self.merge(result.id, value);
            }
        }
        match &block.terminator {
            Terminator::Jump {
                target, arguments, ..
            } => self.arrive(id, *target, Some(arguments)),
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                let value = self.read(id, *condition);
                for (required, edge) in [(true, when_true), (false, when_false)] {
                    if value == Fact::Varying || value == Fact::Boolean(required) {
                        self.arrive(id, edge.target, Some(&edge.arguments));
                    }
                }
            }
            // Case payloads depend on the tested storage. Every case may run.
            other @ Terminator::EliminateEmpty { .. }
            | other @ Terminator::InvokeNoNormal { .. }
            | other @ Terminator::ExternalCompletion { .. }
            | other @ Terminator::StructuralCase { .. }
            | other @ Terminator::Return { .. }
            | other @ Terminator::ReturnUnit { .. }
            | other @ Terminator::ReturnStructural { .. }
            | other @ Terminator::Crash { .. }
            | other @ Terminator::PrivilegeExit { .. } => {
                for target in other.successor_targets() {
                    self.arrive(id, target, None);
                }
            }
        }
    }
}

fn propagate_constants(
    machine: &mut TerminalMachine,
    tables: &terminal_check_tables::MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    if machine.blocks.is_empty() {
        return;
    }
    let mut integer_types: IdTable<ValueId, Option<IntegerType>> = tables.values.map(|_, _| None);
    for parameter in &machine.parameters {
        if let Some(slot) = integer_types.get_mut(parameter.id) {
            *slot = parameter.scalar_type.as_integer();
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = integer_types.get_mut(parameter.id) {
                *slot = parameter.scalar_type.as_integer();
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar()
                && let Some(slot) = integer_types.get_mut(result.id)
            {
                *slot = result.scalar_type.as_integer();
            }
        }
    }
    let values = {
        let mut propagation = Propagation {
            blocks: &machine.blocks,
            values: tables.values.map(|_, _| ValueState::default()),
            integer_types,
            reached: IdSet::default(),
            pending: Worklist::default(),
        };
        propagation.reach(machine.entry);
        let entry = propagation.block(machine.entry);
        for value in machine.parameters.iter().chain(&entry.parameters) {
            propagation.merge(value.id, Fact::Varying);
        }
        while let Some(block) = propagation.pending.pop() {
            propagation.visit(block);
        }
        propagation.values
    };
    // The declared coercion source must retain the operation that computes
    // the installed atomic resident, even when its bits are constant.
    let protected = protected_values(machine, tables, scalar_qualifications);
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            match values.get(result.id).map(|state| state.fact) {
                Some(Fact::Boolean(value)) => {
                    // Keep operation and result IDs intact so uses, source sites,
                    // and operation-local proof rows remain valid.
                    operation.kind = OperationKind::BooleanConstant { value };
                }
                Some(Fact::Integer(value))
                    if result.qualifications == ScalarQualificationSetId::ZERO
                        && !protected.contains(result.id)
                        && is_dead_eliminable_pure_scalar(&operation.kind)
                        && result
                            .scalar_type
                            .as_integer()
                            .is_some_and(|ty| ty.admits(value)) =>
                {
                    operation.kind = OperationKind::IntegerConstant { value };
                }
                _ => {}
            }
        }
    }
}

fn zero_constant(scalar_type: ScalarType) -> Option<OperationKind> {
    match scalar_type {
        ScalarType::BooleanBits(_) => Some(OperationKind::BooleanConstant { value: false }),
        ScalarType::Integer(integer) => Some(OperationKind::IntegerConstant {
            value: match integer.sign() {
                IntegerSign::Signed => IntegerValue::Signed(0),
                IntegerSign::Unsigned => IntegerValue::Unsigned(0),
            },
        }),
        ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => None,
    }
}

/// Collects values referenced by proof tables, contracts, or qualification
/// records so optimization keeps their definitions intact for re-checking.
fn protected_values(
    machine: &TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) -> IdSet<ValueId> {
    let mut protected = IdSet::default();
    // Branch cleanup can unwrap the condition used to reach a crash. Its
    // original value still appears in the proof, outside runtime operands.
    for block in &machine.blocks {
        if let Terminator::Crash { site_guard, .. } = &block.terminator {
            for predicate in site_guard {
                predicate.proposition().visit_value_ids(|id| {
                    protected.insert(id);
                });
            }
        }
    }
    for (_, row) in tables.knowledge.iter() {
        if let Some(proposition) = tables.propositions.get(row.proposition) {
            proposition.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
    }
    for (_, row) in tables.obligations.iter() {
        match row.kind {
            ObligationKind::IntegerWidthPositive { parameter } => {
                protected.insert(parameter);
            }
            ObligationKind::RecordIndexCompatibility { index } => {
                if let Some(proposition) = tables.record_index_equalities.get(index as usize) {
                    proposition.visit_value_ids(|id| {
                        protected.insert(id);
                    });
                }
            }
            ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CallRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::OperationSafety { .. }
            | ObligationKind::AssemblyInstructionContract { .. }
            | ObligationKind::DataDomain { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::CrashCoverage { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. } => {}
        }
    }
    for clause in &machine.contract.requires {
        clause.visit_value_ids(|id| {
            protected.insert(id);
        });
    }
    for clause in &machine.contract.ensures {
        clause.proposition.visit_value_ids(|id| {
            protected.insert(id);
        });
    }
    for term in &tables.erased_field_terms {
        term.term.visit_value_ids(|id| {
            protected.insert(id);
            true
        });
    }
    for (_, invocation) in tables.invocations.iter() {
        if let Callee::Selected { callable } = invocation.callee {
            protected.insert(callable);
        }
        for actual in &invocation.actuals {
            if let Actual::Value(id) = *actual {
                protected.insert(id);
            }
        }
    }
    for (_, contract) in tables.collection_contracts.iter() {
        if let Some(length) = contract.collection_length {
            protected.insert(length);
        }
        if let Some(extent) = &contract.extent {
            extent.visit_value_ids(|id| {
                protected.insert(id);
                true
            });
        }
        for &actual in &contract.scalar_actuals {
            protected.insert(actual);
        }
        for clause in &contract.requires {
            clause.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
        for clause in &contract.ensures {
            clause.visit_value_ids(|id| {
                protected.insert(id);
            });
        }
    }
    for coercion in &scalar_qualifications.coercions {
        if coercion.machine == machine.id {
            protected.insert(coercion.source);
            protected.insert(coercion.destination);
        }
    }
    for returned in &scalar_qualifications.returns {
        if returned.machine == machine.id {
            protected.insert(returned.source);
            protected.insert(returned.result);
        }
    }
    if let Some(terminal_psi::TerminalRankedScc::Natural(cycles)) = &machine.ranked_scc {
        for cycle in cycles {
            for (_, observation) in cycle.observations.iter() {
                protected.insert(observation.value);
            }
        }
    }
    protected
}

fn obligation_edges(machine: &TerminalMachine, tables: &MachineTables) -> IdSet<EdgeId> {
    let mut edges = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ProgramPoint::Edge(edge) = row.created_at {
            edges.insert(edge);
        }
        if let ObligationKind::TheoremRequirement { edge, .. }
        | ObligationKind::RankComparison { edge, .. } = row.kind
        {
            edges.insert(edge);
        }
    }
    match &machine.ranked_scc {
        Some(terminal_psi::TerminalRankedScc::Natural(cycles)) => {
            for cycle in cycles {
                for edge in &cycle.edges {
                    edges.insert(edge.edge);
                }
            }
        }
        Some(terminal_psi::TerminalRankedScc::SynchronizationRetry(cycles)) => {
            for cycle in cycles {
                for edge in &cycle.edges {
                    edges.insert(edge.edge);
                }
            }
        }
        None => {}
    }
    edges
}

fn same_successor_effect(left: &SuccessorEdge, right: &SuccessorEdge) -> bool {
    left.target == right.target
        && left.arguments == right.arguments
        && left.erased_arguments == right.erased_arguments
        && left.erased_proof_arguments == right.erased_proof_arguments
        && left.structural_arguments == right.structural_arguments
        && left.cleanup_actions == right.cleanup_actions
}

fn jump_from_successor(successor: SuccessorEdge) -> Terminator {
    Terminator::Jump {
        edge: successor.edge,
        target: successor.target,
        arguments: successor.arguments,
        erased_arguments: successor.erased_arguments,
        erased_proof_arguments: successor.erased_proof_arguments,
        structural_arguments: successor.structural_arguments,
        cleanup_actions: successor.cleanup_actions,
    }
}

fn block_index(id: BlockId) -> usize {
    usize::try_from(id.get() - 1).expect("checked block ordinal")
}

/// Simplifies conditionals with negated conditions (swapping arms), constant
/// conditions, or identical arms when any dropped edge has no proof check and
/// its target stays reachable elsewhere.
fn cleanup_control_flow(machine: &mut TerminalMachine, tables: &mut MachineTables) {
    let mut boolean_constants: IdTable<ValueId, Option<bool>> = tables.values.map(|_, _| None);
    let mut boolean_unwraps: IdTable<ValueId, Option<(ValueId, bool)>> =
        tables.values.map(|_, _| None);
    let mut incoming_count = vec![0usize; machine.blocks.len()];
    if !machine.blocks.is_empty() {
        incoming_count[block_index(machine.entry)] += 1;
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            if let (Some(result), OperationKind::BooleanConstant { value }) =
                (operation.result.scalar(), &operation.kind)
                && let Some(slot) = boolean_constants.get_mut(result.id)
            {
                *slot = Some(*value);
            }
        }
        for target in block.terminator.successor_targets() {
            incoming_count[block_index(target)] += 1;
        }
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            let unwrap = match operation.kind {
                OperationKind::BooleanNot { operand } => Some((operand, true)),
                OperationKind::BooleanEqual { left, right } => {
                    if let Some(Some(value)) = boolean_constants.get(right).copied() {
                        Some((left, !value))
                    } else if let Some(Some(value)) = boolean_constants.get(left).copied() {
                        Some((right, !value))
                    } else {
                        None
                    }
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => None,
            };
            if let (Some(unwrap), Some(slot)) = (unwrap, boolean_unwraps.get_mut(result.id)) {
                *slot = Some(unwrap);
            }
        }
    }
    let owed_edges = obligation_edges(machine, tables);
    let mut swapped_pairs: Vec<(EdgeId, EdgeId)> = Vec::new();
    for block in &mut machine.blocks {
        if let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &mut block.terminator
            // Keep the branch condition when either outgoing edge forwards it
            // directly as a block argument (short-circuit `&&` / `||` joins).
            // Unwrapping cannot eliminate the defining op while the edge still
            // passes it, and would replace the direct `condition == true/false`
            // branch fact that join inference renames onto the join parameter.
            && !when_true.arguments.contains(condition)
            && !when_false.arguments.contains(condition)
        {
            let mut unwrapped = *condition;
            let mut flipped = false;
            let mut steps = 0usize;
            while let Some(Some((inner, flips))) = boolean_unwraps.get(unwrapped).copied() {
                if inner == unwrapped || steps >= 16 {
                    break;
                }
                unwrapped = inner;
                flipped ^= flips;
                steps += 1;
            }
            if unwrapped != *condition {
                *condition = unwrapped;
                if flipped {
                    swapped_pairs.push((when_true.edge, when_false.edge));
                    std::mem::swap(when_true, when_false);
                }
            }
        }
        let take_true = match &block.terminator {
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                if let Some(Some(value)) = boolean_constants.get(*condition).copied() {
                    Some(value)
                } else if same_successor_effect(when_true, when_false) {
                    Some(true)
                } else {
                    None
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => None,
        };
        let Some(take_true) = take_true else {
            continue;
        };
        let (dead_edge, dead_target) = match &block.terminator {
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                if take_true {
                    (when_false.edge, when_false.target)
                } else {
                    (when_true.edge, when_true.target)
                }
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => unreachable!(),
        };
        if owed_edges.contains(dead_edge) {
            continue;
        }
        let target_slot = block_index(dead_target);
        if incoming_count[target_slot] <= 1 {
            continue;
        }
        incoming_count[target_slot] -= 1;
        let Terminator::Conditional {
            when_true,
            when_false,
            ..
        } = std::mem::replace(
            &mut block.terminator,
            Terminator::ReturnUnit {
                edge: dead_edge,
                cleanup_actions: Vec::new(),
            },
        )
        else {
            unreachable!()
        };
        block.terminator = jump_from_successor(if take_true { when_true } else { when_false });
    }
    if !swapped_pairs.is_empty()
        && let Some(mut ranked_scc) = machine.ranked_scc.take()
    {
        match &mut ranked_scc {
            terminal_psi::TerminalRankedScc::Natural(cycles) => {
                for cycle in cycles {
                    let old_id =
                        terminal_semantics::control_graph::control_cycle_identity(machine, cycle);
                    let mut changed = false;
                    for &(first, second) in &swapped_pairs {
                        if let (Some(i), Some(j)) = (
                            cycle.edges.iter().position(|edge| edge.edge == first),
                            cycle.edges.iter().position(|edge| edge.edge == second),
                        ) {
                            cycle.edges.swap(i, j);
                            changed = true;
                        }
                    }
                    if changed {
                        let new_id = terminal_semantics::control_graph::control_cycle_identity(
                            machine, cycle,
                        );
                        for (_, row) in tables.obligations.iter_mut() {
                            match &mut row.kind {
                                ObligationKind::WellFoundedness { component }
                                | ObligationKind::RankComparison { component, .. }
                                    if *component == old_id =>
                                {
                                    *component = new_id;
                                }
                                ObligationKind::Claim { .. }
                                | ObligationKind::Loan { .. }
                                | ObligationKind::RestorationWindow { .. }
                                | ObligationKind::DomainDebt { .. }
                                | ObligationKind::EstablishmentDebt { .. }
                                | ObligationKind::ExecutableMembership { .. }
                                | ObligationKind::IrrefutableCase { .. }
                                | ObligationKind::IntegerWidthPositive { .. }
                                | ObligationKind::RecordIndexCompatibility { .. }
                                | ObligationKind::TheoremRequirement { .. }
                                | ObligationKind::CallRequirement { .. }
                                | ObligationKind::CollectionRequirement { .. }
                                | ObligationKind::OperationSafety { .. }
                                | ObligationKind::AssemblyInstructionContract { .. }
                                | ObligationKind::DataDomain { .. }
                                | ObligationKind::ArrivalInvariant { .. }
                                | ObligationKind::NormalGuarantee { .. }
                                | ObligationKind::PublishedGuarantee { .. }
                                | ObligationKind::CrashCoverage { .. }
                                | ObligationKind::WellFoundedness { .. }
                                | ObligationKind::RankComparison { .. } => {}
                            }
                        }
                    }
                }
            }
            terminal_psi::TerminalRankedScc::SynchronizationRetry(cycles) => {
                for cycle in cycles {
                    for &(first, second) in &swapped_pairs {
                        if let (Some(i), Some(j)) = (
                            cycle.edges.iter().position(|edge| edge.edge == first),
                            cycle.edges.iter().position(|edge| edge.edge == second),
                        ) {
                            cycle.edges.swap(i, j);
                        }
                    }
                }
            }
        }
        machine.ranked_scc = Some(ranked_scc);
    }
}

fn resolve_alias(mut value: ValueId, aliases: &IdTable<ValueId, Option<ValueId>>) -> ValueId {
    while let Some(Some(next)) = aliases.get(value).copied() {
        if next == value {
            break;
        }
        value = next;
    }
    value
}

fn apply_substitutions(
    machine: &mut TerminalMachine,
    aliases: &IdTable<ValueId, Option<ValueId>>,
    has_aliases: bool,
) {
    if !has_aliases {
        return;
    }
    let mut substitute = |id: ValueId| resolve_alias(id, aliases);
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            operation.kind.map_scalar_uses(&mut substitute);
        }
        block.terminator.map_scalar_uses(&mut substitute);
    }
}

#[derive(Clone, Copy)]
enum InvolutionDef {
    BooleanNot(ValueId),
    IntegerBitwiseNot(ValueId),
    SwapBytes(ValueId),
}

fn is_int_zero(value: IntegerValue) -> bool {
    matches!(value, IntegerValue::Unsigned(0) | IntegerValue::Signed(0))
}

fn is_int_one(value: IntegerValue) -> bool {
    matches!(value, IntegerValue::Unsigned(1) | IntegerValue::Signed(1))
}

fn all_ones_value(scalar_type: ScalarType) -> Option<IntegerValue> {
    let ty = scalar_type.as_integer()?;
    if !ty.is_computational() || ty.bits().is_none() {
        return None;
    }
    let value = match ty.sign() {
        IntegerSign::Signed => IntegerValue::Signed(-1),
        IntegerSign::Unsigned => ty.maximum_value()?,
    };
    ty.admits(value).then_some(value)
}

fn is_int_all_ones(scalar_type: ScalarType, value: IntegerValue) -> bool {
    all_ones_value(scalar_type) == Some(value)
}

/// Forwards trivial same-type scalar copies (identity views with no proof check,
/// involutions `!!b`, `~~x`, `swap_bytes(swap_bytes(x))`, bitwise idempotence
/// `x & x` / `x | x`, pure integer constant identities such as `x +% 0`,
/// `x *% 1`, `x & ~0`, `x | 0`, `x ^ 0`, `x <<% 0`, `x >>% 0`, and block
/// parameters receiving the same machine parameter on every edge).
fn propagate_copies(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    let mut value_types: IdTable<ValueId, Option<QualifiedScalarType>> =
        tables.values.map(|_, _| None);
    let mut involutions: IdTable<ValueId, Option<InvolutionDef>> = tables.values.map(|_, _| None);
    let mut int_consts: IdTable<ValueId, Option<IntegerValue>> = tables.values.map(|_, _| None);
    let mut bool_consts: IdTable<ValueId, Option<bool>> = tables.values.map(|_, _| None);
    let mut machine_parameters = IdSet::default();
    for parameter in &machine.parameters {
        machine_parameters.insert(parameter.id);
        if let Some(slot) = value_types.get_mut(parameter.id) {
            *slot = Some(parameter.value_type());
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = value_types.get_mut(parameter.id) {
                *slot = Some(parameter.value_type());
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                if let Some(slot) = value_types.get_mut(result.id) {
                    *slot = Some(result.value_type());
                }
                match operation.kind {
                    OperationKind::IntegerConstant { value } => {
                        if let Some(slot) = int_consts.get_mut(result.id) {
                            *slot = Some(value);
                        }
                    }
                    OperationKind::BooleanConstant { value } => {
                        if let Some(slot) = bool_consts.get_mut(result.id) {
                            *slot = Some(value);
                        }
                    }
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::BooleanStructuralField { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanNot { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitwiseNot { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::AtomicFence { .. } => {}
                }
                let def = match operation.kind {
                    OperationKind::BooleanNot { operand } => {
                        Some(InvolutionDef::BooleanNot(operand))
                    }
                    OperationKind::IntegerBitwiseNot { operand } => {
                        Some(InvolutionDef::IntegerBitwiseNot(operand))
                    }
                    OperationKind::IntegerBitOp {
                        operation: ScalarBitOperation::SwapBytes,
                        operand,
                    } => Some(InvolutionDef::SwapBytes(operand)),
                    OperationKind::CpuSupports { .. }
                    | OperationKind::ActivateTaskRegister { .. }
                    | OperationKind::PackedIntegerUnary { .. }
                    | OperationKind::PackedIntegerBinary { .. }
                    | OperationKind::PackedIntegerTernary { .. }
                    | OperationKind::PackedFloatUnary { .. }
                    | OperationKind::PackedFloatBinary { .. }
                    | OperationKind::PackedFloatTernary { .. }
                    | OperationKind::ReadTaskRegister { .. }
                    | OperationKind::ReloadSegmentDescriptors { .. }
                    | OperationKind::ReadSegmentSelector { .. }
                    | OperationKind::ReadScalarApplication { .. }
                    | OperationKind::EstablishNativeCodeLayout { .. }
                    | OperationKind::MachineAddress { .. }
                    | OperationKind::BorrowAt { .. }
                    | OperationKind::UpgradeMutability { .. }
                    | OperationKind::StorageAddress { .. }
                    | OperationKind::StorageAlignment { .. }
                    | OperationKind::FixedArrayLength { .. }
                    | OperationKind::GlobalDescriptorTable { .. }
                    | OperationKind::FxState { .. }
                    | OperationKind::EstablishAccessReference { .. }
                    | OperationKind::EstablishReference { .. }
                    | OperationKind::ReleaseReference { .. }
                    | OperationKind::EstablishScalarArray { .. }
                    | OperationKind::EstablishActivationClaim { .. }
                    | OperationKind::ReleaseActivationClaim { .. }
                    | OperationKind::SplitActivationClaim { .. }
                    | OperationKind::MergeActivationClaim { .. }
                    | OperationKind::EstablishStructuralArray { .. }
                    | OperationKind::EstablishZeroedStructural { .. }
                    | OperationKind::EstablishStructuralLocal { .. }
                    | OperationKind::EstablishPrimitiveLocal { .. }
                    | OperationKind::PrimitiveScalarRead { .. }
                    | OperationKind::StructuralByteSequenceFieldLength { .. }
                    | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                    | OperationKind::WriteOnlyPrimitiveStore { .. }
                    | OperationKind::ByteSequenceStore { .. }
                    | OperationKind::StructuralByteSequenceFieldStore { .. }
                    | OperationKind::StructuralByteViewFieldStore { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
                    | OperationKind::StructuralScalarFieldStore { .. }
                    | OperationKind::MoveStructuralField { .. }
                    | OperationKind::StoreStructuralField { .. }
                    | OperationKind::EstablishScalarCase { .. }
                    | OperationKind::EstablishStructuralCase { .. }
                    | OperationKind::StructuralCaseMembership { .. }
                    | OperationKind::MoveStructuralValue { .. }
                    | OperationKind::DecomposeStructuralValue { .. }
                    | OperationKind::TransformContent { .. }
                    | OperationKind::StructuralLeafCopy { .. }
                    | OperationKind::StructuralCaseLeafCopy { .. }
                    | OperationKind::EstablishByteSequenceConcatenation { .. }
                    | OperationKind::EstablishByteSequenceLiteral { .. }
                    | OperationKind::ByteSequenceLength { .. }
                    | OperationKind::ByteSequenceRead { .. }
                    | OperationKind::ByteSequenceWrite { .. }
                    | OperationKind::ByteSequenceSubslice { .. }
                    | OperationKind::ByteSequencePredicate { .. }
                    | OperationKind::ByteSequenceEqual { .. }
                    | OperationKind::EstablishElementView { .. }
                    | OperationKind::EstablishMutableElementView { .. }
                    | OperationKind::ElementViewLength { .. }
                    | OperationKind::ElementViewRead { .. }
                    | OperationKind::ElementViewSubslice { .. }
                    | OperationKind::ElementViewFixedArray { .. }
                    | OperationKind::ElementViewWrite { .. }
                    | OperationKind::EstablishTrivialAffineLocal { .. }
                    | OperationKind::EstablishRecord { .. }
                    | OperationKind::SelectMachine { .. }
                    | OperationKind::CallMachine { .. }
                    | OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructural { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
                    | OperationKind::PortWrite { .. }
                    | OperationKind::RegisterAccess { .. }
                    | OperationKind::IntegerConstant { .. }
                    | OperationKind::BooleanConstant { .. }
                    | OperationKind::IeeeFloatConstant { .. }
                    | OperationKind::FloatResultPolicy { .. }
                    | OperationKind::IeeeFloatCompare { .. }
                    | OperationKind::ScalarRepresentationView { .. }
                    | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                    | OperationKind::BooleanStructuralField { .. }
                    | OperationKind::ScalarStructuralField { .. }
                    | OperationKind::BooleanEqual { .. }
                    | OperationKind::IntegerEqual { .. }
                    | OperationKind::IntegerLessThan { .. }
                    | OperationKind::IntegerLessOrEqual { .. }
                    | OperationKind::IntegerBitOp { .. }
                    | OperationKind::IntegerWiden { .. }
                    | OperationKind::IntegerExactCast { .. }
                    | OperationKind::IntegerBitwiseAnd { .. }
                    | OperationKind::IntegerBitwiseOr { .. }
                    | OperationKind::IntegerBitwiseXor { .. }
                    | OperationKind::WrappingIntegerShiftLeft { .. }
                    | OperationKind::WrappingIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerShiftLeft { .. }
                    | OperationKind::ExactIntegerShiftRight { .. }
                    | OperationKind::ExactIntegerAdd { .. }
                    | OperationKind::ExactIntegerSubtract { .. }
                    | OperationKind::ExactIntegerMultiply { .. }
                    | OperationKind::ExactIntegerDivide { .. }
                    | OperationKind::ExactIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerDivide { .. }
                    | OperationKind::WrappingIntegerRemainder { .. }
                    | OperationKind::SaturatingIntegerDivide { .. }
                    | OperationKind::SaturatingIntegerRemainder { .. }
                    | OperationKind::WrappingIntegerAdd { .. }
                    | OperationKind::SaturatingIntegerAdd { .. }
                    | OperationKind::WrappingIntegerSubtract { .. }
                    | OperationKind::SaturatingIntegerSubtract { .. }
                    | OperationKind::WrappingIntegerMultiply { .. }
                    | OperationKind::SaturatingIntegerMultiply { .. }
                    | OperationKind::TrappingInteger { .. }
                    | OperationKind::AtomicAccess { .. }
                    | OperationKind::AtomicFence { .. } => None,
                };
                if let (Some(def), Some(slot)) = (def, involutions.get_mut(result.id)) {
                    *slot = Some(def);
                }
            }
        }
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO {
                continue;
            }
            if let OperationKind::BooleanEqual { left, right } = operation.kind {
                let negated = if bool_consts.get(right).copied().flatten() == Some(false) {
                    Some(left)
                } else if bool_consts.get(left).copied().flatten() == Some(false) {
                    Some(right)
                } else {
                    None
                };
                if let (Some(operand), Some(slot)) = (negated, involutions.get_mut(result.id)) {
                    *slot = Some(InvolutionDef::BooleanNot(operand));
                }
            }
        }
    }

    let mut aliases: IdTable<ValueId, Option<ValueId>> = tables.values.map(|_, _| None);
    let mut has_aliases = false;
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if protected.contains(result.id) {
                continue;
            }
            let forwarded = match operation.kind {
                OperationKind::ScalarRepresentationView {
                    operand,
                    landing_obligation: None,
                } => Some(operand),
                OperationKind::BooleanEqual { left, right }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let lhs = resolve_alias(left, &aliases);
                    let rhs = resolve_alias(right, &aliases);
                    if bool_consts.get(rhs).copied().flatten() == Some(true) {
                        Some(lhs)
                    } else if bool_consts.get(lhs).copied().flatten() == Some(true) {
                        Some(rhs)
                    } else if bool_consts.get(rhs).copied().flatten() == Some(false) {
                        match involutions.get(lhs).copied().flatten() {
                            Some(InvolutionDef::BooleanNot(inner)) => Some(inner),
                            _ => None,
                        }
                    } else if bool_consts.get(lhs).copied().flatten() == Some(false) {
                        match involutions.get(rhs).copied().flatten() {
                            Some(InvolutionDef::BooleanNot(inner)) => Some(inner),
                            _ => None,
                        }
                    } else {
                        None
                    }
                }
                OperationKind::BooleanNot { operand }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let resolved = resolve_alias(operand, &aliases);
                    match involutions.get(resolved).copied().flatten() {
                        Some(InvolutionDef::BooleanNot(inner)) => Some(inner),
                        _ => None,
                    }
                }
                OperationKind::IntegerBitwiseNot { operand }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let resolved = resolve_alias(operand, &aliases);
                    match involutions.get(resolved).copied().flatten() {
                        Some(InvolutionDef::IntegerBitwiseNot(inner)) => Some(inner),
                        _ => None,
                    }
                }
                OperationKind::IntegerBitOp {
                    operation: ScalarBitOperation::SwapBytes,
                    operand,
                } if result.qualifications == ScalarQualificationSetId::ZERO => {
                    let resolved = resolve_alias(operand, &aliases);
                    match involutions.get(resolved).copied().flatten() {
                        Some(InvolutionDef::SwapBytes(inner)) => Some(inner),
                        _ => None,
                    }
                }
                OperationKind::IntegerBitwiseAnd { left, right }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let lhs = resolve_alias(left, &aliases);
                    let rhs = resolve_alias(right, &aliases);
                    if lhs == rhs
                        || int_consts
                            .get(rhs)
                            .copied()
                            .flatten()
                            .is_some_and(|v| is_int_all_ones(result.scalar_type, v))
                    {
                        Some(lhs)
                    } else if int_consts
                        .get(lhs)
                        .copied()
                        .flatten()
                        .is_some_and(|v| is_int_all_ones(result.scalar_type, v))
                    {
                        Some(rhs)
                    } else {
                        None
                    }
                }
                OperationKind::IntegerBitwiseOr { left, right }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let lhs = resolve_alias(left, &aliases);
                    let rhs = resolve_alias(right, &aliases);
                    if lhs == rhs
                        || int_consts
                            .get(rhs)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero)
                    {
                        Some(lhs)
                    } else if int_consts
                        .get(lhs)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero)
                    {
                        Some(rhs)
                    } else {
                        None
                    }
                }
                OperationKind::IntegerBitwiseXor { left, right }
                | OperationKind::WrappingIntegerAdd { left, right }
                | OperationKind::SaturatingIntegerAdd { left, right }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let lhs = resolve_alias(left, &aliases);
                    let rhs = resolve_alias(right, &aliases);
                    if int_consts
                        .get(rhs)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero)
                    {
                        Some(lhs)
                    } else if int_consts
                        .get(lhs)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero)
                    {
                        Some(rhs)
                    } else {
                        None
                    }
                }
                OperationKind::WrappingIntegerSubtract { left, right }
                | OperationKind::SaturatingIntegerSubtract { left, right }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let lhs = resolve_alias(left, &aliases);
                    let rhs = resolve_alias(right, &aliases);
                    int_consts
                        .get(rhs)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero)
                        .then_some(lhs)
                }
                OperationKind::WrappingIntegerMultiply { left, right }
                | OperationKind::SaturatingIntegerMultiply { left, right }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let lhs = resolve_alias(left, &aliases);
                    let rhs = resolve_alias(right, &aliases);
                    if int_consts
                        .get(rhs)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_one)
                    {
                        Some(lhs)
                    } else if int_consts
                        .get(lhs)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_one)
                    {
                        Some(rhs)
                    } else {
                        None
                    }
                }
                OperationKind::WrappingIntegerShiftLeft { value, count }
                | OperationKind::WrappingIntegerShiftRight { value, count }
                    if result.qualifications == ScalarQualificationSetId::ZERO =>
                {
                    let lhs = resolve_alias(value, &aliases);
                    let rhs = resolve_alias(count, &aliases);
                    int_consts
                        .get(rhs)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero)
                        .then_some(lhs)
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => None,
            };
            if let Some(target) = forwarded {
                let resolved_target = resolve_alias(target, &aliases);
                if value_types.get(resolved_target).copied().flatten() == Some(result.value_type())
                    && resolved_target != result.id
                    && let Some(slot) = aliases.get_mut(result.id)
                {
                    *slot = Some(resolved_target);
                    has_aliases = true;
                }
            }
        }
    }

    #[derive(Clone, Copy, PartialEq, Eq)]
    enum UniformArg {
        Unseen,
        Single(ValueId),
        NonUniform,
    }

    let mut param_offsets = Vec::with_capacity(machine.blocks.len() + 1);
    let mut total_block_params = 0usize;
    param_offsets.push(0);
    for block in &machine.blocks {
        if block.id != machine.entry {
            total_block_params += block.parameters.len();
        }
        param_offsets.push(total_block_params);
    }
    if total_block_params > 0 {
        let mut param_lattice = vec![UniformArg::Unseen; total_block_params];
        for block in &machine.blocks {
            for target in block.terminator.successor_targets() {
                let target_slot = block_index(target);
                let param_start = param_offsets[target_slot];
                let param_end = param_offsets[target_slot + 1];
                if param_start == param_end {
                    continue;
                }
                let param_count = param_end - param_start;
                for args in block.terminator.scalar_arguments_to(target) {
                    for position in 0..param_count {
                        let slot = &mut param_lattice[param_start + position];
                        if *slot == UniformArg::NonUniform {
                            continue;
                        }
                        match args.get(position) {
                            Some(&arg) => match *slot {
                                UniformArg::Unseen => *slot = UniformArg::Single(arg),
                                UniformArg::Single(prev) if prev == arg => {}
                                UniformArg::Single(_) | UniformArg::NonUniform => {
                                    *slot = UniformArg::NonUniform;
                                }
                            },
                            None => *slot = UniformArg::NonUniform,
                        }
                    }
                }
            }
        }
        for (block_slot, block) in machine.blocks.iter().enumerate() {
            let param_start = param_offsets[block_slot];
            let param_end = param_offsets[block_slot + 1];
            if param_start == param_end {
                continue;
            }
            for (position, formal) in block.parameters.iter().enumerate() {
                if protected.contains(formal.id) {
                    continue;
                }
                if let UniformArg::Single(source) = param_lattice[param_start + position]
                    && machine_parameters.contains(source)
                    && value_types.get(source).copied().flatten() == Some(formal.value_type())
                    && let Some(slot) = aliases.get_mut(formal.id)
                {
                    *slot = Some(source);
                    has_aliases = true;
                }
            }
        }
    }

    apply_substitutions(machine, &aliases, has_aliases);
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum GvnOperand {
    Value(ValueId),
    Bool(bool),
    Int(ScalarType, IntegerValue),
}

fn gvn_operand_ord_key(operand: GvnOperand) -> (u8, u64, u128) {
    match operand {
        GvnOperand::Value(id) => (0, id.get(), 0),
        GvnOperand::Bool(value) => (1, u64::from(value), 0),
        GvnOperand::Int(_, IntegerValue::Unsigned(value)) => (2, 0, value),
        GvnOperand::Int(_, IntegerValue::Signed(value)) => (3, 0, value as u128),
    }
}

fn ordered_pair(left: GvnOperand, right: GvnOperand) -> (GvnOperand, GvnOperand) {
    if gvn_operand_ord_key(left) <= gvn_operand_ord_key(right) {
        (left, right)
    } else {
        (right, left)
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum PureExprKey {
    BooleanConstant(bool),
    IntegerConstant(IntegerValue),
    BooleanNot(GvnOperand),
    BooleanEqual(GvnOperand, GvnOperand),
    IntegerEqual(GvnOperand, GvnOperand),
    IntegerLessThan(GvnOperand, GvnOperand),
    IntegerLessOrEqual(GvnOperand, GvnOperand),
    IntegerBitwiseNot(GvnOperand),
    IntegerBitOp(semantic_vocabulary::ScalarBitOperation, GvnOperand),
    IntegerBitwiseAnd(GvnOperand, GvnOperand),
    IntegerBitwiseOr(GvnOperand, GvnOperand),
    IntegerBitwiseXor(GvnOperand, GvnOperand),
    IntegerWiden(GvnOperand),
    ScalarRepresentationView(GvnOperand),
    WrappingIntegerAdd(GvnOperand, GvnOperand),
    WrappingIntegerSubtract(GvnOperand, GvnOperand),
    WrappingIntegerMultiply(GvnOperand, GvnOperand),
    WrappingIntegerShiftLeft(GvnOperand, GvnOperand),
    WrappingIntegerShiftRight(GvnOperand, GvnOperand),
    SaturatingIntegerAdd(GvnOperand, GvnOperand),
    SaturatingIntegerSubtract(GvnOperand, GvnOperand),
    SaturatingIntegerMultiply(GvnOperand, GvnOperand),
}

impl PureExprKey {
    fn is_constant(self) -> bool {
        matches!(self, Self::BooleanConstant(_) | Self::IntegerConstant(_))
    }
}

fn pure_expr_key(
    kind: &OperationKind,
    resolve: impl Fn(ValueId) -> GvnOperand,
) -> Option<PureExprKey> {
    use OperationKind as Op;
    Some(match *kind {
        Op::BooleanConstant { value } => PureExprKey::BooleanConstant(value),
        Op::IntegerConstant { value } => PureExprKey::IntegerConstant(value),
        Op::BooleanNot { operand } => PureExprKey::BooleanNot(resolve(operand)),
        Op::BooleanEqual { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::BooleanEqual(a, b)
        }
        Op::IntegerEqual { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerEqual(a, b)
        }
        Op::IntegerLessThan { left, right } => {
            PureExprKey::IntegerLessThan(resolve(left), resolve(right))
        }
        Op::IntegerLessOrEqual { left, right } => {
            PureExprKey::IntegerLessOrEqual(resolve(left), resolve(right))
        }
        Op::IntegerBitwiseNot { operand } => PureExprKey::IntegerBitwiseNot(resolve(operand)),
        Op::IntegerBitOp { operation, operand } => {
            PureExprKey::IntegerBitOp(operation, resolve(operand))
        }
        Op::IntegerBitwiseAnd { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerBitwiseAnd(a, b)
        }
        Op::IntegerBitwiseOr { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerBitwiseOr(a, b)
        }
        Op::IntegerBitwiseXor { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::IntegerBitwiseXor(a, b)
        }
        Op::IntegerWiden { operand } => PureExprKey::IntegerWiden(resolve(operand)),
        Op::ScalarRepresentationView {
            operand,
            landing_obligation: None,
        } => PureExprKey::ScalarRepresentationView(resolve(operand)),
        Op::WrappingIntegerAdd { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::WrappingIntegerAdd(a, b)
        }
        Op::WrappingIntegerSubtract { left, right } => {
            PureExprKey::WrappingIntegerSubtract(resolve(left), resolve(right))
        }
        Op::WrappingIntegerMultiply { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::WrappingIntegerMultiply(a, b)
        }
        Op::WrappingIntegerShiftLeft { value, count } => {
            PureExprKey::WrappingIntegerShiftLeft(resolve(value), resolve(count))
        }
        Op::WrappingIntegerShiftRight { value, count } => {
            PureExprKey::WrappingIntegerShiftRight(resolve(value), resolve(count))
        }
        Op::SaturatingIntegerAdd { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::SaturatingIntegerAdd(a, b)
        }
        Op::SaturatingIntegerSubtract { left, right } => {
            PureExprKey::SaturatingIntegerSubtract(resolve(left), resolve(right))
        }
        Op::SaturatingIntegerMultiply { left, right } => {
            let (a, b) = ordered_pair(resolve(left), resolve(right));
            PureExprKey::SaturatingIntegerMultiply(a, b)
        }
        Op::CpuSupports { .. }
        | Op::ActivateTaskRegister { .. }
        | Op::PackedIntegerUnary { .. }
        | Op::PackedIntegerBinary { .. }
        | Op::PackedIntegerTernary { .. }
        | Op::PackedFloatUnary { .. }
        | Op::PackedFloatBinary { .. }
        | Op::PackedFloatTernary { .. }
        | Op::ReadTaskRegister { .. }
        | Op::ReloadSegmentDescriptors { .. }
        | Op::ReadSegmentSelector { .. }
        | Op::ReadScalarApplication { .. }
        | Op::EstablishNativeCodeLayout { .. }
        | Op::MachineAddress { .. }
        | Op::BorrowAt { .. }
        | Op::UpgradeMutability { .. }
        | Op::StorageAddress { .. }
        | Op::StorageAlignment { .. }
        | Op::FixedArrayLength { .. }
        | Op::GlobalDescriptorTable { .. }
        | Op::FxState { .. }
        | Op::EstablishAccessReference { .. }
        | Op::EstablishReference { .. }
        | Op::ReleaseReference { .. }
        | Op::EstablishScalarArray { .. }
        | Op::EstablishActivationClaim { .. }
        | Op::ReleaseActivationClaim { .. }
        | Op::SplitActivationClaim { .. }
        | Op::MergeActivationClaim { .. }
        | Op::EstablishStructuralArray { .. }
        | Op::EstablishZeroedStructural { .. }
        | Op::EstablishStructuralLocal { .. }
        | Op::EstablishPrimitiveLocal { .. }
        | Op::PrimitiveScalarRead { .. }
        | Op::StructuralByteSequenceFieldLength { .. }
        | Op::StructuralByteSequenceFieldByteStore { .. }
        | Op::WriteOnlyPrimitiveStore { .. }
        | Op::ByteSequenceStore { .. }
        | Op::StructuralByteSequenceFieldStore { .. }
        | Op::StructuralByteViewFieldStore { .. }
        | Op::StructuralByteSequenceFieldRead { .. }
        | Op::StructuralScalarFieldStore { .. }
        | Op::MoveStructuralField { .. }
        | Op::StoreStructuralField { .. }
        | Op::EstablishScalarCase { .. }
        | Op::EstablishStructuralCase { .. }
        | Op::StructuralCaseMembership { .. }
        | Op::MoveStructuralValue { .. }
        | Op::DecomposeStructuralValue { .. }
        | Op::TransformContent { .. }
        | Op::StructuralLeafCopy { .. }
        | Op::StructuralCaseLeafCopy { .. }
        | Op::EstablishByteSequenceConcatenation { .. }
        | Op::EstablishByteSequenceLiteral { .. }
        | Op::ByteSequenceLength { .. }
        | Op::ByteSequenceRead { .. }
        | Op::ByteSequenceWrite { .. }
        | Op::ByteSequenceSubslice { .. }
        | Op::ByteSequencePredicate { .. }
        | Op::ByteSequenceEqual { .. }
        | Op::EstablishElementView { .. }
        | Op::EstablishMutableElementView { .. }
        | Op::ElementViewLength { .. }
        | Op::ElementViewRead { .. }
        | Op::ElementViewSubslice { .. }
        | Op::ElementViewFixedArray { .. }
        | Op::ElementViewWrite { .. }
        | Op::EstablishTrivialAffineLocal { .. }
        | Op::EstablishRecord { .. }
        | Op::SelectMachine { .. }
        | Op::CallMachine { .. }
        | Op::Call { .. }
        | Op::CallUnit { .. }
        | Op::CallStructuralScalar { .. }
        | Op::CallStructural { .. }
        | Op::CallStructuralWithScalarArguments { .. }
        | Op::BoundaryCall { .. }
        | Op::PortWrite { .. }
        | Op::RegisterAccess { .. }
        | Op::IeeeFloatConstant { .. }
        | Op::FloatResultPolicy { .. }
        | Op::IeeeFloatCompare { .. }
        | Op::ScalarRepresentationView { .. }
        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
        | Op::BooleanStructuralField { .. }
        | Op::ScalarStructuralField { .. }
        | Op::IntegerExactCast { .. }
        | Op::ExactIntegerShiftLeft { .. }
        | Op::ExactIntegerShiftRight { .. }
        | Op::ExactIntegerAdd { .. }
        | Op::ExactIntegerSubtract { .. }
        | Op::ExactIntegerMultiply { .. }
        | Op::ExactIntegerDivide { .. }
        | Op::ExactIntegerRemainder { .. }
        | Op::WrappingIntegerDivide { .. }
        | Op::WrappingIntegerRemainder { .. }
        | Op::SaturatingIntegerDivide { .. }
        | Op::SaturatingIntegerRemainder { .. }
        | Op::TrappingInteger { .. }
        | Op::AtomicAccess { .. }
        | Op::AtomicFence { .. } => return None,
    })
}

/// Deduplicates identical pure, check-free scalar expressions across the
/// dominator tree by forwarding dominated duplicates to the dominating value.
/// Bare constants stay block-local so live ranges do not stretch across loops.
fn number_global_values(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    let mut const_operands: IdTable<ValueId, Option<GvnOperand>> = tables.values.map(|_, _| None);
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO {
                continue;
            }
            let literal = match operation.kind {
                OperationKind::BooleanConstant { value } => Some(GvnOperand::Bool(value)),
                OperationKind::IntegerConstant { value } => {
                    Some(GvnOperand::Int(result.scalar_type, value))
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => None,
            };
            if let (Some(literal), Some(slot)) = (literal, const_operands.get_mut(result.id)) {
                *slot = Some(literal);
            }
        }
    }

    enum CseSlot {
        Empty,
        Tombstone,
        Occupied((PureExprKey, QualifiedScalarType), ValueId),
    }

    #[derive(Default)]
    struct CseMap {
        slots: Vec<CseSlot>, // Power-of-two open-addressed table (empty until first insert).
        dirty_slots: Vec<usize>, // Indices of non-`Empty` slots so `clear()` touches only written slots.
        len: usize,              // Live `Occupied` entries.
        used: usize,             // `Occupied` + `Tombstone` entries; triggers `grow()` at 70% load.
    }

    impl CseMap {
        fn hash_key(key: &(PureExprKey, QualifiedScalarType)) -> usize {
            use std::hash::BuildHasher;
            arena::BuildIndexHasher.hash_one(key) as usize
        }

        fn grow(&mut self) {
            // Double only when live entries fill >= 50% of slots; otherwise rehash
            // at the same capacity to purge accumulated tombstones without growing.
            let target = if self.slots.is_empty() {
                8
            } else if (self.len + 1) * 10 >= self.slots.len() * 5 {
                self.slots.len() * 2
            } else {
                self.slots.len()
            };
            let mut next = Vec::with_capacity(target);
            next.resize_with(target, || CseSlot::Empty);
            self.dirty_slots.clear();
            let mask = target - 1;
            let mut count = 0;
            for entry in self.slots.drain(..) {
                if let CseSlot::Occupied(key, value) = entry {
                    let mut slot = Self::hash_key(&key) & mask;
                    while matches!(next[slot], CseSlot::Occupied(..)) {
                        slot = (slot + 1) & mask;
                    }
                    next[slot] = CseSlot::Occupied(key, value);
                    self.dirty_slots.push(slot);
                    count += 1;
                }
            }
            self.slots = next;
            self.len = count;
            self.used = count;
        }

        fn clear(&mut self) {
            if self.used > 0 {
                for slot in self.dirty_slots.drain(..) {
                    self.slots[slot] = CseSlot::Empty;
                }
                self.len = 0;
                self.used = 0;
            }
        }

        fn get(&self, key: &(PureExprKey, QualifiedScalarType)) -> Option<&ValueId> {
            if self.len == 0 {
                return None;
            }
            let mask = self.slots.len() - 1;
            let mut slot = Self::hash_key(key) & mask;
            loop {
                match &self.slots[slot] {
                    CseSlot::Occupied(existing, value) if existing == key => return Some(value),
                    CseSlot::Occupied(..) | CseSlot::Tombstone => slot = (slot + 1) & mask,
                    CseSlot::Empty => return None,
                }
            }
        }

        fn insert(&mut self, key: (PureExprKey, QualifiedScalarType), value: ValueId) {
            if self.slots.is_empty() || (self.used + 1) * 10 >= self.slots.len() * 7 {
                self.grow();
            }
            let mask = self.slots.len() - 1;
            let mut slot = Self::hash_key(&key) & mask;
            let mut first_tombstone = None;
            loop {
                match &mut self.slots[slot] {
                    CseSlot::Occupied(existing, existing_value) if existing == &key => {
                        *existing_value = value;
                        return;
                    }
                    CseSlot::Occupied(..) => slot = (slot + 1) & mask,
                    CseSlot::Tombstone => {
                        if first_tombstone.is_none() {
                            first_tombstone = Some(slot);
                        }
                        slot = (slot + 1) & mask;
                    }
                    CseSlot::Empty => {
                        let target = first_tombstone.unwrap_or(slot);
                        if first_tombstone.is_none() {
                            self.used += 1;
                            self.dirty_slots.push(target);
                        }
                        self.slots[target] = CseSlot::Occupied(key, value);
                        self.len += 1;
                        return;
                    }
                }
            }
        }

        fn remove(&mut self, key: &(PureExprKey, QualifiedScalarType)) {
            if self.len == 0 {
                return;
            }
            let mask = self.slots.len() - 1;
            let mut slot = Self::hash_key(key) & mask;
            loop {
                match &self.slots[slot] {
                    CseSlot::Occupied(existing, _) if existing == key => {
                        self.slots[slot] = CseSlot::Tombstone;
                        self.len -= 1;
                        return;
                    }
                    CseSlot::Occupied(..) | CseSlot::Tombstone => slot = (slot + 1) & mask,
                    CseSlot::Empty => return,
                }
            }
        }
    }

    let mut aliases: IdTable<ValueId, Option<ValueId>> = tables.values.map(|_, _| None);
    let mut has_aliases = false;
    let mut seen = CseMap::default();
    let mut local_consts = CseMap::default();
    let mut inserted: Vec<(PureExprKey, QualifiedScalarType)> = Vec::new();

    let process_block = |block: &Block,
                         seen: &mut CseMap,
                         local_consts: &mut CseMap,
                         inserted: &mut Vec<(PureExprKey, QualifiedScalarType)>,
                         aliases: &mut IdTable<ValueId, Option<ValueId>>,
                         has_aliases: &mut bool| {
        local_consts.clear();
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO {
                continue;
            }
            let Some(key) = pure_expr_key(&operation.kind, |id| {
                let resolved = resolve_alias(id, aliases);
                const_operands
                    .get(resolved)
                    .copied()
                    .flatten()
                    .unwrap_or(GvnOperand::Value(resolved))
            }) else {
                continue;
            };
            let entry = (key, result.value_type());
            if key.is_constant() {
                if let Some(&earlier) = local_consts.get(&entry) {
                    if !protected.contains(result.id)
                        && let Some(slot) = aliases.get_mut(result.id)
                    {
                        *slot = Some(earlier);
                        *has_aliases = true;
                    }
                } else {
                    local_consts.insert(entry, result.id);
                }
            } else if let Some(&earlier) = seen.get(&entry) {
                if !protected.contains(result.id)
                    && let Some(slot) = aliases.get_mut(result.id)
                {
                    *slot = Some(earlier);
                    *has_aliases = true;
                }
            } else {
                seen.insert(entry, result.id);
                inserted.push(entry);
            }
        }
    };

    if let Ok(graph) = crate::Graph::new(machine.id, machine, tables) {
        let block_count = machine.blocks.len();
        let mut child_counts = vec![0usize; block_count];
        let mut dom_edges: Vec<(usize, BlockId)> = Vec::with_capacity(block_count);
        for block in &machine.blocks {
            if block.id == machine.entry {
                continue;
            }
            if let Ok(Some(idom)) = graph.immediate_dominator(block.id) {
                let parent_slot = block_index(idom);
                child_counts[parent_slot] += 1;
                dom_edges.push((parent_slot, block.id));
            }
        }
        let mut dom_child_offsets = Vec::with_capacity(block_count + 1);
        let mut total_children = 0usize;
        dom_child_offsets.push(0);
        for &count in &child_counts {
            total_children += count;
            dom_child_offsets.push(total_children);
        }
        let mut dom_child_blocks = vec![machine.entry; total_children];
        child_counts.copy_from_slice(&dom_child_offsets[..block_count]);
        for (parent_slot, child_block) in dom_edges {
            let cursor = child_counts[parent_slot];
            dom_child_blocks[cursor] = child_block;
            child_counts[parent_slot] = cursor + 1;
        }
        enum Visit {
            Enter(BlockId),
            Leave(usize),
        }
        let mut stack = vec![Visit::Enter(machine.entry)];
        while let Some(step) = stack.pop() {
            match step {
                Visit::Enter(block_id) => {
                    let mark = inserted.len();
                    stack.push(Visit::Leave(mark));
                    let slot = block_index(block_id);
                    process_block(
                        &machine.blocks[slot],
                        &mut seen,
                        &mut local_consts,
                        &mut inserted,
                        &mut aliases,
                        &mut has_aliases,
                    );
                    for &child in dom_child_blocks
                        [dom_child_offsets[slot]..dom_child_offsets[slot + 1]]
                        .iter()
                        .rev()
                    {
                        stack.push(Visit::Enter(child));
                    }
                }
                Visit::Leave(mark) => {
                    while inserted.len() > mark {
                        if let Some(entry) = inserted.pop() {
                            seen.remove(&entry);
                        }
                    }
                }
            }
        }
    } else {
        for block in &machine.blocks {
            seen.clear();
            inserted.clear();
            process_block(
                block,
                &mut seen,
                &mut local_consts,
                &mut inserted,
                &mut aliases,
                &mut has_aliases,
            );
        }
    }
    apply_substitutions(machine, &aliases, has_aliases);
}

fn is_dead_eliminable_pure_scalar(kind: &OperationKind) -> bool {
    pure_expr_key(kind, GvnOperand::Value).is_some()
        && !matches!(
            kind,
            OperationKind::BooleanConstant { .. } | OperationKind::IntegerConstant { .. }
        )
}

/// Replaces unused pure, check-free, non-constant scalar ops with a zero
/// constant of the same type (to fixed point) in O(Ops) via a use-count
/// worklist, preserving `ValueId` and source sites.
fn eliminate_dead_pure_scalars(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    let mut use_counts: IdTable<ValueId, u32> =
        tables.values.map(|id, _| u32::from(protected.contains(id)));
    let mut eliminable_defs: IdTable<ValueId, Option<(usize, usize)>> =
        tables.values.map(|_, _| None);

    for (block_position, block) in machine.blocks.iter_mut().enumerate() {
        for (operation_position, operation) in block.operations.iter_mut().enumerate() {
            operation.kind.map_scalar_uses(&mut |id| {
                if let Some(count) = use_counts.get_mut(id) {
                    *count = count.saturating_add(1);
                }
                id
            });
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications == ScalarQualificationSetId::ZERO
                && is_dead_eliminable_pure_scalar(&operation.kind)
                && zero_constant(result.scalar_type).is_some()
                && let Some(slot) = eliminable_defs.get_mut(result.id)
            {
                *slot = Some((block_position, operation_position));
            }
        }
        block.terminator.map_scalar_uses(&mut |id| {
            if let Some(count) = use_counts.get_mut(id) {
                *count = count.saturating_add(1);
            }
            id
        });
    }

    let mut worklist = Vec::new();
    for (value_id, def_site) in eliminable_defs.iter() {
        if def_site.is_some() && use_counts.get(value_id).copied().unwrap_or(0) == 0 {
            worklist.push(value_id);
        }
    }

    while let Some(value_id) = worklist.pop() {
        let Some((block_position, operation_position)) =
            eliminable_defs.get_mut(value_id).and_then(Option::take)
        else {
            continue;
        };
        let operation = &mut machine.blocks[block_position].operations[operation_position];
        let Some(result) = operation.result.scalar() else {
            continue;
        };
        let Some(replacement) = zero_constant(result.scalar_type) else {
            continue;
        };
        operation.kind.map_scalar_uses(&mut |operand_id| {
            if let Some(count) = use_counts.get_mut(operand_id)
                && *count > 0
            {
                *count -= 1;
                if *count == 0 && eliminable_defs.get(operand_id).copied().flatten().is_some() {
                    worklist.push(operand_id);
                }
            }
            operand_id
        });
        operation.kind = replacement;
    }
}

/// Simplifies tautological self-comparisons, self-cancellations, absorbing
/// constants (`x & 0`, `x *% 0`, `x | ~0`), and negated total-order integer
/// comparisons (`!(a < b) -> b <= a`, `!(a <= b) -> b < a`) on pure,
/// check-free scalar ops while keeping value IDs intact.
fn elide_proof_checks(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    let protected = protected_values(machine, tables, scalar_qualifications);
    let mut int_consts: IdTable<ValueId, Option<IntegerValue>> = tables.values.map(|_, _| None);
    let mut bool_consts: IdTable<ValueId, Option<bool>> = tables.values.map(|_, _| None);
    let mut int_ord_defs: IdTable<ValueId, Option<(bool, ValueId, ValueId)>> =
        tables.values.map(|_, _| None);
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            match operation.kind {
                OperationKind::IntegerConstant { value } => {
                    if let Some(slot) = int_consts.get_mut(result.id) {
                        *slot = Some(value);
                    }
                }
                OperationKind::BooleanConstant { value } => {
                    if let Some(slot) = bool_consts.get_mut(result.id) {
                        *slot = Some(value);
                    }
                }
                OperationKind::IntegerLessThan { left, right } => {
                    if let Some(slot) = int_ord_defs.get_mut(result.id) {
                        *slot = Some((true, left, right));
                    }
                }
                OperationKind::IntegerLessOrEqual { left, right } => {
                    if let Some(slot) = int_ord_defs.get_mut(result.id) {
                        *slot = Some((false, left, right));
                    }
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => {}
            }
        }
    }
    for block in &mut machine.blocks {
        for operation in &mut block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if result.qualifications != ScalarQualificationSetId::ZERO
                || protected.contains(result.id)
            {
                continue;
            }
            let replacement = match operation.kind {
                OperationKind::BooleanEqual { left, right } if left == right => {
                    Some(OperationKind::BooleanConstant { value: true })
                }
                OperationKind::BooleanEqual { left, right } => {
                    let negated_operand =
                        if bool_consts.get(right).copied().flatten() == Some(false) {
                            Some(left)
                        } else if bool_consts.get(left).copied().flatten() == Some(false) {
                            Some(right)
                        } else {
                            None
                        };
                    negated_operand.map(|operand| {
                        match int_ord_defs.get(operand).copied().flatten() {
                            Some((true, a, b)) => {
                                OperationKind::IntegerLessOrEqual { left: b, right: a }
                            }
                            Some((false, a, b)) => {
                                OperationKind::IntegerLessThan { left: b, right: a }
                            }
                            None => OperationKind::BooleanNot { operand },
                        }
                    })
                }
                OperationKind::IntegerEqual { left, right }
                | OperationKind::IntegerLessOrEqual { left, right }
                    if left == right =>
                {
                    Some(OperationKind::BooleanConstant { value: true })
                }
                OperationKind::IntegerLessThan { left, right } if left == right => {
                    Some(OperationKind::BooleanConstant { value: false })
                }
                OperationKind::BooleanNot { operand } => {
                    match int_ord_defs.get(operand).copied().flatten() {
                        Some((true, left, right)) => Some(OperationKind::IntegerLessOrEqual {
                            left: right,
                            right: left,
                        }),
                        Some((false, left, right)) => Some(OperationKind::IntegerLessThan {
                            left: right,
                            right: left,
                        }),
                        None => None,
                    }
                }
                OperationKind::WrappingIntegerSubtract { left, right }
                | OperationKind::SaturatingIntegerSubtract { left, right }
                | OperationKind::IntegerBitwiseXor { left, right }
                    if left == right =>
                {
                    zero_constant(result.scalar_type)
                }
                OperationKind::IntegerBitwiseAnd { left, right }
                | OperationKind::WrappingIntegerMultiply { left, right }
                | OperationKind::SaturatingIntegerMultiply { left, right }
                    if int_consts
                        .get(left)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero)
                        || int_consts
                            .get(right)
                            .copied()
                            .flatten()
                            .is_some_and(is_int_zero) =>
                {
                    zero_constant(result.scalar_type)
                }
                OperationKind::WrappingIntegerShiftLeft { value, .. }
                | OperationKind::WrappingIntegerShiftRight { value, .. }
                    if int_consts
                        .get(value)
                        .copied()
                        .flatten()
                        .is_some_and(is_int_zero) =>
                {
                    zero_constant(result.scalar_type)
                }
                OperationKind::IntegerBitwiseOr { left, right } => {
                    all_ones_value(result.scalar_type).and_then(|all_ones| {
                        (int_consts.get(left).copied().flatten() == Some(all_ones)
                            || int_consts.get(right).copied().flatten() == Some(all_ones))
                        .then_some(OperationKind::IntegerConstant { value: all_ones })
                    })
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::BooleanStructuralField { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::AtomicFence { .. } => None,
            };
            if let Some(replacement) = replacement {
                operation.kind = replacement;
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScalarDefSite {
    MachineEntry,
    Block(BlockId),
}

struct NaturalLoop {
    header: BlockId,        // Unique loop entry dominating every block in `blocks`.
    preheader: BlockId,     // Unique outside predecessor of `header` that dominates `header`.
    header_depth: usize, // Dominator-tree depth; sorted descending so inner loops hoist before outer loops.
    blocks: IdSet<BlockId>, // All blocks belonging to this reducible natural loop.
}

fn hoistable_pure_scalar_operands(kind: &OperationKind) -> Option<(bool, [Option<ValueId>; 2])> {
    use OperationKind as Op;
    Some(match *kind {
        Op::BooleanConstant { .. } | Op::IntegerConstant { .. } => (true, [None, None]),
        Op::BooleanNot { operand }
        | Op::IntegerBitwiseNot { operand }
        | Op::IntegerBitOp { operand, .. }
        | Op::IntegerWiden { operand }
        | Op::ScalarRepresentationView {
            operand,
            landing_obligation: None,
        } => (false, [Some(operand), None]),
        Op::BooleanEqual { left, right }
        | Op::IntegerEqual { left, right }
        | Op::IntegerLessThan { left, right }
        | Op::IntegerLessOrEqual { left, right }
        | Op::IntegerBitwiseAnd { left, right }
        | Op::IntegerBitwiseOr { left, right }
        | Op::IntegerBitwiseXor { left, right }
        | Op::WrappingIntegerAdd { left, right }
        | Op::WrappingIntegerSubtract { left, right }
        | Op::WrappingIntegerMultiply { left, right }
        | Op::SaturatingIntegerAdd { left, right }
        | Op::SaturatingIntegerSubtract { left, right }
        | Op::SaturatingIntegerMultiply { left, right } => (false, [Some(left), Some(right)]),
        Op::WrappingIntegerShiftLeft { value, count }
        | Op::WrappingIntegerShiftRight { value, count } => (false, [Some(value), Some(count)]),
        Op::CpuSupports { .. }
        | Op::ActivateTaskRegister { .. }
        | Op::PackedIntegerUnary { .. }
        | Op::PackedIntegerBinary { .. }
        | Op::PackedIntegerTernary { .. }
        | Op::PackedFloatUnary { .. }
        | Op::PackedFloatBinary { .. }
        | Op::PackedFloatTernary { .. }
        | Op::ReadTaskRegister { .. }
        | Op::ReloadSegmentDescriptors { .. }
        | Op::ReadSegmentSelector { .. }
        | Op::ReadScalarApplication { .. }
        | Op::EstablishNativeCodeLayout { .. }
        | Op::MachineAddress { .. }
        | Op::BorrowAt { .. }
        | Op::UpgradeMutability { .. }
        | Op::StorageAddress { .. }
        | Op::StorageAlignment { .. }
        | Op::FixedArrayLength { .. }
        | Op::GlobalDescriptorTable { .. }
        | Op::FxState { .. }
        | Op::EstablishAccessReference { .. }
        | Op::EstablishReference { .. }
        | Op::ReleaseReference { .. }
        | Op::EstablishScalarArray { .. }
        | Op::EstablishActivationClaim { .. }
        | Op::ReleaseActivationClaim { .. }
        | Op::SplitActivationClaim { .. }
        | Op::MergeActivationClaim { .. }
        | Op::EstablishStructuralArray { .. }
        | Op::EstablishZeroedStructural { .. }
        | Op::EstablishStructuralLocal { .. }
        | Op::EstablishPrimitiveLocal { .. }
        | Op::PrimitiveScalarRead { .. }
        | Op::StructuralByteSequenceFieldLength { .. }
        | Op::StructuralByteSequenceFieldByteStore { .. }
        | Op::WriteOnlyPrimitiveStore { .. }
        | Op::ByteSequenceStore { .. }
        | Op::StructuralByteSequenceFieldStore { .. }
        | Op::StructuralByteViewFieldStore { .. }
        | Op::StructuralByteSequenceFieldRead { .. }
        | Op::StructuralScalarFieldStore { .. }
        | Op::MoveStructuralField { .. }
        | Op::StoreStructuralField { .. }
        | Op::EstablishScalarCase { .. }
        | Op::EstablishStructuralCase { .. }
        | Op::StructuralCaseMembership { .. }
        | Op::MoveStructuralValue { .. }
        | Op::DecomposeStructuralValue { .. }
        | Op::TransformContent { .. }
        | Op::StructuralLeafCopy { .. }
        | Op::StructuralCaseLeafCopy { .. }
        | Op::EstablishByteSequenceConcatenation { .. }
        | Op::EstablishByteSequenceLiteral { .. }
        | Op::ByteSequenceLength { .. }
        | Op::ByteSequenceRead { .. }
        | Op::ByteSequenceWrite { .. }
        | Op::ByteSequenceSubslice { .. }
        | Op::ByteSequencePredicate { .. }
        | Op::ByteSequenceEqual { .. }
        | Op::EstablishElementView { .. }
        | Op::EstablishMutableElementView { .. }
        | Op::ElementViewLength { .. }
        | Op::ElementViewRead { .. }
        | Op::ElementViewSubslice { .. }
        | Op::ElementViewFixedArray { .. }
        | Op::ElementViewWrite { .. }
        | Op::EstablishTrivialAffineLocal { .. }
        | Op::EstablishRecord { .. }
        | Op::SelectMachine { .. }
        | Op::CallMachine { .. }
        | Op::Call { .. }
        | Op::CallUnit { .. }
        | Op::CallStructuralScalar { .. }
        | Op::CallStructural { .. }
        | Op::CallStructuralWithScalarArguments { .. }
        | Op::BoundaryCall { .. }
        | Op::PortWrite { .. }
        | Op::RegisterAccess { .. }
        | Op::IeeeFloatConstant { .. }
        | Op::FloatResultPolicy { .. }
        | Op::IeeeFloatCompare { .. }
        | Op::ScalarRepresentationView { .. }
        | Op::NearestIeeeFloatFusedMultiplyAdd { .. }
        | Op::BooleanStructuralField { .. }
        | Op::ScalarStructuralField { .. }
        | Op::IntegerExactCast { .. }
        | Op::ExactIntegerShiftLeft { .. }
        | Op::ExactIntegerShiftRight { .. }
        | Op::ExactIntegerAdd { .. }
        | Op::ExactIntegerSubtract { .. }
        | Op::ExactIntegerMultiply { .. }
        | Op::ExactIntegerDivide { .. }
        | Op::ExactIntegerRemainder { .. }
        | Op::WrappingIntegerDivide { .. }
        | Op::WrappingIntegerRemainder { .. }
        | Op::SaturatingIntegerDivide { .. }
        | Op::SaturatingIntegerRemainder { .. }
        | Op::TrappingInteger { .. }
        | Op::AtomicAccess { .. }
        | Op::AtomicFence { .. } => return None,
    })
}

struct HoistProtections {
    /// Operations pinned in place (proof checks, storage boundaries, or facts
    /// with loop-local premises).
    pinned_ops: IdSet<OperationId>,
    /// Operations with `OperationSemantics` in `tables.knowledge`; safe to move
    /// intact, but rewriting an operand via a loop alias would break the fact.
    semantics_ops: IdSet<OperationId>,
}

fn hoist_protections(tables: &MachineTables) -> HoistProtections {
    let mut pinned_ops = IdSet::default();
    let mut semantics_ops = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ProgramPoint::AfterOperation(operation) = row.created_at {
            pinned_ops.insert(operation);
        }
    }
    for (_, row) in tables.knowledge.iter() {
        let is_unconditional_op_semantics = matches!(
            (row.available_from, row.justification),
            (
                ProgramPoint::AfterOperation(available),
                Justification::OperationSemantics(justified),
            ) if available == justified && row.premises.is_empty()
        );
        if is_unconditional_op_semantics {
            if let Justification::OperationSemantics(operation) = row.justification {
                semantics_ops.insert(operation);
            }
        } else {
            if let ProgramPoint::AfterOperation(operation) = row.available_from {
                pinned_ops.insert(operation);
            }
            if let Justification::OperationSemantics(operation) = row.justification {
                pinned_ops.insert(operation);
            }
        }
    }
    for (_, row) in tables.values.iter() {
        match row.origin {
            ValueOrigin::StorageContent {
                after: Some(operation),
                ..
            }
            | ValueOrigin::StorageCase {
                after: Some(operation),
                ..
            } => {
                pinned_ops.insert(operation);
            }
            ValueOrigin::MachineParameter { .. }
            | ValueOrigin::MachineResult
            | ValueOrigin::BlockParameter { .. }
            | ValueOrigin::Operation(_)
            | ValueOrigin::StorageContent { .. }
            | ValueOrigin::StorageCase { .. } => {}
        }
    }
    HoistProtections {
        pinned_ops,
        semantics_ops,
    }
}

fn natural_loops(machine: &TerminalMachine, graph: &crate::Graph) -> Vec<NaturalLoop> {
    let mut back_edges: Vec<(usize, BlockId)> = Vec::new();
    for block in &machine.blocks {
        let Ok(latch_dom) = graph.dominance_of(block.id) else {
            continue;
        };
        for target in block.terminator.successor_targets() {
            if let Ok(header_dom) = graph.dominance_of(target)
                && header_dom.dominates(latch_dom)
            {
                back_edges.push((block_index(target), block.id));
            }
        }
    }
    if back_edges.is_empty() {
        return Vec::new();
    }
    if back_edges.len() > 1 && !back_edges.is_sorted_by_key(|&(header_slot, _)| header_slot) {
        back_edges.sort_by_key(|&(header_slot, _)| header_slot);
    }

    let mut loops = Vec::new();
    let mut run_start = 0usize;
    while run_start < back_edges.len() {
        let header_slot = back_edges[run_start].0;
        let mut run_end = run_start + 1;
        while run_end < back_edges.len() && back_edges[run_end].0 == header_slot {
            run_end += 1;
        }
        let latches = &back_edges[run_start..run_end];
        run_start = run_end;
        let header = machine.blocks[header_slot].id;
        if header == machine.entry {
            continue;
        }
        let Ok(header_dom) = graph.dominance_of(header) else {
            continue;
        };
        let mut blocks = IdSet::default();
        blocks.insert(header);
        let mut worklist = Vec::new();
        for &(_, latch) in latches {
            if blocks.insert(latch) {
                worklist.push(latch);
            }
        }
        while let Some(current) = worklist.pop() {
            let Ok(preds) = graph.predecessors(current) else {
                continue;
            };
            for &pred in preds {
                if blocks.insert(pred) {
                    worklist.push(pred);
                }
            }
        }
        let reducible = machine.blocks.iter().all(|block| {
            !blocks.contains(block.id)
                || graph
                    .dominance_of(block.id)
                    .is_ok_and(|dom| header_dom.dominates(dom))
        });
        if !reducible {
            continue;
        }
        let Ok(header_preds) = graph.predecessors(header) else {
            continue;
        };
        let mut outside_preheader: Option<BlockId> = None;
        let mut unique_preheader = true;
        for &pred in header_preds {
            if blocks.contains(pred) {
                continue;
            }
            match outside_preheader {
                None => outside_preheader = Some(pred),
                Some(existing) if existing == pred => {}
                Some(_) => {
                    unique_preheader = false;
                    break;
                }
            }
        }
        let Some(preheader) = outside_preheader.filter(|_| unique_preheader) else {
            continue;
        };
        if !graph
            .dominance_of(preheader)
            .is_ok_and(|pred_dom| pred_dom.dominates(header_dom))
        {
            continue;
        }
        loops.push(NaturalLoop {
            header,
            preheader,
            header_depth: header_dom.depth(),
            blocks,
        });
    }

    if loops.len() > 1
        && !loops.is_sorted_by_key(|natural_loop| {
            (Reverse(natural_loop.header_depth), natural_loop.header)
        })
    {
        loops.sort_unstable_by_key(|natural_loop| {
            (Reverse(natural_loop.header_depth), natural_loop.header)
        });
    }
    loops
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ParamSource {
    Unseen,
    Outside(ValueId),
    Varying,
}

impl ParamSource {
    fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unseen, value) | (value, Self::Unseen) => value,
            (Self::Outside(left), Self::Outside(right)) if left == right => Self::Outside(left),
            _ => Self::Varying,
        }
    }
}

// Flat CSR table of scalar arguments arriving at each block across all predecessor edges.
struct FlatIncomingArgs {
    block_arrival_offsets: Vec<usize>, // Length `block_count + 1`; slices into `arrival_arg_spans`.
    arrival_arg_spans: Vec<(usize, usize)>, // Half-open `(start, end)` ranges into `arg_values`.
    arg_values: Vec<ValueId>, // Concatenated scalar argument lists for every incoming edge.
}

impl FlatIncomingArgs {
    fn from_machine(machine: &TerminalMachine) -> Self {
        let block_count = machine.blocks.len();
        let mut arrival_counts = vec![0usize; block_count];
        let mut raw_arrivals: Vec<(usize, usize, usize)> = Vec::new();
        let mut arg_values: Vec<ValueId> = Vec::new();
        let mut seen_targets = IdSet::default();
        for block in &machine.blocks {
            seen_targets.clear();
            for target in block.terminator.successor_targets() {
                if !seen_targets.insert(target) {
                    continue;
                }
                let target_slot = block_index(target);
                if machine.blocks[target_slot].parameters.is_empty() {
                    continue;
                }
                for args in block.terminator.scalar_arguments_to(target) {
                    let arg_start = arg_values.len();
                    arg_values.extend_from_slice(args);
                    arrival_counts[target_slot] += 1;
                    raw_arrivals.push((target_slot, arg_start, arg_values.len()));
                }
            }
        }
        let mut block_arrival_offsets = Vec::with_capacity(block_count + 1);
        let mut total_arrivals = 0usize;
        block_arrival_offsets.push(0);
        for &count in &arrival_counts {
            total_arrivals += count;
            block_arrival_offsets.push(total_arrivals);
        }
        let mut arrival_arg_spans = vec![(0usize, 0usize); total_arrivals];
        arrival_counts.copy_from_slice(&block_arrival_offsets[..block_count]);
        for (target_slot, arg_start, arg_end) in raw_arrivals {
            let cursor = arrival_counts[target_slot];
            arrival_arg_spans[cursor] = (arg_start, arg_end);
            arrival_counts[target_slot] = cursor + 1;
        }
        Self {
            block_arrival_offsets,
            arrival_arg_spans,
            arg_values,
        }
    }

    fn arrival_count(&self, block_slot: usize) -> usize {
        self.block_arrival_offsets[block_slot + 1] - self.block_arrival_offsets[block_slot]
    }

    fn arrivals(&self, block_slot: usize) -> impl Iterator<Item = &[ValueId]> {
        let start = self.block_arrival_offsets[block_slot];
        let end = self.block_arrival_offsets[block_slot + 1];
        self.arrival_arg_spans[start..end]
            .iter()
            .map(|&(arg_start, arg_end)| &self.arg_values[arg_start..arg_end])
    }
}

fn solve_loop_param_sources_worklist(
    param_states: &mut [ParamSource],
    dep_edges: &mut Vec<(usize, usize)>,
) {
    let param_count = param_states.len();
    if param_count == 0 || dep_edges.is_empty() {
        return;
    }
    dep_edges.sort_unstable();
    dep_edges.dedup();
    let mut offsets = vec![0usize; param_count + 1];
    for &(source_param, _) in dep_edges.iter() {
        offsets[source_param + 1] += 1;
    }
    for param_index in 0..param_count {
        offsets[param_index + 1] += offsets[param_index];
    }
    let targets: Vec<usize> = dep_edges
        .iter()
        .map(|&(_, target_param)| target_param)
        .collect();

    let mut in_worklist = vec![false; param_count];
    let mut worklist = Vec::with_capacity(param_count);
    for (param_index, &state) in param_states.iter().enumerate() {
        if state != ParamSource::Unseen {
            in_worklist[param_index] = true;
            worklist.push(param_index);
        }
    }
    while let Some(source_param) = worklist.pop() {
        in_worklist[source_param] = false;
        let source_state = param_states[source_param];
        let start = offsets[source_param];
        let end = offsets[source_param + 1];
        for &target_param in &targets[start..end] {
            let next = param_states[target_param].join(source_state);
            if next != param_states[target_param] {
                param_states[target_param] = next;
                if !in_worklist[target_param] {
                    in_worklist[target_param] = true;
                    worklist.push(target_param);
                }
            }
        }
    }
}

/// Resolve loop-local block parameters that always carry the same outside
/// dominating value on every arrival into and within `natural_loop`.
fn loop_invariant_block_parameters(
    machine: &TerminalMachine,
    tables: &MachineTables,
    graph: &crate::Graph,
    natural_loop: &NaturalLoop,
    incoming_args: &FlatIncomingArgs,
    outside_invariant: &IdSet<ValueId>,
    value_types: &IdTable<ValueId, Option<QualifiedScalarType>>,
) -> (IdTable<ValueId, Option<ValueId>>, bool) {
    let mut param_slot_by_id: IdTable<ValueId, Option<usize>> = tables.values.map(|_, _| None);
    let mut param_entries: Vec<(BlockId, usize, ValueId, QualifiedScalarType)> = Vec::new();
    for block in &machine.blocks {
        if !natural_loop.blocks.contains(block.id) || block.parameters.is_empty() {
            continue;
        }
        for (position, formal) in block.parameters.iter().enumerate() {
            let param_index = param_entries.len();
            if let Some(slot) = param_slot_by_id.get_mut(formal.id) {
                *slot = Some(param_index);
                param_entries.push((block.id, position, formal.id, formal.value_type()));
            }
        }
    }
    let mut resolved: IdTable<ValueId, Option<ValueId>> = tables.values.map(|_, _| None);
    if param_entries.is_empty() {
        return (resolved, false);
    }

    let mut param_states = vec![ParamSource::Unseen; param_entries.len()];
    let mut dep_edges: Vec<(usize, usize)> = Vec::new();
    for (param_index, &(block_id, position, formal_id, _)) in param_entries.iter().enumerate() {
        let block_slot = block_index(block_id);
        let arrival_count = incoming_args.arrival_count(block_slot);
        let expected_preds = graph.predecessors(block_id).map(|p| p.len()).unwrap_or(0);
        let complete_arrivals = arrival_count > 0 && arrival_count == expected_preds;
        if !complete_arrivals {
            param_states[param_index] = ParamSource::Varying;
            continue;
        }
        let mut base = ParamSource::Unseen;
        for args in incoming_args.arrivals(block_slot) {
            let Some(&arg) = args.get(position) else {
                base = ParamSource::Varying;
                break;
            };
            if arg == formal_id {
                continue;
            }
            if outside_invariant.contains(arg) {
                base = base.join(ParamSource::Outside(arg));
                if base == ParamSource::Varying {
                    break;
                }
            } else if let Some(dep_param) = param_slot_by_id.get(arg).copied().flatten() {
                dep_edges.push((dep_param, param_index));
            } else {
                base = ParamSource::Varying;
                break;
            }
        }
        param_states[param_index] = base;
    }

    solve_loop_param_sources_worklist(&mut param_states, &mut dep_edges);

    let mut has_resolved = false;
    for (param_index, &(_, _, formal_id, formal_type)) in param_entries.iter().enumerate() {
        if let ParamSource::Outside(source) = param_states[param_index]
            && value_types.get(source).copied().flatten() == Some(formal_type)
            && let Some(slot) = resolved.get_mut(formal_id)
        {
            *slot = Some(source);
            has_resolved = true;
        }
    }
    (resolved, has_resolved)
}

/// Hoists pure, non-trapping, check-free loop-invariant scalar ops to the
/// loop's unique preheader; bare constants stay unless used by a hoisted op.
fn hoist_loop_invariant_scalars(
    machine: &mut TerminalMachine,
    tables: &MachineTables,
    scalar_qualifications: &terminal_psi::ScalarQualificationCatalog,
) {
    if machine.blocks.len() < 2 {
        return;
    }
    let Ok(graph) = crate::Graph::new(machine.id, machine, tables) else {
        return;
    };
    let loops = natural_loops(machine, &graph);
    if loops.is_empty() {
        return;
    }
    let Ok(rpo) = graph.reverse_postorder() else {
        return;
    };
    let protected_vals = protected_values(machine, tables, scalar_qualifications);
    let protections = hoist_protections(tables);

    let mut value_defs: IdTable<ValueId, Option<ScalarDefSite>> = tables.values.map(|_, _| None);
    let mut value_types: IdTable<ValueId, Option<QualifiedScalarType>> =
        tables.values.map(|_, _| None);
    for parameter in &machine.parameters {
        if let Some(slot) = value_defs.get_mut(parameter.id) {
            *slot = Some(ScalarDefSite::MachineEntry);
        }
        if let Some(slot) = value_types.get_mut(parameter.id) {
            *slot = Some(parameter.value_type());
        }
    }
    for block in &machine.blocks {
        for parameter in &block.parameters {
            if let Some(slot) = value_defs.get_mut(parameter.id) {
                *slot = Some(ScalarDefSite::Block(block.id));
            }
            if let Some(slot) = value_types.get_mut(parameter.id) {
                *slot = Some(parameter.value_type());
            }
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar() {
                if let Some(slot) = value_defs.get_mut(result.id) {
                    *slot = Some(ScalarDefSite::Block(block.id));
                }
                if let Some(slot) = value_types.get_mut(result.id) {
                    *slot = Some(result.value_type());
                }
            }
        }
    }

    let incoming_args = FlatIncomingArgs::from_machine(machine);

    for natural_loop in loops {
        let preheader = natural_loop.preheader;
        let Ok(preheader_dom) = graph.dominance_of(preheader) else {
            continue;
        };
        let mut outside_invariant = IdSet::default();
        for (value_id, def_site) in value_defs.iter() {
            let dominates_preheader = match *def_site {
                Some(ScalarDefSite::MachineEntry) => true,
                Some(ScalarDefSite::Block(def_block)) => {
                    !natural_loop.blocks.contains(def_block)
                        && graph
                            .dominance_of(def_block)
                            .is_ok_and(|dom| dom.dominates(preheader_dom))
                }
                None => false,
            };
            if dominates_preheader {
                outside_invariant.insert(value_id);
            }
        }

        let (param_aliases, has_param_aliases) = loop_invariant_block_parameters(
            machine,
            tables,
            &graph,
            &natural_loop,
            &incoming_args,
            &outside_invariant,
            &value_types,
        );
        let mut invariant_values = outside_invariant;
        if has_param_aliases {
            for (formal, alias) in param_aliases.iter() {
                if alias.is_some() {
                    invariant_values.insert(formal);
                }
            }
        }

        let loop_rpo: Vec<BlockId> = rpo
            .iter()
            .copied()
            .filter(|&block_id| natural_loop.blocks.contains(block_id))
            .collect();
        let mut invariant_ops = IdSet::default();
        let mut candidates: Vec<(BlockId, OperationId, ValueId, bool, [Option<ValueId>; 2])> =
            Vec::new();
        let mut pending_ops: Vec<(
            BlockId,
            OperationId,
            ValueId,
            bool,
            [Option<ValueId>; 2],
            u8,
        )> = Vec::new();
        let mut waiting_edges: Vec<(ValueId, usize)> = Vec::new();
        let mut ready_values: std::collections::VecDeque<ValueId> =
            std::collections::VecDeque::new();

        for &block_id in &loop_rpo {
            let block = &machine.blocks[block_index(block_id)];
            for operation in &block.operations {
                if invariant_ops.contains(operation.id)
                    || protections.pinned_ops.contains(operation.id)
                    || operation.static_reach_binding.is_some()
                    || operation.required_contract.is_some()
                    || operation.suspension_crossing.is_some()
                {
                    continue;
                }
                let Some(result) = operation.result.scalar() else {
                    continue;
                };
                let Some((is_constant, operands)) = hoistable_pure_scalar_operands(&operation.kind)
                else {
                    continue;
                };
                let rewrites_operand = has_param_aliases
                    && operands
                        .into_iter()
                        .flatten()
                        .any(|operand| param_aliases.get(operand).copied().flatten().is_some());
                let is_comparison_or_boolean = matches!(
                    operation.kind,
                    OperationKind::BooleanNot { .. }
                        | OperationKind::BooleanEqual { .. }
                        | OperationKind::IntegerEqual { .. }
                        | OperationKind::IntegerLessThan { .. }
                        | OperationKind::IntegerLessOrEqual { .. }
                );
                if rewrites_operand
                    && (is_comparison_or_boolean
                        || protected_vals.contains(result.id)
                        || protections.semantics_ops.contains(operation.id))
                {
                    continue;
                }
                let mut missing = [None; 2];
                let mut missing_count = 0u8;
                for operand in operands.into_iter().flatten() {
                    if !invariant_values.contains(operand)
                        && !missing[..missing_count as usize].contains(&Some(operand))
                    {
                        missing[missing_count as usize] = Some(operand);
                        missing_count += 1;
                    }
                }
                if missing_count == 0 {
                    invariant_ops.insert(operation.id);
                    invariant_values.insert(result.id);
                    candidates.push((block_id, operation.id, result.id, is_constant, operands));
                    ready_values.push_back(result.id);
                } else {
                    let pending_index = pending_ops.len();
                    pending_ops.push((
                        block_id,
                        operation.id,
                        result.id,
                        is_constant,
                        operands,
                        missing_count,
                    ));
                    for operand in missing.into_iter().flatten() {
                        waiting_edges.push((operand, pending_index));
                    }
                }
            }
        }
        if !pending_ops.is_empty() && !ready_values.is_empty() {
            waiting_edges.sort_unstable();
            while let Some(ready_value) = ready_values.pop_front() {
                let mut edge_index =
                    waiting_edges.partition_point(|&(operand, _)| operand < ready_value);
                while edge_index < waiting_edges.len() && waiting_edges[edge_index].0 == ready_value
                {
                    let pending_index = waiting_edges[edge_index].1;
                    edge_index += 1;
                    let entry = &mut pending_ops[pending_index];
                    if entry.5 > 0 {
                        entry.5 -= 1;
                        if entry.5 == 0 {
                            let (block_id, op_id, result_id, is_constant, operands, _) = *entry;
                            if invariant_ops.insert(op_id) {
                                invariant_values.insert(result_id);
                                candidates.push((
                                    block_id,
                                    op_id,
                                    result_id,
                                    is_constant,
                                    operands,
                                ));
                                ready_values.push_back(result_id);
                            }
                        }
                    }
                }
            }
        }

        let mut needed_constants = IdSet::default();
        let mut hoist_ids = IdSet::default();
        let mut hoist_order = Vec::new();
        for &(block_id, op_id, result_id, is_constant, operands) in candidates.iter().rev() {
            if !is_constant || needed_constants.contains(result_id) {
                hoist_ids.insert(op_id);
                hoist_order.push((block_id, op_id, result_id));
                for operand in operands.into_iter().flatten() {
                    needed_constants.insert(operand);
                }
            }
        }
        if hoist_order.is_empty() {
            continue;
        }
        hoist_order.reverse();

        let mut extracted: Vec<Option<terminal_psi::Operation>> =
            vec![None; graph.operation_count()];
        for &block_id in &loop_rpo {
            let block = &mut machine.blocks[block_index(block_id)];
            let mut kept = Vec::with_capacity(block.operations.len());
            for operation in std::mem::take(&mut block.operations) {
                if hoist_ids.contains(operation.id) {
                    let slot =
                        usize::try_from(operation.id.get() - 1).expect("checked operation ordinal");
                    extracted[slot] = Some(operation);
                } else {
                    kept.push(operation);
                }
            }
            block.operations = kept;
        }

        let preheader_block = &mut machine.blocks[block_index(preheader)];
        for (_, op_id, result_id) in hoist_order {
            let slot = usize::try_from(op_id.get() - 1).expect("checked operation ordinal");
            if let Some(mut operation) = extracted[slot].take() {
                if has_param_aliases {
                    operation.kind.map_scalar_uses(&mut |id| {
                        param_aliases.get(id).copied().flatten().unwrap_or(id)
                    });
                }
                preheader_block.operations.push(operation);
                if let Some(slot) = value_defs.get_mut(result_id) {
                    *slot = Some(ScalarDefSite::Block(preheader));
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{ParamSource, solve_loop_param_sources_worklist};
    use semantic_vocabulary::ValueId;

    #[test]
    fn loop_param_sources_worklist_resolves_chains_cycles_and_conflicts() {
        let outside_a = ValueId::new(10).unwrap();
        let outside_b = ValueId::new(20).unwrap();
        // Params:
        //   0: Outside(10)
        //   1 <-> 2 (cycle fed by 0 -> both settle to Outside(10))
        //   3: fed by 2 and Outside(20) -> Varying
        //   4: fed by 3 -> Varying
        let mut states = vec![
            ParamSource::Outside(outside_a),
            ParamSource::Unseen,
            ParamSource::Unseen,
            ParamSource::Outside(outside_b),
            ParamSource::Unseen,
        ];
        let mut dep_edges = vec![(0, 1), (1, 2), (2, 1), (2, 3), (3, 4), (0, 1)];
        solve_loop_param_sources_worklist(&mut states, &mut dep_edges);
        assert_eq!(
            states,
            vec![
                ParamSource::Outside(outside_a),
                ParamSource::Outside(outside_a),
                ParamSource::Outside(outside_a),
                ParamSource::Varying,
                ParamSource::Varying,
            ]
        );
    }

    #[test]
    fn value_state_readers_idset_dedups_and_iterates_in_ascending_order() {
        use super::{BlockId, ValueState};

        let mut state = ValueState::default();
        let b1 = BlockId::new(1).unwrap();
        let b64 = BlockId::new(64).unwrap();
        let b65 = BlockId::new(65).unwrap();
        let b130 = BlockId::new(130).unwrap();

        for block in [b130, b64, b1, b65, b64, b1] {
            state.readers.insert(block);
        }
        let ordered: Vec<BlockId> = state.readers.iter().collect();
        assert_eq!(ordered, vec![b1, b64, b65, b130]);
    }
}
