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

mod cfg_cleanup_and_copies;
mod constant_propagation;
mod gvn_and_dce;
mod loop_hoisting;
mod proof_elision;
mod specialization;

use ::optimization::{PsiOptimization, PsiOptimizationSelections};
use arena::{IdSet, IdTable};
use cfg_cleanup_and_copies::*;
use constant_propagation::*;
use diagnostics::{CheckingRefusalKind, Diagnostic};
use gvn_and_dce::*;
use loop_hoisting::*;
use proof_elision::*;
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
    pub(super) changed_machines: std::sync::Arc<[bool]>,
    /// Indexed by dense `machine_id.get() - 1`; true when any control-flow edge,
    /// non-pure-scalar operation, block/parameter shape, or suspension plan changed.
    pub(super) changed_cfg_or_non_scalar: Vec<bool>,
    /// Indexed by dense `machine_id.get() - 1`; true when CFG/non-scalar shape
    /// or obligations changed so `MachineStructure` must be rebuilt.
    pub(super) changed_structure: std::sync::Arc<[bool]>,
    /// Indexed by dense `machine_id.get() - 1`; true when a scalar-only changed
    /// machine modified a scalar `ValueId` operand inside a non-pure-scalar op
    /// or terminator (so `StoragePlan`, `MachineStructure`, `plain_affine`, and
    /// caller graphs stay invariant, while storage-fact equations must be
    /// re-formed from the rewritten operands).
    pub(super) changed_storage_scalar_operand: std::sync::Arc<[bool]>,
    /// Indexed by dense `machine_id.get() - 1`; true when a scalar-only changed
    /// machine contains any `RuntimeIndex` segment so `plain_affine` index relations
    /// must be recomputed.
    pub(super) has_runtime_index: std::sync::Arc<[bool]>,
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
            } if same_successor_edge_structure(before_true, after_true)
                && same_successor_edge_structure(before_false, after_false)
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

fn same_non_scalar_operation_modulo_scalar_uses(
    before: &OperationKind,
    after: &OperationKind,
) -> bool {
    if std::mem::discriminant(before) != std::mem::discriminant(after) {
        return false;
    }
    // Keep any structural projection path change (including `RuntimeIndex`
    // operand changes) fail-closed as a non-scalar change.
    if before.structural_projections() != after.structural_projections() {
        return false;
    }
    let sentinel = ValueId::new(1).expect("one is a valid ValueId");
    let mut before_norm = before.clone();
    let mut after_norm = after.clone();
    before_norm.map_scalar_uses(&mut |_| sentinel);
    after_norm.map_scalar_uses(&mut |_| sentinel);
    before_norm == after_norm
}

fn same_terminator_modulo_scalar_uses(before: &Terminator, after: &Terminator) -> bool {
    if std::mem::discriminant(before) != std::mem::discriminant(after) {
        return false;
    }
    if before.storage_uses() != after.storage_uses() {
        return false;
    }
    let sentinel = ValueId::new(1).expect("one is a valid ValueId");
    let mut before_norm = before.clone();
    let mut after_norm = after.clone();
    before_norm.map_scalar_uses(&mut |_| sentinel);
    after_norm.map_scalar_uses(&mut |_| sentinel);
    before_norm == after_norm
}

/// Returns `(same_cfg_and_non_scalar, changed_storage_scalar_operand)`.
fn classify_cfg_and_non_scalar(before: &TerminalMachine, after: &TerminalMachine) -> (bool, bool) {
    if before.blocks.len() != after.blocks.len()
        || before.ranked_scc != after.ranked_scc
        || before.parameters != after.parameters
        || before.structural_parameters != after.structural_parameters
        || before.entry != after.entry
    {
        return (false, true);
    }
    let mut changed_storage_scalar_operand = false;
    for (before_block, after_block) in before.blocks.iter().zip(&after.blocks) {
        if before_block.id != after_block.id
            || before_block.parameters != after_block.parameters
            || before_block.structural_parameters != after_block.structural_parameters
            || before_block.operations.len() != after_block.operations.len()
        {
            return (false, true);
        }
        for (before_op, after_op) in before_block.operations.iter().zip(&after_block.operations) {
            if before_op == after_op {
                continue;
            }
            if before_op.id != after_op.id
                || before_op.result != after_op.result
                || before_op.suspension_crossing != after_op.suspension_crossing
            {
                return (false, true);
            }
            if is_pure_scalar_operation(&before_op.kind) && is_pure_scalar_operation(&after_op.kind)
            {
                continue;
            }
            if same_non_scalar_operation_modulo_scalar_uses(&before_op.kind, &after_op.kind) {
                changed_storage_scalar_operand = true;
                continue;
            }
            return (false, true);
        }
        if before_block.terminator != after_block.terminator {
            if same_terminator_structure(&before_block.terminator, &after_block.terminator) {
                changed_storage_scalar_operand = true;
                continue;
            }
            if same_terminator_modulo_scalar_uses(&before_block.terminator, &after_block.terminator)
            {
                changed_storage_scalar_operand = true;
                continue;
            }
            return (false, true);
        }
    }
    (true, changed_storage_scalar_operand)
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
    let mut changed_storage_scalar_operand = vec![true; machine_count];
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
            &mut bool,
        )> = closure
            .module
            .machines
            .iter_mut()
            .zip(closure.tables.machines.iter_mut().map(|(_, tables)| tables))
            .zip(changed_machines.iter_mut())
            .zip(changed_cfg_or_non_scalar.iter_mut())
            .zip(changed_structure.iter_mut())
            .zip(changed_storage_scalar_operand.iter_mut())
            .zip(has_runtime_index.iter_mut())
            .map(
                |(
                    (((((machine, tables), changed), cfg_changed), struct_changed), storage_scalar),
                    runtime_idx,
                )| {
                    (
                        machine,
                        tables,
                        changed,
                        cfg_changed,
                        struct_changed,
                        storage_scalar,
                        runtime_idx,
                    )
                },
            )
            .collect();
        paired.par_iter_mut().for_each(
            |(
                machine,
                tables,
                changed,
                cfg_changed,
                struct_changed,
                storage_scalar,
                runtime_idx,
            )| {
                let before_machine = (*machine).clone();
                let before_obligations = tables.obligations.clone();
                for &pass in passes {
                    apply_pass_to_machine(pass, machine, tables, scalar_qualifications);
                }
                let obligations_same = obligations_equal(&tables.obligations, &before_obligations);
                let is_changed = **machine != before_machine || !obligations_same;
                let (same_cfg, scalar_operand_changed) = if !is_changed {
                    (true, false)
                } else {
                    classify_cfg_and_non_scalar(&before_machine, machine)
                };
                **changed = is_changed;
                **cfg_changed = !same_cfg;
                **struct_changed = !same_cfg || !obligations_same;
                **storage_scalar = scalar_operand_changed;
                **runtime_idx = if is_changed && same_cfg {
                    machine_has_runtime_index(machine, tables)
                } else {
                    false
                };
            },
        );
    } else if dense_ids {
        let _phase = monitor.phase("apply_passes_per_machine");
        for (slot, machine) in closure.module.machines.iter_mut().enumerate() {
            let tables = closure.tables.machines.get_mut(machine.id).ok_or_else(|| {
                vec![
                    Diagnostic::error("compiler defect: checked machine lost its value table")
                        .with_refusal_kind(CheckingRefusalKind::CheckerDefect),
                ]
            })?;
            let before_machine = machine.clone();
            let before_obligations = tables.obligations.clone();
            for &pass in passes {
                apply_pass_to_machine(pass, machine, tables, scalar_qualifications);
            }
            let obligations_same = obligations_equal(&tables.obligations, &before_obligations);
            let is_changed = *machine != before_machine || !obligations_same;
            let (same_cfg, scalar_operand_changed) = if !is_changed {
                (true, false)
            } else {
                classify_cfg_and_non_scalar(&before_machine, machine)
            };
            changed_machines[slot] = is_changed;
            changed_cfg_or_non_scalar[slot] = !same_cfg;
            changed_structure[slot] = !same_cfg || !obligations_same;
            changed_storage_scalar_operand[slot] = scalar_operand_changed;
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
            changed_machines: std::sync::Arc::from(changed_machines),
            changed_cfg_or_non_scalar,
            changed_structure: std::sync::Arc::from(changed_structure),
            changed_storage_scalar_operand: std::sync::Arc::from(changed_storage_scalar_operand),
            has_runtime_index: std::sync::Arc::from(has_runtime_index),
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
