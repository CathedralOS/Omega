// Runs selected target-neutral Psi optimization passes over each machine of the
// accepted root. The checker revisits affected machines after the passes
// execute in the caller's selection order (`ControlFlowCleanup`,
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
/// Allocates a dense `IdTable<ValueId, T>` covering only the runtime scalar
/// values declared in `machine` (parameters, block parameters, and operation
/// results) rather than the full `tables.values` observation tail.
fn runtime_value_table_with<T>(
    machine: &TerminalMachine,
    tables: &MachineTables,
    mut initial: impl FnMut() -> T,
) -> IdTable<ValueId, T> {
    let mut max_id = 0usize;
    for value in machine.scalar_values() {
        max_id = max_id.max(value.id.get() as usize);
    }
    let len = max_id.min(tables.values.len());
    let mut out = IdTable::default();
    for _ in 0..len {
        out.push(initial());
    }
    out
}

fn runtime_value_table<T: Clone>(
    machine: &TerminalMachine,
    tables: &MachineTables,
    initial: T,
) -> IdTable<ValueId, T> {
    runtime_value_table_with(machine, tables, || initial.clone())
}

use cfg_cleanup_and_copies::*;
use constant_propagation::*;
use diagnostics::Diagnostic;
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

use crate::verdict::Recheck;

/// Dense per-machine CSR index of `ValueId`s pinned by `ScalarQualificationCatalog`
/// (`coercions` and `returns`), built once per `apply_closure` call so every
/// machine reads its qualification-protected values in O(1) instead of scanning
/// the full module catalog per pass.
struct MachineQualificationProtected {
    offsets: Box<[usize]>,
    values: Box<[ValueId]>,
}

impl MachineQualificationProtected {
    fn from_catalog(
        machine_count: usize,
        catalog: &terminal_psi::ScalarQualificationCatalog,
    ) -> Self {
        let mut counts = vec![0usize; machine_count];
        for coercion in &catalog.coercions {
            let slot = usize::try_from(coercion.machine.get() - 1).unwrap_or(usize::MAX);
            if slot < machine_count {
                counts[slot] += 2;
            }
        }
        for returned in &catalog.returns {
            let slot = usize::try_from(returned.machine.get() - 1).unwrap_or(usize::MAX);
            if slot < machine_count {
                counts[slot] += 2;
            }
        }
        let mut offsets = Vec::with_capacity(machine_count + 1);
        let mut total = 0usize;
        offsets.push(0);
        for &count in &counts {
            total += count;
            offsets.push(total);
        }
        if total == 0 {
            return Self {
                offsets: offsets.into_boxed_slice(),
                values: Box::new([]),
            };
        }
        let placeholder = ValueId::new(1).expect("non-zero placeholder ValueId");
        let mut values = vec![placeholder; total];
        counts.copy_from_slice(&offsets[..machine_count]);
        for coercion in &catalog.coercions {
            let slot = usize::try_from(coercion.machine.get() - 1).unwrap_or(usize::MAX);
            if slot < machine_count {
                let cursor = counts[slot];
                values[cursor] = coercion.source;
                values[cursor + 1] = coercion.destination;
                counts[slot] = cursor + 2;
            }
        }
        for returned in &catalog.returns {
            let slot = usize::try_from(returned.machine.get() - 1).unwrap_or(usize::MAX);
            if slot < machine_count {
                let cursor = counts[slot];
                values[cursor] = returned.source;
                values[cursor + 1] = returned.result;
                counts[slot] = cursor + 2;
            }
        }
        Self {
            offsets: offsets.into_boxed_slice(),
            values: values.into_boxed_slice(),
        }
    }

    #[inline]
    fn values_for(&self, machine_id: semantic_vocabulary::MachineId) -> &[ValueId] {
        let slot = usize::try_from(machine_id.get() - 1).unwrap_or(usize::MAX);
        if slot + 1 < self.offsets.len() {
            &self.values[self.offsets[slot]..self.offsets[slot + 1]]
        } else {
            &[]
        }
    }
}

#[cfg(test)]
pub(super) fn qualification_values_for_machine(
    machine_id: semantic_vocabulary::MachineId,
    catalog: &terminal_psi::ScalarQualificationCatalog,
) -> Vec<ValueId> {
    let mut values = Vec::new();
    for coercion in &catalog.coercions {
        if coercion.machine == machine_id {
            values.push(coercion.source);
            values.push(coercion.destination);
        }
    }
    for returned in &catalog.returns {
        if returned.machine == machine_id {
            values.push(returned.source);
            values.push(returned.result);
        }
    }
    values
}

/// Lazily computes a machine's `protected_values` set at most once across all
/// optimization passes and change classification. All inputs to `protected_values`
/// (crash guards, lowered knowledge/obligations, contracts, invocations,
/// collection contracts, qualification catalog, and ranked observations) are
/// invariant across the optimization passes.
pub(super) struct LazyProtectedValues<'a> {
    qualification_values: &'a [ValueId],
    cached: Option<IdSet<ValueId>>,
}

impl<'a> LazyProtectedValues<'a> {
    pub(super) fn new(qualification_values: &'a [ValueId]) -> Self {
        Self {
            qualification_values,
            cached: None,
        }
    }

    pub(super) fn get(
        &mut self,
        machine: &TerminalMachine,
        tables: &MachineTables,
    ) -> &IdSet<ValueId> {
        let qualification_values = self.qualification_values;
        self.cached.get_or_insert_with(|| {
            protected_values_with_qualification_slice(machine, tables, qualification_values)
        })
    }
}

/// Captures a machine's pre-optimization state lazily on the first actual
/// mutation so untouched machines pay zero `TerminalMachine` or
/// `tables.obligations` clones and bypass `before != *after` diffing in O(1).
#[derive(Default)]
pub(super) struct LazyMachineSnapshot {
    before_machine: Option<TerminalMachine>,
    before_obligations: Option<
        terminal_check_tables::CheckingRows<
            semantic_vocabulary::ObligationId,
            terminal_check_tables::obligations::ObligationRow,
        >,
    >,
}

impl LazyMachineSnapshot {
    #[inline]
    pub(super) fn has_machine(&self) -> bool {
        self.before_machine.is_some()
    }

    #[inline]
    pub(super) fn ensure_machine(&mut self, machine: &TerminalMachine) {
        if self.before_machine.is_none() {
            self.before_machine = Some(machine.clone());
        }
    }

    #[inline]
    pub(super) fn ensure_obligations(&mut self, tables: &MachineTables) {
        if self.before_obligations.is_none() {
            self.before_obligations = Some(tables.obligations.clone());
        }
    }

    fn into_parts(
        self,
    ) -> Option<(
        TerminalMachine,
        Option<
            terminal_check_tables::CheckingRows<
                semantic_vocabulary::ObligationId,
                terminal_check_tables::obligations::ObligationRow,
            >,
        >,
    )> {
        self.before_machine
            .map(|before| (before, self.before_obligations))
    }
}

fn is_unqualified_boolean_scalar(
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    value: ValueId,
) -> bool {
    tables
        .values
        .get(value)
        .is_some_and(|row| row.rigid.is_none() && row.scalar_type.is_boolean())
        && value_qualifications
            .get(value)
            .copied()
            .flatten()
            .is_some_and(|set| set == ScalarQualificationSetId::ZERO)
}

/// Build a dense lookup of verified unqualified Boolean inversion edges (`!x`
/// and `x == const_bool`) across all blocks of `machine`, matching
/// `cleanup_control_flow`. Only unqualified plain `BooleanBits` values tracked
/// in `tables.values` participate so proof-preservation checks stay fail-closed.
fn build_boolean_unwraps(
    machine: &TerminalMachine,
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
) -> IdTable<ValueId, Option<(ValueId, bool)>> {
    let mut boolean_constants: IdTable<ValueId, Option<bool>> =
        runtime_value_table(machine, tables, None);
    let mut boolean_unwraps: IdTable<ValueId, Option<(ValueId, bool)>> =
        runtime_value_table(machine, tables, None);
    for block in &machine.blocks {
        for operation in &block.operations {
            if let (Some(result), OperationKind::BooleanConstant { value }) =
                (operation.result.scalar(), &operation.kind)
                && is_unqualified_boolean_scalar(tables, value_qualifications, result.id)
                && let Some(slot) = boolean_constants.get_mut(result.id)
            {
                *slot = Some(*value);
            }
        }
    }
    for block in &machine.blocks {
        for operation in &block.operations {
            let Some(result) = operation.result.scalar() else {
                continue;
            };
            if !is_unqualified_boolean_scalar(tables, value_qualifications, result.id) {
                continue;
            }
            let unwrap = if let OperationKind::BooleanNot { operand } = operation.kind
                && is_unqualified_boolean_scalar(tables, value_qualifications, operand)
            {
                Some((operand, true))
            } else if let OperationKind::BooleanEqual { left, right } = operation.kind {
                if let Some(Some(value)) = boolean_constants.get(right).copied()
                    && is_unqualified_boolean_scalar(tables, value_qualifications, left)
                {
                    Some((left, !value))
                } else if let Some(Some(value)) = boolean_constants.get(left).copied()
                    && is_unqualified_boolean_scalar(tables, value_qualifications, right)
                {
                    Some((right, !value))
                } else {
                    None
                }
            } else {
                None
            };
            if let Some(slot) = boolean_unwraps.get_mut(result.id) {
                *slot = unwrap;
            }
        }
    }
    boolean_unwraps
}

fn boolean_unwrap_chain(
    boolean_unwraps: &IdTable<ValueId, Option<(ValueId, bool)>>,
    start_value: ValueId,
    target_value: ValueId,
) -> Option<bool> {
    let mut current = start_value;
    let mut inverted = false;
    for _ in 0..=boolean_unwraps.len().min(64) {
        let (next, flips) = boolean_unwraps.get(current).copied().flatten()?;
        current = next;
        inverted ^= flips;
        if current == target_value {
            return Some(inverted);
        }
    }
    None
}

fn successor_edges_match_modulo_plain_scalars(
    old_edge: &SuccessorEdge,
    new_edge: &SuccessorEdge,
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
    substituted_target_params: &mut Vec<(BlockId, usize)>,
) -> bool {
    if old_edge.edge != new_edge.edge
        || old_edge.target != new_edge.target
        || old_edge.erased_arguments != new_edge.erased_arguments
        || old_edge.erased_proof_arguments != new_edge.erased_proof_arguments
        || old_edge.structural_arguments != new_edge.structural_arguments
        || old_edge.cleanup_actions != new_edge.cleanup_actions
        || old_edge.arguments.len() != new_edge.arguments.len()
    {
        return false;
    }
    let saved_len = substituted_operands.len();
    let saved_params_len = substituted_target_params.len();
    for (param_index, (&old_arg, &new_arg)) in old_edge
        .arguments
        .iter()
        .zip(&new_edge.arguments)
        .enumerate()
    {
        if old_arg != new_arg {
            if !is_unqualified_plain_scalar(tables, value_qualifications, old_arg)
                || !is_unqualified_plain_scalar(tables, value_qualifications, new_arg)
            {
                substituted_operands.truncate(saved_len);
                substituted_target_params.truncate(saved_params_len);
                return false;
            }
            substituted_operands.push((old_arg, new_arg));
            substituted_target_params.push((new_edge.target, param_index));
        }
    }
    true
}

struct InvertedConditionalMatch {
    swapped_pair: (EdgeId, EdgeId),
    verified_boolean_chain: bool,
    had_edge_argument_changes: bool,
}

/// A negation (or chain of `BooleanNot` / `BooleanEqual(_, const_bool)`) can
/// move from pure definitions to the polarity of a branch, optionally paired
/// with plain-scalar edge argument substitutions (for example from GVN) on the
/// swapped successor edges.
fn inverted_test(
    before: &Block,
    after: &Block,
    boolean_unwraps: &IdTable<ValueId, Option<(ValueId, bool)>>,
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
    substituted_target_params: &mut Vec<(BlockId, usize)>,
) -> Option<InvertedConditionalMatch> {
    let (
        Terminator::Conditional {
            condition,
            when_true,
            when_false,
        },
        Terminator::Conditional {
            condition: test,
            when_true: taken,
            when_false: otherwise,
        },
    ) = (&before.terminator, &after.terminator)
    else {
        return None;
    };
    let verified_boolean_chain =
        boolean_unwrap_chain(boolean_unwraps, *condition, *test) == Some(true);
    let local_not_fallback = !verified_boolean_chain && before.operations.iter().any(|operation| {
        operation
            .result
            .scalar()
            .is_some_and(|result| result.id == *condition)
            && matches!(operation.kind, OperationKind::BooleanNot { operand } if operand == *test)
    });
    if !verified_boolean_chain && !local_not_fallback {
        return None;
    }
    let saved_len = substituted_operands.len();
    let saved_params_len = substituted_target_params.len();
    if !successor_edges_match_modulo_plain_scalars(
        when_true,
        otherwise,
        tables,
        value_qualifications,
        substituted_operands,
        substituted_target_params,
    ) || !successor_edges_match_modulo_plain_scalars(
        when_false,
        taken,
        tables,
        value_qualifications,
        substituted_operands,
        substituted_target_params,
    ) {
        substituted_operands.truncate(saved_len);
        substituted_target_params.truncate(saved_params_len);
        return None;
    }
    Some(InvertedConditionalMatch {
        swapped_pair: (when_true.edge, when_false.edge),
        verified_boolean_chain,
        had_edge_argument_changes: substituted_operands.len() > saved_len,
    })
}

/// Scalar transfers do not change an edge's identity, destination, erased
/// arguments, storage transfers or cleanup. Compare the rest of each record
/// exactly after replacing only its runtime scalar fields, and record every
/// differing operand pair so `classify_changes_detailed` can independently
/// verify whether the transfer preserves Pass 1 proofs.
fn scalar_transfers(
    before: &mut Terminator,
    after: &Terminator,
    boolean_unwraps: &IdTable<ValueId, Option<(ValueId, bool)>>,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
    substituted_target_params: &mut Vec<(BlockId, usize)>,
    returned_scalar_changed: &mut bool,
) -> bool {
    match (before, after) {
        (Terminator::Return { value, .. }, Terminator::Return { value: new, .. }) => {
            if *value != *new {
                substituted_operands.push((*value, *new));
                *returned_scalar_changed = true;
            }
            *value = *new;
        }
        (
            Terminator::Jump { arguments, .. },
            Terminator::Jump {
                target,
                arguments: new,
                ..
            },
        ) if arguments.len() == new.len() => {
            for (param_index, (&old_arg, &new_arg)) in arguments.iter().zip(new).enumerate() {
                if old_arg != new_arg {
                    substituted_operands.push((old_arg, new_arg));
                    substituted_target_params.push((*target, param_index));
                }
            }
            arguments.clone_from(new);
        }
        (
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            },
            Terminator::Conditional {
                condition: new,
                when_true: taken,
                when_false: otherwise,
            },
        ) if when_true.arguments.len() == taken.arguments.len()
            && when_false.arguments.len() == otherwise.arguments.len() =>
        {
            if *condition != *new
                && boolean_unwrap_chain(boolean_unwraps, *condition, *new) != Some(false)
            {
                substituted_operands.push((*condition, *new));
            }
            for (param_index, (&old_arg, &new_arg)) in
                when_true.arguments.iter().zip(&taken.arguments).enumerate()
            {
                if old_arg != new_arg {
                    substituted_operands.push((old_arg, new_arg));
                    substituted_target_params.push((taken.target, param_index));
                }
            }
            for (param_index, (&old_arg, &new_arg)) in when_false
                .arguments
                .iter()
                .zip(&otherwise.arguments)
                .enumerate()
            {
                if old_arg != new_arg {
                    substituted_operands.push((old_arg, new_arg));
                    substituted_target_params.push((otherwise.target, param_index));
                }
            }
            *condition = *new;
            when_true.arguments.clone_from(&taken.arguments);
            when_false.arguments.clone_from(&otherwise.arguments);
        }
        _ => return false,
    }
    true
}

/// Checked arithmetic has a scalar result but can still owe safety proofs.
/// Only operand replacement is local. Every opcode and obligation stays put.
/// Records differing `(old_value, new_value)` pairs so Pass 2 certificate
/// grafting can verify substituted safety obligations without full search.
fn arithmetic_inputs(
    before: &mut OperationKind,
    after: &OperationKind,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
) -> bool {
    if !matches!(
        before,
        terminal_psi::integer_arithmetic_operations!()
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
    ) || std::mem::discriminant(before) != std::mem::discriminant(after)
    {
        return false;
    }
    let mut old_operands = [None; 2];
    let mut old_count = 0usize;
    let mut overflow = false;
    before.map_scalar_uses(&mut |operand| {
        if old_count < old_operands.len() {
            old_operands[old_count] = Some(operand);
            old_count += 1;
        } else {
            overflow = true;
        }
        operand
    });
    let mut new_operands = [None; 2];
    let mut new_count = 0usize;
    after.clone().map_scalar_uses(&mut |operand| {
        if new_count < new_operands.len() {
            new_operands[new_count] = Some(operand);
            new_count += 1;
        } else {
            overflow = true;
        }
        operand
    });
    if overflow || old_count != new_count {
        return false;
    }
    let mut replacement_slot = 0usize;
    before.map_scalar_uses(&mut |operand| {
        let replacement = new_operands[replacement_slot].unwrap_or(operand);
        replacement_slot += 1;
        replacement
    });
    if before != after {
        return false;
    }
    for operand_slot in 0..old_count {
        if let (Some(old_value), Some(new_value)) =
            (old_operands[operand_slot], new_operands[operand_slot])
            && old_value != new_value
        {
            substituted_operands.push((old_value, new_value));
        }
    }
    true
}

/// Plain computational scalars carry no package callable identity, native
/// address authority, or structural ownership; substituting one in a scalar
/// field initializer, store, or call argument only changes scalar inputs and
/// proof contents.
fn is_plain_computational_scalar(tables: &MachineTables, value: ValueId) -> bool {
    tables.values.get(value).is_some_and(|row| {
        row.rigid.is_none()
            && match row.scalar_type {
                ScalarType::Integer(integer) => !integer.is_address(),
                ScalarType::UnsizedBoolean
                | ScalarType::BooleanBits(_)
                | ScalarType::IeeeFloat(_) => true,
                ScalarType::Callable(_) => false,
            }
    })
}

/// Build a dense lookup of declared `ScalarQualificationSetId` for runtime
/// scalar values in `machine` so operand substitutions can require both
/// values to be unqualified plain computational scalars.
fn build_scalar_qualifications(
    machine: &TerminalMachine,
    tables: &MachineTables,
) -> IdTable<ValueId, Option<ScalarQualificationSetId>> {
    let mut qualifications = runtime_value_table(machine, tables, None);
    for value in machine.scalar_values() {
        if let Some(slot) = qualifications.get_mut(value.id) {
            *slot = Some(value.qualifications);
        }
    }
    qualifications
}

fn is_unqualified_plain_scalar(
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    value: ValueId,
) -> bool {
    is_plain_computational_scalar(tables, value)
        && value_qualifications
            .get(value)
            .copied()
            .flatten()
            .is_some_and(|set| set == ScalarQualificationSetId::ZERO)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PlainScalarEditKind {
    /// Non-storage pure scalar ops (such as `IeeeFloatCompare`,
    /// `NearestIeeeFloatFusedMultiplyAdd`, and unguarded `ScalarRepresentationView`).
    PureScalarOperands,
    /// Scalar arguments to a `Call` / `CallUnit` / `CallStructuralScalar` /
    /// `CallStructuralWithScalarArguments` / `BoundaryCall` operation.
    CallScalarArgs,
    /// Unqualified plain-scalar value store or record/case/array/local
    /// initializer with no range obligation and no indexed view/byte-sequence
    /// extent or index operands.
    UnqualifiedStorageScalarValue,
    /// Indexed/byte-sequence/element-view, range-guarded, landing-obligated,
    /// or qualified storage scalar operand edits; always fail closed out of
    /// `Recheck::None` and mark `storage_scalar_changed`.
    QualifiedOrIndexedStorageScalar,
}

fn replace_unqualified_plain_scalar(
    old_value: &mut ValueId,
    new_value: ValueId,
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
) -> bool {
    if *old_value == new_value {
        return true;
    }
    if !is_unqualified_plain_scalar(tables, value_qualifications, *old_value)
        || !is_unqualified_plain_scalar(tables, value_qualifications, new_value)
    {
        return false;
    }
    substituted_operands.push((*old_value, new_value));
    *old_value = new_value;
    true
}

fn replace_unqualified_plain_scalar_slice(
    old_values: &mut [ValueId],
    new_values: &[ValueId],
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
) -> bool {
    if old_values.len() != new_values.len() {
        return false;
    }
    let saved_len = substituted_operands.len();
    for (old_value, &new_value) in old_values.iter_mut().zip(new_values) {
        if !replace_unqualified_plain_scalar(
            old_value,
            new_value,
            tables,
            value_qualifications,
            substituted_operands,
        ) {
            substituted_operands.truncate(saved_len);
            return false;
        }
    }
    true
}

fn call_has_contract_hooks(kind: &OperationKind) -> bool {
    match kind {
        OperationKind::Call {
            requirement_obligations,
            crash_continuations,
            ..
        }
        | OperationKind::CallUnit {
            requirement_obligations,
            crash_continuations,
            ..
        }
        | OperationKind::CallStructuralScalar {
            requirement_obligations,
            crash_continuations,
            ..
        }
        | OperationKind::CallStructuralWithScalarArguments {
            requirement_obligations,
            crash_continuations,
            ..
        } => !requirement_obligations.is_empty() || !crash_continuations.is_empty(),
        OperationKind::BoundaryCall {
            requirement_obligations,
            ..
        } => !requirement_obligations.is_empty(),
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
        | OperationKind::CallStructural { .. }
        | OperationKind::PortWrite { .. }
        | OperationKind::RegisterAccess { .. }
        | OperationKind::IntegerConstant { .. }
        | OperationKind::BooleanConstant { .. }
        | OperationKind::IeeeFloatConstant { .. }
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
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
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. }
        | OperationKind::AtomicFence { .. } => false,
    }
}

/// Replacing only unqualified plain computational scalar operands inside a
/// call, structural field store, constructor, or indexed view operation leaves
/// control flow, places, paths, fields, callees, ownership moves, and
/// package-callable sites identical. Returns the precise edit category and
/// appends every substituted `(old_value, new_value)` pair to
/// `substituted_operands` (and to `storage_substituted_operands` for
/// unqualified unguarded storage-scalar edits).
fn plain_scalar_operand_inputs(
    before: &mut OperationKind,
    after: &OperationKind,
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
    storage_substituted_operands: &mut Vec<(ValueId, ValueId)>,
) -> Option<PlainScalarEditKind> {
    let saved_len = substituted_operands.len();
    let kind = match (before, after) {
        (
            OperationKind::StructuralScalarFieldStore {
                destination: old_destination,
                path: old_path,
                field: old_field,
                value: old_value,
                range_obligation: old_obligation,
            },
            OperationKind::StructuralScalarFieldStore {
                destination: new_destination,
                path: new_path,
                field: new_field,
                value: new_value,
                range_obligation: new_obligation,
            },
        ) if old_destination == new_destination
            && old_path == new_path
            && old_field == new_field
            && old_obligation == new_obligation
            && is_plain_computational_scalar(tables, *old_value)
            && is_plain_computational_scalar(tables, *new_value) =>
        {
            let unqualified_unguarded = old_obligation.is_none()
                && is_unqualified_plain_scalar(tables, value_qualifications, *old_value)
                && is_unqualified_plain_scalar(tables, value_qualifications, *new_value);
            if *old_value != *new_value {
                substituted_operands.push((*old_value, *new_value));
                if unqualified_unguarded {
                    storage_substituted_operands.push((*old_value, *new_value));
                }
            }
            *old_value = *new_value;
            if unqualified_unguarded {
                PlainScalarEditKind::UnqualifiedStorageScalarValue
            } else {
                PlainScalarEditKind::QualifiedOrIndexedStorageScalar
            }
        }
        (
            OperationKind::EstablishStructuralCase {
                result_case: old_case,
                fields: old_fields,
            },
            OperationKind::EstablishStructuralCase {
                result_case: new_case,
                fields: new_fields,
            },
        ) if old_case == new_case && old_fields.len() == new_fields.len() => {
            replace_plain_record_field_scalars(
                old_fields,
                new_fields,
                tables,
                value_qualifications,
                substituted_operands,
                storage_substituted_operands,
            )?
        }
        (
            OperationKind::EstablishRecord { fields: old_fields },
            OperationKind::EstablishRecord { fields: new_fields },
        ) if old_fields.len() == new_fields.len() => replace_plain_record_field_scalars(
            old_fields,
            new_fields,
            tables,
            value_qualifications,
            substituted_operands,
            storage_substituted_operands,
        )?,
        (
            OperationKind::EstablishScalarCase {
                result_case: old_case,
                fields: old_fields,
            },
            OperationKind::EstablishScalarCase {
                result_case: new_case,
                fields: new_fields,
            },
        ) if old_case == new_case && old_fields.len() == new_fields.len() => {
            let saved_storage_len = storage_substituted_operands.len();
            let mut all_unqualified = true;
            for (old_field, new_field) in old_fields.iter_mut().zip(new_fields) {
                if old_field.field != new_field.field {
                    substituted_operands.truncate(saved_len);
                    storage_substituted_operands.truncate(saved_storage_len);
                    return None;
                }
                if old_field.value != new_field.value {
                    if !is_plain_computational_scalar(tables, old_field.value)
                        || !is_plain_computational_scalar(tables, new_field.value)
                    {
                        substituted_operands.truncate(saved_len);
                        storage_substituted_operands.truncate(saved_storage_len);
                        return None;
                    }
                    let pair_unqualified =
                        is_unqualified_plain_scalar(tables, value_qualifications, old_field.value)
                            && is_unqualified_plain_scalar(
                                tables,
                                value_qualifications,
                                new_field.value,
                            );
                    all_unqualified &= pair_unqualified;
                    substituted_operands.push((old_field.value, new_field.value));
                    if pair_unqualified {
                        storage_substituted_operands.push((old_field.value, new_field.value));
                    }
                    old_field.value = new_field.value;
                }
            }
            if all_unqualified {
                PlainScalarEditKind::UnqualifiedStorageScalarValue
            } else {
                storage_substituted_operands.truncate(saved_storage_len);
                PlainScalarEditKind::QualifiedOrIndexedStorageScalar
            }
        }
        (
            OperationKind::Call {
                callee: old_callee,
                arguments: old_arguments,
                erased_arguments: old_erased,
                erased_proof_arguments: old_proof_args,
                requirement_obligations: old_reqs,
                crash_continuations: old_crashes,
            },
            OperationKind::Call {
                callee: new_callee,
                arguments: new_arguments,
                erased_arguments: new_erased,
                erased_proof_arguments: new_proof_args,
                requirement_obligations: new_reqs,
                crash_continuations: new_crashes,
            },
        ) if old_callee == new_callee
            && old_erased == new_erased
            && old_proof_args == new_proof_args
            && old_reqs == new_reqs
            && old_crashes == new_crashes =>
        {
            if !replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::CallScalarArgs
        }
        (
            OperationKind::CallUnit {
                callee: old_callee,
                arguments: old_arguments,
                erased_arguments: old_erased,
                erased_proof_arguments: old_proof_args,
                structural_arguments: old_structural,
                claim_transfers: old_claims,
                requirement_obligations: old_reqs,
                crash_continuations: old_crashes,
            },
            OperationKind::CallUnit {
                callee: new_callee,
                arguments: new_arguments,
                erased_arguments: new_erased,
                erased_proof_arguments: new_proof_args,
                structural_arguments: new_structural,
                claim_transfers: new_claims,
                requirement_obligations: new_reqs,
                crash_continuations: new_crashes,
            },
        ) if old_callee == new_callee
            && old_erased == new_erased
            && old_proof_args == new_proof_args
            && old_structural == new_structural
            && old_claims == new_claims
            && old_reqs == new_reqs
            && old_crashes == new_crashes =>
        {
            if !replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::CallScalarArgs
        }
        (
            OperationKind::CallStructuralScalar {
                callee: old_callee,
                arguments: old_arguments,
                erased_arguments: old_erased,
                erased_proof_arguments: old_proof_args,
                structural_arguments: old_structural,
                claim_transfers: old_claims,
                requirement_obligations: old_reqs,
                crash_continuations: old_crashes,
            },
            OperationKind::CallStructuralScalar {
                callee: new_callee,
                arguments: new_arguments,
                erased_arguments: new_erased,
                erased_proof_arguments: new_proof_args,
                structural_arguments: new_structural,
                claim_transfers: new_claims,
                requirement_obligations: new_reqs,
                crash_continuations: new_crashes,
            },
        ) if old_callee == new_callee
            && old_erased == new_erased
            && old_proof_args == new_proof_args
            && old_structural == new_structural
            && old_claims == new_claims
            && old_reqs == new_reqs
            && old_crashes == new_crashes =>
        {
            if !replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::CallScalarArgs
        }
        (
            OperationKind::CallStructuralWithScalarArguments {
                callee: old_callee,
                arguments: old_arguments,
                erased_arguments: old_erased,
                erased_proof_arguments: old_proof_args,
                structural_arguments: old_structural,
                claim_transfers: old_claims,
                requirement_obligations: old_reqs,
                crash_continuations: old_crashes,
                selected_evidence: old_evidence,
            },
            OperationKind::CallStructuralWithScalarArguments {
                callee: new_callee,
                arguments: new_arguments,
                erased_arguments: new_erased,
                erased_proof_arguments: new_proof_args,
                structural_arguments: new_structural,
                claim_transfers: new_claims,
                requirement_obligations: new_reqs,
                crash_continuations: new_crashes,
                selected_evidence: new_evidence,
            },
        ) if old_callee == new_callee
            && old_erased == new_erased
            && old_proof_args == new_proof_args
            && old_structural == new_structural
            && old_claims == new_claims
            && old_reqs == new_reqs
            && old_crashes == new_crashes
            && old_evidence == new_evidence =>
        {
            if !replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::CallScalarArgs
        }
        (
            OperationKind::BoundaryCall {
                boundary: old_boundary,
                arguments: old_arguments,
                structural_arguments: old_structural,
                completion_receipts: old_receipts,
                requirement_obligations: old_reqs,
            },
            OperationKind::BoundaryCall {
                boundary: new_boundary,
                arguments: new_arguments,
                structural_arguments: new_structural,
                completion_receipts: new_receipts,
                requirement_obligations: new_reqs,
            },
        ) if old_boundary == new_boundary
            && old_structural == new_structural
            && old_receipts == new_receipts
            && old_reqs == new_reqs =>
        {
            if !replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::CallScalarArgs
        }
        (
            OperationKind::EstablishScalarArray {
                elements: old_elements,
            },
            OperationKind::EstablishScalarArray {
                elements: new_elements,
            },
        ) => {
            if !replace_unqualified_plain_scalar_slice(
                old_elements,
                new_elements,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            storage_substituted_operands.extend_from_slice(&substituted_operands[saved_len..]);
            PlainScalarEditKind::UnqualifiedStorageScalarValue
        }
        (
            OperationKind::EstablishPrimitiveLocal {
                value: old_value,
                range_obligation: old_obligation,
            },
            OperationKind::EstablishPrimitiveLocal {
                value: new_value,
                range_obligation: new_obligation,
            },
        ) if old_obligation == new_obligation => {
            if !replace_unqualified_plain_scalar(
                old_value,
                *new_value,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            if old_obligation.is_none() {
                storage_substituted_operands.extend_from_slice(&substituted_operands[saved_len..]);
                PlainScalarEditKind::UnqualifiedStorageScalarValue
            } else {
                PlainScalarEditKind::QualifiedOrIndexedStorageScalar
            }
        }
        (
            OperationKind::WriteOnlyPrimitiveStore {
                destination: old_destination,
                path: old_path,
                value: old_value,
                range_obligation: old_obligation,
            },
            OperationKind::WriteOnlyPrimitiveStore {
                destination: new_destination,
                path: new_path,
                value: new_value,
                range_obligation: new_obligation,
            },
        ) if old_destination == new_destination
            && old_path == new_path
            && old_obligation == new_obligation =>
        {
            if !replace_unqualified_plain_scalar(
                old_value,
                *new_value,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            if old_obligation.is_none() {
                storage_substituted_operands.extend_from_slice(&substituted_operands[saved_len..]);
                PlainScalarEditKind::UnqualifiedStorageScalarValue
            } else {
                PlainScalarEditKind::QualifiedOrIndexedStorageScalar
            }
        }
        (
            OperationKind::ByteSequenceRead {
                source: old_source,
                index: old_index,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::ByteSequenceRead {
                source: new_source,
                index: new_index,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_source == new_source && old_obligation == new_obligation => {
            if !replace_unqualified_plain_scalar(
                old_index,
                *new_index,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::ByteSequenceWrite {
                destination: old_destination,
                index: old_index,
                value: old_value,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::ByteSequenceWrite {
                destination: new_destination,
                index: new_index,
                value: new_value,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_destination == new_destination && old_obligation == new_obligation => {
            if !replace_unqualified_plain_scalar(
                old_index,
                *new_index,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_value,
                *new_value,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::ByteSequenceSubslice {
                source: old_source,
                start: old_start,
                end: old_end,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::ByteSequenceSubslice {
                source: new_source,
                start: new_start,
                end: new_end,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_source == new_source && old_obligation == new_obligation => {
            if !replace_unqualified_plain_scalar(
                old_start,
                *new_start,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_end,
                *new_end,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::ElementViewRead {
                source: old_source,
                index: old_index,
                length: old_length,
                obligation: old_obligation,
                path: old_path,
            },
            OperationKind::ElementViewRead {
                source: new_source,
                index: new_index,
                length: new_length,
                obligation: new_obligation,
                path: new_path,
            },
        ) if old_source == new_source
            && old_obligation == new_obligation
            && old_path == new_path =>
        {
            if !replace_unqualified_plain_scalar(
                old_index,
                *new_index,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::ElementViewWrite {
                destination: old_destination,
                path: old_path,
                index: old_index,
                value: old_value,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::ElementViewWrite {
                destination: new_destination,
                path: new_path,
                index: new_index,
                value: new_value,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_destination == new_destination
            && old_path == new_path
            && old_obligation == new_obligation =>
        {
            if !replace_unqualified_plain_scalar(
                old_index,
                *new_index,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_value,
                *new_value,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::ElementViewSubslice {
                source: old_source,
                start: old_start,
                end: old_end,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::ElementViewSubslice {
                source: new_source,
                start: new_start,
                end: new_end,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_source == new_source && old_obligation == new_obligation => {
            if !replace_unqualified_plain_scalar(
                old_start,
                *new_start,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_end,
                *new_end,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::ElementViewFixedArray {
                source: old_source,
                length: old_length,
                extent: old_extent,
                obligation: old_obligation,
            },
            OperationKind::ElementViewFixedArray {
                source: new_source,
                length: new_length,
                extent: new_extent,
                obligation: new_obligation,
            },
        ) if old_source == new_source
            && old_extent == new_extent
            && old_obligation == new_obligation =>
        {
            if !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::StructuralByteSequenceFieldByteStore {
                destination: old_destination,
                path: old_path,
                field: old_field,
                index: old_index,
                value: old_value,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::StructuralByteSequenceFieldByteStore {
                destination: new_destination,
                path: new_path,
                field: new_field,
                index: new_index,
                value: new_value,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_destination == new_destination
            && old_path == new_path
            && old_field == new_field
            && old_obligation == new_obligation =>
        {
            if !replace_unqualified_plain_scalar(
                old_index,
                *new_index,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_value,
                *new_value,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::StructuralByteSequenceFieldRead {
                source: old_source,
                path: old_path,
                field: old_field,
                index: old_index,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::StructuralByteSequenceFieldRead {
                source: new_source,
                path: new_path,
                field: new_field,
                index: new_index,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_source == new_source
            && old_path == new_path
            && old_field == new_field
            && old_obligation == new_obligation =>
        {
            if !replace_unqualified_plain_scalar(
                old_index,
                *new_index,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::ByteSequenceStore {
                destination: old_destination,
                source: old_source,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::ByteSequenceStore {
                destination: new_destination,
                source: new_source,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_destination == new_destination
            && old_source == new_source
            && old_obligation == new_obligation =>
        {
            if !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::StructuralByteSequenceFieldStore {
                destination: old_destination,
                path: old_path,
                field: old_field,
                source: old_source,
                length: old_length,
                obligation: old_obligation,
            },
            OperationKind::StructuralByteSequenceFieldStore {
                destination: new_destination,
                path: new_path,
                field: new_field,
                source: new_source,
                length: new_length,
                obligation: new_obligation,
            },
        ) if old_destination == new_destination
            && old_path == new_path
            && old_field == new_field
            && old_source == new_source
            && old_obligation == new_obligation =>
        {
            if !replace_unqualified_plain_scalar(
                old_length,
                *new_length,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            PlainScalarEditKind::QualifiedOrIndexedStorageScalar
        }
        (
            OperationKind::IeeeFloatCompare {
                comparison: old_cmp,
                left: old_left,
                right: old_right,
            },
            OperationKind::IeeeFloatCompare {
                comparison: new_cmp,
                left: new_left,
                right: new_right,
            },
        ) if old_cmp == new_cmp => {
            if !replace_unqualified_plain_scalar(
                old_left,
                *new_left,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_right,
                *new_right,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::PureScalarOperands
        }
        (
            OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                left: old_left,
                right: old_right,
                addend: old_addend,
            },
            OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                left: new_left,
                right: new_right,
                addend: new_addend,
            },
        ) => {
            if !replace_unqualified_plain_scalar(
                old_left,
                *new_left,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_right,
                *new_right,
                tables,
                value_qualifications,
                substituted_operands,
            ) || !replace_unqualified_plain_scalar(
                old_addend,
                *new_addend,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                substituted_operands.truncate(saved_len);
                return None;
            }
            PlainScalarEditKind::PureScalarOperands
        }
        (
            OperationKind::ScalarRepresentationView {
                operand: old_operand,
                landing_obligation: old_obligation,
            },
            OperationKind::ScalarRepresentationView {
                operand: new_operand,
                landing_obligation: new_obligation,
            },
        ) if old_obligation == new_obligation => {
            if !replace_unqualified_plain_scalar(
                old_operand,
                *new_operand,
                tables,
                value_qualifications,
                substituted_operands,
            ) {
                return None;
            }
            if old_obligation.is_none() {
                PlainScalarEditKind::PureScalarOperands
            } else {
                PlainScalarEditKind::QualifiedOrIndexedStorageScalar
            }
        }
        _ => {
            substituted_operands.truncate(saved_len);
            return None;
        }
    };
    Some(kind)
}

fn replace_plain_record_field_scalars(
    old_fields: &mut [terminal_psi::RecordFieldInitializer],
    new_fields: &[terminal_psi::RecordFieldInitializer],
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
    storage_substituted_operands: &mut Vec<(ValueId, ValueId)>,
) -> Option<PlainScalarEditKind> {
    let saved_len = substituted_operands.len();
    let saved_storage_len = storage_substituted_operands.len();
    let mut all_unqualified_unguarded = true;
    for (old_field, new_field) in old_fields.iter_mut().zip(new_fields) {
        if old_field.field != new_field.field {
            substituted_operands.truncate(saved_len);
            storage_substituted_operands.truncate(saved_storage_len);
            return None;
        }
        if old_field.value == new_field.value {
            continue;
        }
        match (&mut old_field.value, &new_field.value) {
            (
                terminal_psi::RecordFieldValue::Scalar {
                    value: old_value,
                    range_obligation: old_obligation,
                },
                terminal_psi::RecordFieldValue::Scalar {
                    value: new_value,
                    range_obligation: new_obligation,
                },
            ) if old_obligation == new_obligation
                && is_plain_computational_scalar(tables, *old_value)
                && is_plain_computational_scalar(tables, *new_value) =>
            {
                let pair_unqualified_unguarded = old_obligation.is_none()
                    && is_unqualified_plain_scalar(tables, value_qualifications, *old_value)
                    && is_unqualified_plain_scalar(tables, value_qualifications, *new_value);
                all_unqualified_unguarded &= pair_unqualified_unguarded;
                substituted_operands.push((*old_value, *new_value));
                if pair_unqualified_unguarded {
                    storage_substituted_operands.push((*old_value, *new_value));
                }
                *old_value = *new_value;
            }
            _ => {
                substituted_operands.truncate(saved_len);
                storage_substituted_operands.truncate(saved_storage_len);
                return None;
            }
        }
    }
    if all_unqualified_unguarded {
        Some(PlainScalarEditKind::UnqualifiedStorageScalarValue)
    } else {
        storage_substituted_operands.truncate(saved_storage_len);
        Some(PlainScalarEditKind::QualifiedOrIndexedStorageScalar)
    }
}

struct DetailedChange {
    recheck: Recheck,
    storage_scalar_changed: bool,
    ranked_scc_changed: bool,
    cycle_remaps: Box<
        [(
            semantic_vocabulary::CycleComponentId,
            semantic_vocabulary::CycleComponentId,
        )],
    >,
    seal_const_renames: Box<[(ValueId, ValueId)]>,
}

/// Check the actual edits, independent of pass selection. A locally typed
/// constant replacing a total, unqualified scalar has no operand, qualification
/// or safety precondition of its own. Other pure scalar edits still need
/// scalar formation and proof checking. Any unknown edit needs the full body.
#[cfg(test)]
pub(super) fn classify_changes(
    before: TerminalMachine,
    after: &TerminalMachine,
    tables: &MachineTables,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
) -> Recheck {
    let qualification_values = qualification_values_for_machine(after.id, qualifications);
    let mut protected_cache = LazyProtectedValues::new(&qualification_values);
    classify_changes_detailed(before, None, after, tables, &mut protected_cache, false).recheck
}

#[cfg(test)]
fn classify_changes_with_details(
    before: TerminalMachine,
    after: &TerminalMachine,
    tables: &MachineTables,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
) -> DetailedChange {
    let qualification_values = qualification_values_for_machine(after.id, qualifications);
    let mut protected_cache = LazyProtectedValues::new(&qualification_values);
    classify_changes_detailed(before, None, after, tables, &mut protected_cache, false)
}

fn collect_pure_operand_substitutions(
    old_kind: &OperationKind,
    new_kind: &OperationKind,
    substituted_operands: &mut Vec<(ValueId, ValueId)>,
) -> bool {
    if std::mem::discriminant(old_kind) != std::mem::discriminant(new_kind)
        || pure_expr_key(old_kind, GvnOperand::Value).is_none()
    {
        return false;
    }
    let mut old_operands = [None; 2];
    let mut old_count = 0usize;
    let mut overflow = false;
    old_kind.clone().map_scalar_uses(&mut |operand| {
        if old_count < old_operands.len() {
            old_operands[old_count] = Some(operand);
            old_count += 1;
        } else {
            overflow = true;
        }
        operand
    });
    let mut new_operands = [None; 2];
    let mut new_count = 0usize;
    new_kind.clone().map_scalar_uses(&mut |operand| {
        if new_count < new_operands.len() {
            new_operands[new_count] = Some(operand);
            new_count += 1;
        } else {
            overflow = true;
        }
        operand
    });
    if overflow || old_count != new_count {
        return false;
    }
    let mut rewritten = old_kind.clone();
    let mut operand_index = 0usize;
    rewritten.map_scalar_uses(&mut |operand| {
        let replacement = new_operands[operand_index].unwrap_or(operand);
        operand_index += 1;
        replacement
    });
    if rewritten != *new_kind {
        return false;
    }
    for slot in 0..old_count {
        let (Some(old_value), Some(new_value)) = (old_operands[slot], new_operands[slot]) else {
            return false;
        };
        if old_value != new_value {
            substituted_operands.push((old_value, new_value));
        }
    }
    true
}

fn collect_obligation_operations(tables: &MachineTables) -> IdSet<OperationId> {
    use terminal_check_tables::obligations::ExecutionSite;
    let mut obligation_ops = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ProgramPoint::AfterOperation(operation) = row.created_at {
            obligation_ops.insert(operation);
        }
        match row.kind {
            ObligationKind::OperationSafety {
                site: ExecutionSite::Operation(operation),
            }
            | ObligationKind::AssemblyInstructionContract {
                site: ExecutionSite::Operation(operation),
                ..
            }
            | ObligationKind::CrashCoverage {
                site: ExecutionSite::Operation(operation),
                ..
            }
            | ObligationKind::DataDomain { operation, .. } => {
                obligation_ops.insert(operation);
            }
            ObligationKind::CallRequirement { invocation, .. } => {
                if let Some(call) = tables.invocations.get(invocation)
                    && let semantic_vocabulary::InvocationSite::Operation(operation) = call.site
                {
                    obligation_ops.insert(operation);
                }
            }
            ObligationKind::OperationSafety {
                site: ExecutionSite::Block(_),
            }
            | ObligationKind::AssemblyInstructionContract {
                site: ExecutionSite::Block(_),
                ..
            }
            | ObligationKind::CrashCoverage {
                site: ExecutionSite::Block(_),
                ..
            }
            | ObligationKind::Claim { .. }
            | ObligationKind::Loan { .. }
            | ObligationKind::RestorationWindow { .. }
            | ObligationKind::DomainDebt { .. }
            | ObligationKind::EstablishmentDebt { .. }
            | ObligationKind::ExecutableMembership { .. }
            | ObligationKind::IrrefutableCase { .. }
            | ObligationKind::TheoremRequirement { .. }
            | ObligationKind::CollectionRequirement { .. }
            | ObligationKind::ArrivalInvariant { .. }
            | ObligationKind::NormalGuarantee { .. }
            | ObligationKind::PublishedGuarantee { .. }
            | ObligationKind::WellFoundedness { .. }
            | ObligationKind::RankComparison { .. }
            | ObligationKind::IntegerWidthPositive { .. }
            | ObligationKind::RecordIndexCompatibility { .. } => {}
        }
    }
    obligation_ops
}

fn structural_args_reference_any(
    arguments: &[terminal_psi::StructuralArgument],
    targets: &IdSet<ValueId>,
) -> bool {
    arguments.iter().any(|argument| {
        argument.path.iter().any(|segment| {
            segment
                .runtime_index()
                .is_some_and(|(index_value, _)| targets.contains(index_value))
        })
    })
}

fn erased_terms_reference_any(
    erased_arguments: &[semantic_vocabulary::ScalarTerm],
    erased_proof_arguments: &[semantic_vocabulary::ProofTerm],
    targets: &IdSet<ValueId>,
) -> bool {
    let mut found = false;
    for term in erased_arguments {
        term.visit_value_ids(|value_id| {
            if targets.contains(value_id) {
                found = true;
                false
            } else {
                true
            }
        });
        if found {
            return true;
        }
    }
    for term in erased_proof_arguments {
        term.visit_value_ids(|value_id| {
            if targets.contains(value_id) {
                found = true;
                false
            } else {
                true
            }
        });
        if found {
            return true;
        }
    }
    false
}

/// Returns `true` when any scalar term in `index_arguments` references a value
/// in `values`. (`IndexArguments::operations` holds only `ClauseDeclaration`
/// identities with no local SSA `ValueId`s.)
fn index_arguments_reference_any(
    index_arguments: Option<&terminal_check_tables::IndexArguments>,
    values: &IdSet<ValueId>,
) -> bool {
    let Some(index_arguments) = index_arguments else {
        return false;
    };
    let mut referenced = false;
    for (_, term) in &index_arguments.scalars {
        term.visit_value_ids(|value_id| {
            if values.contains(value_id) {
                referenced = true;
                false
            } else {
                true
            }
        });
        if referenced {
            return true;
        }
    }
    false
}

/// Checks whether every value in `replaced` is completely unreferenced by all
/// operations, terminators, obligations, contracts, erased terms, and checking
/// tables of `after`. Fails closed whenever any replaced value is referenced
/// (including by `tables.index_arguments.scalars`) or when
/// `tables.quotient_soundness` is non-empty.
fn replaced_values_completely_unused(
    after: &TerminalMachine,
    tables: &MachineTables,
    replaced: &IdSet<ValueId>,
    folded_operations: &IdSet<OperationId>,
    protected: &IdSet<ValueId>,
) -> bool {
    if replaced.is_empty() && folded_operations.is_empty() {
        return true;
    }
    if !tables.quotient_soundness.is_empty()
        || index_arguments_reference_any(tables.index_arguments.as_deref(), replaced)
    {
        return false;
    }
    for (_, row) in tables.obligations.iter() {
        use terminal_check_tables::obligations::ExecutionSite;
        if matches!(row.created_at, ProgramPoint::AfterOperation(operation) if folded_operations.contains(operation))
            || matches!(
                row.kind,
                ObligationKind::OperationSafety {
                    site: ExecutionSite::Operation(operation)
                } | ObligationKind::AssemblyInstructionContract {
                    site: ExecutionSite::Operation(operation),
                    ..
                } | ObligationKind::CrashCoverage {
                    site: ExecutionSite::Operation(operation),
                    ..
                } | ObligationKind::DataDomain { operation, .. } if folded_operations.contains(operation)
            )
        {
            return false;
        }
        if let ObligationKind::ExecutableMembership {
            subject: terminal_check_tables::obligations::MembershipSubject::Scalar { value, .. },
        } = row.kind
            && replaced.contains(value)
        {
            return false;
        }
    }
    for row in &tables.applied_operations {
        let mut found = false;
        row.statement
            .visit_value_ids(|value_id| found |= replaced.contains(value_id));
        if found {
            return false;
        }
    }
    for row in &tables.realized_guarantees {
        let mut found = false;
        row.statement
            .visit_value_ids(|value_id| found |= replaced.contains(value_id));
        if found {
            return false;
        }
    }
    for proposition in &tables.record_index_equalities {
        let mut found = false;
        proposition.visit_value_ids(|value_id| found |= replaced.contains(value_id));
        if found {
            return false;
        }
    }
    for call in after.module_invocations() {
        if erased_terms_reference_any(
            call.inputs.erased_arguments,
            call.inputs.erased_proof_arguments,
            replaced,
        ) {
            return false;
        }
    }
    let mut used = false;
    for block in &after.blocks {
        block
            .terminator
            .visit_scalar_uses(&mut |value| used |= replaced.contains(value));
        if used {
            return false;
        }
        match &block.terminator {
            Terminator::Jump {
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                ..
            } => {
                if erased_terms_reference_any(erased_arguments, erased_proof_arguments, replaced)
                    || structural_args_reference_any(structural_arguments, replaced)
                {
                    return false;
                }
            }
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                for edge in [when_true, when_false] {
                    if erased_terms_reference_any(
                        &edge.erased_arguments,
                        &edge.erased_proof_arguments,
                        replaced,
                    ) || structural_args_reference_any(&edge.structural_arguments, replaced)
                    {
                        return false;
                    }
                }
            }
            Terminator::StructuralCase { cases, .. } => {
                for case_edge in cases {
                    if structural_args_reference_any(&case_edge.structural_arguments, replaced) {
                        return false;
                    }
                }
            }
            Terminator::InvokeNoNormal {
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                ..
            } => {
                if erased_terms_reference_any(erased_arguments, erased_proof_arguments, replaced)
                    || structural_args_reference_any(structural_arguments, replaced)
                {
                    return false;
                }
            }
            Terminator::ExternalCompletion {
                structural_arguments,
                ..
            } => {
                if structural_args_reference_any(structural_arguments, replaced) {
                    return false;
                }
            }
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.scalar()
                && replaced.contains(result.id)
                && protected.contains(result.id)
            {
                return false;
            }
            let mut op_uses_replaced = false;
            operation.kind.clone().map_scalar_uses(&mut |operand| {
                op_uses_replaced |= replaced.contains(operand);
                operand
            });
            if op_uses_replaced {
                return false;
            }
        }
    }
    true
}

fn target_parameters_unqualified(
    after: &TerminalMachine,
    substituted_target_params: &[(BlockId, usize)],
    returned_scalar_changed: bool,
) -> bool {
    if returned_scalar_changed
        && !after
            .contract
            .result
            .scalar()
            .is_some_and(|result| result.qualifications == ScalarQualificationSetId::ZERO)
    {
        return false;
    }
    for &(target_block, param_index) in substituted_target_params {
        let Some(block) = after.blocks.get(block_index(target_block)) else {
            return false;
        };
        if block.id != target_block {
            return false;
        }
        if !block
            .parameters
            .get(param_index)
            .is_some_and(|parameter| parameter.qualifications == ScalarQualificationSetId::ZERO)
        {
            return false;
        }
    }
    true
}

fn pure_keys_provably_equal(
    old_key: PureExprKey,
    new_key: PureExprKey,
    equal_values: &dyn Fn(ValueId, ValueId, usize) -> bool,
    depth: usize,
) -> bool {
    let operands_equal = |left: GvnOperand, right: GvnOperand| match (left, right) {
        (GvnOperand::Value(old_id), GvnOperand::Value(new_id)) => {
            equal_values(old_id, new_id, depth)
        }
        (GvnOperand::Bool(old_bool), GvnOperand::Bool(new_bool)) => old_bool == new_bool,
        (GvnOperand::Int(old_type, old_int), GvnOperand::Int(new_type, new_int)) => {
            old_type == new_type && old_int == new_int
        }
        (GvnOperand::Value(_), GvnOperand::Bool(_) | GvnOperand::Int(_, _))
        | (GvnOperand::Bool(_), GvnOperand::Value(_) | GvnOperand::Int(_, _))
        | (GvnOperand::Int(_, _), GvnOperand::Value(_) | GvnOperand::Bool(_)) => false,
    };
    let commutative_equal = |old_left: GvnOperand,
                             old_right: GvnOperand,
                             new_left: GvnOperand,
                             new_right: GvnOperand| {
        (operands_equal(old_left, new_left) && operands_equal(old_right, new_right))
            || (operands_equal(old_left, new_right) && operands_equal(old_right, new_left))
    };
    match old_key {
        PureExprKey::BooleanConstant(old_literal) => {
            matches!(new_key, PureExprKey::BooleanConstant(new_literal) if old_literal == new_literal)
        }
        PureExprKey::IntegerConstant(old_literal) => {
            matches!(new_key, PureExprKey::IntegerConstant(new_literal) if old_literal == new_literal)
        }
        PureExprKey::BooleanNot(old_operand) => {
            matches!(new_key, PureExprKey::BooleanNot(new_operand) if operands_equal(old_operand, new_operand))
        }
        PureExprKey::IntegerBitwiseNot(old_operand) => {
            matches!(new_key, PureExprKey::IntegerBitwiseNot(new_operand) if operands_equal(old_operand, new_operand))
        }
        PureExprKey::IntegerWiden(old_operand) => {
            matches!(new_key, PureExprKey::IntegerWiden(new_operand) if operands_equal(old_operand, new_operand))
        }
        PureExprKey::ScalarRepresentationView(old_operand) => {
            matches!(new_key, PureExprKey::ScalarRepresentationView(new_operand) if operands_equal(old_operand, new_operand))
        }
        PureExprKey::IntegerBitOp(old_bit_op, old_operand) => {
            matches!(new_key, PureExprKey::IntegerBitOp(new_bit_op, new_operand) if old_bit_op == new_bit_op && operands_equal(old_operand, new_operand))
        }
        PureExprKey::BooleanEqual(old_left, old_right) => {
            matches!(new_key, PureExprKey::BooleanEqual(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::IntegerEqual(old_left, old_right) => {
            matches!(new_key, PureExprKey::IntegerEqual(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::IntegerBitwiseAnd(old_left, old_right) => {
            matches!(new_key, PureExprKey::IntegerBitwiseAnd(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::IntegerBitwiseOr(old_left, old_right) => {
            matches!(new_key, PureExprKey::IntegerBitwiseOr(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::IntegerBitwiseXor(old_left, old_right) => {
            matches!(new_key, PureExprKey::IntegerBitwiseXor(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::WrappingIntegerAdd(old_left, old_right) => {
            matches!(new_key, PureExprKey::WrappingIntegerAdd(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::WrappingIntegerMultiply(old_left, old_right) => {
            matches!(new_key, PureExprKey::WrappingIntegerMultiply(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::SaturatingIntegerAdd(old_left, old_right) => {
            matches!(new_key, PureExprKey::SaturatingIntegerAdd(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::SaturatingIntegerMultiply(old_left, old_right) => {
            matches!(new_key, PureExprKey::SaturatingIntegerMultiply(new_left, new_right) if commutative_equal(old_left, old_right, new_left, new_right))
        }
        PureExprKey::IntegerLessThan(old_left, old_right) => {
            matches!(new_key, PureExprKey::IntegerLessThan(new_left, new_right) if operands_equal(old_left, new_left) && operands_equal(old_right, new_right))
        }
        PureExprKey::IntegerLessOrEqual(old_left, old_right) => {
            matches!(new_key, PureExprKey::IntegerLessOrEqual(new_left, new_right) if operands_equal(old_left, new_left) && operands_equal(old_right, new_right))
        }
        PureExprKey::WrappingIntegerSubtract(old_left, old_right) => {
            matches!(new_key, PureExprKey::WrappingIntegerSubtract(new_left, new_right) if operands_equal(old_left, new_left) && operands_equal(old_right, new_right))
        }
        PureExprKey::WrappingIntegerShiftLeft(old_left, old_right) => {
            matches!(new_key, PureExprKey::WrappingIntegerShiftLeft(new_left, new_right) if operands_equal(old_left, new_left) && operands_equal(old_right, new_right))
        }
        PureExprKey::WrappingIntegerShiftRight(old_left, old_right) => {
            matches!(new_key, PureExprKey::WrappingIntegerShiftRight(new_left, new_right) if operands_equal(old_left, new_left) && operands_equal(old_right, new_right))
        }
        PureExprKey::SaturatingIntegerSubtract(old_left, old_right) => {
            matches!(new_key, PureExprKey::SaturatingIntegerSubtract(new_left, new_right) if operands_equal(old_left, new_left) && operands_equal(old_right, new_right))
        }
    }
}

fn collect_storage_guarded_operations(tables: &MachineTables) -> IdSet<OperationId> {
    let mut guarded = IdSet::default();
    for &operation in &tables.mutable_omission_constructions {
        guarded.insert(operation);
    }
    for &(construction, store) in &tables.mutable_omission_stores {
        guarded.insert(construction);
        guarded.insert(store);
    }
    for &(construction, initialization, _) in &tables.omitted_field_initializations {
        guarded.insert(construction);
        guarded.insert(initialization);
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
                guarded.insert(operation);
            }
            ValueOrigin::MachineParameter { .. }
            | ValueOrigin::MachineResult
            | ValueOrigin::BlockParameter { .. }
            | ValueOrigin::Operation(_)
            | ValueOrigin::StorageContent { after: None, .. }
            | ValueOrigin::StorageCase { after: None, .. } => {}
        }
    }
    guarded
}

/// Collects additional values outside `protected_values` that must never be
/// substituted or elided under `Recheck::None`: executable scalar memberships,
/// unfolded operation/guarantee statements, record-index equalities, erased
/// call/edge arguments, structural runtime indices, and short-circuit join
/// branch guards.
fn collect_extra_protected_values(
    after: &TerminalMachine,
    tables: &MachineTables,
) -> IdSet<ValueId> {
    let mut extra = IdSet::default();
    for (_, row) in tables.obligations.iter() {
        if let ObligationKind::ExecutableMembership {
            subject: terminal_check_tables::obligations::MembershipSubject::Scalar { value, .. },
        } = row.kind
        {
            extra.insert(value);
        }
    }
    for row in &tables.applied_operations {
        row.statement.visit_value_ids(|value_id| {
            extra.insert(value_id);
        });
    }
    for row in &tables.realized_guarantees {
        row.statement.visit_value_ids(|value_id| {
            extra.insert(value_id);
        });
    }
    for proposition in &tables.record_index_equalities {
        proposition.visit_value_ids(|value_id| {
            extra.insert(value_id);
        });
    }
    if let Some(index_arguments) = tables.index_arguments.as_deref() {
        for (_, term) in &index_arguments.scalars {
            term.visit_value_ids(|value_id| {
                extra.insert(value_id);
                true
            });
        }
    }
    for call in after.module_invocations() {
        for term in call.inputs.erased_arguments {
            term.visit_value_ids(|value_id| {
                extra.insert(value_id);
                true
            });
        }
        for term in call.inputs.erased_proof_arguments {
            term.visit_value_ids(|value_id| {
                extra.insert(value_id);
                true
            });
        }
    }
    fn collect_structural(
        arguments: &[terminal_psi::StructuralArgument],
        extra: &mut IdSet<ValueId>,
    ) {
        for argument in arguments {
            for segment in &argument.path {
                if let Some((index_value, _)) = segment.runtime_index() {
                    extra.insert(index_value);
                }
            }
        }
    }
    fn collect_erased(
        erased_arguments: &[semantic_vocabulary::ScalarTerm],
        erased_proof_arguments: &[semantic_vocabulary::ProofTerm],
        extra: &mut IdSet<ValueId>,
    ) {
        for term in erased_arguments {
            term.visit_value_ids(|value_id| {
                extra.insert(value_id);
                true
            });
        }
        for term in erased_proof_arguments {
            term.visit_value_ids(|value_id| {
                extra.insert(value_id);
                true
            });
        }
    }
    for block in &after.blocks {
        match &block.terminator {
            Terminator::Jump {
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                ..
            } => {
                collect_erased(erased_arguments, erased_proof_arguments, &mut extra);
                collect_structural(structural_arguments, &mut extra);
            }
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                if when_true.arguments.contains(condition)
                    || when_false.arguments.contains(condition)
                {
                    extra.insert(*condition);
                }
                for edge in [when_true, when_false] {
                    collect_erased(
                        &edge.erased_arguments,
                        &edge.erased_proof_arguments,
                        &mut extra,
                    );
                    collect_structural(&edge.structural_arguments, &mut extra);
                }
            }
            Terminator::StructuralCase { cases, .. } => {
                for case_edge in cases {
                    collect_structural(&case_edge.structural_arguments, &mut extra);
                }
            }
            Terminator::InvokeNoNormal {
                erased_arguments,
                erased_proof_arguments,
                structural_arguments,
                ..
            } => {
                collect_erased(erased_arguments, erased_proof_arguments, &mut extra);
                collect_structural(structural_arguments, &mut extra);
            }
            Terminator::ExternalCompletion {
                structural_arguments,
                ..
            } => {
                collect_structural(structural_arguments, &mut extra);
            }
            Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }
    extra
}

fn is_candidate_proof_elision_rewrite(old_kind: &OperationKind, new_kind: &OperationKind) -> bool {
    matches!(
        (old_kind, new_kind),
        (
            OperationKind::BooleanEqual { .. },
            OperationKind::BooleanNot { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerLessThan { .. }
        ) | (
            OperationKind::BooleanNot { .. },
            OperationKind::IntegerLessOrEqual { .. } | OperationKind::IntegerLessThan { .. }
        )
    )
}

struct CandidateElisionRewrite {
    operation_id: OperationId,
    result: terminal_psi::ValueDeclaration,
    old_kind: OperationKind,
    new_kind: OperationKind,
    has_op_hooks: bool,
}

struct ConstantFoldedPureOp {
    operation_id: OperationId,
    result: terminal_psi::ValueDeclaration,
    old_kind: OperationKind,
    new_kind: OperationKind,
    has_op_hooks: bool,
}

/// Independent verifier over `before`'s Pass 1 SSA definitions and dominator
/// tree for proving GVN/copy-prop equivalences, `ProofCheckElision` negated-order
/// identities, and pure tautology constant folds.
struct BeforeSsaVerifier<'a> {
    machine: &'a TerminalMachine,
    tables: &'a MachineTables,
    value_qualifications: &'a IdTable<ValueId, Option<ScalarQualificationSetId>>,
    boolean_unwraps: &'a IdTable<ValueId, Option<(ValueId, bool)>>,
    graph: crate::Graph,
    def_site: IdTable<ValueId, Option<(usize, Option<usize>)>>,
    def_op: IdTable<ValueId, Option<(&'a OperationKind, QualifiedScalarType)>>,
    uniform_block_param: IdTable<ValueId, Option<ValueId>>,
}

impl<'a> BeforeSsaVerifier<'a> {
    fn new(
        machine: &'a TerminalMachine,
        original_kinds: &'a [(ValueId, OperationKind, QualifiedScalarType)],
        tables: &'a MachineTables,
        value_qualifications: &'a IdTable<ValueId, Option<ScalarQualificationSetId>>,
        boolean_unwraps: &'a IdTable<ValueId, Option<(ValueId, bool)>>,
    ) -> Option<Self> {
        let graph = crate::Graph::new(machine.id, machine, tables).ok()?;
        let mut def_site: IdTable<ValueId, Option<(usize, Option<usize>)>> =
            runtime_value_table(machine, tables, None);
        let mut def_op: IdTable<ValueId, Option<(&'a OperationKind, QualifiedScalarType)>> =
            runtime_value_table(machine, tables, None);
        let entry_slot = block_index(machine.entry);
        let mut machine_parameters = IdSet::default();
        for parameter in &machine.parameters {
            machine_parameters.insert(parameter.id);
            if let Some(slot) = def_site.get_mut(parameter.id) {
                *slot = Some((entry_slot, None));
            }
        }
        for (block_slot, block) in machine.blocks.iter().enumerate() {
            for parameter in &block.parameters {
                if let Some(slot) = def_site.get_mut(parameter.id) {
                    *slot = Some((block_slot, None));
                }
            }
            for (op_index, operation) in block.operations.iter().enumerate() {
                if let Some(result) = operation.result.scalar() {
                    if let Some(slot) = def_site.get_mut(result.id) {
                        *slot = Some((block_slot, Some(op_index)));
                    }
                    if let Some(slot) = def_op.get_mut(result.id) {
                        *slot = Some((&operation.kind, result.value_type()));
                    }
                }
            }
        }
        for (value_id, kind, qualified_type) in original_kinds {
            if let Some(slot) = def_op.get_mut(*value_id) {
                *slot = Some((kind, *qualified_type));
            }
        }
        let uniform_block_param =
            Self::build_uniform_block_params(machine, tables, &graph, &machine_parameters);
        Some(Self {
            machine,
            tables,
            value_qualifications,
            boolean_unwraps,
            graph,
            def_site,
            def_op,
            uniform_block_param,
        })
    }

    fn build_uniform_block_params(
        machine: &TerminalMachine,
        tables: &MachineTables,
        graph: &crate::Graph,
        machine_parameters: &IdSet<ValueId>,
    ) -> IdTable<ValueId, Option<ValueId>> {
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum ArrivalArg {
            Unseen,
            Single(ValueId),
            NonUniform,
        }
        let mut uniform: IdTable<ValueId, Option<ValueId>> =
            runtime_value_table(machine, tables, None);
        let mut param_offsets = Vec::with_capacity(machine.blocks.len() + 1);
        let mut total_params = 0usize;
        param_offsets.push(0);
        for block in &machine.blocks {
            if block.id != machine.entry {
                total_params += block.parameters.len();
            }
            param_offsets.push(total_params);
        }
        if total_params == 0 {
            return uniform;
        }
        let mut lattice = vec![ArrivalArg::Unseen; total_params];
        let mut arrival_counts = vec![0usize; machine.blocks.len()];
        for block in &machine.blocks {
            let mut seen_targets = IdSet::default();
            for target in block.terminator.successor_targets() {
                if !seen_targets.insert(target) {
                    continue;
                }
                let target_slot = block_index(target);
                let start = param_offsets[target_slot];
                let end = param_offsets[target_slot + 1];
                if start == end {
                    continue;
                }
                let param_count = end - start;
                for arguments in block.terminator.scalar_arguments_to(target) {
                    arrival_counts[target_slot] += 1;
                    for position in 0..param_count {
                        let slot = &mut lattice[start + position];
                        if *slot == ArrivalArg::NonUniform {
                            continue;
                        }
                        match arguments.get(position) {
                            Some(&argument) => match *slot {
                                ArrivalArg::Unseen => *slot = ArrivalArg::Single(argument),
                                ArrivalArg::Single(existing) if existing == argument => {}
                                ArrivalArg::Single(_) | ArrivalArg::NonUniform => {
                                    *slot = ArrivalArg::NonUniform;
                                }
                            },
                            None => *slot = ArrivalArg::NonUniform,
                        }
                    }
                }
            }
        }
        for (block_slot, block) in machine.blocks.iter().enumerate() {
            let start = param_offsets[block_slot];
            let end = param_offsets[block_slot + 1];
            if start == end {
                continue;
            }
            let expected_preds = graph
                .predecessors(block.id)
                .map(|predecessors| predecessors.len())
                .unwrap_or(0);
            if arrival_counts[block_slot] == 0 || arrival_counts[block_slot] < expected_preds {
                continue;
            }
            for (position, formal) in block.parameters.iter().enumerate() {
                if let ArrivalArg::Single(source) = lattice[start + position]
                    && machine_parameters.contains(source)
                    && let Some(slot) = uniform.get_mut(formal.id)
                {
                    *slot = Some(source);
                }
            }
        }
        uniform
    }

    fn strictly_dominates(&self, dominant: ValueId, target: ValueId) -> bool {
        let (Some((dom_block, dom_pos)), Some((tgt_block, tgt_pos))) = (
            self.def_site.get(dominant).copied().flatten(),
            self.def_site.get(target).copied().flatten(),
        ) else {
            return false;
        };
        if dom_block == tgt_block {
            match (dom_pos, tgt_pos) {
                (None, Some(_)) => true,
                (Some(earlier), Some(later)) => earlier < later,
                (None, None) | (Some(_), None) => false,
            }
        } else {
            let (Some(dom_id), Some(tgt_id)) = (
                self.machine.blocks.get(dom_block).map(|block| block.id),
                self.machine.blocks.get(tgt_block).map(|block| block.id),
            ) else {
                return false;
            };
            self.graph
                .dominates(
                    ProgramPoint::BlockEntry(dom_id),
                    ProgramPoint::BlockEntry(tgt_id),
                )
                .ok()
                == Some(true)
        }
    }

    fn int_const_of(&self, value: ValueId) -> Option<(ScalarType, IntegerValue)> {
        let (kind, qualified_type) = self.def_op.get(value).copied().flatten()?;
        if qualified_type.qualifications != ScalarQualificationSetId::ZERO {
            return None;
        }
        if let OperationKind::IntegerConstant { value: literal } = *kind {
            Some((qualified_type.scalar_type, literal))
        } else {
            None
        }
    }

    fn bool_const_of(&self, value: ValueId) -> Option<bool> {
        let (kind, qualified_type) = self.def_op.get(value).copied().flatten()?;
        if qualified_type.qualifications != ScalarQualificationSetId::ZERO {
            return None;
        }
        if let OperationKind::BooleanConstant { value: literal } = *kind {
            Some(literal)
        } else {
            None
        }
    }

    fn eval_int_const_value(
        &self,
        value: ValueId,
        depth: u8,
    ) -> Option<(ScalarType, IntegerValue)> {
        if let Some(literal) = self.int_const_of(value) {
            return Some(literal);
        }
        if depth == 0 {
            return None;
        }
        let (kind, qualified_type) = self.def_op.get(value).copied().flatten()?;
        if qualified_type.qualifications != ScalarQualificationSetId::ZERO {
            return None;
        }
        let evaluated = self.eval_int_const_op(kind, qualified_type.scalar_type, depth - 1)?;
        Some((qualified_type.scalar_type, evaluated))
    }

    fn eval_bool_const_value(&self, value: ValueId, depth: u8) -> Option<bool> {
        if let Some(literal) = self.bool_const_of(value) {
            return Some(literal);
        }
        if depth == 0 {
            return None;
        }
        let (kind, qualified_type) = self.def_op.get(value).copied().flatten()?;
        if qualified_type.qualifications != ScalarQualificationSetId::ZERO {
            return None;
        }
        self.eval_bool_const_op(kind, depth - 1)
    }

    fn eval_int_const_op(
        &self,
        kind: &OperationKind,
        result_type: ScalarType,
        depth: u8,
    ) -> Option<IntegerValue> {
        let ScalarType::Integer(target_int) = result_type else {
            return None;
        };
        if let OperationKind::IntegerConstant { value } = kind {
            return target_int.admits(*value).then_some(*value);
        }
        if let OperationKind::IntegerWiden { operand } = kind {
            let (source_scalar, source_literal) = self.eval_int_const_value(*operand, depth)?;
            let ScalarType::Integer(source_int) = source_scalar else {
                return None;
            };
            let widened = match (source_int.sign(), target_int.sign(), source_literal) {
                (IntegerSign::Unsigned, IntegerSign::Unsigned, IntegerValue::Unsigned(raw)) => {
                    IntegerValue::Unsigned(raw)
                }
                (IntegerSign::Signed, IntegerSign::Signed, IntegerValue::Signed(raw)) => {
                    IntegerValue::Signed(raw)
                }
                (IntegerSign::Unsigned, IntegerSign::Signed, IntegerValue::Unsigned(raw)) => {
                    IntegerValue::Signed(i128::try_from(raw).ok()?)
                }
                (IntegerSign::Signed, IntegerSign::Unsigned, _)
                | (IntegerSign::Unsigned, IntegerSign::Unsigned, IntegerValue::Signed(_))
                | (IntegerSign::Signed, IntegerSign::Signed, IntegerValue::Unsigned(_))
                | (IntegerSign::Unsigned, IntegerSign::Signed, IntegerValue::Signed(_)) => {
                    return None;
                }
            };
            return target_int.admits(widened).then_some(widened);
        }
        None
    }

    fn eval_bool_const_op(&self, kind: &OperationKind, depth: u8) -> Option<bool> {
        if let OperationKind::BooleanConstant { value } = kind {
            return Some(*value);
        }
        if let OperationKind::BooleanNot { operand } = kind {
            return self
                .eval_bool_const_value(*operand, depth)
                .map(|flag| !flag);
        }
        if let OperationKind::BooleanEqual { left, right } = kind {
            let left_val = self.eval_bool_const_value(*left, depth)?;
            let right_val = self.eval_bool_const_value(*right, depth)?;
            return Some(left_val == right_val);
        }
        if let OperationKind::IntegerEqual { left, right } = kind {
            let (left_ty, left_val) = self.eval_int_const_value(*left, depth)?;
            let (right_ty, right_val) = self.eval_int_const_value(*right, depth)?;
            return (left_ty == right_ty).then_some(left_val == right_val);
        }
        if let OperationKind::IntegerLessThan { left, right } = kind {
            let (left_ty, left_val) = self.eval_int_const_value(*left, depth)?;
            let (right_ty, right_val) = self.eval_int_const_value(*right, depth)?;
            if left_ty != right_ty {
                return None;
            }
            return match (left_val, right_val) {
                (IntegerValue::Signed(lhs), IntegerValue::Signed(rhs)) => Some(lhs < rhs),
                (IntegerValue::Unsigned(lhs), IntegerValue::Unsigned(rhs)) => Some(lhs < rhs),
                (IntegerValue::Signed(_), IntegerValue::Unsigned(_))
                | (IntegerValue::Unsigned(_), IntegerValue::Signed(_)) => None,
            };
        }
        if let OperationKind::IntegerLessOrEqual { left, right } = kind {
            let (left_ty, left_val) = self.eval_int_const_value(*left, depth)?;
            let (right_ty, right_val) = self.eval_int_const_value(*right, depth)?;
            if left_ty != right_ty {
                return None;
            }
            return match (left_val, right_val) {
                (IntegerValue::Signed(lhs), IntegerValue::Signed(rhs)) => Some(lhs <= rhs),
                (IntegerValue::Unsigned(lhs), IntegerValue::Unsigned(rhs)) => Some(lhs <= rhs),
                (IntegerValue::Signed(_), IntegerValue::Unsigned(_))
                | (IntegerValue::Unsigned(_), IntegerValue::Signed(_)) => None,
            };
        }
        None
    }

    fn values_equal(&self, old_value: ValueId, new_value: ValueId, depth: usize) -> bool {
        if old_value == new_value {
            return true;
        }
        if depth == 0 {
            return false;
        }
        if !is_unqualified_plain_scalar(self.tables, self.value_qualifications, old_value)
            || !is_unqualified_plain_scalar(self.tables, self.value_qualifications, new_value)
        {
            return false;
        }
        let (Some(old_type), Some(new_type)) = (
            self.tables.values.get(old_value).map(|row| row.scalar_type),
            self.tables.values.get(new_value).map(|row| row.scalar_type),
        ) else {
            return false;
        };
        if old_type != new_type {
            return false;
        }
        if boolean_unwrap_chain(self.boolean_unwraps, old_value, new_value) == Some(false) {
            return true;
        }
        if let Some(uniform_source) = self.uniform_block_param.get(old_value).copied().flatten()
            && self.values_equal(uniform_source, new_value, depth - 1)
        {
            return true;
        }
        let Some((old_kind, old_qtype)) = self.def_op.get(old_value).copied().flatten() else {
            return false;
        };
        if old_qtype.qualifications != ScalarQualificationSetId::ZERO {
            return false;
        }
        let recurse = |left_id: ValueId, right_id: ValueId, next_depth: usize| {
            self.values_equal(left_id, right_id, next_depth)
        };
        if let Some((new_kind, new_qtype)) = self.def_op.get(new_value).copied().flatten()
            && old_qtype == new_qtype
            && let (Some(old_key), Some(new_key)) = (
                pure_expr_key(old_kind, GvnOperand::Value),
                pure_expr_key(new_kind, GvnOperand::Value),
            )
            && pure_keys_provably_equal(old_key, new_key, &recurse, depth - 1)
        {
            return true;
        }
        // Algebraic copy identities produced by `propagate_copies`.
        let is_zero = |value_id: ValueId| {
            self.int_const_of(value_id)
                .is_some_and(|(_, literal)| is_int_zero(literal))
        };
        let is_one = |value_id: ValueId| {
            self.int_const_of(value_id)
                .is_some_and(|(_, literal)| is_int_one(literal))
        };
        let is_all_ones = |value_id: ValueId| {
            self.int_const_of(value_id)
                .is_some_and(|(scalar_type, literal)| is_int_all_ones(scalar_type, literal))
        };
        match *old_kind {
            OperationKind::ScalarRepresentationView {
                operand,
                landing_obligation: None,
            } => recurse(operand, new_value, depth - 1),
            OperationKind::WrappingIntegerAdd { left, right }
            | OperationKind::SaturatingIntegerAdd { left, right }
            | OperationKind::IntegerBitwiseXor { left, right } => {
                (is_zero(right) && recurse(left, new_value, depth - 1))
                    || (is_zero(left) && recurse(right, new_value, depth - 1))
            }
            OperationKind::IntegerBitwiseOr { left, right } => {
                (is_zero(right) && recurse(left, new_value, depth - 1))
                    || (is_zero(left) && recurse(right, new_value, depth - 1))
                    || ((recurse(left, right, depth - 1) || recurse(right, left, depth - 1))
                        && recurse(left, new_value, depth - 1))
            }
            OperationKind::WrappingIntegerSubtract { left, right }
            | OperationKind::SaturatingIntegerSubtract { left, right } => {
                is_zero(right) && recurse(left, new_value, depth - 1)
            }
            OperationKind::WrappingIntegerShiftLeft { value, count }
            | OperationKind::WrappingIntegerShiftRight { value, count } => {
                is_zero(count) && recurse(value, new_value, depth - 1)
            }
            OperationKind::WrappingIntegerMultiply { left, right }
            | OperationKind::SaturatingIntegerMultiply { left, right } => {
                (is_one(right) && recurse(left, new_value, depth - 1))
                    || (is_one(left) && recurse(right, new_value, depth - 1))
            }
            OperationKind::IntegerBitwiseAnd { left, right } => {
                (is_all_ones(right) && recurse(left, new_value, depth - 1))
                    || (is_all_ones(left) && recurse(right, new_value, depth - 1))
                    || ((recurse(left, right, depth - 1) || recurse(right, left, depth - 1))
                        && recurse(left, new_value, depth - 1))
            }
            OperationKind::IntegerBitwiseNot { operand } => {
                if let Some((OperationKind::IntegerBitwiseNot { operand: inner }, inner_qtype)) =
                    self.def_op.get(operand).copied().flatten()
                    && inner_qtype == old_qtype
                {
                    recurse(*inner, new_value, depth - 1)
                } else {
                    false
                }
            }
            OperationKind::IntegerBitOp {
                operation: ScalarBitOperation::SwapBytes,
                operand,
            } => {
                if let Some((
                    OperationKind::IntegerBitOp {
                        operation: ScalarBitOperation::SwapBytes,
                        operand: inner,
                    },
                    inner_qtype,
                )) = self.def_op.get(operand).copied().flatten()
                    && inner_qtype == old_qtype
                {
                    recurse(*inner, new_value, depth - 1)
                } else {
                    false
                }
            }
            OperationKind::BooleanEqual { left, right } => {
                (self.bool_const_of(right) == Some(true) && recurse(left, new_value, depth - 1))
                    || (self.bool_const_of(left) == Some(true)
                        && recurse(right, new_value, depth - 1))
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
            | OperationKind::ScalarRepresentationView {
                landing_obligation: Some(_),
                ..
            }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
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
            | OperationKind::AtomicAccess { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => false,
        }
    }

    fn symmetric_values_equal(&self, left: ValueId, right: ValueId) -> bool {
        left == right || self.values_equal(left, right, 8) || self.values_equal(right, left, 8)
    }

    fn all_substitutions_provably_equal(
        &self,
        protected: &IdSet<ValueId>,
        extra_protected: &IdSet<ValueId>,
        substituted: &[(ValueId, ValueId)],
    ) -> bool {
        for &(old_value, new_value) in substituted {
            if protected.contains(old_value)
                || extra_protected.contains(old_value)
                || !self.strictly_dominates(new_value, old_value)
                || !self.values_equal(old_value, new_value, 8)
            {
                return false;
            }
        }
        true
    }

    /// Independently verifies a `ProofCheckElision` negated-order or
    /// `BooleanEqual(_, false) -> BooleanNot` rewrite against `before`'s SSA
    /// definitions. Any operand GVN substitutions layered onto the elision are
    /// pushed into `extra_substs` for strict domination + equality checking.
    fn verify_proof_elision_rewrite(
        &self,
        candidate: &CandidateElisionRewrite,
        extra_substs: &mut Vec<(ValueId, ValueId)>,
    ) -> bool {
        if !is_unqualified_boolean_scalar(
            self.tables,
            self.value_qualifications,
            candidate.result.id,
        ) {
            return false;
        }
        let negated_source = if let OperationKind::BooleanNot { operand } = candidate.old_kind {
            operand
        } else if let OperationKind::BooleanEqual { left, right } = candidate.old_kind {
            if self.bool_const_of(right) == Some(false) {
                left
            } else if self.bool_const_of(left) == Some(false) {
                right
            } else {
                return false;
            }
        } else {
            return false;
        };
        if !is_unqualified_boolean_scalar(self.tables, self.value_qualifications, negated_source) {
            return false;
        }
        if let OperationKind::BooleanNot { operand } = candidate.new_kind {
            if !matches!(candidate.old_kind, OperationKind::BooleanEqual { .. })
                || !is_unqualified_boolean_scalar(self.tables, self.value_qualifications, operand)
            {
                return false;
            }
            if negated_source != operand {
                extra_substs.push((negated_source, operand));
            }
            true
        } else if let OperationKind::IntegerLessOrEqual {
            left: new_left,
            right: new_right,
        } = candidate.new_kind
        {
            let Some((
                OperationKind::IntegerLessThan {
                    left: orig_left,
                    right: orig_right,
                },
                orig_qtype,
            )) = self.def_op.get(negated_source).copied().flatten()
            else {
                return false;
            };
            if orig_qtype.qualifications != ScalarQualificationSetId::ZERO {
                return false;
            }
            if !self.same_unqualified_plain_integer_type(*orig_left, new_right)
                || !self.same_unqualified_plain_integer_type(*orig_right, new_left)
            {
                return false;
            }
            if *orig_right != new_left {
                extra_substs.push((*orig_right, new_left));
            }
            if *orig_left != new_right {
                extra_substs.push((*orig_left, new_right));
            }
            true
        } else if let OperationKind::IntegerLessThan {
            left: new_left,
            right: new_right,
        } = candidate.new_kind
        {
            let Some((
                OperationKind::IntegerLessOrEqual {
                    left: orig_left,
                    right: orig_right,
                },
                orig_qtype,
            )) = self.def_op.get(negated_source).copied().flatten()
            else {
                return false;
            };
            if orig_qtype.qualifications != ScalarQualificationSetId::ZERO {
                return false;
            }
            if !self.same_unqualified_plain_integer_type(*orig_left, new_right)
                || !self.same_unqualified_plain_integer_type(*orig_right, new_left)
            {
                return false;
            }
            if *orig_right != new_left {
                extra_substs.push((*orig_right, new_left));
            }
            if *orig_left != new_right {
                extra_substs.push((*orig_left, new_right));
            }
            true
        } else {
            false
        }
    }

    fn same_unqualified_plain_integer_type(&self, left: ValueId, right: ValueId) -> bool {
        if !is_unqualified_plain_scalar(self.tables, self.value_qualifications, left)
            || !is_unqualified_plain_scalar(self.tables, self.value_qualifications, right)
        {
            return false;
        }
        let (Some(left_ty), Some(right_ty)) = (
            self.tables
                .values
                .get(left)
                .and_then(|row| row.scalar_type.as_integer()),
            self.tables
                .values
                .get(right)
                .and_then(|row| row.scalar_type.as_integer()),
        ) else {
            return false;
        };
        left_ty == right_ty && left_ty.is_computational()
    }

    /// Independently verifies exact algebraic/order tautology constant folds
    /// produced by `ProofCheckElision` / SCCP (`x <= x -> true`, `x == x -> true`,
    /// `x < x -> false`, `x ^ x -> 0`, `x -% x -> 0`, `x & 0 -> 0`, `x *% 0 -> 0`,
    /// `0 <<% c -> 0`, `0 >>% c -> 0`, `x | ~0 -> ~0`). Returns `true` when
    /// the fold is mathematically valid unconditionally, or `false` when the fold
    /// requires deadness or full proof checking.
    fn verify_pure_tautology_fold(&self, fold: &ConstantFoldedPureOp) -> bool {
        if fold.result.qualifications != ScalarQualificationSetId::ZERO {
            return false;
        }
        let is_zero_const = |value_id: ValueId| {
            self.int_const_of(value_id)
                .is_some_and(|(_, literal)| is_int_zero(literal))
        };
        if let (
            OperationKind::BooleanEqual { left, right }
            | OperationKind::IntegerEqual { left, right }
            | OperationKind::IntegerLessOrEqual { left, right },
            OperationKind::BooleanConstant { value: true },
        ) = (&fold.old_kind, &fold.new_kind)
        {
            return self.symmetric_values_equal(*left, *right);
        }
        if let (
            OperationKind::IntegerLessThan { left, right },
            OperationKind::BooleanConstant { value: false },
        ) = (&fold.old_kind, &fold.new_kind)
        {
            return self.symmetric_values_equal(*left, *right);
        }
        if let OperationKind::WrappingIntegerSubtract { left, right }
        | OperationKind::SaturatingIntegerSubtract { left, right }
        | OperationKind::IntegerBitwiseXor { left, right } = &fold.old_kind
        {
            return self.symmetric_values_equal(*left, *right)
                && zero_constant(fold.result.scalar_type).as_ref() == Some(&fold.new_kind);
        }
        if let OperationKind::IntegerBitwiseAnd { left, right }
        | OperationKind::WrappingIntegerMultiply { left, right }
        | OperationKind::SaturatingIntegerMultiply { left, right } = &fold.old_kind
        {
            return (is_zero_const(*left) || is_zero_const(*right))
                && zero_constant(fold.result.scalar_type).as_ref() == Some(&fold.new_kind);
        }
        if let OperationKind::WrappingIntegerShiftLeft { value, .. }
        | OperationKind::WrappingIntegerShiftRight { value, .. } = &fold.old_kind
        {
            return is_zero_const(*value)
                && zero_constant(fold.result.scalar_type).as_ref() == Some(&fold.new_kind);
        }
        if let (
            OperationKind::IntegerBitwiseOr { left, right },
            OperationKind::IntegerConstant { value },
        ) = (&fold.old_kind, &fold.new_kind)
        {
            return all_ones_value(fold.result.scalar_type) == Some(*value)
                && (self.int_const_of(*left) == Some((fold.result.scalar_type, *value))
                    || self.int_const_of(*right) == Some((fold.result.scalar_type, *value)));
        }
        if let OperationKind::BooleanConstant { value } = &fold.new_kind {
            return self.eval_bool_const_op(&fold.old_kind, 4) == Some(*value);
        }
        if let OperationKind::IntegerConstant { value } = &fold.new_kind {
            return self.eval_int_const_op(&fold.old_kind, fold.result.scalar_type, 4)
                == Some(*value);
        }
        false
    }
}

fn classify_changes_detailed(
    mut before: TerminalMachine,
    before_obligations: Option<
        &terminal_check_tables::CheckingRows<
            semantic_vocabulary::ObligationId,
            terminal_check_tables::obligations::ObligationRow,
        >,
    >,
    after: &TerminalMachine,
    tables: &MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    allow_pass_two_remaps: bool,
) -> DetailedChange {
    let body_change = || DetailedChange {
        recheck: Recheck::Body,
        storage_scalar_changed: true,
        ranked_scc_changed: true,
        cycle_remaps: Box::default(),
        seal_const_renames: Box::default(),
    };
    if before == *after {
        if let Some(before_obligations) = before_obligations
            && !before_obligations.iter().eq(tables.obligations.iter())
        {
            return body_change();
        }
        return DetailedChange {
            recheck: Recheck::None,
            storage_scalar_changed: false,
            ranked_scc_changed: false,
            cycle_remaps: Box::default(),
            seal_const_renames: Box::default(),
        };
    }
    let value_qualifications = build_scalar_qualifications(&before, tables);
    let boolean_unwraps = build_boolean_unwraps(&before, tables, &value_qualifications);
    let obligation_ops = collect_obligation_operations(tables);
    let storage_guarded_ops = collect_storage_guarded_operations(tables);
    let mut replaced = IdSet::default();
    let mut folded_operations = IdSet::default();
    let mut changed_operands = false;
    let mut hard_storage_scalar_changed = false;
    let mut had_unqualified_storage_scalar_edit = false;
    let mut changed_obligation_op = false;
    let mut unproved_op_rewrite = false;
    let mut unproved_branch_unwrap = false;
    let mut inverted = false;
    let mut returned_scalar_changed = false;
    let mut swapped_pairs: Vec<(EdgeId, EdgeId)> = Vec::new();
    let mut substituted_operands: Vec<(ValueId, ValueId)> = Vec::new();
    let mut arith_obligation_substs: Vec<(ValueId, ValueId)> = Vec::new();
    let mut storage_substituted_operands: Vec<(ValueId, ValueId)> = Vec::new();
    let mut substituted_target_params: Vec<(BlockId, usize)> = Vec::new();
    let mut original_kinds: Vec<(ValueId, OperationKind, QualifiedScalarType)> = Vec::new();
    let mut candidate_elisions: Vec<CandidateElisionRewrite> = Vec::new();
    let mut constant_folded_pure_ops: Vec<ConstantFoldedPureOp> = Vec::new();
    for (old_block, block) in before.blocks.iter_mut().zip(&after.blocks) {
        if old_block.terminator != block.terminator {
            if let Some(matched) = inverted_test(
                old_block,
                block,
                &boolean_unwraps,
                tables,
                &value_qualifications,
                &mut substituted_operands,
                &mut substituted_target_params,
            ) {
                swapped_pairs.push(matched.swapped_pair);
                if !matched.verified_boolean_chain {
                    unproved_branch_unwrap = true;
                }
                if matched.had_edge_argument_changes {
                    changed_operands = true;
                }
                inverted = true;
                old_block.terminator.clone_from(&block.terminator);
            } else if scalar_transfers(
                &mut old_block.terminator,
                &block.terminator,
                &boolean_unwraps,
                &mut substituted_operands,
                &mut substituted_target_params,
                &mut returned_scalar_changed,
            ) {
                changed_operands = true;
            } else {
                return body_change();
            }
        }
        for (old, new) in old_block.operations.iter_mut().zip(&block.operations) {
            if old.kind == new.kind {
                continue;
            }
            let has_call_hooks = call_has_contract_hooks(&old.kind);
            let has_op_hooks = old.static_reach_binding.is_some()
                || old.required_contract.is_some()
                || old.suspension_crossing.is_some();
            let Some(result) = old.result.scalar() else {
                let Some(edit_kind) = plain_scalar_operand_inputs(
                    &mut old.kind,
                    &new.kind,
                    tables,
                    &value_qualifications,
                    &mut substituted_operands,
                    &mut storage_substituted_operands,
                ) else {
                    return body_change();
                };
                changed_operands = true;
                let has_obligation = obligation_ops.contains(old.id);
                if has_obligation {
                    changed_obligation_op = true;
                }
                match edit_kind {
                    PlainScalarEditKind::PureScalarOperands => {}
                    PlainScalarEditKind::CallScalarArgs => {
                        if has_call_hooks {
                            changed_obligation_op = true;
                        }
                    }
                    PlainScalarEditKind::UnqualifiedStorageScalarValue => {
                        if has_obligation || storage_guarded_ops.contains(old.id) {
                            hard_storage_scalar_changed = true;
                            unproved_op_rewrite = true;
                        } else {
                            had_unqualified_storage_scalar_edit = true;
                        }
                    }
                    PlainScalarEditKind::QualifiedOrIndexedStorageScalar => {
                        hard_storage_scalar_changed = true;
                        unproved_op_rewrite = true;
                    }
                }
                continue;
            };
            let valid_constant = matches!(
                (&new.kind, result.scalar_type),
                (
                    OperationKind::BooleanConstant { .. },
                    ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
                )
            ) || matches!(
                (&new.kind, result.scalar_type),
                (OperationKind::IntegerConstant { value }, ScalarType::Integer(integer)) if integer.admits(*value)
            );
            if result.qualifications != ScalarQualificationSetId::ZERO {
                return body_change();
            }
            if pure_expr_key(&old.kind, GvnOperand::Value).is_none() {
                let pre_arith_substs_len = substituted_operands.len();
                let arithmetic_only =
                    arithmetic_inputs(&mut old.kind, &new.kind, &mut substituted_operands);
                if arithmetic_only {
                    if obligation_ops.contains(old.id) {
                        if has_op_hooks {
                            changed_obligation_op = true;
                        } else {
                            arith_obligation_substs
                                .extend_from_slice(&substituted_operands[pre_arith_substs_len..]);
                        }
                    } else {
                        unproved_op_rewrite = true;
                    }
                    changed_operands = true;
                    continue;
                }
                let Some(edit_kind) = plain_scalar_operand_inputs(
                    &mut old.kind,
                    &new.kind,
                    tables,
                    &value_qualifications,
                    &mut substituted_operands,
                    &mut storage_substituted_operands,
                ) else {
                    return body_change();
                };
                let has_obligation = obligation_ops.contains(old.id);
                if has_obligation {
                    changed_obligation_op = true;
                }
                match edit_kind {
                    PlainScalarEditKind::PureScalarOperands => {}
                    PlainScalarEditKind::CallScalarArgs => {
                        if has_call_hooks {
                            changed_obligation_op = true;
                        }
                    }
                    PlainScalarEditKind::UnqualifiedStorageScalarValue => {
                        if has_obligation || storage_guarded_ops.contains(old.id) {
                            hard_storage_scalar_changed = true;
                            unproved_op_rewrite = true;
                        } else {
                            had_unqualified_storage_scalar_edit = true;
                        }
                    }
                    PlainScalarEditKind::QualifiedOrIndexedStorageScalar => {
                        hard_storage_scalar_changed = true;
                        unproved_op_rewrite = true;
                    }
                }
                changed_operands = true;
                continue;
            }
            original_kinds.push((result.id, old.kind.clone(), result.value_type()));
            if valid_constant && is_dead_eliminable_pure_scalar(&old.kind) {
                constant_folded_pure_ops.push(ConstantFoldedPureOp {
                    operation_id: old.id,
                    result,
                    old_kind: old.kind.clone(),
                    new_kind: new.kind.clone(),
                    has_op_hooks,
                });
            } else if is_dead_eliminable_pure_scalar(&new.kind) || valid_constant {
                if obligation_ops.contains(old.id) {
                    changed_obligation_op = true;
                } else if collect_pure_operand_substitutions(
                    &old.kind,
                    &new.kind,
                    &mut substituted_operands,
                ) {
                    // Same-opcode pure operand substitution recorded for verification.
                } else if is_candidate_proof_elision_rewrite(&old.kind, &new.kind) {
                    candidate_elisions.push(CandidateElisionRewrite {
                        operation_id: old.id,
                        result,
                        old_kind: old.kind.clone(),
                        new_kind: new.kind.clone(),
                        has_op_hooks,
                    });
                } else {
                    unproved_op_rewrite = true;
                }
                changed_operands = true;
            } else {
                return body_change();
            }
            old.kind = new.kind.clone();
        }
    }
    // `cleanup_control_flow` swaps inverted conditional edge pairs inside
    // `machine.ranked_scc` and updates the corresponding cycle-component IDs
    // on `WellFoundedness` / `RankComparison` obligations. Recognize that exact
    // deterministic rewrite as `Recheck::BranchPolarity` rather than escalating
    // to `Recheck::Body` and invalidating transitive callers.
    let mut ranked_scc_changed = false;
    let mut sync_retry_changed = false;
    let mut cycle_remaps = Vec::new();
    if !swapped_pairs.is_empty()
        && before.ranked_scc != after.ranked_scc
        && let Some(mut ranked_scc) = before.ranked_scc.take()
    {
        match &mut ranked_scc {
            terminal_psi::TerminalRankedScc::Natural(cycles) => {
                for cycle in cycles {
                    let old_id =
                        terminal_semantics::control_graph::control_cycle_identity(&before, cycle);
                    let mut changed = false;
                    for &(first, second) in &swapped_pairs {
                        if let (Some(first_index), Some(second_index)) = (
                            cycle.edges.iter().position(|edge| edge.edge == first),
                            cycle.edges.iter().position(|edge| edge.edge == second),
                        ) {
                            cycle.edges.swap(first_index, second_index);
                            changed = true;
                        }
                    }
                    if changed {
                        let new_id = terminal_semantics::control_graph::control_cycle_identity(
                            &before, cycle,
                        );
                        cycle_remaps.push((old_id, new_id));
                        ranked_scc_changed = true;
                    }
                }
            }
            terminal_psi::TerminalRankedScc::SynchronizationRetry(cycles) => {
                for cycle in cycles {
                    for &(first, second) in &swapped_pairs {
                        if let (Some(first_index), Some(second_index)) = (
                            cycle.edges.iter().position(|edge| edge.edge == first),
                            cycle.edges.iter().position(|edge| edge.edge == second),
                        ) {
                            cycle.edges.swap(first_index, second_index);
                            ranked_scc_changed = true;
                            sync_retry_changed = true;
                        }
                    }
                }
            }
        }
        before.ranked_scc = Some(ranked_scc);
    }
    if let Some(before_obligations) = before_obligations {
        if before_obligations.len() != tables.obligations.len() {
            return body_change();
        }
        for ((before_id, before_row), (after_id, after_row)) in
            before_obligations.iter().zip(tables.obligations.iter())
        {
            if before_id != after_id || before_row.created_at != after_row.created_at {
                return body_change();
            }
            if before_row.kind == after_row.kind {
                continue;
            }
            let remapped = match (&before_row.kind, &after_row.kind) {
                (
                    ObligationKind::WellFoundedness { component: old_id },
                    ObligationKind::WellFoundedness { component: new_id },
                ) => cycle_remaps.contains(&(*old_id, *new_id)),
                (
                    ObligationKind::RankComparison {
                        component: old_id,
                        edge: old_edge,
                    },
                    ObligationKind::RankComparison {
                        component: new_id,
                        edge: new_edge,
                    },
                ) => old_edge == new_edge && cycle_remaps.contains(&(*old_id, *new_id)),
                _ => false,
            };
            if !remapped {
                return body_change();
            }
        }
    }
    // Exact equality after accounting for the edited kinds also checks new
    // header fields, operation identities, result types and suspension flags.
    if before != *after {
        return body_change();
    }

    let protected = protected_cache.get(after, tables);
    let extra_protected = collect_extra_protected_values(after, tables);
    let recheck_none_blocked_by_tables = !tables.quotient_soundness.is_empty();
    let needs_verifier = !substituted_operands.is_empty()
        || !storage_substituted_operands.is_empty()
        || !candidate_elisions.is_empty()
        || !constant_folded_pure_ops.is_empty();
    let verifier = if needs_verifier {
        BeforeSsaVerifier::new(
            &before,
            &original_kinds,
            tables,
            &value_qualifications,
            &boolean_unwraps,
        )
    } else {
        None
    };

    let mut elision_extra_substs: Vec<(ValueId, ValueId)> = Vec::new();
    for candidate in &candidate_elisions {
        let verified = verifier.as_ref().is_some_and(|ssa| {
            ssa.verify_proof_elision_rewrite(candidate, &mut elision_extra_substs)
        });
        if verified {
            if candidate.has_op_hooks
                || obligation_ops.contains(candidate.operation_id)
                || protected.contains(candidate.result.id)
                || extra_protected.contains(candidate.result.id)
            {
                unproved_op_rewrite = true;
            }
        } else {
            unproved_op_rewrite = true;
        }
    }

    for fold in &constant_folded_pure_ops {
        let verified_tautology = verifier
            .as_ref()
            .is_some_and(|ssa| ssa.verify_pure_tautology_fold(fold));
        if verified_tautology {
            if fold.has_op_hooks
                || obligation_ops.contains(fold.operation_id)
                || protected.contains(fold.result.id)
                || extra_protected.contains(fold.result.id)
                || recheck_none_blocked_by_tables
            {
                replaced.insert(fold.result.id);
                folded_operations.insert(fold.operation_id);
            }
        } else {
            replaced.insert(fold.result.id);
            folded_operations.insert(fold.operation_id);
        }
    }

    let storage_scalar_changed = if hard_storage_scalar_changed {
        true
    } else if had_unqualified_storage_scalar_edit {
        !verifier.as_ref().is_some_and(|ssa| {
            ssa.all_substitutions_provably_equal(
                protected,
                &extra_protected,
                &storage_substituted_operands,
            )
        })
    } else {
        false
    };

    // Independently verify whether every edit in this machine preserves Pass 1
    // proofs, scalar qualifications, Section 4 obligation goals, and ranking
    // components:
    // - pure unqualified boolean unwraps (flipped or unflipped) with unchanged
    //   `ranked_scc`,
    // - strictly dominating pure-equivalence operand substitutions (GVN /
    //   algebraic copy identities) on non-obligation pure ops, non-obligation
    //   unprotected calls, unqualified unguarded storage-scalar stores, and
    //   terminators into unqualified targets,
    // - independently proved `ProofCheckElision` negated-order and tautology
    //   rewrites on non-protected, non-obligation pure operations,
    // - dead pure scalar folds whose results are unreferenced everywhere.
    let ranked_scc_obligations_compatible = before_obligations.is_some()
        || cycle_remaps.iter().all(|&(old_id, new_id)| {
            old_id == new_id
                || !tables.obligations.values().any(|row| {
                    matches!(
                        row.kind,
                        ObligationKind::WellFoundedness { component }
                            | ObligationKind::RankComparison { component, .. }
                            if component == old_id
                    )
                })
        });
    let ranked_scc_remap_verifiable = allow_pass_two_remaps
        && !sync_retry_changed
        && !cycle_remaps.is_empty()
        && ranked_scc_obligations_compatible;
    let mut verified_seal_const_renames: Vec<(ValueId, ValueId)> = Vec::new();
    let arith_const_renames_verifiable = if arith_obligation_substs.is_empty() {
        true
    } else if !allow_pass_two_remaps || changed_obligation_op {
        false
    } else if let Some(ssa) = verifier.as_ref() {
        let mut all_identical_constants = true;
        let mut replaced_const_ids = IdSet::default();
        for &(old_value, new_value) in &arith_obligation_substs {
            if old_value == new_value
                || protected.contains(old_value)
                || protected.contains(new_value)
                || extra_protected.contains(old_value)
                || extra_protected.contains(new_value)
                || !ssa.strictly_dominates(new_value, old_value)
            {
                all_identical_constants = false;
                break;
            }
            let (Some(old_const), Some(new_const)) =
                (ssa.int_const_of(old_value), ssa.int_const_of(new_value))
            else {
                all_identical_constants = false;
                break;
            };
            if old_const != new_const {
                all_identical_constants = false;
                break;
            }
            if let Some(&(_, existing_new)) = verified_seal_const_renames
                .iter()
                .find(|&&(existing_old, _)| existing_old == old_value)
            {
                if existing_new != new_value {
                    all_identical_constants = false;
                    break;
                }
            } else {
                verified_seal_const_renames.push((old_value, new_value));
                replaced_const_ids.insert(old_value);
            }
        }
        all_identical_constants
            && !verified_seal_const_renames.is_empty()
            && replaced_values_completely_unused(
                after,
                tables,
                &replaced_const_ids,
                &IdSet::default(),
                protected,
            )
    } else {
        false
    };
    if !arith_const_renames_verifiable {
        verified_seal_const_renames.clear();
    }

    if (!ranked_scc_changed || ranked_scc_remap_verifiable)
        && !storage_scalar_changed
        && !changed_obligation_op
        && arith_const_renames_verifiable
        && !unproved_op_rewrite
        && !unproved_branch_unwrap
        && !recheck_none_blocked_by_tables
        && target_parameters_unqualified(after, &substituted_target_params, returned_scalar_changed)
        && replaced_values_completely_unused(
            after,
            tables,
            &replaced,
            &folded_operations,
            protected,
        )
    {
        let substs_proved = if substituted_operands.is_empty() && elision_extra_substs.is_empty() {
            true
        } else {
            verifier.as_ref().is_some_and(|ssa| {
                ssa.all_substitutions_provably_equal(
                    protected,
                    &extra_protected,
                    &substituted_operands,
                ) && ssa.all_substitutions_provably_equal(
                    protected,
                    &extra_protected,
                    &elision_extra_substs,
                )
            })
        };
        if substs_proved {
            return DetailedChange {
                recheck: Recheck::None,
                storage_scalar_changed: false,
                ranked_scc_changed,
                cycle_remaps: if ranked_scc_changed {
                    cycle_remaps.into_boxed_slice()
                } else {
                    Box::default()
                },
                seal_const_renames: verified_seal_const_renames.into_boxed_slice(),
            };
        }
    }

    if inverted {
        return DetailedChange {
            recheck: Recheck::BranchPolarity,
            storage_scalar_changed,
            ranked_scc_changed,
            cycle_remaps: Box::default(),
            seal_const_renames: Box::default(),
        };
    }
    if changed_operands {
        return DetailedChange {
            recheck: Recheck::ScalarInputs,
            storage_scalar_changed,
            ranked_scc_changed,
            cycle_remaps: Box::default(),
            seal_const_renames: Box::default(),
        };
    }
    DetailedChange {
        recheck: Recheck::Proofs,
        storage_scalar_changed,
        ranked_scc_changed,
        cycle_remaps: Box::default(),
        seal_const_renames: Box::default(),
    }
}

pub(super) fn apply_closure(
    closure: &mut Elaboration,
    selections: &PsiOptimizationSelections,
    monitor: &crate::reports::slow_check::SlowCheckMonitor,
) -> Result<crate::verdict::OptimizationChanges, Vec<Diagnostic>> {
    let machine_count = closure.module.machines.len();
    let scalar_qualifications = &closure.module.types.scalar_qualifications;
    let passes = selections.as_slice();
    if machine_count != closure.tables.machines.len()
        || !closure
            .module
            .machines
            .iter()
            .enumerate()
            .zip(closure.tables.machines.keys())
            .all(|((slot, machine), table_id)| {
                machine.id == table_id && usize::try_from(machine.id.get() - 1) == Ok(slot)
            })
    {
        return Err(super::optimization_publication_failure(
            "checked machines and checking tables disagree on dense identities",
        ));
    }
    let qualification_index =
        MachineQualificationProtected::from_catalog(machine_count, scalar_qualifications);
    let (mut detailed, any_edited) = {
        let _phase = monitor.phase("apply_passes");
        let optimize = |(machine, tables): (&mut TerminalMachine, &mut MachineTables)| {
            if machine.assembly_verbatim {
                return (
                    DetailedChange {
                        recheck: Recheck::None,
                        storage_scalar_changed: false,
                        ranked_scc_changed: false,
                        cycle_remaps: Box::default(),
                        seal_const_renames: Box::default(),
                    },
                    false,
                );
            }
            let qualification_values = qualification_index.values_for(machine.id);
            let mut protected_cache = LazyProtectedValues::new(qualification_values);
            let mut snapshot = LazyMachineSnapshot::default();
            for &pass in passes {
                apply_pass_to_machine_lazy(
                    pass,
                    machine,
                    tables,
                    &mut protected_cache,
                    &mut snapshot,
                );
            }
            let Some((before, before_obligations)) = snapshot.into_parts() else {
                return (
                    DetailedChange {
                        recheck: Recheck::None,
                        storage_scalar_changed: false,
                        ranked_scc_changed: false,
                        cycle_remaps: Box::default(),
                        seal_const_renames: Box::default(),
                    },
                    false,
                );
            };
            (
                classify_changes_detailed(
                    before,
                    before_obligations.as_ref(),
                    machine,
                    tables,
                    &mut protected_cache,
                    true,
                ),
                true,
            )
        };
        let machines = &mut closure.module.machines;
        let tables = closure.tables.machines.values_mut();
        let changes: Vec<_> = if worker_budget::current_workers() > 1 && machine_count >= 16 {
            use worker_budget::prelude::*;
            machines
                .par_iter_mut()
                .zip_eq(tables.par_iter_mut())
                .map(optimize)
                .collect()
        } else {
            machines.iter_mut().zip(tables).map(optimize).collect()
        };
        let mut any_edited = false;
        let all_changes: Vec<_> = changes
            .into_iter()
            .map(|(change, edited)| {
                any_edited |= edited;
                change
            })
            .collect();
        (all_changes, any_edited)
    };
    let _phase = monitor.phase("refresh_suspension_frontiers");
    if any_edited && refresh_suspension_frontiers(&mut closure.module)? {
        for (machine, change) in closure.module.machines.iter().zip(&mut detailed) {
            if machine
                .operations()
                .any(|operation| operation.suspension_crossing.is_some())
            {
                change.recheck = Recheck::Body;
                change.storage_scalar_changed = true;
                change.ranked_scc_changed = true;
                change.cycle_remaps = Box::default();
                change.seal_const_renames = Box::default();
            }
        }
    }
    let mut rechecks = Vec::with_capacity(detailed.len());
    let mut storage_scalar_changed = Vec::with_capacity(detailed.len());
    let mut ranked_scc_changed = Vec::with_capacity(detailed.len());
    let mut ranked_scc_remaps = Vec::new();
    let mut seal_const_renames = Vec::new();
    for (slot_index, item) in detailed.into_iter().enumerate() {
        if item.recheck == Recheck::None && !item.cycle_remaps.is_empty() {
            ranked_scc_remaps.push((slot_index, item.cycle_remaps));
        }
        if item.recheck == Recheck::None && !item.seal_const_renames.is_empty() {
            seal_const_renames.push((slot_index, item.seal_const_renames));
        }
        rechecks.push(item.recheck);
        storage_scalar_changed.push(item.storage_scalar_changed);
        ranked_scc_changed.push(item.ranked_scc_changed);
    }
    Ok(crate::verdict::OptimizationChanges {
        rechecks,
        storage_scalar_changed: storage_scalar_changed.into_boxed_slice(),
        ranked_scc_changed: ranked_scc_changed.into_boxed_slice(),
        ranked_scc_remaps: ranked_scc_remaps.into_boxed_slice(),
        seal_const_renames: seal_const_renames.into_boxed_slice(),
    })
}

fn apply_pass_to_machine_lazy(
    pass: PsiOptimization,
    machine: &mut TerminalMachine,
    tables: &mut MachineTables,
    protected_cache: &mut LazyProtectedValues<'_>,
    snapshot: &mut LazyMachineSnapshot,
) {
    match pass {
        PsiOptimization::ControlFlowCleanup => {
            cleanup_control_flow_lazy(machine, tables, snapshot);
        }
        PsiOptimization::SparseConditionalConstantPropagation => {
            propagate_constants_lazy(machine, tables, protected_cache, snapshot);
        }
        PsiOptimization::CopyPropagation => {
            propagate_copies_lazy(machine, tables, protected_cache, snapshot);
        }
        PsiOptimization::GlobalValueNumbering => {
            number_global_values_lazy(machine, tables, protected_cache, snapshot);
        }
        PsiOptimization::DeadPureScalarElimination => {
            eliminate_dead_pure_scalars_lazy(machine, tables, protected_cache, snapshot);
        }
        PsiOptimization::ProofCheckElision => {
            elide_proof_checks_lazy(machine, tables, protected_cache, snapshot);
        }
        PsiOptimization::LoopInvariantScalarMotion => {
            hoist_loop_invariant_scalars_lazy(machine, tables, protected_cache, snapshot);
        }
        PsiOptimization::StateSpecialization => {
            specialization::apply_lazy(
                machine,
                tables,
                protected_cache,
                specialization::Mode::State,
                snapshot,
            );
        }
        PsiOptimization::RepresentationSpecialization => {
            specialization::apply_lazy(
                machine,
                tables,
                protected_cache,
                specialization::Mode::Representation,
                snapshot,
            );
        }
    }
}

/// Rewriting uses changes the values live across an existing suspension.
/// Keep each crossing and its operation identity for the independent recheck.
fn refresh_suspension_frontiers(
    module: &mut terminal_psi::TerminalModule,
) -> Result<bool, Vec<Diagnostic>> {
    use terminal_semantics::suspension_frontier::{MachineFrontiers, call_site};

    let plan_count = module.execution.suspension_call_plans.len();
    if plan_count == 0 {
        return Ok(false);
    }
    let mut plans = Vec::with_capacity(plan_count);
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
    if plans.len() != plan_count {
        return Err(super::optimization_publication_failure(
            "rewrite changed suspension crossing count",
        ));
    }
    plans.sort_by_key(|plan| (plan.operation, plan.crossing));
    module.execution.suspension_call_sites =
        plans.iter().map(|plan| call_site(module, plan)).collect();
    let changed = module.execution.suspension_call_plans != plans;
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
    Ok(changed)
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
    fn scalar_reuse_requires_dead_results_and_exact_control_and_storage() {
        use super::{OperationKind, Recheck, Terminator, classify_changes};
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(input: bool8) -> bool8 { !input }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|machine| {
                machine
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
            })
            .expect("boolean negation");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let classify = |before: &terminal_psi::TerminalMachine,
                        after: &terminal_psi::TerminalMachine| {
            classify_changes(
                before.clone(),
                after,
                tables,
                &lowered.module.types.scalar_qualifications,
            )
        };
        let mut folded = machine.clone();
        let block = folded
            .blocks
            .iter_mut()
            .find(|block| {
                block
                    .operations
                    .iter()
                    .any(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
            })
            .unwrap();
        let operation = block
            .operations
            .iter_mut()
            .find(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
            .unwrap();
        operation.kind = OperationKind::BooleanConstant { value: false };
        assert_eq!(classify(machine, machine), Recheck::None);
        assert_eq!(classify(machine, &folded), Recheck::Proofs);

        let mut dead = machine.clone();
        let returned = dead.parameters[0].id;
        let exit = dead
            .blocks
            .iter_mut()
            .find(|block| matches!(block.terminator, Terminator::Return { .. }))
            .unwrap();
        let Terminator::Return { value, .. } = &mut exit.terminator else {
            unreachable!()
        };
        *value = returned;
        assert_eq!(classify(machine, &dead), Recheck::ScalarInputs);
        let mut changed_edge = dead.clone();
        for block in &mut changed_edge.blocks {
            if let Terminator::Return { edge, .. } = &mut block.terminator {
                *edge = semantic_vocabulary::EdgeId::new(edge.get() + 1).unwrap();
            }
        }
        assert_eq!(classify(&dead, &changed_edge), Recheck::Body);
        let mut eliminated = dead.clone();
        let mut folded_value_id = None;
        for block in &mut eliminated.blocks {
            for operation in &mut block.operations {
                if matches!(operation.kind, OperationKind::BooleanNot { .. }) {
                    if let terminal_psi::OperationResult::Scalar(result) = operation.result {
                        folded_value_id = Some(result.id);
                    }
                    operation.kind = OperationKind::BooleanConstant { value: false };
                }
            }
        }
        let folded_value_id = folded_value_id.expect("BooleanNot produces a scalar result");
        assert_eq!(classify(&dead, &eliminated), Recheck::None);
        // Empty or unrelated `index_arguments` must not block `Recheck::None`.
        let mut unrelated_index_inputs = tables.clone();
        unrelated_index_inputs.index_arguments =
            Some(std::sync::Arc::new(terminal_check_tables::IndexArguments {
                scalars: vec![(
                    symbols::SymbolHandle::from_arena_index(0),
                    semantic_vocabulary::ScalarTerm::Value {
                        id: returned,
                        scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    },
                )],
                operations: Vec::new(),
            }));
        assert_eq!(
            classify_changes(
                dead.clone(),
                &eliminated,
                &unrelated_index_inputs,
                &lowered.module.types.scalar_qualifications,
            ),
            Recheck::None
        );
        // Negative soundness twin: referencing the folded `ValueId` in
        // `index_arguments.scalars` MUST fail closed and force `Recheck::Proofs`.
        let mut referencing_index_inputs = tables.clone();
        referencing_index_inputs.index_arguments =
            Some(std::sync::Arc::new(terminal_check_tables::IndexArguments {
                scalars: vec![(
                    symbols::SymbolHandle::from_arena_index(0),
                    semantic_vocabulary::ScalarTerm::Value {
                        id: folded_value_id,
                        scalar_type: semantic_vocabulary::ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        ),
                    },
                )],
                operations: Vec::new(),
            }));
        assert_eq!(
            classify_changes(
                dead.clone(),
                &eliminated,
                &referencing_index_inputs,
                &lowered.module.types.scalar_qualifications,
            ),
            Recheck::Proofs
        );
        // `quotient_soundness` remains unconditionally fail-closed.
        let mut quotient_inputs = tables.clone();
        quotient_inputs
            .quotient_soundness
            .push(terminal_check_tables::QuotientSoundness {
                classes: semantic_vocabulary::ClauseIdentity {
                    values: Vec::new(),
                    left: 0,
                    right: 0,
                },
                related: semantic_vocabulary::ClauseIdentity {
                    values: Vec::new(),
                    left: 0,
                    right: 0,
                },
            });
        assert_eq!(
            classify_changes(
                dead.clone(),
                &eliminated,
                &quotient_inputs,
                &lowered.module.types.scalar_qualifications,
            ),
            Recheck::Proofs
        );
        eliminated
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .next()
            .unwrap()
            .static_reach_binding = Some(1);
        assert_eq!(classify(&dead, &eliminated), Recheck::Body);
    }

    #[test]
    fn complement_preserves_both_edges_but_still_requires_local_verification() {
        use super::{OperationKind, Recheck, Terminator, classify_changes};
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(input: bool8) -> u64 { let value: u64 = match !input { true -> 1u64, false -> 2u64, }; value }",
        );
        // A source match may test a Boolean through a comparison. Build
        // the direct complement in Psi so the test is independent of that
        // lowering choice. Swapping the arms preserves the original behavior.
        let (mut machine, position) = lowered
            .module
            .machines
            .iter()
            .find_map(|machine| {
                machine
                    .blocks
                    .iter()
                    .position(|block| matches!(block.terminator, Terminator::Conditional { .. }))
                    .map(|position| (machine.clone(), position))
            })
            .expect("branch");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let mut result = machine.parameters[0];
        result.id = ValueId::new(tables.values.len() as u64 + 1).unwrap();
        let operation = semantic_vocabulary::OperationId::new(
            machine
                .operations()
                .map(|row| row.id.get())
                .max()
                .unwrap_or(0)
                + 1,
        )
        .unwrap();
        let block = &mut machine.blocks[position];
        let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &mut block.terminator
        else {
            unreachable!()
        };
        let operand = std::mem::replace(condition, result.id);
        block.operations.push(terminal_psi::Operation::unsuspended(
            operation,
            terminal_psi::OperationResult::Scalar(result),
            OperationKind::BooleanNot { operand },
        ));
        std::mem::swap(when_true, when_false);
        let mut changed = machine.clone();
        let Terminator::Conditional {
            condition,
            when_true,
            when_false,
        } = &mut changed.blocks[position].terminator
        else {
            unreachable!()
        };
        *condition = operand;
        std::mem::swap(when_true, when_false);
        let classify = |body: &terminal_psi::TerminalMachine| {
            classify_changes(
                machine.clone(),
                body,
                lowered.tables.machines.get(machine.id).unwrap(),
                &lowered.module.types.scalar_qualifications,
            )
        };
        assert_eq!(classify(&changed), Recheck::BranchPolarity);
        let Terminator::Conditional {
            when_true,
            when_false,
            ..
        } = &mut changed.blocks[position].terminator
        else {
            unreachable!()
        };
        when_true.target = semantic_vocabulary::BlockId::new(
            when_true.target.get().max(when_false.target.get()) + 1,
        )
        .unwrap();
        assert_eq!(classify(&changed), Recheck::Body);
    }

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
    fn plain_scalar_storage_operand_edits_classify_as_scalar_inputs_and_structural_edits_stay_body()
    {
        use super::{OperationKind, Recheck, classify_changes};
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "data Pair { left: u64; right: u64; }\n\
             machine entry(pair: @mutable Pair, first: u64, second: u64) -> u64 {\n\
                 pair.left = first;\n\
                 let built: Pair = Pair { left: first, right: second };\n\
                 built.left\n\
             }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|machine| {
                machine.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::StructuralScalarFieldStore { .. }
                    )
                })
            })
            .expect("machine with structural scalar field store");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let first_param = machine.parameters[0].id;
        let second_param = machine.parameters[1].id;
        assert_ne!(first_param, second_param);

        // Replacing a plain u64 operand in a scalar field store needs scalar + proof recheck only.
        let mut scalar_edit = machine.clone();
        for block in &mut scalar_edit.blocks {
            for operation in &mut block.operations {
                if let OperationKind::StructuralScalarFieldStore { value, .. } = &mut operation.kind
                {
                    *value = if *value == first_param {
                        second_param
                    } else {
                        first_param
                    };
                }
            }
        }
        assert_eq!(
            classify_changes(
                machine.clone(),
                &scalar_edit,
                tables,
                &lowered.module.types.scalar_qualifications,
            ),
            Recheck::ScalarInputs
        );

        // Changing the destination field identity must fail closed to a full Body recheck.
        let mut field_edit = machine.clone();
        for block in &mut field_edit.blocks {
            for operation in &mut block.operations {
                if let OperationKind::StructuralScalarFieldStore { field, .. } = &mut operation.kind
                {
                    *field = semantic_vocabulary::StructuralFieldId::new(field.get() + 1).unwrap();
                }
            }
        }
        assert_eq!(
            classify_changes(
                machine.clone(),
                &field_edit,
                tables,
                &lowered.module.types.scalar_qualifications,
            ),
            Recheck::Body
        );
    }

    #[test]
    fn value_state_readers_idset_dedups_and_iterates_in_ascending_order() {
        use super::{BlockId, ValueState};

        let mut state = ValueState::default();
        let block_1 = BlockId::new(1).unwrap();
        let block_64 = BlockId::new(64).unwrap();
        let block_65 = BlockId::new(65).unwrap();
        let block_130 = BlockId::new(130).unwrap();

        for block in [block_130, block_64, block_1, block_65, block_64, block_1] {
            state.readers.insert(block);
        }
        let ordered: Vec<BlockId> = state.readers.iter().collect();
        assert_eq!(ordered, vec![block_1, block_64, block_65, block_130]);
    }

    #[test]
    fn classify_changes_plain_call_scalar_substitution_and_callee_edit_fail_closed() {
        use super::{OperationKind, Recheck, classify_changes};
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine helper(input: u64) -> u64 { input }\n\
             machine entry(first: u64, second: u64) -> u64 { helper(first) }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|machine| {
                machine
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::Call { .. }))
                    && machine.parameters.len() == 2
            })
            .expect("caller machine with two scalar parameters");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let second_param = machine.parameters[1].id;

        // Swapping one plain unqualified u64 call argument needs scalar + proof recheck only.
        let mut scalar_arg_edit = machine.clone();
        for block in &mut scalar_arg_edit.blocks {
            for operation in &mut block.operations {
                if let OperationKind::Call { arguments, .. } = &mut operation.kind {
                    arguments[0] = second_param;
                }
            }
        }
        assert_eq!(
            classify_changes(
                machine.clone(),
                &scalar_arg_edit,
                tables,
                &lowered.module.types.scalar_qualifications,
            ),
            Recheck::ScalarInputs
        );

        // Changing the call's callee identity must fail closed to a full Body recheck.
        let mut callee_edit = machine.clone();
        for block in &mut callee_edit.blocks {
            for operation in &mut block.operations {
                if let OperationKind::Call { callee, .. } = &mut operation.kind {
                    *callee = semantic_vocabulary::MachineId::new(callee.get() + 1).unwrap();
                }
            }
        }
        assert_eq!(
            classify_changes(
                machine.clone(),
                &callee_edit,
                tables,
                &lowered.module.types.scalar_qualifications,
            ),
            Recheck::Body
        );
    }

    #[test]
    fn boolean_unwrap_preserves_proofs_and_tampered_polarity_fails_closed() {
        use super::{
            OperationKind, Recheck, Terminator, classify_changes, cleanup_control_flow,
            eliminate_dead_pure_scalars,
        };
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(flag: bool8) -> u64 {                 let inverted: bool8 = !flag;                 let out: u64 = match inverted { true -> 10u64, false -> 20u64, }; out              }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
                    && candidate
                        .blocks
                        .iter()
                        .any(|block| matches!(block.terminator, Terminator::Conditional { .. }))
            })
            .expect("machine with negated conditional branch");
        let mut tables = lowered.tables.machines.get(machine.id).unwrap().clone();
        let qualifications = &lowered.module.types.scalar_qualifications;

        // Genuine ControlFlowCleanup + DCE unwrapping `!flag` preserves Pass 1 proofs.
        let mut optimized = machine.clone();
        cleanup_control_flow(&mut optimized, &mut tables);
        eliminate_dead_pure_scalars(&mut optimized, &tables, qualifications);
        assert_ne!(
            *machine, optimized,
            "optimizer must rewrite the negated branch"
        );
        assert_eq!(
            classify_changes(machine.clone(), &optimized, &tables, qualifications),
            Recheck::None
        );

        // Tamper 1: replace condition with `flag` WITHOUT swapping true/false edges.
        let mut wrong_polarity = optimized.clone();
        for block in &mut wrong_polarity.blocks {
            if let Terminator::Conditional {
                when_true,
                when_false,
                ..
            } = &mut block.terminator
            {
                std::mem::swap(when_true, when_false);
            }
        }
        assert_ne!(
            classify_changes(machine.clone(), &wrong_polarity, &tables, qualifications),
            Recheck::None,
            "unswapped inverted polarity must fail closed"
        );

        // Tamper 2: swap edges on the original branch WITHOUT unwrapping a negation.
        let mut raw_swap = machine.clone();
        for block in &mut raw_swap.blocks {
            if let Terminator::Conditional {
                when_true,
                when_false,
                ..
            } = &mut block.terminator
            {
                std::mem::swap(when_true, when_false);
            }
        }
        assert_eq!(
            classify_changes(machine.clone(), &raw_swap, &tables, qualifications),
            Recheck::Body
        );
    }

    #[test]
    fn dominating_gvn_substitution_preserves_proofs_and_nondominating_or_obligation_edits_fail_closed()
     {
        use super::{
            OperationKind, Recheck, classify_changes, eliminate_dead_pure_scalars,
            number_global_values,
        };
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(left: u64, right: u64, other: u64) -> u64 {                 let first_sum: u64 = left +% right;                 let second_sum: u64 = left +% right;                 let distinct_sum: u64 = left +% other;                 (first_sum +% second_sum) +% distinct_sum              }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|candidate| candidate.parameters.len() == 3)
            .expect("machine with duplicate wrapping sums");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let qualifications = &lowered.module.types.scalar_qualifications;

        // Genuine GVN + DCE replacing `second_sum` with dominating `first_sum` preserves proofs.
        let mut optimized = machine.clone();
        number_global_values(&mut optimized, tables, qualifications);
        eliminate_dead_pure_scalars(&mut optimized, tables, qualifications);
        assert_ne!(*machine, optimized, "GVN must deduplicate identical sums");
        assert_eq!(
            classify_changes(machine.clone(), &optimized, tables, qualifications),
            Recheck::None
        );

        // Identify first_sum, second_sum, and distinct_sum result IDs.
        let mut sum_ids = Vec::new();
        for block in &machine.blocks {
            for operation in &block.operations {
                if matches!(operation.kind, OperationKind::WrappingIntegerAdd { .. })
                    && let Some(result) = operation.result.scalar()
                {
                    sum_ids.push(result.id);
                }
            }
        }
        let first_sum = sum_ids[0];
        let second_sum = sum_ids[1];
        let distinct_sum = sum_ids[2];

        // Negative 1: replacing `second_sum` with non-equal `distinct_sum` must fail closed.
        let mut non_equal = machine.clone();
        for block in &mut non_equal.blocks {
            for operation in &mut block.operations {
                operation.kind.map_scalar_uses(&mut |operand| {
                    if operand == second_sum {
                        distinct_sum
                    } else {
                        operand
                    }
                });
            }
        }
        assert_eq!(
            classify_changes(machine.clone(), &non_equal, tables, qualifications),
            Recheck::ScalarInputs
        );

        // Negative 2: replacing earlier `first_sum` with later non-dominating `second_sum`
        // must fail closed even though both compute `left +% right`.
        let mut non_dominating = machine.clone();
        for block in &mut non_dominating.blocks {
            for operation in &mut block.operations {
                operation.kind.map_scalar_uses(&mut |operand| {
                    if operand == first_sum {
                        second_sum
                    } else {
                        operand
                    }
                });
            }
        }
        assert_eq!(
            classify_changes(machine.clone(), &non_dominating, tables, qualifications),
            Recheck::ScalarInputs
        );

        // Negative 3: substituting an operand on an obligation-bearing `ExactIntegerAdd`
        // changes its Section 4 seal goal and must re-check (`Recheck::ScalarInputs`).
        let checked_lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(left: u64) -> u64 requires left < 100u64 {                 let first_inc: u64 = left +% 1u64;                 let second_inc: u64 = left +% 1u64;                 second_inc + first_inc              }",
        );
        let checked_machine = checked_lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate.operations().any(|operation| {
                    matches!(operation.kind, OperationKind::ExactIntegerAdd { .. })
                })
            })
            .expect("machine with ExactIntegerAdd");
        let checked_tables = checked_lowered
            .tables
            .machines
            .get(checked_machine.id)
            .unwrap();
        let checked_quals = &checked_lowered.module.types.scalar_qualifications;
        let mut checked_opt = checked_machine.clone();
        number_global_values(&mut checked_opt, checked_tables, checked_quals);
        eliminate_dead_pure_scalars(&mut checked_opt, checked_tables, checked_quals);
        assert_ne!(*checked_machine, checked_opt);
        assert_eq!(
            classify_changes(
                checked_machine.clone(),
                &checked_opt,
                checked_tables,
                checked_quals
            ),
            Recheck::ScalarInputs
        );
    }

    #[test]
    fn dead_pure_scalar_fold_with_crash_terminator_checks_site_guard_references() {
        use super::{OperationKind, Recheck, Terminator, classify_changes};
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(value: u64) -> u64 crashes? Trap {                 let dead_copy: u64 = value +% 7u64;                 let out: u64 = match value == 0u64 { true -> { crash Trap; }, false -> value, }; out              }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate
                    .blocks
                    .iter()
                    .any(|block| matches!(block.terminator, Terminator::Crash { .. }))
                    && candidate.operations().any(|operation| {
                        matches!(operation.kind, OperationKind::WrappingIntegerAdd { .. })
                    })
            })
            .expect("machine with Crash terminator and dead wrapping add");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let qualifications = &lowered.module.types.scalar_qualifications;

        // Folding the genuinely unused pure scalar op despite a Crash terminator is sound.
        let mut folded = machine.clone();
        let mut folded_value = None;
        for block in &mut folded.blocks {
            for operation in &mut block.operations {
                if matches!(operation.kind, OperationKind::WrappingIntegerAdd { .. })
                    && let Some(result) = operation.result.scalar()
                {
                    folded_value = Some(result.id);
                    operation.kind = OperationKind::IntegerConstant {
                        value: super::IntegerValue::Unsigned(0),
                    };
                }
            }
        }
        let folded_value = folded_value.expect("dead add result");
        assert_eq!(
            classify_changes(machine.clone(), &folded, tables, qualifications),
            Recheck::None
        );

        // If `tables.record_index_equalities` or `contract.requires` references
        // the folded value, it must fail closed to `Recheck::Proofs`.
        let u64_type = super::ScalarType::Integer(
            super::IntegerType::new(super::IntegerSign::Unsigned, 64).unwrap(),
        );
        let folded_ref_prop = semantic_vocabulary::Proposition::Equal(
            semantic_vocabulary::ScalarTerm::value(folded_value, u64_type),
            semantic_vocabulary::ScalarTerm::value(machine.parameters[0].id, u64_type),
        );
        let mut referenced_tables = tables.clone();
        referenced_tables
            .record_index_equalities
            .push(folded_ref_prop.clone());
        assert_eq!(
            classify_changes(machine.clone(), &folded, &referenced_tables, qualifications),
            Recheck::Proofs
        );
        let mut protected_before = machine.clone();
        protected_before
            .contract
            .requires
            .push(folded_ref_prop.clone());
        let mut protected_folded = folded.clone();
        protected_folded.contract.requires.push(folded_ref_prop);
        assert_eq!(
            classify_changes(protected_before, &protected_folded, tables, qualifications),
            Recheck::Proofs
        );
    }

    #[test]
    fn unqualified_storage_and_call_gvn_qualify_for_recheck_none_and_protected_or_obligation_edits_fail_closed()
     {
        use super::{
            OperationKind, Recheck, classify_changes_with_details, eliminate_dead_pure_scalars,
            number_global_values,
        };
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "data Pair { left: u64; right: u64; }\n\
             machine entry(pair: @mutable Pair, first: u64, second: u64) -> u64 {\n\
                 let sum_one: u64 = first +% second;\n\
                 let sum_two: u64 = first +% second;\n\
                 let distinct: u64 = first +% 9u64;\n\
                 pair.left = sum_two;\n\
                 sum_one +% distinct\n\
             }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate.operations().any(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::StructuralScalarFieldStore { .. }
                    )
                })
            })
            .expect("machine with StructuralScalarFieldStore");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let qualifications = &lowered.module.types.scalar_qualifications;

        // Positive twin 1: GVN + DCE replacing `sum_two` with strictly dominating
        // equal `sum_one` inside an unqualified, unguarded `StructuralScalarFieldStore`
        // qualifies for `Recheck::None` and keeps `storage_scalar_changed == false`.
        let mut optimized = machine.clone();
        number_global_values(&mut optimized, tables, qualifications);
        eliminate_dead_pure_scalars(&mut optimized, tables, qualifications);
        assert_ne!(*machine, optimized);
        let positive =
            classify_changes_with_details(machine.clone(), &optimized, tables, qualifications);
        assert_eq!(positive.recheck, Recheck::None);
        assert!(!positive.storage_scalar_changed);

        // Negative twin 1a: if the store operation is guarded by mutable omission
        // tracking, it MUST fail closed out of `Recheck::None` and mark
        // `storage_scalar_changed = true`.
        let store_op = machine
            .operations()
            .find(|operation| {
                matches!(
                    operation.kind,
                    OperationKind::StructuralScalarFieldStore { .. }
                )
            })
            .expect("store op")
            .id;
        let mut guarded_tables = tables.clone();
        guarded_tables.mutable_omission_constructions.push(store_op);
        let guarded = classify_changes_with_details(
            machine.clone(),
            &optimized,
            &guarded_tables,
            qualifications,
        );
        assert_eq!(guarded.recheck, Recheck::ScalarInputs);
        assert!(guarded.storage_scalar_changed);

        // Negative twin 1b: substituting `sum_two` with a non-equal scalar
        // (`distinct`) in `StructuralScalarFieldStore` MUST fail closed.
        let mut add_ids = Vec::new();
        for block in &machine.blocks {
            for operation in &block.operations {
                if matches!(operation.kind, OperationKind::WrappingIntegerAdd { .. })
                    && let Some(result) = operation.result.scalar()
                {
                    add_ids.push(result.id);
                }
            }
        }
        let distinct_id = add_ids[2];
        let mut unproved_store = machine.clone();
        for block in &mut unproved_store.blocks {
            for operation in &mut block.operations {
                if let OperationKind::StructuralScalarFieldStore { value, .. } = &mut operation.kind
                {
                    *value = distinct_id;
                }
            }
        }
        let unproved =
            classify_changes_with_details(machine.clone(), &unproved_store, tables, qualifications);
        assert_eq!(unproved.recheck, Recheck::ScalarInputs);
        assert!(unproved.storage_scalar_changed);

        // Positive + negative twins for non-obligation `Call` operand GVN substitution.
        let call_lowered = crate::test_pipeline::lower_entry_with_core(
            "machine helper(input: u64) -> u64 { input }\n\
             machine entry(first: u64, second: u64) -> u64 {\n\
                 let sum_one: u64 = first +% second;\n\
                 let sum_two: u64 = first +% second;\n\
                 helper(sum_two) +% sum_one\n\
             }",
        );
        let call_machine = call_lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::Call { .. }))
            })
            .expect("caller machine");
        let call_tables = call_lowered.tables.machines.get(call_machine.id).unwrap();
        let call_quals = &call_lowered.module.types.scalar_qualifications;
        let mut call_sums = Vec::new();
        for block in &call_machine.blocks {
            for operation in &block.operations {
                if matches!(operation.kind, OperationKind::WrappingIntegerAdd { .. })
                    && let Some(result) = operation.result.scalar()
                {
                    call_sums.push(result.id);
                }
            }
        }
        let call_sum_one = call_sums[0];
        let call_sum_two = call_sums[1];
        let mut call_edited = call_machine.clone();
        for block in &mut call_edited.blocks {
            for operation in &mut block.operations {
                if let OperationKind::Call { arguments, .. } = &mut operation.kind {
                    for argument in arguments.iter_mut() {
                        if *argument == call_sum_two {
                            *argument = call_sum_one;
                        }
                    }
                }
            }
        }
        // Negative twin 2a: while `tables.invocations` references `call_sum_two`
        // (putting it in `protected_values`), `Recheck::None` MUST be refused.
        let call_protected = classify_changes_with_details(
            call_machine.clone(),
            &call_edited,
            call_tables,
            call_quals,
        );
        assert_eq!(call_protected.recheck, Recheck::ScalarInputs);

        // Positive twin 2b: when the non-obligation call has no protected/invocation
        // reference pinning `call_sum_two`, the proved GVN substitution qualifies for
        // `Recheck::None`.
        let mut unprotected_call_tables = call_tables.clone();
        unprotected_call_tables.invocations = Default::default();
        let call_unprotected = classify_changes_with_details(
            call_machine.clone(),
            &call_edited,
            &unprotected_call_tables,
            call_quals,
        );
        assert_eq!(call_unprotected.recheck, Recheck::None);

        // Negative twin 2c: if `call_sum_two` has a non-zero `ScalarQualificationSetId`,
        // `Recheck::None` MUST fail closed.
        let mut qualified_before = call_machine.clone();
        let mut qualified_after = call_edited.clone();
        let non_zero_qual = semantic_vocabulary::ScalarQualificationSetId::new(1);
        for target_machine in [&mut qualified_before, &mut qualified_after] {
            for block in &mut target_machine.blocks {
                for operation in &mut block.operations {
                    if let terminal_psi::OperationResult::Scalar(result) = &mut operation.result
                        && result.id == call_sum_two
                    {
                        result.qualifications = non_zero_qual;
                    }
                }
            }
        }
        let call_qual_mismatch = classify_changes_with_details(
            qualified_before,
            &qualified_after,
            &unprotected_call_tables,
            call_quals,
        );
        assert_eq!(call_qual_mismatch.recheck, Recheck::Body);
    }

    #[test]
    fn proof_check_elision_negated_order_and_tautology_qualify_for_recheck_none_and_tampered_or_protected_fail_closed()
     {
        use super::{
            OperationKind, Recheck, classify_changes_with_details, elide_proof_checks,
            eliminate_dead_pure_scalars,
        };
        // Positive twin 1: `!(left < right) -> right <= left` + DCE qualifies for `Recheck::None`.
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(left: u64, right: u64) -> bool8 {\n\
                 let less: bool8 = left < right;\n\
                 !less\n\
             }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
                    && candidate.operations().any(|operation| {
                        matches!(operation.kind, OperationKind::IntegerLessThan { .. })
                    })
            })
            .expect("machine with !(left < right)");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let qualifications = &lowered.module.types.scalar_qualifications;
        let mut elided = machine.clone();
        elide_proof_checks(&mut elided, tables, qualifications);
        eliminate_dead_pure_scalars(&mut elided, tables, qualifications);
        assert_ne!(*machine, elided);
        let ok_negated_order =
            classify_changes_with_details(machine.clone(), &elided, tables, qualifications);
        assert_eq!(ok_negated_order.recheck, Recheck::None);

        // Negative twin 1a: tampering `!(left < right)` to `left <= right` (wrong operand order)
        // MUST fail closed out of `Recheck::None`.
        let mut tampered_order = elided.clone();
        for block in &mut tampered_order.blocks {
            for operation in &mut block.operations {
                if let OperationKind::IntegerLessOrEqual { left, right } = &mut operation.kind {
                    std::mem::swap(left, right);
                }
            }
        }
        let bad_order =
            classify_changes_with_details(machine.clone(), &tampered_order, tables, qualifications);
        assert_eq!(bad_order.recheck, Recheck::ScalarInputs);

        // Negative twin 1b: if the elided result is pinned in `contract.requires`
        // (`protected_values`), `Recheck::None` MUST be refused.
        let elided_result = machine
            .operations()
            .find(|operation| matches!(operation.kind, OperationKind::BooleanNot { .. }))
            .and_then(|operation| operation.result.scalar())
            .expect("BooleanNot result");
        let bool_prop = semantic_vocabulary::Proposition::Equal(
            semantic_vocabulary::ScalarTerm::value(elided_result.id, elided_result.scalar_type),
            semantic_vocabulary::ScalarTerm::Boolean(true),
        );
        let mut protected_before = machine.clone();
        protected_before.contract.requires.push(bool_prop.clone());
        let mut protected_after = elided.clone();
        protected_after.contract.requires.push(bool_prop);
        let protected_elision = classify_changes_with_details(
            protected_before,
            &protected_after,
            tables,
            qualifications,
        );
        assert_eq!(protected_elision.recheck, Recheck::ScalarInputs);

        // Positive twin 2: `(flag == false) -> !flag` qualifies for `Recheck::None`.
        let eq_false_lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(flag: bool8) -> bool8 { flag == false }",
        );
        let eq_false_machine = eq_false_lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::BooleanEqual { .. }))
            })
            .expect("machine with flag == false");
        let eq_false_tables = eq_false_lowered
            .tables
            .machines
            .get(eq_false_machine.id)
            .unwrap();
        let eq_false_quals = &eq_false_lowered.module.types.scalar_qualifications;
        let mut eq_false_elided = eq_false_machine.clone();
        elide_proof_checks(&mut eq_false_elided, eq_false_tables, eq_false_quals);
        assert_ne!(*eq_false_machine, eq_false_elided);
        let ok_eq_false = classify_changes_with_details(
            eq_false_machine.clone(),
            &eq_false_elided,
            eq_false_tables,
            eq_false_quals,
        );
        assert_eq!(ok_eq_false.recheck, Recheck::None);

        // Positive twin 3 + negative twin 3: `value <= value -> true` qualifies for
        // `Recheck::None` even when returned, while tampering it to `false` fails closed.
        let tautology_lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry(value: u64) -> bool8 { value <= value }",
        );
        let tautology_machine = tautology_lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate.operations().any(|operation| {
                    matches!(operation.kind, OperationKind::IntegerLessOrEqual { .. })
                })
            })
            .expect("machine with value <= value");
        let tautology_tables = tautology_lowered
            .tables
            .machines
            .get(tautology_machine.id)
            .unwrap();
        let tautology_quals = &tautology_lowered.module.types.scalar_qualifications;
        let mut tautology_elided = tautology_machine.clone();
        elide_proof_checks(&mut tautology_elided, tautology_tables, tautology_quals);
        assert_ne!(*tautology_machine, tautology_elided);
        let ok_tautology = classify_changes_with_details(
            tautology_machine.clone(),
            &tautology_elided,
            tautology_tables,
            tautology_quals,
        );
        assert_eq!(ok_tautology.recheck, Recheck::None);

        let mut tampered_tautology = tautology_elided.clone();
        for block in &mut tampered_tautology.blocks {
            for operation in &mut block.operations {
                if let OperationKind::BooleanConstant { value } = &mut operation.kind {
                    *value = false;
                }
            }
        }
        let bad_tautology = classify_changes_with_details(
            tautology_machine.clone(),
            &tampered_tautology,
            tautology_tables,
            tautology_quals,
        );
        assert_eq!(bad_tautology.recheck, Recheck::Proofs);
    }

    #[test]
    fn lazy_apply_closure_avoids_snapshots_for_untouched_machines_and_rechecks_edited_obligation_machines()
     {
        use super::{
            LazyMachineSnapshot, LazyProtectedValues, OperationKind, PsiOptimization,
            PsiOptimizationSelections, Recheck, apply_closure, apply_pass_to_machine_lazy,
            qualification_values_for_machine,
        };
        let mut lowered = crate::test_pipeline::lower_entry_with_core(
            "machine untouched(input: u64) -> u64 { input }\n\
             machine pure_gvn(left: u64, right: u64) -> u64 {\n\
                 let first: u64 = left +% right;\n\
                 let second: u64 = left +% right;\n\
                 first +% second\n\
             }\n\
             machine checked_gvn(left: u64) -> u64 requires left < 100u64 {\n\
                 let first: u64 = left +% 1u64;\n\
                 let second: u64 = left +% 1u64;\n\
                 second + first\n\
             }\n\
             machine entry(value: u64) -> u64 requires value < 100u64 {\n\
                 untouched(value) +% pure_gvn(value, 3u64) +% checked_gvn(value)\n\
             }",
        );
        let untouched_slot = lowered
            .module
            .machines
            .iter()
            .position(|machine| {
                machine.parameters.len() == 1
                    && machine.contract.requires.is_empty()
                    && machine.operations().next().is_none()
            })
            .expect("untouched trivial machine");
        let checked_slot = lowered
            .module
            .machines
            .iter()
            .position(|machine| {
                machine.operations().any(|operation| {
                    matches!(operation.kind, OperationKind::ExactIntegerAdd { .. })
                })
            })
            .expect("checked_gvn machine with ExactIntegerAdd");

        // Direct LazyMachineSnapshot check on the untouched machine: running all
        // optimization passes MUST take zero snapshots.
        let mut untouched_copy = lowered.module.machines[untouched_slot].clone();
        let mut untouched_tables = lowered
            .tables
            .machines
            .get(untouched_copy.id)
            .unwrap()
            .clone();
        let qual_values = qualification_values_for_machine(
            untouched_copy.id,
            &lowered.module.types.scalar_qualifications,
        );
        let mut protected_cache = LazyProtectedValues::new(&qual_values);
        let mut snapshot = LazyMachineSnapshot::default();
        let selections = PsiOptimizationSelections::new([
            PsiOptimization::ControlFlowCleanup,
            PsiOptimization::SparseConditionalConstantPropagation,
            PsiOptimization::CopyPropagation,
            PsiOptimization::GlobalValueNumbering,
            PsiOptimization::DeadPureScalarElimination,
            PsiOptimization::ProofCheckElision,
            PsiOptimization::LoopInvariantScalarMotion,
            PsiOptimization::StateSpecialization,
            PsiOptimization::RepresentationSpecialization,
        ])
        .unwrap();
        for &pass in selections.as_slice() {
            apply_pass_to_machine_lazy(
                pass,
                &mut untouched_copy,
                &mut untouched_tables,
                &mut protected_cache,
                &mut snapshot,
            );
        }
        assert!(
            !snapshot.has_machine(),
            "untouched machine must never allocate a before-snapshot clone"
        );

        // Full `apply_closure`: untouched and pure_gvn stay `Recheck::None`, while
        // `checked_gvn` requires `Recheck::ScalarInputs`.
        let monitor = crate::reports::slow_check::ClosureMonitor::start(&lowered);
        let changes = apply_closure(&mut lowered, &selections, monitor.handle())
            .expect("apply_closure succeeds");
        assert_eq!(changes.rechecks[untouched_slot], Recheck::None);
        assert_eq!(changes.rechecks[checked_slot], Recheck::ScalarInputs);
    }

    #[test]
    fn pure_constant_fold_verifies_for_recheck_none_and_tampered_literal_fails_closed() {
        use super::{
            LazyMachineSnapshot, LazyProtectedValues, OperationKind, Recheck,
            classify_changes_with_details, propagate_constants_lazy,
            qualification_values_for_machine,
        };
        let lowered = crate::test_pipeline::lower_entry_with_core(
            "machine entry() -> bool8 { let equal: bool8 = 2u64 == 2u64; equal }",
        );
        let machine = lowered
            .module
            .machines
            .iter()
            .find(|candidate| {
                candidate
                    .operations()
                    .any(|operation| matches!(operation.kind, OperationKind::IntegerEqual { .. }))
            })
            .expect("machine with IntegerEqual");
        let tables = lowered.tables.machines.get(machine.id).unwrap();
        let qualifications = &lowered.module.types.scalar_qualifications;

        let mut folded = machine.clone();
        let folded_tables = tables.clone();
        let qual_values = qualification_values_for_machine(folded.id, qualifications);
        let mut protected_cache = LazyProtectedValues::new(&qual_values);
        let mut snapshot = LazyMachineSnapshot::default();
        propagate_constants_lazy(
            &mut folded,
            &folded_tables,
            &mut protected_cache,
            &mut snapshot,
        );
        assert_ne!(*machine, folded);
        let ok = classify_changes_with_details(machine.clone(), &folded, tables, qualifications);
        assert_eq!(
            ok.recheck,
            Recheck::None,
            "verified constant fold `2u64 == 2u64 -> true` must qualify for Recheck::None"
        );

        // Negative twin: tampering `true` to `false` MUST fail closed to Recheck::Proofs.
        let mut tampered = folded.clone();
        for block in &mut tampered.blocks {
            for operation in &mut block.operations {
                if let OperationKind::BooleanConstant { value } = &mut operation.kind {
                    *value = !*value;
                }
            }
        }
        let bad = classify_changes_with_details(machine.clone(), &tampered, tables, qualifications);
        assert_eq!(
            bad.recheck,
            Recheck::Proofs,
            "tampered constant fold literal must fail closed out of Recheck::None"
        );
    }
}
