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

/// Build a dense lookup of Boolean inversion edges (`!x` and `x == const_bool`)
/// across all blocks of `machine`, matching `cleanup_control_flow`.
fn build_boolean_unwraps(
    machine: &TerminalMachine,
    tables: &MachineTables,
) -> IdTable<ValueId, Option<(ValueId, bool)>> {
    let mut boolean_constants: IdTable<ValueId, Option<bool>> =
        runtime_value_table(machine, tables, None);
    let mut boolean_unwraps: IdTable<ValueId, Option<(ValueId, bool)>> =
        runtime_value_table(machine, tables, None);
    for block in &machine.blocks {
        for operation in &block.operations {
            if let (Some(result), OperationKind::BooleanConstant { value }) =
                (operation.result.scalar(), &operation.kind)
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
            let unwrap = if let OperationKind::BooleanNot { operand } = operation.kind {
                Some((operand, true))
            } else if let OperationKind::BooleanEqual { left, right } = operation.kind {
                if let Some(Some(value)) = boolean_constants.get(right).copied() {
                    Some((left, !value))
                } else if let Some(Some(value)) = boolean_constants.get(left).copied() {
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

/// A negation (or chain of `BooleanNot` / `BooleanEqual(_, const_bool)`) can
/// move from pure definitions to the polarity of a branch. Recognize only a
/// proven complement chain with both complete edge records intact.
/// The body still needs new branch proofs and its own affine walk.
fn inverted_test(
    before: &Block,
    after: &Block,
    boolean_unwraps: &IdTable<ValueId, Option<(ValueId, bool)>>,
) -> bool {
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
        return false;
    };
    if when_true != otherwise || when_false != taken {
        return false;
    }
    let mut current = *condition;
    let mut inverted = false;
    for _ in 0..=boolean_unwraps.len().min(64) {
        let Some(Some((next, flips))) = boolean_unwraps.get(current).copied() else {
            break;
        };
        current = next;
        inverted ^= flips;
        if current == *test && inverted {
            return true;
        }
    }
    before.operations.iter().any(|operation| {
        operation
            .result
            .scalar()
            .is_some_and(|result| result.id == *condition)
            && matches!(operation.kind, OperationKind::BooleanNot { operand } if operand == *test)
    })
}

/// Scalar transfers do not change an edge's identity, destination, erased
/// arguments, storage transfers or cleanup. Compare the rest of each record
/// exactly after replacing only its runtime scalar fields.
fn scalar_transfers(before: &mut Terminator, after: &Terminator) -> bool {
    match (before, after) {
        (Terminator::Return { value, .. }, Terminator::Return { value: new, .. }) => {
            *value = *new;
        }
        (Terminator::Jump { arguments, .. }, Terminator::Jump { arguments: new, .. })
            if arguments.len() == new.len() =>
        {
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
fn arithmetic_inputs(before: &mut OperationKind, after: &OperationKind) -> bool {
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
    let mut operands = [None; 2];
    let mut inputs = operands.iter_mut();
    let mut overflow = false;
    after.clone().map_scalar_uses(&mut |operand| {
        if let Some(input) = inputs.next() {
            *input = Some(operand);
        } else {
            overflow = true;
        }
        operand
    });
    let mut replacements = operands.into_iter().flatten();
    before.map_scalar_uses(&mut |operand| replacements.next().unwrap_or(operand));
    !overflow && before == after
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
                ScalarType::BooleanBits(_) | ScalarType::IeeeFloat(_) => true,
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

fn replace_unqualified_plain_scalar(
    old_value: &mut ValueId,
    new_value: ValueId,
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
) -> bool {
    if *old_value == new_value {
        return true;
    }
    if !is_unqualified_plain_scalar(tables, value_qualifications, *old_value)
        || !is_unqualified_plain_scalar(tables, value_qualifications, new_value)
    {
        return false;
    }
    *old_value = new_value;
    true
}

fn replace_unqualified_plain_scalar_slice(
    old_values: &mut [ValueId],
    new_values: &[ValueId],
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
) -> bool {
    if old_values.len() != new_values.len() {
        return false;
    }
    for (old_value, &new_value) in old_values.iter_mut().zip(new_values) {
        if !replace_unqualified_plain_scalar(old_value, new_value, tables, value_qualifications) {
            return false;
        }
    }
    true
}

/// Replacing only unqualified plain computational scalar operands inside a
/// call, structural field store, constructor, or indexed view operation leaves
/// control flow, places, paths, fields, callees, ownership moves, and
/// package-callable sites identical. Pass 2 still revalidates scalar
/// memberships (`validate_for_bodies_keeping_memberships`) and runs full proof
/// and storage-content discharge on the edited body.
fn plain_scalar_operand_inputs(
    before: &mut OperationKind,
    after: &OperationKind,
    tables: &MachineTables,
    value_qualifications: &IdTable<ValueId, Option<ScalarQualificationSetId>>,
) -> bool {
    match (before, after) {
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
            *old_value = *new_value;
            true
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
            replace_plain_record_field_scalars(old_fields, new_fields, tables)
        }
        (
            OperationKind::EstablishRecord { fields: old_fields },
            OperationKind::EstablishRecord { fields: new_fields },
        ) if old_fields.len() == new_fields.len() => {
            replace_plain_record_field_scalars(old_fields, new_fields, tables)
        }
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
            for (old_field, new_field) in old_fields.iter_mut().zip(new_fields) {
                if old_field.field != new_field.field {
                    return false;
                }
                if old_field.value != new_field.value {
                    if !is_plain_computational_scalar(tables, old_field.value)
                        || !is_plain_computational_scalar(tables, new_field.value)
                    {
                        return false;
                    }
                    old_field.value = new_field.value;
                }
            }
            true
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
            replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
            )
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
            replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
            )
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
            replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
            )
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
            replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
            )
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
            replace_unqualified_plain_scalar_slice(
                old_arguments,
                new_arguments,
                tables,
                value_qualifications,
            )
        }
        (
            OperationKind::EstablishScalarArray {
                elements: old_elements,
            },
            OperationKind::EstablishScalarArray {
                elements: new_elements,
            },
        ) => replace_unqualified_plain_scalar_slice(
            old_elements,
            new_elements,
            tables,
            value_qualifications,
        ),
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
            replace_unqualified_plain_scalar(old_value, *new_value, tables, value_qualifications)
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
            replace_unqualified_plain_scalar(old_value, *new_value, tables, value_qualifications)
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
            replace_unqualified_plain_scalar(old_index, *new_index, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_index, *new_index, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_value,
                    *new_value,
                    tables,
                    value_qualifications,
                )
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_start, *new_start, tables, value_qualifications)
                && replace_unqualified_plain_scalar(old_end, *new_end, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_index, *new_index, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_index, *new_index, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_value,
                    *new_value,
                    tables,
                    value_qualifications,
                )
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_start, *new_start, tables, value_qualifications)
                && replace_unqualified_plain_scalar(old_end, *new_end, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_length, *new_length, tables, value_qualifications)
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
            replace_unqualified_plain_scalar(old_index, *new_index, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_value,
                    *new_value,
                    tables,
                    value_qualifications,
                )
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_index, *new_index, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_length,
                    *new_length,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_length, *new_length, tables, value_qualifications)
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
            replace_unqualified_plain_scalar(old_length, *new_length, tables, value_qualifications)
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
            replace_unqualified_plain_scalar(old_left, *new_left, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_right,
                    *new_right,
                    tables,
                    value_qualifications,
                )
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
            replace_unqualified_plain_scalar(old_left, *new_left, tables, value_qualifications)
                && replace_unqualified_plain_scalar(
                    old_right,
                    *new_right,
                    tables,
                    value_qualifications,
                )
                && replace_unqualified_plain_scalar(
                    old_addend,
                    *new_addend,
                    tables,
                    value_qualifications,
                )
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
        ) if old_obligation == new_obligation => replace_unqualified_plain_scalar(
            old_operand,
            *new_operand,
            tables,
            value_qualifications,
        ),
        _ => false,
    }
}

fn replace_plain_record_field_scalars(
    old_fields: &mut [terminal_psi::RecordFieldInitializer],
    new_fields: &[terminal_psi::RecordFieldInitializer],
    tables: &MachineTables,
) -> bool {
    for (old_field, new_field) in old_fields.iter_mut().zip(new_fields) {
        if old_field.field != new_field.field {
            return false;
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
                *old_value = *new_value;
            }
            _ => return false,
        }
    }
    true
}

struct DetailedChange {
    recheck: Recheck,
    storage_scalar_changed: bool,
    ranked_scc_changed: bool,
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
    classify_changes_detailed(before, &tables.obligations, after, tables, qualifications).recheck
}

fn classify_changes_detailed(
    mut before: TerminalMachine,
    before_obligations: &terminal_check_tables::CheckingRows<
        semantic_vocabulary::ObligationId,
        terminal_check_tables::obligations::ObligationRow,
    >,
    after: &TerminalMachine,
    tables: &MachineTables,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
) -> DetailedChange {
    let body_change = || DetailedChange {
        recheck: Recheck::Body,
        storage_scalar_changed: true,
        ranked_scc_changed: true,
    };
    if before == *after {
        if !before_obligations.iter().eq(tables.obligations.iter()) {
            return body_change();
        }
        return DetailedChange {
            recheck: Recheck::None,
            storage_scalar_changed: false,
            ranked_scc_changed: false,
        };
    }
    let boolean_unwraps = build_boolean_unwraps(&before, tables);
    let value_qualifications = build_scalar_qualifications(&before, tables);
    let mut replaced = IdSet::default();
    let mut folded_operations = IdSet::default();
    let mut changed_operands = false;
    let mut storage_scalar_changed = false;
    let mut inverted = false;
    let mut swapped_pairs: Vec<(EdgeId, EdgeId)> = Vec::new();
    for (old_block, block) in before.blocks.iter_mut().zip(&after.blocks) {
        if old_block.terminator != block.terminator {
            if inverted_test(old_block, block, &boolean_unwraps) {
                if let Terminator::Conditional {
                    when_true,
                    when_false,
                    ..
                } = &old_block.terminator
                {
                    swapped_pairs.push((when_true.edge, when_false.edge));
                }
                inverted = true;
                old_block.terminator.clone_from(&block.terminator);
            } else if scalar_transfers(&mut old_block.terminator, &block.terminator) {
                changed_operands = true;
            } else {
                return body_change();
            }
        }
        for (old, new) in old_block.operations.iter_mut().zip(&block.operations) {
            if old.kind == new.kind {
                continue;
            }
            let call_scalar_args_only = matches!(
                old.kind,
                OperationKind::Call { .. }
                    | OperationKind::CallUnit { .. }
                    | OperationKind::CallStructuralScalar { .. }
                    | OperationKind::CallStructuralWithScalarArguments { .. }
                    | OperationKind::BoundaryCall { .. }
            );
            let Some(result) = old.result.scalar() else {
                if plain_scalar_operand_inputs(
                    &mut old.kind,
                    &new.kind,
                    tables,
                    &value_qualifications,
                ) {
                    changed_operands = true;
                    if !call_scalar_args_only {
                        storage_scalar_changed = true;
                    }
                    continue;
                }
                return body_change();
            };
            let valid_constant = matches!(
                (&new.kind, result.scalar_type),
                (
                    OperationKind::BooleanConstant { .. },
                    ScalarType::BooleanBits(_)
                )
            ) || matches!(
                (&new.kind, result.scalar_type),
                (OperationKind::IntegerConstant { value }, ScalarType::Integer(integer)) if integer.admits(*value)
            );
            if result.qualifications != ScalarQualificationSetId::ZERO {
                return body_change();
            }
            if pure_expr_key(&old.kind, GvnOperand::Value).is_none() {
                let arithmetic_only = arithmetic_inputs(&mut old.kind, &new.kind);
                if !arithmetic_only
                    && !plain_scalar_operand_inputs(
                        &mut old.kind,
                        &new.kind,
                        tables,
                        &value_qualifications,
                    )
                {
                    return body_change();
                }
                if !arithmetic_only && !call_scalar_args_only {
                    storage_scalar_changed = true;
                }
                changed_operands = true;
                continue;
            }
            if valid_constant && is_dead_eliminable_pure_scalar(&old.kind) {
                replaced.insert(result.id);
                folded_operations.insert(old.id);
            } else if is_dead_eliminable_pure_scalar(&new.kind) || valid_constant {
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
                        }
                    }
                }
            }
        }
        before.ranked_scc = Some(ranked_scc);
    }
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
    // Exact equality after accounting for the edited kinds also checks new
    // header fields, operation identities, result types and suspension flags.
    if before != *after {
        return body_change();
    }
    if inverted {
        return DetailedChange {
            recheck: Recheck::BranchPolarity,
            storage_scalar_changed,
            ranked_scc_changed,
        };
    }
    if changed_operands {
        return DetailedChange {
            recheck: Recheck::ScalarInputs,
            storage_scalar_changed,
            ranked_scc_changed,
        };
    }
    // A definition can govern an obligation through a chain of scalar uses,
    // a branch, a call argument, a runtime index or a non-executable proof
    // row. Only discard a chain when every use was itself folded away.
    // The lowering inputs contain no inferred knowledge. Keep all nonlocal
    // proof terms and opaque storage facts outside this local argument.
    if !tables.knowledge.is_empty()
        || !tables.applied_operations.is_empty()
        || !tables.realized_guarantees.is_empty()
        || tables.index_arguments.is_some()
        || !tables.quotient_soundness.is_empty()
        || !tables.record_index_equalities.is_empty()
        || !tables.erased_field_terms.is_empty()
    {
        return DetailedChange {
            recheck: Recheck::Proofs,
            storage_scalar_changed,
            ranked_scc_changed,
        };
    }
    // Runtime value walkers omit erased call and edge terms. Keep the
    // checker responsible for those terms and structural projections.
    if after.module_invocations().any(|call| {
        !call.inputs.erased_arguments.is_empty() || !call.inputs.erased_proof_arguments.is_empty()
    }) || after.blocks.iter().any(|block| match &block.terminator {
        Terminator::Jump {
            erased_arguments,
            erased_proof_arguments,
            structural_arguments,
            ..
        } => {
            !erased_arguments.is_empty()
                || !erased_proof_arguments.is_empty()
                || !structural_arguments.is_empty()
        }
        Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => [when_true, when_false].iter().any(|edge| {
            !edge.erased_arguments.is_empty()
                || !edge.erased_proof_arguments.is_empty()
                || !edge.structural_arguments.is_empty()
        }),
        Terminator::Return { .. } | Terminator::ReturnUnit { .. } => false,
        Terminator::InvokeNoNormal { .. }
        | Terminator::ExternalCompletion { .. }
        | Terminator::EliminateEmpty { .. }
        | Terminator::StructuralCase { .. }
        | Terminator::ReturnStructural { .. }
        | Terminator::Crash { .. }
        | Terminator::PrivilegeExit { .. } => true,
    }) {
        return DetailedChange {
            recheck: Recheck::Proofs,
            storage_scalar_changed,
            ranked_scc_changed,
        };
    }
    let protected = protected_values(after, tables, qualifications);
    for (_, row) in tables.obligations.iter() {
        use terminal_check_tables::obligations::ExecutionSite;
        if matches!(row.created_at, ProgramPoint::AfterOperation(operation) if folded_operations.contains(operation))
            || matches!(row.kind,
                ObligationKind::OperationSafety { site: ExecutionSite::Operation(operation) }
                | ObligationKind::AssemblyInstructionContract { site: ExecutionSite::Operation(operation), .. }
                | ObligationKind::CrashCoverage { site: ExecutionSite::Operation(operation), .. }
                | ObligationKind::DataDomain { operation, .. } if folded_operations.contains(operation))
        {
            return DetailedChange {
                recheck: Recheck::Proofs,
                storage_scalar_changed,
                ranked_scc_changed,
            };
        }
        if let ObligationKind::ExecutableMembership {
            subject: terminal_check_tables::obligations::MembershipSubject::Scalar { value, .. },
        } = row.kind
            && replaced.contains(value)
        {
            return DetailedChange {
                recheck: Recheck::Proofs,
                storage_scalar_changed,
                ranked_scc_changed,
            };
        }
    }
    let mut used = false;
    for block in &mut before.blocks {
        block
            .terminator
            .visit_scalar_uses(&mut |value| used |= replaced.contains(value));
        for operation in &mut block.operations {
            if let Some(result) = operation.result.scalar()
                && replaced.contains(result.id)
                && protected.contains(result.id)
            {
                return DetailedChange {
                    recheck: Recheck::Proofs,
                    storage_scalar_changed,
                    ranked_scc_changed,
                };
            }
            operation.kind.map_scalar_uses(&mut |operand| {
                used |= replaced.contains(operand);
                operand
            });
        }
    }
    DetailedChange {
        recheck: if used { Recheck::Proofs } else { Recheck::None },
        storage_scalar_changed,
        ranked_scc_changed,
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
    let mut detailed = {
        let _phase = monitor.phase("apply_passes");
        let optimize = |(machine, tables): (&mut TerminalMachine, &mut MachineTables)| {
            if machine.assembly_verbatim {
                return DetailedChange {
                    recheck: Recheck::None,
                    storage_scalar_changed: false,
                    ranked_scc_changed: false,
                };
            }
            let before = machine.clone();
            let obligations = tables.obligations.clone();
            for &pass in passes {
                apply_pass_to_machine(pass, machine, tables, scalar_qualifications);
            }
            classify_changes_detailed(before, &obligations, machine, tables, scalar_qualifications)
        };
        const OPTIMIZE_WAVE_MACHINES: usize = 256;
        let parallel = worker_budget::current_workers() > 1 && machine_count >= 16;
        let mut all_changes = Vec::with_capacity(machine_count);
        let mut wave_start = 0usize;
        while wave_start < machine_count {
            let wave_end = (wave_start + OPTIMIZE_WAVE_MACHINES).min(machine_count);
            let machine_wave = &mut closure.module.machines[wave_start..wave_end];
            let table_wave = &mut closure.tables.machines.values_mut()[wave_start..wave_end];
            let wave_changes: Vec<DetailedChange> = if parallel && wave_end - wave_start >= 16 {
                use worker_budget::prelude::*;
                machine_wave
                    .iter_mut()
                    .zip(table_wave.iter_mut())
                    .collect::<Vec<_>>()
                    .into_par_iter()
                    .map(optimize)
                    .collect()
            } else {
                machine_wave
                    .iter_mut()
                    .zip(table_wave.iter_mut())
                    .map(optimize)
                    .collect()
            };
            all_changes.extend(wave_changes);
            wave_start = wave_end;
        }
        all_changes
    };
    let _phase = monitor.phase("refresh_suspension_frontiers");
    if refresh_suspension_frontiers(&mut closure.module)? {
        for (machine, change) in closure.module.machines.iter().zip(&mut detailed) {
            if machine
                .operations()
                .any(|operation| operation.suspension_crossing.is_some())
            {
                change.recheck = Recheck::Body;
                change.storage_scalar_changed = true;
                change.ranked_scc_changed = true;
            }
        }
    }
    let mut rechecks = Vec::with_capacity(detailed.len());
    let mut storage_scalar_changed = Vec::with_capacity(detailed.len());
    let mut ranked_scc_changed = Vec::with_capacity(detailed.len());
    for item in detailed {
        rechecks.push(item.recheck);
        storage_scalar_changed.push(item.storage_scalar_changed);
        ranked_scc_changed.push(item.ranked_scc_changed);
    }
    Ok(crate::verdict::OptimizationChanges {
        rechecks,
        storage_scalar_changed: storage_scalar_changed.into_boxed_slice(),
        ranked_scc_changed: ranked_scc_changed.into_boxed_slice(),
    })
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
        for block in &mut eliminated.blocks {
            for operation in &mut block.operations {
                if matches!(operation.kind, OperationKind::BooleanNot { .. }) {
                    operation.kind = OperationKind::BooleanConstant { value: false };
                }
            }
        }
        assert_eq!(classify(&dead, &eliminated), Recheck::None);
        let mut proof_inputs = tables.clone();
        proof_inputs.index_arguments = Some(Default::default());
        assert_eq!(
            classify_changes(
                dead.clone(),
                &eliminated,
                &proof_inputs,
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
}
