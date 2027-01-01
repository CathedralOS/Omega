// Substitutes callee and collection clauses over call actuals, erased terms, and storage bindings, and derives operation result equations.

use super::{Discharged, refusal};
use crate::calls::call_contracts;
use crate::obligations::minted;
use crate::storage::places;
use arena::IdTable;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, InvocationSite, MachineId, ObligationId, OperationId, PlaceId,
    Proposition, ScalarTerm, ScalarType, StructuralCaseId, ValueId,
};
use terminal_check_tables::edges::{Actual, Destination};
use terminal_check_tables::values::{Justification, KnowledgeRow};
use terminal_check_tables::{
    Checked, Construct, KnowledgeId, MachineTables, ProgramPoint, Refusal, RefusalReason,
    UnprovedCause,
};
use terminal_psi::{TerminalMachine, TerminalModule};

/// A published `ensures` clause holds when every `Destination::Return` edge
/// has a proved `NormalGuarantee` for it naming this
/// published identity; vacuously when there is no return edge.
/// control_flow.md: "All normal returns, including returns after a cycle,
/// must establish the published guarantees."
pub(crate) fn published(
    tables: &MachineTables,
    guarantees: &minted::NormalGuarantees,
    id: MachineId,
    published: ObligationId,
    clause: u32,
    decided: &[Option<Checked<Discharged>>],
) -> Checked<Discharged> {
    let unproved = |detail: &str| {
        refusal(
            RefusalReason::Unproved(UnprovedCause::ReturnDoesNotEstablish),
            id,
            Construct::Obligation(published),
            detail,
        )
    };
    let mut exits = Vec::new();
    for (edge, row) in tables.edges.iter() {
        if row.destination != Destination::Return {
            continue;
        }
        let Some(obligation) = guarantees.get(edge, clause, published) else {
            return Err(unproved(
                "a normal return owes no guarantee for this clause",
            ));
        };
        let position = usize::try_from(obligation.get() - 1).unwrap_or(usize::MAX);
        match decided.get(position) {
            Some(Some(Ok(
                Discharged::ProofEvidence(_)
                | Discharged::OperationSeal(_)
                | Discharged::Verified
                | Discharged::Identity(_)
                | Discharged::Identities(_)
                | Discharged::MixedConjunction(_)
                | Discharged::Law(_)
                | Discharged::ConservedContent(_)
                | Discharged::TargetCondition(_),
            ))) => exits.push(obligation),
            _ => return Err(unproved("a normal return does not establish this clause")),
        }
    }
    Ok(Discharged::EveryExit(std::sync::Arc::from(exits)))
}

pub(crate) fn push_knowledge(
    tables: &mut MachineTables,
    proposition: Proposition,
    available_from: ProgramPoint,
    justification: Justification,
) {
    let proposition = tables.propositions.intern(proposition);
    tables.knowledge.push(KnowledgeRow {
        proposition,
        available_from,
        justification,
        premises: Vec::new(),
    });
}

/// The proposition a knowledge row states.
pub(crate) fn knowledge_proposition(
    tables: &MachineTables,
    row: KnowledgeId,
) -> Option<Proposition> {
    let row = tables.knowledge.get(row)?;
    tables.propositions.get(row.proposition)
}

pub(crate) fn position(index: usize, machine: MachineId) -> Checked<u32> {
    u32::try_from(index).map_err(|_| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            "clause position exceeds u32",
        )
    })
}

/// Whether `error` reports a genuinely unimplemented integer carrier/width
/// boundary rather than a malformed Terminal Psi operation or schema mismatch.
pub(crate) fn is_unsupported_operation_semantics(
    error: &terminal_semantics::OperationSemanticError,
) -> bool {
    use terminal_semantics::OperationSemanticError as Error;
    matches!(
        error,
        Error::NonzeroDivisorRequiresFixedInteger(_)
            | Error::ExactDivisionRequiresFixedInteger(_)
            | Error::ExactShiftCountRequiresFixedValueInteger(_)
            | Error::ExactShiftCountRequiresFixedCountInteger(_)
            | Error::ExactArithmeticRequiresFixedInteger(_)
            | Error::ExactCastUnsupportedCarriers { .. }
            | Error::UnresolvedIntegerWidth(_)
    )
}

pub(crate) fn semantics_refusal(
    machine: MachineId,
    operation: semantic_vocabulary::OperationId,
) -> impl Fn(terminal_semantics::OperationSemanticError) -> Refusal {
    move |error| Refusal {
        reason: if is_unsupported_operation_semantics(&error) {
            RefusalReason::Unsupported
        } else {
            RefusalReason::ForeignIdentity
        },
        site: terminal_check_tables::RefusalSite::Machine(machine, Construct::Operation(operation)),
        source_span: None,
        detail: format!("operation semantics {error:?}").into_boxed_str(),
        obligation: None,
    }
}

/// The equation an operation establishes on its normal successor, as
/// Terminal semantics states it, or `None` for an operation with none (a
/// call).
pub(crate) fn result_equation(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    operation: &terminal_psi::Operation,
    types: &IdTable<ValueId, ScalarType>,
) -> Checked<Option<Proposition>> {
    let machine = lowered.id;
    let malformed = |reason| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Operation(operation.id),
            reason,
        )
    };
    if let Some(fact) = terminal_semantics::storage_alignment_fact(
        &module.types.structural_types,
        lowered,
        operation,
    )
    .map_err(malformed)?
    {
        return Ok(Some(fact));
    }
    if let Some(equation) = terminal_semantics::scalar_application_read_equation(
        &module.scalars.scalar_applications,
        operation,
    )
    .map_err(malformed)?
    {
        return Ok(Some(equation));
    }
    let refuse = semantics_refusal(machine, operation.id);
    if let Some(semantics) =
        terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types)
            .map_err(&refuse)?
    {
        return Ok(Some(semantics.result_equation().clone()));
    }
    // A Trapping operation's normal successor is reached only where it did
    // not trap, and there it computed the Exact primitive's result.
    if let Some(semantics) =
        terminal_semantics::trapping_integer_semantics(operation, types).map_err(&refuse)?
    {
        return Ok(Some(semantics.result_equation().clone()));
    }
    if let (
        Some(result),
        terminal_psi::OperationKind::ScalarClassify { value }
        | terminal_psi::OperationKind::ScalarDeclassify { value, .. },
    ) = (operation.result.scalar(), &operation.kind)
        && let Some(&operand_type) = types.get(*value)
        && operand_type == result.scalar_type
    {
        return Ok(Some(Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            ScalarTerm::value(*value, operand_type),
        )));
    }
    Ok(
        terminal_semantics::goal_free_scalar_leaf_semantics(operation, types)
            .map_err(&refuse)?
            .map(|semantics| semantics.result_equation().clone()),
    )
}

/// Validates that a pure-scalar operation has a well-typed derived result
/// equation without allocating `Proposition` or `Box<ScalarTerm>` trees.
/// Falls back to [`result_equation`] for non-trivial variants.
pub(crate) fn validates_scalar_result_equation(
    module: &TerminalModule,
    lowered: &TerminalMachine,
    operation: &terminal_psi::Operation,
    types: &IdTable<ValueId, ScalarType>,
) -> Checked<bool> {
    use semantic_vocabulary::IntegerType;
    use terminal_psi::{OperationKind, TrappingIntegerOperation as Trapping};

    let refuse = semantics_refusal(lowered.id, operation.id);
    let scalar_type_of = |value: ValueId| -> Option<ScalarType> { types.get(value).copied() };
    let integer_type_of = |value: ValueId| -> Option<IntegerType> {
        match scalar_type_of(value)? {
            ScalarType::Integer(integer) => Some(integer),
            ScalarType::UnsizedBoolean
            | ScalarType::BooleanBits(_)
            | ScalarType::IeeeFloat(_)
            | ScalarType::Callable(_) => None,
        }
    };
    let Some(result) = operation.result.scalar() else {
        return result_equation(module, lowered, operation, types).map(|eq| eq.is_some());
    };
    let result_type = result.scalar_type;
    let is_valid = match &operation.kind {
        OperationKind::IntegerConstant { .. } => matches!(result_type, ScalarType::Integer(_)),
        OperationKind::BooleanConstant { .. } => result_type.is_boolean(),
        OperationKind::IeeeFloatConstant { value } => {
            matches!(result_type, ScalarType::IeeeFloat(_))
                && result_type == ScalarType::IeeeFloat(value.format())
        }
        OperationKind::BooleanNot { operand } => {
            result_type.is_boolean() && scalar_type_of(*operand).is_some_and(ScalarType::is_boolean)
        }
        OperationKind::BooleanEqual { left, right } => {
            result_type.is_boolean()
                && matches!(
                    (scalar_type_of(*left), scalar_type_of(*right)),
                    (Some(left_type), Some(right_type))
                        if left_type.is_boolean() && left_type == right_type
                )
        }
        OperationKind::IntegerEqual { left, right }
        | OperationKind::IntegerLessThan { left, right }
        | OperationKind::IntegerLessOrEqual { left, right } => {
            result_type.is_boolean()
                && matches!(
                    (integer_type_of(*left), integer_type_of(*right)),
                    (Some(left_int), Some(right_int))
                        if left_int == right_int
                            || (!left_int.is_address() && !right_int.is_address())
                )
        }
        OperationKind::IntegerBitwiseNot { operand } => {
            matches!(result_type, ScalarType::Integer(_))
                && scalar_type_of(*operand) == Some(result_type)
        }
        OperationKind::IntegerWiden { operand } => {
            if let (Some(source), ScalarType::Integer(target)) =
                (integer_type_of(*operand), result_type)
            {
                source.can_widen_to(target)
            } else {
                false
            }
        }
        OperationKind::IntegerBitwiseAnd { left, right }
        | OperationKind::IntegerBitwiseOr { left, right }
        | OperationKind::IntegerBitwiseXor { left, right }
        | OperationKind::WrappingIntegerAdd { left, right }
        | OperationKind::SaturatingIntegerAdd { left, right }
        | OperationKind::WrappingIntegerSubtract { left, right }
        | OperationKind::SaturatingIntegerSubtract { left, right }
        | OperationKind::WrappingIntegerMultiply { left, right }
        | OperationKind::SaturatingIntegerMultiply { left, right } => {
            matches!(result_type, ScalarType::Integer(_))
                && scalar_type_of(*left) == Some(result_type)
                && scalar_type_of(*right) == Some(result_type)
        }
        OperationKind::WrappingIntegerShiftLeft { value, count }
        | OperationKind::WrappingIntegerShiftRight { value, count }
        | OperationKind::ExactIntegerShiftLeft { value, count, .. }
        | OperationKind::ExactIntegerShiftRight { value, count, .. } => {
            matches!(result_type, ScalarType::Integer(_))
                && scalar_type_of(*value) == Some(result_type)
                && integer_type_of(*count).is_some()
        }
        OperationKind::ExactIntegerAdd { left, right, .. } => {
            if let (ScalarType::Integer(result_int), Some(left_int), Some(right_int)) =
                (result_type, integer_type_of(*left), integer_type_of(*right))
            {
                result_int.admits_exact_add_operands(left_int, right_int)
            } else {
                false
            }
        }
        OperationKind::ExactIntegerSubtract { left, right, .. } => {
            if let (ScalarType::Integer(result_int), Some(left_int), Some(right_int)) =
                (result_type, integer_type_of(*left), integer_type_of(*right))
            {
                result_int.admits_exact_subtract_operands(left_int, right_int)
            } else {
                false
            }
        }
        OperationKind::ExactIntegerMultiply { left, right, .. }
        | OperationKind::ExactIntegerDivide { left, right, .. }
        | OperationKind::ExactIntegerRemainder { left, right, .. }
        | OperationKind::WrappingIntegerDivide { left, right, .. }
        | OperationKind::WrappingIntegerRemainder { left, right, .. }
        | OperationKind::SaturatingIntegerDivide { left, right, .. }
        | OperationKind::SaturatingIntegerRemainder { left, right, .. } => {
            matches!(result_type, ScalarType::Integer(_))
                && scalar_type_of(*left) == Some(result_type)
                && scalar_type_of(*right) == Some(result_type)
        }
        OperationKind::TrappingInteger {
            operation: trapping,
        } => {
            let ScalarType::Integer(result_int) = result_type else {
                return result_equation(module, lowered, operation, types).map(|eq| eq.is_some());
            };
            match trapping {
                Trapping::Add { left, right } => {
                    if let (Some(left_int), Some(right_int)) =
                        (integer_type_of(*left), integer_type_of(*right))
                    {
                        result_int.admits_exact_add_operands(left_int, right_int)
                    } else {
                        false
                    }
                }
                Trapping::Subtract { left, right } => {
                    if let (Some(left_int), Some(right_int)) =
                        (integer_type_of(*left), integer_type_of(*right))
                    {
                        result_int.admits_exact_subtract_operands(left_int, right_int)
                    } else {
                        false
                    }
                }
                Trapping::Multiply { left, right }
                | Trapping::Divide { left, right }
                | Trapping::Remainder { left, right } => {
                    scalar_type_of(*left) == Some(result_type)
                        && scalar_type_of(*right) == Some(result_type)
                }
                Trapping::ShiftLeft { value, count } | Trapping::ShiftRight { value, count } => {
                    scalar_type_of(*value) == Some(result_type) && integer_type_of(*count).is_some()
                }
                Trapping::Convert { .. } => {
                    return result_equation(module, lowered, operation, types)
                        .map(|eq| eq.is_some());
                }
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
        | OperationKind::EstablishZeroedStructural {}
        | OperationKind::EstablishStructuralLocal {}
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
        | OperationKind::FloatResultPolicy { .. }
        | OperationKind::IeeeFloatCompare { .. }
        | OperationKind::ScalarRepresentationView { .. }
        | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | OperationKind::ScalarStructuralField { .. }
        | OperationKind::IntegerBitOp { .. }
        | OperationKind::IntegerExactCast { .. }
        | OperationKind::ScalarSelect { .. }
        | OperationKind::ScalarClassify { .. }
        | OperationKind::ScalarDeclassify { .. }
        | OperationKind::ReclassifyStorage { .. }
        | OperationKind::AtomicAccess { .. }
        | OperationKind::AtomicFence { .. } => {
            return result_equation(module, lowered, operation, types).map(|eq| eq.is_some());
        }
    };
    let _ = refuse;
    if is_valid {
        Ok(true)
    } else {
        result_equation(module, lowered, operation, types).map(|eq| eq.is_some())
    }
}

/// A call's scalar lane: the actuals a callee clause's formals stand for.
/// Elaboration numbers a machine's scalar formals apart from its record
/// formals (the `k`-th scalar formal is its value `k + 1`), so a clause term
/// is replaced by position in this lane. A record actual is a place and has
/// no value identity: a clause names a field of it, which stands for what
/// that field of the actual holds at the call (`places`, `AtCall`).
pub(crate) fn scalar_actuals(actuals: &[Actual]) -> Vec<ValueId> {
    let mut scalars = Vec::with_capacity(actuals.len());
    for actual in actuals {
        match actual {
            Actual::Value(value) => scalars.push(*value),
            Actual::Place(_) => {}
        }
    }
    scalars
}

/// Why a clause could not be stated over this machine's values.
pub(crate) enum Unbound {
    /// The clause has a form or names something this route does not serve.
    Unsupported(&'static str),
    /// A name of the clause stands for nothing with a value identity where
    /// the clause is used, so the clause cannot be proved there.
    Unproved(&'static str),
    /// Resolving a name refused.
    Refused(Refusal),
}

impl Unbound {
    /// A malformed clause or table identity defect, localized to the caller's
    /// `(machine, concerns)` when converted via `Unbound::refusal`.
    pub(crate) fn foreign(detail: &'static str) -> Self {
        Self::Refused(Refusal::at(
            RefusalReason::ForeignIdentity,
            terminal_check_tables::RefusalSite::Program,
            detail,
        ))
    }

    pub(crate) fn refusal(self, machine: MachineId, concerns: Construct) -> Refusal {
        match self {
            Self::Unsupported(detail) => {
                refusal(RefusalReason::Unsupported, machine, concerns, detail)
            }
            // The clause cannot be stated over values here, so no derivation
            // of it exists from what this point knows.
            Self::Unproved(detail) => refusal(
                RefusalReason::Unproved(UnprovedCause::NoDerivation),
                machine,
                concerns,
                detail,
            ),
            Self::Refused(mut refused) => {
                if matches!(refused.site, terminal_check_tables::RefusalSite::Program) {
                    refused.site = terminal_check_tables::RefusalSite::Machine(machine, concerns);
                }
                refused
            }
        }
    }
}

pub(crate) use terminal_semantics::substitution::clauses::{
    CaseAnswer, ClauseBindings as Bindings, substitute_clause as substitute,
};
use terminal_semantics::substitution::clauses::{GoalValues, substitute_sufficient_clause};

/// A callee must prove every guarantee. A caller can use a guarantee as
/// knowledge only when its post-call storage gives every term an identity.
pub(crate) fn returned_guarantee<B: Bindings<Error = Unbound> + ?Sized>(
    clause: &Proposition,
    bindings: &mut B,
) -> Result<Option<Proposition>, Unbound> {
    match substitute_observed_premise(clause, bindings) {
        Ok(Proposition::Truth) => Ok(None),
        Ok(proposition) => Ok(Some(proposition)),
        Err(Unbound::Unproved(_)) => Ok(None),
        Err(error) => Err(error),
    }
}

/// Express a machine input contract in the same vocabulary when assuming it
/// at entry and when proving it is forwarded intact. An observable field has
/// an SSA identity. An unread field still names its original entry snapshot.
pub(crate) fn entry_snapshot_conjuncts<B: Bindings<Error = Unbound> + ?Sized>(
    clause: &Proposition,
    bindings: &mut B,
) -> Result<Vec<Proposition>, Unbound> {
    storage_conjuncts(clause, bindings, |unread| Some(unread.clone()))
}

/// States one of this machine's own entry clauses as a goal over its entry
/// storage. An atomic part the entry binding cannot state
/// (`Unbound::Unproved`: an element no operation reads at entry) keeps its
/// form over the machine's own formals, the form `entry_snapshot_conjuncts`
/// gives the same part of a `requires` premise and a call gives a shared
/// input it reads. The goal then names the same unread entry observation as
/// the premises about it, and nothing else proves it.
pub(crate) fn entry_goal<B: Bindings<Error = Unbound> + ?Sized>(
    clause: &Proposition,
    bindings: &mut B,
) -> Result<Proposition, Unbound> {
    fn entry_goal_parts<B: Bindings<Error = Unbound> + ?Sized>(
        parts: &[Proposition],
        bindings: &mut B,
    ) -> Result<Vec<Proposition>, Unbound> {
        parts
            .iter()
            .map(|part| entry_goal(part, bindings))
            .collect()
    }
    match clause {
        Proposition::Conjunction(conjuncts) => Ok(Proposition::Conjunction(entry_goal_parts(
            conjuncts, bindings,
        )?)),
        Proposition::Disjunction(disjuncts) => Ok(Proposition::Disjunction(entry_goal_parts(
            disjuncts, bindings,
        )?)),
        part @ Proposition::Truth
        | part @ Proposition::Falsehood
        | part @ Proposition::Atom(_)
        | part @ Proposition::CpuSupports(_)
        | part @ Proposition::Equal(..)
        | part @ Proposition::LessThan(..)
        | part @ Proposition::LessOrEqual(..)
        | part @ Proposition::IntegerMathEqual(..)
        | part @ Proposition::IntegerMathLessThan(..)
        | part @ Proposition::IntegerMathLessOrEqual(..)
        | part @ Proposition::IeeeFloatComparison { .. }
        | part @ Proposition::ScalarIeeeFloatComparison { .. }
        | part @ Proposition::StructuralCaseMembership { .. }
        | part @ Proposition::Implication { .. }
        | part @ Proposition::ContentConservation(_)
        | part @ Proposition::FloatIntegerConversion(_)
        | part @ Proposition::IeeeFloatIntegerExact { .. }
        | part @ Proposition::IntegerIeeeFloatExact { .. }
        | part @ Proposition::DeclarationIdentity(_)
        | part @ Proposition::IsMere(_)
        | part @ Proposition::Squash(_)
        | part @ Proposition::Boxed(_)
        | part @ Proposition::Universal { .. }
        | part @ Proposition::PortWritten { .. }
        | part @ Proposition::ModelSpecificWritten { .. } => {
            match substitute_goal(part, bindings) {
                Err(Unbound::Unproved(_)) => Ok(part.clone()),
                stated => stated,
            }
        }
    }
}

/// A conjunction admits independent projections. A disjunction must remain
/// whole even if only one of its alternatives mentions an unread field;
/// weakening an unread conjunct inside a disjunct via
/// `substitute_observed_premise` still follows soundly from the original
/// premise while keeping the observed SSA values connected.
pub(crate) fn storage_conjuncts<B: Bindings<Error = Unbound> + ?Sized>(
    clause: &Proposition,
    bindings: &mut B,
    unobserved: fn(&Proposition) -> Option<Proposition>,
) -> Result<Vec<Proposition>, Unbound> {
    if !matches!(clause, Proposition::Conjunction(_)) {
        return match substitute(clause, bindings) {
            Ok(part) => Ok(vec![part]),
            Err(Unbound::Unproved(_)) => {
                let mut stated = Vec::new();
                stated.extend(unobserved(clause));
                match substitute_observed_premise(clause, bindings) {
                    Ok(Proposition::Truth) | Err(Unbound::Unproved(_)) => {}
                    Ok(observed) => stated.push(observed),
                    Err(error) => return Err(error),
                }
                Ok(stated)
            }
            Err(error) => Err(error),
        };
    }
    let mut pending = vec![clause];
    let mut stated = Vec::new();
    while let Some(part) = pending.pop() {
        if let Proposition::Conjunction(parts) = part {
            pending.extend(parts);
            continue;
        }
        match substitute(part, bindings) {
            Ok(part) => stated.push(part),
            Err(Unbound::Unproved(_)) => {
                stated.extend(unobserved(part));
                match substitute_observed_premise(part, bindings) {
                    Ok(Proposition::Truth) | Err(Unbound::Unproved(_)) => {}
                    Ok(observed) => stated.push(observed),
                    Err(error) => return Err(error),
                }
            }
            Err(error) => return Err(error),
        }
    }
    Ok(stated)
}

/// States a clause the checker must prove: a goal, never a premise.
///
/// A disjunct this point cannot state over its values counts as false, and
/// the rest of the disjunction must hold. Proving the remaining disjuncts
/// proves the whole clause, because each disjunct only adds ways for it to
/// hold. An inferred input condition (`entry_inputs`) needs this: it joins
/// what each caller establishes, so one caller's disjunct can name a field
/// that another caller never reads and so has no value for.
///
/// Only `Unbound::Unproved` parts are dropped. A clause form this route does
/// not serve, or a refused name, still refuses.
pub(crate) fn substitute_goal<B: Bindings<Error = Unbound> + ?Sized>(
    clause: &Proposition,
    bindings: &mut B,
) -> Result<Proposition, Unbound> {
    // A single reaching alternative may decide the whole disjunction. Keep
    // that correlation before trying the branches this arrival can observe.
    match substitute_sufficient_clause(clause, bindings) {
        Err(Unbound::Unproved(_))
            if matches!(
                clause,
                Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
            ) =>
        {
            from_observed_parts(clause, bindings, Observation::Goal)
        }
        // An erased actual can make a previously scalar equality mention
        // a declaration application. Use the same typed form as authored
        // clause applications, and keep the ordinary scalar route otherwise.
        Ok(mut substituted) => {
            if let Proposition::Equal(left, right) = &mut substituted
                && (matches!(left, ScalarTerm::DeclarationApplication { .. })
                    || matches!(right, ScalarTerm::DeclarationApplication { .. }))
            {
                let left = std::mem::replace(left, ScalarTerm::Boolean(false));
                let right = std::mem::replace(right, ScalarTerm::Boolean(false));
                terminal_codec::contract_forms::equal(left, right)
                    .map_err(|_| Unbound::foreign("an erased equality has no canonical form"))
            } else {
                Ok(substituted)
            }
        }
        result => result,
    }
}

/// A read may name one leaf of a value whose type constrains several.
/// Observing fewer conjuncts weakens a premise. Each still follows from
/// the original clause; every alternative of a disjunction remains necessary.
pub(crate) fn substitute_observed_premise<B: Bindings<Error = Unbound> + ?Sized>(
    clause: &Proposition,
    bindings: &mut B,
) -> Result<Proposition, Unbound> {
    match substitute(clause, bindings) {
        Err(Unbound::Unproved(_))
            if matches!(
                clause,
                Proposition::Conjunction(_)
                    | Proposition::Disjunction(_)
                    | Proposition::Implication { .. }
            ) =>
        {
            from_observed_parts(clause, bindings, Observation::Premise)
        }
        result => result,
    }
    .map(without_reflexive_premises)
}

/// A clause that calls a one-expression machine, such as `requires
/// bounded(self.value)`, arrives as `parameter == argument` implying the
/// machine's body. Once the observed value stands for both, that premise is
/// `value == value`, and a reader should learn the body outright: the prover
/// does not discharge a hypothesis's premise by reflexivity. Float equality
/// is not reflexive, so only integer and Boolean terms qualify.
fn without_reflexive_premises(mut proposition: Proposition) -> Proposition {
    while let Proposition::Implication {
        premise,
        conclusion,
    } = &mut proposition
    {
        let reflexive = |part: &Proposition| {
            matches!(part, Proposition::Equal(left, right)
            if left == right
                && matches!(
                    left.scalar_type(),
                    ScalarType::Integer(_)
                        | ScalarType::UnsizedBoolean
                        | ScalarType::BooleanBits(_)
                ))
        };
        let holds = match premise.as_ref() {
            Proposition::Conjunction(parts) => parts.iter().all(reflexive),
            part @ Proposition::Truth
            | part @ Proposition::Falsehood
            | part @ Proposition::Atom(_)
            | part @ Proposition::CpuSupports(_)
            | part @ Proposition::Equal(..)
            | part @ Proposition::LessThan(..)
            | part @ Proposition::LessOrEqual(..)
            | part @ Proposition::IntegerMathEqual(..)
            | part @ Proposition::IntegerMathLessThan(..)
            | part @ Proposition::IntegerMathLessOrEqual(..)
            | part @ Proposition::IeeeFloatComparison { .. }
            | part @ Proposition::ScalarIeeeFloatComparison { .. }
            | part @ Proposition::StructuralCaseMembership { .. }
            | part @ Proposition::Disjunction(_)
            | part @ Proposition::Implication { .. }
            | part @ Proposition::ContentConservation(_)
            | part @ Proposition::FloatIntegerConversion(_)
            | part @ Proposition::IeeeFloatIntegerExact { .. }
            | part @ Proposition::IntegerIeeeFloatExact { .. }
            | part @ Proposition::DeclarationIdentity(_)
            | part @ Proposition::IsMere(_)
            | part @ Proposition::Squash(_)
            | part @ Proposition::Boxed(_)
            | part @ Proposition::Universal { .. }
            | part @ Proposition::PortWritten { .. }
            | part @ Proposition::ModelSpecificWritten { .. } => reflexive(part),
        };
        if !holds {
            break;
        }
        let next = std::mem::replace(conclusion.as_mut(), Proposition::Truth);
        proposition = next;
    }
    proposition
}

#[derive(Clone, Copy)]
enum Observation {
    Goal,
    Premise,
}

fn from_observed_parts<B: Bindings<Error = Unbound> + ?Sized>(
    clause: &Proposition,
    bindings: &mut B,
    observation: Observation,
) -> Result<Proposition, Unbound> {
    if let Proposition::Implication {
        premise,
        conclusion,
    } = clause
    {
        let premise = from_observed_parts(premise, bindings, observation)?;
        if premise == Proposition::Falsehood {
            return Ok(Proposition::Truth);
        }
        if premise == Proposition::Truth {
            return from_observed_parts(conclusion, bindings, observation);
        }
        let conclusion = match from_observed_parts(conclusion, bindings, observation) {
            Ok(conclusion) => conclusion,
            Err(Unbound::Unproved(_)) if matches!(observation, Observation::Premise) => {
                return Ok(Proposition::Truth);
            }
            Err(error) => return Err(error),
        };
        if conclusion == Proposition::Truth {
            return Ok(Proposition::Truth);
        }
        return Ok(Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(conclusion),
        });
    }
    let (parts, conjunction) = match clause {
        Proposition::Conjunction(parts) => (parts, true),
        Proposition::Disjunction(parts) => (parts, false),
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::Equal(..)
        | Proposition::LessThan(..)
        | Proposition::LessOrEqual(..)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => {
            return match observation {
                Observation::Goal => substitute_sufficient_clause(clause, bindings),
                Observation::Premise => substitute(clause, bindings),
            };
        }
    };
    let (deciding, unit) = if conjunction {
        (Proposition::Falsehood, Proposition::Truth)
    } else {
        (Proposition::Truth, Proposition::Falsehood)
    };
    let mut kept = Vec::with_capacity(parts.len());
    let mut unstated = None;
    for part in parts {
        match from_observed_parts(part, bindings, observation) {
            Ok(part) if part == deciding => return Ok(deciding),
            Ok(part) if part == unit => {}
            Ok(mut part) => match &mut part {
                Proposition::Conjunction(nested) if conjunction => {
                    kept.extend(std::mem::take(nested));
                }
                Proposition::Disjunction(nested) if !conjunction => {
                    kept.extend(std::mem::take(nested));
                }
                Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Conjunction(_)
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => kept.push(part),
            },
            Err(Unbound::Unproved(detail)) => {
                unstated = unstated.or(Some(Unbound::Unproved(detail)))
            }
            Err(unbound) => return Err(unbound),
        }
    }
    if let Some(unbound) = unstated
        && (matches!(observation, Observation::Goal) == conjunction || kept.is_empty())
    {
        return Err(unbound);
    }
    if kept.len() > 1 {
        kept.sort();
        kept.dedup();
    }
    Ok(match kept.len() {
        0 => unit,
        1 => kept.pop().expect("single element"),
        _ if conjunction => Proposition::Conjunction(kept),
        _ => Proposition::Disjunction(kept),
    })
}

impl From<&'static str> for Unbound {
    fn from(detail: &'static str) -> Self {
        Self::Unsupported(detail)
    }
}

/// A call's erased lane: each `[erased]` scalar formal of the callee with the
/// term the call supplies for it. `wiki/spec/proofs/contracts.md`, "Explicit
/// erased bindings": "Construction supplies the erased term". The check
/// tables hold no row for such an actual, because it is a term and not a
/// value or a place, so it is read from the call in the lowered form, where
/// Terminal Psi keeps it (`erased_arguments`). A term names values of the
/// caller or literals; any other form is refused, as in `substitute`.
pub(crate) fn erased_actuals(
    module: &TerminalModule,
    contract: &call_contracts::PublicContract<'_>,
    inputs: call_contracts::Inputs<'_>,
    id: MachineId,
    invocation: terminal_check_tables::InvocationId,
) -> Checked<Vec<(ValueId, ScalarTerm)>> {
    let refuse = |reason, detail| refusal(reason, id, Construct::Invocation(invocation), detail);
    if contract.erased_proof_formals.len() != inputs.erased_proof_arguments.len()
        || !contract
            .erased_proof_formals
            .iter()
            .zip(inputs.erased_proof_arguments)
            .all(|(formal, actual)| match formal.source {
                terminal_psi::ProofFormalSource::GenericParameter(_) => matches!(
                    actual,
                    semantic_vocabulary::ProofTerm::Mathematical { .. }
                        | semantic_vocabulary::ProofTerm::InvocationFormal { .. }
                ),
                terminal_psi::ProofFormalSource::ValueParameter(_) => {
                    terminal_semantics::aggregate_proof_matches(module, id, formal, actual)
                }
            })
    {
        return Err(refuse(
            RefusalReason::ForeignIdentity,
            "erased proof argument does not supply its declared evidence",
        ));
    }
    let supplied = inputs.erased_arguments;
    if supplied.len() != contract.erased_scalar_formals.len() {
        return Err(refuse(
            RefusalReason::ForeignIdentity,
            "call supplies another number of erased terms than its callee declares",
        ));
    }
    contract
        .erased_scalar_formals
        .iter()
        .zip(supplied)
        .map(|(formal, term)| match term {
            term if term.scalar_type() != formal.scalar_type => Err(refuse(
                RefusalReason::ForeignIdentity,
                "erased actual type differs from its formal",
            )),
            ScalarTerm::BooleanField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                ..
            }
            | ScalarTerm::IntegerField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                ..
            }
            | ScalarTerm::IeeeFloatField {
                version: semantic_vocabulary::ContentPlaceVersion::Current,
                ..
            }
            | ScalarTerm::Value { .. }
            | ScalarTerm::Integer { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Boolean(_)
            | ScalarTerm::DeclarationApplication { .. } => Ok((formal.id, term.clone())),
            ScalarTerm::Application { .. }
            | ScalarTerm::StructuralRead { .. }
            | ScalarTerm::BooleanField { .. }
            | ScalarTerm::IntegerField { .. }
            | ScalarTerm::IeeeFloatField { .. }
            | ScalarTerm::ViewExtent { .. }
            | ScalarTerm::BooleanNot { .. }
            | ScalarTerm::BooleanEqual { .. }
            | ScalarTerm::IntegerEqual { .. }
            | ScalarTerm::IntegerLessThan { .. }
            | ScalarTerm::IntegerLessOrEqual { .. }
            | ScalarTerm::IntegerBitwiseAnd { .. }
            | ScalarTerm::IntegerBitwiseNot { .. }
            | ScalarTerm::IntegerWiden { .. }
            | ScalarTerm::IntegerExactCast { .. }
            | ScalarTerm::IntegerBitwiseOr { .. }
            | ScalarTerm::IntegerBitwiseXor { .. }
            | ScalarTerm::WrappingIntegerShiftLeft { .. }
            | ScalarTerm::WrappingIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerShiftLeft { .. }
            | ScalarTerm::ExactIntegerShiftRight { .. }
            | ScalarTerm::ExactIntegerAdd { .. }
            | ScalarTerm::ExactIntegerSubtract { .. }
            | ScalarTerm::ExactIntegerMultiply { .. }
            | ScalarTerm::ExactIntegerDivide { .. }
            | ScalarTerm::ExactIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerDivide { .. }
            | ScalarTerm::WrappingIntegerRemainder { .. }
            | ScalarTerm::SaturatingIntegerDivide { .. }
            | ScalarTerm::SaturatingIntegerRemainder { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::ByteSequencePredicate { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => Err(refuse(
                RefusalReason::ForeignIdentity,
                "erased actual is not a scalar proof input",
            )),
        })
        .collect()
}

/// A call's erased terms standing for the callee's `[erased]` scalar
/// formals, over the bindings of its runtime formals. An erased formal's
/// identity follows the callee's result pseudo-value
/// (`Signature::formal_values`), so it never collides with a runtime formal;
/// every other name is the runtime bindings' to resolve.
pub(crate) struct ErasedTerms<'a, B: Bindings<Error = Unbound> + ?Sized> {
    pub(crate) terms: &'a [(ValueId, ScalarTerm)], // (erased_formal_id, supplied_term) pairs; IDs follow result pseudo-value so they never collide with runtime formals.
    pub(crate) runtime: &'a mut B,
}

impl<B: Bindings<Error = Unbound> + ?Sized> Bindings for ErasedTerms<'_, B> {
    type Error = Unbound;
    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Unbound> {
        self.runtime.whole_input(root)
    }
    fn projected_identity(
        &mut self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Unbound> {
        self.runtime.projected_identity(subject)
    }
    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Unbound> {
        self.runtime.identity_input(subject)
    }
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.runtime.validate_float_meaning_source(source)
    }

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        let Some((_, supplied)) = self.terms.iter().find(|(formal, _)| *formal == id) else {
            return self.runtime.value(id, scalar_type);
        };
        if supplied.scalar_type() != scalar_type {
            return Err(Unbound::foreign(
                "erased actual type differs from the formal's",
            ));
        }
        Ok(supplied.clone())
    }

    fn value_alternatives(
        &mut self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<GoalValues, Unbound> {
        if self.terms.iter().any(|(formal, _)| *formal == id) {
            self.value(id, scalar_type).map(GoalValues::single)
        } else {
            self.runtime.value_alternatives(id, scalar_type)
        }
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.field(version, root, path, scalar_type)
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime
            .structural_read(version, root, path, scalar_type)
    }

    fn structural_read_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        scalar_type: ScalarType,
    ) -> Result<GoalValues, Unbound> {
        self.runtime
            .structural_read_alternatives(version, root, path, scalar_type)
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<GoalValues, Unbound> {
        self.runtime
            .field_alternatives(version, root, path, scalar_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.extent(root, path, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Unbound> {
        self.runtime.byte_predicate(predicate, root, path)
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Unbound> {
        self.runtime.byte_contents(version, root, path)
    }

    fn case(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        self.runtime.case(version, root, path, case)
    }
}

/// The caller's scalar actual a callee's scalar formal stands for.
pub(crate) fn scalar_actual(
    actuals: &[ValueId],
    tables: &MachineTables,
    id: ValueId,
    scalar_type: ScalarType,
) -> Result<ScalarTerm, Unbound> {
    let actual = usize::try_from(id.get() - 1)
        .ok()
        .and_then(|position| actuals.get(position))
        .ok_or_else(|| Unbound::foreign("clause names a value that is not a formal"))?;
    let row = tables
        .values
        .get(*actual)
        .ok_or_else(|| Unbound::foreign("actual is past the end of the caller's values"))?;
    if row.scalar_type != scalar_type {
        return Err(Unbound::foreign("actual type differs from the formal's"));
    }
    Ok(ScalarTerm::value(*actual, scalar_type))
}

/// Bindings for substituting one `CollectionOperationContract`'s `requires`
/// clauses over the exact scalar actuals and measured/declared collection
/// extent at its occurrence (`wiki/spec/language/expressions.md#contract-gated-core-operations`).
pub(crate) struct CollectionContractBindings<'a> {
    pub(crate) contract: &'a terminal_check_tables::contracts::CollectionOperationContract,
    pub(crate) tables: &'a MachineTables,
}

impl Bindings for CollectionContractBindings<'_> {
    type Error = Unbound;

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Unbound> {
        scalar_actual(&self.contract.scalar_actuals, self.tables, id, scalar_type)
    }

    fn field(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Unbound> {
        Err(Unbound::foreign(
            "core collection contract cannot project arbitrary storage fields",
        ))
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Unbound> {
        if root.get() != 1 || !path.is_empty() {
            return Err(Unbound::foreign(
                "core collection contract extent must name the collection parameter",
            ));
        }
        let expected = ScalarType::Integer(scalar_type);
        if let Some(length) = self.contract.collection_length {
            let row = self.tables.values.get(length).ok_or_else(|| {
                Unbound::foreign("collection length value is past the end of this machine's values")
            })?;
            if row.scalar_type != expected {
                return Err(Unbound::foreign(
                    "collection length carrier differs from contract extent type",
                ));
            }
            return Ok(ScalarTerm::value(length, expected));
        }
        if let Some(extent) = &self.contract.extent {
            if extent.scalar_type() != expected {
                return Err(Unbound::foreign(
                    "collection extent carrier differs from contract extent type",
                ));
            }
            return Ok(extent.clone());
        }
        Err(Unbound::foreign(
            "core collection contract has neither a measured length nor a declared extent",
        ))
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Unbound> {
        Err(Unbound::foreign(
            "core collection contract cannot inspect sum cases",
        ))
    }
}

/// How `at_call_actuals` substitutes a callee entry clause over the call's bindings.
#[derive(Clone, Copy)]
pub(crate) enum CallClauseMode {
    Direct,
    Goal,
}

impl CallClauseMode {
    fn state<B: Bindings<Error = Unbound> + ?Sized>(
        self,
        clause: &Proposition,
        bindings: &mut B,
    ) -> Result<Proposition, Unbound> {
        match self {
            Self::Direct => substitute(clause, bindings),
            Self::Goal => substitute_goal(clause, bindings),
        }
    }
}

/// States one of a callee's entry clauses (a `requires` or a published crash
/// route) over one call according to `mode`. A scalar formal is the scalar
/// actual in its lane, an `[erased]` formal is the term the call supplies, and
/// a field or element of a record formal is what that storage of the record
/// actual holds when the call is made (calls_and_outcomes.md: "Declared
/// requirements and published crash routes describe invocation entry").
pub(crate) fn at_call_actuals<'a>(
    (storage, references): (
        &places::Storage<'a>,
        &mut terminal_semantics::descriptor_results::DescriptorAnalysis<'a>,
    ),
    tables: &MachineTables,
    (invocation, row, call): (
        terminal_check_tables::InvocationId,
        &terminal_check_tables::edges::InvocationRow,
        &call_contracts::Invocation<'_>,
    ),
    id: MachineId,
    concerns: Construct,
    clause: &Proposition,
    mode: CallClauseMode,
) -> Checked<Proposition> {
    let mut erased = erased_actuals(
        storage.module(),
        &call.contract,
        call.inputs,
        id,
        invocation,
    )?;
    let formals = call.structural_inputs();
    let site = match row.site {
        InvocationSite::Operation(operation) => terminal_psi::CallSite::Operation(operation),
        InvocationSite::InvokeNoNormal(edge) | InvocationSite::ExternalCompletion(edge) => {
            terminal_psi::CallSite::Edge(edge)
        }
        InvocationSite::Cleanup {
            edge,
            action_ordinal,
        } => {
            let mut runtime = storage.at_cleanup_call(
                references,
                tables,
                &row.actuals,
                formals,
                edge,
                action_ordinal,
                concerns,
            )?;
            return mode
                .state(
                    clause,
                    &mut ErasedTerms {
                        terms: &erased,
                        runtime: &mut runtime,
                    },
                )
                .map_err(|unbound| unbound.refusal(id, concerns));
        }
    };
    let mut runtime = storage.at_call(references, tables, &row.actuals, formals, site, concerns)?;
    if erased.is_empty() {
        return mode
            .state(clause, &mut runtime)
            .map_err(|unbound| unbound.refusal(id, concerns));
    }
    runtime
        .freeze_erased_terms(&mut erased, |id| clause.any_value_id(|found| found == id))
        .and_then(|()| {
            mode.state(
                clause,
                &mut ErasedTerms {
                    terms: &erased,
                    runtime: &mut runtime,
                },
            )
        })
        .map_err(|unbound| unbound.refusal(id, concerns))
}

/// The scalar value an operation defines, if any: a call's result value.
pub(crate) fn operation_result(
    lowered: &TerminalMachine,
    operation: OperationId,
) -> Option<ValueId> {
    lowered
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .find(|candidate| candidate.id == operation)
        .and_then(|found| match &found.result {
            terminal_psi::OperationResult::Scalar(declaration) => Some(declaration.id),
            terminal_psi::OperationResult::Unit | terminal_psi::OperationResult::Structural(_) => {
                None
            }
        })
}

#[cfg(test)]
mod refusal_tests {
    use super::*;
    use arena::NumericId;
    use semantic_vocabulary::{
        IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType, ProofTerm,
    };
    use terminal_check_tables::contracts::CollectionOperationContract;
    use terminal_check_tables::values::{ValueOrigin, ValueRow};

    fn u64_type() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 64).unwrap()
    }

    #[test]
    fn semantics_refusal_separates_malformed_ir_from_unsupported_carriers() {
        let machine = MachineId::new(1).unwrap();
        let operation_id = OperationId::new(2).unwrap();
        let refuse = semantics_refusal(machine, operation_id);
        let malformed = refuse(terminal_semantics::OperationSemanticError::UnknownValue(
            ValueId::new(9).unwrap(),
        ));
        assert_eq!(malformed.reason, RefusalReason::ForeignIdentity);
        let unsupported =
            refuse(terminal_semantics::OperationSemanticError::UnresolvedIntegerWidth(u64_type()));
        assert_eq!(unsupported.reason, RefusalReason::Unsupported);
    }

    #[test]
    fn erased_actuals_admits_float_literals_and_rejects_malformed_inputs_as_foreign_identity() {
        let mut elaboration = crate::test_pipeline::lower_entry_with_core(
            "machine callee(x [erased]: u64) {} machine entry() { callee(1u64); }",
        );
        let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let callee_index = elaboration
            .module
            .machines
            .iter()
            .position(|machine| !machine.contract.erased_scalar_formals.is_empty())
            .expect("callee must have an erased scalar formal");
        let formal_id = elaboration.module.machines[callee_index]
            .contract
            .erased_scalar_formals[0]
            .id;
        elaboration.module.machines[callee_index]
            .contract
            .erased_scalar_formals[0]
            .scalar_type = f64_ty;
        let caller_index = 1 - callee_index;
        let caller = &elaboration.module.machines[caller_index];
        let caller_tables = elaboration
            .tables
            .machines
            .get(caller.id)
            .expect("caller tables");
        let (invocation, row) = caller_tables
            .invocations
            .iter()
            .next()
            .expect("caller must invoke callee");
        let call =
            call_contracts::invocation(&elaboration.module, caller, caller_tables, invocation, row)
                .expect("call contract must resolve");

        let float_lit = ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(1.5f64.to_bits()));
        let float_inputs = call_contracts::Inputs {
            erased_arguments: std::slice::from_ref(&float_lit),
            erased_proof_arguments: &[],
            ..call.inputs
        };
        let bound = erased_actuals(
            &elaboration.module,
            &call.contract,
            float_inputs,
            caller.id,
            invocation,
        )
        .expect("IeeeFloatLiteral erased actual must be accepted");
        assert_eq!(bound, vec![(formal_id, float_lit.clone())]);

        // Negative twin 1: mismatched erased proof argument count -> ForeignIdentity.
        let extra_proof = [ProofTerm::InvocationFormal { position: 0 }];
        let bad_proof = erased_actuals(
            &elaboration.module,
            &call.contract,
            call_contracts::Inputs {
                erased_proof_arguments: &extra_proof,
                ..float_inputs
            },
            caller.id,
            invocation,
        )
        .expect_err("extra erased proof argument must refuse");
        assert_eq!(bad_proof.reason, RefusalReason::ForeignIdentity);

        // Negative twin 2: non-Current field term in erased actual -> ForeignIdentity.
        let entry_field = ScalarTerm::IeeeFloatField {
            version: semantic_vocabulary::ContentPlaceVersion::Entry,
            root: PlaceId::new(1).unwrap(),
            path: Vec::new(),
            format: IeeeFloatFormat::Binary64,
        };
        let bad_term = erased_actuals(
            &elaboration.module,
            &call.contract,
            call_contracts::Inputs {
                erased_arguments: std::slice::from_ref(&entry_field),
                ..float_inputs
            },
            caller.id,
            invocation,
        )
        .expect_err("Entry-versioned field in erased actual must refuse");
        assert_eq!(bad_term.reason, RefusalReason::ForeignIdentity);
    }

    #[test]
    fn scalar_actual_and_collection_contract_faults_refuse_as_foreign_identity() {
        let machine = MachineId::new(1).unwrap();
        let concerns = Construct::Obligation(ObligationId::new(1).unwrap());
        let mut tables = MachineTables::default();
        tables.values.push(ValueRow {
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            origin: ValueOrigin::MachineParameter { position: 0 },
            rigid: None,
        });
        let u64_ty = ScalarType::Integer(u64_type());

        let missing_formal = scalar_actual(&[], &tables, ValueId::new(1).unwrap(), u64_ty)
            .unwrap_err()
            .refusal(machine, concerns);
        assert_eq!(missing_formal.reason, RefusalReason::ForeignIdentity);
        assert_eq!(
            missing_formal.site,
            terminal_check_tables::RefusalSite::Machine(machine, concerns)
        );

        let missing_actual = scalar_actual(
            &[ValueId::new(9).unwrap()],
            &tables,
            ValueId::new(1).unwrap(),
            u64_ty,
        )
        .unwrap_err()
        .refusal(machine, concerns);
        assert_eq!(missing_actual.reason, RefusalReason::ForeignIdentity);

        let wrong_type = scalar_actual(
            &[ValueId::new(1).unwrap()],
            &tables,
            ValueId::new(1).unwrap(),
            u64_ty,
        )
        .unwrap_err()
        .refusal(machine, concerns);
        assert_eq!(wrong_type.reason, RefusalReason::ForeignIdentity);

        let contract = CollectionOperationContract {
            site: terminal_check_tables::obligations::ExecutionSite::Operation(
                OperationId::new(1).unwrap(),
            ),
            primitive: language_core::sealed_intrinsics::CollectionPrimitive::Read,
            terminal_obligation: None,
            point: ProgramPoint::BlockEntry(semantic_vocabulary::BlockId::new(1).unwrap()),
            collection_place: terminal_check_tables::ExactPlaceId::new(1).unwrap(),
            collection_length: None,
            extent: None,
            scalar_actuals: Vec::new(),
            result_place: None,
            requires: Vec::new(),
            ensures: Vec::new(),
            requirement_obligations: Vec::new(),
        };
        let mut bindings = CollectionContractBindings {
            contract: &contract,
            tables: &tables,
        };
        for error in [
            bindings
                .field(
                    semantic_vocabulary::ContentPlaceVersion::Current,
                    PlaceId::new(1).unwrap(),
                    &[],
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )
                .unwrap_err(),
            bindings
                .extent(PlaceId::new(2).unwrap(), &[], u64_type())
                .unwrap_err(),
            bindings
                .extent(PlaceId::new(1).unwrap(), &[], u64_type())
                .unwrap_err(),
            bindings
                .case(
                    semantic_vocabulary::ContentPlaceVersion::Current,
                    PlaceId::new(1).unwrap(),
                    &[],
                    StructuralCaseId::new(1).unwrap(),
                )
                .unwrap_err(),
        ] {
            let refused = error.refusal(machine, concerns);
            assert_eq!(
                refused.reason,
                RefusalReason::ForeignIdentity,
                "{refused:?}"
            );
            assert_eq!(
                refused.site,
                terminal_check_tables::RefusalSite::Machine(machine, concerns)
            );
        }
    }
}
