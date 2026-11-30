/*
    The authored-selection ledger: one exact declaration occurrence per
    source question. A pattern's implicit equality can share its head's
    position with a different operator written in that head.

    Compiler rewrites may copy an authored expression before selection; every
    retained copy of the same operator binds to its original occurrence.
    Expression, conformance-reference, and constant-initializer selections
    finalize here once their declarations have symbols.
*/

use crate::declaration_selection::{
    AuthoredDeclarationSelectionExposure as Exposure, AuthoredDeclarationSelectionKind as Kind,
    AuthoredDeclarationSelectionLateBinding as LateBinding, BuildOperation,
    ResolvedAuthoredCallBinding,
};
use crate::resolution::lowering::lowerer::{
    PendingAuthoredExpression, PendingAuthoredProofMembership,
};
use crate::resolution::tables::body_expressions;
use crate::resolution::tables::resolved_declarations;
use crate::source_selections::{
    AuthoredDeclarationSelection, AuthoredDeclarationSelectionOccurrenceId,
    AuthoredDeclarationSelectionRecordError, CompilerDerivedSelectionPartition,
};
use diagnostics::Diagnostic;
use source_text::SourceSpan;
/* Handle-keyed maps take the integer hasher; none is iterated for output order. */
use crate::resolution::names::qualified_payload_free_case_type;
use crate::resolution::names::type_predicates::type_operand_nodes;
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::name::DiagnosticName;
use crate::source_resolved::{
    SymbolResolvedTrees,
    expression::{ExpressionHandle, ExpressionNode},
};
use crate::source_symbols::{JoinedPath, SymbolLookup};
use arena::HandleKeyMap as HashMap;
use std::collections::HashSet;
use symbols::SymbolHandle;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum CandidateTarget {
    Resolved(SymbolHandle),
    LateBound(LateBinding),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
enum OperatorQuestion {
    Binary(std::mem::Discriminant<crate::source_resolved::expression::BinaryOperator>),
    Unary(std::mem::Discriminant<crate::source_resolved::expression::UnaryOperator>),
    Index,
}

impl OperatorQuestion {
    fn of(node: &ExpressionNode) -> Option<Self> {
        match node {
            ExpressionNode::Binary(binary) => {
                Some(Self::Binary(std::mem::discriminant(&binary.operator)))
            }
            ExpressionNode::Unary(unary) => {
                Some(Self::Unary(std::mem::discriminant(&unary.operator)))
            }
            ExpressionNode::Indexed(_) => Some(Self::Index),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum StaticArgumentStep {
    Argument(usize),
    Member,
}

#[derive(Debug, Clone)]
struct Candidate {
    argument_path: Option<Vec<StaticArgumentStep>>,
    expression: ExpressionHandle,
    source_span: SourceSpan,
    kind: Kind,
    target: CandidateTarget,
}

#[derive(Debug)]
struct CandidateGroup {
    source_span: SourceSpan,
    exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
    kind: Kind,
    compiler_partition: Option<crate::source_selections::CompilerDerivedSelectionPartition>,
    target: CandidateTarget,
    expressions: Vec<ExpressionHandle>,
    arguments: Vec<(ExpressionHandle, Vec<StaticArgumentStep>)>,
    top_level_static_argument_position: Option<usize>,
}

fn reconcile_copy_targets(
    program: &SymbolResolvedTrees,
    source_span: SourceSpan,
    kind: Kind,
    retained: CandidateTarget,
    candidate: CandidateTarget,
) -> Result<CandidateTarget, Diagnostic> {
    match (retained, candidate) {
        (CandidateTarget::Resolved(left), CandidateTarget::Resolved(right)) if left == right => {
            Ok(retained)
        }
        (CandidateTarget::LateBound(left), CandidateTarget::LateBound(right)) if left == right => {
            Ok(retained)
        }
        (CandidateTarget::Resolved(_), CandidateTarget::LateBound(_)) => Ok(retained),
        (CandidateTarget::LateBound(_), CandidateTarget::Resolved(_)) => Ok(candidate),
        (CandidateTarget::Resolved(left), CandidateTarget::Resolved(right)) => {
            let correspondence = resolved_symbols_share_authored_declaration(program, left, right);
            if matches!(correspondence, Ok(true)) {
                return Ok(CandidateTarget::Resolved(earlier_symbol(left, right)));
            }
            let reason = correspondence
                .err()
                .map_or_else(String::new, |reason| format!("; {reason}"));
            // Preserve the refusing coordinates so equal printed names do not hide
            // a missing declaration or a different evidence owner.
            let coordinate = |symbol| {
                let row = program.symbols.get(symbol);
                let parent = row.parent;
                let parent_kind = parent.is_valid().then(|| program.symbols.get(parent).kind);
                (
                    symbol,
                    row.kind,
                    parent,
                    parent_kind,
                    program.symbols.symbol_source_span(symbol),
                    program.symbols.symbol_provenance_source_span(symbol),
                )
            };
            Err(Diagnostic::error(format!(
                "compiler-derived copies of one authored {kind:?} selection resolved inconsistently: `{}` versus `{}`{reason}; left coordinate={:?}; right coordinate={:?}",
                program.symbols.display_path(left, "::"),
                program.symbols.display_path(right, "::"),
                coordinate(left), coordinate(right),
            ))
            .with_source_span(source_span))
        }
        _ => Err(Diagnostic::error(format!(
            "compiler-derived copies of one authored {kind:?} selection resolved inconsistently"
        ))
        .with_source_span(source_span)),
    }
}

fn earlier_symbol(left: SymbolHandle, right: SymbolHandle) -> SymbolHandle {
    if left.arena_index() <= right.arena_index() {
        left
    } else {
        right
    }
}

/*
    Freeze the original call declaration after this owner has reconciled copied
    expressions. A current executable copy need not have the original handle;
    consumers receive this correspondence instead of repeating that judgment.
*/
pub(crate) fn original_call_target(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
) -> Result<Option<SymbolHandle>, Diagnostic> {
    let table = &program.tables.bodies.expressions;
    let ExpressionNode::Call(call) = table.expression(expression) else {
        return Ok(None);
    };
    let mut original = None;
    for occurrence in table.authored_selection_occurrences(expression) {
        let Some(selection) = program.authored_declaration_selections().get(occurrence) else {
            return Err(Diagnostic::error(
                "original call correspondence lost its occurrence",
            ));
        };
        if selection.kind() != Kind::Call || selection.source_span() != call.target.source_span() {
            continue;
        }
        let Some(target) = selection
            .target()
            .as_resolved()
            .map(|selected| selected.selected_symbol())
        else {
            continue;
        };
        reconcile_copy_targets(
            program,
            selection.source_span(),
            Kind::Call,
            CandidateTarget::Resolved(target),
            CandidateTarget::Resolved(call.target_symbol),
        )?;
        let binding = (target, selection.exposure(), selection.compiler_partition());
        if original.is_some_and(|previous| previous != binding) {
            return Err(Diagnostic::error(
                "original call correspondence has conflicting occurrence owners",
            )
            .with_source_span(selection.source_span()));
        }
        original = Some(binding);
    }
    Ok(original.map(|(target, _, _)| target))
}

fn resolved_symbols_share_authored_declaration(
    program: &SymbolResolvedTrees,
    left: SymbolHandle,
    right: SymbolHandle,
) -> Result<bool, String> {
    if program.symbols.get(left).kind != program.symbols.get(right).kind {
        return Ok(false);
    }
    // Generated entries and evidence children have no declaration token of their
    // own. Use their authenticated declaration for every copied selection; the
    // executable call or static operand still retains its exact selected handle.
    let left_custody = super::call_identity::selected_declaration_source(program, left);
    let right_custody = super::call_identity::selected_declaration_source(program, right);
    if matches!((&left_custody, &right_custody), (Ok(left), Ok(right)) if left == right) {
        return Ok(true);
    }
    Err(format!(
        "declaration custody left={left_custody:?} right={right_custody:?}",
    ))
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn finalize_authored_expression_selections(
    program: &mut SymbolResolvedTrees,
    work: &[ExpressionHandle],
    pending: &[PendingAuthoredExpression],
    pending_proof_memberships: &[PendingAuthoredProofMembership],
    projected_alias_calls: &[ExpressionHandle],
    first_roots: crate::resolution::lowering::lowerer::RootWatermarks,
    first_signature_contract: usize,
    seeded_completed_machines: Option<&crate::resolution::SelectedMachines>,
) -> Result<(), Diagnostic> {
    for pending_expression in pending {
        if body_expressions(program).authored_expression_exposure(pending_expression.expression)
            != Some(pending_expression.exposure)
        {
            return Err(Diagnostic::error(
                "pending authored expression lost its declared exposure before selection finalization",
            ));
        }
    }

    let authored_expressions = work
        .iter()
        .copied()
        .filter_map(|expression| {
            if body_expressions(program)
                .authored_selection_occurrences(expression)
                .len()
                != 0
            {
                return None;
            }
            body_expressions(program)
                .authored_expression_exposure(expression)
                .map(|exposure| (expression, exposure))
        })
        .collect::<Vec<_>>();

    finalize_expression_groups(
        program,
        authored_expressions,
        ExpressionOrigin::Authored,
        first_signature_contract,
    )?;

    for pending in pending_proof_memberships {
        if let ProofFact::Expression(expression) =
            program.tables.declarations.proof_facts.get(pending.fact)
            && matches!(program.tables.bodies.expressions.expression(*expression),
                ExpressionNode::Membership(membership)
                    if !membership.domain_symbol.is_valid()
                        && membership.case_type_symbol.is_valid()
                        && membership.case_symbol.is_valid())
        {
            continue;
        }
        let ProofFact::Membership(membership) =
            program.tables.declarations.proof_facts.get(pending.fact)
        else {
            return Err(Diagnostic::error(
                "authored proof-membership custody no longer identifies a membership fact",
            ));
        };
        let membership = *membership;
        if membership.authored_domain_selection.is_some() {
            continue;
        }
        let members = resolved_declarations(program)
            .domain_path_members
            .span_or_empty(membership.domain);
        let source_span = path_span(members, SourceSpan::default());
        let target = resolved_or_late(
            membership.domain_symbol,
            LateBinding::CheckedDomainMembership,
        );
        let occurrence = match target {
            CandidateTarget::Resolved(symbol) => program
                .record_resolved_authored_declaration_selection(
                    source_span,
                    pending.exposure,
                    Kind::DomainMembership,
                    symbol,
                ),
            CandidateTarget::LateBound(binding) => program
                .record_late_bound_authored_declaration_selection(
                    source_span,
                    pending.exposure,
                    Kind::DomainMembership,
                    binding,
                ),
        }
        .map_err(record_diagnostic)?;
        let ProofFact::Membership(membership) = program
            .tables
            .declarations
            .proof_facts
            .get_mut(pending.fact)
        else {
            unreachable!("validated authored proof-membership fact changed variant")
        };
        membership.authored_domain_selection = Some(occurrence);
    }

    for candidate in conformance_bound_candidates(program, first_roots) {
        record_unattached_candidate(program, candidate)?;
    }

    finalize_authored_statement_call_selections(
        program,
        first_roots.machines,
        seeded_completed_machines,
    )?;

    finalize_statement_static_argument_selections(
        program,
        first_roots.machines,
        seeded_completed_machines,
    )?;
    attach_projected_alias_calls(program, projected_alias_calls, first_signature_contract)
}

pub(super) fn normalize_case_membership_facts(
    program: &mut SymbolResolvedTrees,
    pending: &[PendingAuthoredProofMembership],
) -> Result<(), Diagnostic> {
    for pending in pending {
        let ProofFact::Membership(membership) =
            program.tables.declarations.proof_facts.get(pending.fact)
        else {
            continue;
        };
        let membership = *membership;
        let members = program.domain_path_members(membership.domain);
        let source_span = path_span(members, SourceSpan::default());
        let name = members.joined_path();
        let selected =
            crate::resolution::names::membership_selection(&program.symbols, &name, source_span)
                .map_err(|message| {
                    Diagnostic::error(message)
                        .with_refusal_kind(diagnostics::ResolutionRefusalKind::AmbiguousMembership)
                        .with_source_span(source_span)
                })?;
        let Some(crate::resolution::names::MembershipSelection::Case {
            owner: case_type_symbol,
            case: case_symbol,
        }) = selected
        else {
            continue;
        };
        if membership.domain_symbol.is_valid() || membership.authored_domain_selection.is_some() {
            continue;
        }
        let members = members.to_vec();
        let fact_span = program
            .proof_fact_source_span(pending.fact)
            .unwrap_or(source_span);
        let expressions = &mut program.tables.bodies.expressions;
        let partition = expressions.compiler_selection_partition(membership.value);
        let mut domain = arena::HandleSpan::empty();
        for member in members {
            expressions.push_name_path_member(&mut domain, member);
        }
        let expression = expressions.insert(ExpressionNode::Membership(
            crate::source_resolved::expression::TableMembershipExpression {
                is_pattern: false,
                value: membership.value,
                domain,
                domain_arguments: membership.domain_arguments,
                domain_symbol: SymbolHandle::invalid(),
                case_type_symbol,
                case_symbol,
            },
        ));
        expressions.set_source_span(expression, fact_span);
        expressions.set_authored_expression_exposure(expression, pending.exposure);
        if let Some(partition) = partition {
            expressions.set_compiler_selection_partition(expression, partition);
        }
        *program
            .tables
            .declarations
            .proof_facts
            .get_mut(pending.fact) = ProofFact::Expression(expression);
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
enum AuthoredStatementCallSite {
    Statement {
        statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
        offset: usize,
    },
    TransitionTarget {
        statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
        offset: usize,
        continuation: bool,
    },
}

#[derive(Debug, Clone, Copy)]
struct AuthoredStatementCallCandidate {
    site: AuthoredStatementCallSite,
    source_span: SourceSpan,
    compiler_partition: Option<crate::source_selections::CompilerDerivedSelectionPartition>,
    target: CandidateTarget,
}

fn collect_authored_statement_call_candidates(
    program: &SymbolResolvedTrees,
    statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
    partition: Option<CompilerDerivedSelectionPartition>,
    candidates: &mut Vec<AuthoredStatementCallCandidate>,
) {
    use crate::source_resolved::statement::Statement;
    for (offset, statement) in program
        .construction_statements(statements)
        .iter()
        .enumerate()
    {
        match statement {
            Statement::Call(call)
                if call.operational_acknowledgement.origin
                    == language_core::CallOperationalAcknowledgementOrigin::Source
                    && !program
                        .symbols
                        .builtin_function_for_symbol(call.target_symbol)
                        .is_some_and(symbols::BuiltinFunction::is_source_special_form)
                    && call.authored_call_selection.is_none()
                    && nonempty(call.target.source_span()) =>
            {
                candidates.push(AuthoredStatementCallCandidate {
                    site: AuthoredStatementCallSite::Statement { statements, offset },
                    source_span: call.target.source_span(),
                    compiler_partition: partition,
                    target: resolved_or_late(call.target_symbol, LateBinding::CheckedCall),
                });
            }
            Statement::Transition(transition) => {
                collect_authored_transition_call_candidate(
                    program,
                    statements,
                    offset,
                    false,
                    &transition.target,
                    partition,
                    candidates,
                );
                if let Some(continuation) = &transition.continuation {
                    collect_authored_transition_call_candidate(
                        program,
                        statements,
                        offset,
                        true,
                        continuation,
                        partition,
                        candidates,
                    );
                }
            }
            Statement::Assembly(handle) => {
                let declarations = &program.tables.declarations;
                let graph = declarations.assembly_graphs.get(*handle);
                for block in declarations.assembly_blocks.span_or_empty(graph.blocks) {
                    collect_authored_statement_call_candidates(
                        program,
                        block.instructions,
                        partition,
                        candidates,
                    );
                }
            }
            _ => {}
        }
        for block in program.statement_block_spans(statement) {
            collect_authored_statement_call_candidates(program, block, partition, candidates);
        }
    }
}

fn finalize_authored_statement_call_selections(
    program: &mut SymbolResolvedTrees,
    first_machine: usize,
    seeded_completed_machines: Option<&crate::resolution::SelectedMachines>,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
    let mut candidates = Vec::new();
    for (ordinal, machine) in program.machines.iter().enumerate() {
        if ordinal < first_machine
            && seeded_completed_machines
                .is_some_and(|completed| !completed.contains(machine.symbol))
        {
            continue;
        }
        for state_handle in program.machine_state_handles(machine.states) {
            let state = program.machine_state(*state_handle);
            collect_authored_statement_call_candidates(
                program,
                state.construction_statement_span(),
                machine.compiler_selection_partition,
                &mut candidates,
            );
        }
    }

    for candidate in candidates {
        let occurrence = if let Some(selection) = existing_occurrence(
            program,
            candidate.source_span,
            Kind::Call,
            Some(Exposure::PrivateImplementation),
            candidate.compiler_partition,
            candidate.target,
        )? {
            selection.occurrence_id()
        } else {
            match candidate.target {
                CandidateTarget::Resolved(symbol) => program
                    .record_resolved_authored_declaration_selection_in_partition(
                        candidate.source_span,
                        Exposure::PrivateImplementation,
                        Kind::Call,
                        candidate.compiler_partition,
                        symbol,
                    ),
                CandidateTarget::LateBound(binding) => program
                    .record_late_bound_authored_declaration_selection_in_partition(
                        candidate.source_span,
                        Exposure::PrivateImplementation,
                        Kind::Call,
                        candidate.compiler_partition,
                        binding,
                    ),
            }
            .map_err(record_diagnostic)?
        };
        attach_statement_call_occurrence(program, candidate.site, occurrence)?;
    }
    Ok(())
}

fn existing_occurrence(
    program: &SymbolResolvedTrees,
    source_span: SourceSpan,
    kind: Kind,
    exposure: Option<Exposure>,
    compiler_partition: Option<CompilerDerivedSelectionPartition>,
    target: CandidateTarget,
) -> Result<Option<AuthoredDeclarationSelection>, Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;

    let mut retained = None;
    for selection in program
        .authored_declaration_selections()
        .at_source_span(source_span)
    {
        if selection.kind() != kind
            || selection.compiler_partition() != compiler_partition
            || exposure.is_some_and(|exposure| selection.exposure() != exposure)
        {
            continue;
        }
        let existing_target = match selection.target() {
            Target::Resolved(existing) => CandidateTarget::Resolved(existing.selected_symbol()),
            Target::LateBound(binding) => CandidateTarget::LateBound(binding),
            Target::Intrinsic(intrinsic) => {
                return Err(Diagnostic::error(format!(
                    "authored {kind:?} reclassification found an intrinsic selection for the same source token: at {source_span:?}, retained {:?} {intrinsic:?}, candidate {target:?}, exposure {exposure:?}, partition {compiler_partition:?}", selection.occurrence_id(),
                ))
                .with_source_span(source_span));
            }
        };
        reconcile_copy_targets(program, source_span, kind, existing_target, target)?;
        if retained.is_some() {
            return Err(Diagnostic::error(format!(
                "authored {kind:?} reclassification found duplicate selections for the same source token: at {source_span:?}, earlier {retained:?}, repeated {:?} {:?}, candidate {target:?}, exposure {exposure:?}, partition {compiler_partition:?}", selection.occurrence_id(), selection.target(),
            ))
            .with_source_span(source_span));
        }
        retained = Some(*selection);
    }
    Ok(retained)
}

fn collect_authored_transition_call_candidate(
    program: &SymbolResolvedTrees,
    statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
    offset: usize,
    continuation: bool,
    target: &crate::source_resolved::statement::TransitionTarget,
    compiler_partition: Option<crate::source_selections::CompilerDerivedSelectionPartition>,
    candidates: &mut Vec<AuthoredStatementCallCandidate>,
) {
    let crate::source_resolved::statement::TransitionTarget::Named(target) = target else {
        return;
    };
    if target.authored_call_selection.is_none() && nonempty(target.source_span) {
        candidates.push(AuthoredStatementCallCandidate {
            site: AuthoredStatementCallSite::TransitionTarget {
                statements,
                offset,
                continuation,
            },
            source_span: target.source_span,
            compiler_partition,
            target: resolved_or_late(
                program
                    .machines
                    .iter()
                    .find(|machine| machine.symbol == target.symbol)
                    .and_then(|machine| program.machine_state_handles(machine.states).first())
                    .map(|state| program.machine_state(*state).symbol)
                    .unwrap_or(target.symbol),
                LateBinding::CheckedCall,
            ),
        });
    }
}

fn attach_statement_call_occurrence(
    program: &mut SymbolResolvedTrees,
    site: AuthoredStatementCallSite,
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    use crate::source_resolved::statement::{Statement, TransitionTarget};

    let (statements, offset) = match site {
        AuthoredStatementCallSite::Statement { statements, offset }
        | AuthoredStatementCallSite::TransitionTarget {
            statements, offset, ..
        } => (statements, offset),
    };
    let Some(statement) = program
        .tables
        .declarations
        .state_statements
        .span_mut_or_empty(statements)
        .get_mut(offset)
    else {
        return Err(Diagnostic::error(
            "authored call-selection site no longer identifies a statement",
        ));
    };
    match (site, statement) {
        (AuthoredStatementCallSite::Statement { .. }, Statement::Call(call)) => {
            call.authored_call_selection = Some(occurrence);
        }
        (
            AuthoredStatementCallSite::TransitionTarget { continuation, .. },
            Statement::Transition(transition),
        ) => {
            let target = if continuation {
                transition.continuation.as_mut()
            } else {
                Some(&mut transition.target)
            };
            let Some(TransitionTarget::Named(target)) = target else {
                return Err(Diagnostic::error(
                    "authored call-selection site no longer identifies a named transition",
                ));
            };
            target.authored_call_selection = Some(occurrence);
        }
        _ => {
            return Err(Diagnostic::error(
                "authored call-selection site changed kind during symbol resolution",
            ));
        }
    }
    Ok(())
}

fn nonempty(source_span: SourceSpan) -> bool {
    source_span.span.start < source_span.span.end
}

/*
    Complete the original operand occurrences after normalized map selection.
    Attachments retain copy identity; a span-only lookup cannot issue custody.
*/
pub(super) fn finalize_normalized_static_operands(
    program: &mut SymbolResolvedTrees,
    occurrences: &[AuthoredDeclarationSelectionOccurrenceId],
    exposure: Option<crate::declaration_selection::AuthoredDeclarationSelectionExposure>,
    partition: Option<CompilerDerivedSelectionPartition>,
    operands: &[super::static_arguments::ResolvedStaticOperand],
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
    for operand in operands {
        let mut candidates = occurrences
            .iter()
            .filter_map(|occurrence| program.authored_declaration_selections().get(*occurrence))
            .filter(|row| {
                row.source_span() == operand.source
                    && row.kind() == Kind::StaticArgument
                    && row.exposure() == exposure.unwrap_or(crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation)
                    && (exposure.is_none() || row.compiler_partition() == partition)
            });
        let original = candidates.next().copied().ok_or_else(|| {
            Diagnostic::error("normalized member has no attached static selection occurrence")
                .with_source_span(operand.source)
        })?;
        if candidates.next().is_some() {
            return Err(Diagnostic::error(
                "normalized member has ambiguous attached static selection occurrences",
            )
            .with_source_span(operand.source));
        }
        match original.target() {
            Target::LateBound(LateBinding::CheckedStaticArgument) => program
                .finalize_authored_declaration_selection(
                    original.occurrence_id(),
                    LateBinding::CheckedStaticArgument,
                    operand.entry,
                )
                .map_err(|reason| {
                    Diagnostic::error(format!(
                        "normalized static selection finalization failed: {reason:?}"
                    ))
                    .with_source_span(operand.source)
                })?,
            Target::Resolved(target) if target.selected_symbol() == operand.entry => {}
            _ => {
                return Err(Diagnostic::error(
                    "normalized member conflicts with its original static selection",
                )
                .with_source_span(operand.source));
            }
        }
    }
    Ok(())
}

/*
    Retain explicit realization-machine references only after closed
    conformance normalization has resolved each target to one exact machine.
    The referenced member remains private implementation even when the complete
    conformance itself is public.
*/
pub(crate) fn finalize_conformance_reference_selections(
    program: &mut SymbolResolvedTrees,
    first_conformance: usize,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;

    if program.conformances.len() <= first_conformance {
        return Ok(());
    }
    let selections = program
        .conformances
        .iter()
        .skip(first_conformance)
        .flat_map(|conformance| {
            conformance.rows.iter().filter_map(|row| {
                row.authored_realization_source_span
                    .map(|source_span| (source_span, row.realization_machine))
            })
        })
        .collect::<Vec<_>>();
    for (source_span, realization_machine) in selections {
        if !realization_machine.is_valid() {
            return Err(Diagnostic::error(
                "explicit conformance realization remained unresolved after normalization",
            )
            .with_source_span(source_span));
        }
        let candidate = UnattachedCandidate {
            source_span,
            exposure: Exposure::PrivateImplementation,
            kind: Kind::StaticPathSegment,
            target: CandidateTarget::Resolved(realization_machine),
        };
        record_unattached_candidate(program, candidate)?;
    }
    Ok(())
}

#[derive(Debug, Clone, Copy)]
struct UnattachedCandidate {
    source_span: SourceSpan,
    exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
    kind: Kind,
    target: CandidateTarget,
}

fn record_unattached_candidate(
    program: &mut SymbolResolvedTrees,
    candidate: UnattachedCandidate,
) -> Result<(), Diagnostic> {
    if selection_already_recorded(program, candidate) {
        return Ok(());
    }
    match candidate.target {
        CandidateTarget::Resolved(symbol) => program
            .record_resolved_authored_declaration_selection(
                candidate.source_span,
                candidate.exposure,
                candidate.kind,
                symbol,
            ),
        CandidateTarget::LateBound(binding) => program
            .record_late_bound_authored_declaration_selection(
                candidate.source_span,
                candidate.exposure,
                candidate.kind,
                binding,
            ),
    }
    .map(|_| ())
    .map_err(record_diagnostic)
}

fn selection_already_recorded(
    program: &SymbolResolvedTrees,
    candidate: UnattachedCandidate,
) -> bool {
    use crate::source_resolved::AuthoredDeclarationSelectionTarget;

    program
        .authored_declaration_selections()
        .at_source_span(candidate.source_span)
        .any(|row| {
            row.exposure() == candidate.exposure
                && row.kind() == candidate.kind
                && row.compiler_partition().is_none()
                && match (row.target(), candidate.target) {
                    (
                        AuthoredDeclarationSelectionTarget::Resolved(existing),
                        CandidateTarget::Resolved(candidate),
                    ) => existing.selected_symbol() == candidate,
                    (
                        AuthoredDeclarationSelectionTarget::LateBound(existing),
                        CandidateTarget::LateBound(candidate),
                    ) => existing == candidate,
                    _ => false,
                }
        })
}

fn conformance_bound_candidates(
    program: &SymbolResolvedTrees,
    first_roots: crate::resolution::lowering::lowerer::RootWatermarks,
) -> Vec<UnattachedCandidate> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;

    let mut candidates = Vec::new();
    for machine in program.machines.iter().skip(first_roots.machines) {
        collect_conformance_bound_candidates(
            &machine.conformance_bounds,
            machine.interface_exposure,
            &mut candidates,
        );
    }
    for trait_definition in program.traits.iter().skip(first_roots.traits) {
        collect_conformance_bound_candidates(
            &trait_definition.conformance_bounds,
            if trait_definition.is_public {
                Exposure::PublicInterface
            } else {
                Exposure::PrivateImplementation
            },
            &mut candidates,
        );
    }
    for data_definition in program
        .data_definitions
        .iter()
        .skip(first_roots.data_definitions)
    {
        let Some(selection) = data_definition
            .quotient
            .as_ref()
            .and_then(|quotient| quotient.equivalence.as_ref())
        else {
            continue;
        };
        if selection.conformance_name.is_source_backed() {
            candidates.push(UnattachedCandidate {
                source_span: selection.conformance_name.source_span(),
                exposure: Exposure::PrivateImplementation,
                kind: Kind::Conformance,
                target: resolved_or_late(
                    selection.conformance_symbol,
                    LateBinding::CheckedConformance,
                ),
            });
        }
    }
    candidates
}

fn collect_conformance_bound_candidates(
    bounds: &[crate::source_resolved::machine::GenericConformanceBound],
    exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure,
    candidates: &mut Vec<UnattachedCandidate>,
) {
    for bound in bounds {
        if bound.trait_name.is_source_backed() {
            candidates.push(UnattachedCandidate {
                source_span: bound.trait_name.source_span(),
                exposure,
                kind: Kind::TypeReference,
                target: resolved_or_late(bound.trait_symbol, LateBinding::CheckedStaticPathSegment),
            });
        }
    }
}

fn finalize_statement_static_argument_selections(
    program: &mut SymbolResolvedTrees,
    first_machine: usize,
    seeded_completed_machines: Option<&crate::resolution::SelectedMachines>,
) -> Result<(), Diagnostic> {
    use crate::declaration_selection::AuthoredDeclarationSelectionExposure as Exposure;
    use crate::source_resolved::statement::Statement;
    let mut sites = Vec::new();
    for (ordinal, machine) in program.machines.iter().enumerate() {
        if ordinal < first_machine
            && seeded_completed_machines
                .is_some_and(|completed| !completed.contains(machine.symbol))
        {
            continue;
        }
        for state in program.machine_state_handles(machine.states) {
            let statements = program.machine_state(*state).construction_statement_span();
            collect_statement_static_sites(
                program,
                statements,
                machine.compiler_selection_partition,
                &mut sites,
            );
        }
    }
    for (statements, offset, partition, candidates) in sites {
        let mut occurrences = Vec::with_capacity(candidates.len());
        let mut attachments = Vec::with_capacity(candidates.len());
        for (candidate, path) in candidates {
            let existing = program
                .authored_declaration_selections()
                .at_source_span(candidate.source_span)
                .filter(|selection| {
                    selection.exposure() == Exposure::PrivateImplementation
                        && selection.kind() == candidate.kind
                        && selection.compiler_partition() == partition
                })
                .map(|selection| selection.occurrence_id())
                .collect::<Vec<_>>();
            let occurrence = match existing.as_slice() {
                [occurrence] => {
                    let retained = program
                        .authored_declaration_selections()
                        .get(*occurrence)
                        .expect("indexed existing statement source selection");
                    let target = match retained.target() {
                        crate::declaration_selection::AuthoredDeclarationSelectionTarget::Resolved(target) => CandidateTarget::Resolved(target.selected_symbol()),
                        crate::declaration_selection::AuthoredDeclarationSelectionTarget::LateBound(binding) => CandidateTarget::LateBound(binding),
                        _ => return Err(Diagnostic::error("statement static input cannot reuse an intrinsic source selection").with_source_span(candidate.source_span)),
                    };
                    reconcile_copy_targets(
                        program,
                        candidate.source_span,
                        candidate.kind,
                        target,
                        candidate.target,
                    )?;
                    *occurrence
                }
                [] => match candidate.target {
                    CandidateTarget::Resolved(symbol) => program
                        .record_resolved_authored_declaration_selection_in_partition(
                            candidate.source_span,
                            Exposure::PrivateImplementation,
                            candidate.kind,
                            partition,
                            symbol,
                        ),
                    CandidateTarget::LateBound(binding) => program
                        .record_late_bound_authored_declaration_selection_in_partition(
                            candidate.source_span,
                            Exposure::PrivateImplementation,
                            candidate.kind,
                            partition,
                            binding,
                        ),
                }
                .map_err(record_diagnostic)?,
                _ => {
                    return Err(Diagnostic::error(
                        "original statement static input has ambiguous source custody",
                    )
                    .with_source_span(candidate.source_span));
                }
            };
            if let [StaticArgumentStep::Argument(position)] = path.as_slice() {
                program
                    .retain_top_level_static_argument_position(occurrence, *position)
                    .map_err(|error| {
                        Diagnostic::error(format!("static input position changed: {error:?}"))
                    })?;
            }
            attachments.push((path, occurrence));
            if !occurrences.contains(&occurrence) {
                occurrences.push(occurrence);
            }
        }
        let Some(Statement::Call(source_call)) =
            program.construction_statements(statements).get(offset)
        else {
            return Err(Diagnostic::error(
                "static input attachments lost their statement call",
            ));
        };
        let mut arguments = source_call.machine_arguments.clone();
        for (path, occurrence) in attachments {
            let Some((StaticArgumentStep::Argument(position), tail)) = path.split_first() else {
                return Err(Diagnostic::error(
                    "statement input has no exact argument address",
                ));
            };
            let argument = arguments
                .get_mut(*position)
                .ok_or_else(|| Diagnostic::error("statement input lost its exact argument"))?;
            attach_static_argument(
                &mut program.tables.bodies.expressions,
                argument,
                tail,
                occurrence,
            )?;
        }
        let Some(Statement::Call(call)) = program
            .tables
            .declarations
            .state_statements
            .span_mut_or_empty(statements)
            .get_mut(offset)
        else {
            return Err(Diagnostic::error(
                "original static-input site no longer identifies a statement call",
            ));
        };
        call.machine_arguments = arguments;
        call.authored_static_argument_selections = occurrences.into_boxed_slice();
    }
    Ok(())
}

type StatementStaticSite = (
    arena::HandleSpan<crate::source_resolved::statement::Statement>,
    usize,
    Option<CompilerDerivedSelectionPartition>,
    Vec<(UnattachedCandidate, Vec<StaticArgumentStep>)>,
);
fn collect_statement_static_sites(
    program: &SymbolResolvedTrees,
    statements: arena::HandleSpan<crate::source_resolved::statement::Statement>,
    partition: Option<CompilerDerivedSelectionPartition>,
    sites: &mut Vec<StatementStaticSite>,
) {
    use crate::source_resolved::statement::Statement;
    for (offset, statement) in program
        .construction_statements(statements)
        .iter()
        .enumerate()
    {
        match statement {
            Statement::Call(call) => {
                let mut candidates = Vec::new();
                collect_statement_static_argument_candidates(
                    program,
                    &call.machine_arguments,
                    &[],
                    call.target.source_span(),
                    BuildOperation::from_call_target(call.target.as_str())
                        .is_some_and(BuildOperation::selects_product_declarations)
                        && !call.target_symbol.is_valid(),
                    &mut candidates,
                );
                sites.push((statements, offset, partition, candidates));
            }
            Statement::Assembly(handle) => {
                let declarations = &program.tables.declarations;
                for block in declarations
                    .assembly_blocks
                    .span_or_empty(declarations.assembly_graphs.get(*handle).blocks)
                {
                    collect_statement_static_sites(program, block.instructions, partition, sites);
                }
            }
            _ => {}
        }
        for block in program.statement_block_spans(statement) {
            collect_statement_static_sites(program, block, partition, sites);
        }
    }
}

fn collect_statement_static_argument_candidates(
    program: &SymbolResolvedTrees,
    arguments: &[crate::source_resolved::expression::StaticMachineArgument],
    parent_path: &[StaticArgumentStep],
    fallback_span: SourceSpan,
    defer: bool,
    candidates: &mut Vec<(UnattachedCandidate, Vec<StaticArgumentStep>)>,
) {
    for (position, argument) in arguments.iter().enumerate() {
        let mut path = parent_path.to_vec();
        path.push(StaticArgumentStep::Argument(position));
        if has_authored_static_declaration(program, argument) {
            candidates.push((UnattachedCandidate { source_span: path_span(&argument.path, fallback_span), exposure: crate::declaration_selection::AuthoredDeclarationSelectionExposure::PrivateImplementation, kind: static_argument_kind(program, argument.symbol), target: if defer { CandidateTarget::LateBound(LateBinding::CheckedStaticArgument) } else { resolved_or_late(argument.symbol, LateBinding::CheckedStaticArgument) } }, path.clone()));
        }
        if let Some(application) = &argument.application {
            collect_statement_static_argument_candidates(
                program,
                &application.arguments,
                &path,
                fallback_span,
                defer,
                candidates,
            );
            if application.member.is_valid()
                && let Some(member) = body_expressions(program).static_member(application.member)
            {
                let mut member_path = path.clone();
                member_path.push(StaticArgumentStep::Member);
                let mut nested = Vec::new();
                collect_statement_static_argument_candidates(
                    program,
                    std::slice::from_ref(member),
                    &member_path,
                    fallback_span,
                    defer,
                    &mut nested,
                );
                for (_, address) in &mut nested {
                    address.remove(member_path.len());
                }
                candidates.extend(nested);
            }
        }
    }
}

/*
    Every expression handle inside a signature-contract clause (requires,
    ensures, and membership facts), including nested operands. A call token
    inside one of these clauses may name an uninterpreted proof application
    rather than a package declaration, so declaration-selection recording
    cannot assume a callee symbol exists for it.
*/
fn contract_clause_expression_handles(
    program: &SymbolResolvedTrees,
    first_signature_contract: usize,
) -> HashSet<ExpressionHandle, arena::BuildIndexHasher> {
    let mut handles = HashSet::default();
    for (_, contract) in program
        .tables
        .declarations
        .signature_contracts
        .iter_from(first_signature_contract)
    {
        for fact in resolved_declarations(program)
            .proof_facts
            .span_or_empty(contract.facts)
        {
            let root = match fact {
                ProofFact::Expression(expression) => *expression,
                ProofFact::Membership(membership) => membership.value,
            };
            collect_expression_subtree(program, root, &mut handles);
        }
    }
    handles
}

fn collect_expression_subtree(
    program: &SymbolResolvedTrees,
    root: ExpressionHandle,
    handles: &mut HashSet<ExpressionHandle, arena::BuildIndexHasher>,
) {
    if !root.is_valid() || !handles.insert(root) {
        return;
    }
    let expressions = &program.tables.bodies.expressions;
    match expressions.expression(root) {
        ExpressionNode::Call(call) => {
            if call.receiver.is_valid() {
                collect_expression_subtree(program, call.receiver, handles);
            }
            for argument in expressions.expression_handles(call.arguments) {
                collect_expression_subtree(program, *argument, handles);
            }
        }
        ExpressionNode::Binary(binary) => {
            collect_expression_subtree(program, binary.left, handles);
            collect_expression_subtree(program, binary.right, handles);
        }
        ExpressionNode::Unary(unary) => collect_expression_subtree(program, unary.operand, handles),
        ExpressionNode::Cast(cast) => collect_expression_subtree(program, cast.value, handles),
        ExpressionNode::Member(member) => {
            collect_expression_subtree(program, member.receiver, handles)
        }
        ExpressionNode::Borrow(borrow) => {
            collect_expression_subtree(program, borrow.target, handles)
        }
        ExpressionNode::Indexed(indexed) => {
            collect_expression_subtree(program, indexed.collection, handles);
            collect_expression_subtree(program, indexed.index, handles);
        }
        ExpressionNode::Membership(membership) => {
            collect_expression_subtree(program, membership.value, handles)
        }
        ExpressionNode::Atomic(atomic) => {
            collect_expression_subtree(program, atomic.value, handles);
            collect_expression_subtree(program, atomic.result, handles);
        }
        ExpressionNode::Range(range) => {
            collect_expression_subtree(program, range.start, handles);
            collect_expression_subtree(program, range.end, handles);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for element in expressions.expression_handles(*elements) {
                collect_expression_subtree(program, *element, handles);
            }
        }
        ExpressionNode::StructLiteral(literal) => {
            for field in expressions.struct_fields(literal.fields) {
                collect_expression_subtree(program, field.value, handles);
            }
        }
        // Contract clauses hold no block; typing refuses one there.
        ExpressionNode::Block(block) => collect_expression_subtree(program, block.tail, handles),
        ExpressionNode::Match(dispatch) => {
            for subject in expressions.match_subject_values(*dispatch) {
                collect_expression_subtree(program, subject, handles);
            }
            for arm in expressions.match_arms(dispatch.arms) {
                collect_expression_subtree(program, arm.value, handles);
                for pattern in expressions.match_row_dependencies(arm) {
                    collect_expression_subtree(program, pattern, handles);
                }
            }
        }
        ExpressionNode::SavedSubject(saved) => {
            collect_expression_subtree(
                program,
                expressions.match_subject(saved.capture).subject,
                handles,
            );
            collect_expression_subtree(program, saved.pattern_head, handles);
        }
        ExpressionNode::Name(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
}

fn expression_candidates(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
    type_operands: &HashSet<ExpressionHandle, arena::BuildIndexHasher>,
    contract_clause_expressions: &HashSet<ExpressionHandle, arena::BuildIndexHasher>,
) -> Result<Vec<Candidate>, Diagnostic> {
    let expressions = &program.tables.bodies.expressions;
    let expression_span = expressions.source_span(expression);
    let mut candidates = Vec::new();

    match expressions.expression(expression) {
        ExpressionNode::Binary(_)
            if crate::resolution::names::type_predicates::is_type_predicate(
                program, expression,
            ) => {}
        ExpressionNode::Indexed(_) if type_operands.contains(&expression) => {}
        ExpressionNode::Binary(_) | ExpressionNode::Indexed(_) | ExpressionNode::Unary(_) => {
            candidates.push(Candidate {
                argument_path: None,
                expression,
                source_span: expression_span,
                kind: Kind::Operator,
                target: CandidateTarget::LateBound(LateBinding::CheckedOperator),
            })
        }
        ExpressionNode::Call(call) => {
            let unbound_contract_call = !call.target_symbol.is_valid()
                && !call.receiver.is_valid()
                && contract_clause_expressions.contains(&expression)
                && matches!(
                    program
                        .symbols
                        .lookup_top_level_by_name_and_kinds_from_source_matching(
                            call.target.as_str(),
                            super::ANY_DECLARATION_LOOKUP_KINDS,
                            call.target.source_span(),
                            |_| true,
                        ),
                    SymbolLookup::NotFound
                );
            let data_layout_query =
                language_core::data_layout_queries::is_data_layout_query_spelling(
                    call.target.as_str(),
                    call.target_symbol.is_valid(),
                    call.receiver.is_valid(),
                );
            if call.operational_acknowledgement.origin
                == language_core::CallOperationalAcknowledgementOrigin::Source
                && !unbound_contract_call
                && !data_layout_query
                && !call.callback_result_relation.is_valid()
                && !program
                    .symbols
                    .builtin_function_for_symbol(call.target_symbol)
                    .is_some_and(symbols::BuiltinFunction::is_source_special_form)
            {
                candidates.push(Candidate {
                    argument_path: None,
                    expression,
                    source_span: call.target.source_span(),
                    kind: Kind::Call,
                    target: resolved_or_late(call.target_symbol, LateBinding::CheckedCall),
                });
            }
            collect_static_argument_candidates(
                program,
                expression,
                &call.machine_arguments,
                &[],
                BuildOperation::from_call_target(call.target.as_str())
                    .is_some_and(BuildOperation::selects_product_declarations)
                    && !call.target_symbol.is_valid(),
                &mut candidates,
            );
        }
        ExpressionNode::Cast(cast) if !cast.semantic_domain.is_empty() => {
            let members = expressions.name_path_members(cast.semantic_domain);
            candidates.push(Candidate {
                argument_path: None,
                expression,
                source_span: path_span(members, expression_span),
                kind: Kind::DomainMembership,
                target: resolved_or_late(
                    cast.semantic_domain_symbol,
                    LateBinding::CheckedDomainMembership,
                ),
            });
        }
        ExpressionNode::Member(member) => candidates.push(Candidate {
            argument_path: None,
            expression,
            source_span: member.member.source_span(),
            kind: Kind::MemberAccess,
            target: resolved_or_late(member.member_symbol, LateBinding::CheckedMember),
        }),
        ExpressionNode::Membership(membership) => {
            let members = expressions.name_path_members(membership.domain);
            let reference = path_span(members, expression_span);
            let needs_carrier = !membership.domain_symbol.is_valid()
                && !membership.case_type_symbol.is_valid()
                && matches!(
                    crate::resolution::names::membership_selection(
                        &program.symbols,
                        &members.joined_path(),
                        reference,
                    )
                    .map_err(|message| {
                        Diagnostic::error(message)
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::AmbiguousMembership,
                            )
                            .with_source_span(reference)
                    })?,
                    Some(crate::resolution::names::MembershipSelection::DomainNeedsCarrier),
                );
            if membership.domain_symbol.is_valid() || needs_carrier {
                candidates.push(Candidate {
                    argument_path: None,
                    expression,
                    source_span: reference,
                    kind: Kind::DomainMembership,
                    target: resolved_or_late(
                        membership.domain_symbol,
                        LateBinding::CheckedDomainMembership,
                    ),
                });
            } else {
                if membership.case_type_symbol.is_valid() {
                    candidates.push(Candidate {
                        argument_path: None,
                        expression,
                        source_span: path_span(
                            &members[..members.len().saturating_sub(1)],
                            expression_span,
                        ),
                        kind: Kind::CaseReference,
                        target: CandidateTarget::Resolved(membership.case_type_symbol),
                    });
                }
                candidates.push(Candidate {
                    argument_path: None,
                    expression,
                    source_span: members
                        .last()
                        .map_or(expression_span, |member| member.source_span()),
                    kind: Kind::CaseMembership,
                    target: resolved_or_late(
                        membership.case_symbol,
                        LateBinding::CheckedCaseMembership,
                    ),
                });
            }
        }
        ExpressionNode::Name(path) if path.static_application.is_valid() => {
            let selected = expressions
                .static_member(path.static_application)
                .ok_or_else(|| {
                    Diagnostic::error("declaration selection lost its owning static application")
                        .with_source_span(expression_span)
                })?;
            collect_static_argument_candidates(
                program,
                expression,
                std::slice::from_ref(selected),
                &[],
                false,
                &mut candidates,
            );
        }
        ExpressionNode::Name(path) => {
            let members = expressions.name_path_members(path.members);
            if !path.head_symbol.is_valid() && members.len() > 1 {
                let name = members.joined_path();
                let reference = path_span(members, expression_span);
                let _ = qualified_payload_free_case_type(&program.symbols, &name, reference)
                    .map_err(|message| Diagnostic::error(message).with_source_span(reference))?;
            }
            let symbols = expressions.name_path_member_symbols(path.member_symbols);
            for (offset, member) in members.iter().enumerate() {
                let symbol = symbols
                    .get(offset)
                    .copied()
                    .unwrap_or_else(SymbolHandle::invalid);
                if (offset == 0 && !symbol.is_valid())
                    || (symbol.is_valid() && !is_selectable_declaration_symbol(program, symbol))
                {
                    continue;
                }
                // A type-scoped constant is selected by the whole authored path.
                // Its final segment keeps that same selection after substitution.
                let symbol = if !symbol.is_valid() && offset + 1 == members.len() {
                    crate::resolution::constants::selected_expression_constant(program, expression)
                        .map_or(symbol, |(_, constant)| constant)
                } else {
                    symbol
                };
                candidates.push(Candidate {
                    argument_path: None,
                    expression,
                    source_span: member.source_span(),
                    kind: Kind::StaticPathSegment,
                    target: resolved_or_late(symbol, LateBinding::CheckedStaticPathSegment),
                });
            }
        }
        ExpressionNode::StructLiteral(literal) => {
            if !literal.type_symbol.is_valid() {
                let _ = crate::resolution::names::constructor_type(
                    &program.symbols,
                    literal.type_name.as_str(),
                    literal.type_name.source_span(),
                )
                .map_err(|message| {
                    Diagnostic::error(message).with_source_span(literal.type_name.source_span())
                })?;
            }
            candidates.push(Candidate {
                argument_path: None,
                expression,
                source_span: literal.type_name.source_span(),
                kind: Kind::StructLiteralType,
                target: resolved_or_late(
                    literal.type_symbol,
                    LateBinding::CheckedStructLiteralType,
                ),
            });
            if let Some(case_name) = &literal.case_name {
                candidates.push(Candidate {
                    argument_path: None,
                    expression,
                    source_span: case_name.source_span(),
                    kind: Kind::StructLiteralCase,
                    target: resolved_or_late(
                        literal.case_symbol.unwrap_or_else(SymbolHandle::invalid),
                        LateBinding::CheckedStructLiteralCase,
                    ),
                });
            }
            candidates.extend(
                expressions
                    .struct_fields(literal.fields)
                    .iter()
                    .map(|field| Candidate {
                        argument_path: None,
                        expression,
                        source_span: field.name.source_span(),
                        kind: Kind::StructLiteralField,
                        target: resolved_or_late(
                            field.field_symbol,
                            LateBinding::CheckedStructLiteralField,
                        ),
                    }),
            );
        }
        _ => {}
    }

    candidates
        .retain(|candidate| candidate.source_span.span.start < candidate.source_span.span.end);
    Ok(candidates)
}

fn is_selectable_declaration_symbol(program: &SymbolResolvedTrees, symbol: SymbolHandle) -> bool {
    !matches!(
        program.symbols.get(symbol).kind,
        symbols::SymbolKind::Unknown
            | symbols::SymbolKind::Root
            | symbols::SymbolKind::Local
            | symbols::SymbolKind::Parameter
            | symbols::SymbolKind::TypeParameter
            | symbols::SymbolKind::ConformanceParameter
            | symbols::SymbolKind::MachineParameter
            | symbols::SymbolKind::PropositionParameter
            | symbols::SymbolKind::PropositionMachineParameter
    )
}

fn collect_static_argument_candidates(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
    arguments: &[crate::source_resolved::expression::StaticMachineArgument],
    parent_path: &[StaticArgumentStep],
    defer_call_arguments: bool,
    candidates: &mut Vec<Candidate>,
) {
    for (position, argument) in arguments.iter().enumerate() {
        let mut path = parent_path.to_vec();
        path.push(StaticArgumentStep::Argument(position));
        if has_authored_static_declaration(program, argument) {
            candidates.push(Candidate {
                argument_path: Some(path.clone()),
                expression,
                source_span: path_span(
                    &argument.path,
                    program.tables.bodies.expressions.source_span(expression),
                ),
                kind: static_argument_kind(program, argument.symbol),
                target: if defer_call_arguments {
                    CandidateTarget::LateBound(LateBinding::CheckedStaticArgument)
                } else {
                    resolved_or_late(argument.symbol, LateBinding::CheckedStaticArgument)
                },
            });
        }
        if let Some(application) = &argument.application {
            collect_static_argument_candidates(
                program,
                expression,
                &application.arguments,
                &path,
                defer_call_arguments,
                candidates,
            );
            if application.member.is_valid()
                && let Some(member) = body_expressions(program).static_member(application.member)
            {
                let mut member_path = path.clone();
                member_path.push(StaticArgumentStep::Member);
                // A member is one operand, rather than another argument list.
                let mut nested = Vec::new();
                collect_static_argument_candidates(
                    program,
                    expression,
                    std::slice::from_ref(member),
                    &member_path,
                    defer_call_arguments,
                    &mut nested,
                );
                for candidate in &mut nested {
                    if let Some(address) = &mut candidate.argument_path {
                        address.remove(member_path.len());
                    }
                }
                candidates.extend(nested);
            }
        }
    }
}

fn has_authored_static_declaration(
    program: &SymbolResolvedTrees,
    argument: &crate::source_resolved::expression::StaticMachineArgument,
) -> bool {
    if !argument.symbol.is_valid()
        && argument.application.is_none()
        && argument.evidence_projection.is_none()
        && let [name] = argument.path.as_ref()
        && application_identity::const_value::boolean_literal_spelling(name.as_str()).is_some()
    {
        return false;
    }
    argument.path.iter().any(|member| member.is_source_backed())
        && (!argument.symbol.is_valid()
            || is_selectable_declaration_symbol(program, argument.symbol))
}

fn static_argument_kind(program: &SymbolResolvedTrees, symbol: SymbolHandle) -> Kind {
    if symbol.is_valid()
        && matches!(
            program.symbols.get(symbol).kind,
            symbols::SymbolKind::Conformance | symbols::SymbolKind::ConformanceParameter
        )
    {
        Kind::Conformance
    } else {
        Kind::StaticArgument
    }
}

fn resolved_or_late(symbol: SymbolHandle, late: LateBinding) -> CandidateTarget {
    if symbol.is_valid() {
        CandidateTarget::Resolved(symbol)
    } else {
        CandidateTarget::LateBound(late)
    }
}

fn path_span(members: &[DiagnosticName], fallback: SourceSpan) -> SourceSpan {
    let Some(first) = members.first() else {
        return fallback;
    };
    let Some(last) = members.last() else {
        return fallback;
    };
    if first.source_span().source_id == last.source_span().source_id {
        SourceSpan::new(
            first.source_span().source_id,
            source_text::Span::new(first.source_span().span.start, last.source_span().span.end),
        )
    } else {
        fallback
    }
}

fn record_diagnostic(error: AuthoredDeclarationSelectionRecordError) -> Diagnostic {
    Diagnostic::error(format!(
        "failed to retain authored declaration selection: {error:?}"
    ))
}

/*
    Mint the initializer's own constructor/field occurrences before substitution.
    A live use later carries these declaration-side occurrences alongside its
    separate constant selection, without inventing consumer-side constructor use.
*/
pub(crate) fn finalize_constant_expression_selections(
    program: &mut SymbolResolvedTrees,
    initializers: impl IntoIterator<Item = ExpressionHandle>,
) -> Result<(), Diagnostic> {
    let expressions = initializers
        .into_iter()
        .filter_map(|expression| {
            body_expressions(program)
                .authored_expression_exposure(expression)
                .map(|exposure| (expression, exposure))
        })
        .collect();
    finalize_expression_groups(program, expressions, ExpressionOrigin::Authored, 0)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ExpressionOrigin {
    Authored,
    AliasExpansion,
}

/// Expressions projected from an alias reuse its original selections. The
/// copied call has no public or private exposure of its own.
fn attach_projected_alias_calls(
    program: &mut SymbolResolvedTrees,
    projected: &[ExpressionHandle],
    first_signature_contract: usize,
) -> Result<(), Diagnostic> {
    let table = body_expressions(program);
    let mut expressions = Vec::new();
    for &expression in projected {
        let ExpressionNode::Call(call) = table.expression(expression) else {
            continue;
        };
        if call.target_symbol.is_valid()
            && let Some(source) = existing_occurrence(
                program,
                call.target.source_span(),
                Kind::Call,
                None,
                table.compiler_selection_partition(expression),
                CandidateTarget::Resolved(call.target_symbol),
            )?
            && source.target().as_resolved().is_some()
        {
            expressions.push((expression, source.exposure()));
        }
    }
    if expressions.is_empty() {
        return Ok(());
    }
    finalize_expression_groups(
        program,
        expressions,
        ExpressionOrigin::AliasExpansion,
        first_signature_contract,
    )
}

fn finalize_expression_groups(
    program: &mut SymbolResolvedTrees,
    authored_expressions: Vec<(ExpressionHandle, Exposure)>,
    origin: ExpressionOrigin,
    first_signature_contract: usize,
) -> Result<(), Diagnostic> {
    if authored_expressions.is_empty() {
        return Ok(());
    }
    let contract_clause_expressions =
        contract_clause_expression_handles(program, first_signature_contract);
    let mut operand_nodes = Vec::new();
    for &(expression, _) in &authored_expressions {
        if crate::resolution::names::type_predicates::is_type_predicate(program, expression)
            && let ExpressionNode::Binary(binary) =
                program.tables.bodies.expressions.expression(expression)
        {
            type_operand_nodes(program, binary.left, &mut operand_nodes);
            type_operand_nodes(program, binary.right, &mut operand_nodes);
        }
    }
    let type_operands = operand_nodes.into_iter().collect();
    let mut groups: Vec<CandidateGroup> = Vec::new();
    let mut group_index: HashMap<_, usize> = HashMap::default();
    for (expression, exposure) in authored_expressions {
        let compiler_partition = body_expressions(program).compiler_selection_partition(expression);
        for candidate in expression_candidates(
            program,
            expression,
            &type_operands,
            &contract_clause_expressions,
        )? {
            if origin == ExpressionOrigin::AliasExpansion {
                let source = body_expressions(program).source_span(expression);
                if !matches!(candidate.target, CandidateTarget::Resolved(_))
                    || source.source_id != candidate.source_span.source_id
                    || source.span.start > candidate.source_span.span.start
                    || source.span.end < candidate.source_span.span.end
                {
                    continue;
                }
            }
            let top_level_static_argument_position = match candidate.argument_path.as_deref() {
                Some([StaticArgumentStep::Argument(position)])
                    if matches!(
                        program.tables.bodies.expressions.expression(expression),
                        ExpressionNode::Call(_)
                    ) =>
                {
                    Some(*position)
                }
                _ => None,
            };
            let key = (
                candidate.source_span,
                exposure,
                candidate.kind,
                compiler_partition,
                (candidate.kind == Kind::Operator)
                    .then(|| {
                        OperatorQuestion::of(
                            body_expressions(program).expression(candidate.expression),
                        )
                    })
                    .flatten(),
            );
            if let Some(group) = group_index.get(&key).map(|&index| &mut groups[index]) {
                if group.top_level_static_argument_position != top_level_static_argument_position {
                    return Err(Diagnostic::error("compiler-derived copies of a static operand disagree on its authored call position")
                        .with_source_span(candidate.source_span));
                }
                group.target = reconcile_copy_targets(
                    program,
                    candidate.source_span,
                    candidate.kind,
                    group.target,
                    candidate.target,
                )?;
                if !group.expressions.contains(&candidate.expression) {
                    group.expressions.push(candidate.expression);
                }
                if let Some(path) = &candidate.argument_path
                    && !group
                        .arguments
                        .contains(&(candidate.expression, path.clone()))
                {
                    group.arguments.push((candidate.expression, path.clone()));
                }
            } else {
                group_index.insert(key, groups.len());
                groups.push(CandidateGroup {
                    source_span: candidate.source_span,
                    exposure,
                    kind: candidate.kind,
                    compiler_partition,
                    target: candidate.target,
                    expressions: vec![candidate.expression],
                    arguments: candidate
                        .argument_path
                        .map(|path| vec![(candidate.expression, path)])
                        .unwrap_or_default(),
                    top_level_static_argument_position,
                });
            }
        }
    }

    for group in groups {
        let retained = if origin == ExpressionOrigin::AliasExpansion || group.kind == Kind::Call {
            existing_occurrence(
                program,
                group.source_span,
                group.kind,
                Some(group.exposure),
                group.compiler_partition,
                group.target,
            )?
        } else {
            None
        };
        let occurrence = if let Some(row) = retained {
            if origin == ExpressionOrigin::AliasExpansion {
                if row.target().as_resolved().is_none() {
                    continue;
                }
                if row.top_level_static_argument_position()
                    != group.top_level_static_argument_position
                {
                    return Err(Diagnostic::error(
                        "an alias expansion changed the position of an authored static operand",
                    )
                    .with_source_span(group.source_span));
                }
            }
            row.occurrence_id()
        } else if origin == ExpressionOrigin::AliasExpansion {
            continue;
        } else {
            match group.target {
                CandidateTarget::Resolved(symbol) => program
                    .record_resolved_authored_declaration_selection_in_partition(
                        group.source_span,
                        group.exposure,
                        group.kind,
                        group.compiler_partition,
                        symbol,
                    ),
                CandidateTarget::LateBound(binding) => program
                    .record_late_bound_authored_declaration_selection_in_partition(
                        group.source_span,
                        group.exposure,
                        group.kind,
                        group.compiler_partition,
                        binding,
                    ),
            }
            .map_err(record_diagnostic)?
        };
        if let Some(position) = group.top_level_static_argument_position {
            program
                .retain_top_level_static_argument_position(occurrence, position)
                .map_err(|error| {
                    Diagnostic::error(format!(
                        "failed to retain static operand position: {error:?}"
                    ))
                    .with_source_span(group.source_span)
                })?;
        }
        let group_call_target = if group.kind == Kind::Call {
            program
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| Diagnostic::error("reconciled call group lost its occurrence"))?
                .target()
                .as_resolved()
                .map(|selected| selected.selected_symbol())
        } else {
            None
        };
        for (expression, path) in group.arguments {
            attach_expression_static_argument(program, expression, &path, occurrence)?;
        }
        for expression in group.expressions {
            program
                .tables
                .bodies
                .expressions
                .attach_authored_selection_occurrences(expression, [occurrence]);
            if group.kind == Kind::Call {
                if let (Some(selected), ExpressionNode::Call(call)) = (
                    group_call_target,
                    program.tables.bodies.expressions.expression_mut(expression),
                ) && !call.target_symbol.is_valid()
                {
                    call.target_symbol = selected;
                }
                let original = original_call_target(program, expression)?;
                if let (Some(original), ExpressionNode::Call(call)) = (
                    original,
                    program.tables.bodies.expressions.expression_mut(expression),
                ) {
                    call.authored_call_binding = Some(ResolvedAuthoredCallBinding {
                        selected: call.target_symbol,
                        original,
                    });
                }
            }
        }
    }

    Ok(())
}

fn attach_static_argument(
    table: &mut crate::source_resolved::expression::ExpressionTable,
    argument: &mut crate::source_resolved::expression::StaticMachineArgument,
    path: &[StaticArgumentStep],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    let Some((step, tail)) = path.split_first() else {
        argument.authored_selection = Some(occurrence);
        argument.authored_selection_target = argument.symbol.is_valid().then_some(argument.symbol);
        return Ok(());
    };
    let application = argument
        .application
        .as_mut()
        .ok_or_else(|| Diagnostic::error("static input address lost its application"))?;
    match step {
        StaticArgumentStep::Argument(position) => {
            let child = application
                .arguments
                .get_mut(*position)
                .ok_or_else(|| Diagnostic::error("static input address lost its argument"))?;
            attach_static_argument(table, child, tail, occurrence)
        }
        StaticArgumentStep::Member => {
            let mut child = table
                .static_member(application.member)
                .ok_or_else(|| Diagnostic::error("static input address lost its member"))?
                .clone();
            attach_static_argument(table, &mut child, tail, occurrence)?;
            *table.static_member_mut(application.member).ok_or_else(|| {
                Diagnostic::error("static input member changed during attachment")
            })? = child;
            Ok(())
        }
    }
}

fn attach_expression_static_argument(
    program: &mut SymbolResolvedTrees,
    expression: ExpressionHandle,
    path: &[StaticArgumentStep],
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
) -> Result<(), Diagnostic> {
    let Some((StaticArgumentStep::Argument(position), tail)) = path.split_first() else {
        return Err(Diagnostic::error(
            "static input has no original argument address",
        ));
    };
    let table = &mut program.tables.bodies.expressions;
    match table.expression(expression).clone() {
        ExpressionNode::Call(mut call) => {
            let argument = call
                .machine_arguments
                .get_mut(*position)
                .ok_or_else(|| Diagnostic::error("static call lost its addressed argument"))?;
            attach_static_argument(table, argument, tail, occurrence)?;
            *table.expression_mut(expression) = ExpressionNode::Call(call);
        }
        ExpressionNode::Name(name) if *position == 0 => {
            let mut argument = table
                .static_member(name.static_application)
                .ok_or_else(|| Diagnostic::error("static name lost its exact application"))?
                .clone();
            attach_static_argument(table, &mut argument, tail, occurrence)?;
            *table
                .static_member_mut(name.static_application)
                .ok_or_else(|| {
                    Diagnostic::error("static name application changed during attachment")
                })? = argument;
        }
        _ => {
            return Err(Diagnostic::error(
                "static input address has no call or applied name owner",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod copied_call_tests {
    use super::{CandidateTarget, Kind, reconcile_copy_targets};
    use crate::resolution::{ResolutionRequest, resolve};
    use crate::source_resolved::expression::ExpressionNode;
    use crate::source_symbols::SymbolTableBuilder;
    use std::sync::Arc;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn copied_calls_authenticate_evidence_methods_without_erasing_their_bindings() {
        let text = r#"
            trait Predicate {
                machine valid(value: u64) -> bool;
                machine other(value: u64) -> bool;
            }
            machine first<Model satisfies Predicate>(value: u64) -> bool {
                Model::valid(value)
            }
            machine second<Model satisfies Predicate>(value: u64) -> bool {
                Model::valid(value)
            }
            machine different<Model satisfies Predicate>(value: u64) -> bool {
                Model::other(value)
            }
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add("calls/evidence.omg".into(), text.into())
            .source_id;
        let tokens = crate::resolution::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let syntax =
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
                .unwrap();
        let mut program = resolve(ResolutionRequest {
            syntax,
            sources: Some(Arc::new(sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let calls = program
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .filter_map(|(_, expression)| {
                let ExpressionNode::Call(call) = expression else {
                    return None;
                };
                let target = program.symbols.get(call.target_symbol);
                (target.kind == SymbolKind::State
                    && program.symbols.get(target.parent).kind == SymbolKind::ConformanceParameter)
                    .then_some((
                        call.target_symbol,
                        call.target.source_span(),
                        call.authored_call_binding,
                    ))
            })
            .collect::<Vec<_>>();
        let valid = calls
            .iter()
            .filter(|(symbol, _, _)| program.symbols.name(*symbol) == "valid")
            .collect::<Vec<_>>();
        assert_eq!(valid.len(), 2);
        let left = valid[0].0;
        let right = valid[1].0;
        assert_ne!(left, right);
        assert_ne!(
            program.symbols.get(left).parent,
            program.symbols.get(right).parent
        );
        assert!(program.symbols.symbol_source_span(left).is_none());
        assert!(program.symbols.symbol_source_span(right).is_none());
        assert_eq!(
            reconcile_copy_targets(
                &program,
                valid[0].1,
                Kind::Call,
                CandidateTarget::Resolved(left),
                CandidateTarget::Resolved(right)
            )
            .unwrap(),
            CandidateTarget::Resolved(super::earlier_symbol(left, right))
        );
        for (selected, _, binding) in &calls {
            assert_eq!(
                binding
                    .expect("each authored call retains its binding")
                    .selected,
                *selected
            );
        }
        let other = calls
            .iter()
            .find(|(symbol, _, _)| program.symbols.name(*symbol) == "other")
            .unwrap()
            .0;
        assert!(
            reconcile_copy_targets(
                &program,
                valid[0].1,
                Kind::Call,
                CandidateTarget::Resolved(left),
                CandidateTarget::Resolved(other)
            )
            .is_err()
        );

        let malformed = program.symbols.append_children(
            program.symbols.get(left).parent,
            [(SymbolKind::State, SymbolNameRef::Static("valid"))],
        );
        let malformed = SymbolTableBuilder::child_handles(malformed).next().unwrap();
        assert_eq!(
            program.symbols.display_path(left, "::"),
            program.symbols.display_path(malformed, "::")
        );
        assert!(
            reconcile_copy_targets(
                &program,
                calls[0].1,
                Kind::Call,
                CandidateTarget::Resolved(left),
                CandidateTarget::Resolved(malformed)
            )
            .is_err()
        );
    }
    #[test]
    fn projected_evidence_metadata_survives_reactivation_without_restoring_lookup() {
        let text = r#"
            trait Parent<Value> { machine valid(value: Value) -> bool; }
            trait Model<Value>: Parent<Value> {}
            trait Base<Value> { machine check(value: Value) -> Value; }
            trait Refined<Value, Policy satisfies Model<Value>> = Base<Value> {
                machine Base::check
                ensures Policy::valid(result);
            }
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add("calls/activation.omg".into(), text.into())
            .source_id;
        let parse = || {
            let tokens = crate::resolution::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
                .unwrap()
        };
        let sources = Arc::new(sources);
        let mut projected = resolve(ResolutionRequest {
            syntax: parse(),
            sources: Some(Arc::clone(&sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let original = projected
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .find_map(|(_, expression)| {
                let ExpressionNode::Call(call) = expression else {
                    return None;
                };
                (projected.symbols.name(call.target_symbol) == "valid").then(|| {
                    call.authored_call_binding
                        .expect("original contract call binding")
                        .original
                })
            })
            .expect("the applied refinement carries its original call");
        let old_binder = projected.symbols.get(original).parent;
        let old_owner = projected.symbols.get(old_binder).parent;
        assert_eq!(projected.symbols.name(old_owner), "Refined");
        let bound = projected
            .traits
            .iter()
            .find(|declaration| declaration.symbol == old_owner)
            .unwrap()
            .conformance_bounds
            .iter()
            .find(|bound| bound.binder == old_binder)
            .unwrap();
        let arguments = bound.arguments;
        let argument_values = projected.child_type_references(arguments).to_vec();
        assert_eq!(argument_values.len(), 1);
        let signature = crate::resolution::names::requirement_namespaces::evidence_requirement(
            &projected, original,
        )
        .unwrap()
        .unwrap()
        .clone();
        let declared =
            super::super::call_identity::selected_declaration_source(&projected, original).unwrap();
        projected.roots.traits.retain(|_| false);
        let mut inactive = sources.as_ref().clone();
        inactive.retain_selected_sources(|_| false);
        projected.symbols = projected
            .symbols
            .clone()
            .begin_source_activation(Arc::new(inactive), Vec::new())
            .unwrap()
            .finish()
            .begin_source_activation(Arc::clone(&sources), Vec::new())
            .unwrap()
            .finish();
        let mut projected = projected.clone();
        projected.rebuild_tables();
        assert!(projected.traits.is_empty());
        assert_eq!(projected.child_type_references(arguments), argument_values);
        assert!(!projected.symbols.symbol_source_is_selected(old_owner));
        let reference = source_text::SourceSpan::new(source, source_text::Span::new(0, 1));
        assert!(
            projected
                .symbols
                .find_top_level_by_name_and_kinds_from_source(
                    "Refined",
                    &[SymbolKind::Trait],
                    reference
                )
                .is_none()
        );
        assert_eq!(
            crate::resolution::names::requirement_namespaces::evidence_requirement(
                &projected, original
            )
            .unwrap(),
            Some(&signature)
        );
        assert_eq!(
            super::super::call_identity::selected_declaration_source(&projected, original).unwrap(),
            declared
        );
        assert!(!projected.symbols.symbol_source_is_selected(old_owner));
        assert!(
            projected
                .symbols
                .find_top_level_by_name_and_kinds_from_source(
                    "Refined",
                    &[SymbolKind::Trait],
                    reference
                )
                .is_none()
        );

        let resumed = crate::resolution::resolve_extension(crate::resolution::ExtensionRequest {
            base: Arc::new(projected),
            syntax: parse(),
            sources: Arc::clone(&sources),
            top_level_bindings: Vec::new(),
        })
        .unwrap();
        let mut resumed = resumed.trees().clone();
        assert_eq!(resumed.child_type_references(arguments), argument_values);
        let owners = resumed
            .traits
            .iter()
            .filter(|declaration| declaration.name.as_str() == "Refined")
            .map(|declaration| declaration.symbol)
            .collect::<Vec<_>>();
        assert_eq!(owners.len(), 1);
        assert_ne!(owners[0], old_owner);
        assert!(!resumed.symbols.symbol_source_is_selected(old_owner));
        assert!(resumed.symbols.symbol_source_is_selected(owners[0]));
        let active_calls = resumed
            .traits
            .iter()
            .find(|declaration| declaration.symbol == owners[0])
            .unwrap()
            .refinement_clauses
            .iter()
            .flat_map(|clause| resumed.signature_contracts(clause.signature.contracts))
            .flat_map(|contract| resumed.proof_facts(contract.facts))
            .filter_map(|fact| match fact {
                crate::source_resolved::domain::ProofFact::Expression(expression) => {
                    Some(*expression)
                }
                crate::source_resolved::domain::ProofFact::Membership(_) => None,
            })
            .collect::<Vec<_>>();
        assert_eq!(active_calls.len(), 1);
        let mut selected = Vec::new();
        let mut active_count = 0;
        let mut retained_original_count = 0;
        for (expression, node) in resumed.tables.bodies.expressions.iter_expressions() {
            let ExpressionNode::Call(call) = node else {
                continue;
            };
            if resumed.symbols.name(call.target_symbol) != "valid" {
                continue;
            }
            let binding = call.authored_call_binding.expect("contract call binding");
            assert_eq!(binding.original, original);
            assert_eq!(binding.selected, call.target_symbol);
            assert_eq!(
                super::super::call_identity::selected_declaration_source(
                    &resumed,
                    binding.original
                )
                .unwrap(),
                declared
            );
            assert_eq!(
                super::super::call_identity::selected_declaration_source(
                    &resumed,
                    binding.selected
                )
                .unwrap(),
                declared
            );
            if active_calls.contains(&expression) {
                active_count += 1;
                assert_ne!(binding.selected, binding.original);
                let binder = resumed.symbols.get(binding.selected).parent;
                assert_ne!(binder, old_binder);
                assert_eq!(resumed.symbols.get(binder).parent, owners[0]);
                selected.push(binding.selected);
            } else if binding.selected == binding.original {
                retained_original_count += 1;
            }
        }
        assert_eq!(active_count, 1);
        assert!(retained_original_count > 0);
        assert_eq!(
            super::super::call_identity::selected_declaration_source(&resumed, original).unwrap(),
            declared
        );
        let malformed = resumed.symbols.append_children(
            old_binder,
            [(SymbolKind::State, SymbolNameRef::Static("valid"))],
        );
        let malformed = SymbolTableBuilder::child_handles(malformed).next().unwrap();
        assert!(
            super::super::call_identity::selected_declaration_source(&resumed, malformed).is_err()
        );
        assert!(
            super::super::call_identity::selected_declaration_source(&resumed, original).is_err()
        );
        assert_eq!(
            super::super::call_identity::selected_declaration_source(&resumed, selected[0])
                .unwrap(),
            declared
        );
        assert!(!resumed.symbols.symbol_source_is_selected(old_owner));
    }
    #[test]
    fn copied_static_callable_entries_keep_their_selected_applications() {
        let text = r#"
            machine identity<Value>(value: Value) -> Value { value }
            machine invoke<Value, machine Function>(value: Value) -> Value
            requires machine Function(value: Value) -> Value;
            { Function(value) }
            machine relay<Value>(value: Value) -> Value {
                invoke::<Value, identity<Value>>(value)
            }
        "#;
        let mut sources = crate::source_inputs::SourceMap::default();
        let source = sources
            .add("calls/static.omg".into(), text.into())
            .source_id;
        let parse = || {
            let tokens = crate::resolution::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            crate::resolution::frontend_fixture::parse_syntax_trees_with_id(source, &tokens)
                .unwrap()
        };
        let sources = Arc::new(sources);
        let mut projected = resolve(ResolutionRequest {
            syntax: parse(),
            sources: Some(Arc::clone(&sources)),
            top_level_bindings: Vec::new(),
            retained_base: None,
        })
        .unwrap();
        let machine = projected
            .machines
            .iter()
            .find(|m| m.name.as_str() == "identity")
            .unwrap();
        let original_owner = machine.symbol;
        let original = projected
            .machine_state(projected.machine_state_handles(machine.states)[0])
            .symbol;
        assert!(projected.symbols.symbol_source_span(original).is_none());
        let declared =
            super::super::call_identity::selected_declaration_source(&projected, original).unwrap();
        let occurrence = projected
            .authored_declaration_selections()
            .iter()
            .find(|selection| {
                selection.kind() == Kind::StaticArgument
                    && selection
                        .target()
                        .as_resolved()
                        .is_some_and(|target| target.selected_symbol() == original)
            })
            .expect("the generic callable is selected as a static argument")
            .source_span();
        projected.roots.machines.retain(|_| false);
        let mut inactive = sources.as_ref().clone();
        inactive.retain_selected_sources(|_| false);
        projected.symbols = projected
            .symbols
            .clone()
            .begin_source_activation(Arc::new(inactive), Vec::new())
            .unwrap()
            .finish()
            .begin_source_activation(Arc::clone(&sources), Vec::new())
            .unwrap()
            .finish();
        projected.rebuild_tables();
        assert!(!projected.symbols.symbol_source_is_selected(original_owner));
        let resumed = crate::resolution::resolve_extension(crate::resolution::ExtensionRequest {
            base: Arc::new(projected),
            syntax: parse(),
            sources: Arc::clone(&sources),
            top_level_bindings: Vec::new(),
        })
        .unwrap();
        let mut resumed = resumed.trees().clone();
        let machine = resumed
            .machines
            .iter()
            .find(|m| m.name.as_str() == "identity")
            .unwrap();
        let current_owner = machine.symbol;
        let current = resumed
            .machine_state(resumed.machine_state_handles(machine.states)[0])
            .symbol;
        assert_ne!(current_owner, original_owner);
        assert_ne!(current, original);
        assert!(!resumed.symbols.symbol_source_is_selected(original_owner));
        assert!(resumed.symbols.symbol_source_is_selected(current_owner));
        assert_eq!(
            reconcile_copy_targets(
                &resumed,
                occurrence,
                Kind::StaticArgument,
                CandidateTarget::Resolved(original),
                CandidateTarget::Resolved(current)
            )
            .unwrap(),
            CandidateTarget::Resolved(original)
        );
        assert!(
            resumed
                .authored_declaration_selections()
                .iter()
                .any(|selection| {
                    selection.kind() == Kind::StaticArgument
                        && selection.source_span() == occurrence
                        && selection
                            .target()
                            .as_resolved()
                            .is_some_and(|target| target.selected_symbol() == original)
                })
        );
        let relay = resumed
            .machines
            .iter()
            .find(|machine| machine.name.as_str() == "relay")
            .unwrap();
        let relay_value = resumed
            .machine_type_parameters(relay)
            .iter()
            .find(|parameter| parameter.name.as_str() == "Value")
            .unwrap()
            .symbol;
        let current_arguments = resumed
            .tables
            .bodies
            .expressions
            .iter_expressions()
            .filter_map(|(_, expression)| {
                let ExpressionNode::Call(call) = expression else {
                    return None;
                };
                call.machine_arguments
                    .iter()
                    .find(|argument| argument.symbol == current)
            })
            .collect::<Vec<_>>();
        assert!(!current_arguments.is_empty());
        for argument in current_arguments {
            let application = argument
                .application
                .as_ref()
                .expect("selected generic application");
            assert_eq!(application.arguments.len(), 1);
            assert_eq!(application.arguments[0].symbol, relay_value);
            assert_eq!(
                resumed.symbols.get(application.arguments[0].symbol).parent,
                relay.symbol
            );
            assert_eq!(argument.symbol, current);
            let input = argument
                .authored_selection
                .expect("copied argument retains its exact ledger attachment");
            let selection = resumed
                .authored_declaration_selections()
                .get(input)
                .expect("rejoined argument occurrence remains current");
            assert_eq!(selection.kind(), Kind::StaticArgument);
            assert_eq!(selection.top_level_static_argument_position(), Some(1));
            assert_eq!(argument.authored_selection_target, Some(current));
        }
        assert_eq!(
            super::super::call_identity::selected_declaration_source(&resumed, current).unwrap(),
            declared
        );
        let other_machine = resumed
            .machines
            .iter()
            .find(|m| m.name.as_str() == "relay")
            .unwrap();
        let other = resumed
            .machine_state(resumed.machine_state_handles(other_machine.states)[0])
            .symbol;
        assert!(
            reconcile_copy_targets(
                &resumed,
                occurrence,
                Kind::StaticArgument,
                CandidateTarget::Resolved(original),
                CandidateTarget::Resolved(other)
            )
            .is_err()
        );
        let extra = resumed.symbols.append_children(
            current_owner,
            [(SymbolKind::State, SymbolNameRef::Static("not_entry"))],
        );
        let extra = SymbolTableBuilder::child_handles(extra).next().unwrap();
        assert!(
            reconcile_copy_targets(
                &resumed,
                occurrence,
                Kind::StaticArgument,
                CandidateTarget::Resolved(current),
                CandidateTarget::Resolved(extra)
            )
            .is_err()
        );
    }
}
