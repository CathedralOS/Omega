/*
    The authored-selection ledger: one exact declaration occurrence per
    source question. A pattern's implicit equality can share its head's
    position with a different operator written in that head.

    Compiler rewrites may copy an authored expression before selection; every
    retained copy of the same operator binds to its original occurrence.
    Expression, conformance-reference, and constant-initializer selections
    finalize here once their declarations have symbols.
*/

mod candidates;
#[cfg(test)]
mod copied_call_tests;
mod groups;
mod statements;

use candidates::{path_span, record_diagnostic, resolved_or_late};
pub(crate) use groups::finalize_constant_expression_selections;
use groups::{ExpressionOrigin, attach_projected_alias_expressions, finalize_expression_groups};
pub(crate) use statements::finalize_conformance_reference_selections;
pub(in crate::selections) use statements::finalize_normalized_static_operands;
use statements::{
    conformance_bound_candidates, finalize_authored_statement_call_selections,
    finalize_statement_static_argument_selections, record_unattached_candidate,
};

use crate::declaration_selection::{
    AuthoredDeclarationSelectionKind as Kind,
    AuthoredDeclarationSelectionLateBinding as LateBinding,
};
use crate::lowering::lowerer::{PendingAuthoredExpression, PendingAuthoredProofMembership};
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::{
    SymbolResolvedTrees,
    expression::{ExpressionHandle, ExpressionNode},
};
use crate::source_symbols::JoinedPath;
use crate::tables::{body_expressions, resolved_declarations};
use diagnostics::Diagnostic;
use source_text::SourceSpan;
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
            .with_source_span(source_span)
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect))
        }
        _ => Err(Diagnostic::error(format!(
            "compiler-derived copies of one authored {kind:?} selection resolved inconsistently"
        ))
        .with_source_span(source_span)
        .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)),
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
            return Err(
                Diagnostic::error("original call correspondence lost its occurrence")
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect),
            );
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
            .with_source_span(selection.source_span())
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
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
    projected_alias_expressions: &[ExpressionHandle],
    first_roots: crate::lowering::lowerer::RootWatermarks,
    first_signature_contract: usize,
    seeded_completed_machines: Option<&crate::resolver::SelectedMachines>,
) -> Result<(), Diagnostic> {
    for pending_expression in pending {
        if body_expressions(program).authored_expression_exposure(pending_expression.expression)
            != Some(pending_expression.exposure)
        {
            return Err(Diagnostic::error(
                "pending authored expression lost its declared exposure before selection finalization",
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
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
            )
            .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect));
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
    attach_projected_alias_expressions(
        program,
        projected_alias_expressions,
        first_signature_contract,
    )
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
        let selected = crate::names::membership_selection(&program.symbols, &name, source_span)
            .map_err(|message| {
                Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::AmbiguousMembership)
                    .with_source_span(source_span)
            })?;
        let Some(crate::names::MembershipSelection::Case {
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
