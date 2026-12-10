//! Extract authored declaration-selection candidates from expressions,
//! contract clauses, and static machine arguments.

use super::{Candidate, CandidateTarget, StaticArgumentStep};
use crate::declaration_selection::{
    AuthoredDeclarationSelectionKind as Kind,
    AuthoredDeclarationSelectionLateBinding as LateBinding, BuildOperation,
};
use crate::names::qualified_payload_free_case_type;
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::expression::{ExpressionHandle, ExpressionNode};
use crate::source_resolved::name::DiagnosticName;
use crate::source_selections::AuthoredDeclarationSelectionRecordError;
use crate::source_symbols::{JoinedPath, SymbolLookup};
use crate::tables::{body_expressions, resolved_declarations};
use diagnostics::Diagnostic;
use source_text::SourceSpan;
use symbols::SymbolHandle;

pub(super) struct SortedExpressionHandles {
    keys: Vec<(u32, u32)>,
}

impl SortedExpressionHandles {
    pub(super) fn from_handles(handles: impl IntoIterator<Item = ExpressionHandle>) -> Self {
        let keys = handles
            .into_iter()
            .filter(|handle| handle.is_valid())
            .map(|handle| (handle.arena_index(), handle.generation()))
            .collect::<Vec<_>>();
        Self::from_keys(keys)
    }

    fn from_keys(mut keys: Vec<(u32, u32)>) -> Self {
        if keys.len() > 1 && !keys.windows(2).all(|pair| pair[0] < pair[1]) {
            keys.sort_unstable();
            keys.dedup();
        }
        Self { keys }
    }

    pub(super) fn contains(&self, handle: ExpressionHandle) -> bool {
        !self.keys.is_empty()
            && self
                .keys
                .binary_search(&(handle.arena_index(), handle.generation()))
                .is_ok()
    }
}

pub(super) fn contract_clause_expression_handles(
    program: &SymbolResolvedTrees,
    first_signature_contract: usize,
) -> SortedExpressionHandles {
    let mut keys = Vec::new();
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
            collect_expression_subtree(program, root, &mut keys);
        }
    }
    SortedExpressionHandles::from_keys(keys)
}

fn collect_expression_subtree(
    program: &SymbolResolvedTrees,
    root: ExpressionHandle,
    keys: &mut Vec<(u32, u32)>,
) {
    if !root.is_valid() {
        return;
    }
    keys.push((root.arena_index(), root.generation()));
    let expressions = &program.tables.bodies.expressions;
    match expressions.expression(root) {
        ExpressionNode::Call(call) => {
            if call.receiver.is_valid() {
                collect_expression_subtree(program, call.receiver, keys);
            }
            for argument in expressions.expression_handles(call.arguments) {
                collect_expression_subtree(program, *argument, keys);
            }
        }
        ExpressionNode::Binary(binary) => {
            collect_expression_subtree(program, binary.left, keys);
            collect_expression_subtree(program, binary.right, keys);
        }
        ExpressionNode::Unary(unary) => collect_expression_subtree(program, unary.operand, keys),
        ExpressionNode::Cast(cast) => collect_expression_subtree(program, cast.value, keys),
        ExpressionNode::Member(member) => {
            collect_expression_subtree(program, member.receiver, keys)
        }
        ExpressionNode::Borrow(borrow) => collect_expression_subtree(program, borrow.target, keys),
        ExpressionNode::Indexed(indexed) => {
            collect_expression_subtree(program, indexed.collection, keys);
            collect_expression_subtree(program, indexed.index, keys);
        }
        ExpressionNode::Membership(membership) => {
            collect_expression_subtree(program, membership.value, keys)
        }
        ExpressionNode::Atomic(atomic) => {
            collect_expression_subtree(program, atomic.value, keys);
            collect_expression_subtree(program, atomic.result, keys);
        }
        ExpressionNode::Range(range) => {
            collect_expression_subtree(program, range.start, keys);
            collect_expression_subtree(program, range.end, keys);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for element in expressions.expression_handles(*elements) {
                collect_expression_subtree(program, *element, keys);
            }
        }
        ExpressionNode::StructLiteral(literal) => {
            for field in expressions.struct_fields(literal.fields) {
                collect_expression_subtree(program, field.value, keys);
            }
        }
        // Contract clauses hold no block; typing refuses one there.
        ExpressionNode::Block(block) => collect_expression_subtree(program, block.tail, keys),
        ExpressionNode::Match(dispatch) => {
            for subject in expressions.match_subject_values(*dispatch) {
                collect_expression_subtree(program, subject, keys);
            }
            for arm in expressions.match_arms(dispatch.arms) {
                collect_expression_subtree(program, arm.value, keys);
                for pattern in expressions.match_row_dependencies(arm) {
                    collect_expression_subtree(program, pattern, keys);
                }
            }
        }
        ExpressionNode::SavedSubject(saved) => {
            collect_expression_subtree(
                program,
                expressions.match_subject(saved.capture).subject,
                keys,
            );
            collect_expression_subtree(program, saved.pattern_head, keys);
        }
        ExpressionNode::RequirementBinding(binding) => {
            collect_expression_subtree(program, binding.machine, keys);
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

pub(super) fn expression_candidates(
    program: &SymbolResolvedTrees,
    expression: ExpressionHandle,
    type_predicates: &SortedExpressionHandles,
    type_operands: &SortedExpressionHandles,
    contract_clause_expressions: &SortedExpressionHandles,
    candidates: &mut Vec<Candidate>,
) -> Result<(), Diagnostic> {
    let expressions = &program.tables.bodies.expressions;
    let expression_span = expressions.source_span(expression);

    match expressions.expression(expression) {
        ExpressionNode::Binary(_) if type_predicates.contains(expression) => {}
        ExpressionNode::Indexed(_) if type_operands.contains(expression) => {}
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
                && contract_clause_expressions.contains(expression)
                && matches!(
                    program
                        .symbols
                        .lookup_top_level_by_name_and_kinds_from_source_matching(
                            call.target.as_str(),
                            super::super::ANY_DECLARATION_LOOKUP_KINDS,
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
                candidates,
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
                    crate::names::membership_selection(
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
                    Some(crate::names::MembershipSelection::DomainNeedsCarrier),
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
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::ResolutionStateDefect,
                        )
                })?;
            collect_static_argument_candidates(
                program,
                expression,
                std::slice::from_ref(selected),
                &[],
                false,
                candidates,
            );
        }
        ExpressionNode::Name(path) => {
            let members = expressions.name_path_members(path.members);
            if !path.head_symbol.is_valid() && members.len() > 1 {
                let name = members.joined_path();
                let reference = path_span(members, expression_span);
                let _ = qualified_payload_free_case_type(&program.symbols, &name, reference)
                    .map_err(|message| {
                        Diagnostic::error(message)
                            .with_source_span(reference)
                            .with_refusal_kind(
                                diagnostics::ResolutionRefusalKind::InvalidConstructorApplication,
                            )
                    })?;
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
                    crate::constants::selected_expression_constant(program, expression)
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
                let _ = crate::names::constructor_type(
                    &program.symbols,
                    literal.type_name.as_str(),
                    literal.type_name.source_span(),
                )
                .map_err(|message| {
                    Diagnostic::error(message)
                        .with_source_span(literal.type_name.source_span())
                        .with_refusal_kind(
                            diagnostics::ResolutionRefusalKind::InvalidConstructorApplication,
                        )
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
    Ok(())
}

pub(super) fn is_selectable_declaration_symbol(
    program: &SymbolResolvedTrees,
    symbol: SymbolHandle,
) -> bool {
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

pub(super) fn collect_static_argument_candidates(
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
        } else if let Some((source_span, symbol)) =
            requirement_binding_static_argument_candidate(program, argument)
        {
            candidates.push(Candidate {
                argument_path: Some(path.clone()),
                expression,
                source_span,
                kind: Kind::StaticArgument,
                target: if defer_call_arguments {
                    CandidateTarget::LateBound(LateBinding::CheckedStaticArgument)
                } else {
                    resolved_or_late(symbol, LateBinding::CheckedStaticArgument)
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

pub(super) fn requirement_binding_static_argument_candidate(
    program: &SymbolResolvedTrees,
    argument: &crate::source_resolved::expression::StaticMachineArgument,
) -> Option<(SourceSpan, SymbolHandle)> {
    if !argument.type_reference.is_valid() {
        return None;
    }
    let crate::source_resolved::types::TypeReference::ConstExpression(const_expr) =
        program.child_type_reference(argument.type_reference)
    else {
        return None;
    };
    let expressions = body_expressions(program);
    if !expressions.expression_is_valid(const_expr.expression) {
        return None;
    }
    let ExpressionNode::RequirementBinding(binding) = expressions.expression(const_expr.expression)
    else {
        return None;
    };
    if !expressions.expression_is_valid(binding.machine) {
        return None;
    }
    let ExpressionNode::Name(machine_path) = expressions.expression(binding.machine) else {
        return None;
    };
    if machine_path.symbol.is_valid()
        && !is_selectable_declaration_symbol(program, machine_path.symbol)
    {
        return None;
    }
    Some((
        expressions.source_span(const_expr.expression),
        machine_path.symbol,
    ))
}

pub(super) fn has_authored_static_declaration(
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

pub(super) fn static_argument_kind(program: &SymbolResolvedTrees, symbol: SymbolHandle) -> Kind {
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

pub(super) fn resolved_or_late(symbol: SymbolHandle, late: LateBinding) -> CandidateTarget {
    if symbol.is_valid() {
        CandidateTarget::Resolved(symbol)
    } else {
        CandidateTarget::LateBound(late)
    }
}

pub(super) fn path_span(members: &[DiagnosticName], fallback: SourceSpan) -> SourceSpan {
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

pub(super) fn record_diagnostic(error: AuthoredDeclarationSelectionRecordError) -> Diagnostic {
    Diagnostic::error(format!(
        "internal compiler error: failed to record declaration selection: {error:?}"
    ))
    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
}
