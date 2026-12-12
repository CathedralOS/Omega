use super::lower_expression_handle_from_table_with_symbol_substitution;
use crate::expressions::exhaustiveness::data_definition_index;
use crate::lowerer::name::lower_name;
use crate::source_resolved as resolved;
use crate::source_state as typed;
use crate::tables::{expression_table, expression_table_mut};
use crate::types::type_reference::domain_aliases::expand_domain_reference;
use arena::HandleSpan;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;

pub(crate) fn lower_case_membership_expression(
    program: &resolved::SymbolResolvedTrees,
    source: &resolved::expression::ExpressionTable,
    target: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    domain: HandleSpan<resolved::name::DiagnosticName>,
    type_symbol: SymbolHandle,
    case_symbol: SymbolHandle,
) -> Option<typed::expression::ExpressionHandle> {
    // `x in S::C` is domain membership, never `Equatable` equality
    // (conformances.md: "Domain membership uses its own tag/domain
    // rules"), in a pattern and in value position alike. Writing it
    // as `Equal` would let equality preparation demand a conformance
    // for a payload-bearing sum, and would make `x == S::C` look
    // like a case test to Terminal Psi reading.
    case_membership_test(
        program,
        target,
        value,
        source.name_path_members(domain),
        type_symbol,
        case_symbol,
        typed::expression::BinaryOperator::CaseMembership,
    )
}

fn replayed_case_membership_test(
    program: &resolved::SymbolResolvedTrees,
    target: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    domain_members: &[resolved::name::DiagnosticName],
    type_symbol: SymbolHandle,
    case_symbol: SymbolHandle,
) -> Option<typed::expression::ExpressionHandle> {
    case_membership_test(
        program,
        target,
        value,
        domain_members,
        type_symbol,
        case_symbol,
        typed::expression::BinaryOperator::CaseMembership,
    )
}

fn case_membership_test(
    program: &resolved::SymbolResolvedTrees,
    target: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    domain_members: &[resolved::name::DiagnosticName],
    type_symbol: SymbolHandle,
    case_symbol: SymbolHandle,
    operator: typed::expression::BinaryOperator,
) -> Option<typed::expression::ExpressionHandle> {
    let [.., type_name, case_name] = domain_members else {
        return None;
    };
    if !type_symbol.is_valid()
        || !case_symbol.is_valid()
        || program.symbols.get(type_symbol).kind != symbols::SymbolKind::Data
    {
        return None;
    }

    let data_definition = program.data_definition_by_symbol(type_symbol)?;
    let exact_case_belongs_to_type = program
        .data_members(data_definition.members)
        .iter()
        .any(|member| {
            matches!(member, resolved::data::DataMember::Variant(variant) if variant.symbol == case_symbol)
        });
    if !exact_case_belongs_to_type {
        return None;
    }

    let mut members = HandleSpan::empty();
    for member in [type_name, case_name] {
        expression_table_mut(target).push_name_path_member(&mut members, lower_name(member));
    }
    let mut member_symbols = HandleSpan::empty();
    expression_table_mut(target).push_name_path_member_symbol(&mut member_symbols, type_symbol);
    expression_table_mut(target).push_name_path_member_symbol(&mut member_symbols, case_symbol);
    let case_reference = expression_table_mut(target).insert(
        typed::expression::ExpressionNode::Name(typed::expression::TableNamePath::new(
            members,
            member_symbols,
            type_symbol,
            case_symbol,
        )),
    );

    Some(
        expression_table_mut(target).insert(typed::expression::ExpressionNode::Binary(
            typed::expression::TableBinaryExpression {
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left: value,
                operator,
                right: case_reference,
            },
        )),
    )
}

fn domain_definition(
    program: &resolved::SymbolResolvedTrees,
    domain_symbol: SymbolHandle,
) -> Result<&resolved::domain::DomainDefinition, Diagnostic> {
    program
        .domain_definition_by_symbol(domain_symbol)
        .ok_or_else(|| {
            Diagnostic::error(format!(
                "cannot lower executable membership for unknown domain symbol {}",
                domain_symbol.arena_index()
            ))
            .with_refusal_kind(diagnostics::TypingRefusalKind::DomainCarrierIncompatible)
        })
}

fn is_pending_data_subject_name(
    program: &resolved::SymbolResolvedTrees,
    symbol: SymbolHandle,
) -> bool {
    if !symbol.is_valid() {
        return false;
    }
    let parent = program.symbols.get(symbol).parent;
    if !parent.is_valid() || program.symbols.get(parent).kind != symbols::SymbolKind::Data {
        return false;
    }
    program
        .data_definition_by_symbol(parent)
        .is_some_and(|definition| {
            definition.predicate_subject_symbol == symbol && !definition.requires_facts.is_empty()
        })
}

fn is_pending_data_subject(
    program: &resolved::SymbolResolvedTrees,
    target: &typed::TypedTrees,
    mut value: typed::expression::ExpressionHandle,
) -> bool {
    if !value.is_valid() {
        return false;
    }
    match target.expression_table.expression(value) {
        typed::expression::ExpressionNode::Name(path) => {
            return is_pending_data_subject_name(program, path.symbol);
        }
        typed::expression::ExpressionNode::SavedSubject(_)
        | typed::expression::ExpressionNode::Borrow(_)
        | typed::expression::ExpressionNode::Cast(_) => {}
        _ => return false,
    }
    let mut visited_inline = [value; 8];
    let mut visited_inline_len = 0usize;
    let mut visited_overflow = Vec::new();
    while value.is_valid()
        && !visited_inline[..visited_inline_len].contains(&value)
        && !visited_overflow.contains(&value)
    {
        if visited_inline_len < visited_inline.len() {
            visited_inline[visited_inline_len] = value;
            visited_inline_len += 1;
        } else {
            visited_overflow.push(value);
        }
        match target.expression_table.expression(value) {
            typed::expression::ExpressionNode::Name(path) => {
                return is_pending_data_subject_name(program, path.symbol);
            }
            typed::expression::ExpressionNode::SavedSubject(saved) => {
                if !expression_table(target).contains_value_capture(saved.capture) {
                    return true;
                }
                value = target.expression_table.value_capture(saved.capture).subject;
            }
            typed::expression::ExpressionNode::Borrow(borrow) => value = borrow.target,
            typed::expression::ExpressionNode::Cast(cast) => value = cast.value,
            _ => return false,
        }
    }
    value.is_valid()
}

pub(crate) fn lower_domain_membership_expression(
    program: &resolved::SymbolResolvedTrees,
    target: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    domain_symbol: SymbolHandle,
    carrier: Option<typed::types::TypeReferenceHandle>,
    arguments: &[typed::types::TypeReferenceHandle],
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    let domain_definition = domain_definition(program, domain_symbol)?;
    if is_pending_data_subject(program, target, value) {
        return Err(Diagnostic::error(
            "cannot form named-domain membership: the logical data subject's own default domain is still pending admission",
        )
        .with_refusal_kind(diagnostics::TypingRefusalKind::DomainCarrierIncompatible)
        .with_source_span(target.expression_table.source_span(value)));
    }
    if domain_definition.alias.is_none() {
        return lower_atomic_domain_membership_expression(
            program,
            target,
            value,
            domain_symbol,
            carrier,
            arguments,
        );
    }
    if !arguments.is_empty() {
        return Err(
            Diagnostic::error("a fixed domain alias takes no index arguments")
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainIndexArityMismatch),
        );
    }
    let expanded = expand_domain_reference(
        program,
        target,
        domain_symbol,
        vec![domain_definition.name.clone()],
    )?;
    let mut combined = None;
    for atom in expanded {
        let lowered = lower_atomic_domain_membership_expression(
            program,
            target,
            value,
            atom.symbol,
            atom.carrier.or(carrier),
            atom.application
                .as_ref()
                .map_or(arguments, |(_, indices)| indices.as_slice()),
        )?;
        combined = Some(append_conjunction_term(target, combined, lowered));
    }
    let predicate = finish_conjunction(target, combined);
    // The expanded leaves may be carrier-generic. Keep the declared
    // subject of the written alias on the resulting test as well.
    target.expression_table.retain_executable_domain_test(
        predicate,
        typed::expression::ExecutableDomainTest {
            subject: value,
            domain: domain_symbol,
            application: Default::default(),
        },
    );
    Ok(predicate)
}

fn lower_atomic_domain_membership_expression(
    program: &resolved::SymbolResolvedTrees,
    target: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    domain_symbol: SymbolHandle,
    carrier: Option<typed::types::TypeReferenceHandle>,
    arguments: &[typed::types::TypeReferenceHandle],
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    let domain_definition = domain_definition(program, domain_symbol)?;
    let family = target.domain_definition(domain_symbol);
    let mut instance = semantic_vocabulary::SemanticDomainId::default();
    let mut substitution = None;
    if family.is_some_and(|family| !family.type_parameters.is_empty()) || !arguments.is_empty() {
        let family = family.ok_or_else(|| {
            Diagnostic::error("indexed membership lost its domain declaration")
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
        })?;
        let carrier = carrier
            .or_else(|| {
                (!typed::domain::has_carrier_parameter(target, family))
                    .then_some(family.target_type)
            })
            .ok_or_else(|| {
                Diagnostic::error(
                    "indexed domain membership requires the operand's base type to be known",
                )
                .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
            })?;
        let indices = if arguments.is_empty() {
            HandleSpan::empty()
        } else {
            target
                .type_reference_table
                .insert_type_reference_handles(arguments.iter().copied())
        };
        (instance, _) = crate::types::type_reference::selected_domain_application(
            target,
            domain_symbol,
            carrier,
            indices,
        )?;
        let family = target
            .domain_definition(domain_symbol)
            .expect("retained domain declaration");
        let complete = target
            .domain_arguments_for_instance(domain_symbol, instance)
            .ok_or_else(|| {
                Diagnostic::error("indexed membership lost its complete application")
                    .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
            })?;
        let parameters = target.domain_type_parameters(family);
        substitution = Some(typed::CallableApplication::for_type_parameters(
            domain_symbol,
            parameters.iter().zip(complete.iter().copied()),
            None,
        ));
    }
    let source = &program.tables.bodies.expressions;
    let operand = value;
    let value = predicate_subject(
        target,
        value,
        domain_symbol,
        instance,
        substitution.as_mut(),
    )?;
    let mut combined = None;

    for fact in program.proof_facts(domain_definition.facts) {
        let lowered = match fact {
            resolved::domain::ProofFact::Expression(expression) => {
                match source.expression(*expression) {
                    resolved::expression::ExpressionNode::Membership(membership)
                        if membership.case_type_symbol.is_valid()
                            && membership.case_symbol.is_valid() =>
                    {
                        let nested_value =
                            lower_expression_handle_from_table_with_symbol_substitution(
                                Some(program),
                                source,
                                target,
                                membership.value,
                                Some((domain_definition.subject_symbol, value)),
                            )?;
                        let generated = replayed_case_membership_test(
                            program,
                            target,
                            nested_value,
                            source.name_path_members(membership.domain),
                            membership.case_type_symbol,
                            membership.case_symbol,
                        )
                        .ok_or_else(|| {
                            Diagnostic::error(
                                "replayed domain case membership lost its selected owner or case",
                            )
                            .with_refusal_kind(
                                diagnostics::TypingRefusalKind::DomainMembershipInvalid,
                            )
                        })?;
                        expression_table_mut(target)
                            .set_source_span(generated, source.source_span(*expression));
                        let mut occurrences = source
                            .authored_selection_occurrences(*expression)
                            .peekable();
                        if occurrences.peek().is_some() {
                            expression_table_mut(target).attach_authored_selection_occurrences(
                                generated,
                                occurrences.collect::<Vec<_>>(),
                            );
                        }
                        generated
                    }
                    _ => lower_expression_handle_from_table_with_symbol_substitution(
                        Some(program),
                        source,
                        target,
                        *expression,
                        Some((domain_definition.subject_symbol, value)),
                    )?,
                }
            }
            resolved::domain::ProofFact::Membership(membership) => {
                let nested_value = lower_expression_handle_from_table_with_symbol_substitution(
                    Some(program),
                    source,
                    target,
                    membership.value,
                    Some((domain_definition.subject_symbol, value)),
                )?;
                let (case_type_symbol, case_symbol) =
                    case_symbols_for_domain_fact(program, membership.domain);
                if let Some(case_membership) = replayed_case_membership_test(
                    program,
                    target,
                    nested_value,
                    program.domain_path_members(membership.domain),
                    case_type_symbol,
                    case_symbol,
                ) {
                    case_membership
                } else if membership.domain_arguments.is_empty() {
                    lower_domain_membership_expression(
                        program,
                        target,
                        nested_value,
                        membership.domain_symbol,
                        None,
                        &[],
                    )?
                } else {
                    let arguments = program
                        .child_type_references(membership.domain_arguments)
                        .iter()
                        .map(|argument| {
                            crate::types::type_reference::lower_type_reference_into_trees_with_exposure(
                                program, target, argument, None,
                            )
                        })
                        .collect::<Result<Vec<_>, _>>()?;
                    lower_domain_membership_expression(
                        program,
                        target,
                        nested_value,
                        membership.domain_symbol,
                        None,
                        &arguments,
                    )?
                }
            }
        };
        combined = Some(append_conjunction_term(target, combined, lowered));
    }

    let predicate = finish_conjunction(target, combined);
    let predicate = match substitution {
        Some(mut application) => application
            .expression(target, predicate)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
            })?,
        None => predicate,
    };
    // A predicate consisting only of `self` would otherwise ask the
    // reader to check the subject of the test by reading the test itself.
    let predicate = if predicate == value {
        target.expression_table.insert_copy(predicate)
    } else {
        predicate
    };
    target.expression_table.retain_executable_domain_test(
        predicate,
        typed::expression::ExecutableDomainTest {
            subject: operand,
            domain: domain_symbol,
            application: instance,
        },
    );
    Ok(predicate)
}

/// In its own predicate, `self` has the domain's declared carrier.
/// Keep the completed operand separately for carrier and access checks.
fn predicate_subject(
    program: &mut typed::TypedTrees,
    value: typed::expression::ExpressionHandle,
    domain: SymbolHandle,
    application: semantic_vocabulary::SemanticDomainId,
    substitution: Option<&mut typed::CallableApplication>,
) -> Result<typed::expression::ExpressionHandle, Diagnostic> {
    use typed::expression::ExpressionNode;
    let Some(definition) = program.domain_definition(domain) else {
        return Ok(value);
    };
    if definition.facts.is_empty() {
        return Ok(value);
    }
    let declared = definition.target_type;
    let carrier = match substitution {
        Some(substitution) => substitution
            .type_reference(program, declared)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::DomainMembershipInvalid)
            })?,
        None => declared,
    };
    if !program
        .type_reference_table
        .contains_type_reference(carrier)
        || program
            .type_reference_table
            .primitive_type(carrier, &program.symbols)
            .is_none()
        || !matches!(
            program.expression_table.expression(value),
            ExpressionNode::SavedSubject(_)
        )
    {
        return Ok(value);
    }
    let subject = program.expression_table.insert_copy(value);
    program
        .expression_table
        .set_constructed_value_type_reference(subject, carrier);
    program.expression_table.retain_executable_domain_test(
        subject,
        typed::expression::ExecutableDomainTest {
            subject: value,
            domain,
            application,
        },
    );
    Ok(subject)
}

fn case_symbols_for_domain_fact(
    program: &resolved::SymbolResolvedTrees,
    domain: HandleSpan<resolved::name::DiagnosticName>,
) -> (SymbolHandle, SymbolHandle) {
    let [type_name, case_name] = program.domain_path_members(domain) else {
        return (SymbolHandle::invalid(), SymbolHandle::invalid());
    };
    let Some(data_index) = data_definition_index(program, type_name) else {
        return (SymbolHandle::invalid(), SymbolHandle::invalid());
    };
    let data = &program.data_definitions[data_index];
    let case_symbol = program
        .data_members(data.members)
        .iter()
        .find_map(|member| match member {
            resolved::data::DataMember::Variant(variant)
                if variant.name.as_str() == case_name.as_str() =>
            {
                Some(variant.symbol)
            }
            _ => None,
        })
        .unwrap_or_else(SymbolHandle::invalid);
    (data.symbol, case_symbol)
}

fn append_conjunction_term(
    target: &mut typed::TypedTrees,
    combined: Option<typed::expression::ExpressionHandle>,
    term: typed::expression::ExpressionHandle,
) -> typed::expression::ExpressionHandle {
    match combined {
        None => term,
        Some(left) => expression_table_mut(target).insert(
            typed::expression::ExpressionNode::Binary(typed::expression::TableBinaryExpression {
                policy: numerics::arithmetic::ArithmeticDomain::Exact,
                policy_operands: None,
                negation: false,
                left,
                operator: typed::expression::BinaryOperator::And,
                right: term,
            }),
        ),
    }
}

fn finish_conjunction(
    target: &mut typed::TypedTrees,
    combined: Option<typed::expression::ExpressionHandle>,
) -> typed::expression::ExpressionHandle {
    combined.unwrap_or_else(|| {
        expression_table_mut(target).insert(typed::expression::ExpressionNode::Boolean(true))
    })
}
