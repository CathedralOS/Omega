//! Prepare declaration-level expression meanings from operands outward. A cast
//! may supply an operator's operand type; an initialized local may supply a
//! member's receiver type. Each consumer reads its operands' retained types.

use crate::source_state::TypedTrees;

#[cfg(test)]
pub(crate) fn prepare(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    frontier: usize,
    type_frontier: usize,
    cast_destinations: &crate::expressions::construction_destinations::CastDestinations,
) -> Result<(), diagnostics::Diagnostic> {
    let cohort = crate::lowerer::TypingCohort::for_expression_meanings(frontier, type_frontier);
    let mut owners = crate::expressions::operand_owners::CohortOperandOwners::full(program);
    prepare_in_cohort(source, program, &cohort, &mut owners, cast_destinations)
}

pub(crate) fn prepare_in_cohort(
    source: &crate::source_resolved::SymbolResolvedTrees,
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    owners: &mut crate::expressions::operand_owners::CohortOperandOwners,
    cast_destinations: &crate::expressions::construction_destinations::CastDestinations,
) -> Result<(), diagnostics::Diagnostic> {
    enum Meaning {
        Cast(usize),
        Operator,
        Member(crate::source_state::expression::TableMemberExpression),
        Range,
        Local(
            crate::source_state::statement::StatementHandle,
            symbols::SymbolHandle,
        ),
    }
    let frontier = cohort.typed_expressions;
    let type_frontier = cohort.typed_type_references;
    let mut cast_sites = Vec::new();
    let mut sites = Vec::new();
    for (handle, node) in program.expression_table.iter_expressions_from(frontier + 1) {
        use crate::source_state::expression::{ExpressionNode, MemberSelection, UnaryOperator};
        match node {
            ExpressionNode::Binary(binary) => {
                if binary.policy != numerics::arithmetic::ArithmeticDomain::Exact
                    || crate::source_state::operator::binary_operator_spelling(binary.operator)
                        .is_some()
                {
                    sites.push((handle, Meaning::Operator));
                }
            }
            ExpressionNode::Unary(unary) => {
                if matches!(
                    unary.operator,
                    UnaryOperator::LogicalNot | UnaryOperator::BitwiseNot
                ) {
                    sites.push((handle, Meaning::Operator));
                }
            }
            ExpressionNode::Indexed(indexed) => {
                match program.expression_table.range_node(indexed.index) {
                    None => sites.push((handle, Meaning::Operator)),
                    Some(range) => {
                        if !range.end_inclusive
                            && program.expression_table.expression_is_valid(range.start)
                            && program.expression_table.expression_is_valid(range.end)
                        {
                            sites.push((handle, Meaning::Operator));
                        }
                        sites.push((handle, Meaning::Range));
                    }
                }
            }
            ExpressionNode::Cast(cast) if cast.form.entry().is_some() => {
                cast_sites.push((handle, *cast));
            }
            ExpressionNode::Member(member) if member.selection == MemberSelection::Unresolved => {
                sites.push((handle, Meaning::Member(member.clone())));
            }
            _ => {}
        }
    }
    let casts =
        crate::types::domain_cast_accounting::PreparedCasts::from_sites(program, cast_sites)?;
    sites.extend(
        casts
            .sites()
            .map(|(handle, position)| (handle, Meaning::Cast(position))),
    );
    for (ordinal, machine) in program.machines().iter().enumerate() {
        if !cohort.owns_machine(ordinal, machine.symbol) {
            continue;
        }
        for state in program.machine_states(machine) {
            sites.extend(
                program
                    .body_statement_handles(state.statement_nodes)
                    .filter_map(|statement| {
                        let crate::source_state::statement::StatementNode::LocalData(local) =
                            program.statement_table.statement(statement)
                        else {
                            return None;
                        };
                        (local.type_is_inferred
                            && local.role.has_ordinary_initializer()
                            && !local.type_reference.is_valid()
                            && program
                                .expression_table
                                .expression_is_valid(local.initial_value)
                            && local.initial_value.arena_index() as usize > frontier)
                            .then_some((
                                local.initial_value,
                                Meaning::Local(statement, machine.symbol),
                            ))
                    }),
            );
        }
    }
    let mut type_values = program
        .type_reference_table
        .type_reference_rows_from(type_frontier)
        .filter_map(|(_, node)| match node {
            crate::source_state::types::TypeReferenceNode::ConstExpression(expression)
                if program.expression_table.expression_is_valid(*expression)
                    && expression.arena_index() as usize > frontier =>
            {
                Some(*expression)
            }
            _ => None,
        })
        .collect::<Vec<_>>();
    if type_values.len() > 1
        && !type_values
            .windows(2)
            .all(|pair| pair[0].arena_index() < pair[1].arena_index())
    {
        type_values.sort_unstable_by_key(|expression| expression.arena_index());
        type_values.dedup();
    }
    let proof_fact_frontier = cohort.typed_proof_facts;
    let has_memberships =
        crate::contracts::proof_facts::has_pending_memberships_from(program, proof_fact_frontier);
    if sites.is_empty() && type_values.is_empty() && !has_memberships {
        return Ok(());
    }
    owners.ensure(program, cohort);
    // Typing allocates operands before their consumers. A simultaneous cast
    // run is one operation, positioned at its first entry, just as before.
    // Complete a local after its initializer and before names that read it;
    // no earlier query can depend on that newly published binding.
    if sites.len() > 1
        && !sites.is_sorted_by_key(|(handle, meaning)| {
            (handle.arena_index(), matches!(meaning, Meaning::Local(..)))
        })
    {
        sites.sort_unstable_by_key(|(handle, meaning)| {
            (handle.arena_index(), matches!(meaning, Meaning::Local(..)))
        });
    }
    // A refinement's self membership selects its parent on the declaration's
    // known carrier. A cast may already need that selection while typing its
    // operand. Memberships on expressions must wait for their operand types.
    let mut subjects = Vec::new();
    if has_memberships {
        for domain in program
            .domain_definitions()
            .iter()
            .skip(cohort.domain_definitions)
        {
            for handle in domain.facts.handles() {
                if handle.arena_index() as usize > proof_fact_frontier
                    && program
                        .proof_facts
                        .get(handle)
                        .as_membership()
                        .is_some_and(|fact| {
                            crate::source_state::domain::domain_subject_reference(
                                program, domain, fact.value,
                            )
                        })
                {
                    subjects.push(handle);
                }
            }
        }
    }
    if !subjects.is_empty() {
        if subjects.len() > 1
            && !subjects.windows(2).all(|pair| {
                (pair[0].arena_index(), pair[0].generation())
                    < (pair[1].arena_index(), pair[1].generation())
            })
        {
            subjects.sort_unstable_by_key(|h| (h.arena_index(), h.generation()));
            subjects.dedup();
        }
        let has_subject = |fact: arena::Handle<crate::source_state::domain::ProofFact>| {
            subjects
                .binary_search_by_key(&(fact.arena_index(), fact.generation()), |h| {
                    (h.arena_index(), h.generation())
                })
                .is_ok()
        };
        crate::contracts::proof_facts::normalize_membership_selections(
            source,
            program,
            owners,
            proof_fact_frontier,
            has_subject,
        )?;
        crate::contracts::proof_facts::intern_proof_membership_instances(
            program,
            owners,
            proof_fact_frontier,
            has_subject,
        )?;
    }
    let mut types = crate::types::typing_queries::DeclaredExpressionTypes::default();
    let mut visible_operators = crate::source_state::operator::VisibleOperatorIndex::default();
    let mut range_mutated = Vec::new();
    for (handle, meaning) in sites {
        match meaning {
            Meaning::Cast(position) => {
                casts.account(position, source, program, owners, cast_destinations)?;
                for cast_handle in casts.run_handles(position) {
                    owners.propagate_expression(program, cast_handle);
                }
                owners.sync_applications(program);
            }
            Meaning::Member(member) => {
                prepare_member(program, owners, &mut types, handle, &member)?;
            }
            Meaning::Operator => {
                crate::expressions::operator_calls::prepare_site(
                    program,
                    owners,
                    &mut types,
                    &mut visible_operators,
                    handle,
                )?;
                if matches!(
                    program.expression_table.expression(handle),
                    crate::source_state::expression::ExpressionNode::Call(_)
                ) || program
                    .expression_table
                    .constructed_value_type_reference(handle)
                    .is_valid()
                {
                    owners.propagate_expression(program, handle);
                }
            }
            // A range a declared `[..]` selected is already its call.
            Meaning::Range
                if !matches!(
                    program.expression_table.expression(handle),
                    crate::source_state::expression::ExpressionNode::Indexed(_)
                ) => {}
            Meaning::Range => {
                range_mutated.clear();
                crate::declarations::constructor_applications::retain_indexed_operand_type(
                    program,
                    owners,
                    &mut types,
                    handle,
                    &mut range_mutated,
                )?;
                owners.propagate_expressions(program, range_mutated.drain(..));
            }
            Meaning::Local(statement, owner) => {
                // A cast or selected operator can acquire its result only here.
                // Publish that result on an inferred local before later operands
                // read it. A real declared receiving type is never replaced.
                if let Some(reference) = types.get(program, owner, handle) {
                    {
                        let mut stmt = program.statement_table.statement_mut(statement);
                        let crate::source_state::statement::StatementNode::LocalData(local) =
                            &mut *stmt
                        else {
                            unreachable!("prepared local statement retains its kind")
                        };
                        local.type_reference = reference;
                    }
                    owners.propagate_type_under(program, owner, reference);
                }
            }
        }
    }
    // Evaluation runs these expressions later. Give it the type selection
    // already known at this source occurrence.
    for expression in type_values {
        let agreed = {
            let mut carriers = owners
                .expression_owners(expression)
                .map(|owner| types.get(program, owner, expression));
            match carriers.next() {
                Some(Some(carrier)) if carriers.all(|other| other == Some(carrier)) => {
                    Some(carrier)
                }
                _ => None,
            }
        };
        if let Some(carrier) = agreed {
            program
                .expression_table
                .set_constructed_value_type_reference(expression, carrier);
            owners.propagate_expression(program, expression);
        }
    }
    if has_memberships {
        let is_non_subject = |fact: arena::Handle<crate::source_state::domain::ProofFact>| {
            subjects.is_empty()
                || subjects
                    .binary_search_by_key(&(fact.arena_index(), fact.generation()), |h| {
                        (h.arena_index(), h.generation())
                    })
                    .is_err()
        };
        crate::contracts::proof_facts::normalize_membership_selections(
            source,
            program,
            owners,
            proof_fact_frontier,
            is_non_subject,
        )?;
        crate::contracts::proof_facts::intern_proof_membership_instances(
            program,
            owners,
            proof_fact_frontier,
            is_non_subject,
        )?;
    }
    Ok(())
}

/// Complete the same member selection once the receiver's actual type exists.
/// Access permission and live-value checks remain with the receiving judgment.
fn prepare_member(
    program: &mut TypedTrees,
    owners: &crate::expressions::operand_owners::CohortOperandOwners,
    types: &mut crate::types::typing_queries::DeclaredExpressionTypes,
    handle: crate::source_state::expression::ExpressionHandle,
    member: &crate::source_state::expression::TableMemberExpression,
) -> Result<(), diagnostics::Diagnostic> {
    use crate::source_state::expression::{CollectionMeasure, ExpressionNode, MemberSelection};
    use crate::source_state::types::TypeReferenceNode;

    if member.case_variant.is_some() {
        return Ok(());
    }
    let mut receivers = owners
        .expression_owners(handle)
        .map(|owner| types.get(program, owner, member.receiver));
    let Some(Some(receiver)) = receivers.next() else {
        return Ok(());
    };
    if !receivers.all(|other| other == Some(receiver)) {
        return Ok(());
    }
    // A quotient has no source fields, even when its carrier is a record.
    // Decide this from the nominal declaration before either a body or a
    // contract reader can mistake an opaque projection for a lost symbol.
    let references = &program.type_reference_table;
    let nominal_receiver = references.peeled_type_reference(receiver);
    if let Some(symbol) = references.type_head_symbol(nominal_receiver)
        && let Some(data) = program.unique_data_definition_by_symbol(symbol)
        && data.quotient.is_some()
    {
        return Err(diagnostics::Diagnostic::error(format!(
            "cannot access field `{}` of opaque quotient `{}`. Use a named operation checked by `Quotient::lift` or `Quotient::define`",
            member.member.as_str(),
            data.name.as_str(),
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::QuotientOperationInvalid)
        .with_source_span(program.expression_table.source_span(handle)));
    }
    let selected = crate::types::typing_queries::declared_projection_field(
        program,
        receiver,
        member.member.as_str(),
        Default::default(),
    )
    .ok()
    .map(|field| MemberSelection::Field(field.symbol));
    let selected = selected.or_else(|| {
        if CollectionMeasure::from_authored_spelling(member.member.as_str())
            != Some(CollectionMeasure::Length)
        {
            return None;
        }
        matches!(
            references.type_reference(nominal_receiver),
            TypeReferenceNode::Slice { .. } | TypeReferenceNode::FixedArray { .. }
        )
        .then_some(MemberSelection::CollectionMeasure(
            CollectionMeasure::Length,
        ))
    });
    let Some(selected) = selected else {
        return Ok(());
    };
    if let ExpressionNode::Member(member) = program.expression_table.expression_mut(handle) {
        member.selection = selected;
    }
    crate::expressions::expression::table::member_binding::finalize_authored_member_selection(
        program, handle,
    )
}
