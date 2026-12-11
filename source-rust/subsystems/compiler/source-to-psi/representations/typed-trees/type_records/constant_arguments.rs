//! Apply the computed value of one constant type argument to its dependent
//! types, array extents, domain facts, and generic data views in `TypedTrees`.
//!
//! Compile-time argument evaluation updates each type argument in place before
//! planning dependent arguments; stage 04 specialization uses the same
//! operation for constant expressions folded inside a concrete machine.

use crate::source_state::TypedTrees;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::types::{
    DomainConstraintSubject, FixedArrayLength, TypeConstraintNode, TypeReferenceHandle,
    TypeReferenceNode,
};

/// Keep the computed scalar as a typed literal at the argument's original handle.
/// Typing applied the data type before the value existed: an array
/// length taken from the argument is still that argument
/// (`FixedArrayLength::Expression`), and the views of the applications
/// that mention it are open. Both are settled here, in place, so a
/// handle typing already handed out keeps naming the same type. A value
/// that is no array length (`-1`) is the error it is for a literal.
pub fn settle_const_argument(
    program: &mut TypedTrees,
    argument: TypeReferenceHandle,
    literal: ExpressionNode,
) -> Result<(), String> {
    let TypeReferenceNode::ConstExpression(settled_expression) =
        *program.type_reference_table.type_reference(argument)
    else {
        return Err("a settled const argument is not an expression to evaluate".into());
    };

    let extent = match &literal {
        ExpressionNode::Integer(value) => value
            .value_u64()
            .and_then(|value| usize::try_from(value).ok()),
        ExpressionNode::Boolean(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Cast(_) => None,
        _ => return Err("the value is not a canonical const literal".into()),
    };
    let mut domain_sites = Vec::new();
    let mut extents = Vec::new();
    let mut applications = Vec::new();
    for (reference, node) in program.type_reference_table.type_reference_rows() {
        match node {
            TypeReferenceNode::Constrained { constraints, .. } => {
                let authored = program.type_reference_table.constraints(*constraints);
                if authored.iter().any(|constraint| matches!(constraint,
                    TypeConstraintNode::Domain(domain) if domain.subject == DomainConstraintSubject::Declared && domain.arguments.contains(&argument)
                )) {
                    domain_sites.push(reference);
                }
            }
            TypeReferenceNode::FixedArray {
                length: FixedArrayLength::Expression(extent),
                ..
            } if *extent == argument => extents.push(reference),
            TypeReferenceNode::Generic { arguments, .. }
                if program.data_application_definition(reference).is_some()
                    && !program.data_application_is_closed(reference) =>
            {
                for child in program
                    .type_reference_table
                    .type_reference_handles(*arguments)
                {
                    if mentions(program, *child, argument, 0)? {
                        applications.push(reference);
                        break;
                    }
                }
            }
            _ => {}
        }
    }
    // A bad extent leaves the expression and every dependent view available
    // for a later settlement at the same source handle.
    let length = if extents.is_empty() {
        None
    } else {
        Some(extent.ok_or("an applied array length is not a closed nonnegative integer")?)
    };
    finalize_const_expression_operators(program, settled_expression);
    let span = program.expression_table.source_span(settled_expression);
    let value_type = program
        .expression_table
        .constructed_value_type_reference(settled_expression);
    let value = program.expression_table.insert(literal);
    program.expression_table.set_source_span(value, span);
    if value_type.is_valid() {
        program
            .expression_table
            .set_constructed_value_type_reference(value, value_type);
    }
    program
        .expression_table
        .retain_materialization_source(value, settled_expression);
    program
        .type_reference_table
        .substitute_node(argument, TypeReferenceNode::ConstExpression(value));
    settle_domain_indices(program, argument, &domain_sites)?;
    if let Some(length) = length {
        for reference in extents {
            program
                .type_reference_table
                .set_fixed_array_length(reference, length);
        }
    }
    crate::data_applications::settle_views(program, &applications)
}

/// Complete any `CheckedOperator` selections inside a const expression whose
/// value has just been settled in place, so later selection audits do not see
/// an orphaned late-bound operator on the replaced expression.
fn finalize_const_expression_operators(
    program: &mut TypedTrees,
    root: crate::source_state::expression::ExpressionHandle,
) {
    use source_declarations::declaration_selection::{
        AuthoredDeclarationSelectionIntrinsic as Intrinsic,
        AuthoredDeclarationSelectionKind as Kind, AuthoredDeclarationSelectionLateBinding as Late,
        AuthoredDeclarationSelectionTarget as Target,
    };
    if !program.expression_table.expression_is_valid(root)
        || !matches!(
            program.expression_table.expression(root),
            ExpressionNode::Binary(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Call(_)
        )
    {
        return;
    }
    let mut pending = vec![root];
    let mut occurrences = Vec::new();
    while let Some(handle) = pending.pop() {
        if !program.expression_table.expression_is_valid(handle) {
            continue;
        }
        match program.expression_table.expression(handle) {
            ExpressionNode::Binary(binary) => {
                for occurrence in program
                    .expression_table
                    .authored_selection_occurrences(handle)
                {
                    if program
                        .authored_declaration_selections()
                        .get(occurrence)
                        .is_some_and(|row| {
                            row.kind() == Kind::Operator
                                && row.target() == Target::LateBound(Late::CheckedOperator)
                        })
                    {
                        occurrences.push(occurrence);
                    }
                }
                pending.push(binary.left);
                pending.push(binary.right);
            }
            ExpressionNode::Unary(unary) => {
                for occurrence in program
                    .expression_table
                    .authored_selection_occurrences(handle)
                {
                    if program
                        .authored_declaration_selections()
                        .get(occurrence)
                        .is_some_and(|row| {
                            row.kind() == Kind::Operator
                                && row.target() == Target::LateBound(Late::CheckedOperator)
                        })
                    {
                        occurrences.push(occurrence);
                    }
                }
                pending.push(unary.operand);
            }
            ExpressionNode::Cast(cast) => {
                pending.push(cast.value);
            }
            ExpressionNode::StructLiteral(literal) => {
                for field in program.expression_table.struct_fields(literal.fields) {
                    pending.push(field.value);
                }
            }
            ExpressionNode::ArrayLiteral(elements) => {
                for element in program.expression_table.expression_handles(*elements) {
                    pending.push(*element);
                }
            }
            ExpressionNode::Call(call) => {
                for argument in program.expression_table.expression_handles(call.arguments) {
                    pending.push(*argument);
                }
            }
            _ => {}
        }
    }
    for occurrence in occurrences {
        let _ = program.finalize_authored_intrinsic_selection(
            occurrence,
            Late::CheckedOperator,
            Intrinsic::BuiltinOperator,
        );
    }
}

/// Replace the former application coordinate wherever the same type occurrence
/// supplied it. Another occurrence of a similar expression keeps its own request.
fn settle_domain_indices(
    program: &mut TypedTrees,
    argument: TypeReferenceHandle,
    domain_sites: &[TypeReferenceHandle],
) -> Result<(), String> {
    let mut domain_changes = Vec::new();
    // The same constraint span can occur on two carriers. Retain the value
    // application for each site before replacing that site's constraint span.
    for &site in domain_sites {
        let TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } = *program.type_reference_table.type_reference(site)
        else {
            return Err("an evaluated domain index lost its constrained type".into());
        };
        let carrier = base_type;
        let mut constraints = program
            .type_reference_table
            .constraints(constraints)
            .to_vec();
        for constraint in &mut constraints {
            let TypeConstraintNode::Domain(domain) = constraint else {
                continue;
            };
            if domain.subject != DomainConstraintSubject::Declared
                || !domain.arguments.contains(&argument)
            {
                continue;
            }
            let previous = domain.semantic_id;
            program.rebind_domain_constraint(carrier, domain)?;
            domain_changes.push((
                site,
                domain.symbol,
                previous,
                domain.arguments.clone(),
                domain.semantic_id,
            ));
        }
        let constraints = program.type_reference_table.insert_constraints(constraints);
        program
            .type_reference_table
            .set_constraint_span(site, constraints);
    }
    if !domain_changes.is_empty() {
        // A parameter's synthesized membership contract and a cast can retain the
        // same authored index handles. A separate occurrence needs its own evaluation.
        let updated = |symbol, previous, arguments: &[TypeReferenceHandle]| {
            domain_changes
                .iter()
                .find_map(|(_, declaration, old, original, next)| {
                    (*declaration == symbol && *old == previous && original == arguments)
                        .then_some(*next)
                })
        };
        let facts = program
            .proof_facts
            .iter()
            .filter_map(|(handle, fact)| {
                let membership = fact.as_membership()?;
                let arguments = program
                    .type_reference_table
                    .type_reference_handles(membership.domain_arguments);
                updated(
                    membership.domain_symbol,
                    membership.semantic_domain,
                    arguments,
                )
                .map(|identity| (handle, identity))
            })
            .collect::<Vec<_>>();
        for (handle, identity) in facts {
            if let crate::source_state::domain::ProofFact::Membership(membership) =
                program.proof_facts.get_mut(handle)
            {
                membership.semantic_domain = identity;
            }
        }
        let casts = program
            .expression_table
            .expression_entries()
            .filter_map(|(handle, expression)| {
                let crate::source_state::expression::ExpressionNode::Cast(cast) = expression else {
                    return None;
                };
                let arguments = program
                    .type_reference_table
                    .type_reference_handles(cast.semantic_domain_arguments);
                domain_changes
                    .iter()
                    .find_map(|(site, declaration, old, original, next)| {
                        (*declaration == cast.semantic_domain_symbol
                            && *old == cast.semantic_domain_id
                            && (original == arguments
                                || *site == cast.result_type
                                || *site == cast.operand_type
                                || *site == cast.target_type))
                            .then(|| (handle, *next, original.clone()))
                    })
            })
            .collect::<Vec<_>>();
        for (handle, identity, settled_arguments) in casts {
            let settled_span = program
                .type_reference_table
                .insert_type_reference_handles(settled_arguments);
            if let crate::source_state::expression::ExpressionNode::Cast(cast) =
                program.expression_table.expression_mut(handle)
            {
                cast.semantic_domain_id = identity;
                cast.semantic_domain_arguments = settled_span;
            }
        }
    }
    // A cast plan can retain distinct index occurrences from its authored
    // cast node and the constrained types. Rebind each affected coordinate.
    let mut casts = Vec::new();
    let mut plans = Vec::new();
    let depends_on_argument = |arguments| {
        program
            .type_reference_table
            .type_reference_handles(arguments)
            .contains(&argument)
    };
    for (handle, expression) in program.expression_table.expression_entries() {
        let ExpressionNode::Cast(cast) = expression else {
            continue;
        };
        if cast.semantic_domain_symbol.is_valid()
            && depends_on_argument(cast.semantic_domain_arguments)
        {
            casts.push((
                handle,
                cast.semantic_domain_symbol,
                cast.semantic_domain_id,
                cast.semantic_domain_arguments,
            ));
        }
        if let Some(plan) = program.expression_table.resolved_domain_cast(handle)
            && plan
                .added_domains
                .iter()
                .chain(&plan.removed_domains)
                .any(|entry| depends_on_argument(entry.arguments))
        {
            plans.push((handle, plan.clone()));
        }
    }
    for (handle, declaration, identity, arguments) in casts {
        if let Some(next) = settled_cast_domain(program, declaration, identity, arguments)?
            && let ExpressionNode::Cast(cast) = program.expression_table.expression_mut(handle)
        {
            cast.semantic_domain_id = next;
        }
    }
    for (handle, mut plan) in plans {
        for entry in plan
            .added_domains
            .iter_mut()
            .chain(&mut plan.removed_domains)
        {
            if program
                .type_reference_table
                .type_reference_handles(entry.arguments)
                .contains(&argument)
            {
                entry.semantic_id =
                    settled_cast_domain(program, entry.symbol, entry.semantic_id, entry.arguments)?
                        .ok_or("an evaluated cast plan entry lost its domain application")?;
            }
        }
        *program
            .expression_table
            .resolved_domain_cast_mut(handle)
            .expect("the cast plan was present at the start of settlement") = plan;
    }
    Ok(())
}

fn settled_cast_domain(
    program: &mut TypedTrees,
    declaration: symbols::SymbolHandle,
    previous: semantic_vocabulary::SemanticDomainId,
    arguments: arena::HandleSpan<TypeReferenceHandle>,
) -> Result<Option<semantic_vocabulary::SemanticDomainId>, String> {
    let Some(definition) = program.domain_definition(declaration) else {
        return Ok(None);
    };
    let carrier = if !crate::source_state::domain::has_carrier_parameter(program, definition) {
        definition.target_type
    } else {
        let Some(carrier) = program
            .domain_arguments_for_instance(declaration, previous)
            .and_then(|retained| retained.first().copied())
        else {
            return Ok(None);
        };
        carrier
    };
    let arguments = program
        .type_reference_table
        .type_reference_handles(arguments)
        .to_vec();
    program
        .retain_domain_application(declaration, carrier, &arguments)
        .map(Some)
        .map_err(|error| error.message)
}

/// Whether the type `reference` is or contains the reference `argument`.
/// A malformed or excessively deep dependency cannot establish that an
/// application view is independent of the argument being settled.
fn mentions(
    program: &TypedTrees,
    mut reference: TypeReferenceHandle,
    argument: TypeReferenceHandle,
    mut depth: usize,
) -> Result<bool, String> {
    loop {
        if reference == argument {
            return Ok(true);
        }
        if reference == TypeReferenceHandle::invalid() {
            return Ok(false);
        }
        if !program
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err("data application has a stale type dependency".into());
        }
        if depth > 64 {
            return Err("data application has an excessively deep type dependency".into());
        }
        match program.type_reference_table.type_reference(reference) {
            TypeReferenceNode::Reference { referee, .. } => {
                reference = *referee;
                depth += 1;
            }
            TypeReferenceNode::Slice { element_type } => {
                reference = *element_type;
                depth += 1;
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                reference = *base_type;
                depth += 1;
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                if let FixedArrayLength::Expression(extent) = length
                    && mentions(program, *extent, argument, depth + 1)?
                {
                    return Ok(true);
                }
                reference = *element_type;
                depth += 1;
            }
            TypeReferenceNode::Generic { arguments, .. } => {
                for child in program
                    .type_reference_table
                    .type_reference_handles(*arguments)
                {
                    if mentions(program, *child, argument, depth + 1)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            TypeReferenceNode::Callable { contract } => {
                let signature = &program
                    .declared_callable_contract(*contract)
                    .map_err(str::to_owned)?
                    .signature;
                for child in
                    &crate::source_state::references::signature_type_inputs(program, signature)
                        .types
                {
                    if mentions(program, *child, argument, depth + 1)? {
                        return Ok(true);
                    }
                }
                return Ok(false);
            }
            TypeReferenceNode::Named { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Unit => return Ok(false),
        }
    }
}

impl TypedTrees {
    /// Specialization folds an index over a materialized array literal, such
    /// as `Setting[1]` over `[3, 7]`, into the selected element. The folded
    /// expression keeps the source's `[]` question. When no declared `[]`
    /// can accept the literal, the fold read the builtin element,
    /// so settle that question as the builtin operator before the expression
    /// is replaced. A declared candidate leaves it for the reader to select.
    pub fn finalize_folded_builtin_index(
        &mut self,
        handle: crate::source_state::expression::ExpressionHandle,
    ) {
        use source_declarations::declaration_selection::{
            AuthoredDeclarationSelectionIntrinsic as Intrinsic,
            AuthoredDeclarationSelectionKind as Kind,
            AuthoredDeclarationSelectionLateBinding as Late,
            AuthoredDeclarationSelectionTarget as Target,
        };
        let ExpressionNode::Indexed(indexed) = self.expression_table.expression(handle) else {
            return;
        };
        let collection = self
            .expression_table
            .constructed_value_type_reference(indexed.collection);
        // A literal materialized from a const argument can lack its own
        // array type. Then no visible `[]` may accept an unknown collection.
        if !crate::source_state::operator::resolve_indexed_spelling_for_operands(
            self,
            language_core::OperatorSpelling::Index,
            &[collection.is_valid().then_some(collection), None],
            self.expression_table.source_span(handle),
        )
        .is_empty()
        {
            return;
        }
        let pending = self
            .expression_table
            .authored_selection_occurrences(handle)
            .filter(|occurrence| {
                self.authored_declaration_selections()
                    .get(*occurrence)
                    .is_some_and(|row| {
                        row.kind() == Kind::Operator
                            && row.target() == Target::LateBound(Late::CheckedOperator)
                    })
            })
            .collect::<Vec<_>>();
        for occurrence in pending {
            let _ = self.finalize_authored_intrinsic_selection(
                occurrence,
                Late::CheckedOperator,
                Intrinsic::BuiltinOperator,
            );
        }
    }
}
