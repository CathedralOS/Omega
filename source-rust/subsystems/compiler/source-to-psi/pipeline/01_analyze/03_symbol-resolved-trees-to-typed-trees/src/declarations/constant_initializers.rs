//! A constant position asks for an ordinary zero-argument computation, kept as
//! typed machine input. Only structural discharge and invocation admission may
//! allow running it. The written expression stays separate from the value
//! evaluation later produces.

use crate::source_state::statement::{StatementNode, TableTransition, TransitionTargetNode};
use crate::source_state::type_identity::NormalizedTypeIdentity;
use crate::source_state::types::TypeReferenceHandle;
use crate::source_state::{TypedTrees, constant::ConstDeclaration, machine::Machine, state::State};
use arena::Handle;
use diagnostics::{Diagnostic, TypingRefusalKind};
use symbols::SymbolKind;

pub(crate) fn retain_entry(
    program: &mut TypedTrees,
    declaration: Handle<ConstDeclaration>,
) -> Result<(), Diagnostic> {
    let (
        constant_symbol,
        declared_type,
        initializer_source_span,
        materialized_initializer,
        record_encoding,
    ) = {
        let constant = program.tables.const_declarations.get(declaration);
        if constant.evaluated_value.is_some() || constant.pending_target_observation {
            return Ok(());
        }
        let record_encoding = program
            .named_record_constant_value(constant)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(TypingRefusalKind::ConstantInitializerInvalid)
                    .with_source_span(constant.initializer_source_span)
            })?
            .map(|(_, value)| value.encoding);
        (
            constant.symbol,
            constant.declared_type,
            constant.initializer_source_span,
            constant.materialized_initializer,
            record_encoding,
        )
    };
    if let Some(encoding) = record_encoding {
        let mut declared = program.tables.const_declarations.get_mut(declaration);
        declared.evaluated_value = Some(numeric_literals::EvaluatedConstant::Encoded(encoding));
        declared.materialized_initializer = declared.authored_initializer;
        return Ok(());
    }
    if let Some(bound) = program
        .named_bound_callable_selection(constant_symbol)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(TypingRefusalKind::ConstantInitializerInvalid)
                .with_source_span(initializer_source_span)
        })?
    {
        let machine_path = program.symbols.display_path(bound.selected.symbol, "::");
        let requirement_path = program.symbols.display_path(bound.requirement, "::");
        let encoding = format!("bound_callable({machine_path} satisfies {requirement_path})");
        let mut declared = program.tables.const_declarations.get_mut(declaration);
        declared.evaluated_value = Some(numeric_literals::EvaluatedConstant::Encoded(encoding));
        declared.materialized_initializer = declared.authored_initializer;
        return Ok(());
    }
    if !program
        .expression_table
        .expression_is_valid(materialized_initializer)
    {
        return Err(Diagnostic::error("constant lost its retained initializer")
            .with_refusal_kind(TypingRefusalKind::ConstantInitializerInvalid));
    }
    let name = format!(
        "@constant-initializer<{}>",
        program.symbols.display_path(constant_symbol, "::")
    );
    let symbol =
        program
            .symbols
            .insert_generated_root_from(constant_symbol, SymbolKind::Machine, &name);
    let state_symbol = program
        .symbols
        .insert_generated_children(symbol, [(SymbolKind::State, name.as_str())])
        .start();
    let mut machine = Machine {
        symbol,
        name: crate::source_state::name::Identifier::generated(&name),
        ..Default::default()
    };
    let mut state = State {
        symbol: state_symbol,
        name: machine.name.clone(),
        return_type: declared_type,
        ..Default::default()
    };
    let target = program
        .statement_table
        .insert_transition_target(TransitionTargetNode::Value(materialized_initializer));
    program.statement_table.push_statement(
        &mut state.statement_nodes,
        StatementNode::Transition(TableTransition {
            target,
            source_span: initializer_source_span,
            ..Default::default()
        }),
    );
    program.push_machine_state(&mut machine, state);
    let entry = program
        .tables
        .machines
        .append_to_span(&mut program.roots.machines, machine);
    let mut constant = program.tables.const_declarations.get_mut(declaration);
    constant.evaluation_entry = entry;
    constant.evaluation_expression = constant.materialized_initializer;
    Ok(())
}

/// Infer the declared type of every unannotated constant in the current cohort
/// from its initializer.
///
/// Constants that depend on other unannotated constants are resolved recursively
/// with cycle detection. When `require_complete` is `false`, initializers whose
/// type is not yet ready (for example a domain cast settled later in cohort
/// closure) are left pending. When `require_complete` is `true`, any remaining
/// unannotated constant whose initializer still has no determined type is
/// refused at its initializer.
pub(crate) fn infer_unannotated_types_in_cohort(
    program: &mut TypedTrees,
    cohort: &crate::lowerer::TypingCohort<'_>,
    require_complete: bool,
    owners: Option<&mut crate::expressions::operand_owners::CohortOperandOwners>,
) -> Result<(), Diagnostic> {
    let pending = program
        .roots
        .const_declarations
        .handles()
        .skip(cohort.const_declarations)
        .filter(|handle| {
            let constant = program.tables.const_declarations.get(*handle);
            !program
                .type_reference_table
                .contains_type_reference(constant.declared_type)
        })
        .collect::<Vec<_>>();
    if pending.is_empty() {
        return Ok(());
    }
    let mut visiting = Vec::new();
    for &handle in &pending {
        let constant = program.tables.const_declarations.get(handle);
        if program
            .type_reference_table
            .contains_type_reference(constant.declared_type)
        {
            continue;
        }
        let symbol = constant.symbol;
        let span = constant.initializer_source_span;
        visiting.clear();
        if let Some(inferred) = infer_constant_handle(program, handle, &mut visiting)? {
            commit_inferred_type(program, handle, inferred);
        } else if require_complete {
            return Err(Diagnostic::error(format!(
                "constant `{}` has no type annotation and its initializer has no determined type: annotate the constant's type",
                program.symbols.display_path(symbol, "::"),
            ))
            .with_refusal_kind(TypingRefusalKind::ConstantTypeUndetermined)
            .with_source_span(span));
        }
    }
    if let Some(owners) = owners {
        for handle in pending {
            let constant = program.tables.const_declarations.get(handle);
            let inferred = constant.declared_type;
            if !program
                .type_reference_table
                .contains_type_reference(inferred)
            {
                continue;
            }
            owners.propagate_type_under(program, constant.symbol, inferred);
            if program.tables.machines.is_valid(constant.evaluation_entry) {
                let entry_symbol = program
                    .tables
                    .machines
                    .get(constant.evaluation_entry)
                    .symbol;
                owners.propagate_type_under(program, entry_symbol, inferred);
            }
        }
    }
    Ok(())
}

fn commit_inferred_type(
    program: &mut TypedTrees,
    handle: Handle<ConstDeclaration>,
    inferred: TypeReferenceHandle,
) {
    let entry = {
        let mut constant = program.tables.const_declarations.get_mut(handle);
        constant.declared_type = inferred;
        constant.evaluation_entry
    };
    if program.tables.machines.is_valid(entry) {
        let states = program.tables.machines.get(entry).states;
        if let Some(state_handle) = states.handles().next() {
            program
                .tables
                .machine_states
                .get_mut(state_handle)
                .return_type = inferred;
        }
    }
}

fn infer_constant_handle(
    program: &mut TypedTrees,
    handle: Handle<ConstDeclaration>,
    visiting: &mut Vec<symbols::SymbolHandle>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    let (
        constant_symbol,
        initializer_source_span,
        materialized_initializer,
        authored_initializer,
        evaluation_entry,
    ) = {
        let constant = program.tables.const_declarations.get(handle);
        if program
            .type_reference_table
            .contains_type_reference(constant.declared_type)
        {
            return Ok(Some(constant.declared_type));
        }
        (
            constant.symbol,
            constant.initializer_source_span,
            constant.materialized_initializer,
            constant.authored_initializer,
            constant.evaluation_entry,
        )
    };
    if visiting.contains(&constant_symbol) {
        return Err(Diagnostic::error(format!(
            "constant `{}` has a cyclic initializer dependency and no type annotation",
            program.symbols.display_path(constant_symbol, "::"),
        ))
        .with_refusal_kind(TypingRefusalKind::ConstantTypeUndetermined)
        .with_source_span(initializer_source_span));
    }
    let initializer = if program
        .expression_table
        .expression_is_valid(materialized_initializer)
    {
        materialized_initializer
    } else if program
        .expression_table
        .expression_is_valid(authored_initializer)
    {
        authored_initializer
    } else {
        return Ok(None);
    };
    let owner = if program.tables.machines.is_valid(evaluation_entry) {
        program.tables.machines.get(evaluation_entry).symbol
    } else {
        constant_symbol
    };
    visiting.push(constant_symbol);
    let result = infer_expression_type(program, owner, initializer, visiting);
    visiting.pop();
    let inferred = result?;
    if let Some(inferred) = inferred {
        commit_inferred_type(program, handle, inferred);
    }
    Ok(inferred)
}

fn ensure_builtin_type_reference(
    program: &mut TypedTrees,
    atom: symbols::BuiltinTypeAtom,
    domain: numerics::arithmetic::ArithmeticDomain,
) -> Option<TypeReferenceHandle> {
    let symbol = program.symbols.builtin_atom_symbol(atom)?;
    if let Some(existing) = program
        .type_reference_table
        .find_arithmetic_result_type_reference(symbol, domain)
    {
        return Some(existing);
    }
    let base_type = ensure_named_type_reference(program, symbol);
    if domain == numerics::arithmetic::ArithmeticDomain::Exact {
        return Some(base_type);
    }
    let constraints = program.type_reference_table.insert_constraints([
        crate::source_state::types::TypeConstraintNode::ArithmeticDomain(domain),
    ]);
    Some(program.type_reference_table.insert(
        crate::source_state::types::TypeReferenceNode::Constrained {
            base_type,
            constraints,
        },
    ))
}

fn ensure_named_type_reference(
    program: &mut TypedTrees,
    symbol: symbols::SymbolHandle,
) -> TypeReferenceHandle {
    if let Some(existing) = program
        .type_reference_table
        .find_named_type_reference(symbol)
    {
        return existing;
    }
    let name = crate::source_state::name::Identifier::generated(program.symbols.name(symbol));
    program
        .type_reference_table
        .insert(crate::source_state::types::TypeReferenceNode::Named { symbol, name })
}

#[derive(Default)]
struct ConstantTypeJoin {
    chosen: TypeReferenceHandle,
    chosen_identity: NormalizedTypeIdentity,
}

impl ConstantTypeJoin {
    fn accept(&mut self, program: &TypedTrees, candidate: TypeReferenceHandle) -> bool {
        if candidate == self.chosen {
            return candidate.is_valid();
        }
        if !program.contains_type_reference(candidate) {
            return false;
        }
        if !self.chosen.is_valid() {
            self.chosen = candidate;
            return true;
        }
        if !self.chosen_identity.is_valid() {
            self.chosen_identity = program.normalized_type_identity(self.chosen);
        }
        self.chosen_identity == program.normalized_type_identity(candidate)
    }
}

fn infer_expression_type(
    program: &mut TypedTrees,
    owner: symbols::SymbolHandle,
    expression: crate::source_state::expression::ExpressionHandle,
    visiting: &mut Vec<symbols::SymbolHandle>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    use crate::source_state::expression::{BinaryOperator, ExpressionNode, UnaryOperator};
    use crate::source_state::types::{FixedArrayLength, TypeReferenceNode};
    use numerics::arithmetic::ArithmeticDomain;
    use symbols::BuiltinTypeAtom;

    if !program.expression_table.expression_is_valid(expression) {
        return Ok(None);
    }
    let retained = program
        .expression_table
        .constructed_value_type_reference(expression);
    if program
        .type_reference_table
        .contains_type_reference(retained)
    {
        return Ok(Some(retained));
    }
    if let Some(reference) = program
        .declared_callable_expression_type_reference(expression)
        .map_err(|reason| {
            Diagnostic::error(reason)
                .with_refusal_kind(TypingRefusalKind::ConstantInitializerInvalid)
        })?
        && program
            .type_reference_table
            .contains_type_reference(reference)
    {
        return Ok(Some(reference));
    }
    match program.expression_table.expression(expression) {
        ExpressionNode::Integer(literal) => {
            let landing = literal.landing();
            Ok(landing.and_then(|landing| {
                ensure_builtin_type_reference(
                    program,
                    crate::source_state::types::builtin_type_atom(landing.landed_type),
                    landing.domain,
                )
            }))
        }
        ExpressionNode::Float(literal) => {
            let format = literal.landing();
            Ok(format.and_then(|format| {
                ensure_builtin_type_reference(
                    program,
                    crate::types::typing_queries::float_literal_atom(format),
                    ArithmeticDomain::Exact,
                )
            }))
        }
        ExpressionNode::UndeterminedNaN(format) => {
            let format = *format;
            Ok(ensure_builtin_type_reference(
                program,
                crate::types::typing_queries::float_literal_atom(format),
                ArithmeticDomain::Exact,
            ))
        }
        ExpressionNode::Boolean(_) => Ok(ensure_builtin_type_reference(
            program,
            BuiltinTypeAtom::Bool,
            ArithmeticDomain::Exact,
        )),
        ExpressionNode::Name(path) => {
            let path_symbol = path.symbol;
            let path_head_symbol = path.head_symbol;
            let resolved_symbol = path.resolved_symbol();
            let is_const_symbol = |symbol: symbols::SymbolHandle| {
                symbol.is_valid()
                    && program.symbols.symbols().nodes().is_valid(symbol)
                    && program.symbols.get(symbol).kind == SymbolKind::Const
            };
            let by_symbol = is_const_symbol(path_symbol)
                .then(|| program.const_declaration_by_symbol(path_symbol))
                .flatten();
            let by_head = (path_head_symbol != path_symbol && is_const_symbol(path_head_symbol))
                .then(|| program.const_declaration_by_symbol(path_head_symbol))
                .flatten();
            match (by_symbol, by_head) {
                (Some(decl), None) | (None, Some(decl))
                    if program
                        .type_reference_table
                        .contains_type_reference(decl.declared_type) =>
                {
                    return Ok(Some(decl.declared_type));
                }
                (Some(_), _) | (_, Some(_)) => {
                    if let Some(target_handle) =
                        program.roots.const_declarations.handles().find(|&handle| {
                            let decl = program.tables.const_declarations.get(handle);
                            (path_symbol.is_valid() && decl.symbol == path_symbol)
                                || (path_head_symbol.is_valid() && decl.symbol == path_head_symbol)
                        })
                    {
                        return infer_constant_handle(program, target_handle, visiting);
                    }
                }
                (None, None) => {}
            }
            if let Some(symbol) = resolved_symbol
                && program.symbols.symbols().nodes().is_valid(symbol)
                && program.symbols.get(symbol).kind == SymbolKind::Variant
            {
                let parent = program.symbols.get(symbol).parent;
                if let Some(data) = program.unique_data_definition_by_symbol(parent)
                    && program.data_type_parameters(data).is_empty()
                    && data.generic_instance.is_none()
                {
                    return Ok(Some(ensure_named_type_reference(program, parent)));
                }
            }
            Ok(crate::types::typing_queries::declared_expression_type(
                program, owner, expression,
            ))
        }
        ExpressionNode::Call(call) => {
            let is_layout_query = language_core::data_layout_queries::is_data_layout_query_spelling(
                call.target.as_str(),
                call.target_symbol.is_valid(),
                call.receiver.is_valid(),
            );
            let target_symbol = call.target_symbol;
            if is_layout_query {
                return Ok(ensure_builtin_type_reference(
                    program,
                    BuiltinTypeAtom::U64,
                    ArithmeticDomain::Exact,
                ));
            }
            if let Some(result) =
                crate::types::typing_queries::declared_expression_type(program, owner, expression)
            {
                return Ok(Some(result));
            }
            if target_symbol.is_valid()
                && program.symbols.symbols().nodes().is_valid(target_symbol)
                && let Some(result) = match program.symbols.get(target_symbol).kind {
                    SymbolKind::State => program
                        .state_by_symbol(target_symbol)
                        .map(|state| state.return_type),
                    SymbolKind::Machine => {
                        program
                            .machine_by_symbol(target_symbol)
                            .and_then(|machine| {
                                program
                                    .machine_states(machine)
                                    .first()
                                    .map(|state| state.return_type)
                            })
                    }
                    _ => None,
                }
                .filter(|reference| {
                    program
                        .type_reference_table
                        .contains_type_reference(*reference)
                })
            {
                return Ok(Some(result));
            }
            Ok(None)
        }
        ExpressionNode::Unary(unary) => {
            let operator = unary.operator;
            let unary_operand = unary.operand;
            let Some(operand) = infer_expression_type(program, owner, unary_operand, visiting)?
            else {
                return Ok(None);
            };
            match operator {
                UnaryOperator::LogicalNot => Ok(ensure_builtin_type_reference(
                    program,
                    BuiltinTypeAtom::Bool,
                    ArithmeticDomain::Exact,
                )),
                UnaryOperator::BitwiseNot => Ok(
                    crate::source_state::operator::core_integer_operand(program, operand)
                        .map(|_| operand),
                ),
                UnaryOperator::Dereference => {
                    let bare = program
                        .type_reference_table
                        .unconstrained_type_reference(operand);
                    match program.type_reference_table.type_reference(bare) {
                        TypeReferenceNode::Reference { referee, .. } => Ok(Some(*referee)),
                        _ => Ok(None),
                    }
                }
            }
        }
        ExpressionNode::Binary(binary) => {
            let operator = binary.operator;
            let policy = binary.policy;
            let left_expression = binary.left;
            let right_expression = binary.right;
            let left = if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                program,
                left_expression,
            ) {
                None
            } else {
                infer_expression_type(program, owner, left_expression, visiting)?
            };
            let right = if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                program,
                right_expression,
            ) {
                None
            } else {
                infer_expression_type(program, owner, right_expression, visiting)?
            };
            if operator.is_arithmetic() {
                if left.is_none() && right.is_none() {
                    return Ok(None);
                }
                if let Some(result) = crate::types::typing_queries::declared_expression_type(
                    program, owner, expression,
                ) {
                    return Ok(Some(result));
                }
                if let Some(result) = crate::source_state::operator::core_integer_result(
                    program, operator, policy, left, right,
                ) {
                    return Ok(Some(result));
                }
                let mut chosen: Option<symbols::SymbolHandle> = None;
                let mut chosen_ref = None;
                for reference in [left, right].into_iter().flatten() {
                    let TypeReferenceNode::Named { symbol, .. } =
                        program.type_reference_table.type_reference(reference)
                    else {
                        return Ok(None);
                    };
                    if program.symbols.get(*symbol).kind != SymbolKind::BuiltinType
                        || chosen.is_some_and(|earlier| earlier != *symbol)
                    {
                        return Ok(None);
                    }
                    chosen = Some(*symbol);
                    chosen_ref = Some(reference);
                }
                return Ok(chosen_ref);
            }
            match operator {
                BinaryOperator::Equal
                | BinaryOperator::NotEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::And
                | BinaryOperator::Or
                | BinaryOperator::CaseMembership => {
                    if left.is_none() && right.is_none() {
                        return Ok(None);
                    }
                    Ok(ensure_builtin_type_reference(
                        program,
                        BuiltinTypeAtom::Bool,
                        ArithmeticDomain::Exact,
                    ))
                }
                _ => Ok(None),
            }
        }
        ExpressionNode::Cast(cast) => {
            let result_type = cast.result_type;
            let form = cast.form;
            let empty_semantic_domain = cast.semantic_domain.is_empty();
            let target_type = cast.target_type;
            let domain = cast.domain;
            if program
                .type_reference_table
                .contains_type_reference(result_type)
            {
                return Ok(Some(result_type));
            }
            if form == language_core::CastForm::Value
                && empty_semantic_domain
                && program
                    .type_reference_table
                    .contains_type_reference(target_type)
            {
                if domain == ArithmeticDomain::Exact {
                    return Ok(Some(target_type));
                }
                if let TypeReferenceNode::Named { symbol, .. } =
                    program.type_reference_table.type_reference(target_type)
                {
                    let symbol = *symbol;
                    if let Some(atom) = program.symbols.builtin_type_atom(symbol) {
                        return Ok(ensure_builtin_type_reference(program, atom, domain));
                    }
                }
            }
            Ok(None)
        }
        ExpressionNode::StructLiteral(literal) => {
            let application_type = literal.application_type;
            let type_symbol = literal.type_symbol;
            if program
                .type_reference_table
                .contains_type_reference(application_type)
            {
                return Ok(Some(application_type));
            }
            if type_symbol.is_valid()
                && program.symbols.symbols().nodes().is_valid(type_symbol)
                && program.symbols.get(type_symbol).kind == SymbolKind::Data
                && let Some(data) = program.unique_data_definition_by_symbol(type_symbol)
                && program.data_type_parameters(data).is_empty()
                && data.generic_instance.is_none()
            {
                return Ok(Some(ensure_named_type_reference(program, type_symbol)));
            }
            Ok(None)
        }
        ExpressionNode::ArrayLiteral(elements) => {
            let elements = *elements;
            if program
                .expression_table
                .expression_handles(elements)
                .is_empty()
            {
                return Ok(None);
            }
            let mut element_types = ConstantTypeJoin::default();
            for element_index in 0..elements.count() {
                let element = program
                    .expression_table
                    .expression_handle_at_offset(elements, element_index);
                if crate::source_state::closed_numeric::has_anonymous_numeric_results(
                    program, element,
                ) {
                    continue;
                }
                if let Some(candidate) = infer_expression_type(program, owner, element, visiting)?
                    && !element_types.accept(program, candidate)
                {
                    return Ok(None);
                }
            }
            if !element_types.chosen.is_valid() {
                return Ok(None);
            }
            let array_type = program
                .type_reference_table
                .insert(TypeReferenceNode::FixedArray {
                    element_type: element_types.chosen,
                    length: FixedArrayLength::Literal(elements.len()),
                });
            Ok(Some(array_type))
        }
        ExpressionNode::Member(member) => {
            let receiver_expression = member.receiver;
            let selection = member.selection;
            let Some(receiver) =
                infer_expression_type(program, owner, receiver_expression, visiting)?
            else {
                return Ok(None);
            };
            Ok(crate::types::typing_queries::selected_member_value_type(
                program, receiver, selection,
            ))
        }
        ExpressionNode::Indexed(indexed) => {
            let collection_expression = indexed.collection;
            let index_expression = indexed.index;
            if matches!(
                program.expression_table.expression(index_expression),
                ExpressionNode::Range(_)
            ) {
                return Ok(None);
            }
            let Some(collection) =
                infer_expression_type(program, owner, collection_expression, visiting)?
            else {
                return Ok(None);
            };
            Ok(crate::types::typing_queries::collection_element_type(program, collection).ok())
        }
        ExpressionNode::Match(dispatch) => {
            let arms = dispatch.arms;
            let arm_count = program.expression_table.match_arms(arms).len();
            let mut arm_types = ConstantTypeJoin::default();
            for arm_index in 0..arm_count {
                let value = program.expression_table.match_arms(arms)[arm_index].value;
                let Some(candidate) = infer_expression_type(program, owner, value, visiting)?
                else {
                    return Ok(None);
                };
                if !arm_types.accept(program, candidate) {
                    return Ok(None);
                }
            }
            Ok(arm_types.chosen.is_valid().then_some(arm_types.chosen))
        }
        _ => Ok(crate::types::typing_queries::declared_expression_type(
            program, owner, expression,
        )),
    }
}

#[cfg(test)]
mod tests {
    use crate::source_state::types::{FixedArrayLength, PrimitiveType, TypeReferenceNode};

    fn typed_constant_type(
        source: &str,
        name: &str,
    ) -> (
        crate::source_state::TypedTrees,
        crate::source_state::types::TypeReferenceHandle,
    ) {
        let resolved = crate::resolve_fixture(source);
        let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
        let declaration = program
            .const_declarations()
            .iter()
            .find(|decl| program.symbols.name(decl.symbol) == name)
            .unwrap_or_else(|| panic!("constant `{name}` not found"));
        let declared_type = declaration.declared_type;
        (program, declared_type)
    }

    #[test]
    fn infers_constant_types_from_calls_other_constants_and_typed_operands() {
        let source = "
            machine flag() -> bool { true }
            const first = second;
            const second = flag();
            const mask = 2u8 + 3;
            const flipped = 3 + 2u8;
            const ordered = 2u8 < 3;
            machine main() -> u8 {
                let ready: bool = first;
                let ok: bool = ordered;
                match ready && ok {
                    true -> mask + flipped,
                    false -> 0u8
                }
            }
        ";
        let resolved = crate::resolve_fixture(source);
        let program = crate::lower_symbol_resolved_trees(&resolved).unwrap();
        for (name, expected) in [
            ("first", PrimitiveType::Bool),
            ("second", PrimitiveType::Bool),
            ("mask", PrimitiveType::U8),
            ("flipped", PrimitiveType::U8),
            ("ordered", PrimitiveType::Bool),
        ] {
            let declaration = program
                .const_declarations()
                .iter()
                .find(|decl| program.symbols.name(decl.symbol) == name)
                .unwrap_or_else(|| panic!("constant `{name}` not found"));
            assert_eq!(
                program.primitive_type_reference(declaration.declared_type),
                Some(expected),
                "{name}"
            );
            assert!(
                program
                    .tables
                    .machines
                    .is_valid(declaration.evaluation_entry),
                "{name} keeps its evaluation entry"
            );
            let entry = program.tables.machines.get(declaration.evaluation_entry);
            let state = program.machine_states(entry).first().unwrap();
            assert_eq!(state.return_type, declaration.declared_type, "{name}");
        }
    }

    #[test]
    fn infers_constant_types_from_domain_casts_records_and_arrays() {
        let source = "
            domain u32::Metres requires self > 0;
            data Pair [copy] { left: u8; right: u8; }
            const span = 5u32 as +Metres;
            const copy_span = span;
            const pair = Pair { left: 1, right: 2 };
            const bytes = [1, 2u8, 3];
            machine main() -> u8 { pair.left + bytes[0] }
        ";
        let (program, span_type) = typed_constant_type(source, "span");
        assert!(
            matches!(
                program.type_reference_table.type_reference(span_type),
                TypeReferenceNode::Constrained { .. }
            ),
            "expected domain-qualified type for `span`"
        );
        let copy_span = program
            .const_declarations()
            .iter()
            .find(|decl| program.symbols.name(decl.symbol) == "copy_span")
            .unwrap();
        assert_eq!(
            program.normalized_type_identity(copy_span.declared_type),
            program.normalized_type_identity(span_type)
        );
        let pair = program
            .const_declarations()
            .iter()
            .find(|decl| program.symbols.name(decl.symbol) == "pair")
            .unwrap();
        assert!(matches!(
            program.type_reference_table.type_reference(pair.declared_type),
            TypeReferenceNode::Named { name, .. } if name.as_str() == "Pair"
        ));
        let bytes = program
            .const_declarations()
            .iter()
            .find(|decl| program.symbols.name(decl.symbol) == "bytes")
            .unwrap();
        match program
            .type_reference_table
            .type_reference(bytes.declared_type)
        {
            TypeReferenceNode::FixedArray {
                element_type,
                length: FixedArrayLength::Literal(3),
            } => {
                assert_eq!(
                    program.primitive_type_reference(*element_type),
                    Some(PrimitiveType::U8)
                );
            }
            other => panic!("expected [u8; 3], found {other:?}"),
        }
    }

    #[test]
    fn constant_type_join_keeps_the_first_handle_and_normalizes_only_distinct_handles() {
        let mut program = crate::source_state::TypedTrees::default();
        let first = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let equivalent = program.type_reference_table.insert(TypeReferenceNode::Unit);
        let array = program
            .type_reference_table
            .insert(TypeReferenceNode::FixedArray {
                element_type: first,
                length: FixedArrayLength::Literal(1),
            });
        let mut joined = super::ConstantTypeJoin::default();
        let stale = arena::Handle::from_parts(first.arena_index(), first.generation() + 1);
        assert!(!joined.accept(&program, stale));
        assert!(!joined.accept(&program, Default::default()));
        assert!(joined.accept(&program, first));
        assert!(joined.accept(&program, first));
        assert!(!joined.chosen_identity.is_valid());
        assert!(joined.accept(&program, equivalent));
        assert!(joined.chosen_identity.is_valid());
        assert_eq!(joined.chosen, first);
        assert!(!joined.accept(&program, Default::default()));
        assert!(!joined.accept(&program, array));
    }

    #[test]
    fn refuses_cyclic_and_undetermined_unannotated_constants() {
        for (source, expected) in [
            (
                "const first = second; const second = first; machine main() -> u8 { 0u8 }",
                diagnostics::TypingRefusalKind::ConstantInitializerInvalid,
            ),
            (
                "const bad = 2u8 + 3u16; machine main() -> u8 { 0u8 }",
                diagnostics::TypingRefusalKind::ConstantTypeUndetermined,
            ),
            (
                "const bad = [1, 2]; machine main() -> u8 { 0u8 }",
                diagnostics::TypingRefusalKind::ConstantTypeUndetermined,
            ),
            (
                "const bad = [1u8, 2u16]; machine main() -> u8 { 0u8 }",
                diagnostics::TypingRefusalKind::ConstantTypeUndetermined,
            ),
            (
                "const bad = match true { true -> 1u8, false -> 2u16 }; machine main() -> u8 { 0u8 }",
                diagnostics::TypingRefusalKind::ConstantTypeUndetermined,
            ),
            (
                "const bad = match true { true -> 1u8, false -> 2 }; machine main() -> u8 { 0u8 }",
                diagnostics::TypingRefusalKind::ConstantTypeUndetermined,
            ),
        ] {
            let resolved = crate::resolve_fixture(source);
            let error = crate::lower_symbol_resolved_trees(&resolved)
                .expect_err(&format!("expected refusal for: {source}"));
            assert_eq!(
                error.refusal_kind,
                Some(diagnostics::RefusalKind::Typing(expected)),
                "{source}: got `{}`",
                error.message
            );
            assert!(error.source_span.is_some(), "{source}");
        }
    }
}
