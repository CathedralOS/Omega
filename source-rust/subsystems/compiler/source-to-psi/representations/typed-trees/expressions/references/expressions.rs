//! Type-reference, expression, call, pattern, and statement reference walks.

use super::*;

pub fn visit_type_reference(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    type_reference: TypeReferenceHandle,
) {
    visit_type_reference_with_described_head(program, retained, type_reference, None);
}

pub(super) fn visit_type_reference_with_described_head<R: TypedReferences>(
    program: &TypedTrees,
    retained: &mut R,
    type_reference: TypeReferenceHandle,
    described: Option<SymbolHandle>,
) {
    if !type_reference.is_valid()
        || (described.is_none() && !retained.type_reference(type_reference))
    {
        return;
    }
    visit_type_reference_children(program, retained, type_reference, described);
}

pub(super) fn visit_type_reference_children<R: TypedReferences>(
    program: &TypedTrees,
    retained: &mut R,
    type_reference: TypeReferenceHandle,
    described: Option<SymbolHandle>,
) {
    let name = |retained: &mut R, symbol| {
        if described == Some(symbol) {
            retained.declaration_description_dependency(symbol);
        } else {
            visit_type_name(program, retained, type_reference, symbol);
        }
    };
    retained.applied_data_members(program, type_reference);
    let extent_argument = program
        .type_reference_table
        .array_extent_argument(type_reference);
    if extent_argument.is_valid() {
        visit_type_reference(program, retained, extent_argument);
    }
    for application in program
        .type_reference_table
        .type_alias_applications(type_reference)
    {
        retained.declaration_description_dependency(application.declaration);
        if retained.type_alias_application(program, application) {
            for argument in program.type_reference_handles(application.arguments) {
                visit_type_reference(program, retained, *argument);
            }
        }
    }
    for origin in program
        .type_reference_table
        .constant_origins(type_reference)
        .into_iter()
        .flatten()
    {
        visit_symbol(retained, origin.declaration);
    }
    match program.type_reference_table.type_reference(type_reference) {
        TypeReferenceNode::Callable { contract } => {
            if retained.callable_contract(*contract) {
                visit_signature(
                    program,
                    retained,
                    &program.runtime_callable_contracts.get(*contract).signature,
                );
            }
        }
        TypeReferenceNode::Reference { referee, .. } => {
            visit_type_reference(program, retained, *referee);
        }
        TypeReferenceNode::Constrained {
            base_type,
            constraints,
        } => {
            visit_type_reference(program, retained, *base_type);
            for constraint in program.type_reference_table.constraints(*constraints) {
                match constraint {
                    crate::source_state::types::TypeConstraintNode::Domain(domain) => {
                        if let Some(input) = domain.product_input.as_deref() {
                            retained.product_type_input(*input, domain.symbol);
                        } else {
                            visit_symbol(retained, domain.symbol);
                        }
                        for argument in &domain.arguments {
                            visit_type_reference(program, retained, *argument);
                        }
                    }
                    crate::source_state::types::TypeConstraintNode::Named(_)
                    | crate::source_state::types::TypeConstraintNode::ArithmeticDomain(_) => {}
                }
            }
        }
        TypeReferenceNode::FixedArray {
            element_type,
            length,
        } => {
            visit_type_reference(program, retained, *element_type);
            match length {
                FixedArrayLength::ConstParameter { symbol, .. } => {
                    visit_symbol(retained, *symbol);
                }
                FixedArrayLength::ConstCall { machine, .. } => visit_symbol(retained, *machine),
                FixedArrayLength::Expression(value) => {
                    visit_type_reference(program, retained, *value)
                }
                FixedArrayLength::Literal(_) => {}
            }
        }
        TypeReferenceNode::Slice { element_type } => {
            visit_type_reference(program, retained, *element_type);
        }
        TypeReferenceNode::Generic {
            base_symbol,
            arguments,
            lifetime_arguments,
            ..
        } => {
            name(retained, *base_symbol);
            let arguments = program.type_reference_handles(*arguments);
            // A universe level may use the same syntax node as a computed
            // type. Only its edge from the exact sort makes it a level.
            if !retained.visit_proof_operands()
                && arguments.len() == 1
                && lifetime_arguments.is_empty()
                && program
                    .symbols
                    .universe_sort_for_symbol(*base_symbol)
                    .is_some()
            {
                return;
            }
            for argument in arguments {
                visit_type_reference(program, retained, *argument);
            }
        }
        TypeReferenceNode::ConstExpression(expression) => {
            if retained.type_expression(*expression) {
                visit_expression(program, retained, *expression);
            }
        }
        // A checked const argument (an integer, or the canonical value of a
        // record constant such as `Sizes::SIZE`) is a value, not a
        // declaration. Its constant origins were visited above; every present
        // coordinate and unresolved ordinary name must still reach the
        // receiving visitor.
        TypeReferenceNode::Named { symbol, .. }
            if *symbol == SymbolHandle::invalid()
                && (program
                    .static_const_literal_from_type_reference(type_reference)
                    .is_some()
                    || crate::source_state::canonical_const_argument_value(
                        program,
                        type_reference,
                    )
                    .is_some()) => {}
        TypeReferenceNode::Named { symbol, .. } => {
            name(retained, *symbol);
        }
        TypeReferenceNode::Unit => {}
    }
}

pub fn visit_expression(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    expression: ExpressionHandle,
) {
    if !expression.is_valid() || !retained.expression(expression) {
        return;
    }
    visit_expression_children(program, retained, expression);
}

pub(super) fn visit_expression_children(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    expression: ExpressionHandle,
) {
    if retained.derived_declaration_references() {
        visit_type_reference(
            program,
            retained,
            program
                .expression_table
                .constructed_value_type_reference(expression),
        );
        visit_type_reference(
            program,
            retained,
            program
                .expression_table
                .construction_required_type_reference(expression),
        );
    }
    let authored = program.expression_table.materialization_source(expression);
    if authored.is_valid() && retained.type_expression(authored) {
        visit_expression(program, retained, authored);
    }
    for occurrence in program
        .expression_table
        .authored_selection_occurrences(expression)
    {
        visit_authored_selection(program, retained, occurrence);
    }
    match program.expression_table.expression(expression) {
        ExpressionNode::MachineValue(value) => {
            retained.machine_value_dependencies(program, value);
        }
        ExpressionNode::Block(block) => {
            for statement in program.statement_table.statements(block.statements) {
                visit_statement(program, retained, statement);
            }
            visit_expression(program, retained, block.tail);
        }
        ExpressionNode::Match(match_expression) => {
            for subject in program
                .expression_table
                .match_subject_values(*match_expression)
            {
                visit_expression(program, retained, subject);
            }
            for arm in program.expression_table.match_arms(match_expression.arms) {
                visit_match_arm(program, retained, arm);
            }
        }
        ExpressionNode::SavedSubject(saved) => {
            visit_expression(
                program,
                retained,
                program
                    .expression_table
                    .value_capture(saved.capture)
                    .subject,
            );
            visit_expression(program, retained, saved.pattern_head);
        }
        ExpressionNode::ArrayLiteral(elements) => {
            for element in program.expression_table.expression_handles(*elements) {
                visit_expression(program, retained, *element);
            }
        }
        ExpressionNode::Atomic(atomic) => {
            for input in atomic.inputs() {
                visit_expression(program, retained, input);
            }
            visit_expression(program, retained, atomic.result);
        }
        ExpressionNode::Binary(binary) => {
            visit_expression(program, retained, binary.left);
            visit_expression(program, retained, binary.right);
        }
        ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::String(_) => {}
        ExpressionNode::Cast(cast) => {
            visit_expression(program, retained, cast.value);
            visit_type_reference(program, retained, cast.target_type);
            if retained.derived_declaration_references() {
                visit_type_reference(program, retained, cast.result_type);
                visit_type_reference(program, retained, cast.operand_type);
                visit_type_reference(program, retained, cast.recast_storage_type);
            }
            if retained.derived_declaration_references()
                && let Some(plan) = program.expression_table.resolved_domain_cast(expression)
            {
                visit_type_reference(program, retained, plan.input_type);
                visit_type_reference(program, retained, plan.result_type);
                for entry in plan.added_domains.iter().chain(&plan.removed_domains) {
                    visit_symbol(retained, entry.symbol);
                    for argument in program.type_reference_handles(entry.arguments) {
                        visit_type_reference(program, retained, *argument);
                    }
                }
            }
            // Intrinsic conversions, recasts and builtin policy entries may
            // omit a named domain. Every nonempty coordinate still reaches
            // authentication; an Exact entry with no domain reports that
            // missing coordinate instead of silently losing the dependency.
            if cast.semantic_domain_symbol != SymbolHandle::invalid()
                || !cast.semantic_domain.is_empty()
                || !cast.semantic_domain_arguments.is_empty()
                || cast.semantic_domain_id != semantic_vocabulary::SemanticDomainId::NULL
                || (cast.form.entry().is_some()
                    && cast.domain == numerics::arithmetic::ArithmeticDomain::Exact)
            {
                visit_symbol(retained, cast.semantic_domain_symbol);
            }
            for argument in program.type_reference_handles(cast.semantic_domain_arguments) {
                visit_type_reference(program, retained, *argument);
            }
        }
        ExpressionNode::Call(call) => {
            visit_call_expression(program, retained, expression, call);
        }
        ExpressionNode::Indexed(indexed) => {
            visit_expression(program, retained, indexed.collection);
            visit_expression(program, retained, indexed.index);
        }
        ExpressionNode::Member(member) => {
            visit_expression(program, retained, member.receiver);
            match member.selection {
                crate::source_state::expression::MemberSelection::Field(symbol) => {
                    visit_symbol(retained, symbol)
                }
                crate::source_state::expression::MemberSelection::Unresolved => {
                    visit_symbol(retained, SymbolHandle::invalid())
                }
                crate::source_state::expression::MemberSelection::CollectionMeasure(_) => {}
            }
        }
        ExpressionNode::Borrow(borrow) => {
            visit_expression(program, retained, borrow.target);
        }
        ExpressionNode::Name(path) => {
            visit_name_path(program, retained, path);
        }
        ExpressionNode::Range(range) => {
            visit_expression(program, retained, range.start);
            visit_expression(program, retained, range.end);
        }
        ExpressionNode::StructLiteral(literal) => {
            visit_type_reference(program, retained, literal.application_type);
            if let Some(package) = &literal.package {
                for witness in &package.witnesses {
                    visit_type_reference(program, retained, *witness);
                }
                for field in &package.fields {
                    visit_symbol(retained, field.symbol);
                    visit_type_reference(program, retained, field.ty);
                }
            }

            visit_symbol(retained, literal.type_symbol);
            if let Some(case_symbol) = literal.case_symbol {
                visit_symbol(retained, case_symbol);
            }
            for field in program.expression_table.struct_fields(literal.fields) {
                visit_expression(program, retained, field.value);
            }
        }
        ExpressionNode::Unary(unary) => {
            visit_expression(program, retained, unary.operand);
        }
        ExpressionNode::TypeExpression(type_reference)
        | ExpressionNode::ZeroValue(type_reference) => {
            visit_type_reference(program, retained, *type_reference);
        }
    }
    retained.leave_expression(expression);
}

pub(super) fn visit_match_arm(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    arm: &TableMatchArm,
) {
    for &component in program.expression_table.match_patterns(arm.patterns) {
        visit_match_pattern(program, retained, component);
    }
    visit_expression(program, retained, arm.guard);
    visit_expression(program, retained, arm.value);
}

pub(super) fn visit_match_pattern(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    pattern: crate::source_state::expression::MatchPattern,
) {
    for expression in program.expression_table.match_pattern_dependencies(pattern) {
        visit_expression(program, retained, expression);
    }
    if let crate::source_state::expression::MatchPattern::Destructure(pattern) = pattern {
        visit_type_reference(program, retained, pattern.application_type);
        for field in program.expression_table.match_fields(pattern.fields) {
            visit_symbol(retained, field.field_symbol);
        }
    }
}

pub(super) fn visit_name_path(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    path: &TableNamePath,
) {
    let absent = SymbolHandle::invalid();
    // An applied declaration path stores its head and member coordinates in
    // the static application. Its plain name slots can all be absent.
    if path.reserved_result_of == absent
        && path.head_symbol == absent
        && path.symbol == absent
        && program
            .expression_table
            .name_path_member_symbols(path.member_symbols)
            .iter()
            .all(|member| *member == absent)
        && let Some(argument) = program
            .expression_table
            .static_member(path.static_application)
        && program.symbols.symbols().nodes().is_valid(argument.symbol)
    {
        visit_described_argument(program, retained, argument);
        return;
    }
    if path.reserved_result_of != absent {
        // A reserved result is identified by its contract owner. Its ordinary
        // name slots are absent; every coordinate actually present still counts.
        visit_symbol(retained, path.reserved_result_of);
        for symbol in [path.head_symbol, path.symbol] {
            if symbol != absent {
                visit_symbol(retained, symbol);
            }
        }
    } else {
        visit_symbol(retained, path.head_symbol);
        visit_symbol(retained, path.symbol);
    }
    let members = program
        .expression_table
        .name_path_member_symbols(path.member_symbols);
    let first_declaration = if path.reserved_result_of != absent {
        usize::from(members.first() == Some(&absent))
    } else {
        // A file or package prefix selects the head declaration. Only the
        // empty slots before that exact head belong to the import prefix.
        members
            .iter()
            .position(|member| *member != absent)
            .filter(|&index| members[index] == path.head_symbol)
            .unwrap_or(0)
    };
    for member in &members[first_declaration..] {
        visit_symbol(retained, *member);
    }
    if let Some(argument) = program
        .expression_table
        .static_member(path.static_application)
    {
        visit_described_argument(program, retained, argument);
    }
}

pub(super) fn visit_described_argument(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    argument: &StaticMachineArgument,
) {
    // Literal and type-only operands have no declaration of their own.
    // Their type and application still carry the actual dependencies.
    if argument.symbol != SymbolHandle::invalid() {
        retained.declaration_description_dependency(argument.symbol);
    }
    retained.described_type(program, argument.type_reference, argument.symbol);
    if let Some(application) = &argument.application {
        for nested in &application.arguments {
            // The kernel reads the expression inside a strict type former. Its
            // carrier and arguments can still contain ordinary evaluation requests.
            if !retained.visit_proof_operands()
                && application.arguments.len() == 1
                && application.lifetime_arguments.is_empty()
                && program.symbols.symbols().nodes().is_valid(argument.symbol)
                && matches!(
                    program
                        .symbols
                        .fixed_core_declaration_for_symbol(argument.symbol),
                    Some(
                        symbols::FixedCoreDeclaration::Box | symbols::FixedCoreDeclaration::Squash
                    )
                )
                && program
                    .type_reference_table
                    .contains_type_reference(nested.type_reference)
                && let TypeReferenceNode::ConstExpression(expression) =
                    program.type_reference_node(nested.type_reference)
            {
                visit_expression(program, retained, *expression);
                continue;
            }
            visit_described_argument(program, retained, nested);
        }
        if let Some(member) = program.expression_table.static_member(application.member) {
            visit_described_argument(program, retained, member);
        }
    }
}

pub(super) fn visit_static_requirement_dispatch(
    retained: &mut impl TypedReferences,
    dispatch: &crate::source_state::StaticRequirementDispatch,
) {
    visit_symbol(retained, dispatch.realization_machine);
    visit_symbol(retained, dispatch.realization_state);
    visit_symbol(retained, dispatch.requirement);
    visit_symbol(retained, dispatch.declaring_trait);
}

pub(super) fn visit_interrupt_registration(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    installation: &crate::source_state::expression::InstalledInterruptOperationRequest,
) {
    visit_symbol(retained, installation.registrar_trait);
    if retained.derived_declaration_references()
        && let Some(registrar) = installation.prepared.as_deref()
    {
        visit_callable_symbol(program, retained, registrar.target);
        visit_static_machine_bindings(program, retained, registrar.application);
        registrar
            .receiving_scope
            .visit_references(program, retained);
    }
    visit_static_argument(program, retained, &installation.registrar);
    visit_static_argument(program, retained, &installation.timer_slot);
}

pub(super) fn visit_call_expression(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    expression: ExpressionHandle,
    call: &TableCallExpression,
) {
    if let Some(binding) = call.runtime_call {
        visit_expression(program, retained, binding.callee);
        if binding.contract.is_valid() && retained.callable_contract(binding.contract) {
            visit_signature(
                program,
                retained,
                &program
                    .runtime_callable_contracts
                    .get(binding.contract)
                    .signature,
            );
        }
    }
    // Every nominal target is a dependency, including the declaration that
    // supplies a byte predicate. Computed calls and layout queries can omit
    // the target. All other missing or malformed handles reach admission.
    if call.target_symbol != SymbolHandle::invalid()
        || (call.runtime_call.is_none() && call.layout_query.is_none())
    {
        visit_callable_symbol(program, retained, call.target_symbol);
    }
    if retained.collects_symbols() {
        if !call.target_symbol.is_valid() {
            for operator in
                crate::source_state::operator::named_expression_call_candidates(program, call)
            {
                visit_symbol(retained, operator.symbol);
            }
        }
        // Overload selection runs after the walk, so the walk keeps every
        // member of a named machine family the call may select.
        if let Some(path) =
            crate::source_state::operator::named_expression_call_family_path(program, call)
        {
            let reference = program.expression_table.source_span(expression);
            for member in
                crate::source_state::operator::named_call_family_members(program, &path, reference)
            {
                visit_symbol(retained, member);
            }
        }
    }
    if call.static_machine_parameter.is_valid() {
        visit_symbol(retained, call.static_machine_parameter);
    }
    if call.authored_machine_application.is_valid() {
        visit_symbol(
            retained,
            program
                .static_machine_application(call.authored_machine_application)
                .registration_operation,
        );
    }
    visit_expression(program, retained, call.receiver);
    if call.requirement_application.is_valid() {
        visit_type_reference(program, retained, call.requirement_application);
    }
    match program
        .expression_table
        .build_selection_request(call.build_selection)
    {
        Some(BuildSelectionRequest::ProviderReadiness(request)) => {
            visit_type_reference(program, retained, request.requirement)
        }
        Some(BuildSelectionRequest::Service { requirement, .. }) => {
            visit_type_reference(program, retained, *requirement)
        }
        _ => {}
    }
    if let Some(dispatch) = &call.static_requirement_dispatch {
        visit_static_requirement_dispatch(retained, dispatch);
    }
    if retained.call_arguments(program, StaticArgumentCall::Expression(expression, call)) {
        for argument in StaticArgumentCall::Expression(expression, call).arguments(program) {
            visit_static_argument(program, retained, argument);
        }
        visit_static_machine_bindings(program, retained, call.authored_machine_application);
    }
    if let Some(quotient) = &call.quotient_operation {
        visit_static_argument(program, retained, &quotient.representative_operation);
        for theorem in quotient.theorem_evidence.iter() {
            visit_static_argument(program, retained, &theorem.application);
        }
    }
    if let Some(installation) = &call.installed_interrupt_operation {
        visit_interrupt_registration(program, retained, installation);
    }
    if let Some(layout) = &call.private_layout_operation {
        visit_static_argument(program, retained, &layout.selected_slot);
    }
    if let Some(query) = &call.native_code_layout {
        visit_static_argument(program, retained, &query.operand);
    }
    if let Some(operand) = call
        .layout_query
        .as_ref()
        .and_then(|query| query.type_operand())
    {
        visit_static_argument(program, retained, operand);
    }
    for &argument in program.expression_table.expression_handles(call.arguments) {
        retained.call_operand(
            program,
            StaticArgumentCall::Expression(expression, call),
            argument,
        );
    }
}

pub(super) fn visit_conformance(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    conformance: &TraitConformance,
) {
    visit_symbol(retained, conformance.symbol);
    visit_symbol(retained, conformance.requirement_symbol);
    visit_expression(program, retained, conformance.via_expression);
    for argument in program.type_reference_handles(conformance.arguments) {
        visit_type_reference(program, retained, *argument);
    }
}

pub(super) fn visit_statement(
    program: &TypedTrees,
    retained: &mut impl TypedReferences,
    statement: &StatementNode,
) {
    if !retained.statement(statement) {
        return;
    }
    program
        .tables
        .visit_expression_roots(statement, |role, expression| {
            if retained.statement_expression(role) {
                if let (StatementRootRole::CallArgument, StatementNode::Call(call)) =
                    (role, statement)
                {
                    retained.call_operand(program, StaticArgumentCall::Statement(call), expression);
                } else {
                    visit_expression(program, retained, expression);
                }
            }
        });
    match statement {
        StatementNode::Assembly(_) => {}
        StatementNode::Call(call) => {
            if let Some(binding) = call.runtime_call
                && binding.contract.is_valid()
                && retained.callable_contract(binding.contract)
            {
                visit_signature(
                    program,
                    retained,
                    &program
                        .runtime_callable_contracts
                        .get(binding.contract)
                        .signature,
                );
            }
            if let Some(occurrence) = call.authored_call_selection {
                visit_authored_selection(program, retained, occurrence);
            }
            if call.runtime_call.is_none() || call.target_symbol.is_valid() {
                visit_callable_symbol(program, retained, call.target_symbol);
            }
            if retained.collects_symbols() {
                if !call.target_symbol.is_valid() {
                    for operator in crate::source_state::operator::named_statement_call_candidates(
                        program, call,
                    ) {
                        visit_symbol(retained, operator.symbol);
                    }
                }
                if let Some(path) =
                    crate::source_state::operator::named_statement_call_family_path(program, call)
                {
                    for member in crate::source_state::operator::named_call_family_members(
                        program,
                        &path,
                        call.source_span,
                    ) {
                        visit_symbol(retained, member);
                    }
                }
            }
            if call.static_machine_parameter.is_valid() {
                visit_symbol(retained, call.static_machine_parameter);
            }
            if call.authored_machine_application.is_valid() {
                visit_symbol(
                    retained,
                    program
                        .static_machine_application(call.authored_machine_application)
                        .registration_operation,
                );
            }
            if let Some(dispatch) = &call.static_requirement_dispatch {
                visit_static_requirement_dispatch(retained, dispatch);
            }
            if let Some(installation) = &call.installed_interrupt_operation {
                visit_interrupt_registration(program, retained, installation);
            }
            if retained.call_arguments(program, StaticArgumentCall::Statement(call)) {
                for argument in StaticArgumentCall::Statement(call).arguments(program) {
                    visit_static_argument(program, retained, argument);
                }
                visit_static_machine_bindings(program, retained, call.authored_machine_application);
            }
        }
        StatementNode::LocalData(local) => {
            if !local.type_is_inferred || retained.inferred_type_references() {
                visit_type_reference(program, retained, local.type_reference);
            }
            for field in program.expression_table.match_fields(local.pattern_fields) {
                if field.field_symbol.is_valid() {
                    visit_symbol(retained, field.field_symbol);
                }
            }
            if local.pattern_subject.is_valid() {
                visit_symbol(retained, local.pattern_subject);
            }
        }
        StatementNode::Assignment(_) => {}
        StatementNode::Transition(transition) => {
            for pattern in program
                .statement_table
                .transition_patterns(transition.patterns)
            {
                visit_expression(program, retained, pattern.subject);
                visit_match_pattern(
                    program,
                    retained,
                    crate::source_state::expression::MatchPattern::Destructure(pattern.pattern),
                );
            }

            for target in transition.targets() {
                if let TransitionTargetNode::Named {
                    path,
                    authored_call_selection,
                    ..
                } = program.statement_table.transition_target(target)
                {
                    if let Some(occurrence) = authored_call_selection {
                        visit_authored_selection(program, retained, *occurrence);
                    }
                    visit_symbol(retained, path.symbol);
                    // A static transition has no receiver. Every present
                    // coordinate still reaches validation, even if stale.
                    if path.receiver_symbol != SymbolHandle::invalid() {
                        visit_symbol(retained, path.receiver_symbol);
                    }
                    visit_symbol(retained, path.head_symbol);
                }
                if retained.collects_symbols()
                    && let Some((name, reference)) =
                        crate::source_state::operator::named_transition_family_path(program, target)
                {
                    for member in crate::source_state::operator::named_call_family_members(
                        program, name, reference,
                    ) {
                        visit_symbol(retained, member);
                    }
                }
            }
        }
        StatementNode::AssemblyFact(fact) => visit_proof_facts(
            program,
            retained,
            arena::HandleSpan::from_parts(fact.fact, 1),
        ),
        StatementNode::Expression(_) | StatementNode::Evaluate { .. } => {}
    }
}
