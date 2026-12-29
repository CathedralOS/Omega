// Generic integer width positivity, open layout-query, and width-generic
// ensures/domain-cast declaration-form checks (passes 1, 1b, and 1c).

use super::*;
use crate::SourceOrigin;
use crate::body::{ArmGuard, Body, Signature, Statement, Target, ValueType};
use arena::IdTable;
use semantic_vocabulary::{IntegerSign, ScalarType, ValueId, WidthParameter};
use symbol_resolved_trees::side_table::{IntrinsicDeclaration, SymbolId};
use syntax_trees::item::{CapabilityContractKind, Item, ProofFact, TypeParameterKind};
use syntax_trees::types::TypeReferenceNode;

pub(super) fn lower_width_and_layout_forms(
    scope: &DeclarationFormsScope<'_>,
    forms: &mut Vec<terminal_check_tables::compilation::GenericForms>,
) -> Checked<()> {
    let input = &scope.input;
    let target = scope.target;
    let primary_generic_machines = scope.primary_generic_machines;
    let entry_id = scope.entry_id;

    // 1. Generic integer width positivity checks (`ObligationKind::IntegerWidthPositive`).
    fn collect_width_parameters(
        context: &SideTableContext<'_>,
        handle: syntax_trees::types::TypeReferenceHandle,
        const_params: &[(SymbolId, String)],
        used: &mut Vec<usize>,
    ) {
        if !handle.is_valid() {
            return;
        }
        let syntax = context.syntax;
        match syntax.type_references.type_reference(handle) {
            TypeReferenceNode::Generic { arguments, .. } => {
                let arg_handles = syntax.type_references.type_reference_handles(*arguments);
                let constructor = context
                    .resolved
                    .type_symbol(context.dense_index, handle)
                    .and_then(|symbol| context.resolved.intrinsic(symbol.raw()));
                if let (
                    Some(IntrinsicDeclaration::Signed | IntrinsicDeclaration::Unsigned),
                    [width],
                ) = (constructor, arg_handles)
                {
                    let selected = match syntax.type_references.type_reference(*width) {
                        TypeReferenceNode::Named(_) => {
                            context.resolved.type_symbol(context.dense_index, *width)
                        }
                        TypeReferenceNode::ConstExpression(expression) => context
                            .resolved
                            .expression_symbol(context.dense_index, *expression),
                        _ => None,
                    };
                    if let Some(symbol) = selected
                        && let Some(index) = const_params
                            .iter()
                            .position(|(binder, _)| *binder == symbol)
                        && !used.contains(&index)
                    {
                        used.push(index);
                    }
                }
                for &arg in arg_handles {
                    collect_width_parameters(context, arg, const_params, used);
                }
            }
            TypeReferenceNode::Reference { referee, .. } => {
                collect_width_parameters(context, *referee, const_params, used);
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                collect_width_parameters(context, *base_type, const_params, used);
            }
            TypeReferenceNode::FixedArray { element_type, .. }
            | TypeReferenceNode::Slice { element_type } => {
                collect_width_parameters(context, *element_type, const_params, used);
            }
            TypeReferenceNode::Callable { signature } => {
                let sig = syntax.items.state_signature(*signature);
                for &param_handle in syntax.items.state_parameters(sig.parameters) {
                    let param = syntax.items.state_parameter(param_handle);
                    collect_width_parameters(context, param.type_reference, const_params, used);
                }
                collect_width_parameters(context, sig.return_type, const_params, used);
            }
            TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => {}
        }
    }

    if !primary_generic_machines.is_empty() {
        let context = SideTableContext::new(
            input.syntax,
            input.dense_index,
            input.resolved,
            input.typed,
            input.prepared,
        );
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        for &(idx, handle) in primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let const_params: Vec<(SymbolId, String)> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Const { .. } => Some((
                        input.resolved.parameter_symbol(tp.name.source_span())?,
                        tp.name.as_str(input.syntax).to_owned(),
                    )),
                    _ => None,
                })
                .collect();
            fn record_width_param_symbol(
                symbol: Option<SymbolId>,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                if let Some(symbol) = symbol
                    && let Some(index) = const_params
                        .iter()
                        .position(|(binder, _)| *binder == symbol)
                    && !used.contains(&index)
                {
                    used.push(index);
                }
            }

            fn collect_width_parameters_in_static_arg(
                context: &SideTableContext<'_>,
                arg: &syntax_trees::expression::StaticMachineArgument,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                if arg.type_reference.is_valid() {
                    collect_width_parameters(context, arg.type_reference, const_params, used);
                }
                if let Some(app) = &arg.application {
                    let is_width_ctor = context
                        .resolved
                        .static_argument_symbol(context.dense_index, arg)
                        .and_then(|symbol| context.resolved.intrinsic(symbol.raw()))
                        .is_some_and(|kind| {
                            matches!(
                                kind,
                                IntrinsicDeclaration::Signed | IntrinsicDeclaration::Unsigned
                            )
                        });
                    if is_width_ctor && let [width] = &app.arguments[..] {
                        if width.type_reference.is_valid() {
                            let selected = match context
                                .syntax
                                .type_references
                                .type_reference(width.type_reference)
                            {
                                TypeReferenceNode::Named(_) => context
                                    .resolved
                                    .type_symbol(context.dense_index, width.type_reference),
                                TypeReferenceNode::ConstExpression(expression) => context
                                    .resolved
                                    .expression_symbol(context.dense_index, *expression),
                                _ => None,
                            };
                            record_width_param_symbol(selected, const_params, used);
                        } else {
                            let selected = context
                                .resolved
                                .static_argument_symbol(context.dense_index, width);
                            if selected.is_some() {
                                record_width_param_symbol(selected, const_params, used);
                            } else if width.path.len() == 1 {
                                let name = width.path[0].as_str(context.syntax);
                                if let Some(index) = const_params
                                    .iter()
                                    .position(|(_, param_name)| param_name == name)
                                    && !used.contains(&index)
                                {
                                    used.push(index);
                                }
                            }
                        }
                    }
                    for sub_arg in app.arguments.iter() {
                        collect_width_parameters_in_static_arg(
                            context,
                            sub_arg,
                            const_params,
                            used,
                        );
                    }
                }
            }

            fn collect_width_parameters_in_expr(
                context: &SideTableContext<'_>,
                handle: syntax_trees::expression::ExpressionHandle,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                use syntax_trees::expression::ExpressionNode;
                if !handle.is_valid() {
                    return;
                }
                let syntax = context.syntax;
                match syntax.expressions.expression(handle) {
                    ExpressionNode::Name {
                        application: Some(app),
                        ..
                    } => {
                        for arg in app.arguments.iter() {
                            collect_width_parameters_in_static_arg(
                                context,
                                arg,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::Call(call) => {
                        collect_width_parameters_in_expr(context, call.callee, const_params, used);
                        collect_width_parameters_in_expr(
                            context,
                            call.receiver,
                            const_params,
                            used,
                        );
                        for &arg in syntax.expressions.expression_handles(call.arguments) {
                            collect_width_parameters_in_expr(context, arg, const_params, used);
                        }
                        for arg in call.machine_arguments.iter() {
                            collect_width_parameters_in_static_arg(
                                context,
                                arg,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::Binary(binary) => {
                        collect_width_parameters_in_expr(context, binary.left, const_params, used);
                        collect_width_parameters_in_expr(context, binary.right, const_params, used);
                    }
                    ExpressionNode::Unary(unary) => {
                        collect_width_parameters_in_expr(
                            context,
                            unary.operand,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Cast(cast_handle) => {
                        let cast = syntax.expressions.cast(*cast_handle);
                        collect_width_parameters_in_expr(context, cast.value, const_params, used);
                        collect_width_parameters(context, cast.target_type, const_params, used);
                    }
                    ExpressionNode::Indexed(indexed) => {
                        collect_width_parameters_in_expr(
                            context,
                            indexed.collection,
                            const_params,
                            used,
                        );
                        collect_width_parameters_in_expr(
                            context,
                            indexed.index,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Member(member_handle) => {
                        let member = syntax.expressions.member(*member_handle);
                        collect_width_parameters_in_expr(
                            context,
                            member.receiver,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Borrow(borrow) => {
                        collect_width_parameters_in_expr(
                            context,
                            borrow.target,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::TypeExpression(type_ref)
                    | ExpressionNode::ZeroValue(type_ref) => {
                        collect_width_parameters(context, *type_ref, const_params, used);
                    }
                    ExpressionNode::Block(block) => {
                        for &stmt in syntax.statements.block_statements(block.statements) {
                            collect_width_parameters_in_stmt(context, stmt, const_params, used);
                        }
                        collect_width_parameters_in_expr(context, block.tail, const_params, used);
                    }
                    ExpressionNode::Match(match_expr) => {
                        for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                            let capture = syntax.expressions.match_subject(capture_handle);
                            collect_width_parameters_in_expr(
                                context,
                                capture.subject,
                                const_params,
                                used,
                            );
                        }
                        for arm in syntax.expressions.match_arms(match_expr.arms) {
                            collect_width_parameters_in_expr(
                                context,
                                arm.guard,
                                const_params,
                                used,
                            );
                            collect_width_parameters_in_expr(
                                context,
                                arm.value,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::StructLiteral(lit_handle) => {
                        let lit = syntax.expressions.struct_literal(*lit_handle);
                        for field in syntax.expressions.struct_fields(lit.fields) {
                            collect_width_parameters_in_expr(
                                context,
                                field.value,
                                const_params,
                                used,
                            );
                        }
                    }
                    ExpressionNode::ArrayLiteral(elements) => {
                        for &element in syntax.expressions.expression_handles(*elements) {
                            collect_width_parameters_in_expr(context, element, const_params, used);
                        }
                    }
                    ExpressionNode::Membership(membership_handle) => {
                        let membership = syntax.expressions.membership(*membership_handle);
                        collect_width_parameters_in_expr(
                            context,
                            membership.value,
                            const_params,
                            used,
                        );
                    }
                    ExpressionNode::Range(range) => {
                        collect_width_parameters_in_expr(context, range.start, const_params, used);
                        collect_width_parameters_in_expr(context, range.end, const_params, used);
                    }
                    ExpressionNode::SavedSubject(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Name { .. }
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::String(_) => {}
                }
            }

            fn collect_width_parameters_in_stmt(
                context: &SideTableContext<'_>,
                stmt_handle: syntax_trees::statement::StatementHandle,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                use syntax_trees::statement::{StatementNode, TransitionGuardNode};
                let syntax = context.syntax;
                match syntax.statements.statement(stmt_handle) {
                    StatementNode::LocalData(local_handle) => {
                        let local = syntax.statements.local_data(*local_handle);
                        collect_width_parameters(context, local.type_reference, const_params, used);
                        collect_width_parameters_in_expr(
                            context,
                            local.initial_value,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Assignment(assignment) => {
                        collect_width_parameters_in_expr(
                            context,
                            assignment.target,
                            const_params,
                            used,
                        );
                        collect_width_parameters_in_expr(
                            context,
                            assignment.value,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Call(call) => {
                        collect_width_parameters_in_expr(
                            context,
                            call.expression,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::ProofOutputBindingStatement(proof_stmt) => {
                        collect_width_parameters_in_expr(
                            context,
                            proof_stmt.call,
                            const_params,
                            used,
                        );
                    }
                    StatementNode::Expression(expr) => {
                        collect_width_parameters_in_expr(context, *expr, const_params, used);
                    }
                    StatementNode::Transition(transition_handle) => {
                        let transition = syntax.statements.transition(*transition_handle);
                        if let TransitionGuardNode::When(expr) = transition.guard {
                            collect_width_parameters_in_expr(context, expr, const_params, used);
                        }
                        if let Some(expr) = syntax
                            .statements
                            .transition_target(transition.target)
                            .expression()
                        {
                            collect_width_parameters_in_expr(context, expr, const_params, used);
                        }
                    }
                    StatementNode::Dispatch(dispatch_handle) => {
                        let dispatch = syntax.statements.dispatch(*dispatch_handle);
                        for &subject in syntax.statements.expression_handles(dispatch.subjects) {
                            collect_width_parameters_in_expr(context, subject, const_params, used);
                        }
                        for arm in dispatch.arms.iter() {
                            if let TransitionGuardNode::When(expr) = arm.guard {
                                collect_width_parameters_in_expr(context, expr, const_params, used);
                            }
                            if let Some(expr) =
                                syntax.statements.transition_target(arm.target).expression()
                            {
                                collect_width_parameters_in_expr(context, expr, const_params, used);
                            }
                        }
                    }
                    StatementNode::Assembly(_)
                    | StatementNode::RootBinding(_)
                    | StatementNode::AssemblyFact(_)
                    | StatementNode::AuthoredAssembly(_) => {}
                }
            }

            fn collect_width_parameters_in_contracts(
                context: &SideTableContext<'_>,
                contracts: arena::HandleSpan<syntax_trees::declarations::CapabilityContract>,
                const_params: &[(SymbolId, String)],
                used: &mut Vec<usize>,
            ) {
                for contract in context.syntax.items.capability_contracts(contracts) {
                    for fact in context.syntax.items.proof_facts(contract.facts) {
                        match fact {
                            ProofFact::Expression(expr) => {
                                collect_width_parameters_in_expr(
                                    context,
                                    *expr,
                                    const_params,
                                    used,
                                );
                            }
                            ProofFact::Membership(membership) => {
                                collect_width_parameters_in_expr(
                                    context,
                                    membership.value,
                                    const_params,
                                    used,
                                );
                                for &arg in context
                                    .syntax
                                    .type_references
                                    .type_reference_handles(membership.domain_arguments)
                                {
                                    collect_width_parameters(context, arg, const_params, used);
                                }
                            }
                        }
                    }
                }
            }

            let mut used_width_params = Vec::new();
            collect_width_parameters_in_contracts(
                &context,
                machine_def.contracts,
                &const_params,
                &mut used_width_params,
            );
            for &state_handle in input.syntax.items.state_handles(machine_def.states) {
                let state = input.syntax.items.state(state_handle);
                collect_width_parameters_in_contracts(
                    &context,
                    state.contracts,
                    &const_params,
                    &mut used_width_params,
                );
                for &param_handle in input.syntax.items.state_parameters(state.parameters) {
                    let param = input.syntax.items.state_parameter(param_handle);
                    collect_width_parameters(
                        &context,
                        param.type_reference,
                        &const_params,
                        &mut used_width_params,
                    );
                }
                collect_width_parameters(
                    &context,
                    state.return_type,
                    &const_params,
                    &mut used_width_params,
                );
                for &stmt_handle in input.syntax.items.statements(state.statements) {
                    collect_width_parameters_in_stmt(
                        &context,
                        stmt_handle,
                        &const_params,
                        &mut used_width_params,
                    );
                }
            }
            if used_width_params.is_empty() {
                continue;
            }

            let width_count = used_width_params.len();
            let mut parameters = Vec::with_capacity(width_count * 2);
            // Static value parameters form a suffix of the parameter list (`width_count..2*width_count`).
            // Output is Unit (no scalar MachineResult), so MachineParameter { position: width_count + i }
            // receives ValueId(1 + width_count + i).
            for param_index in 0..width_count {
                let width_value = ValueId::new((width_count + param_index + 1) as u64)
                    .expect("nonzero width ValueId");
                let carrier = IntegerType::parameterized(
                    IntegerSign::Unsigned,
                    WidthParameter {
                        owner: entry_id,
                        value: width_value,
                    },
                );
                parameters.push(ValueType::plain(ScalarType::Integer(carrier)));
            }
            for _ in 0..width_count {
                parameters.push(ValueType::plain(ScalarType::Integer(u64_type)));
            }

            let mut signature = Signature::unread();
            signature.parameters = std::sync::Arc::from(parameters.clone());
            signature.result = None;
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            if let Some(&entry_state_handle) =
                input.syntax.items.state_handles(machine_def.states).first()
            {
                let entry_state = input.syntax.items.state(entry_state_handle);
                for contract in input
                    .syntax
                    .items
                    .capability_contracts(entry_state.contracts)
                {
                    if matches!(contract.kind, CapabilityContractKind::Requires) {
                        requires_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                }
            }
            let mut all_formal_names = vec![String::new(); width_count];
            all_formal_names.extend(
                used_width_params
                    .iter()
                    .map(|&index| const_params[index].1.clone()),
            );
            signature.requires = std::sync::Arc::from(contracts::lower_generic_width_requires(
                &context,
                entry_id,
                &all_formal_names,
                &signature,
                &requires_facts,
            ));

            let mut signatures = IdTable::default();
            signatures.push(signature);
            let mut bodies = IdTable::default();
            bodies.push(Body {
                assembly_target_requirement: Default::default(),
                assembly_verbatim: false,
                slots: std::sync::Arc::from(parameters),
                statements: std::sync::Arc::from([Statement::Arm {
                    guard: ArmGuard::Always,
                    target: Target::Unit,
                    source: SourceOrigin::Authored(machine_def.name.source_span()),
                }]),
                has_selected_call: false,
            });
            let mut elaboration = crate::elaboration::lower_side_table_program(
                &mut bodies,
                &mut signatures,
                crate::elaboration::SideTableProgramOptions {
                    entry: Some(entry_id),
                    ..Default::default()
                },
            )?;
            crate::elaboration::finish_side_table_storage(
                entry_id,
                &mut elaboration,
                crate::elaboration::FinishSideTableStorageOptions::default(),
            )?;
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            elaboration.value_parameters =
                IdTable::from_rows([(entry_id, width_count)]).expect("dense single entry");
            let machine_names = terminal_check_tables::names::MachineNames {
                machine: Box::from(machine_def.name.as_str(input.syntax)),
                declared: Some(machine_def.name.source_span()),
                state: Box::from("entry"),
                formals: all_formal_names
                    .into_iter()
                    .map(String::into_boxed_str)
                    .collect(),
                ..Default::default()
            };
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(machine_names);
            elaboration.names = names;
            for group in context
                .clause_calls
                .chunk_by(|left_call, right_call| left_call.0 == right_call.0)
            {
                let machine_id = group[0].0;
                if let Some(machine) = elaboration.module.machine(machine_id) {
                    elaboration.clause_applications.push(
                        terminal_check_tables::program::ClauseApplications {
                            diagnostic: machine_id,
                            inputs: machine.parameters.clone(),
                            places: machine.structural_parameters.clone(),
                            result: machine.result.clone(),
                            calls: group.iter().map(|(_, call)| call.clone()).collect(),
                        },
                    );
                }
            }
            context.populate_elaboration_boundary_diagnostics(&mut elaboration);

            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |symbol| symbol.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: Box::from(machine_def.name.as_str(input.syntax)),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1b. Open-generic layout-query arithmetic/cast checks over rigid type parameters.
    if !primary_generic_machines.is_empty() {
        use language_core::data_layout_queries::DataLayoutQueryKind;
        use symbol_resolved_trees::side_table::CallRouteKind;
        use terminal_psi::LayoutMeasurement;

        fn collect_type_param_layout_queries_in_expr(
            context: &SideTableContext<'_>,
            handle: syntax_trees::expression::ExpressionHandle,
            type_params: &[SymbolId],
            out: &mut Vec<(SymbolId, LayoutMeasurement)>,
        ) {
            use syntax_trees::expression::ExpressionNode;
            if !handle.is_valid() {
                return;
            }
            let syntax = context.syntax;
            match syntax.expressions.expression(handle) {
                ExpressionNode::Call(call) => {
                    if let Some(CallRouteKind::DataLayout(query)) = context
                        .resolved
                        .call_route_for_expression(context.dense_index, handle)
                        .map(|route| route.kind)
                    {
                        let measurement = match query {
                            DataLayoutQueryKind::Size => LayoutMeasurement::Size,
                            DataLayoutQueryKind::Alignment => LayoutMeasurement::Alignment,
                        };
                        let args = if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(app),
                                ..
                            } = syntax.expressions.expression(call.callee)
                        {
                            &app.arguments[..]
                        } else {
                            &call.machine_arguments[..]
                        };
                        if let [operand] = args
                            && operand.application.is_none()
                        {
                            let sym = if operand.type_reference.is_valid() {
                                context
                                    .resolved
                                    .type_symbol(context.dense_index, operand.type_reference)
                            } else {
                                context
                                    .resolved
                                    .static_argument_symbol(context.dense_index, operand)
                            };
                            if let Some(sym) = sym
                                && type_params.contains(&sym)
                                && !out.contains(&(sym, measurement))
                            {
                                out.push((sym, measurement));
                            }
                        }
                    }
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.callee,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.receiver,
                        type_params,
                        out,
                    );
                    for &arg in syntax.expressions.expression_handles(call.arguments) {
                        collect_type_param_layout_queries_in_expr(context, arg, type_params, out);
                    }
                }
                ExpressionNode::Binary(binary) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        binary.left,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        binary.right,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Unary(unary) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        unary.operand,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Cast(cast_handle) => {
                    let cast = syntax.expressions.cast(*cast_handle);
                    collect_type_param_layout_queries_in_expr(
                        context,
                        cast.value,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Block(block) => {
                    for &stmt in syntax.statements.block_statements(block.statements) {
                        collect_type_param_layout_queries_in_stmt(context, stmt, type_params, out);
                    }
                    collect_type_param_layout_queries_in_expr(
                        context,
                        block.tail,
                        type_params,
                        out,
                    );
                }
                ExpressionNode::Match(match_expr) => {
                    for &capture_handle in syntax.expressions.match_captures(*match_expr) {
                        let capture = syntax.expressions.match_subject(capture_handle);
                        collect_type_param_layout_queries_in_expr(
                            context,
                            capture.subject,
                            type_params,
                            out,
                        );
                    }
                    for arm in syntax.expressions.match_arms(match_expr.arms) {
                        collect_type_param_layout_queries_in_expr(
                            context,
                            arm.guard,
                            type_params,
                            out,
                        );
                        collect_type_param_layout_queries_in_expr(
                            context,
                            arm.value,
                            type_params,
                            out,
                        );
                    }
                }
                ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::RequirementBinding(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::TypeExpression(_)
                | ExpressionNode::ZeroValue(_) => {}
            }
        }

        fn collect_type_param_layout_queries_in_stmt(
            context: &SideTableContext<'_>,
            stmt_handle: syntax_trees::statement::StatementHandle,
            type_params: &[SymbolId],
            out: &mut Vec<(SymbolId, LayoutMeasurement)>,
        ) {
            use syntax_trees::statement::{StatementNode, TransitionGuardNode};
            let syntax = context.syntax;
            match syntax.statements.statement(stmt_handle) {
                StatementNode::LocalData(local_handle) => {
                    let local = syntax.statements.local_data(*local_handle);
                    collect_type_param_layout_queries_in_expr(
                        context,
                        local.initial_value,
                        type_params,
                        out,
                    );
                }
                StatementNode::Assignment(assignment) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        assignment.target,
                        type_params,
                        out,
                    );
                    collect_type_param_layout_queries_in_expr(
                        context,
                        assignment.value,
                        type_params,
                        out,
                    );
                }
                StatementNode::Call(call) => {
                    collect_type_param_layout_queries_in_expr(
                        context,
                        call.expression,
                        type_params,
                        out,
                    );
                }
                StatementNode::Expression(expr) => {
                    collect_type_param_layout_queries_in_expr(context, *expr, type_params, out);
                }
                StatementNode::Transition(transition_handle) => {
                    let transition = syntax.statements.transition(*transition_handle);
                    if let TransitionGuardNode::When(expr) = transition.guard {
                        collect_type_param_layout_queries_in_expr(context, expr, type_params, out);
                    }
                    if let Some(expr) = syntax
                        .statements
                        .transition_target(transition.target)
                        .expression()
                    {
                        collect_type_param_layout_queries_in_expr(context, expr, type_params, out);
                    }
                }
                StatementNode::Assembly(_)
                | StatementNode::RootBinding(_)
                | StatementNode::AssemblyFact(_)
                | StatementNode::ProofOutputBindingStatement(_)
                | StatementNode::Dispatch(_)
                | StatementNode::AuthoredAssembly(_) => {}
            }
        }

        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let u64_value_type = ValueType::plain(ScalarType::Integer(u64_type));
        for &(idx, handle) in primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let type_params: Vec<SymbolId> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Type => {
                        input.resolved.parameter_symbol(tp.name.source_span())
                    }
                    _ => None,
                })
                .collect();
            if type_params.is_empty() {
                continue;
            }
            let mut context = SideTableContext::new(
                input.syntax,
                input.dense_index,
                input.resolved,
                input.typed,
                input.prepared,
            );
            context.target = target;
            context.active_type_parameters = Some(machine_def.type_parameters);
            let entry_state = input.syntax.items.state(state_handles[0]).clone();
            let mut used_queries = Vec::new();
            for &stmt_handle in input.syntax.items.statements(entry_state.statements) {
                collect_type_param_layout_queries_in_stmt(
                    &context,
                    stmt_handle,
                    &type_params,
                    &mut used_queries,
                );
            }
            if used_queries.is_empty() {
                continue;
            }

            let mut parameters = Vec::new();
            let mut formal_names = Vec::new();
            let mut params_ok = true;
            for &param_handle in input.syntax.items.state_parameters(entry_state.parameters) {
                let param = input.syntax.items.state_parameter(param_handle);
                let Some(param_ty) =
                    context
                        .type_reference_type(param.type_reference)
                        .and_then(|ty| {
                            context
                                .lower_type_for_reference(entry_id, param.type_reference, ty, &[])
                                .ok()
                                .flatten()
                        })
                else {
                    params_ok = false;
                    break;
                };
                if matches!(param_ty, ValueType::Rigid(_)) {
                    params_ok = false;
                    break;
                }
                parameters.push(param_ty);
                formal_names.push(param.name.as_str(input.syntax).to_owned());
            }
            if !params_ok {
                continue;
            }
            let result_type = if entry_state.return_type.is_valid() {
                let Some(ret_ty) = context
                    .type_reference_type(entry_state.return_type)
                    .and_then(|ty| {
                        context
                            .lower_type_for_reference(entry_id, entry_state.return_type, ty, &[])
                            .ok()
                    })
                else {
                    continue;
                };
                if matches!(ret_ty, Some(ValueType::Rigid(_))) {
                    continue;
                }
                ret_ty
            } else {
                None
            };

            let synthetic_base = parameters.len();
            let mut open_slots = Vec::with_capacity(used_queries.len());
            for (offset, &(sym, measurement)) in used_queries.iter().enumerate() {
                let slot_idx = synthetic_base + offset;
                parameters.push(u64_value_type);
                formal_names.push(format!("__layout_{offset}"));
                open_slots.push((sym, measurement, slot_idx));
            }

            let mut signature = Signature::unread();
            signature.parameters = std::sync::Arc::from(parameters);
            signature.result = result_type;
            let formal_values = signature.formal_values();
            let layout_value_bindings: Vec<_> = open_slots
                .iter()
                .filter_map(|&(sym, measurement, slot_idx)| {
                    Some((sym, measurement, formal_values[slot_idx]?))
                })
                .collect();

            let mut requires_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            for contract in input
                .syntax
                .items
                .capability_contracts(entry_state.contracts)
            {
                if matches!(contract.kind, CapabilityContractKind::Requires) {
                    requires_facts
                        .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                }
            }
            signature.requires =
                std::sync::Arc::from(contracts::lower_open_generic_layout_requires(
                    &context,
                    entry_id,
                    &formal_names,
                    &signature,
                    &requires_facts,
                    &layout_value_bindings,
                ));

            let mut signatures = IdTable::default();
            signatures.push(signature);
            let Ok(body) = bodies::lower_open_generic_layout_body(
                &mut context,
                &signatures,
                bodies::OpenGenericLayoutTarget {
                    machine_id: entry_id,
                    source: context::MachineSource::Item(handle),
                    state: &entry_state,
                    spec_type_args: &[],
                },
                &[],
                open_slots,
            ) else {
                continue;
            };
            let mut check_bodies = IdTable::default();
            check_bodies.push(body);
            let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                &mut check_bodies,
                &mut signatures,
                crate::elaboration::SideTableProgramOptions {
                    entry: Some(entry_id),
                    records: Some(&context.records),
                    nominal: &context.nominal,
                    ..Default::default()
                },
            ) else {
                continue;
            };
            if crate::elaboration::finish_side_table_storage(
                entry_id,
                &mut elaboration,
                crate::elaboration::FinishSideTableStorageOptions::default(),
            )
            .is_err()
            {
                continue;
            }
            if !publish_layout_observation_scalar_applications(
                &context.layout_observations,
                &mut elaboration.module,
            ) {
                continue;
            }
            attach_single_form_declaration_and_envelope(
                &mut elaboration,
                entry_id,
                machine_def.name.as_str(input.syntax),
                "entry",
            );
            let machine_names = terminal_check_tables::names::MachineNames {
                machine: Box::from(machine_def.name.as_str(input.syntax)),
                declared: Some(machine_def.name.source_span()),
                state: Box::from("entry"),
                formals: formal_names
                    .into_iter()
                    .map(String::into_boxed_str)
                    .collect(),
                ..Default::default()
            };
            let mut names = terminal_check_tables::CheckingRows::default();
            names.push(machine_names);
            elaboration.names = names;
            context.populate_elaboration_boundary_diagnostics(&mut elaboration);

            let symbol_idx = input
                .resolved
                .item_symbol(input.dense_index, handle)
                .map_or(idx as u32 + 1, |symbol| symbol.raw());
            forms.push(terminal_check_tables::compilation::GenericForms {
                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                name: Box::from(machine_def.name.as_str(input.syntax)),
                forms: Ok(vec![elaboration]),
                applies: Some(Vec::new()),
            });
        }
    }

    // 1c. Open width-generic `ensures` and width-indexed domain cast checks.
    if !primary_generic_machines.is_empty() {
        let context = scope.new_context();
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64");
        let u64_value_type = ValueType::plain(ScalarType::Integer(u64_type));
        for &(idx, handle) in primary_generic_machines {
            let Item::Machine(machine_def) = input.syntax.items.item(handle) else {
                continue;
            };
            let state_handles = input.syntax.items.state_handles(machine_def.states);
            if state_handles.len() != 1 {
                continue;
            }
            let entry_state = input.syntax.items.state(state_handles[0]);
            let const_params: Vec<(SymbolId, String)> = input
                .syntax
                .items
                .type_parameters(machine_def.type_parameters)
                .iter()
                .filter_map(|tp| match tp.kind {
                    TypeParameterKind::Const { .. } => Some((
                        input.resolved.parameter_symbol(tp.name.source_span())?,
                        tp.name.as_str(input.syntax).to_owned(),
                    )),
                    _ => None,
                })
                .collect();
            if const_params.is_empty() {
                continue;
            }
            let mut requires_facts: Vec<ProofFact> = Vec::new();
            let mut ensures_facts: Vec<ProofFact> = Vec::new();
            for contract in input
                .syntax
                .items
                .capability_contracts(machine_def.contracts)
                .iter()
                .chain(
                    input
                        .syntax
                        .items
                        .capability_contracts(entry_state.contracts)
                        .iter(),
                )
            {
                match contract.kind {
                    CapabilityContractKind::Requires => {
                        requires_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                    CapabilityContractKind::Ensures => {
                        ensures_facts
                            .extend_from_slice(input.syntax.items.proof_facts(contract.facts));
                    }
                    CapabilityContractKind::EnsuresForResultCase { .. }
                    | CapabilityContractKind::Crashes { .. }
                    | CapabilityContractKind::CallbackDelegation { .. } => {}
                }
            }
            let stmts = input.syntax.items.statements(entry_state.statements);

            // (a) Single-expression `u64` machine returning a const param (e.g. `width<T, const W> -> u64 ensures result == 13u64 { W }`).
            if !ensures_facts.is_empty()
                && entry_state.return_type.is_valid()
                && context.type_reference_type(entry_state.return_type)
                    == Some(typed_trees::side_table::TypeId::U64)
                && let [stmt_handle] = stmts
            {
                let tail_expr = match input.syntax.statements.statement(*stmt_handle) {
                    syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                    syntax_trees::statement::StatementNode::Transition(t_handle)
                        if matches!(
                            input.syntax.statements.transition(*t_handle).guard,
                            syntax_trees::statement::TransitionGuardNode::Always
                        ) =>
                    {
                        let transition = input.syntax.statements.transition(*t_handle);
                        match input.syntax.statements.transition_target(transition.target) {
                            syntax_trees::statement::TransitionTargetNode::Value(e) => Some(*e),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(expr) = tail_expr
                    && let syntax_trees::expression::ExpressionNode::Name {
                        members,
                        application: None,
                    } = input.syntax.expressions.expression(expr)
                    && let [ident] = input.syntax.expressions.identifier_path_members(*members)
                    && let Some(param_pos) = const_params
                        .iter()
                        .position(|(_, name)| name == ident.as_str(input.syntax))
                {
                    let formal_names: Vec<String> =
                        const_params.iter().map(|(_, n)| n.clone()).collect();
                    let parameters = vec![u64_value_type; const_params.len()];
                    let mut signature = Signature::unread();
                    signature.parameters = std::sync::Arc::from(parameters.clone());
                    signature.result = Some(u64_value_type);
                    signature.requires =
                        std::sync::Arc::from(contracts::lower_generic_width_requires(
                            &context,
                            entry_id,
                            &formal_names,
                            &signature,
                            &requires_facts,
                        ));
                    let formal_values = signature.formal_values();
                    let result_val = ValueId::new(1).expect("result value id");
                    let mut ensures_clauses = Vec::new();
                    for fact in &ensures_facts {
                        if let ProofFact::Expression(fact_expr) = fact
                            && let syntax_trees::expression::ExpressionNode::Binary(binary) =
                                input.syntax.expressions.expression(*fact_expr)
                            && binary.operator == syntax_trees::expression::BinaryOperator::Equal
                        {
                            let eval_side = |h: syntax_trees::expression::ExpressionHandle| -> Option<semantic_vocabulary::ScalarTerm> {
                            match input.syntax.expressions.expression(h) {
                                syntax_trees::expression::ExpressionNode::Name { members: m, application: None } => {
                                    let [id] = input.syntax.expressions.identifier_path_members(*m) else { return None; };
                                    let identifier_text = id.as_str(input.syntax);
                                    if identifier_text == "result" {
                                        Some(semantic_vocabulary::ScalarTerm::Value {
                                            id: result_val,
                                            scalar_type: ScalarType::Integer(u64_type),
                                        })
                                    } else if let Some(pos) = formal_names.iter().position(|formal_name| formal_name == identifier_text) {
                                        formal_values.get(pos).copied().flatten().map(|id| {
                                            semantic_vocabulary::ScalarTerm::Value {
                                                id,
                                                scalar_type: ScalarType::Integer(u64_type),
                                            }
                                        })
                                    } else {
                                        None
                                    }
                                }
                                syntax_trees::expression::ExpressionNode::Integer(lit) => {
                                    let big = lit.value_bignum()?;
                                    semantic_vocabulary::ScalarTerm::integer_literal(u64_type, big).ok()
                                }
                                _ => None,
                            }
                        };
                            if let (Some(lhs), Some(rhs)) =
                                (eval_side(binary.left), eval_side(binary.right))
                                && let Ok(eq) = crate::canonical::equal(lhs, rhs, entry_id)
                            {
                                ensures_clauses.push(eq);
                            }
                        }
                    }
                    if !ensures_clauses.is_empty() {
                        signature.ensures = std::sync::Arc::from(ensures_clauses);
                        let mut signatures = IdTable::default();
                        signatures.push(signature);
                        let mut bodies = IdTable::default();
                        bodies.push(Body {
                            assembly_target_requirement: Default::default(),
                            assembly_verbatim: false,
                            slots: std::sync::Arc::from(parameters),
                            statements: std::sync::Arc::from([Statement::Arm {
                                guard: ArmGuard::Always,
                                target: Target::Value(crate::body::Expression::new(
                                    crate::body::ExpressionKind::Slot(param_pos),
                                    Some(u64_value_type),
                                    SourceOrigin::Authored(
                                        input.syntax.expressions.source_span(expr),
                                    ),
                                )),
                                source: SourceOrigin::Authored(machine_def.name.source_span()),
                            }]),
                            has_selected_call: false,
                        });
                        if let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                            &mut bodies,
                            &mut signatures,
                            crate::elaboration::SideTableProgramOptions {
                                entry: Some(entry_id),
                                ..Default::default()
                            },
                        ) && crate::elaboration::finish_side_table_storage(
                            entry_id,
                            &mut elaboration,
                            crate::elaboration::FinishSideTableStorageOptions::default(),
                        )
                        .is_ok()
                        {
                            attach_single_form_declaration_and_envelope(
                                &mut elaboration,
                                entry_id,
                                machine_def.name.as_str(input.syntax),
                                "entry",
                            );
                            let mut names = terminal_check_tables::CheckingRows::default();
                            names.push(terminal_check_tables::names::MachineNames {
                                machine: Box::from(machine_def.name.as_str(input.syntax)),
                                declared: Some(machine_def.name.source_span()),
                                state: Box::from("entry"),
                                formals: formal_names
                                    .into_iter()
                                    .map(String::into_boxed_str)
                                    .collect(),
                                ..Default::default()
                            });
                            elaboration.names = names;
                            let symbol_idx = input
                                .resolved
                                .item_symbol(input.dense_index, handle)
                                .map_or(idx as u32 + 1, |symbol| symbol.raw());
                            forms.push(terminal_check_tables::compilation::GenericForms {
                                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                                name: Box::from(machine_def.name.as_str(input.syntax)),
                                forms: Ok(vec![elaboration]),
                                applies: Some(Vec::new()),
                            });
                        }
                    }
                }
            }

            // (b) Width-indexed domain entry cast `x as +Tag` inside a width-generic machine.
            if let [stmt_handle] = stmts {
                let tail_expr = match input.syntax.statements.statement(*stmt_handle) {
                    syntax_trees::statement::StatementNode::Expression(e) => Some(*e),
                    syntax_trees::statement::StatementNode::Transition(t_handle)
                        if matches!(
                            input.syntax.statements.transition(*t_handle).guard,
                            syntax_trees::statement::TransitionGuardNode::Always
                        ) =>
                    {
                        let transition = input.syntax.statements.transition(*t_handle);
                        match input.syntax.statements.transition_target(transition.target) {
                            syntax_trees::statement::TransitionTargetNode::Value(e) => Some(*e),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                if let Some(cast_expr) = tail_expr
                    && let syntax_trees::expression::ExpressionNode::Cast(cast_handle) =
                        input.syntax.expressions.expression(cast_expr)
                    && let cast = input.syntax.expressions.cast(*cast_handle)
                    && !cast.semantic_domain.is_empty()
                    && matches!(
                        cast.form,
                        language_core::cast_form::CastForm::Entry(entry_form)
                            if entry_form.kind == language_core::cast_form::CastEntryKind::Add
                    )
                    && let Some(symbol) = input
                        .resolved
                        .expression_symbol(input.dense_index, cast_expr)
                    && let Some(domain_name) = input.resolved.domain_name(symbol.raw())
                    && let Some(item_handle) = context.item_for_symbol(symbol.raw())
                    && let Item::Domain(domain_def) = input.syntax.items.item(item_handle)
                    && let Some(width_param_name) =
                        contracts::domain_width_param_name(&context, domain_def)
                    && const_params.len() == 1
                {
                    let formal_names = vec![const_params[0].1.clone()];
                    let parameters = vec![u64_value_type];
                    let mut signature = Signature::unread();
                    signature.parameters = std::sync::Arc::from(parameters.clone());
                    signature.result = Some(u64_value_type);
                    signature.requires =
                        std::sync::Arc::from(contracts::lower_generic_width_requires(
                            &context,
                            entry_id,
                            &formal_names,
                            &signature,
                            &requires_facts,
                        ));
                    let width_val = signature
                        .formal_values()
                        .first()
                        .copied()
                        .flatten()
                        .expect("width formal value id");
                    let width_term = semantic_vocabulary::ScalarTerm::Value {
                        id: width_val,
                        scalar_type: ScalarType::Integer(u64_type),
                    };
                    let const_bindings = vec![(
                        std::sync::Arc::from(width_param_name),
                        width_term,
                        ScalarType::Integer(u64_type),
                    )];
                    if let Ok(clauses) = contracts::lower_domain_entry_clauses(
                        &context,
                        entry_id,
                        &[],
                        domain_def,
                        ScalarType::Integer(u64_type),
                        const_bindings,
                    ) && !clauses.is_empty()
                    {
                        let carrier_label = format!("u<{}>", const_params[0].1);
                        let stated = contracts::format_domain_membership_statement(
                            &context,
                            Some(domain_def),
                            Some(&carrier_label),
                            Some(const_params[0].1.to_string()),
                            domain_name,
                            &[],
                        );
                        let source =
                            SourceOrigin::Authored(input.syntax.expressions.source_span(cast_expr));
                        let mut signatures = IdTable::default();
                        signatures.push(signature);
                        let mut bodies = IdTable::default();
                        bodies.push(Body {
                        assembly_target_requirement: Default::default(),
                        assembly_verbatim: false,
                        slots: std::sync::Arc::from(parameters),
                        statements: std::sync::Arc::from([Statement::Arm {
                            guard: ArmGuard::Always,
                            target: Target::Value(crate::body::Expression::new(crate::body::ExpressionKind::Establish {
                                    operand: std::sync::Arc::new(crate::body::Expression::new(crate::body::ExpressionKind::Slot(0), Some(u64_value_type), source)),
                                    clauses: std::sync::Arc::from(clauses),
                                    const_values: std::sync::Arc::from([]),
                                    stated: terminal_check_tables::program::EstablishedCondition::DomainMembership(stated.into_boxed_str()),
                                }, Some(u64_value_type), source)),
                            source,
                        }]),
                        has_selected_call: false,
                    });
                        if let Ok(mut elaboration) = crate::elaboration::lower_side_table_program(
                            &mut bodies,
                            &mut signatures,
                            crate::elaboration::SideTableProgramOptions {
                                entry: Some(entry_id),
                                ..Default::default()
                            },
                        ) && crate::elaboration::finish_side_table_storage(
                            entry_id,
                            &mut elaboration,
                            crate::elaboration::FinishSideTableStorageOptions::default(),
                        )
                        .is_ok()
                        {
                            attach_single_form_declaration_and_envelope(
                                &mut elaboration,
                                entry_id,
                                machine_def.name.as_str(input.syntax),
                                "entry",
                            );
                            let mut names = terminal_check_tables::CheckingRows::default();
                            names.push(terminal_check_tables::names::MachineNames {
                                machine: Box::from(machine_def.name.as_str(input.syntax)),
                                declared: Some(machine_def.name.source_span()),
                                state: Box::from("entry"),
                                formals: formal_names
                                    .into_iter()
                                    .map(String::into_boxed_str)
                                    .collect(),
                                ..Default::default()
                            });
                            elaboration.names = names;
                            let symbol_idx = input
                                .resolved
                                .item_symbol(input.dense_index, handle)
                                .map_or(idx as u32 + 1, |symbol| symbol.raw());
                            forms.push(terminal_check_tables::compilation::GenericForms {
                                template: symbols::SymbolHandle::from_arena_index(symbol_idx),
                                name: Box::from(machine_def.name.as_str(input.syntax)),
                                forms: Ok(vec![elaboration]),
                                applies: Some(Vec::new()),
                            });
                        }
                    }
                }
            }
        }
    }

    Ok(())
}
