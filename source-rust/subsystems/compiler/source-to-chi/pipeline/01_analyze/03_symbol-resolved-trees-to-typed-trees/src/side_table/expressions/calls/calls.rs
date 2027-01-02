// Types call and binary expressions in Stage 03, including receiver-method dispatch, free-machine overload disambiguation, static/const-trait argument checks, and generic signature instantiation.

mod const_trait_arguments;
mod operators;
mod overload_selection;
mod static_arguments;

use super::*;
// Only a freshly produced truth value can take its width from the
// selected formal. A stored value or an operator machine has a fixed type.
#[derive(Clone, Copy)]
enum OverloadArgument {
    Truth,
    ClassifiedTruth(ClassifiedModality),
    Fixed(TypeId),
}

impl OverloadArgument {
    fn inferred_type(self) -> TypeId {
        match self {
            Self::Truth | Self::ClassifiedTruth(_) => TypeId::BOOL,
            Self::Fixed(ty) => ty,
        }
    }
}

#[derive(Clone, Copy)]
enum ArgumentUse {
    OverloadCandidate,
    ComparisonOperand,
    InferredConstant,
}

enum MissingOperator {
    QualifiedComparison,
    QualifiedArithmetic,
    Builtin(TypeRefusalKind),
}

impl<'input> SideTableTyper<'input> {
    pub(super) fn type_call_expression(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
        span: SourceSpan,
        expected: Option<TypeId>,
        destination: Destination,
    ) -> Option<TypeId> {
        let argument_handles = self.ast.expressions.expression_handles(call.arguments);

        let call_slot = self.dense_index.expression_slot(handle);
        let route = call_slot.and_then(|slot| self.resolved.call_route_for_slot(slot));
        if let Some(route) = route
            && matches!(
                route.kind,
                CallRouteKind::Requires | CallRouteKind::Ensures | CallRouteKind::Holds
            )
        {
            if matches!(route.kind, CallRouteKind::Requires | CallRouteKind::Ensures)
                && !self.in_contract
            {
                self.record_diagnostic(
                    TypeRefusalKind::ContractMismatch,
                    span,
                    None,
                    None,
                    "callback contract projection is proof-only and cannot be used in runtime code"
                        .to_owned(),
                );
            } else if route.kind == CallRouteKind::Requires {
                let target_symbol = self
                    .resolved
                    .expression_symbol(self.dense_index, handle)
                    .or_else(|| {
                        call.callee
                            .is_valid()
                            .then(|| {
                                self.resolved
                                    .expression_symbol(self.dense_index, call.callee)
                            })
                            .flatten()
                    })
                    .or_else(|| {
                        call.receiver
                            .is_valid()
                            .then(|| {
                                self.resolved
                                    .expression_symbol(self.dense_index, call.receiver)
                            })
                            .flatten()
                    });
                let is_generic_const_binder = target_symbol.is_some_and(|sym| {
                    self.active_generic_params.iter().any(|active| {
                        self.generic_params
                            .for_owner(active.owner_symbol)
                            .any(|entry| {
                                entry.param_index == active.param_index
                                    && entry.param_symbol == Some(sym)
                                    && entry.is_const
                            })
                    })
                });
                if is_generic_const_binder {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        "static callback binder supports `::ensures`, not `::requires`".to_owned(),
                    );
                }
            }
            for &argument in argument_handles {
                self.type_expression(argument, None);
            }
            return Some(TypeId::BOOL);
        }

        if !self.state_opened_packages.is_empty() {
            if call.callee.is_valid()
                && let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(call.callee)
            {
                let path = self.ast.expressions.identifier_path_members(*members);
                if path.len() == 1 {
                    let name_text = path[0].as_str(self.ast);
                    if self
                        .state_opened_packages
                        .iter()
                        .any(|pkg| pkg.invalidated && pkg.dependent_locals.contains(&name_text))
                    {
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            self.ast.expressions.source_span(call.callee),
                            None,
                            None,
                            "replacing the whole package invalidates a live dependent projection"
                                .to_owned(),
                        );
                    }
                }
            }
            if !call.callee.is_valid() {
                let target_name = call.target.as_str(self.ast);
                if self
                    .state_opened_packages
                    .iter()
                    .any(|pkg| pkg.invalidated && pkg.dependent_locals.contains(&target_name))
                {
                    self.record_diagnostic(
                        TypeRefusalKind::ContractMismatch,
                        span,
                        None,
                        None,
                        "replacing the whole package invalidates a live dependent projection"
                            .to_owned(),
                    );
                }
            }
        }
        let direct_symbol = call_slot
            .and_then(|slot| self.resolved.expr_syms.get_raw_slot(slot as usize))
            .and_then(SymbolId::new)
            .or_else(|| {
                call.callee
                    .is_valid()
                    .then(|| {
                        self.resolved
                            .expression_symbol(self.dense_index, call.callee)
                    })
                    .flatten()
            });
        let has_resolved_direct_callee = call.callee.is_valid() && direct_symbol.is_some();

        // 1. Receiver method call (`receiver.method(args...)`).
        // Static qualified calls (e.g. `FloatSemantics::add(...)`, `F64::is_finite(...)`,
        // `Identity::<Value>::identity(...)`) carry `target_is_static` or a resolved
        // `call.callee`; route those directly to branch 2.
        if call.receiver.is_valid() && !has_resolved_direct_callee && !call.target_is_static {
            // Build selection calls (`root.file(...)`, `product.executable(...)`)
            if route.is_some_and(|route| route.is_selection()) {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call Build selection operations directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                let _ = self.type_expression(call.receiver, None);
                for &arg in argument_handles {
                    let _ = self.type_expression(arg, None);
                }
                return Some(TypeId::UNIT);
            }

            let receiver_type = self.type_expression(call.receiver, None)?;
            let carrier = self.typed.type_pool.peel_references(receiver_type);
            let method_name = call.target.as_str(self.ast);
            let origin = if call.callee.is_valid()
                && let ExpressionNode::Member(member_handle) =
                    self.ast.expressions.expression(call.callee)
            {
                self.ast
                    .expressions
                    .member(*member_handle)
                    .qualifier
                    .as_ref()
                    .map(|name| name.as_str(self.ast))
            } else {
                None
            };

            // Builtin `Atomic*` methods (`.load`, `.store`, `.swap`, `.fetch_*`, `.compare_exchange*`).
            if let Some(element_ty) = self.atomic_element_type(carrier) {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call atomic operations directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                let is_u128_carrier = self.typed.type_pool.row(element_ty).is_some_and(|row| {
                    row.kind == TypeKind::Int
                        && row.data_first == 0
                        && row.data_second == 128
                        && row.data_third == 0
                });
                if is_u128_carrier && method_name != "compare_exchange" {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        format!(
                            "AtomicU128 admits only decisive `compare_exchange`, not `{method_name}`"
                        ),
                    );
                    return None;
                }
                use language_core::atomic::AtomicCellMember;
                let value_count = match AtomicCellMember::from_name(method_name) {
                    Some(AtomicCellMember::Load) => 0,
                    Some(AtomicCellMember::Exchange(_)) => 2,
                    Some(_) => 1,
                    None if method_name == "compare_exchange_weak" => 2,
                    None => 0,
                };
                for (position, &argument) in argument_handles.iter().enumerate() {
                    let expected = (position < value_count).then_some(element_ty);
                    self.type_at_destination(argument, expected, Destination::Argument);
                }
                let parse_memory_ordering = |handle: ExpressionHandle| {
                    let ExpressionNode::Name { members, .. } =
                        self.ast.expressions.expression(handle)
                    else {
                        return None;
                    };
                    let idents = self.ast.expressions.identifier_path_members(*members);
                    let last = idents.last()?.as_str(self.ast);
                    language_core::atomic::MemoryOrdering::from_name(last)
                };
                let compare_exchange = matches!(
                    method_name,
                    "compare_exchange"
                        | "compare_exchange_weak"
                        | "compare_exchange_once"
                        | "try_exchange"
                        | "try_exchange_once"
                );
                if method_name == "load"
                    && !argument_handles.is_empty()
                    && let Some(ordering) = parse_memory_ordering(argument_handles[0])
                    && !ordering.valid_for_load()
                {
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidAtomicOrdering,
                        self.ast.expressions.source_span(argument_handles[0]),
                        None,
                        None,
                        format!("atomic load cannot use `{}` ordering", ordering.name()),
                    );
                } else if method_name == "store"
                    && argument_handles.len() >= 2
                    && let Some(ordering) = parse_memory_ordering(argument_handles[1])
                    && !ordering.valid_for_store()
                {
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidAtomicOrdering,
                        self.ast.expressions.source_span(argument_handles[1]),
                        None,
                        None,
                        format!("atomic store cannot use `{}` ordering", ordering.name()),
                    );
                } else if compare_exchange
                    && argument_handles.len() >= 4
                    && let (Some(success), Some(failure)) = (
                        parse_memory_ordering(argument_handles[2]),
                        parse_memory_ordering(argument_handles[3]),
                    )
                    && !failure.valid_compare_exchange_failure(success)
                {
                    self.record_diagnostic(
                        TypeRefusalKind::InvalidAtomicOrdering,
                        self.ast.expressions.source_span(argument_handles[3]),
                        None,
                        None,
                        format!(
                            "atomic `{method_name}` failure ordering `{}` is invalid for success ordering `{}`: failure cannot publish or be stronger than success",
                            failure.name(),
                            success.name()
                        ),
                    );
                }
                let atomic_domain = match self.ast.expressions.expression(call.receiver) {
                    ExpressionNode::Name { .. } => self
                        .named_binding(call.receiver)
                        .and_then(|binding| binding.domain),
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => None,
                };
                if atomic_domain.is_some() {
                    let check_atomic_operand_domain =
                        |this: &mut Self, operand: ExpressionHandle| {
                            if matches!(
                                this.typed.type_pool.kind(element_ty),
                                Some(TypeKind::Int | TypeKind::Bool | TypeKind::Float)
                            ) && let Some(supplied) = this.known_supplied_domain(operand)
                                && supplied != atomic_domain
                            {
                                this.record_diagnostic(
                                    TypeRefusalKind::DomainConstraint,
                                    this.ast.expressions.source_span(operand),
                                    Some(element_ty),
                                    Some(element_ty),
                                    "atomic operand must have the cell's exact resident type, including its domains".to_owned(),
                                );
                            }
                        };
                    if matches!(method_name, "store" | "swap") && !argument_handles.is_empty() {
                        check_atomic_operand_domain(self, argument_handles[0]);
                    } else if compare_exchange && argument_handles.len() >= 2 {
                        check_atomic_operand_domain(self, argument_handles[0]);
                        check_atomic_operand_domain(self, argument_handles[1]);
                    }
                }
                use language_core::atomic::AtomicCompareExchangeOutcomeIdentity as Outcome;
                let outcome = match method_name {
                    "compare_exchange_weak" => Some(Outcome::AtomicCompareExchangeOutcome),
                    name => Outcome::from_member(name),
                };
                if let Some(outcome) = outcome {
                    let Some(symbol) = self.installed_data(
                        IntrinsicDeclaration::AtomicOutcome(outcome),
                        Some(span.source_id),
                    ) else {
                        self.record_refusal(TypeRefusalKind::UndeclaredType, span, None, None);
                        return None;
                    };
                    return Some(
                        self.typed
                            .type_pool
                            .intern_generic_instance(symbol.raw(), &[element_ty.raw()]),
                    );
                }
                return match method_name {
                    "store" => Some(TypeId::UNIT),
                    "load" | "swap" | "fetch_add" | "fetch_sub" | "fetch_and" | "fetch_or"
                    | "fetch_xor" | "fetch_min" | "fetch_max" => Some(element_ty),
                    _ => {
                        self.record_refusal(
                            TypeRefusalKind::NotCallable,
                            span,
                            None,
                            Some(receiver_type),
                        );
                        None
                    }
                };
            }

            let owner_symbol = self
                .typed
                .type_pool
                .row(carrier)
                .filter(|row| matches!(row.kind, TypeKind::Data | TypeKind::GenericInstance))
                .map(|row| row.data_first);

            if let Some(owner) = owner_symbol
                && origin.is_none()
                && let Some(method) = self
                    .attached_methods
                    .find_by_owner_and_name(owner, method_name)
            {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call static machines directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                let method_symbol = method.method_symbol;
                let signature_type = method.signature_type;
                let generic_owner_symbol = method.generic_owner_symbol;
                if let (Some(expr_slot), Some(method_sym)) = (call_slot, method_symbol) {
                    self.write_call_target(expr_slot, method_sym.raw());
                }
                let mut bindings = Vec::new();
                if let Some(carrier_row) = self.typed.type_pool.row(carrier)
                    && carrier_row.kind == TypeKind::GenericInstance
                {
                    let carrier_arguments = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third)
                        .to_vec();
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        owner,
                        &carrier_arguments,
                    ));
                }
                let explicit_arguments = self.lower_explicit_call_type_arguments(
                    handle,
                    call,
                    generic_owner_symbol,
                    span,
                );
                if let Some(gen_owner) = generic_owner_symbol
                    && !explicit_arguments.is_empty()
                {
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        gen_owner,
                        &explicit_arguments,
                    ));
                }
                return self.check_signature_call(
                    handle,
                    signature_type,
                    generic_owner_symbol,
                    Some((call.receiver, receiver_type)),
                    argument_handles,
                    &mut bindings,
                    span,
                );
            }

            if let Some(owner) = owner_symbol
                && let Some(field_ty) =
                    self.operation_field(owner, method_name, origin)
                        .or_else(|| {
                            origin
                                .is_none()
                                .then(|| self.lookup_data_field_by_name(owner, method_name))
                                .flatten()
                                .map(|(_, field_type)| field_type)
                        })
            {
                if !call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        Some(field_ty),
                        format!(
                            "runtime machine-value field `{method_name}` must be called with `invoke`"
                        ),
                    );
                    return None;
                }
                let mut bindings = Vec::new();
                if let Some(carrier_row) = self.typed.type_pool.row(carrier)
                    && carrier_row.kind == TypeKind::GenericInstance
                {
                    let carrier_arguments = self
                        .typed
                        .type_pool
                        .arguments_slice(carrier_row.data_second, carrier_row.data_third)
                        .to_vec();
                    bindings.extend(generic_bindings_for_owner(
                        &self.generic_params,
                        owner,
                        &carrier_arguments,
                    ));
                }
                return self.check_signature_call(
                    handle,
                    field_ty,
                    None,
                    None,
                    argument_handles,
                    &mut bindings,
                    span,
                );
            }

            if let Some(owner) = owner_symbol
                && let Some(result_ty) = self.type_build_facet_method_call(
                    owner,
                    method_name,
                    (call.receiver, receiver_type),
                    call.machine_arguments.len(),
                    argument_handles,
                    handle,
                    span,
                )
            {
                if call.is_runtime_invoke {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        "`invoke` requires a runtime machine value; call Build operations directly without `invoke`".to_owned(),
                    );
                    return None;
                }
                return Some(result_ty);
            }

            self.record_diagnostic(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(receiver_type),
                format!("this call has no visible declaration in its source scope for member `{method_name}` (NotCallable)"),
            );
            return None;
        }

        // 2. Direct / qualified / overloaded / generic / sibling-state call.
        let mut target_symbol = direct_symbol;

        if target_symbol.is_some_and(|symbol| self.resolved.variant_owner(symbol).is_some()) {
            self.record_diagnostic(
                TypeRefusalKind::NotCallable,
                span,
                None,
                None,
                "this call names a case of a sum, and a case is not a machine".to_owned(),
            );
            return None;
        }

        if let Some(target) = target_symbol {
            target_symbol =
                Some(self.select_direct_call(target, argument_handles, destination, span)?);
        }

        if let (Some(expression_slot), Some(symbol)) = (call_slot, target_symbol) {
            self.write_call_target(expression_slot, symbol.raw());
        }

        let target_spelling = call.target.as_str(self.ast);
        let quotient_member: Option<&str> = match target_spelling {
            "Quotient::lift" => Some("lift"),
            "Quotient::define" => Some("define"),
            "Quotient::sound" => Some("sound"),
            "Quotient::effective" => Some("effective"),
            "Quotient::set_proof" => Some("set_proof"),
            "Quotient::eliminate" => Some("eliminate"),
            "Quotient::beta" => Some("beta"),
            "Quotient::induct" => Some("induct"),
            _ if call.callee.is_valid() => {
                if let ExpressionNode::Name { members, .. } =
                    self.ast.expressions.expression(call.callee)
                {
                    match self.ast.expressions.identifier_path_members(*members) {
                        [.., owner, member] if owner.as_str(self.ast) == "Quotient" => {
                            let member_str = member.as_str(self.ast);
                            matches!(
                                member_str,
                                "lift"
                                    | "define"
                                    | "sound"
                                    | "effective"
                                    | "set_proof"
                                    | "eliminate"
                                    | "beta"
                                    | "induct"
                            )
                            .then_some(member_str)
                        }
                        [joined] => {
                            joined
                                .as_str(self.ast)
                                .strip_prefix("Quotient::")
                                .filter(|m| {
                                    matches!(
                                        *m,
                                        "lift"
                                            | "define"
                                            | "sound"
                                            | "effective"
                                            | "set_proof"
                                            | "eliminate"
                                            | "beta"
                                            | "induct"
                                    )
                                })
                        }
                        _ => None,
                    }
                } else {
                    None
                }
            }
            _ if call.target_is_static
                && call.receiver.is_valid()
                && matches!(
                    target_spelling,
                    "lift"
                        | "define"
                        | "sound"
                        | "effective"
                        | "set_proof"
                        | "eliminate"
                        | "beta"
                        | "induct"
                )
                && matches!(
                    self.ast.expressions.expression(call.receiver),
                    ExpressionNode::Name { members, .. }
                        if matches!(
                            self.ast.expressions.identifier_path_members(*members),
                            [owner] if owner.as_str(self.ast) == "Quotient"
                        )
                ) =>
            {
                Some(target_spelling)
            }
            _ => None,
        };
        if let Some(member_name) = quotient_member
            && matches!(
                member_name,
                "sound" | "effective" | "set_proof" | "eliminate" | "beta"
            )
        {
            if !self.in_mathematical_definition {
                self.record_diagnostic(
                    TypeRefusalKind::UnsupportedMathematics,
                    span,
                    None,
                    None,
                    format!(
                        "`Quotient::{member_name}` is proof-only and may only appear in mathematical definitions"
                    ),
                );
                return None;
            }
            for &argument in argument_handles {
                self.type_expression(argument, None);
            }
            return Some(expected.unwrap_or(TypeId::UNIT));
        }
        if matches!(quotient_member, Some("induct")) {
            if self.in_mathematical_definition {
                self.record_diagnostic(
                    TypeRefusalKind::UnsupportedMathematics,
                    span,
                    None,
                    None,
                    "`Quotient::induct` is a resultless proof-machine citation; use `Quotient::eliminate` in mathematical definitions"
                        .to_owned(),
                );
                return None;
            }
            let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
                if !call.machine_arguments.is_empty() {
                    &call.machine_arguments
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = self.ast.expressions.expression(call.callee)
                {
                    &application.arguments
                } else {
                    &[]
                };
            if static_arguments.len() != 1 {
                self.record_diagnostic(
                    TypeRefusalKind::UnsupportedMathematics,
                    span,
                    None,
                    None,
                    "`Quotient::induct` requires exactly one theorem argument".to_owned(),
                );
                return None;
            }
            if self
                .resolved
                .static_argument_symbol(self.dense_index, &static_arguments[0])
                .is_none()
            {
                self.record_diagnostic(
                    TypeRefusalKind::UnsupportedMathematics,
                    span,
                    None,
                    None,
                    "`Quotient::induct` theorem argument must resolve to a declared theorem"
                        .to_owned(),
                );
                return None;
            }
            for &argument in argument_handles {
                self.type_expression(argument, None);
            }
            return Some(TypeId::UNIT);
        }
        let quotient_call = matches!(quotient_member, Some("lift" | "define"));
        if quotient_call {
            for &argument in argument_handles {
                self.type_expression(argument, None);
            }
            let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
                if !call.machine_arguments.is_empty() {
                    &call.machine_arguments
                } else if call.callee.is_valid()
                    && let ExpressionNode::Name {
                        application: Some(application),
                        ..
                    } = self.ast.expressions.expression(call.callee)
                {
                    &application.arguments
                } else {
                    &[]
                };
            if let Some(operation) = static_arguments.first()
                && let Some(symbol) = self
                    .resolved
                    .static_argument_symbol(self.dense_index, operation)
                && let Some(signature) = self.symbol_type(symbol)
                && let Some(row) = self.typed.type_pool.row(signature)
                && row.kind == TypeKind::Machine
            {
                let result = TypeId::new(row.data_third).unwrap_or(TypeId::UNIT);
                return Some(self.quotient_operation_result(result, expected));
            }
            self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            return None;
        }

        let description = match (call.target_is_static
            && !call.receiver.is_valid()
            && argument_handles.len() == 1)
            .then(|| {
                self.resolved
                    .build_operation_for_expression(self.dense_index, handle)
            })
            .flatten()
        {
            Some(BuildOperation::ParameterDescription) => {
                Some(ReflectionDeclaration::ParameterInfo)
            }
            Some(BuildOperation::FieldDescription) => Some(ReflectionDeclaration::FieldInfo),
            Some(BuildOperation::CaseDescription) => Some(ReflectionDeclaration::CaseInfo),
            _ => None,
        };
        if let Some(expected) = description {
            let result =
                target_symbol.and_then(|target| self.product_description_result(target, expected));
            if result.is_none() {
                self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            }
            return result;
        }

        let callee_name = if !call.target.as_str(self.ast).is_empty() {
            call.target.as_str(self.ast)
        } else if call.callee.is_valid()
            && let ExpressionNode::Name { members, .. } =
                self.ast.expressions.expression(call.callee)
        {
            self.ast
                .expressions
                .identifier_path_members(*members)
                .last()
                .map_or("", |ident| ident.as_str(self.ast))
        } else {
            ""
        };
        if call.callee.is_valid() {
            self.check_visitor_binders(handle, call);
        }
        let qualified = (call.target_is_static && call.receiver.is_valid())
            || (call.callee.is_valid()
                && matches!(self.ast.expressions.expression(call.callee), ExpressionNode::Name { members, .. } if members.len() >= 2));
        let owner_symbol = if qualified {
            let receiver = call
                .receiver
                .is_valid()
                .then(|| {
                    self.resolved
                        .expression_symbol(self.dense_index, call.receiver)
                })
                .flatten();
            receiver
                .or(target_symbol)
                .map(|selected| self.method_owner(selected))
        } else {
            None
        };
        let mut receiver_type_arguments = Vec::new();
        if call.target_is_static && call.receiver.is_valid() {
            let arguments = match self.ast.expressions.expression(call.receiver) {
                ExpressionNode::Name {
                    application: Some(application),
                    ..
                } => {
                    for argument in application.arguments.iter() {
                        if let Some(value) = self.lower_static_machine_argument(argument, span) {
                            receiver_type_arguments.push(value);
                        }
                    }
                    None
                }
                ExpressionNode::RequirementBinding(binding) => Some(binding.trait_arguments),
                ExpressionNode::TypeExpression(reference) => {
                    match self.ast.type_references.type_reference(*reference) {
                        TypeReferenceNode::Generic { arguments, .. } => Some(*arguments),
                        TypeReferenceNode::Reference { .. }
                        | TypeReferenceNode::Constrained { .. }
                        | TypeReferenceNode::FixedArray { .. }
                        | TypeReferenceNode::Slice { .. }
                        | TypeReferenceNode::StaticSelection(_)
                        | TypeReferenceNode::ConstructorCarrier(_)
                        | TypeReferenceNode::Callable { .. }
                        | TypeReferenceNode::ConstExpression(_)
                        | TypeReferenceNode::Named(_)
                        | TypeReferenceNode::SomeOpening(_)
                        | TypeReferenceNode::Unit => None,
                    }
                }
                ExpressionNode::Match(_)
                | ExpressionNode::Block(_)
                | ExpressionNode::SavedSubject(_)
                | ExpressionNode::ArrayLiteral(_)
                | ExpressionNode::Atomic(_)
                | ExpressionNode::Binary(_)
                | ExpressionNode::Boolean(_)
                | ExpressionNode::Cast(_)
                | ExpressionNode::Call(_)
                | ExpressionNode::Float(_)
                | ExpressionNode::UndeterminedNaN(_)
                | ExpressionNode::Indexed(_)
                | ExpressionNode::Integer(_)
                | ExpressionNode::Membership(_)
                | ExpressionNode::Member(_)
                | ExpressionNode::Borrow(_)
                | ExpressionNode::Name { .. }
                | ExpressionNode::Range(_)
                | ExpressionNode::StructLiteral(_)
                | ExpressionNode::String(_)
                | ExpressionNode::Unary(_)
                | ExpressionNode::ZeroValue(_) => None,
            };
            if let Some(arguments) = arguments {
                for &argument in self.ast.type_references.type_reference_handles(arguments) {
                    if let Some(value) = self.lower_type_reference(argument, span) {
                        receiver_type_arguments.push(value);
                    }
                }
            }
        }

        if argument_handles.len() == 3
            && syntax_trees::root_bindings::is_root_binding_candidate(self.ast, call)
        {
            let _ = self.type_expression(argument_handles[0], None);
            if self
                .resolved
                .expression_symbol(self.dense_index, argument_handles[1])
                .is_some()
            {
                let _ = self.type_expression(argument_handles[1], None);
            }
            if self
                .resolved
                .expression_symbol(self.dense_index, argument_handles[2])
                .is_some()
            {
                let _ = self.type_expression(argument_handles[2], None);
            }
            return Some(TypeId::UNIT);
        }

        // Designated compiler-owned `Build::service::<Service>(builder)` always returns
        // `BoundaryServiceReference` even when another module defines a machine named `service`.
        let build_service = route.is_some_and(|route| {
            matches!(
                route.kind,
                CallRouteKind::DesignatedBuild(BuildCall::Service)
            )
        });
        if build_service && argument_handles.len() == 1 {
            for &arg_handle in argument_handles {
                let _ = self.type_expression(arg_handle, None);
            }
            let reference_type = self
                .lookup_data_symbol_by_name("BoundaryServiceReference")
                .map(|sym| self.typed.type_pool.intern_data(sym))
                .unwrap_or(TypeId::UNIT);
            return Some(reference_type);
        }

        // Built-in contract measure terms `separate(left, right, ...)` and `remainder(whole, kept)`
        // always take precedence inside contract clauses even when another module defines a user
        // machine with the same name.
        if self.in_contract
            && !call.receiver.is_valid()
            && !qualified
            && ((callee_name == "separate" && argument_handles.len() >= 2)
                || (callee_name == "remainder" && argument_handles.len() == 2))
        {
            let mut first_arg_type = None;
            for (idx, &arg_handle) in argument_handles.iter().enumerate() {
                let argument_type = self.type_expression(arg_handle, None);
                if idx == 0 {
                    first_arg_type = argument_type;
                }
            }
            return first_arg_type.or(Some(TypeId::UNIT));
        }

        let mut trait_call_bindings: Vec<(u32, TypeId)> = Vec::new();
        let mut inherited_method = None;
        let mut trait_method_generic_owner: Option<u32> = None;
        let mut selected_trait_method = None;
        let overloaded_trait_choice = if qualified
            && let Some(owner) = owner_symbol
            && self.find_trait_schema(owner.raw()).is_some_and(|schema| {
                schema
                    .methods
                    .iter()
                    .filter(|method| method.name.as_ref() == callee_name)
                    .count()
                    > 1
            }) {
            self.lookup_trait_method_for_call(
                owner.raw(),
                callee_name,
                argument_handles,
                &receiver_type_arguments,
            )
        } else {
            None
        };
        let callee_is_name = !call.callee.is_valid()
            || matches!(
                self.ast.expressions.expression(call.callee),
                ExpressionNode::Name { .. }
            );
        let callee_type = if let Some((method_id, sig, sig_handle, method_gen_owner)) =
            overloaded_trait_choice
        {
            if call.is_runtime_invoke {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    None,
                    format!(
                        "`invoke` requires a runtime machine value; call `{callee_name}` directly without `invoke`"
                    ),
                );
                return None;
            }
            selected_trait_method = Some(method_id);
            trait_method_generic_owner = Some(method_gen_owner);
            if let Some(member_sym) = self.resolved.boundary_member(sig_handle) {
                target_symbol = Some(member_sym);
                if let Some(slot) = call_slot {
                    self.write_call_target(slot, member_sym.raw());
                }
            }
            if !receiver_type_arguments.is_empty() {
                let raw_arguments: Vec<u32> =
                    receiver_type_arguments.iter().map(|ty| ty.raw()).collect();
                trait_call_bindings = generic_bindings_for_owner(
                    &self.generic_params,
                    method_id.trait_symbol,
                    &raw_arguments,
                );
            }
            Some(sig)
        } else if callee_is_name && let Some(symbol) = target_symbol {
            // A qualified call cannot select a local merely because the leaf matches.
            let local_name = if qualified { "" } else { callee_name };
            if call.is_runtime_invoke {
                if qualified {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        format!(
                            "`invoke` requires a runtime machine value; call static machine `{callee_name}` directly without `invoke`"
                        ),
                    );
                    return None;
                }
                let Some(local_entry) = self.lookup_local(Some(symbol), local_name) else {
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        None,
                        format!(
                            "`invoke` requires a runtime machine value; call static machine `{callee_name}` directly without `invoke`"
                        ),
                    );
                    return None;
                };
                Some(local_entry.type_id)
            } else {
                let static_signature = (!qualified)
                    .then(|| {
                        self.active_machine_states
                            .iter()
                            .rev()
                            .find(|(name, _)| *name == callee_name)
                            .map(|(_, sig)| *sig)
                    })
                    .flatten()
                    .or_else(|| {
                        let is_local_sym = self
                            .local_bindings
                            .iter()
                            .any(|binding| binding.symbol_id == Some(symbol));
                        (!is_local_sym).then(|| self.symbol_type(symbol)).flatten()
                    })
                    .or_else(|| {
                        // Alias and data declarations can precede machine signature
                        // registration, including for calls nested inside another
                        // static argument.
                        let machine = self.find_machine_for_symbol(symbol)?;
                        Some(self.lower_machine_signature(machine, symbol.raw()))
                    })
                    .or_else(|| {
                        // `const` generic callable parameter (e.g. `machine apply<const F: Step>(...) { F(x) }`).
                        self.active_generic_params
                            .iter()
                            .rev()
                            .find(|param| param.is_const && param.param_name.as_ref() == local_name)
                            .and_then(|param| param.const_type)
                    })
                    .or_else(|| {
                        // Named conformance member call (e.g. `SelectedCombine::probe(...)`).
                        let owner = owner_symbol?;
                        let entry = self.conformance_method_entry(owner, callee_name)?;
                        let sig = entry.signature;
                        let conf_sym = entry.conformance_symbol;
                        inherited_method = entry.inherited.map(|method| (conf_sym, method));
                        if !receiver_type_arguments.is_empty() {
                            let raw_arguments: Vec<u32> =
                                receiver_type_arguments.iter().map(|ty| ty.raw()).collect();
                            trait_call_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                conf_sym,
                                &raw_arguments,
                            );
                        }
                        Some(sig)
                    })
                    .or_else(|| {
                        // Trait / boundary-trait static call (e.g. `Mark::read()`, `Identity::<Value>::identity(...)`,
                        // or `const Implementation: Reading<Minimum>` -> `Implementation::read()`).
                        let owner = owner_symbol?;
                        let resolved_trait =
                            self.lookup_trait_method_by_symbol(owner.raw(), callee_name);
                        if let Some(method) = resolved_trait {
                            let trait_sym = method.id.trait_symbol;
                            let sig = method.signature_type;
                            let method_gen_owner = method.method_generic_owner;
                            selected_trait_method = Some(method.id);
                            trait_method_generic_owner = Some(method_gen_owner);
                            if !receiver_type_arguments.is_empty() {
                                let raw_arguments: Vec<u32> =
                                    receiver_type_arguments.iter().map(|ty| ty.raw()).collect();
                                trait_call_bindings = generic_bindings_for_owner(
                                    &self.generic_params,
                                    trait_sym,
                                    &raw_arguments,
                                );
                            }
                            return Some(sig);
                        }
                        if let Some(sig) = self.operation_field(owner.raw(), callee_name, None) {
                            if !receiver_type_arguments.is_empty() {
                                let raw_arguments: Vec<u32> =
                                    receiver_type_arguments.iter().map(|ty| ty.raw()).collect();
                                trait_call_bindings = generic_bindings_for_owner(
                                    &self.generic_params,
                                    owner.raw(),
                                    &raw_arguments,
                                );
                            }
                            return Some(sig);
                        }
                        let const_parameter_type = self
                            .generic_params
                            .by_param_symbol(owner)
                            .filter(|param| param.is_const)
                            .and_then(|param| param.const_type)?;
                        let trait_row = self.typed.type_pool.row(const_parameter_type)?;
                        if !matches!(trait_row.kind, TypeKind::Data | TypeKind::GenericInstance) {
                            return None;
                        }
                        let trait_sym = trait_row.data_first;
                        if trait_row.kind == TypeKind::GenericInstance {
                            let raw_arguments = self
                                .typed
                                .type_pool
                                .arguments_slice(trait_row.data_second, trait_row.data_third)
                                .to_vec();
                            trait_call_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                trait_sym,
                                &raw_arguments,
                            );
                        }
                        if let Some(method) =
                            self.lookup_trait_method_by_symbol(trait_sym, callee_name)
                        {
                            selected_trait_method = Some(method.id);
                            let sig = method.signature_type;
                            let method_gen_owner = method.method_generic_owner;
                            trait_method_generic_owner = Some(method_gen_owner);
                            return Some(sig);
                        }
                        self.operation_field(trait_sym, callee_name, None)
                    });
                if static_signature.is_none()
                    && !qualified
                    && let Some(local_entry) = self.lookup_local(Some(symbol), local_name)
                    && self
                        .typed
                        .type_pool
                        .kind(self.typed.type_pool.peel_references(local_entry.type_id))
                        == Some(TypeKind::Machine)
                {
                    if self.in_mathematical_definition {
                        let local_type_id = local_entry.type_id;
                        for &arg in argument_handles {
                            let _ = self.type_expression(arg, None);
                        }
                        let arrow_ty = self.typed.type_pool.peel_references(local_type_id);
                        let Some(arrow_row) = self.typed.type_pool.row(arrow_ty) else {
                            return Some(TypeId::UNIT);
                        };
                        let params: Vec<TypeId> = self
                            .typed
                            .type_pool
                            .arguments_slice(arrow_row.data_first, arrow_row.data_second)
                            .iter()
                            .copied()
                            .filter_map(TypeId::new)
                            .collect();
                        let ret_ty = TypeId::new(arrow_row.data_third).unwrap_or(TypeId::UNIT);
                        return if argument_handles.len() < params.len() {
                            Some(
                                self.typed
                                    .type_pool
                                    .intern_machine(&params[argument_handles.len()..], ret_ty),
                            )
                        } else {
                            Some(ret_ty)
                        };
                    }
                    self.record_diagnostic(
                        TypeRefusalKind::NotCallable,
                        span,
                        None,
                        Some(local_entry.type_id),
                        format!(
                            "runtime machine value `{callee_name}` must be called with `invoke`: `invoke {callee_name}(...)`"
                        ),
                    );
                    return None;
                } else {
                    static_signature
                }
            }
        } else if call.target_is_static
            && let Some(owner) = owner_symbol
        {
            if call.is_runtime_invoke {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    None,
                    format!(
                        "`invoke` requires a runtime machine value; call `{callee_name}` directly without `invoke`"
                    ),
                );
                return None;
            }
            self.conformance_method_entry(owner, callee_name)
                .map(|entry| {
                    let sig = entry.signature;
                    let conf_sym = entry.conformance_symbol;
                    inherited_method = entry.inherited.map(|method| (conf_sym, method));
                    if !receiver_type_arguments.is_empty() {
                        let raw_arguments: Vec<u32> =
                            receiver_type_arguments.iter().map(|ty| ty.raw()).collect();
                        trait_call_bindings = generic_bindings_for_owner(
                            &self.generic_params,
                            conf_sym,
                            &raw_arguments,
                        );
                    }
                    sig
                })
                .or_else(|| {
                    if let Some(method) =
                        self.lookup_trait_method_by_symbol(owner.raw(), callee_name)
                    {
                        selected_trait_method = Some(method.id);
                        let trait_sym = method.id.trait_symbol;
                        let sig = method.signature_type;
                        trait_method_generic_owner = Some(method.method_generic_owner);
                        if !receiver_type_arguments.is_empty() {
                            let raw_arguments: Vec<u32> =
                                receiver_type_arguments.iter().map(|ty| ty.raw()).collect();
                            trait_call_bindings = generic_bindings_for_owner(
                                &self.generic_params,
                                trait_sym,
                                &raw_arguments,
                            );
                        }
                        return Some(sig);
                    }
                    self.operation_field(owner.raw(), callee_name, None)
                })
        } else if call.callee.is_valid() {
            let expression_type = self.type_expression(call.callee, None);
            if !call.is_runtime_invoke
                && !self.in_contract
                && let Some(ty) = expression_type
                && self
                    .typed
                    .type_pool
                    .kind(self.typed.type_pool.peel_references(ty))
                    == Some(TypeKind::Machine)
            {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    Some(ty),
                    "runtime machine values must be called with `invoke`".to_owned(),
                );
                return None;
            }
            expression_type
        } else {
            if call.is_runtime_invoke {
                self.record_diagnostic(
                    TypeRefusalKind::NotCallable,
                    span,
                    None,
                    None,
                    "`invoke` requires a runtime machine value; call static machines directly without `invoke`".to_owned(),
                );
                return None;
            }
            let state_name = call.target.as_str(self.ast);
            self.active_machine_states
                .iter()
                .rev()
                .find(|(name, _)| *name == state_name)
                .map(|(_, sig)| *sig)
        };

        let Some(signature_type) = callee_type else {
            // If Stage 02 resolved the call to a builtin / proof-kernel symbol (not a user Machine),
            // type its arguments cleanly without emitting a spurious NotCallable refusal.
            if let Some(target) = target_symbol {
                let math_def_params = self
                    .resolved
                    .mathematical_definitions
                    .iter()
                    .find(|(symbol, _)| *symbol == target)
                    .map(|&(_, math_handle)| {
                        self.ast.items.mathematical_parameters(
                            self.ast
                                .root_mathematical_definition(math_handle)
                                .parameters,
                        )
                    });
                let mut typed_arguments = Vec::with_capacity(argument_handles.len());
                for (position, &arg) in argument_handles.iter().enumerate() {
                    let arg_is_erased = math_def_params
                        .and_then(|params| params.get(position))
                        .is_some_and(|&param_handle| {
                            self.ast
                                .items
                                .mathematical_parameter(param_handle)
                                .relevance
                                == language_core::BindingRelevance::Erased
                        });
                    let previous_in_math = self.in_mathematical_definition;
                    if arg_is_erased {
                        self.in_mathematical_definition = true;
                    }
                    let arg_ty = self.type_expression(arg, None);
                    self.in_mathematical_definition = previous_in_math;
                    typed_arguments.push((arg, arg_ty));
                }
                if matches!(
                    route.map(|route| route.kind),
                    Some(CallRouteKind::DataLayout(_))
                ) {
                    for (arg_handle, arg_type) in typed_arguments {
                        if let Some(arg_ty) = arg_type {
                            let peeled = self.typed.type_pool.peel_references(arg_ty);
                            self.reject_unsized_boolean_storage(
                                peeled,
                                "layout query (`size_of` / `align_of`)",
                                self.ast.expressions.source_span(arg_handle),
                            );
                        }
                    }
                    let arguments = if call.machine_arguments.is_empty()
                        && call.callee.is_valid()
                        && let ExpressionNode::Name {
                            application: Some(application),
                            ..
                        } = self.ast.expressions.expression(call.callee)
                    {
                        &application.arguments[..]
                    } else {
                        &call.machine_arguments[..]
                    };
                    for (ordinal, argument) in arguments.iter().enumerate() {
                        if argument.type_reference.is_valid() {
                            if let Some(ty) =
                                self.lower_type_reference(argument.type_reference, span)
                            {
                                self.reject_unsized_boolean_storage(
                                    ty,
                                    "layout query (`size_of` / `align_of`)",
                                    span,
                                );
                            }
                        } else if let Some(ty) = self.lower_static_machine_argument(argument, span)
                        {
                            self.reject_unsized_boolean_storage(
                                ty,
                                "layout query (`size_of` / `align_of`)",
                                span,
                            );
                            if let Some(slot) = call_slot {
                                self.write_applied_call_argument(slot, ordinal as u32, ty);
                            }
                            if let Some(slot) = self.dense_index.expression_slot(call.callee) {
                                self.write_expression_type(slot, ty);
                            }
                        }
                    }
                    return Some(TypeId::U64);
                }
                return match self.resolved.intrinsic(target.raw()) {
                    Some(IntrinsicDeclaration::CodeLayout) => {
                        if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(application),
                                ..
                            } = self.ast.expressions.expression(call.callee)
                        {
                            for static_argument in application.arguments.iter() {
                                if static_argument.type_reference.is_valid() {
                                    let _ = self
                                        .lower_type_reference(static_argument.type_reference, span);
                                }
                            }
                        }
                        for static_argument in call.machine_arguments.iter() {
                            if static_argument.type_reference.is_valid() {
                                let _ =
                                    self.lower_type_reference(static_argument.type_reference, span);
                            }
                        }
                        let layout_symbol = self
                            .resolved
                            .intrinsics
                            .iter()
                            .find_map(|&(sym, kind)| {
                                (kind == IntrinsicDeclaration::CodeLayoutRecord)
                                    .then_some(sym.raw())
                            })
                            .or_else(|| {
                                self.lookup_data_symbol_by_name_in("CodeLayout", span.source_id)
                            });
                        let layout_type = layout_symbol
                            .map(|sym| self.typed.type_pool.intern_data(sym))
                            .unwrap_or(TypeId::UNIT);
                        Some(layout_type)
                    }
                    _ if build_service => {
                        let reference_type = self
                            .lookup_data_symbol_by_name("BoundaryServiceReference")
                            .map(|sym| self.typed.type_pool.intern_data(sym))
                            .unwrap_or(TypeId::UNIT);
                        Some(reference_type)
                    }
                    Some(IntrinsicDeclaration::Identity | IntrinsicDeclaration::Predicate) => {
                        Some(TypeId::BOOL)
                    }
                    Some(
                        intrinsic @ (IntrinsicDeclaration::ProofAbsurd
                        | IntrinsicDeclaration::ProofBoxIntro
                        | IntrinsicDeclaration::ProofUnbox
                        | IntrinsicDeclaration::ProofOpenBox
                        | IntrinsicDeclaration::ProofSquashIntro
                        | IntrinsicDeclaration::ProofOpenSquash
                        | IntrinsicDeclaration::ProofReflexivity
                        | IntrinsicDeclaration::ProofEliminateIdentity),
                    ) => {
                        if !self.in_contract && !self.in_mathematical_definition {
                            self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
                            return None;
                        }
                        let mut static_type_args = Vec::new();
                        if call.callee.is_valid()
                            && let ExpressionNode::Name {
                                application: Some(application),
                                ..
                            } = self.ast.expressions.expression(call.callee)
                        {
                            for static_argument in application.arguments.iter() {
                                if static_argument.type_reference.is_valid()
                                    && let Some(ty) = self
                                        .lower_type_reference(static_argument.type_reference, span)
                                {
                                    static_type_args.push(ty);
                                }
                            }
                        }
                        for static_argument in call.machine_arguments.iter() {
                            if static_argument.type_reference.is_valid()
                                && let Some(ty) =
                                    self.lower_type_reference(static_argument.type_reference, span)
                            {
                                static_type_args.push(ty);
                            }
                        }
                        if matches!(
                            intrinsic,
                            IntrinsicDeclaration::ProofSquashIntro
                                | IntrinsicDeclaration::ProofBoxIntro
                        ) {
                            let data_name = if intrinsic == IntrinsicDeclaration::ProofSquashIntro {
                                "Squash"
                            } else {
                                "Box"
                            };
                            let inner_ty = static_type_args
                                .last()
                                .copied()
                                .or_else(|| typed_arguments.first().and_then(|&(_, ty)| ty));
                            if let (Some(data_sym), Some(inner)) =
                                (self.lookup_data_symbol_by_name(data_name), inner_ty)
                            {
                                return Some(
                                    self.typed
                                        .type_pool
                                        .intern_generic_instance(data_sym, &[inner.raw()]),
                                );
                            }
                        }
                        Some(TypeId::BOOL)
                    }
                    Some(IntrinsicDeclaration::ProofMaximumLevel) => {
                        if !self.in_contract
                            && !self.in_mathematical_definition
                            && self.type_argument_depth == 0
                        {
                            self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
                            return None;
                        }
                        Some(TypeId::U64)
                    }
                    Some(
                        IntrinsicDeclaration::Snapshot
                        | IntrinsicDeclaration::Old
                        | IntrinsicDeclaration::Remainder,
                    ) => argument_handles
                        .first()
                        .and_then(|&arg| self.dense_index.expression_slot(arg))
                        .and_then(|slot| self.read_expression_type(slot))
                        .or(Some(TypeId::UNIT)),
                    Some(IntrinsicDeclaration::Embed) => Some(TypeId::UNTYPED_INT),
                    Some(IntrinsicDeclaration::Extent) => Some(TypeId::U64),
                    Some(IntrinsicDeclaration::Address) => Some(TypeId::ADDRESS),
                    _ if !call.receiver.is_valid() && call.target.as_str(self.ast) == "no_wrap" => {
                        Some(TypeId::BOOL)
                    }
                    _ if let Some(&(_, math_handle)) = self
                        .resolved
                        .mathematical_definitions
                        .iter()
                        .find(|(symbol, _)| *symbol == target) =>
                    {
                        let math_def = self.ast.root_mathematical_definition(math_handle);
                        let math_owner = target.raw();
                        let explicit_math_arguments = self.lower_explicit_call_type_arguments(
                            handle,
                            call,
                            Some(math_owner),
                            span,
                        );
                        let owner_params: Vec<_> =
                            self.generic_params.for_owner(math_owner).cloned().collect();
                        let mut math_bindings = Vec::new();
                        if !explicit_math_arguments.is_empty() && !owner_params.is_empty() {
                            let omitted = owner_params
                                .len()
                                .saturating_sub(explicit_math_arguments.len());
                            for (param, &raw_arg) in owner_params
                                .iter()
                                .skip(omitted)
                                .zip(explicit_math_arguments.iter())
                            {
                                if let Some(arg_ty) = TypeId::new(raw_arg) {
                                    math_bindings.push((param.param_index, arg_ty));
                                    if let Some(param_sym) = param.param_symbol {
                                        math_bindings.push((param_sym.raw(), arg_ty));
                                    }
                                }
                            }
                        }
                        let saved_generics =
                            self.push_generic_parameters(math_owner, math_def.type_parameters);
                        let saved_math_locals = self.local_bindings.len();
                        let math_parameters =
                            self.ast.items.mathematical_parameters(math_def.parameters);
                        let mut formal_param_types = Vec::with_capacity(math_parameters.len());
                        let mut formal_param_erased = Vec::with_capacity(math_parameters.len());
                        for &param_handle in math_parameters {
                            let param = self.ast.items.mathematical_parameter(param_handle);
                            let param_type = if param.ty.is_valid() {
                                self.lower_mathematical_field_type(param.ty, span)
                                    .unwrap_or(TypeId::UNIT)
                            } else {
                                TypeId::UNIT
                            };
                            formal_param_types.push(param_type);
                            formal_param_erased
                                .push(param.relevance == language_core::BindingRelevance::Erased);
                            self.local_bindings.push(LocalBindingEntry {
                                type_reference: TypeReferenceHandle::invalid(),
                                symbol_id: self.resolved.parameter_symbol(param.name.source_span()),
                                name_text: param.name.as_str(self.ast),
                                type_id: param_type,
                                domain: None,
                                domain_unknown: false,
                                is_parameter: true,
                            });
                        }
                        if !owner_params.is_empty() {
                            for (&formal_ty, &(_, actual_ty)) in
                                formal_param_types.iter().zip(typed_arguments.iter())
                            {
                                if let Some(actual) = actual_ty {
                                    infer_generic_bindings(
                                        &mut self.typed.type_pool,
                                        &self.generic_params,
                                        math_owner,
                                        formal_ty,
                                        actual,
                                        &mut math_bindings,
                                    );
                                }
                            }
                        }
                        let result_ty = if math_def.result.is_valid() {
                            match self.ast.items.mathematical_type(math_def.result) {
                                syntax_trees::item::MathematicalTypeNode::Ordinary(type_ref)
                                    if type_ref.is_valid() =>
                                {
                                    let is_dependent_expr = matches!(
                                        self.ast.type_references.type_reference(*type_ref),
                                        TypeReferenceNode::ConstExpression(_)
                                    );
                                    let is_prop_sort = matches!(
                                        self.resolved
                                            .type_symbol(self.dense_index, *type_ref)
                                            .and_then(|symbol| self
                                                .resolved
                                                .intrinsic(symbol.raw())),
                                        Some(
                                            IntrinsicDeclaration::Strict
                                                | IntrinsicDeclaration::Proposition
                                                | IntrinsicDeclaration::UniverseLevel
                                                | IntrinsicDeclaration::Identity
                                                | IntrinsicDeclaration::TypeWitness
                                                | IntrinsicDeclaration::ProofEmpty
                                        )
                                    );
                                    if is_dependent_expr || is_prop_sort {
                                        TypeId::BOOL
                                    } else {
                                        self.lower_type_reference(*type_ref, span)
                                            .unwrap_or(TypeId::BOOL)
                                    }
                                }
                                syntax_trees::item::MathematicalTypeNode::Arrow { .. } => self
                                    .lower_mathematical_field_type(math_def.result, span)
                                    .unwrap_or(TypeId::UNIT),
                                syntax_trees::item::MathematicalTypeNode::Application {
                                    ..
                                } => TypeId::BOOL,
                                syntax_trees::item::MathematicalTypeNode::Ordinary(_) => {
                                    TypeId::BOOL
                                }
                            }
                        } else {
                            TypeId::BOOL
                        };
                        let has_requires = self
                            .ast
                            .items
                            .capability_contracts(math_def.contracts)
                            .iter()
                            .any(|contract| {
                                matches!(
                                    contract.kind,
                                    syntax_trees::item::CapabilityContractKind::Requires
                                )
                            });
                        let is_executable_context =
                            !self.in_contract && !self.in_mathematical_definition;
                        let is_full_application = argument_handles.len() == math_parameters.len();
                        if is_executable_context
                            && is_full_application
                            && let Some(slot) = call_slot
                        {
                            self.write_call_target(slot, target.raw());
                            for param in &owner_params {
                                if let Some(&(_, bound_ty)) =
                                    math_bindings.iter().find(|&&(key, _)| {
                                        key == param.param_index
                                            || param
                                                .param_symbol
                                                .is_some_and(|sym| key == sym.raw())
                                    })
                                {
                                    self.write_applied_call_argument(
                                        slot,
                                        param.param_index,
                                        bound_ty,
                                    );
                                }
                            }
                        }
                        let final_type = if argument_handles.len() < math_parameters.len() {
                            if has_requires {
                                self.local_bindings.truncate(saved_math_locals);
                                self.active_generic_params.truncate(saved_generics);
                                self.record_refusal(
                                    TypeRefusalKind::ContractMismatch,
                                    span,
                                    None,
                                    None,
                                );
                                return None;
                            }
                            let mut remaining_param_types =
                                Vec::with_capacity(math_parameters.len() - argument_handles.len());
                            for &param_handle in &math_parameters[argument_handles.len()..] {
                                let param = self.ast.items.mathematical_parameter(param_handle);
                                let parameter_type = if param.ty.is_valid() {
                                    self.lower_mathematical_field_type(param.ty, span)
                                        .unwrap_or(TypeId::UNIT)
                                } else {
                                    TypeId::UNIT
                                };
                                remaining_param_types.push(parameter_type);
                            }
                            self.typed
                                .type_pool
                                .intern_machine(&remaining_param_types, result_ty)
                        } else {
                            result_ty
                        };
                        self.local_bindings.truncate(saved_math_locals);
                        self.active_generic_params.truncate(saved_generics);
                        if is_executable_context && is_full_application {
                            for (&(arg_handle, actual_ty), (&formal_ty, &erased)) in typed_arguments
                                .iter()
                                .zip(formal_param_types.iter().zip(formal_param_erased.iter()))
                            {
                                if erased {
                                    continue;
                                }
                                let expected_param = if math_bindings.is_empty() {
                                    formal_ty
                                } else {
                                    substitute_type(
                                        &mut self.typed.type_pool,
                                        formal_ty,
                                        &math_bindings,
                                    )
                                };
                                if matches!(
                                    actual_ty,
                                    Some(TypeId::UNTYPED_INT | TypeId::UNTYPED_FLOAT)
                                ) && expected_param != TypeId::UNIT
                                {
                                    let _ = self.type_expression(arg_handle, Some(expected_param));
                                }
                            }
                        }
                        let substituted = if math_bindings.is_empty() {
                            final_type
                        } else {
                            substitute_type(&mut self.typed.type_pool, final_type, &math_bindings)
                        };
                        Some(substituted)
                    }
                    _ => Some(TypeId::UNIT),
                };
            }
            self.record_refusal(TypeRefusalKind::NotCallable, span, None, None);
            return None;
        };

        if let Some(target) = target_symbol {
            let intrinsic = self.resolved.intrinsic(target.raw());
            if intrinsic == Some(IntrinsicDeclaration::SecretSelect) {
                return self.type_secret_select_call(argument_handles, span, expected);
            }
            if intrinsic == Some(IntrinsicDeclaration::SecretDeclassify) {
                return self.type_secret_declassify_call(argument_handles, span);
            }
        }

        if let Some(method) = selected_trait_method
            && method.trait_symbol != 0
            && let Some(slot) = call_slot
        {
            self.write_trait_method(slot, method);
        }

        // Reflection primitives `|reflect|::callable(decl)`, `|reflect|::field(decl)`, and
        // `|reflect|::parameter(decl)` declare a placeholder `declaration: ()` parameter while
        // accepting any declaration path.
        if target_symbol.is_some_and(|symbol| {
            self.resolved.intrinsic(symbol.raw()) == Some(IntrinsicDeclaration::Reflection)
                || self
                    .product_description_result(symbol, ReflectionDeclaration::FieldCollection)
                    .is_some()
                || self
                    .product_description_result(symbol, ReflectionDeclaration::CaseInfo)
                    .is_some()
        }) && argument_handles.len() == 1
            && let Some(sig_row) = self.typed.type_pool.row(signature_type)
            && sig_row.kind == TypeKind::Machine
            && sig_row.data_second == 1
            && self
                .typed
                .type_pool
                .arguments_slice(sig_row.data_first, sig_row.data_second)
                .first()
                .copied()
                == Some(TypeId::UNIT.raw())
        {
            return TypeId::new(sig_row.data_third);
        }

        if let Some((conformance_symbol, method)) = inherited_method
            && let Some(expression_slot) = call_slot
        {
            // Close the supplier in its defining scope, before the method can shadow it.
            let trait_application =
                self.substitute_and_expand_aliases(method.application, &trait_call_bindings, span);
            self.write_trait_default_call(typed_trees::side_table::TraitDefaultCall {
                expression_slot,
                conformance_symbol,
                trait_application,
                signature_index: method.signature_index,
                member_index: method.member_index,
            });
            trait_method_generic_owner = Some(method.method_owner);
        }
        let callback = target_symbol.and_then(|target| {
            self.active_generic_params
                .iter()
                .rev()
                .find(|parameter| parameter.is_const && parameter.param_symbol == Some(target))
                .map(|parameter| (parameter.owner_symbol, parameter.param_index))
        });
        let callback_owner =
            callback.and_then(|slot| self.callback_generic_owners.get(slot).copied());
        let generic_owner = trait_method_generic_owner
            .or(callback_owner)
            .or_else(|| target_symbol.map(SymbolId::raw));
        let explicit_arguments =
            self.lower_explicit_call_type_arguments(handle, call, generic_owner, span);
        let static_arguments: &[StaticMachineArgument] = if !call.machine_arguments.is_empty() {
            &call.machine_arguments
        } else if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(app),
                ..
            } = self.ast.expressions.expression(call.callee)
        {
            &app.arguments
        } else {
            &[]
        };
        if callback.is_some()
            && self.typed.type_pool.kind(signature_type) == Some(TypeKind::Machine)
        {
            let expected_static_count =
                callback_owner.map_or(0, |owner| self.generic_params.owner_count(owner));
            let received_static_count = static_arguments.len();
            if received_static_count != expected_static_count {
                self.record_diagnostic(
                    TypeRefusalKind::ArityMismatch,
                    span,
                    None,
                    None,
                    format!(
                        "callable `{callee_name}` requires {expected_static_count} static argument(s) and received {received_static_count}"
                    ),
                );
            }
        }
        if let Some(owner) = generic_owner
            && !static_arguments.is_empty()
        {
            let call_bindings =
                generic_bindings_for_owner(&self.generic_params, owner, &explicit_arguments);
            {
                self.check_boolean_arguments(owner, static_arguments, &call_bindings, span);
                let has_const_callable_parameter =
                    self.generic_params.for_owner(owner).any(|entry| {
                        entry.is_const
                            && entry.const_type.is_some_and(|ty| {
                                self.typed.type_pool.kind(ty) == Some(TypeKind::Machine)
                            })
                    });
                let owner_const_callable_parameters: Vec<(u32, std::sync::Arc<str>, TypeId)> =
                    if has_const_callable_parameter {
                        self.generic_params
                            .for_owner(owner)
                            .filter(|entry| entry.is_const)
                            .filter_map(|entry| {
                                let const_type = entry.const_type?;
                                (self.typed.type_pool.kind(const_type) == Some(TypeKind::Machine))
                                    .then_some((
                                        entry.param_index,
                                        entry.param_name.clone(),
                                        const_type,
                                    ))
                            })
                            .collect()
                    } else {
                        Vec::new()
                    };
                for (param_index, param_name, expected_machine_ty) in
                    owner_const_callable_parameters
                {
                    let Some(argument) = static_arguments.get(param_index as usize) else {
                        continue;
                    };
                    if argument.application.is_some() {
                        continue;
                    }
                    let Some(selected) = self
                        .resolved
                        .static_argument_symbol(self.dense_index, argument)
                    else {
                        continue;
                    };
                    if !self
                        .top_level_machine_by_symbol
                        .contains_key(selected.raw())
                    {
                        continue;
                    }
                    let expected_param_count = self
                        .callback_generic_owners
                        .get((owner, param_index))
                        .map_or(0, |&sig_owner| self.generic_params.owner_count(sig_owner));
                    let actual_param_count = self.generic_params.owner_count(selected.raw());
                    if expected_param_count != actual_param_count {
                        let supplied_name = argument
                            .path
                            .last()
                            .map_or("callable", |ident| ident.as_str(self.ast));
                        self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            span,
                            Some(expected_machine_ty),
                            self.symbol_type(selected),
                            format!(
                                "machine `{supplied_name}` cannot satisfy `{param_name}`: its static parameters do not match"
                            ),
                        );
                    }
                }
                let requirements: Vec<_> = if self.const_param_callable_requirements.is_empty() {
                    Vec::new()
                } else {
                    self.const_param_callable_requirements
                        .iter()
                        .filter(|(candidate, ..)| *candidate == owner)
                        .cloned()
                        .collect()
                };
                for (_, position, required, arguments) in requirements {
                    let Some(argument) = static_arguments.get(position as usize) else {
                        continue;
                    };
                    let Some(selected) = self
                        .resolved
                        .static_argument_symbol(self.dense_index, argument)
                    else {
                        continue;
                    };
                    let Some(name) = argument.selected_members(self.ast).last() else {
                        continue;
                    };
                    let Some(required_owner) = SymbolId::new(required.trait_symbol) else {
                        continue;
                    };
                    let Some(required_method) = self
                        .find_trait_schema(required.trait_symbol)
                        .and_then(|schema| schema.methods.get(required.signature_index as usize))
                        .map(|member| member.name.clone())
                    else {
                        self.record_refusal(
                            TypeRefusalKind::ContractMismatch,
                            name.source_span(),
                            None,
                            None,
                        );
                        continue;
                    };
                    let expected: Vec<TypeId> = arguments
                        .iter()
                        .map(|&argument| {
                            substitute_type(&mut self.typed.type_pool, argument, &call_bindings)
                        })
                        .collect();
                    let matches_arguments = |actual: &[TypeId]| {
                        actual.len() == expected.len()
                            && actual.iter().zip(&expected).all(|(&supplied, &required)| {
                                self.types_compatible_for_conformance(required, supplied, 0)
                            })
                    };
                    if let Some(implementation) = self.resolved.conformance_member_owner(selected) {
                        let supplied = self.read_projected_method(selected.raw());
                        let application = self
                            .conformance_keys
                            .iter()
                            .find(|key| key.alias_symbol == Some(implementation));
                        if application.is_some_and(|key| {
                            !self.callback_lifetimes_match(
                                &key.lifetimes,
                                argument,
                                &arguments,
                                static_arguments,
                            )
                        }) {
                            let parameter = self
                                .generic_params
                                .param_by_index(owner, position)
                                .map(|parameter| parameter.param_name.as_ref())
                                .expect("registered callback parameter");
                            self.record_diagnostic(TypeRefusalKind::ContractMismatch, name.source_span(), None, None,
                                format!("callback must satisfy the exact requirement of `{parameter}` including lifetime arguments"));
                        } else if supplied != Some(required)
                            || !application
                                .is_some_and(|key| matches_arguments(&key.argument_types))
                        {
                            let binding = supplied
                                .and_then(|method| {
                                    let schema = self.find_trait_schema(method.trait_symbol)?;
                                    let member =
                                        schema.methods.get(method.signature_index as usize)?;
                                    Some(format!("{}::{}", schema.name, member.name))
                                })
                                .unwrap_or_else(|| "unresolved requirement".to_owned());
                            self.record_diagnostic(TypeRefusalKind::ContractMismatch, name.source_span(), None, None,
                                format!("callback is bound to `{binding}` with a different requirement or application"));
                        }
                    } else if self
                        .top_level_machine_by_symbol
                        .contains_key(selected.raw())
                    {
                        let satisfies = self.machine_satisfies.iter().any(
                            |(machine, contract, method, actual, lifetimes)| {
                                *machine == selected
                                    && self.trait_inherits_or_equals(*contract, required_owner)
                                    && (method.is_empty() || *method == required_method)
                                    && matches_arguments(actual)
                                    && self.callback_lifetimes_match(
                                        lifetimes,
                                        argument,
                                        &arguments,
                                        static_arguments,
                                    )
                            },
                        );
                        if !satisfies {
                            let parameter = self
                                .generic_params
                                .param_by_index(owner, position)
                                .map(|parameter| parameter.param_name.as_ref())
                                .expect("registered callback parameter");
                            self.record_diagnostic(
                            TypeRefusalKind::ContractMismatch,
                            name.source_span(),
                            None,
                            None,
                            format!(
                                "callback `{}` must satisfy the exact requirement of `{parameter}`",
                                name.as_str(self.ast)
                            ),
                        );
                        }
                    }
                }
            }
        }
        let mut bindings = trait_call_bindings;
        if let (Some(owner), false) = (generic_owner, explicit_arguments.is_empty()) {
            bindings.extend(generic_bindings_for_owner(
                &self.generic_params,
                owner,
                &explicit_arguments,
            ));
            let const_entries: Vec<(u32, Option<TypeId>)> = self
                .generic_params
                .for_owner(owner)
                .filter(|entry| entry.is_const)
                .map(|entry| (entry.param_index, entry.const_type))
                .collect();
            let total_entries = self.generic_params.owner_count(owner);
            let align_const = explicit_arguments.len() < total_entries
                && explicit_arguments.len() == const_entries.len();
            for (const_idx, (param_index, const_ty_opt)) in const_entries.into_iter().enumerate() {
                let argument_position = if align_const {
                    const_idx
                } else {
                    param_index as usize
                };
                if let (Some(formal_const_ty), Some(&arg_raw)) =
                    (const_ty_opt, explicit_arguments.get(argument_position))
                    && let Some(actual_arg_ty) = TypeId::new(arg_raw)
                {
                    infer_generic_bindings(
                        &mut self.typed.type_pool,
                        &self.generic_params,
                        owner,
                        formal_const_ty,
                        actual_arg_ty,
                        &mut bindings,
                    );
                }
            }
        }

        if let Some(method_owner) = trait_method_generic_owner {
            let matched_method = if let Some(selected) = selected_trait_method {
                self.find_trait_schema(selected.trait_symbol)
                    .and_then(|schema| schema.methods.get(selected.signature_index as usize))
                    .filter(|method| method.id == selected)
                    .map(|method| (method.signature_handle, method.parameter_domains.clone()))
            } else {
                self.trait_schemas
                    .iter()
                    .rev()
                    .flat_map(|schema| schema.methods.iter())
                    .find(|method| method.method_generic_owner == method_owner)
                    .map(|method| (method.signature_handle, method.parameter_domains.clone()))
            };
            if let Some((sig_handle, param_domains)) = matched_method {
                for (index, &arg_handle) in argument_handles.iter().enumerate() {
                    if let Some(Some(expected_domain)) = param_domains.get(index)
                        && self.is_pure_nominal_domain(*expected_domain)
                        && let Some(supplied) = self.known_supplied_domain(arg_handle)
                        && supplied != Some(*expected_domain)
                    {
                        let message = self.domain_constraint_message(
                            Some(*expected_domain),
                            supplied,
                            Destination::Argument,
                        );
                        self.record_diagnostic(
                            TypeRefusalKind::DomainConstraint,
                            self.ast.expressions.source_span(arg_handle),
                            None,
                            None,
                            message,
                        );
                    }
                }
                if !static_arguments.is_empty() {
                    self.check_const_callable_ensures_for_signature(
                        sig_handle,
                        static_arguments,
                        span,
                    );
                }
            }
        }
        let result = self.check_signature_call_with_destination(
            handle,
            signature_type,
            generic_owner,
            None,
            argument_handles,
            &mut bindings,
            expected,
            (destination, span),
        );
        // Value arguments can infer parameters used inside a callback binder.
        // Compare both signatures only after those substitutions are known.
        if let Some(owner) = generic_owner
            && !static_arguments.is_empty()
        {
            self.check_const_trait_arguments(owner, static_arguments, &bindings, span);
        }
        result
    }

    pub(super) fn check_signature_call(
        &mut self,
        handle: ExpressionHandle,
        signature_type: TypeId,
        generic_owner: Option<u32>,
        receiver: Option<(ExpressionHandle, TypeId)>,
        argument_handles: &[ExpressionHandle],
        bindings: &mut Vec<(u32, TypeId)>,
        span: SourceSpan,
    ) -> Option<TypeId> {
        self.check_signature_call_with_destination(
            handle,
            signature_type,
            generic_owner,
            receiver,
            argument_handles,
            bindings,
            None,
            (Destination::Value, span),
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn check_signature_call_with_destination(
        &mut self,
        handle: ExpressionHandle,
        signature_type: TypeId,
        generic_owner: Option<u32>,
        receiver: Option<(ExpressionHandle, TypeId)>,
        argument_handles: &[ExpressionHandle],
        bindings: &mut Vec<(u32, TypeId)>,
        expected_return: Option<TypeId>,
        (call_destination, span): (Destination, SourceSpan),
    ) -> Option<TypeId> {
        // Unwrap callable type aliases (e.g. `data StepFn<S> = machine(...)`)
        // when calling a field/value of that alias type like `(s.step)(s.state)`.
        let mut signature_type = self.typed.type_pool.peel_references(signature_type);
        if let Some(row) = self.typed.type_pool.row(signature_type)
            && matches!(row.kind, TypeKind::GenericInstance | TypeKind::Data)
            && let Some(alias_sym) = SymbolId::new(row.data_first)
            && let Some(expanded) = self.symbol_type(alias_sym)
            && self.typed.type_pool.kind(expanded) == Some(TypeKind::Machine)
        {
            if row.kind == TypeKind::GenericInstance {
                let alias_arguments = self
                    .typed
                    .type_pool
                    .arguments_slice(row.data_second, row.data_third);
                let alias_bindings = generic_bindings_for_owner(
                    &self.generic_params,
                    row.data_first,
                    alias_arguments,
                );
                bindings.extend(alias_bindings);
            }
            signature_type = expanded;
        }
        let Some(signature_row) = self.typed.type_pool.row(signature_type) else {
            self.record_refusal(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(signature_type),
            );
            return None;
        };
        if signature_row.kind != TypeKind::Machine {
            if self.in_mathematical_definition
                && receiver.is_none()
                && matches!(
                    signature_row.kind,
                    TypeKind::Unit | TypeKind::Bool | TypeKind::GenericParam
                )
            {
                for &argument_handle in argument_handles {
                    let _ = self.type_expression(argument_handle, None);
                }
                return Some(TypeId::UNIT);
            }
            self.record_refusal(
                TypeRefusalKind::NotCallable,
                span,
                None,
                Some(signature_type),
            );
            return None;
        }
        // Interning nested argument types can grow the pool. Keep the stable
        // signature offsets and borrow only while reading each parameter.
        let parameter_type = |pool: &TypePoolOverlay, position: usize| {
            pool.arguments_slice(signature_row.data_first, signature_row.data_second)
                .get(position)
                .copied()
                .and_then(TypeId::new)
        };
        let parameter_count = self
            .typed
            .type_pool
            .arguments_slice(signature_row.data_first, signature_row.data_second)
            .len();
        let total_supplied = argument_handles.len() + usize::from(receiver.is_some());
        let partial_mathematical_arrow = self.in_mathematical_definition
            && receiver.is_none()
            && total_supplied < parameter_count;
        let overapplied_mathematical_arrow = self.in_mathematical_definition
            && receiver.is_none()
            && total_supplied > parameter_count
            && TypeId::new(signature_row.data_third).is_some_and(|ret| {
                matches!(
                    self.typed
                        .type_pool
                        .kind(self.typed.type_pool.peel_references(ret)),
                    Some(TypeKind::Unit | TypeKind::Bool | TypeKind::GenericParam)
                )
            });
        if total_supplied != parameter_count
            && !partial_mathematical_arrow
            && !overapplied_mathematical_arrow
        {
            self.record_refusal(
                TypeRefusalKind::ArityMismatch,
                span,
                None,
                Some(signature_type),
            );
        }

        let argument_offset = if let Some((recv_handle, recv_ty)) = receiver {
            if let Some(raw_formal) = parameter_type(&self.typed.type_pool, 0) {
                let formal = self.substitute_and_expand_aliases(raw_formal, bindings, span);
                // Allow auto-borrow (value T passed to @T / @mutable T) in addition to standard coercions.
                let formal_peeled = self.typed.type_pool.peel_references(formal);
                let recv_peeled = self.typed.type_pool.peel_references(recv_ty);
                let both_refs = self.typed.type_pool.kind(recv_ty) == Some(TypeKind::Reference)
                    && self.typed.type_pool.kind(formal) == Some(TypeKind::Reference);
                if formal != recv_ty && (formal_peeled != recv_peeled || both_refs) {
                    let _ = self.apply_expected_type(recv_handle, formal, recv_ty);
                }
            }
            1usize
        } else {
            0usize
        };

        let has_generic_parameters = generic_owner.is_some_and(|owner| {
            self.generic_params
                .for_owner(owner)
                .any(|entry| !entry.is_const || self.is_secrecy_const_param(entry))
        });

        let bindings_length_before_arguments = bindings.len();
        const INLINE_FORMAL_CAP: usize = 8;
        let mut inline_formals = [None; INLINE_FORMAL_CAP];
        let mut spilled_formals: Vec<Option<TypeId>> = Vec::new();
        let track_formals = generic_owner
            .and_then(SymbolId::new)
            .is_some_and(|owner| self.top_level_machine_by_symbol.contains_key(owner.raw()));
        let spill_formals = track_formals && argument_handles.len() > INLINE_FORMAL_CAP;
        if spill_formals {
            spilled_formals.reserve(argument_handles.len());
        }
        for (index, &argument_handle) in argument_handles.iter().enumerate() {
            let raw_formal = parameter_type(&self.typed.type_pool, index + argument_offset);
            let substituted_formal =
                raw_formal.map(|ty| self.substitute_and_expand_aliases(ty, bindings, span));
            if track_formals {
                if spill_formals {
                    spilled_formals.push(substituted_formal);
                } else {
                    inline_formals[index] = substituted_formal;
                }
            }

            if has_generic_parameters {
                // Inference can defer most arguments, but record literals need
                // their owner and comparisons/booleans need an already known Boolean width.
                let context = substituted_formal.filter(|&formal| {
                    let argument = self.ast.expressions.expression(argument_handle);
                    (matches!(argument, ExpressionNode::StructLiteral(_))
                        && self.typed.type_pool.kind(formal) == Some(TypeKind::GenericInstance))
                        || (matches!(
                            argument,
                            ExpressionNode::Binary(_) | ExpressionNode::Boolean(_)
                        ) && self.is_boolean_carrier(formal))
                });
                // When a generic call returns the exact generic parameter bound by
                // this argument (e.g. `identity<T>(x: T) -> T`), propagate the call's
                // expected result domain so overloaded arguments disambiguate without
                // guessing open binders that do not appear in the return type.
                let raw_return = TypeId::new(signature_row.data_third);
                let argument_destination = if raw_formal == raw_return
                    && raw_return.is_some_and(|ret| self.is_generic_parameter_type(ret))
                    && self.expected_result_domain(call_destination).is_some()
                {
                    call_destination
                } else {
                    Destination::Value
                };
                if let Some(actual_ty) =
                    self.type_expression_in_context(argument_handle, context, argument_destination)
                {
                    let refined_actual = self.refine_type_with_active_secrecy(actual_ty);
                    if let (Some(owner), Some(formal_ty)) = (generic_owner, raw_formal) {
                        infer_generic_bindings(
                            &mut self.typed.type_pool,
                            &self.generic_params,
                            owner,
                            formal_ty,
                            refined_actual,
                            bindings,
                        );
                    }
                    if let Some(formal_ty) = raw_formal {
                        let expected =
                            self.substitute_and_expand_aliases(formal_ty, bindings, span);
                        if self.typed.type_pool.kind(expected) != Some(TypeKind::GenericParam) {
                            let _ = self.apply_at_destination(
                                argument_handle,
                                expected,
                                refined_actual,
                                Destination::Argument,
                            );
                        }
                    }
                }
            } else {
                let _ = self.type_at_destination(
                    argument_handle,
                    substituted_formal,
                    Destination::Argument,
                );
            }
        }

        if let Some(owner) = generic_owner {
            let secrecy_params: Vec<(u32, u32)> = self
                .generic_params
                .for_owner(owner)
                .filter(|entry| self.is_secrecy_const_param(entry))
                .filter_map(|entry| Some((entry.param_index, entry.param_symbol?.raw())))
                .collect();
            if !secrecy_params.is_empty() {
                if let (Some(raw_return), Some(exp_ret)) =
                    (TypeId::new(signature_row.data_third), expected_return)
                {
                    let refined_expected = self.refine_type_with_active_secrecy(exp_ret);
                    infer_generic_bindings(
                        &mut self.typed.type_pool,
                        &self.generic_params,
                        owner,
                        raw_return,
                        refined_expected,
                        bindings,
                    );
                }
                let call_slot = self.dense_index.expression_slot(handle);
                for (param_index, param_sym) in secrecy_params {
                    if let Some(&(_, bound_ty)) =
                        bindings.iter().find(|&&(sym, _)| sym == param_sym)
                    {
                        if let Some(slot) = call_slot {
                            self.write_applied_call_argument(slot, param_index, bound_ty);
                        }
                    } else {
                        self.record_diagnostic(
                            TypeRefusalKind::TypeMismatch,
                            span,
                            None,
                            None,
                            "cannot infer static `Secrecy` modality; supply an explicit static argument such as `::<Secrecy::Public>` or `::<Secrecy::Secret>`".to_owned(),
                        );
                    }
                }
            }
        }

        if let Some(machine) = generic_owner
            .and_then(SymbolId::new)
            .and_then(|owner| self.find_machine_for_symbol(owner))
            && let Some(&entry) = self.ast.items.state_handles(machine.states).first()
        {
            let parameters = self
                .ast
                .items
                .state_parameters(self.ast.items.state(entry).parameters);
            let bindings_unchanged = bindings.len() == bindings_length_before_arguments;
            for (index, &argument_handle) in argument_handles.iter().enumerate() {
                if let Some(&parameter) = parameters.get(index + argument_offset)
                    && let Some(formal) = if bindings_unchanged
                        && track_formals
                        && let Some(prior_formal) = if spill_formals {
                            spilled_formals.get(index).copied().flatten()
                        } else {
                            inline_formals.get(index).copied().flatten()
                        } {
                        Some(prior_formal)
                    } else {
                        parameter_type(&self.typed.type_pool, index + argument_offset).map(
                            |raw_formal| {
                                self.substitute_and_expand_aliases(raw_formal, bindings, span)
                            },
                        )
                    }
                {
                    self.check_binding_domains(
                        formal,
                        self.ast.items.state_parameter(parameter).type_reference,
                        argument_handle,
                        Destination::Argument,
                    );
                }
            }
        }

        self.check_shared_call_lifetimes(handle, generic_owner, argument_handles, span);

        // A forwarded slice can become the inferred payload of a nested
        // call. Stage 04 has a read-only pool when it closes that application.
        for &(_, argument) in bindings.iter() {
            if self.typed.type_pool.kind(argument) != Some(TypeKind::GenericParam) {
                self.typed.type_pool.intern_slice(argument);
            }
        }
        let raw_return = TypeId::new(signature_row.data_third)?;
        let substituted_return = self.substitute_and_expand_aliases(raw_return, bindings, span);
        if partial_mathematical_arrow {
            let mut remaining = Vec::with_capacity(parameter_count - total_supplied);
            for position in total_supplied..parameter_count {
                let raw_param = parameter_type(&self.typed.type_pool, position)?;
                remaining.push(self.substitute_and_expand_aliases(raw_param, bindings, span));
            }
            return Some(
                self.typed
                    .type_pool
                    .intern_machine(&remaining, substituted_return),
            );
        }
        if overapplied_mathematical_arrow {
            return Some(TypeId::UNIT);
        }
        Some(substituted_return)
    }
}
