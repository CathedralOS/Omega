// We validate reflection/visitor callback binders against unpublished preconditions and closed scalar type requirements, and render Stage 03 typing diagnostics on `TypedSyntaxProgram`.
use super::*;

impl SideTableTyper<'_> {
    pub(super) fn check_visitor_binders(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
    ) {
        let syntax = self.ast;
        let ExpressionNode::Name { application, .. } = syntax.expressions.expression(call.callee)
        else {
            return;
        };
        let resolved = self.resolved;
        let dense = self.dense_index;
        let machine_for = |symbol| {
            syntax.root_item_handles().iter().find_map(|&item| {
                if resolved.item_symbol(dense, item) != Some(symbol) {
                    return None;
                }
                let Item::Machine(machine) = syntax.root_item(item) else {
                    return None;
                };
                Some(machine)
            })
        };
        let Some(primitive) = self
            .resolved
            .expression_symbol(self.dense_index, call.callee)
            .and_then(machine_for)
            .map(|machine| machine.name.as_str(syntax))
        else {
            return;
        };
        let active = match primitive {
            "visit_active_fields" | "visit_active_fields_mut" => true,
            "visit_runtime_fields" | "visit_runtime_fields_mut" | "inspect_record_fields" => false,
            _ => return,
        };
        let arguments = if call.machine_arguments.is_empty() {
            application
                .as_deref()
                .map_or(&[][..], |application| &application.arguments[..])
        } else {
            &call.machine_arguments[..]
        };
        let Some(subject) = arguments.first() else {
            return;
        };
        let field_position = if active { 2 } else { 1 };
        let Some(expression_slot) = self.dense_index.expression_slot(handle) else {
            return;
        };
        let mut case_symbol = None;
        for position in 1..=field_position {
            let Some(argument) = arguments.get(position) else {
                return;
            };
            let Some(callback) = argument.path.last() else {
                return;
            };
            let selected = self
                .resolved
                .static_argument_symbol(self.dense_index, argument)
                .and_then(|symbol| Some((machine_for(symbol)?, symbol.raw())));
            let Some((machine, symbol)) = selected else {
                self.record_refusal(
                    TypeRefusalKind::NotCallable,
                    callback.source_span(),
                    None,
                    None,
                );
                return;
            };
            if position == field_position {
                self.typed
                    .record_visitors(typed_trees::side_table::VisitorBinding {
                        expression_slot,
                        case_symbol,
                        field_symbol: symbol,
                    });
            } else {
                case_symbol = Some(symbol);
            }
            let parameter = syntax
                .items
                .type_parameters(machine.type_parameters)
                .first()
                .filter(|_| position == field_position)
                .map(|parameter| parameter.name.as_str(syntax));
            let states = syntax.items.state_handles(machine.states);
            let state_contracts = states.first().map_or(&[][..], |&state| {
                syntax
                    .items
                    .capability_contracts(syntax.items.state(state).contracts)
            });
            for contract in syntax
                .items
                .capability_contracts(machine.contracts)
                .iter()
                .chain(state_contracts)
            {
                if contract.kind != CapabilityContractKind::Requires {
                    continue;
                }
                for fact in syntax.items.proof_facts(contract.facts) {
                    if let (Some(parameter), ProofFact::Expression(expression)) = (parameter, fact)
                        && type_requirement(syntax, *expression, parameter)
                    {
                        if let Some(actual) =
                            self.conflicting_field(subject, *expression, parameter, active)
                        {
                            let field =
                                self.typed.type_pool.scalar_name(actual).unwrap_or_default();
                            let name = machine.name.as_str(syntax);
                            let requirement = match syntax.expressions.expression(*expression) {
                                ExpressionNode::Binary(binary)
                                    if binary.operator == BinaryOperator::Equal =>
                                {
                                    "type == type"
                                }
                                ExpressionNode::Binary(binary)
                                    if binary.operator == BinaryOperator::NotEqual =>
                                {
                                    "type != type"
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
                                | ExpressionNode::RequirementBinding(_)
                                | ExpressionNode::StructLiteral(_)
                                | ExpressionNode::String(_)
                                | ExpressionNode::Unary(_)
                                | ExpressionNode::TypeExpression(_)
                                | ExpressionNode::ZeroValue(_) => "compound type condition",
                            };
                            self.record_diagnostic(
                                TypeRefusalKind::VisitorTypeRequirement,
                                machine.name.source_span(),
                                None,
                                Some(actual),
                                format!("{name}$specialized$named(name({field})): the type arguments of this application do not meet its requirement `{requirement}` in the signature of `{name}`"),
                            );
                        }
                    } else {
                        self.record_refusal(
                            if primitive == "inspect_record_fields" {
                                TypeRefusalKind::InspectorPrecondition
                            } else {
                                TypeRefusalKind::VisitorPrecondition
                            },
                            syntax.expressions.source_span(handle),
                            None,
                            None,
                        );
                    }
                }
            }
        }
    }

    // A generic, constrained, or possibly empty payload needs the specialized
    // layout and inhabitation evidence available during lowering.
    fn conflicting_field(
        &self,
        subject: &StaticMachineArgument,
        expression: ExpressionHandle,
        parameter: &str,
        active: bool,
    ) -> Option<TypeId> {
        let syntax = self.ast;
        let subject_name = if let Some(name) = subject.path.last() {
            name.as_str(syntax)
        } else if subject.type_reference.is_valid()
            && let TypeReferenceNode::Named(name) = syntax
                .type_references
                .type_reference(subject.type_reference)
        {
            name.as_str(syntax)
        } else {
            return None;
        };
        let definition =
            syntax
                .roots
                .items
                .iter()
                .find_map(|&handle| match syntax.items.item(handle) {
                    Item::Data(data) if data.name.as_str(syntax) == subject_name => Some(data),
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Proposition(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_) => None,
                })?;
        if !definition.requires_facts.is_empty() || !definition.type_parameters.is_empty() {
            return None;
        }
        let scalar = |field: &syntax_trees::item::DataField| {
            let slot = self.dense_index.type_reference_slot(field.type_reference)?;
            let actual = self.typed.type_reference_type(slot)?;
            matches!(
                self.typed.type_pool.kind(actual),
                Some(TypeKind::Bool | TypeKind::Int | TypeKind::Float)
            )
            .then_some(actual)
        };
        for member in syntax.items.data_members(definition.members) {
            let fields = match member {
                DataMember::Field(field) if !active => std::slice::from_ref(field),
                DataMember::Variant(variant) if active && variant.requires_facts.is_empty() => {
                    syntax.items.data_payload_fields(variant.payload)
                }
                DataMember::Field(_) | DataMember::Variant(_) | DataMember::Retired(_) => continue,
            };
            if fields.iter().all(|field| scalar(field).is_some())
                && let Some(actual) = fields
                    .iter()
                    .filter(|field| field.relevance != language_core::BindingRelevance::Erased)
                    .filter_map(scalar)
                    .find(|&actual| self.accepts_type(expression, parameter, actual) == Some(false))
            {
                return Some(actual);
            }
        }
        None
    }

    fn accepts_type(
        &self,
        expression: ExpressionHandle,
        parameter: &str,
        actual: TypeId,
    ) -> Option<bool> {
        let evaluate = |operand| self.accepts_type(operand, parameter, actual);
        match self.ast.expressions.expression(expression) {
            ExpressionNode::Binary(binary) => match binary.operator {
                BinaryOperator::And => Some(evaluate(binary.left)? && evaluate(binary.right)?),
                BinaryOperator::Or => Some(evaluate(binary.left)? || evaluate(binary.right)?),
                BinaryOperator::Equal | BinaryOperator::NotEqual => {
                    let bound = if self.simple_identifier_text(binary.left) == Some(parameter) {
                        binary.right
                    } else {
                        binary.left
                    };
                    let name = self.typed.type_pool.scalar_name(actual)?;
                    let equal = match self.simple_identifier_text(bound) {
                        Some(expected) => expected == parameter || expected == name,
                        None => false,
                    };
                    Some(equal == (binary.operator == BinaryOperator::Equal))
                }
                BinaryOperator::Add
                | BinaryOperator::BitwiseAnd
                | BinaryOperator::BitwiseOr
                | BinaryOperator::BitwiseXor
                | BinaryOperator::Divide
                | BinaryOperator::Greater
                | BinaryOperator::GreaterOrEqual
                | BinaryOperator::Less
                | BinaryOperator::LessOrEqual
                | BinaryOperator::Modulo
                | BinaryOperator::Multiply
                | BinaryOperator::ShiftLeft
                | BinaryOperator::ShiftRight
                | BinaryOperator::Subtract => None,
            },
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                evaluate(unary.operand).map(|holds| !holds)
            }
            ExpressionNode::Match(_)
            | ExpressionNode::Block(_)
            | ExpressionNode::SavedSubject(_)
            | ExpressionNode::ArrayLiteral(_)
            | ExpressionNode::Atomic(_)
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
            | ExpressionNode::RequirementBinding(_)
            | ExpressionNode::StructLiteral(_)
            | ExpressionNode::String(_)
            | ExpressionNode::Unary(_)
            | ExpressionNode::TypeExpression(_)
            | ExpressionNode::ZeroValue(_) => None,
        }
    }
}

impl TypedSyntaxProgram {
    pub fn typing_diagnostics(&self) -> Vec<diagnostics::Diagnostic> {
        self.typing_diagnostics_with_source_names(|_| None)
    }

    pub fn typing_diagnostics_with_source_names<'a>(
        &self,
        source_name: impl Fn(source_text::SourceId) -> Option<&'a str>,
    ) -> Vec<diagnostics::Diagnostic> {
        self.refusals()
            .iter()
            .enumerate()
            .map(|(index, refusal)| {
                let mut detail = self.typing_refusal_message(index, refusal);
                if refusal.kind == TypeRefusalKind::TypeMismatch
                    && let (Some(expected), Some(found)) = (refusal.expected_type, refusal.found_type)
                    && let (Some(expected_row), Some(found_row)) = (
                        self.typed.type_pool.row(expected),
                        self.typed.type_pool.row(found),
                    )
                    && expected_row.kind == TypeKind::Data
                    && found_row.kind == TypeKind::Data
                    && expected_row.data_first != found_row.data_first
                    && let (Some((expected_name, expected_source)), Some((found_name, found_source))) = (
                        self.data_name_and_source(expected_row.data_first),
                        self.data_name_and_source(found_row.data_first),
                    )
                    && expected_name == found_name
                    && expected_source != found_source
                    && let (Some(expected_owner), Some(found_owner)) =
                        (source_name(expected_source), source_name(found_source))
                    && expected_owner != found_owner
                {
                    let bare = format!(
                        "expects the `{expected_name}` data type but got `{found_name}`"
                    );
                    let qualified = format!(
                        "expects the `{expected_owner}::{expected_name}` data type but got `{found_owner}::{found_name}`"
                    );
                    if detail.contains(&bare) {
                        detail = detail.replace(&bare, &qualified);
                    }
                }
                diagnostics::Diagnostic::error(detail).with_source_span(refusal.span)
            })
            .collect()
    }

    fn data_name_and_source(&self, symbol_id: u32) -> Option<(&str, source_text::SourceId)> {
        self.ast.roots.items.iter().find_map(|&handle| {
            let Item::Data(data) = self.ast.items.item(handle) else {
                return None;
            };
            let symbol = self.resolved.item_symbol(&self.dense_index, handle)?;
            (symbol.raw() == symbol_id).then(|| {
                (
                    data.name.as_str(&self.ast),
                    data.name.source_span().source_id,
                )
            })
        })
    }

    fn typing_refusal_message(&self, index: usize, refusal: &TypeRefusal) -> String {
        let name = || {
            let visitor = self
                .ast
                .expressions
                .iter_expressions()
                .find_map(|(handle, _)| {
                    if self.ast.expressions.source_span(handle) != refusal.span {
                        return None;
                    }
                    let slot = self.dense_index.expression_slot(handle)?;
                    self.typed.visitors(slot)
                });
            self.ast
                .roots
                .items
                .iter()
                .find_map(|&handle| match self.ast.items.item(handle) {
                    Item::Machine(machine)
                        if machine.name.source_span() == refusal.span
                            || visitor.is_some_and(|binding| {
                                self.resolved
                                    .item_symbol(&self.dense_index, handle)
                                    .is_some_and(|symbol| symbol.raw() == binding.field_symbol)
                            }) =>
                    {
                        Some(machine.name.as_str(&self.ast))
                    }
                    Item::Capability(_)
                    | Item::Conformance(_)
                    | Item::Const(_)
                    | Item::Data(_)
                    | Item::Domain(_)
                    | Item::Measure(_)
                    | Item::Package(_)
                    | Item::Proposition(_)
                    | Item::Use(_)
                    | Item::Machine(_)
                    | Item::Trait(_)
                    | Item::TypeAlias(_) => None,
                })
                .unwrap_or("visitor")
        };
        match refusal.kind {
            TypeRefusalKind::VisitorPrecondition => "incompatible callback: it declares a precondition on its inputs that the binder does not publish".to_owned(),
            TypeRefusalKind::InspectorPrecondition => format!(
                "`{}` does not satisfy the callback binder of reflect::inspect_record_fields: it declares a precondition on its inputs that the binder does not publish",
                name()
            ),
            TypeRefusalKind::TypeMismatch | TypeRefusalKind::ArityMismatch | TypeRefusalKind::UnknownField | TypeRefusalKind::NotCallable | TypeRefusalKind::NotIndexable | TypeRefusalKind::InvalidOperator | TypeRefusalKind::NonBoolCondition | TypeRefusalKind::AliasCycle | TypeRefusalKind::UnresolvedSymbol | TypeRefusalKind::Capacity | TypeRefusalKind::InvalidHandle | TypeRefusalKind::MissingAnnotation | TypeRefusalKind::InvalidCast | TypeRefusalKind::AuthoredAssembly | TypeRefusalKind::DomainCarrier | TypeRefusalKind::DomainAmbiguous | TypeRefusalKind::UndeclaredType | TypeRefusalKind::InvalidAtomicOrdering | TypeRefusalKind::NonExhaustive | TypeRefusalKind::PatternMismatch | TypeRefusalKind::ContractMismatch | TypeRefusalKind::BorrowTarget | TypeRefusalKind::PackageField | TypeRefusalKind::PackageOpening | TypeRefusalKind::PackageEscape | TypeRefusalKind::DomainConstraint | TypeRefusalKind::UnsupportedMathematics | TypeRefusalKind::InvalidArrayExtent | TypeRefusalKind::InvalidLifetimeArgument | TypeRefusalKind::VisitorTypeRequirement => self.refusal_messages[index].clone(),
        }
    }
}

fn type_requirement(syntax: &SyntaxTrees, expression: ExpressionHandle, parameter: &str) -> bool {
    match syntax.expressions.expression(expression) {
        ExpressionNode::Binary(binary) => match binary.operator {
            BinaryOperator::And | BinaryOperator::Or => {
                type_requirement(syntax, binary.left, parameter)
                    && type_requirement(syntax, binary.right, parameter)
            }
            BinaryOperator::Equal | BinaryOperator::NotEqual => {
                let identifier = |operand| {
                    let ExpressionNode::Name {
                        members,
                        application: None,
                    } = syntax.expressions.expression(operand)
                    else {
                        return None;
                    };
                    let [name] = syntax.expressions.identifier_path_members(*members) else {
                        return None;
                    };
                    Some(name.as_str(syntax))
                };
                let is_type_name = |operand| {
                    matches!(
                        syntax.expressions.expression(operand),
                        ExpressionNode::Name { .. } | ExpressionNode::TypeExpression(_)
                    )
                };
                (identifier(binary.left) == Some(parameter) && is_type_name(binary.right))
                    || (identifier(binary.right) == Some(parameter) && is_type_name(binary.left))
            }
            BinaryOperator::Add
            | BinaryOperator::BitwiseAnd
            | BinaryOperator::BitwiseOr
            | BinaryOperator::BitwiseXor
            | BinaryOperator::Divide
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Modulo
            | BinaryOperator::Multiply
            | BinaryOperator::ShiftLeft
            | BinaryOperator::ShiftRight
            | BinaryOperator::Subtract => false,
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            type_requirement(syntax, unary.operand, parameter)
        }
        ExpressionNode::Match(_)
        | ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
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
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::Unary(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn visitor_guard_distinguishes_applied_types_from_runtime_values() {
        for (operand, expected) in [("Wrapper<u64>", true), ("value.field", false)] {
            let source =
                format!("machine inspect<Kind>(value: u64) requires Kind == {operand} {{}}");
            let tokens = crate::frontend_fixture::Lexer::new(&source)
                .tokenize()
                .unwrap();
            let syntax = crate::frontend_fixture::parse_syntax_trees_with_id(
                source_text::SourceId(1),
                &tokens,
            )
            .unwrap();
            let comparison = syntax.expressions.iter_expressions()
                .find_map(|(handle, node)| matches!(node, ExpressionNode::Binary(binary) if binary.operator == BinaryOperator::Equal).then_some(handle))
                .expect("visitor type guard");
            assert_eq!(type_requirement(&syntax, comparison, "Kind"), expected);
        }
    }
}
