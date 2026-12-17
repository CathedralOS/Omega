//! Visitor binders publish no runtime preconditions. Check their declarations
//! even when the applied sum has no live payload. Closed, unconditional scalar
//! fields can also contradict a visitor's type requirement during typing.
use super::*;

impl SideTableTyper<'_> {
    pub(super) fn check_visitor_binders(
        &mut self,
        handle: ExpressionHandle,
        call: &TableCallExpression,
    ) {
        let syntax = self.ast;
        let ExpressionNode::Name {
            members,
            application,
        } = syntax.expressions.expression(call.callee)
        else {
            return;
        };
        let Some(name) = syntax.expressions.identifier_path_members(*members).last() else {
            return;
        };
        let primitive = name.as_str(syntax).rsplit("::").next().unwrap_or_default();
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
            let imported = self
                .resolved
                .static_machine_argument(callback.source_span());
            let mut candidates = syntax.roots.items.iter().filter_map(|&item| {
                let Item::Machine(machine) = syntax.items.item(item) else {
                    return None;
                };
                let symbol = self.resolved.item_symbol(self.dense_index, item)?;
                if let Some(selected) = imported {
                    if selected != symbol {
                        return None;
                    }
                } else if machine.name.as_str(syntax) != callback.as_str(syntax) {
                    return None;
                }
                Some((machine, symbol.raw()))
            });
            let mut local = candidates.clone().filter(|(machine, _)| {
                machine.name.source_span().source_id == callback.source_span().source_id
            });
            let selected = if argument.path.len() == 1
                && let Some(candidate) = local.next()
            {
                local.next().is_none().then_some(candidate)
            } else {
                candidates.next().filter(|_| candidates.next().is_none())
            };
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
                            self.record_refusal(
                                TypeRefusalKind::VisitorTypeRequirement,
                                machine.name.source_span(),
                                None,
                                Some(actual),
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
                    _ => None,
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
                _ => continue,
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
                    let expected = self.simple_identifier_text(bound)?;
                    let name = self.typed.type_pool.scalar_name(actual)?;
                    let equal = expected == parameter || expected == name;
                    Some(equal == (binary.operator == BinaryOperator::Equal))
                }
                _ => None,
            },
            ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
                evaluate(unary.operand).map(|holds| !holds)
            }
            _ => None,
        }
    }
}

impl TypedSyntaxProgram {
    pub fn typing_diagnostics(&self) -> Vec<diagnostics::Diagnostic> {
        self.refusals()
            .iter()
            .enumerate()
            .map(|(index, refusal)| {
                let detail = self.typing_refusal_message(index, refusal);
                diagnostics::Diagnostic::error(detail).with_source_span(refusal.span)
            })
            .collect()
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
                    _ => None,
                })
                .unwrap_or("visitor")
        };
        match refusal.kind {
            TypeRefusalKind::VisitorPrecondition => "incompatible callback: it declares a precondition on its inputs that the binder does not publish".to_owned(),
            TypeRefusalKind::InspectorPrecondition => format!(
                "`{}` does not satisfy the callback binder of reflect::inspect_record_fields: it declares a precondition on its inputs that the binder does not publish",
                name()
            ),
            TypeRefusalKind::VisitorTypeRequirement => {
                let field = refusal
                    .found_type
                    .and_then(|actual| self.typed.type_pool.scalar_name(actual))
                    .unwrap_or_default();
                format!(
                    "{}$specialized$named(name({field})): the type arguments of this application do not meet its requirement",
                    name()
                )
            }
            _ => self.refusal_messages[index].clone(),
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
                matches!((identifier(binary.left), identifier(binary.right)),
                    (Some(left), Some(right)) if left == parameter || right == parameter)
            }
            _ => false,
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            type_requirement(syntax, unary.operand, parameter)
        }
        _ => false,
    }
}
