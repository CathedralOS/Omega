// Support for `bodies`: lowers sum-type reflection visits (`visit_active_fields*`)
// into a match over the borrowed subject that reports each inhabited case and
// reborrows its runtime payload fields in declaration order.
use super::*;
use language_core::ReferenceAccess;
use syntax_trees::expression::StaticMachineArgument;
use syntax_trees::item::{DataMember, Item, Machine};
use syntax_trees::types::TypeReferenceNode;
use terminal_semantics::inhabitation::{Inhabitation, Status};

struct Visitor<'syntax> {
    declaration: &'syntax Machine,
    symbol: u32,
}

impl<'syntax> BodyLowerer<'_, 'syntax> {
    fn visitor(
        &self,
        symbol: u32,
        field_access: Option<ReferenceAccess>,
    ) -> Checked<Visitor<'syntax>> {
        let syntax = self.context.syntax;
        let invalid = || {
            refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("incompatible reflection visitor interface"),
            )
        };
        let declaration = self
            .context
            .machine_source_for_symbol(symbol)
            .and_then(|machine| self.context.machine_decl(machine))
            .ok_or_else(invalid)?;
        let type_parameters = syntax.items.type_parameters(declaration.type_parameters);
        let state = syntax.items.state(
            *syntax
                .items
                .state_handles(declaration.states)
                .first()
                .ok_or_else(invalid)?,
        );
        let parameters = syntax.items.state_parameters(state.parameters);
        if type_parameters.len() != usize::from(field_access.is_some())
            || parameters.len() != 2 + type_parameters.len()
        {
            return Err(invalid());
        }
        let type_parameter = type_parameters
            .first()
            .map(|parameter| parameter.name.as_str(syntax));
        for (position, &parameter) in parameters.iter().enumerate() {
            let formal = syntax.items.state_parameter(parameter);
            let TypeReferenceNode::Reference {
                access, referee, ..
            } = syntax.type_references.type_reference(formal.type_reference)
            else {
                return Err(invalid());
            };
            let required_access = match position {
                0 => ReferenceAccess::Mutable,
                1 => ReferenceAccess::Shared,
                _ => field_access.ok_or_else(invalid)?,
            };
            let expected = match position {
                0 => None,
                1 => Some(if field_access.is_some() {
                    "FieldInfo"
                } else {
                    "CaseInfo"
                }),
                _ => type_parameter,
            };
            if *access != required_access
                || expected.is_some_and(|required| {
                    let TypeReferenceNode::Named(name) =
                        syntax.type_references.type_reference(*referee)
                    else {
                        return true;
                    };
                    if position == 1 {
                        !super::super::access::library_member(
                            self.context,
                            std::slice::from_ref(name),
                            &["language", "core", "types", "reflect"],
                            required,
                        )
                    } else {
                        name.as_str(syntax) != required
                    }
                })
            {
                return Err(invalid());
            }
        }
        Ok(Visitor {
            declaration,
            symbol,
        })
    }

    pub(super) fn lower_active_visit(
        &mut self,
        expression: ExpressionHandle,
        call: &syntax_trees::expression::TableCallExpression,
        arguments: &[StaticMachineArgument],
        access: ReferenceAccess,
        output: &mut Vec<Statement>,
    ) -> Checked<()> {
        let syntax = self.context.syntax;
        let source = self.origin_for_expression(expression);
        let machine = self.machine_id;
        let invalid = || {
            refuse(
                machine,
                Construct::Machine,
                Unserved::Call("unresolved active case visitor application"),
            )
        };
        let [subject_argument, _, _, ..] = arguments else {
            return Err(invalid());
        };
        let binding = self
            .context
            .dense_index
            .expression_slot(expression)
            .and_then(|slot| self.context.typed.visitors(slot))
            .ok_or_else(invalid)?;
        let case_visitor = self.visitor(binding.case_symbol.ok_or_else(invalid)?, None)?;
        let field_visitor = self.visitor(binding.field_symbol, Some(access))?;
        let case_machine = self
            .context
            .machine_for_symbol(case_visitor.symbol)
            .ok_or_else(invalid)?;
        let [subject_handle, context_handle] =
            syntax.expressions.expression_handles(call.arguments)
        else {
            return Err(invalid());
        };
        let subject = self.lower_expression(*subject_handle)?;
        let subject = match subject.kind {
            ExpressionKind::Borrow { place, .. } => std::sync::Arc::unwrap_or_clone(place),
            _ => subject,
        };
        let context = self.lower_expression(*context_handle)?;
        let Some(ValueType::Record(record, ..)) = subject.result else {
            return Err(invalid());
        };
        let type_id = self
            .context
            .type_reference_type(subject_argument.type_reference)
            .or_else(|| {
                self.context
                    .dense_index
                    .expression_slot(expression)
                    .and_then(|slot| self.context.typed.applied_call_argument(slot, 0))
            })
            .or_else(|| {
                self.context
                    .dense_index
                    .expression_slot(*subject_handle)
                    .and_then(|slot| self.context.typed.expression_type(slot))
            })
            .ok_or_else(invalid)?;
        let pool = &self.context.typed.type_pool;
        let mut row = pool.row(type_id).ok_or_else(invalid)?;
        if row.kind == typed_trees::side_table::TypeKind::Reference {
            row = pool
                .row(TypeId::new(row.data_first).ok_or_else(invalid)?)
                .ok_or_else(invalid)?;
        }
        let definition = self
            .context
            .item_for_symbol(row.data_first)
            .and_then(|handle| match syntax.items.item(handle) {
                Item::Data(data) => Some(data),
                _ => None,
            })
            .ok_or_else(invalid)?;
        let owner = definition.name.as_str(syntax);
        let applied = if row.kind == typed_trees::side_table::TypeKind::GenericInstance {
            pool.arguments_slice(row.data_second, row.data_third)
        } else {
            &[]
        };
        let case_info = self.reflection_info_type(
            symbol_resolved_trees::side_table::IntrinsicDeclaration::CaseInfo,
            expression,
        )?;
        let field_info = self.reflection_info_type(
            symbol_resolved_trees::side_table::IntrinsicDeclaration::FieldInfo,
            expression,
        )?;
        let bytes = self
            .context
            .lower_type(machine, TypeId::STR, &[])?
            .ok_or_else(invalid)?;
        let inhabitation = Inhabitation::prepare(&crate::body::inhabitation::SourceContracts(
            &self.context.records,
        ))
        .map_err(|_| invalid())?;
        let variants = syntax
            .items
            .data_members(definition.members)
            .iter()
            .filter_map(|member| match member {
                DataMember::Variant(variant) => Some(variant),
                _ => None,
            });
        let mut arms = Vec::new();
        for (case, variant) in variants.enumerate() {
            if inhabitation.case_status(record, case) == Status::ProvedEmpty {
                continue;
            }
            let mut statements = Vec::new();
            let case_name = variant.name.as_str(syntax);
            let case_identity = format!("{owner}::{case_name}");
            let description = Description {
                owner,
                name: case_name,
                position: case,
                number: variant.identity,
                identity: &case_identity,
                bytes,
                source,
            };
            let info = description.record(case_info, None);
            self.emit_visit(&mut statements, case_machine, &context, info, None)?;
            let mut runtime_index = 0;
            for (position, field) in syntax
                .items
                .data_payload_fields(variant.payload)
                .iter()
                .enumerate()
            {
                if field.relevance == language_core::BindingRelevance::Erased {
                    continue;
                }
                let raw = self
                    .context
                    .type_reference_type(field.type_reference)
                    .ok_or_else(invalid)?;
                let concrete = substitute_generic_param_type(self.context, raw, applied);
                let value_type = self
                    .context
                    .records
                    .get(record)
                    .and_then(|record| record.cases().get(case))
                    .and_then(|payload| payload.fields.get(runtime_index))
                    .ok_or_else(invalid)?
                    .value_type;
                let field_type = pool.scalar_name(concrete).unwrap_or_else(|| {
                    self.context
                        .format_schema_type_reference(field.type_reference)
                });
                let visitor = self
                    .context
                    .prepared
                    .find_specialization(field_visitor.symbol, &[concrete.raw()])
                    .and_then(|specialization| self.context.machine_for_spec(specialization))
                    .ok_or_else(invalid)?;
                let signature = self.signatures.get(visitor).ok_or_else(invalid)?;
                if !signature
                    .requires
                    .iter()
                    .all(|clause| matches!(clause, Proposition::Truth))
                {
                    let callback = field_visitor.declaration.name.as_str(syntax);
                    return Err(crate::reject(
                        machine,
                        source,
                        format!(
                            "{callback}$specialized$named(name({field_type})): the type arguments of this application do not meet its requirement"
                        ),
                    ));
                }
                let name = field.name.as_str(syntax);
                let identity = format!("{case_identity}.{name}");
                let description = Description {
                    owner,
                    name,
                    position,
                    number: field.identity,
                    identity: &identity,
                    bytes,
                    source,
                };
                let info =
                    description.record(field_info, Some((&case_identity, &field_type, false)));
                let place = Expression {
                    call_context: None,
                    source,
                    result: Some(value_type),
                    kind: ExpressionKind::Payload {
                        base: std::sync::Arc::new(subject.clone()),
                        case,
                        field: runtime_index,
                    },
                };
                self.emit_visit(
                    &mut statements,
                    visitor,
                    &context,
                    info,
                    Some((place, access)),
                )?;
                runtime_index += 1;
            }
            arms.push((
                Selector::Case(CaseSelector::tag(case)),
                Expression {
                    call_context: None,
                    source,
                    result: None,
                    kind: ExpressionKind::Block {
                        statements: std::sync::Arc::from(statements),
                        value: None,
                    },
                },
            ));
        }
        output.push(Statement::Evaluate {
            expression: Expression {
                call_context: None,
                source,
                result: None,
                kind: ExpressionKind::Match {
                    subjects: std::sync::Arc::from([MatchOperand {
                        capture: Handle::invalid(),
                        value: subject,
                    }]),
                    arms: std::sync::Arc::from(arms),
                    default: None,
                },
            },
            discards_result: true,
        });
        Ok(())
    }

    fn emit_visit(
        &mut self,
        statements: &mut Vec<Statement>,
        visitor: MachineId,
        context: &Expression,
        info: Expression,
        payload: Option<(Expression, ReferenceAccess)>,
    ) -> Checked<()> {
        let source = info.source;
        let info_type = info.result.expect("description record");
        let slot = self
            .scope
            .push_local(info_type, None, "__reflection_info".to_owned());
        statements.push(Statement::Bind { slot, value: info });
        let borrow = |place: Expression, access| Expression {
            call_context: None,
            result: place.result,
            source,
            kind: ExpressionKind::Borrow {
                access,
                home: place.result.and_then(super::super::scalar_identity),
                place: std::sync::Arc::new(place),
                window: None,
            },
        };
        let context = if matches!(context.kind, ExpressionKind::Borrow { .. }) {
            context.clone()
        } else {
            borrow(context.clone(), ReferenceAccess::Mutable)
        };
        let mut arguments = vec![
            context,
            borrow(
                Expression {
                    call_context: None,
                    source,
                    result: Some(info_type),
                    kind: ExpressionKind::Slot(slot),
                },
                ReferenceAccess::Shared,
            ),
        ];
        if let Some((place, access)) = payload {
            arguments.push(borrow(place, access));
        }
        let signature = self.signatures.get(visitor);
        if !signature.is_some_and(|signature| {
            signature.result.is_none()
                && signature.membership_requires.is_empty()
                && signature.parameters.len() == arguments.len()
                && signature
                    .parameters
                    .iter()
                    .zip(&arguments)
                    .all(|(formal, argument)| Some(*formal) == argument.result)
        }) {
            return Err(refuse(
                self.machine_id,
                Construct::Machine,
                Unserved::Call("incompatible reflection visitor signature"),
            ));
        }
        statements.push(Statement::Evaluate {
            expression: Expression {
                call_context: None,
                source,
                result: None,
                kind: ExpressionKind::Call {
                    callee: CallTarget::Machine(visitor),
                    required_contract: None,
                    static_reach_binding: None,
                    static_reach_arguments: std::sync::Arc::from([]),
                    forwarded_binders: std::sync::Arc::from([]),
                    proof_arguments: std::sync::Arc::from([]),
                    arguments: std::sync::Arc::from(arguments),
                    designated: None,
                },
            },
            discards_result: true,
        });
        Ok(())
    }
}

pub(super) struct Description<'text> {
    pub(super) owner: &'text str,
    pub(super) name: &'text str,
    pub(super) identity: &'text str,
    pub(super) position: usize, // Declaration ordinal (including erased fields for `FieldInfo`).
    pub(super) number: Option<u64>, // Optional stable wire/field identity number.
    pub(super) bytes: ValueType, // Lowered `str` byte-view carrier type.
    pub(super) source: SourceOrigin,
}

impl Description<'_> {
    pub(super) fn record(
        &self,
        record: ValueType,
        field: Option<(&str, &str, bool)>,
    ) -> Expression {
        self.applied_record(record, field, self.owner, &[])
    }

    pub(super) fn applied_record(
        &self,
        record: ValueType,
        field: Option<(&str, &str, bool)>,
        application: &str,
        revision: &[u8],
    ) -> Expression {
        let expression = |kind, result| Expression {
            call_context: None,
            source: self.source,
            kind,
            result: Some(result),
        };
        let text = |value: &str| {
            expression(
                ExpressionKind::ByteLiteral(std::sync::Arc::from(value.as_bytes())),
                self.bytes,
            )
        };
        let number = |value: u64| {
            expression(
                ExpressionKind::Integer(IntegerValue::Unsigned(value.into())),
                ValueType::plain(ScalarType::Integer(
                    IntegerType::new(IntegerSign::Unsigned, 64).expect("u64"),
                )),
            )
        };
        let flag = |value| {
            expression(
                ExpressionKind::Boolean(value),
                ValueType::plain(ScalarType::Boolean),
            )
        };
        let mut members = vec![text(self.identity)];
        if let Some((case, _, _)) = field {
            members.push(text(case));
        }
        members.extend([text(self.owner), text(application), text(self.name)]);
        if let Some((_, qualified, _)) = field {
            members.push(text(qualified));
        }
        members.extend([number(self.position as u64), flag(self.number.is_some())]);
        if let Some((_, _, erased)) = field {
            members.push(flag(erased));
        }
        members.push(number(self.number.unwrap_or(0)));
        if field.is_some() {
            members.push(expression(
                ExpressionKind::ByteLiteral(std::sync::Arc::from(revision)),
                self.bytes,
            ));
        }
        expression(
            ExpressionKind::Record {
                mutable_omission: None,
                package_witnesses: std::sync::Arc::from([]),
                erased: std::sync::Arc::from([]),
                fields: members.into_iter().enumerate().collect(),
            },
            record,
        )
    }
}
