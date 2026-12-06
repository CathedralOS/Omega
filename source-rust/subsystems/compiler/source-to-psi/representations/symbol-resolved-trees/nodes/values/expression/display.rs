use diagnostics::{bracketed_display_names, comma_join_display};

use crate::source_resolved::expression::{
    BinaryOperator, ExpressionNode, ExpressionTable, StaticMachineArgument, TableBinaryExpression,
    TableCallExpression, TableCastExpression, TableUnaryExpression, UnaryOperator,
};
use crate::source_resolved::name::DiagnosticName;

impl ExpressionNode {
    pub fn display_name(&self, table: &ExpressionTable) -> String {
        match self {
            Self::Match(dispatch) => {
                let subjects = table.match_captures(*dispatch);
                let arms = table.match_arms(dispatch.arms).iter().map(|arm| {
            let components = table.match_patterns(arm.patterns);
            let mut head = match components {
                [] if subjects.is_empty() && arm.guard.is_valid() => {
                    table.display_name(arm.guard)
                }
                [] => "_".to_owned(),
                _ => display_match_list(components.iter().map(|pattern| match *pattern {
                    crate::source_resolved::expression::MatchPattern::Value(value) => {
                        table.display_name(value)
                    }
                    crate::source_resolved::expression::MatchPattern::Destructure(pattern) => display_destructure_pattern(table, pattern),
                    crate::source_resolved::expression::MatchPattern::Wildcard => "_".to_owned(),
                })),
            };
            if !subjects.is_empty() && arm.guard.is_valid() {
                head.push_str(" if ");
                head.push_str(&table.display_name(arm.guard));
            }
            format!("{head} -> {}", table.display_name(arm.value))
        }).collect::<Vec<_>>().join(", ");
                if subjects.is_empty() {
                    format!("match {{ {arms} }}")
                } else {
                    let subjects =
                        display_match_list(subjects.iter().map(|&capture| {
                            table.display_name(table.match_subject(capture).subject)
                        }));
                    format!("match {subjects} {{ {arms} }}")
                }
            }
            Self::Block(block) => {
                let tail = if block.tail.is_valid() {
                    table.display_name(block.tail)
                } else {
                    String::new()
                };
                if block.statements.is_empty() {
                    format!("{{ {tail} }}")
                } else {
                    format!("{{ ...; {tail} }}")
                }
            }
            Self::SavedSubject(saved) => {
                format!("<saved subject #{}>", saved.capture.arena_index())
            }
            Self::ArrayLiteral(values) => {
                bracketed_display_names(table.expression_handles(*values).iter(), |value| {
                    table.display_name(*value)
                })
            }
            Self::Atomic(atomic) => format!(
                "atomic[{:?}]({})",
                atomic.ordering,
                table.display_name(atomic.value)
            ),
            Self::Binary(binary) => binary.display_name(table),
            Self::Boolean(value) => value.to_string(),
            Self::Cast(cast) => cast.display_name(table),
            Self::Call(call) => call.display_name(table),
            Self::Float(value) => value.to_string(),
            Self::UndeterminedNaN(format) => {
                format!("<undetermined NaN {}>", format.name())
            }
            Self::Indexed(indexed) => {
                format!(
                    "{}[{}]",
                    table.display_name(indexed.collection),
                    table.display_name(indexed.index)
                )
            }
            Self::Integer(value) => value.to_string(),
            Self::Membership(membership) => {
                format!(
                    "{} in {}",
                    table.display_name(membership.value),
                    display_name_path(table.name_path_members(membership.domain), "::")
                )
            }
            Self::Member(member) => {
                format!("{}.{}", table.display_name(member.receiver), member.member)
            }
            Self::RequirementBinding(binding) => format!(
                "({} satisfies {}::{})",
                table.display_name(binding.machine),
                binding.trait_name,
                binding.requirement,
            ),
            Self::Borrow(expression) => format!(
                "{}{}",
                expression.access.borrow_prefix(),
                table.display_name(expression.target)
            ),
            Self::Name(path) => {
                if let Some(argument) = table.static_member(path.static_application) {
                    argument.display_name_in(table)
                } else if path.static_application.is_valid() {
                    "<missing applied declaration>".to_owned()
                } else {
                    display_name_path(table.name_path_members(path.members), "::")
                }
            }
            Self::Range(range) => match (range.start.is_valid(), range.end.is_valid()) {
                (true, true) => format!(
                    "{}..{}",
                    table.display_name(range.start),
                    table.display_name(range.end)
                ),
                (true, false) => format!("{}..", table.display_name(range.start)),
                (false, true) => format!("..{}", table.display_name(range.end)),
                (false, false) => "..".to_string(),
            },
            Self::StructLiteral(struct_literal) => struct_literal.type_name.to_string(),
            Self::String(value) => source_text::display_literal_bytes(value),
            Self::Unary(unary) => unary.display_name(table),
            Self::TypeExpression(_) => "type".to_owned(),
            Self::ZeroValue(_) => "zero_value::<type>()".to_owned(),
        }
    }
}

fn display_match_list(items: impl Iterator<Item = String>) -> String {
    let values: Vec<_> = items.collect();
    match values.as_slice() {
        [single] => single.clone(),
        _ => format!("({})", values.join(", ")),
    }
}

fn display_destructure_pattern(
    table: &ExpressionTable,
    pattern: crate::source_resolved::expression::TableDestructurePattern,
) -> String {
    use crate::source_resolved::expression::MatchFieldAction;
    let mut fields = table
        .match_fields(pattern.fields)
        .iter()
        .map(|field| {
            let member = field.member.as_str();
            match &field.action {
                MatchFieldAction::Bind(binding) if binding.as_str() == member => member.to_owned(),
                MatchFieldAction::Bind(binding) => {
                    format!("{member} as {}", binding.as_str())
                }
                MatchFieldAction::Equal(value) => {
                    format!("{member}: {}", table.display_name(*value))
                }
                MatchFieldAction::Waive => format!("{member} as _"),
            }
        })
        .collect::<Vec<_>>();
    if pattern.has_rest {
        fields.push("..".to_owned());
    }
    let selectors = table.match_proof_selectors(pattern.proof_selectors);
    let proofs = if selectors.is_empty() {
        String::new()
    } else {
        format!(
            "; {}",
            selectors
                .iter()
                .map(|selector| format!(
                    "{}: {}",
                    selector.output_field.as_str(),
                    selector.binding.as_str()
                ))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let guard = if pattern.guard.is_valid() {
        format!(" if {}", table.display_name(pattern.guard))
    } else {
        String::new()
    };
    format!(
        "{} {{ {}{proofs} }}{guard}",
        table.display_name(pattern.head),
        fields.join(", ")
    )
}

pub fn display_name_path(path: &[DiagnosticName], separator: &str) -> String {
    let byte_count = path.iter().map(|name| name.as_str().len()).sum::<usize>()
        + separator.len().saturating_mul(path.len().saturating_sub(1));
    let mut display_name = String::with_capacity(byte_count);

    for (index, name) in path.iter().enumerate() {
        if index > 0 {
            display_name.push_str(separator);
        }

        display_name.push_str(name.as_str());
    }

    display_name
}

impl TableBinaryExpression {
    pub fn display_name(&self, table: &ExpressionTable) -> String {
        format!(
            "{} {}{} {}",
            table.display_name(self.left),
            self.operator.display_name(),
            self.policy.operator_suffix(),
            table.display_name(self.right)
        )
    }
}

impl TableUnaryExpression {
    pub fn display_name(&self, table: &ExpressionTable) -> String {
        format!(
            "{}{}",
            self.operator.display_name(),
            table.display_name(self.operand)
        )
    }
}

impl TableCastExpression {
    pub fn display_name(&self, table: &ExpressionTable) -> String {
        let target_type = display_name_path(table.name_path_members(self.target_label), "::");
        format!("{} as {}", table.display_name(self.value), target_type)
    }
}

impl TableCallExpression {
    pub fn display_name(&self, table: &ExpressionTable) -> String {
        let static_arguments: Vec<_> = self
            .lifetime_arguments
            .iter()
            .map(|lifetime| format!("'{}", lifetime.as_str()))
            .chain(
                self.machine_arguments
                    .iter()
                    .map(|argument| argument.display_name_in(table)),
            )
            .collect();
        let machine_arguments = if static_arguments.is_empty() {
            String::new()
        } else {
            format!("::<{}>", static_arguments.join(", "))
        };
        let arguments = comma_join_display(table.expression_handles(self.arguments), |argument| {
            table.display_name(*argument)
        });

        if self.receiver.is_valid() {
            format!(
                "{}.{}{machine_arguments}({arguments})",
                table.display_name(self.receiver),
                self.target
            )
        } else {
            format!("{}{machine_arguments}({arguments})", self.target)
        }
    }
}

impl StaticMachineArgument {
    pub fn display_name_in(&self, table: &ExpressionTable) -> String {
        self.display_name_with_owner(Some(table))
    }

    fn display_name_with_owner(&self, table: Option<&ExpressionTable>) -> String {
        if self.type_reference.is_valid() {
            return "<structural type>".to_owned();
        }
        if let Some(literal) = &self.const_literal {
            return literal.to_string();
        }
        if let Some(projection) = &self.evidence_projection {
            return format!("{}.{}", projection.term, projection.member);
        }
        let mut rendered = display_name_path(&self.path, "::");
        if let Some(application) = &self.application {
            let mut arguments = application
                .lifetime_arguments
                .iter()
                .map(|lifetime| format!("'{lifetime}"))
                .collect::<Vec<_>>();
            arguments.extend(
                application
                    .arguments
                    .iter()
                    .map(|argument| argument.display_name_with_owner(table)),
            );
            rendered.push('<');
            rendered.push_str(&arguments.join(", "));
            rendered.push('>');
            if application.member.is_valid() {
                rendered.push_str("::");
                match table.and_then(|table| table.static_member(application.member)) {
                    Some(member) => rendered.push_str(&member.display_name_with_owner(table)),
                    None => rendered.push_str("<qualified member requires owning table>"),
                }
            }
        }
        rendered
    }
}

impl BinaryOperator {
    pub fn display_name(self) -> &'static str {
        match self {
            Self::Add => "+",
            Self::And => "&&",
            Self::BitwiseAnd => "&",
            Self::BitwiseOr => "|",
            Self::BitwiseXor => "^",
            Self::Divide => "/",
            Self::Equal => "==",
            Self::Greater => ">",
            Self::GreaterOrEqual => ">=",
            Self::Less => "<",
            Self::LessOrEqual => "<=",
            Self::Modulo => "%",
            Self::Multiply => "*",
            Self::NotEqual => "!=",
            Self::Or => "||",
            Self::ShiftLeft => "<<",
            Self::ShiftRight => ">>",
            Self::Subtract => "-",
        }
    }
}

impl UnaryOperator {
    pub fn display_name(self) -> &'static str {
        match self {
            Self::BitwiseNot => "~",
            Self::LogicalNot => "!",
            Self::Dereference => "$",
        }
    }
}
