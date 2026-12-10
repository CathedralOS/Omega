use diagnostics::bracketed_display_names;

use crate::expression::{
    BinaryOperator, ExpressionNode, MatchPattern, StaticMachineArgument, TableBinaryExpression,
    TableCallExpression, TableCastExpression, TableUnaryExpression, UnaryOperator,
};
use crate::identifier::JoinedSyntaxPath;

impl ExpressionNode {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        match self {
            Self::Match(dispatch) => {
                let subjects = table.expressions.match_captures(*dispatch);
                let arms = table
                    .expressions
                    .match_arms(dispatch.arms)
                    .iter()
                    .map(|arm| {
                        let components = table.expressions.match_patterns(arm.patterns);
                        let mut head = match components {
                            [] if subjects.is_empty() && arm.guard.is_valid() => {
                                table.display_expression_name(arm.guard)
                            }
                            [] => "_".to_owned(),
                            _ => display_match_list(components.iter().map(
                                |pattern| match *pattern {
                                    MatchPattern::Value(value) => {
                                        table.display_expression_name(value)
                                    }
                                    MatchPattern::Destructure(pattern) => {
                                        display_destructure_pattern(table, pattern)
                                    }
                                    MatchPattern::Wildcard => "_".to_owned(),
                                },
                            )),
                        };
                        if !subjects.is_empty() && arm.guard.is_valid() {
                            head.push_str(" if ");
                            head.push_str(&table.display_expression_name(arm.guard));
                        }
                        format!("{head} -> {}", table.display_expression_name(arm.value))
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                if subjects.is_empty() {
                    format!("match {{ {arms} }}")
                } else {
                    let subjects = display_match_list(subjects.iter().map(|&capture| {
                        table.display_expression_name(
                            table.expressions.match_subject(capture).subject,
                        )
                    }));
                    format!("match {subjects} {{ {arms} }}")
                }
            }
            Self::Block(block) => {
                let tail = if block.tail.is_valid() {
                    table.display_expression_name(block.tail)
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
            Self::ArrayLiteral(values) => bracketed_display_names(
                table.expressions.expression_handles(*values).iter(),
                |value| table.display_expression_name(*value),
            ),
            Self::Atomic(atomic) => format!(
                "atomic[{:?}]({})",
                atomic.ordering,
                table.display_expression_name(atomic.value)
            ),
            Self::Binary(binary) => binary.display_name(table),
            Self::Boolean(value) => value.to_string(),
            Self::Cast(cast) => cast.display_name(table),
            Self::Call(call) => call.display_name(table),
            Self::Float(value) => value.as_str(table).to_owned(),
            Self::UndeterminedNaN(format) => {
                format!("<undetermined NaN {}>", format.name())
            }
            Self::Indexed(indexed) => {
                format!(
                    "{}[{}]",
                    table.display_expression_name(indexed.collection),
                    table.display_expression_name(indexed.index)
                )
            }
            Self::Integer(value) => value.to_string(),
            Self::Membership(membership) => {
                format!(
                    "{} in {}",
                    table.display_expression_name(membership.value),
                    table
                        .expressions
                        .identifier_path_members(membership.domain)
                        .joined_path_with_in(table, "::")
                )
            }
            Self::Member(member) => match member.position {
                Some(position) => format!(
                    "{}.{position}",
                    table.display_expression_name(member.receiver)
                ),
                None => format!(
                    "{}.{}",
                    table.display_expression_name(member.receiver),
                    member.member.as_str(table)
                ),
            },
            Self::Borrow(expression) => format!(
                "{}{}",
                expression.access.borrow_prefix(),
                table.display_expression_name(expression.target)
            ),
            Self::Name {
                members: path,
                application: path_application,
            } => display_path_parts(
                table.expressions.identifier_path_members(path.to_owned()),
                path_application.as_deref(),
                table,
                "::<",
            ),
            Self::Range(range) => {
                let separator = if range.end_inclusive { "..=" } else { ".." };
                match (range.start.is_valid(), range.end.is_valid()) {
                    (true, true) => format!(
                        "{}{}{}",
                        table.display_expression_name(range.start),
                        separator,
                        table.display_expression_name(range.end)
                    ),
                    (true, false) => format!(
                        "{}{}",
                        table.display_expression_name(range.start),
                        separator
                    ),
                    (false, true) => {
                        format!("{}{}", separator, table.display_expression_name(range.end))
                    }
                    (false, false) => separator.to_owned(),
                }
            }
            Self::StructLiteral(struct_literal) => {
                struct_literal.constructor_name.as_str(table).to_owned()
            }
            Self::String(value) => source_text::display_literal_bytes(value),
            Self::Unary(unary) => unary.display_name(table),
            Self::ZeroValue(_) => "zero_value::<type>()".to_owned(),
            Self::TypeExpression(_) => "<type expression>".to_owned(),
            Self::RequirementBinding(_) => "<requirement binding>".to_owned(),
        }
    }
}

fn display_match_list(mut items: impl Iterator<Item = String>) -> String {
    let Some(first) = items.next() else {
        return "()".to_owned();
    };
    let Some(second) = items.next() else {
        return first;
    };
    let mut rendered = String::with_capacity(first.len() + second.len() + 4);
    rendered.push('(');
    rendered.push_str(&first);
    rendered.push_str(", ");
    rendered.push_str(&second);
    for item in items {
        rendered.push_str(", ");
        rendered.push_str(&item);
    }
    rendered.push(')');
    rendered
}

fn display_destructure_pattern(
    table: &crate::SyntaxTrees,
    pattern: crate::expression::TableDestructurePattern,
) -> String {
    use crate::expression::MatchFieldAction;
    let mut fields = table
        .expressions
        .match_fields(pattern.fields)
        .iter()
        .map(|field| {
            let member = field.member.as_str(table);
            match &field.action {
                MatchFieldAction::Bind(binding) if binding.as_str(table) == member => {
                    member.to_owned()
                }
                MatchFieldAction::Bind(binding) => {
                    format!("{member} as {}", binding.as_str(table))
                }
                MatchFieldAction::Equal(value) => {
                    format!("{member}: {}", table.display_expression_name(*value))
                }
                MatchFieldAction::Waive => format!("{member} as _"),
            }
        })
        .collect::<Vec<_>>();
    if pattern.has_rest {
        fields.push("..".to_owned());
    }
    let selectors = table
        .statements
        .outcome_proof_selectors(pattern.proof_selectors);
    let proofs = if selectors.is_empty() {
        String::new()
    } else {
        format!(
            "; {}",
            selectors
                .iter()
                .map(|selector| format!(
                    "{}: {}",
                    selector.output_field.as_str(table),
                    selector.binding.as_str(table)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    let guard = if pattern.guard.is_valid() {
        format!(" if {}", table.display_expression_name(pattern.guard))
    } else {
        String::new()
    };
    format!(
        "{} {{ {}{proofs} }}{guard}",
        table.display_expression_name(pattern.head),
        fields.join(", ")
    )
}

impl TableBinaryExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        format!(
            "{} {}{} {}",
            table.display_expression_name(self.left),
            self.operator.display_name(),
            self.policy.operator_suffix(),
            table.display_expression_name(self.right)
        )
    }
}

impl TableUnaryExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        format!(
            "{}{}",
            self.operator.display_name(),
            table.display_expression_name(self.operand)
        )
    }
}

impl TableCastExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let target_type = table
            .expressions
            .identifier_path_members(self.target_label)
            .joined_path_with_in(table, "::");
        format!(
            "{} as {}",
            table.display_expression_name(self.value),
            target_type
        )
    }
}

impl TableCallExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut rendered = String::new();
        if self.receiver.is_valid() {
            rendered.push_str(&table.display_expression_name(self.receiver));
            rendered.push('.');
        }
        rendered.push_str(self.target.as_str(table));
        if !self.lifetime_arguments.is_empty() || !self.machine_arguments.is_empty() {
            rendered.push_str("::<");
            let mut first = true;
            for lifetime in &self.lifetime_arguments {
                if !first {
                    rendered.push_str(", ");
                }
                first = false;
                rendered.push('\'');
                rendered.push_str(lifetime.as_str(table));
            }
            for argument in &self.machine_arguments {
                if !first {
                    rendered.push_str(", ");
                }
                first = false;
                rendered.push_str(&argument.display_name(table));
            }
            rendered.push('>');
        }
        rendered.push('(');
        for (index, argument) in table
            .expressions
            .expression_handles(self.arguments)
            .iter()
            .enumerate()
        {
            if index > 0 {
                rendered.push_str(", ");
            }
            rendered.push_str(&table.display_expression_name(*argument));
        }
        rendered.push(')');
        rendered
    }
}

fn display_path_parts(
    path: &[crate::identifier::Identifier],
    application: Option<&crate::expression::StaticSymbolApplication>,
    table: &crate::SyntaxTrees,
    argument_opener: &str,
) -> String {
    let mut rendered = path.joined_path_with_in(table, "::");
    if let Some(application) = application {
        rendered.push_str(argument_opener);
        let mut first = true;
        for lifetime in &application.lifetime_arguments {
            if !first {
                rendered.push_str(", ");
            }
            first = false;
            rendered.push('\'');
            rendered.push_str(lifetime.as_str(table));
        }
        for argument in &application.arguments {
            if !first {
                rendered.push_str(", ");
            }
            first = false;
            rendered.push_str(&argument.display_name(table));
        }
        rendered.push('>');
        if let Some(member) = table.expressions.static_member(application.member) {
            rendered.push_str("::");
            rendered.push_str(&member.display_path(table, argument_opener));
        }
    }
    rendered
}

impl StaticMachineArgument {
    fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        self.display_path(table, "<")
    }

    fn display_path(&self, table: &crate::SyntaxTrees, argument_opener: &str) -> String {
        if self.type_reference.is_valid() {
            return "<structural type>".to_owned();
        }
        if let Some(literal) = &self.const_literal {
            return literal.to_string();
        }
        if let Some(projection) = &self.evidence_projection {
            return format!(
                "{}.{}",
                projection.term.as_str(table),
                projection.member.as_str(table)
            );
        }
        display_path_parts(
            &self.path,
            self.application.as_deref(),
            table,
            argument_opener,
        )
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
