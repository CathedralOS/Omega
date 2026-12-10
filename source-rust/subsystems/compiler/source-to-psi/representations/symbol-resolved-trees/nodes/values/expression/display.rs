use diagnostics::bracketed_display_names;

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
                let mut rendered = String::from("match ");
                if !subjects.is_empty() {
                    write_match_list(
                        &mut rendered,
                        subjects.iter().map(|&capture| {
                            table.display_name(table.match_subject(capture).subject)
                        }),
                    );
                    rendered.push(' ');
                }
                rendered.push_str("{ ");
                for (index, arm) in table.match_arms(dispatch.arms).iter().enumerate() {
                    if index > 0 {
                        rendered.push_str(", ");
                    }
                    let components = table.match_patterns(arm.patterns);
                    match components {
                        [] if subjects.is_empty() && arm.guard.is_valid() => {
                            rendered.push_str(&table.display_name(arm.guard));
                        }
                        [] => rendered.push('_'),
                        _ => write_match_list(
                            &mut rendered,
                            components.iter().map(|pattern| match *pattern {
                                crate::source_resolved::expression::MatchPattern::Value(value) => {
                                    table.display_name(value)
                                }
                                crate::source_resolved::expression::MatchPattern::Destructure(
                                    pattern,
                                ) => display_destructure_pattern(table, pattern),
                                crate::source_resolved::expression::MatchPattern::Wildcard => {
                                    "_".to_owned()
                                }
                            }),
                        ),
                    }
                    if !subjects.is_empty() && arm.guard.is_valid() {
                        rendered.push_str(" if ");
                        rendered.push_str(&table.display_name(arm.guard));
                    }
                    rendered.push_str(" -> ");
                    rendered.push_str(&table.display_name(arm.value));
                }
                rendered.push_str(" }");
                rendered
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

fn write_match_list(out: &mut String, mut items: impl Iterator<Item = String>) {
    let Some(first) = items.next() else {
        out.push_str("()");
        return;
    };
    let Some(second) = items.next() else {
        out.push_str(&first);
        return;
    };
    out.push('(');
    out.push_str(&first);
    out.push_str(", ");
    out.push_str(&second);
    for item in items {
        out.push_str(", ");
        out.push_str(&item);
    }
    out.push(')');
}

fn display_destructure_pattern(
    table: &ExpressionTable,
    pattern: crate::source_resolved::expression::TableDestructurePattern,
) -> String {
    use crate::source_resolved::expression::MatchFieldAction;
    let mut rendered = table.display_name(pattern.head);
    rendered.push_str(" { ");
    let mut first_field = true;
    for field in table.match_fields(pattern.fields) {
        if !first_field {
            rendered.push_str(", ");
        }
        first_field = false;
        let member = field.member.as_str();
        rendered.push_str(member);
        match &field.action {
            MatchFieldAction::Bind(binding) if binding.as_str() == member => {}
            MatchFieldAction::Bind(binding) => {
                rendered.push_str(" as ");
                rendered.push_str(binding.as_str());
            }
            MatchFieldAction::Equal(value) => {
                rendered.push_str(": ");
                rendered.push_str(&table.display_name(*value));
            }
            MatchFieldAction::Waive => {
                rendered.push_str(" as _");
            }
        }
    }
    if pattern.has_rest {
        if !first_field {
            rendered.push_str(", ");
        }
        rendered.push_str("..");
    }
    let selectors = table.match_proof_selectors(pattern.proof_selectors);
    if !selectors.is_empty() {
        rendered.push_str("; ");
        for (index, selector) in selectors.iter().enumerate() {
            if index > 0 {
                rendered.push_str(", ");
            }
            rendered.push_str(selector.output_field.as_str());
            rendered.push_str(": ");
            rendered.push_str(selector.binding.as_str());
        }
    }
    rendered.push_str(" }");
    if pattern.guard.is_valid() {
        rendered.push_str(" if ");
        rendered.push_str(&table.display_name(pattern.guard));
    }
    rendered
}

pub fn display_name_path(path: &[DiagnosticName], separator: &str) -> String {
    match path {
        [] => return String::new(),
        [single] => return single.as_str().to_owned(),
        _ => {}
    }
    let byte_count = path.iter().map(|name| name.as_str().len()).sum::<usize>()
        + separator.len().saturating_mul(path.len() - 1);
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
        let mut rendered = if self.receiver.is_valid() {
            let mut prefix = table.display_name(self.receiver);
            prefix.push('.');
            prefix.push_str(self.target.as_str());
            prefix
        } else {
            self.target.as_str().to_owned()
        };

        if !self.lifetime_arguments.is_empty() || !self.machine_arguments.is_empty() {
            rendered.push_str("::<");
            let mut first = true;
            for lifetime in &self.lifetime_arguments {
                if !first {
                    rendered.push_str(", ");
                }
                first = false;
                rendered.push('\'');
                rendered.push_str(lifetime.as_str());
            }
            for argument in &self.machine_arguments {
                if !first {
                    rendered.push_str(", ");
                }
                first = false;
                rendered.push_str(&argument.display_name_in(table));
            }
            rendered.push('>');
        }

        rendered.push('(');
        for (index, argument) in table.expression_handles(self.arguments).iter().enumerate() {
            if index > 0 {
                rendered.push_str(", ");
            }
            rendered.push_str(&table.display_name(*argument));
        }
        rendered.push(')');
        rendered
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
            rendered.push('<');
            let mut first = true;
            for lifetime in &application.lifetime_arguments {
                if !first {
                    rendered.push_str(", ");
                }
                first = false;
                rendered.push('\'');
                rendered.push_str(lifetime.as_str());
            }
            for argument in &application.arguments {
                if !first {
                    rendered.push_str(", ");
                }
                first = false;
                rendered.push_str(&argument.display_name_with_owner(table));
            }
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
