// Support module formatting `ExpressionNode` values and static symbol paths for diagnostics and tests.

use crate::identifier::Identifier;
use std::fmt::Write as _;

use crate::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchPattern, StaticMachineArgument,
    TableBinaryExpression, TableCallExpression, TableCastExpression, TableUnaryExpression,
    UnaryOperator,
};

fn write_expression(
    table: &crate::SyntaxTrees,
    handle: ExpressionHandle,
    output_text: &mut String,
) {
    table
        .expressions
        .expression(handle)
        .write_display_name(table, output_text);
}

fn write_joined_path(
    table: &crate::SyntaxTrees,
    path: &[crate::identifier::Identifier],
    separator: &str,
    append: &mut impl FnMut(&str),
) {
    for (index, segment) in path.iter().enumerate() {
        if index > 0 {
            append(separator);
        }
        append(segment.as_str(table));
    }
}

impl ExpressionNode {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, output_text: &mut String) {
        match self {
            Self::Match(dispatch) => {
                let subjects = table.expressions.match_captures(*dispatch);
                output_text.push_str("match ");
                if !subjects.is_empty() {
                    if subjects.len() > 1 {
                        output_text.push('(');
                    }
                    for (index, &capture) in subjects.iter().enumerate() {
                        if index > 0 {
                            output_text.push_str(", ");
                        }
                        write_expression(
                            table,
                            table.expressions.match_subject(capture).subject,
                            output_text,
                        );
                    }
                    if subjects.len() > 1 {
                        output_text.push(')');
                    }
                    output_text.push(' ');
                }
                output_text.push_str("{ ");
                for (arm_index, arm) in table
                    .expressions
                    .match_arms(dispatch.arms)
                    .iter()
                    .enumerate()
                {
                    if arm_index > 0 {
                        output_text.push_str(", ");
                    }
                    let components = table.expressions.match_patterns(arm.patterns);
                    match components {
                        [] if subjects.is_empty() && arm.guard.is_valid() => {
                            write_expression(table, arm.guard, output_text);
                        }
                        [] => output_text.push('_'),
                        _ => {
                            if components.len() > 1 {
                                output_text.push('(');
                            }
                            for (index, &pattern) in components.iter().enumerate() {
                                if index > 0 {
                                    output_text.push_str(", ");
                                }
                                match pattern {
                                    MatchPattern::Value(value) => {
                                        write_expression(table, value, output_text);
                                    }
                                    MatchPattern::Destructure(pattern) => {
                                        write_destructure_pattern(table, pattern, output_text);
                                    }
                                    MatchPattern::Wildcard => output_text.push('_'),
                                }
                            }
                            if components.len() > 1 {
                                output_text.push(')');
                            }
                        }
                    }
                    if !subjects.is_empty() && arm.guard.is_valid() {
                        output_text.push_str(" if ");
                        write_expression(table, arm.guard, output_text);
                    }
                    output_text.push_str(" -> ");
                    write_expression(table, arm.value, output_text);
                }
                output_text.push_str(" }");
            }
            Self::Block(block) => {
                if block.statements.is_empty() {
                    output_text.push_str("{ ");
                } else {
                    output_text.push_str("{ ...; ");
                }
                if block.tail.is_valid() {
                    write_expression(table, block.tail, output_text);
                }
                output_text.push_str(" }");
            }
            Self::SavedSubject(saved) => {
                let _ = write!(
                    output_text,
                    "<saved subject #{}>",
                    saved.capture.arena_index()
                );
            }
            Self::ArrayLiteral(values) => {
                output_text.push('[');
                for (index, &value) in table
                    .expressions
                    .expression_handles(*values)
                    .iter()
                    .enumerate()
                {
                    if index > 0 {
                        output_text.push_str(", ");
                    }
                    write_expression(table, value, output_text);
                }
                output_text.push(']');
            }
            Self::Atomic(atomic) => {
                let _ = write!(output_text, "atomic[{:?}](", atomic.ordering);
                write_expression(table, atomic.value, output_text);
                output_text.push(')');
            }
            Self::Binary(binary) => binary.write_display_name(table, output_text),
            Self::Boolean(value) => output_text.push_str(if *value { "true" } else { "false" }),
            Self::Cast(cast_handle) => table
                .expressions
                .cast(*cast_handle)
                .write_display_name(table, output_text),
            Self::Call(call) => call.write_display_name(table, output_text),
            Self::Float(value) => output_text.push_str(value.as_str(table)),
            Self::UndeterminedNaN(format) => {
                output_text.push_str("<undetermined NaN ");
                output_text.push_str(format.name());
                output_text.push('>');
            }
            Self::Indexed(indexed) => {
                write_expression(table, indexed.collection, output_text);
                output_text.push('[');
                write_expression(table, indexed.index, output_text);
                output_text.push(']');
            }
            Self::Integer(value) => {
                let _ = write!(output_text, "{value}");
            }
            Self::Membership(membership_handle) => {
                let membership = table.expressions.membership(*membership_handle);
                write_expression(table, membership.value, output_text);
                output_text.push_str(" in ");
                write_joined_path(
                    table,
                    table.expressions.identifier_path_members(membership.domain),
                    "::",
                    &mut |part| output_text.push_str(part),
                );
            }
            Self::Member(member_handle) => {
                let member = table.expressions.member(*member_handle);
                write_expression(table, member.receiver, output_text);
                output_text.push('.');
                match member.position {
                    Some(position) => {
                        let _ = write!(output_text, "{position}");
                    }
                    None => output_text.push_str(member.member.as_str(table)),
                }
            }
            Self::Borrow(expression) => {
                output_text.push_str(expression.access.borrow_prefix());
                write_expression(table, expression.target, output_text);
            }
            Self::Name {
                members: path,
                application: path_application,
            } => write_path_parts(
                table.expressions.identifier_path_members(*path),
                path_application.as_deref(),
                table,
                "::<",
                &mut |part| output_text.push_str(part),
            ),
            Self::Range(range) => {
                let separator = if range.end_inclusive { "..=" } else { ".." };
                if range.start.is_valid() {
                    write_expression(table, range.start, output_text);
                }
                output_text.push_str(separator);
                if range.end.is_valid() {
                    write_expression(table, range.end, output_text);
                }
            }
            Self::StructLiteral(struct_literal_handle) => {
                let struct_literal = table.expressions.struct_literal(*struct_literal_handle);
                output_text.push_str(struct_literal.constructor_name.as_str(table));
            }
            Self::String(value) => output_text.push_str(&source_text::display_literal_bytes(value)),
            Self::Unary(unary) => unary.write_display_name(table, output_text),
            Self::ZeroValue(_) => output_text.push_str("zero_value::<type>()"),
            Self::TypeExpression(_) => output_text.push_str("<type expression>"),
            Self::RequirementBinding(_) => output_text.push_str("<requirement binding>"),
        }
    }
}

fn write_destructure_pattern(
    table: &crate::SyntaxTrees,
    pattern: crate::expression::TableDestructurePattern,
    output_text: &mut String,
) {
    use crate::expression::MatchFieldAction;
    write_expression(table, pattern.head, output_text);
    output_text.push_str(" { ");
    let fields = table.expressions.match_fields(pattern.fields);
    for (index, field) in fields.iter().enumerate() {
        if index > 0 {
            output_text.push_str(", ");
        }
        let member = field.member.as_str(table);
        output_text.push_str(member);
        match &field.action {
            MatchFieldAction::Bind(binding) if binding.as_str(table) == member => {}
            MatchFieldAction::Bind(binding) => {
                output_text.push_str(" as ");
                output_text.push_str(binding.as_str(table));
            }
            MatchFieldAction::Equal(value) => {
                output_text.push_str(": ");
                write_expression(table, *value, output_text);
            }
            MatchFieldAction::Waive => output_text.push_str(" as _"),
        }
    }
    if pattern.has_rest {
        if !fields.is_empty() {
            output_text.push_str(", ");
        }
        output_text.push_str("..");
    }
    let selectors = table
        .statements
        .outcome_proof_selectors(pattern.proof_selectors);
    if !selectors.is_empty() {
        output_text.push_str("; ");
        for (index, selector) in selectors.iter().enumerate() {
            if index > 0 {
                output_text.push_str(", ");
            }
            output_text.push_str(selector.output_field.as_str(table));
            output_text.push_str(": ");
            output_text.push_str(selector.binding.as_str(table));
        }
    }
    output_text.push_str(" }");
    if pattern.guard.is_valid() {
        output_text.push_str(" if ");
        write_expression(table, pattern.guard, output_text);
    }
}

impl TableBinaryExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, output_text: &mut String) {
        write_expression(table, self.left, output_text);
        output_text.push(' ');
        output_text.push_str(self.operator.display_name());
        output_text.push_str(self.policy.operator_suffix());
        output_text.push(' ');
        write_expression(table, self.right, output_text);
    }
}

impl TableUnaryExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, output_text: &mut String) {
        output_text.push_str(self.operator.display_name());
        write_expression(table, self.operand, output_text);
    }
}

impl TableCastExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, output_text: &mut String) {
        write_expression(table, self.value, output_text);
        output_text.push_str(" as ");
        write_joined_path(
            table,
            table.expressions.identifier_path_members(self.target_label),
            "::",
            &mut |part| output_text.push_str(part),
        );
    }
}

impl TableCallExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, output_text: &mut String) {
        if self.is_runtime_invoke {
            output_text.push_str("invoke ");
        }
        if self.receiver.is_valid() {
            write_expression(table, self.receiver, output_text);
            output_text.push('.');
        }
        output_text.push_str(self.target.as_str(table));
        if !self.lifetime_arguments.is_empty() || !self.machine_arguments.is_empty() {
            output_text.push_str("::<");
            let mut first = true;
            for lifetime in self.lifetime_arguments.iter() {
                if !first {
                    output_text.push_str(", ");
                }
                first = false;
                output_text.push('\'');
                output_text.push_str(lifetime.as_str(table));
            }
            for argument in self.machine_arguments.iter() {
                if !first {
                    output_text.push_str(", ");
                }
                first = false;
                argument.write_display_path(table, "<", &mut |part| output_text.push_str(part));
            }
            output_text.push('>');
        }
        output_text.push('(');
        for (index, &argument) in table
            .expressions
            .expression_handles(self.arguments)
            .iter()
            .enumerate()
        {
            if index > 0 {
                output_text.push_str(", ");
            }
            write_expression(table, argument, output_text);
        }
        output_text.push(')');
    }
}

impl crate::expression::StaticSymbolApplication {
    /// Reuse the inner source span while the displayed path matches it.
    /// Only the first difference needs storage for the normalized spelling.
    pub fn display_identifier(
        &self,
        table: &crate::SyntaxTrees,
        path: &[Identifier],
        authored: Identifier,
    ) -> Identifier {
        // Stream pieces against `authored` and only allocate `normalized` on the
        // first byte mismatch, so already-normalized spellings return `authored` zero-copy.
        let source = authored.as_str(table);
        let mut matched = 0;
        let mut normalized = String::new();
        write_path_parts(path, Some(self), table, "::<", &mut |part| {
            if normalized.is_empty() {
                if source[matched..].starts_with(part) {
                    matched += part.len();
                    return;
                }
                normalized.reserve(matched + part.len());
                normalized.push_str(&source[..matched]);
            }
            normalized.push_str(part);
        });
        if normalized.is_empty() {
            if matched == source.len() {
                return authored;
            }
            normalized.push_str(&source[..matched]);
        }
        Identifier::new(normalized, authored.source_span())
    }
}

fn write_path_parts(
    path: &[crate::identifier::Identifier],
    application: Option<&crate::expression::StaticSymbolApplication>,
    table: &crate::SyntaxTrees,
    argument_opener: &str,
    append: &mut impl FnMut(&str),
) {
    write_joined_path(table, path, "::", append);
    if let Some(application) = application {
        append(argument_opener);
        let mut first = true;
        for lifetime in application.lifetime_arguments.iter() {
            if !first {
                append(", ");
            }
            first = false;
            append("'");
            append(lifetime.as_str(table));
        }
        for argument in application.arguments.iter() {
            if !first {
                append(", ");
            }
            first = false;
            argument.write_display_path(table, "<", append);
        }
        append(">");
        if let Some(member) = table.expressions.static_member(application.member) {
            append("::");
            member.write_display_path(table, argument_opener, append);
        }
    }
}

impl StaticMachineArgument {
    fn write_display_path(
        &self,
        table: &crate::SyntaxTrees,
        argument_opener: &str,
        append: &mut impl FnMut(&str),
    ) {
        if self.type_reference.is_valid() {
            append("<structural type>");
            return;
        }
        if let Some(literal) = &self.const_literal {
            append(literal.canonical_spelling().as_str());
            return;
        }
        if let Some(projection) = &self.evidence_projection {
            append(projection.term.as_str(table));
            append(".");
            append(projection.member.as_str(table));
            return;
        }
        write_path_parts(
            &self.path,
            self.application.as_deref(),
            table,
            argument_opener,
            append,
        );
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
