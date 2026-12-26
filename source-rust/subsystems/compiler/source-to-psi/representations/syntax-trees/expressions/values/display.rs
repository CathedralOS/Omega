// Support module formatting `ExpressionNode` values and static symbol paths for diagnostics and tests.

use crate::identifier::Identifier;
use std::fmt::Write as _;

use crate::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, MatchPattern, StaticMachineArgument,
    TableBinaryExpression, TableCallExpression, TableCastExpression, TableUnaryExpression,
    UnaryOperator,
};

fn write_expression(table: &crate::SyntaxTrees, handle: ExpressionHandle, out: &mut String) {
    table
        .expressions
        .expression(handle)
        .write_display_name(table, out);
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

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, out: &mut String) {
        match self {
            Self::Match(dispatch) => {
                let subjects = table.expressions.match_captures(*dispatch);
                out.push_str("match ");
                if !subjects.is_empty() {
                    if subjects.len() > 1 {
                        out.push('(');
                    }
                    for (index, &capture) in subjects.iter().enumerate() {
                        if index > 0 {
                            out.push_str(", ");
                        }
                        write_expression(
                            table,
                            table.expressions.match_subject(capture).subject,
                            out,
                        );
                    }
                    if subjects.len() > 1 {
                        out.push(')');
                    }
                    out.push(' ');
                }
                out.push_str("{ ");
                for (arm_index, arm) in table
                    .expressions
                    .match_arms(dispatch.arms)
                    .iter()
                    .enumerate()
                {
                    if arm_index > 0 {
                        out.push_str(", ");
                    }
                    let components = table.expressions.match_patterns(arm.patterns);
                    match components {
                        [] if subjects.is_empty() && arm.guard.is_valid() => {
                            write_expression(table, arm.guard, out);
                        }
                        [] => out.push('_'),
                        _ => {
                            if components.len() > 1 {
                                out.push('(');
                            }
                            for (index, &pattern) in components.iter().enumerate() {
                                if index > 0 {
                                    out.push_str(", ");
                                }
                                match pattern {
                                    MatchPattern::Value(value) => {
                                        write_expression(table, value, out);
                                    }
                                    MatchPattern::Destructure(pattern) => {
                                        write_destructure_pattern(table, pattern, out);
                                    }
                                    MatchPattern::Wildcard => out.push('_'),
                                }
                            }
                            if components.len() > 1 {
                                out.push(')');
                            }
                        }
                    }
                    if !subjects.is_empty() && arm.guard.is_valid() {
                        out.push_str(" if ");
                        write_expression(table, arm.guard, out);
                    }
                    out.push_str(" -> ");
                    write_expression(table, arm.value, out);
                }
                out.push_str(" }");
            }
            Self::Block(block) => {
                if block.statements.is_empty() {
                    out.push_str("{ ");
                } else {
                    out.push_str("{ ...; ");
                }
                if block.tail.is_valid() {
                    write_expression(table, block.tail, out);
                }
                out.push_str(" }");
            }
            Self::SavedSubject(saved) => {
                let _ = write!(out, "<saved subject #{}>", saved.capture.arena_index());
            }
            Self::ArrayLiteral(values) => {
                out.push('[');
                for (index, &value) in table
                    .expressions
                    .expression_handles(*values)
                    .iter()
                    .enumerate()
                {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    write_expression(table, value, out);
                }
                out.push(']');
            }
            Self::Atomic(atomic) => {
                let _ = write!(out, "atomic[{:?}](", atomic.ordering);
                write_expression(table, atomic.value, out);
                out.push(')');
            }
            Self::Binary(binary) => binary.write_display_name(table, out),
            Self::Boolean(value) => out.push_str(if *value { "true" } else { "false" }),
            Self::Cast(cast_handle) => table
                .expressions
                .cast(*cast_handle)
                .write_display_name(table, out),
            Self::Call(call) => call.write_display_name(table, out),
            Self::Float(value) => out.push_str(value.as_str(table)),
            Self::UndeterminedNaN(format) => {
                out.push_str("<undetermined NaN ");
                out.push_str(format.name());
                out.push('>');
            }
            Self::Indexed(indexed) => {
                write_expression(table, indexed.collection, out);
                out.push('[');
                write_expression(table, indexed.index, out);
                out.push(']');
            }
            Self::Integer(value) => {
                let _ = write!(out, "{value}");
            }
            Self::Membership(membership_handle) => {
                let membership = table.expressions.membership(*membership_handle);
                write_expression(table, membership.value, out);
                out.push_str(" in ");
                write_joined_path(
                    table,
                    table.expressions.identifier_path_members(membership.domain),
                    "::",
                    &mut |part| out.push_str(part),
                );
            }
            Self::Member(member_handle) => {
                let member = table.expressions.member(*member_handle);
                write_expression(table, member.receiver, out);
                out.push('.');
                match member.position {
                    Some(position) => {
                        let _ = write!(out, "{position}");
                    }
                    None => out.push_str(member.member.as_str(table)),
                }
            }
            Self::Borrow(expression) => {
                out.push_str(expression.access.borrow_prefix());
                write_expression(table, expression.target, out);
            }
            Self::Name {
                members: path,
                application: path_application,
            } => write_path_parts(
                table.expressions.identifier_path_members(*path),
                path_application.as_deref(),
                table,
                "::<",
                &mut |part| out.push_str(part),
            ),
            Self::Range(range) => {
                let separator = if range.end_inclusive { "..=" } else { ".." };
                if range.start.is_valid() {
                    write_expression(table, range.start, out);
                }
                out.push_str(separator);
                if range.end.is_valid() {
                    write_expression(table, range.end, out);
                }
            }
            Self::StructLiteral(struct_literal_handle) => {
                let struct_literal = table.expressions.struct_literal(*struct_literal_handle);
                out.push_str(struct_literal.constructor_name.as_str(table));
            }
            Self::String(value) => out.push_str(&source_text::display_literal_bytes(value)),
            Self::Unary(unary) => unary.write_display_name(table, out),
            Self::ZeroValue(_) => out.push_str("zero_value::<type>()"),
            Self::TypeExpression(_) => out.push_str("<type expression>"),
            Self::RequirementBinding(_) => out.push_str("<requirement binding>"),
        }
    }
}

fn write_destructure_pattern(
    table: &crate::SyntaxTrees,
    pattern: crate::expression::TableDestructurePattern,
    out: &mut String,
) {
    use crate::expression::MatchFieldAction;
    write_expression(table, pattern.head, out);
    out.push_str(" { ");
    let fields = table.expressions.match_fields(pattern.fields);
    for (index, field) in fields.iter().enumerate() {
        if index > 0 {
            out.push_str(", ");
        }
        let member = field.member.as_str(table);
        out.push_str(member);
        match &field.action {
            MatchFieldAction::Bind(binding) if binding.as_str(table) == member => {}
            MatchFieldAction::Bind(binding) => {
                out.push_str(" as ");
                out.push_str(binding.as_str(table));
            }
            MatchFieldAction::Equal(value) => {
                out.push_str(": ");
                write_expression(table, *value, out);
            }
            MatchFieldAction::Waive => out.push_str(" as _"),
        }
    }
    if pattern.has_rest {
        if !fields.is_empty() {
            out.push_str(", ");
        }
        out.push_str("..");
    }
    let selectors = table
        .statements
        .outcome_proof_selectors(pattern.proof_selectors);
    if !selectors.is_empty() {
        out.push_str("; ");
        for (index, selector) in selectors.iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            out.push_str(selector.output_field.as_str(table));
            out.push_str(": ");
            out.push_str(selector.binding.as_str(table));
        }
    }
    out.push_str(" }");
    if pattern.guard.is_valid() {
        out.push_str(" if ");
        write_expression(table, pattern.guard, out);
    }
}

impl TableBinaryExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, out: &mut String) {
        write_expression(table, self.left, out);
        out.push(' ');
        out.push_str(self.operator.display_name());
        out.push_str(self.policy.operator_suffix());
        out.push(' ');
        write_expression(table, self.right, out);
    }
}

impl TableUnaryExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, out: &mut String) {
        out.push_str(self.operator.display_name());
        write_expression(table, self.operand, out);
    }
}

impl TableCastExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, out: &mut String) {
        write_expression(table, self.value, out);
        out.push_str(" as ");
        write_joined_path(
            table,
            table.expressions.identifier_path_members(self.target_label),
            "::",
            &mut |part| out.push_str(part),
        );
    }
}

impl TableCallExpression {
    pub fn display_name(&self, table: &crate::SyntaxTrees) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &crate::SyntaxTrees, out: &mut String) {
        if self.is_runtime_invoke {
            out.push_str("invoke ");
        }
        if self.receiver.is_valid() {
            write_expression(table, self.receiver, out);
            out.push('.');
        }
        out.push_str(self.target.as_str(table));
        if !self.lifetime_arguments.is_empty() || !self.machine_arguments.is_empty() {
            out.push_str("::<");
            let mut first = true;
            for lifetime in self.lifetime_arguments.iter() {
                if !first {
                    out.push_str(", ");
                }
                first = false;
                out.push('\'');
                out.push_str(lifetime.as_str(table));
            }
            for argument in self.machine_arguments.iter() {
                if !first {
                    out.push_str(", ");
                }
                first = false;
                argument.write_display_path(table, "<", &mut |part| out.push_str(part));
            }
            out.push('>');
        }
        out.push('(');
        for (index, &argument) in table
            .expressions
            .expression_handles(self.arguments)
            .iter()
            .enumerate()
        {
            if index > 0 {
                out.push_str(", ");
            }
            write_expression(table, argument, out);
        }
        out.push(')');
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
