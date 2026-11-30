use crate::source_state::expression::{
    BinaryOperator, ExpressionHandle, ExpressionNode, ExpressionTable, StaticMachineArgument,
    TableBinaryExpression, TableCallExpression, TableCastExpression, TableUnaryExpression,
    UnaryOperator,
};
use crate::source_state::name::Identifier;

struct ExpressionDisplay<'table> {
    table: &'table ExpressionTable,
    displayed_expression: &'table dyn Fn(ExpressionHandle) -> ExpressionHandle,
}

impl std::ops::Deref for ExpressionDisplay<'_> {
    type Target = ExpressionTable;

    fn deref(&self) -> &Self::Target {
        self.table
    }
}

impl ExpressionDisplay<'_> {
    fn write_display_name(&self, expression: ExpressionHandle, rendered: &mut String) {
        self.table
            .expression((self.displayed_expression)(expression))
            .write_display_name_with(self, rendered);
    }
}

macro_rules! display_name_via_writer {
    () => {
        pub fn display_name(&self, table: &ExpressionTable) -> String {
            let mut rendered = String::new();
            self.write_display_name_with(
                &ExpressionDisplay {
                    table,
                    displayed_expression: &|expression| expression,
                },
                &mut rendered,
            );
            rendered
        }
    };
}

impl ExpressionNode {
    display_name_via_writer!();

    pub fn write_display_name(&self, table: &ExpressionTable, out: &mut String) {
        self.write_display_name_with(
            &ExpressionDisplay {
                table,
                displayed_expression: &|expression| expression,
            },
            out,
        );
    }

    fn write_display_name_with(&self, table: &ExpressionDisplay<'_>, out: &mut String) {
        use std::fmt::Write as _;
        match self {
            Self::Block(block) => {
                out.push_str(if block.statements.is_empty() {
                    "{ "
                } else {
                    "{ ...; "
                });
                if block.tail.is_valid() {
                    table.write_display_name(block.tail, out);
                    out.push(' ');
                }
                out.push('}');
            }
            Self::Match(dispatch) => {
                out.push_str(&display_match(table.table, *dispatch, " -> ", |value| {
                    let mut rendered = String::new();
                    table.write_display_name(value, &mut rendered);
                    rendered
                }));
            }
            Self::SavedSubject(saved) => {
                let _ = write!(
                    out,
                    "<saved subject #{}:{}>",
                    saved.capture.arena_index(),
                    saved.capture.generation()
                );
            }
            Self::ArrayLiteral(values) => {
                out.push('[');
                for (index, value) in table.expression_handles(*values).iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    table.write_display_name(*value, out);
                }
                out.push(']');
            }
            Self::Atomic(atomic) => {
                let _ = write!(out, "atomic[{:?}](", atomic.ordering);
                for (index, input) in atomic.inputs().enumerate() {
                    if index != 0 {
                        out.push_str(", ");
                    }
                    table.write_display_name(input, out);
                }
                out.push(')');
            }
            Self::Binary(binary) => binary.write_display_name_with(table, out),
            Self::Boolean(value) => {
                let _ = write!(out, "{value}");
            }
            Self::Cast(cast) => cast.write_display_name_with(table, out),
            Self::Call(call) => call.write_display_name_with(table, out),
            Self::Float(value) => {
                let _ = write!(out, "{value}");
            }
            Self::UndeterminedNaN(format) => {
                let _ = write!(out, "<undetermined NaN {}>", format.name());
            }
            Self::Indexed(indexed) => {
                table.write_display_name(indexed.collection, out);
                out.push('[');
                table.write_display_name(indexed.index, out);
                out.push(']');
            }
            Self::Integer(value) => {
                let _ = write!(out, "{value}");
            }
            Self::Member(member) => {
                table.write_display_name(member.receiver, out);
                let _ = write!(
                    out,
                    "{}{}",
                    language_core::PLACE_MEMBER_SEPARATOR,
                    member.member
                );
            }
            Self::Borrow(expression) => {
                out.push_str(expression.access.borrow_prefix());
                table.write_display_name(expression.target, out);
            }
            Self::Name(path) => {
                if let Some(argument) = table.static_member(path.static_application) {
                    out.push_str(&argument.display_name_in(table));
                } else if path.static_application.is_valid() {
                    out.push_str("<missing applied declaration>");
                } else {
                    write_display_name_path(table.name_path_members(path.members), "::", out)
                }
            }
            Self::MachineValue(value) => write_display_name_path(&value.selected.path, "::", out),
            Self::Range(range) => {
                if range.start.is_valid() {
                    table.write_display_name(range.start, out);
                }
                out.push_str("..");
                if range.end.is_valid() {
                    table.write_display_name(range.end, out);
                }
            }
            Self::StructLiteral(struct_literal) => {
                let _ = write!(out, "{}", struct_literal.type_name);
            }
            Self::String(value) => out.push_str(&source_text::display_literal_bytes(value)),
            Self::Unary(unary) => unary.write_display_name_with(table, out),
            Self::TypeExpression(_) => out.push_str("type"),
            Self::ZeroValue(_) => out.push_str("zero_value::<type>()"),
        }
    }
}

pub fn display_match(
    table: &ExpressionTable,
    dispatch: crate::source_state::expression::TableMatchExpression,
    arrow: &str,
    render: impl Fn(ExpressionHandle) -> String,
) -> String {
    fn joined(parts: Vec<String>) -> String {
        match parts.as_slice() {
            [] => String::new(),
            [one] => one.clone(),
            _ => format!("({})", parts.join(", ")),
        }
    }
    let subjects = joined(table.match_subject_values(dispatch).map(&render).collect());
    let rows = table
        .match_arms(dispatch.arms)
        .iter()
        .map(|arm| {
            let mut head = joined(
                table
                    .match_patterns(arm.patterns)
                    .iter()
                    .map(|&part| display_match_pattern(table, part, &render))
                    .collect(),
            );
            if head.is_empty() && (!subjects.is_empty() || !arm.guard.is_valid()) {
                head.push('_');
            }
            if arm.guard.is_valid() {
                if !head.is_empty() {
                    head.push_str(" if ");
                }
                head.push_str(&render(arm.guard));
            }
            format!("{head}{arrow}{}", render(arm.value))
        })
        .collect::<Vec<_>>()
        .join(", ");
    if subjects.is_empty() {
        format!("match {{ {rows} }}")
    } else {
        format!("match {subjects} {{ {rows} }}")
    }
}

pub fn display_match_pattern(
    table: &ExpressionTable,
    pattern: crate::source_state::expression::MatchPattern,
    render: impl Fn(ExpressionHandle) -> String,
) -> String {
    use crate::source_state::expression::{MatchFieldAction, MatchPattern};
    let pattern = match pattern {
        MatchPattern::Value(value) => return render(value),
        MatchPattern::Wildcard => return "_".to_owned(),
        MatchPattern::Destructure(pattern) => pattern,
    };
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
                MatchFieldAction::Equal(value) => format!("{member}: {}", render(*value)),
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
        format!(" if {}", render(pattern.guard))
    } else {
        String::new()
    };
    format!(
        "{} {{ {}{proofs} }}{guard}",
        render(pattern.head),
        fields.join(", ")
    )
}

pub fn display_name_path(path: &[Identifier], separator: &str) -> String {
    let byte_count = path.iter().map(|name| name.as_str().len()).sum::<usize>()
        + separator.len().saturating_mul(path.len().saturating_sub(1));
    let mut display_name = String::with_capacity(byte_count);
    write_display_name_path(path, separator, &mut display_name);
    display_name
}

pub fn display_call_label(
    table: &ExpressionTable,
    call: &TableCallExpression,
    render: impl Fn(ExpressionHandle) -> String,
) -> String {
    let arguments = table
        .expression_handles(call.arguments)
        .iter()
        .map(|argument| render(*argument))
        .collect::<Vec<_>>()
        .join(", ");
    if let Some(binding) = call.runtime_call {
        return format!("{}({arguments})", render(binding.callee));
    }
    if call.receiver.is_valid() {
        format!("{}.{}({arguments})", render(call.receiver), call.target)
    } else {
        format!("{}({arguments})", call.target)
    }
}

fn write_display_name_path(path: &[Identifier], separator: &str, out: &mut String) {
    for (index, name) in path.iter().enumerate() {
        if index > 0 {
            out.push_str(separator);
        }

        out.push_str(name.as_str());
    }
}

impl TableBinaryExpression {
    display_name_via_writer!();

    fn write_display_name_with(&self, table: &ExpressionDisplay<'_>, out: &mut String) {
        table.write_display_name(self.left, out);
        out.push(' ');
        out.push_str(self.operator.display_name());
        out.push(' ');
        table.write_display_name(self.right, out);
    }
}

impl TableUnaryExpression {
    display_name_via_writer!();

    fn write_display_name_with(&self, table: &ExpressionDisplay<'_>, out: &mut String) {
        out.push_str(self.operator.display_name());
        table.write_display_name(self.operand, out);
    }
}

impl TableCastExpression {
    display_name_via_writer!();

    fn write_display_name_with(&self, table: &ExpressionDisplay<'_>, out: &mut String) {
        table.write_display_name(self.value, out);
        out.push_str(" as ");
        write_display_name_path(table.name_path_members(self.target_label), "::", out);
    }
}

impl TableCallExpression {
    display_name_via_writer!();

    fn write_display_name_with(&self, table: &ExpressionDisplay<'_>, out: &mut String) {
        use std::fmt::Write as _;
        if let Some(binding) = self.runtime_call {
            out.push('(');
            table.write_display_name(binding.callee, out);
            out.push(')');
        } else if self.receiver.is_valid() {
            table.write_display_name(self.receiver, out);
            out.push('.');
        }
        if self.runtime_call.is_none() {
            let _ = write!(out, "{}", self.target);
        }
        let private_slot = self
            .private_layout_operation
            .as_ref()
            .map(|operation| &operation.selected_slot);
        let installed_operands = self
            .installed_interrupt_operation
            .as_ref()
            .map(|request| [&request.registrar, &request.timer_slot]);
        if !self.machine_arguments.is_empty()
            || private_slot.is_some()
            || installed_operands.is_some()
        {
            out.push_str("::<");
            for (index, argument) in installed_operands
                .into_iter()
                .flatten()
                .chain(self.machine_arguments.iter())
                .chain(private_slot)
                .enumerate()
            {
                if index > 0 {
                    out.push_str(", ");
                }
                out.push_str(&argument.display_name());
            }
            out.push('>');
        }
        out.push('(');
        for (index, argument) in table.expression_handles(self.arguments).iter().enumerate() {
            if index > 0 {
                out.push_str(", ");
            }
            table.write_display_name(*argument, out);
        }
        out.push(')');
    }
}

impl StaticMachineArgument {
    pub fn display_name(&self) -> String {
        self.display_name_with_owner(None)
    }

    pub fn display_name_in(&self, table: &ExpressionTable) -> String {
        self.display_name_with_owner(Some(table))
    }

    fn display_name_with_owner(&self, table: Option<&ExpressionTable>) -> String {
        // An authored type operand has no name path. A named operand may
        // also carry a type reference that records the scope it was
        // written in; it is still shown by its name.
        if self.type_reference.is_valid() && self.path.is_empty() {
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
            Self::CaseMembership => "in",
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
