use std::fmt::Write as _;

use crate::source_state::expression::ExpressionTable;
use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode, TypeReferenceTable};

impl TypeReferenceNode {
    pub fn display_name(&self, table: &TypeReferenceTable) -> String {
        let mut out = String::new();
        self.write_display_name(table, &mut out);
        out
    }

    pub fn write_display_name(&self, table: &TypeReferenceTable, out: &mut String) {
        match self {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime: _,
            } => {
                out.push_str(access.borrow_prefix());
                table
                    .type_reference(*referee)
                    .write_display_name(table, out);
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                table
                    .type_reference(*base_type)
                    .write_display_name(table, out);
                match constraints.count() {
                    1 => out.push_str("[1 constraint]"),
                    count => {
                        let _ = write!(out, "[{count} constraints]");
                    }
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                out.push('[');
                table
                    .type_reference(*element_type)
                    .write_display_name(table, out);
                let _ = write!(out, "; {length}]");
            }
            TypeReferenceNode::Slice { element_type } => {
                out.push('[');
                table
                    .type_reference(*element_type)
                    .write_display_name(table, out);
                out.push(']');
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                out.push_str(base_name.as_str());
                out.push('<');
                for (index, argument) in table.type_reference_handles(*arguments).iter().enumerate()
                {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    table
                        .type_reference(*argument)
                        .write_display_name(table, out);
                }
                out.push('>');
            }
            TypeReferenceNode::ConstExpression(_) => out.push_str("const <expression>"),
            TypeReferenceNode::Callable { .. } => out.push_str("machine <contract>"),
            TypeReferenceNode::Named { name, .. } => out.push_str(name.as_str()),
            TypeReferenceNode::Unit => out.push_str("()"),
        }
    }

    pub fn display_name_with_constraints(
        &self,
        table: &TypeReferenceTable,
        expressions: &ExpressionTable,
    ) -> String {
        let mut out = String::new();
        self.write_display_name_with_constraints(table, expressions, &mut out);
        out
    }

    pub fn write_display_name_with_constraints(
        &self,
        table: &TypeReferenceTable,
        expressions: &ExpressionTable,
        out: &mut String,
    ) {
        match self {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime: _,
            } => {
                out.push_str(access.borrow_prefix());
                table
                    .type_reference(*referee)
                    .write_display_name_with_constraints(table, expressions, out);
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                table
                    .type_reference(*base_type)
                    .write_display_name_with_constraints(table, expressions, out);
                out.push('[');
                for (index, constraint) in table.constraints(*constraints).iter().enumerate() {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    constraint.write_display_name(out);
                }
                out.push(']');
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                out.push('[');
                table
                    .type_reference(*element_type)
                    .write_display_name_with_constraints(table, expressions, out);
                let _ = write!(out, "; {length}]");
            }
            TypeReferenceNode::Slice { element_type } => {
                out.push('[');
                table
                    .type_reference(*element_type)
                    .write_display_name_with_constraints(table, expressions, out);
                out.push(']');
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                out.push_str(base_name.as_str());
                out.push('<');
                for (index, argument) in table.type_reference_handles(*arguments).iter().enumerate()
                {
                    if index > 0 {
                        out.push_str(", ");
                    }
                    table
                        .type_reference(*argument)
                        .write_display_name_with_constraints(table, expressions, out);
                }
                out.push('>');
            }
            TypeReferenceNode::ConstExpression(expression) => {
                out.push_str("const ");
                expressions
                    .expression(*expression)
                    .write_display_name(expressions, out);
            }
            TypeReferenceNode::Callable { .. } => out.push_str("machine <contract>"),
            TypeReferenceNode::Named { name, .. } => out.push_str(name.as_str()),
            TypeReferenceNode::Unit => out.push_str("()"),
        }
    }
}

impl TypeConstraintNode {
    pub fn display_name(&self) -> String {
        let mut out = String::new();
        self.write_display_name(&mut out);
        out
    }

    pub fn write_display_name(&self, out: &mut String) {
        match self {
            TypeConstraintNode::Named(name) => out.push_str(name.as_str()),
            TypeConstraintNode::Domain(name) => {
                let _ = write!(out, "in {name}");
            }
            TypeConstraintNode::ArithmeticDomain(domain) => {
                out.push_str("in ");
                out.push_str(domain.name());
            }
        }
    }
}
