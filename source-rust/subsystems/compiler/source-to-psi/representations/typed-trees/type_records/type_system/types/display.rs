use diagnostics::comma_join_display;

use crate::source_state::expression::ExpressionTable;
use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode, TypeReferenceTable};

impl TypeReferenceNode {
    pub fn display_name(&self, table: &TypeReferenceTable) -> String {
        match self {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime: _,
            } => {
                format!("{}{}", access.borrow_prefix(), table.display_name(*referee))
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                format!(
                    "{}[{}]",
                    table.display_name(*base_type),
                    match constraints.count() {
                        1 => "1 constraint".to_owned(),
                        count => format!("{count} constraints"),
                    }
                )
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                format!("[{}; {}]", table.display_name(*element_type), length)
            }
            TypeReferenceNode::Slice { element_type } => {
                format!("[{}]", table.display_name(*element_type))
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                format!(
                    "{base_name}<{}>",
                    comma_join_display(table.type_reference_handles(*arguments), |argument| {
                        table.display_name(*argument)
                    })
                )
            }
            TypeReferenceNode::ConstExpression(_) => "const <expression>".to_owned(),
            TypeReferenceNode::Callable { .. } => "machine <contract>".to_owned(),
            TypeReferenceNode::Named { name, .. } => name.to_string(),
            TypeReferenceNode::Unit => "()".to_owned(),
        }
    }

    pub fn display_name_with_constraints(
        &self,
        table: &TypeReferenceTable,
        expressions: &ExpressionTable,
    ) -> String {
        match self {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime: _,
            } => {
                format!(
                    "{}{}",
                    access.borrow_prefix(),
                    table.display_name_with_constraints(*referee, expressions)
                )
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                format!(
                    "{}[{}]",
                    table.display_name_with_constraints(*base_type, expressions),
                    comma_join_display(table.constraints(*constraints), |constraint| {
                        constraint.display_name()
                    })
                )
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                format!(
                    "[{}; {}]",
                    table.display_name_with_constraints(*element_type, expressions),
                    length
                )
            }
            TypeReferenceNode::Slice { element_type } => {
                format!(
                    "[{}]",
                    table.display_name_with_constraints(*element_type, expressions)
                )
            }
            TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } => {
                format!(
                    "{base_name}<{}>",
                    comma_join_display(table.type_reference_handles(*arguments), |argument| {
                        table.display_name_with_constraints(*argument, expressions)
                    })
                )
            }
            TypeReferenceNode::ConstExpression(expression) => {
                format!("const {}", expressions.display_name(*expression))
            }
            TypeReferenceNode::Callable { .. } => "machine <contract>".to_owned(),
            TypeReferenceNode::Named { name, .. } => name.to_string(),
            TypeReferenceNode::Unit => "()".to_owned(),
        }
    }
}

impl TypeConstraintNode {
    pub fn display_name(&self) -> String {
        match self {
            TypeConstraintNode::Named(name) => name.to_string(),
            TypeConstraintNode::Domain(name) => format!("in {name}"),

            TypeConstraintNode::ArithmeticDomain(domain) => format!("in {}", domain.name()),
        }
    }
}
