use crate::source_resolved::types::{TypeConstraint, TypeReference};

impl TypeReference {
    pub fn display_name(&self) -> String {
        let mut current = self;
        while let TypeReference::AliasUse { expansion, .. } = current {
            current = expansion;
        }
        match current {
            TypeReference::Reference(reference) => {
                format!("{}<type>", reference.access.borrow_prefix())
            }
            TypeReference::Constrained(constrained) => match constrained.constraints.count() {
                1 => "<type>[1 constraint]".to_owned(),
                count => format!("<type>[{count} constraints]"),
            },
            TypeReference::FixedArray(fixed_array) => {
                format!("[<type>; {}]", fixed_array.length)
            }
            TypeReference::Slice(_) => "[<type>]".to_owned(),
            TypeReference::Generic(generic) => match generic.arguments.count() {
                1 => format!("{}<1 argument>", generic.base_name),
                count => format!("{}<{count} arguments>", generic.base_name),
            },
            TypeReference::ConstExpression(_) => "const <expression>".to_owned(),
            TypeReference::Callable { .. } => "machine(<contract>)".to_owned(),
            TypeReference::Named { name, .. } => name.to_string(),
            TypeReference::Unit => "()".to_owned(),
            TypeReference::AliasUse { .. } => unreachable!("AliasUse peeled above"),
        }
    }
}

impl TypeConstraint {
    pub fn display_name(&self) -> String {
        match self {
            TypeConstraint::Named(name) => name.to_string(),
            TypeConstraint::Domain(domain) => {
                let _ = domain.arguments;
                format!("in {}", domain.name)
            }

            TypeConstraint::ArithmeticDomain(domain) => format!("in {}", domain.name()),
        }
    }
}
