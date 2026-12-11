use crate::source_state::TypedTrees;
use crate::source_state::expression::ExpressionNode;
use crate::source_state::type_identity::substitution;
use crate::source_state::type_system::type_identity::identity_context::{
    TypeIdentityContext, TypeIdentityQualification, normalize_type_reference,
};
use crate::source_state::types::{
    DomainConstraint, DomainConstraintSubject, FixedArrayLength, TypeConstraintNode,
    TypeReferenceHandle, TypeReferenceNode,
};
use application_identity::type_identity::vocabulary::{
    ArrayLengthForm, ConstraintForm, DomainFamily, Label, Spelled,
};
use arena::HandleSpan;

pub(crate) fn normalize_constrained_base(
    program: &TypedTrees,
    mut type_reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> (String, Vec<NormalizedConstraint>) {
    let mut layers = Vec::new();
    let mut total_constraints = 0usize;
    while let TypeReferenceNode::Constrained {
        base_type,
        constraints,
    } = program.type_reference_table.type_reference(type_reference)
    {
        layers.push(*constraints);
        total_constraints += constraints.len();
        type_reference = *base_type;
    }
    let base = normalize_type_reference(program, type_reference, context);
    if layers.is_empty() {
        return (base, Vec::new());
    }
    let mut all_constraints = Vec::with_capacity(total_constraints);
    for constraints in layers.into_iter().rev() {
        extend_normalized_constraints(program, constraints, context, &mut all_constraints);
    }
    (base, all_constraints)
}

pub(crate) fn normalized_constraints(
    program: &TypedTrees,
    constraints: HandleSpan<TypeConstraintNode>,
    context: &TypeIdentityContext<'_>,
) -> Vec<NormalizedConstraint> {
    let mut out = Vec::with_capacity(constraints.len());
    extend_normalized_constraints(program, constraints, context, &mut out);
    out
}

fn extend_normalized_constraints(
    program: &TypedTrees,
    constraints: HandleSpan<TypeConstraintNode>,
    context: &TypeIdentityContext<'_>,
    out: &mut Vec<NormalizedConstraint>,
) {
    for constraint in program.type_reference_table.constraints(constraints) {
        let normalized = match constraint {
            TypeConstraintNode::Named(name) => {
                NormalizedConstraint::Named(name.as_str().to_owned())
            }
            TypeConstraintNode::ArithmeticDomain(domain) => {
                NormalizedConstraint::Arithmetic(domain.name().to_owned())
            }
            TypeConstraintNode::Domain(domain) => match domain.subject {
                DomainConstraintSubject::Declared => NormalizedConstraint::DeclaredDomain(
                    normalized_declared_domain_identity(program, domain, context),
                ),
                DomainConstraintSubject::Value(_) | DomainConstraintSubject::OmegaLayout { .. } => {
                    NormalizedConstraint::CompilerDomain(normalized_compiler_domain_identity(
                        program, domain, context,
                    ))
                }
            },
        };
        out.push(normalized);
    }
}

pub(crate) fn normalized_declared_domain_identity(
    program: &TypedTrees,
    domain: &DomainConstraint,
    context: &TypeIdentityContext<'_>,
) -> String {
    let ordinary_name = declared_domain_identity(program, domain, context);
    if let Some(arguments) =
        program.domain_arguments_for_instance(domain.symbol, domain.semantic_id)
        && !arguments.is_empty()
    {
        let Some(definition) = program.domain_definition(domain.symbol) else {
            return substitution::rejected(context);
        };
        let parameters = program.domain_type_parameters(definition);
        if parameters.len() != arguments.len() {
            return substitution::rejected(context);
        }
        let indices = parameters
            .iter()
            .zip(arguments)
            .map(|(parameter, argument)| {
                super::normalized_domain_index(program, parameter, *argument, context)
            });
        return compound(
            ConstraintForm::DeclaredDomain,
            std::iter::once(atom(
                Label::Name,
                &context.name(program, domain.symbol, &ordinary_name),
            ))
            .chain(indices),
        );
    }
    if context.qualification == TypeIdentityQualification::Ordinary && domain.arguments.is_empty() {
        return ordinary_name;
    }
    compound(
        ConstraintForm::DeclaredDomain,
        std::iter::once(atom(
            Label::Name,
            &context.name(program, domain.symbol, &ordinary_name),
        ))
        .chain(
            domain
                .arguments
                .iter()
                .map(|argument| normalize_type_reference(program, *argument, context)),
        ),
    )
}

pub(crate) fn normalized_compiler_domain_identity(
    program: &TypedTrees,
    domain: &DomainConstraint,
    context: &TypeIdentityContext<'_>,
) -> String {
    match domain.subject {
        DomainConstraintSubject::Declared => {
            normalized_declared_domain_identity(program, domain, context)
        }
        DomainConstraintSubject::Value(value_domain) => compound(
            ConstraintForm::CompilerDomain,
            [
                atom(Label::Family, DomainFamily::Value.spelling()),
                atom(
                    Label::Domain,
                    match value_domain {
                        crate::source_state::types::ValueDomain::Finite => "finite",
                    },
                ),
            ],
        ),
        DomainConstraintSubject::OmegaLayout { grammar } => compound(
            ConstraintForm::CompilerDomain,
            [
                atom(Label::Family, DomainFamily::OmegaLayout.spelling()),
                atom(
                    Label::Grammar,
                    match grammar {
                        crate::source_state::types::OmegaLayoutGrammar::Derived => "derived",
                    },
                ),
            ]
            .into_iter()
            .chain(domain.arguments.iter().map(|argument| {
                compound(
                    Label::Schema,
                    [normalize_type_reference(program, *argument, context)],
                )
            })),
        ),
    }
}

fn declared_domain_identity(
    program: &TypedTrees,
    domain: &DomainConstraint,
    context: &TypeIdentityContext<'_>,
) -> String {
    if domain.semantic_id.is_valid()
        && let Some(name) = program.semantic_domains.name(domain.semantic_id)
    {
        return name.to_owned();
    }
    // A selected declaration keeps its identity even when application
    // metadata is not yet formed. Its authored alias is diagnostic only.
    if program.symbols.symbols().nodes().is_valid(domain.symbol) {
        return context.name(program, domain.symbol, domain.name.as_str());
    }
    domain.name.as_str().to_owned()
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum NormalizedConstraint {
    Arithmetic(String),
    CompilerDomain(String),
    DeclaredDomain(String),
    Named(String),
}

impl NormalizedConstraint {
    pub(crate) fn encode(self) -> String {
        match self {
            Self::Arithmetic(name) => {
                compound(ConstraintForm::ArithmeticDomain, [atom(Label::Name, &name)])
            }
            Self::CompilerDomain(identity) => identity,
            Self::DeclaredDomain(name) => {
                compound(ConstraintForm::DeclaredDomain, [atom(Label::Name, &name)])
            }
            Self::Named(name) => {
                compound(ConstraintForm::NamedConstraint, [atom(Label::Name, &name)])
            }
        }
    }
}

pub(crate) fn normalize_array_length(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    length: &FixedArrayLength,
    context: &TypeIdentityContext<'_>,
) -> String {
    if context.formation_source
        && let FixedArrayLength::Literal(length) = length
    {
        let extent = program
            .type_reference_table
            .array_extent_argument(reference);
        if extent.is_valid() {
            let TypeReferenceNode::ConstExpression(expression) =
                program.type_reference_table.type_reference(extent)
            else {
                return substitution::rejected(context);
            };
            if !matches!(program.expression_table.expression(*expression), ExpressionNode::Integer(value) if value.value_u64().and_then(|n|usize::try_from(n).ok()) == Some(*length))
            {
                return substitution::rejected(context);
            }
            return substitution::array_length_expression(program, *expression, context);
        }
    }
    match length {
        FixedArrayLength::Expression(value) => {
            let TypeReferenceNode::ConstExpression(expression) =
                program.type_reference_table.type_reference(*value)
            else {
                return atom(
                    ArrayLengthForm::InvalidExpression,
                    "missing constant recipe",
                );
            };
            substitution::array_length_expression(program, *expression, context)
        }
        FixedArrayLength::Literal(value) => atom(ArrayLengthForm::Literal, &value.to_string()),
        FixedArrayLength::ConstParameter { symbol, name } => {
            substitution::array_length(program, *symbol, name.as_str(), context).unwrap_or_else(
                || substitution::unbound_array_length(program, *symbol, name.as_str(), context),
            )
        }
        FixedArrayLength::ConstCall { machine, name, .. } => atom(
            ArrayLengthForm::ConstCall,
            &context.name(program, *machine, name.as_str()),
        ),
    }
}

pub(crate) use application_identity::type_identity::encoding::atom;
pub(crate) use application_identity::type_identity::encoding::bare;
pub(crate) use application_identity::type_identity::encoding::byte_atom;
pub(crate) use application_identity::type_identity::encoding::compound;

#[cfg(test)]
pub(crate) mod byte_atom_tests {
    use super::byte_atom;
    use application_identity::type_identity::vocabulary::OwnerForm;
    use application_identity::type_identity::vocabulary::Spelled;

    fn original_byte_atom(tag: &str, value: &[u8]) -> String {
        let mut output = String::with_capacity(tag.len() + value.len().saturating_mul(2) + 24);
        output.push_str(tag);
        output.push('(');
        output.push_str(&value.len().to_string());
        output.push(':');
        for byte in value {
            output.push_str(&format!("{byte:02x}"));
        }
        output.push(')');
        output
    }

    #[test]
    fn byte_atoms_match_original_identity_encoding() {
        for tag in [OwnerForm::Package, OwnerForm::ToolchainSource] {
            for length in [0, 1, 2, 15, 16, 31, 32, 33, 63, 64, 255, 256, 4097] {
                let bytes = (0..length)
                    .map(|position| (position as u8).wrapping_mul(73))
                    .collect::<Vec<_>>();
                assert_eq!(
                    byte_atom(tag, &bytes),
                    original_byte_atom(tag.spelling(), &bytes)
                );
            }
            for byte in 0..=u8::MAX {
                assert_eq!(
                    byte_atom(tag, &[byte]),
                    original_byte_atom(tag.spelling(), &[byte])
                );
            }
        }
        assert_eq!(
            byte_atom(OwnerForm::Package, &[0, 15, 16, 255]),
            "package-owner(4:000f10ff)"
        );
    }
}
