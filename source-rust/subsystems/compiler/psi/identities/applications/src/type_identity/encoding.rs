use super::vocabulary::Spelled;

#[derive(Clone, Copy)]
pub enum CoordinateTag {
    Conformance,
    NamedCallable,
    SpecializedCallable,
    CapturedCallable,
    NestedMachine,
    ClosedRequirement,
    LocalTraitApplication,
    LocalTraitContract,
    Refinements,
    TraitApplication,
    Parameter,
    Path,
    Parameters,
    ResultDispatch,
    Owner,
    Name,
    Template,
    Declaration,
    Arguments,
    LocalArguments,
    RuntimeValueCarrier,
    Lifetimes,
    Mutable,
    Const,
}

impl Spelled for CoordinateTag {
    fn spelling(self) -> &'static str {
        match self {
            Self::Conformance => "conformance",
            Self::NamedCallable => "named-callable",
            Self::SpecializedCallable => "specialized-callable",
            Self::CapturedCallable => "captured-callable",
            Self::NestedMachine => "nested-machine",
            Self::ClosedRequirement => "closed-requirement",
            Self::LocalTraitApplication => "local-trait-application",
            Self::LocalTraitContract => "local-trait-contract",
            Self::Refinements => "refinements",
            Self::TraitApplication => "trait-application",
            Self::Parameter => "parameter",
            Self::Path => "path",
            Self::Parameters => "parameters",
            Self::ResultDispatch => "result-dispatch",
            Self::Owner => "owner",
            Self::Name => "name",
            Self::Template => "template",
            Self::Declaration => "declaration",
            Self::Arguments => "arguments",
            Self::LocalArguments => "local-arguments",
            Self::RuntimeValueCarrier => "runtime-value-carrier",
            Self::Lifetimes => "lifetimes",
            Self::Mutable => "mutable",
            Self::Const => "const",
        }
    }
}

/// A declaration's name and selected signature identify one overload.
/// Source producers and receiving checks must frame both the same way.
pub fn callable_declaration_path(path: &str, callable: &str) -> String {
    compound(
        CoordinateTag::Declaration,
        [atom(CoordinateTag::Path, path), callable.to_owned()],
    )
}

pub fn bare(tag: impl Spelled) -> String {
    tag.spelling().to_owned()
}

pub fn atom(tag: impl Spelled, value: &str) -> String {
    framed_atom(tag.spelling(), value)
}

pub(super) fn framed_atom(tag: &str, value: &str) -> String {
    let mut output = String::with_capacity(tag.len() + value.len() + 2);
    output.push_str(tag);
    output.push('(');
    if value
        .bytes()
        .any(|byte| matches!(byte, b'\\' | b'(' | b')' | b','))
    {
        for character in value.chars() {
            if matches!(character, '\\' | '(' | ')' | ',') {
                output.push('\\');
            }
            output.push(character);
        }
    } else {
        output.push_str(value);
    }
    output.push(')');
    output
}

pub fn byte_atom(tag: impl Spelled, value: &[u8]) -> String {
    let tag = tag.spelling();
    let mut output = String::with_capacity(tag.len() + value.len().saturating_mul(2) + 24);
    output.push_str(tag);
    output.push('(');
    output.push_str(&value.len().to_string());
    output.push(':');
    output.push_str(&wire::digest_encoder::hex(value));
    output.push(')');
    output
}

pub fn compound(tag: impl Spelled, parts: impl IntoIterator<Item = String>) -> String {
    let tag = tag.spelling();
    let parts = parts.into_iter().collect::<Vec<_>>();
    let mut output =
        String::with_capacity(tag.len() + parts.iter().map(String::len).sum::<usize>() + 2);
    output.push_str(tag);
    output.push('(');
    for (index, part) in parts.into_iter().enumerate() {
        if index > 0 {
            output.push(',');
        }
        output.push_str(&part);
    }
    output.push(')');
    output
}
