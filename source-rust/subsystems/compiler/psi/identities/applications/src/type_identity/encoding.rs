// Encodes canonical `tag(arg,...)` identity strings, escaped atoms, length-prefixed hex byte atoms, and coordinate tags.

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
    let declaration_tag = CoordinateTag::Declaration.spelling();
    let path_tag = CoordinateTag::Path.spelling();
    let path_escaped_len = escaped_len(path);
    let mut output = String::with_capacity(
        declaration_tag.len() + path_tag.len() + path_escaped_len + callable.len() + 5,
    );
    output.push_str(declaration_tag);
    output.push('(');
    push_framed_atom_with_len(&mut output, path_tag, path, path_escaped_len);
    output.push(',');
    output.push_str(callable);
    output.push(')');
    output
}

pub fn bare(tag: impl Spelled) -> String {
    tag.spelling().to_owned()
}

pub fn atom(tag: impl Spelled, value: &str) -> String {
    framed_atom(tag.spelling(), value)
}

#[inline]
pub(crate) fn escaped_len(value: &str) -> usize {
    let extra = value
        .as_bytes()
        .iter()
        .filter(|&&byte| matches!(byte, b'\\' | b'(' | b')' | b','))
        .count();
    value.len() + extra
}

#[inline]
pub(crate) fn push_framed_atom_with_len(
    output: &mut String,
    tag: &str,
    value: &str,
    value_escaped_len: usize,
) {
    output.reserve(tag.len() + value_escaped_len + 2);
    output.push_str(tag);
    output.push('(');
    if value_escaped_len == value.len() {
        output.push_str(value);
    } else {
        let bytes = value.as_bytes();
        let mut start = 0;
        for (index, &byte) in bytes.iter().enumerate() {
            if matches!(byte, b'\\' | b'(' | b')' | b',') {
                if start < index {
                    output.push_str(&value[start..index]);
                }
                output.push('\\');
                output.push(byte as char);
                start = index + 1;
            }
        }
        if start < bytes.len() {
            output.push_str(&value[start..]);
        }
    }
    output.push(')');
}

pub(super) fn framed_atom(tag: &str, value: &str) -> String {
    let value_escaped_len = escaped_len(value);
    let mut output = String::with_capacity(tag.len() + value_escaped_len + 2);
    push_framed_atom_with_len(&mut output, tag, value, value_escaped_len);
    output
}

// Encodes raw bytes as `tag(<byte_len>:<lowercase_hex>)` so `framing::Reader::hexadecimal_value`
// can validate exact length without ambiguity.
pub fn byte_atom(tag: impl Spelled, value: &[u8]) -> String {
    use std::fmt::Write as _;
    const HEX: &[u8; 16] = b"0123456789abcdef";

    let tag = tag.spelling();
    let mut output = String::with_capacity(tag.len() + value.len().saturating_mul(2) + 24);
    output.push_str(tag);
    output.push('(');
    let _ = write!(output, "{}:", value.len());
    for &byte in value {
        output.push(HEX[(byte >> 4) as usize] as char);
        output.push(HEX[(byte & 0x0f) as usize] as char);
    }
    output.push(')');
    output
}

// Unrolls 0-, 1-, 2-, and 3-part compounds so common small arities size the
// output buffer directly without collecting into an intermediate `Vec`.
pub fn compound(tag: impl Spelled, parts: impl IntoIterator<Item = String>) -> String {
    let tag = tag.spelling();
    let mut iter = parts.into_iter();
    let Some(first) = iter.next() else {
        let mut output = String::with_capacity(tag.len() + 2);
        output.push_str(tag);
        output.push_str("()");
        return output;
    };
    let Some(second) = iter.next() else {
        let mut output = String::with_capacity(tag.len() + first.len() + 2);
        output.push_str(tag);
        output.push('(');
        output.push_str(&first);
        output.push(')');
        return output;
    };
    let Some(third) = iter.next() else {
        let mut output = String::with_capacity(tag.len() + first.len() + second.len() + 3);
        output.push_str(tag);
        output.push('(');
        output.push_str(&first);
        output.push(',');
        output.push_str(&second);
        output.push(')');
        return output;
    };
    let rest: Vec<String> = iter.collect();
    let capacity = tag.len()
        + first.len()
        + second.len()
        + third.len()
        + rest.iter().map(String::len).sum::<usize>()
        + 4
        + rest.len();
    let mut output = String::with_capacity(capacity);
    output.push_str(tag);
    output.push('(');
    output.push_str(&first);
    output.push(',');
    output.push_str(&second);
    output.push(',');
    output.push_str(&third);
    for part in rest {
        output.push(',');
        output.push_str(&part);
    }
    output.push(')');
    output
}
