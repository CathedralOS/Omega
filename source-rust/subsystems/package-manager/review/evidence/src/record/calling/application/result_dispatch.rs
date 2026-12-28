//! Project the dispatch coordinate of an open or closed calling requirement.
//! Only the outer reference and constraint layers participate in dispatch.

use super::PackagePolicyCallingPlan;
use application_identity::type_identity::vocabulary::{
    ConstraintForm, Label, Spelled, TypeForm, Vocabulary,
};
use std::borrow::Cow;

#[derive(Eq, Ord, PartialEq, PartialOrd)]
enum Term<'a> {
    Arithmetic(Cow<'a, str>),
    Compiler(&'a str),
    Declared(Cow<'a, str>),
}

impl Term<'_> {
    fn parts(&self) -> (&'static str, &str) {
        match self {
            Self::Arithmetic(name) => ("arithmetic", name),
            Self::Compiler(identity) => ("compiler", identity),
            Self::Declared(name) => ("declared", name),
        }
    }
}

fn compound(text: &str) -> Option<(&str, &str)> {
    text.strip_suffix(')')?.split_once('(')
}

fn constraints(result_type: Option<&str>) -> Vec<Term<'_>> {
    let mut terms = Vec::new();
    let mut current = result_type;
    while let Some((tag, body)) = current.and_then(compound) {
        let mut arguments = TopLevelArgs::new(body);
        current = arguments.next();
        match TypeForm::parse(tag) {
            Some(
                TypeForm::Reference | TypeForm::MutableReference | TypeForm::WriteOnlyReference,
            ) => continue,
            Some(TypeForm::Constrained) => {}
            _ => break,
        }
        for constraint in arguments {
            let Some((tag, body)) = compound(constraint) else {
                continue;
            };
            match ConstraintForm::parse(tag) {
                Some(ConstraintForm::ArithmeticDomain) => {
                    if let Some(name) = name_atom(body) {
                        terms.push(Term::Arithmetic(name));
                    }
                }
                Some(ConstraintForm::CompilerDomain) => terms.push(Term::Compiler(constraint)),
                Some(ConstraintForm::DeclaredDomain) => {
                    let name = name_atom(body).unwrap_or(Cow::Borrowed(body));
                    terms.push(Term::Declared(name));
                }
                None => {}
            }
        }
    }
    terms.sort_unstable();
    terms.dedup();
    terms
}

impl PackagePolicyCallingPlan {
    pub fn result_dispatch(result_type: Option<&str>) -> String {
        let mut output = String::new();
        for term in constraints(result_type) {
            let (family, name) = term.parts();
            if !output.is_empty() {
                output.push('&');
            }
            output.push_str(family);
            output.push(':');
            output.push_str(name);
        }
        output
    }
}

/// Arithmetic and compiler constraints must match exactly. Refinements and
/// aliases can expand the declared portion into several ordered terms.
pub(super) fn result_dispatch_matches_result_type(
    dispatch: &str,
    result_type: Option<&str>,
) -> bool {
    let expected = constraints(result_type);
    if expected.is_empty() {
        return dispatch.is_empty();
    }
    let mut actual = dispatch.split('&');
    for term in expected {
        if matches!(term, Term::Declared(_)) {
            let mut previous = "";
            for entry in actual {
                let Some(name) = entry.strip_prefix("declared:") else {
                    return false;
                };
                if name <= previous {
                    return false;
                }
                previous = name;
            }
            return !previous.is_empty();
        }
        let (family, name) = term.parts();
        if name.is_empty()
            || actual.next().and_then(|text| text.split_once(':')) != Some((family, name))
        {
            return false;
        }
    }
    actual.next().is_none()
}

fn name_atom(input: &str) -> Option<Cow<'_, str>> {
    let (tag, body) = compound(input)?;
    if tag != Label::Name.spelling() {
        return None;
    }
    let bytes = body.as_bytes();
    if let Some(first_special) = bytes
        .iter()
        .position(|&byte| matches!(byte, b'\\' | b'(' | b')' | b','))
    {
        if bytes[first_special] != b'\\' {
            return None;
        }
        let mut output = String::with_capacity(body.len());
        output.push_str(&body[..first_special]);
        let mut chars = body[first_special..].chars();
        while let Some(character) = chars.next() {
            if character == '\\' {
                let escaped = chars.next()?;
                if !matches!(escaped, '\\' | '(' | ')' | ',') {
                    return None;
                }
                output.push(escaped);
            } else if matches!(character, '(' | ')' | ',') {
                return None;
            } else {
                output.push(character);
            }
        }
        Some(Cow::Owned(output))
    } else {
        Some(Cow::Borrowed(body))
    }
}

struct TopLevelArgs<'a> {
    input: &'a str,
    position: usize,
}

impl<'a> TopLevelArgs<'a> {
    fn new(input: &'a str) -> Self {
        Self { input, position: 0 }
    }
}

impl<'a> Iterator for TopLevelArgs<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<Self::Item> {
        if self.position >= self.input.len() {
            return None;
        }
        let start = self.position;
        let bytes = self.input.as_bytes();
        let mut depth = 0usize;
        let mut index = start;
        while index < bytes.len() {
            match bytes[index] {
                b'\\' => {
                    index += 1;
                    if index < bytes.len() {
                        // Advance past one full UTF-8 character after '\'.
                        let ch_len = self.input[index..].chars().next().map_or(1, char::len_utf8);
                        index += ch_len;
                    }
                    continue;
                }
                b'(' => depth += 1,
                b')' => depth = depth.saturating_sub(1),
                b',' if depth == 0 => {
                    self.position = index + 1;
                    return Some(&self.input[start..index]);
                }
                _ => {}
            }
            index += 1;
        }
        self.position = self.input.len();
        Some(&self.input[start..])
    }
}
