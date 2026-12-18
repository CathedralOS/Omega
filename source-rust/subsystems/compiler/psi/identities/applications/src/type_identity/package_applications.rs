//! Whole type arguments of a nominal carrier. Names and arguments use the
//! canonical identity grammar, including escaped declaration paths.

use super::framing::Reader;
use super::vocabulary::{Label, TypeForm};
use super::{DeclarationIdentitySyntax, grammar, index};

struct Application<'a> {
    declaration: &'a str,    // Framed `name(...)` slice of the nominal declaration.
    arguments: Vec<&'a str>, // Top-level static argument slices in declaration order.
}

fn application(text: &str) -> Option<Application<'_>> {
    let mut reader = Reader::new(text);
    let mut syntax = DeclarationIdentitySyntax::default();
    reader.expect_tag(TypeForm::Generic).ok()?;
    reader.expect(b'(').ok()?;
    let start = reader.position();
    grammar::name_atom(&mut reader, Label::Name, &mut syntax).ok()?;
    let declaration = &text[start..reader.position()];
    let mut arguments = Vec::new();
    while reader.next(b',') {
        reader.expect(b',').ok()?;
        let start = reader.position();
        index::static_argument(&mut reader, &mut syntax).ok()?;
        arguments.push(&text[start..reader.position()]);
    }
    reader.expect(b')').ok()?;
    reader.finish().ok()?;
    Some(Application {
        declaration,
        arguments,
    })
}

/// The same nominal declaration applied to the same ordered arguments after
/// substituting the package witnesses. Other type forms require their own
/// storage rule. This query does not authenticate the declaration or its fields.
/// The caller supplies complete canonical identities from the checked type rows.
pub fn substituted(public: &str, actual: &str, witnesses: &[(&str, &str)]) -> bool {
    // Reject duplicate witness keys upfront so substitution cannot depend on slice order.
    if witnesses
        .iter()
        .enumerate()
        .any(|(index, &(from, _))| witnesses[..index].iter().any(|&(prior, _)| prior == from))
    {
        return false;
    }
    fn walk(public: &str, actual: &str, witnesses: &[(&str, &str)]) -> bool {
        let (Some(public), Some(actual)) = (application(public), application(actual)) else {
            return false;
        };
        if public.declaration != actual.declaration
            || public.arguments.len() != actual.arguments.len()
        {
            return false;
        }
        for (from, to) in public.arguments.into_iter().zip(actual.arguments) {
            if let Some(&(_, expected_to)) = witnesses.iter().find(|&&(w_from, _)| w_from == from) {
                if to != expected_to {
                    return false;
                }
            } else if Reader::new(from).peek::<TypeForm>() == Some(TypeForm::Generic) {
                if !walk(from, to, witnesses) {
                    return false;
                }
            } else if from != to {
                return false;
            }
        }
        true
    }
    walk(public, actual, witnesses)
}

/// Read the concrete arguments corresponding to the named witnesses. Each
/// occurrence is returned so that the caller checks repeated arguments agree.
pub fn supplied<'p, 'a>(
    public: &'p str,
    actual: &'a str,
    witnesses: &[&str],
) -> Option<Vec<(&'p str, &'a str)>> {
    if witnesses
        .iter()
        .enumerate()
        .any(|(index, witness)| witnesses[..index].contains(witness))
    {
        return None;
    }
    fn walk<'p, 'a>(
        public: &'p str,
        actual: &'a str,
        witnesses: &[&str],
        found: &mut Vec<(&'p str, &'a str)>,
    ) -> Option<()> {
        let (public, actual) = (application(public)?, application(actual)?);
        if public.declaration != actual.declaration
            || public.arguments.len() != actual.arguments.len()
        {
            return None;
        }
        for (from, to) in public.arguments.into_iter().zip(actual.arguments) {
            if witnesses.contains(&from) {
                found.push((from, to));
            } else if Reader::new(from).peek::<TypeForm>() == Some(TypeForm::Generic) {
                walk(from, to, witnesses, found)?;
            } else if from != to {
                return None;
            }
        }
        Some(())
    }
    let mut found = Vec::new();
    walk(public, actual, witnesses, &mut found)?;
    Some(found)
}

/// Whether an argument in this application names this exact witness.
pub fn uses(application_text: &str, witness: &str) -> bool {
    application(application_text).is_some_and(|app| {
        app.arguments.iter().any(|argument| {
            *argument == witness || (argument.starts_with("generic(") && uses(argument, witness))
        })
    })
}

#[cfg(test)]
mod tests;
