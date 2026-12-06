/*
    `u<N>` and `i<N>` are the fixed-width integers written with their width as
    an argument, and `u32` is only a shorter way to write `u<32>`
    (`wiki/spec/language/numeric_values.md#width-indexed-integers`). A program
    that writes `u<32>` therefore has to end up holding the very type `u32`
    names, not a generic application that happens to compare equal to it.

    This pass makes that true before any symbol exists: an application whose
    width is an unlanded integer literal is replaced by the decimal shorthand, so every
    later stage sees one spelling of one carrier and none of them learns about
    the indexed form.

    Malformed applications are refused here, each for its own reason: a zero
    width, a width beyond `u64`, and an omitted or repeated width (bare `u`
    and `i` are the unbounded integers; nothing is inferred).

    A width written as a name is left as written. It is a const argument, so
    it reads a value, and which value depends on the lexical scope the type
    sits in: a runtime parameter `count` hides a constant `count`. This pass
    sees only spellings, so resolution reads the name in that scope
    (`wiki/spec/language/modules.md#builtin-type-names`), and typing accepts a
    `const` parameter (the specialization then substitutes it) and refuses a
    runtime width.
*/

use diagnostics::Diagnostic;
use numerics::integer_carrier::{FixedInteger, IntegerSign};
use syntax_trees::SyntaxTrees;
use syntax_trees::expression::ExpressionNode;
use syntax_trees::identifier::Identifier;
use syntax_trees::types::{TypeReferenceHandle, TypeReferenceNode};

/// The declared type of the single index on either integer constructor.
pub(super) fn width_type(syntax: &mut SyntaxTrees) -> TypeReferenceHandle {
    syntax
        .type_references
        .insert(TypeReferenceNode::Named(Identifier::generated("u64")))
}

/// An argument completed against the width slot carries its canonical numeral.
pub(super) fn normalized_carrier(
    syntax: &SyntaxTrees,
    sign: IntegerSign,
    width: TypeReferenceHandle,
) -> Option<FixedInteger> {
    let index = syntax
        .type_references
        .type_reference(width)
        .as_named()?
        .as_str(syntax)
        .parse()
        .ok()?;
    FixedInteger::new(sign, index)
}

/* The sign a family head names, or `None` for any other generic head. */
fn family_sign(head: &str) -> Option<IntegerSign> {
    match head {
        "u" => Some(IntegerSign::Unsigned),
        "i" => Some(IntegerSign::Signed),
        _ => None,
    }
}

enum Width {
    Closed(i128),
    /* Beyond `u64`, so not a width at all. */
    TooWide,
    /* A name, which resolution reads in the scope the type sits in. */
    Named,
    /* Not a value at all, such as another type. */
    Runtime,
    /* An expression this pass does not evaluate. */
    Unevaluated,
}

pub(crate) fn normalize(syntax: &mut SyntaxTrees) -> Result<Vec<FixedInteger>, Vec<Diagnostic>> {
    normalize_from(syntax, 0)
}

pub(super) fn normalize_from(
    syntax: &mut SyntaxTrees,
    first: usize,
) -> Result<Vec<FixedInteger>, Vec<Diagnostic>> {
    let applications = syntax
        .type_references
        .iter_type_references()
        .skip(first)
        .filter_map(|(handle, node)| {
            let TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } = node
            else {
                return None;
            };
            let sign = family_sign(base_name.as_str(syntax))?;
            Some((handle, sign, base_name.source_span(), *arguments))
        })
        .collect::<Vec<_>>();
    if applications.is_empty() {
        return Ok(Vec::new());
    }
    /* A name is a const argument that resolution reads in its lexical scope. */
    let width_of = |name: &Identifier| -> Result<Width, Diagnostic> {
        let text = name.as_str(syntax);
        if !text.is_empty()
            && text
                .bytes()
                .all(|byte| byte.is_ascii_digit() || byte == b'_')
        {
            return Ok(match text.replace('_', "").parse::<u64>() {
                Ok(value) => Width::Closed(i128::from(value)),
                Err(_) => Width::TooWide,
            });
        }
        Ok(Width::Named)
    };

    let mut diagnostics = Vec::new();
    let mut rewrites = Vec::new();
    for (handle, sign, head, arguments) in applications {
        let letter = match sign {
            IntegerSign::Unsigned => 'u',
            IntegerSign::Signed => 'i',
        };
        let refuse = |message: String| {
            Diagnostic::error(message)
                .with_source_span(head)
                .with_refusal_kind(
                    diagnostics::ResolutionRefusalKind::InvalidIntegerWidthApplication,
                )
        };
        let arguments = syntax.type_references.type_reference_handles(arguments);
        let [argument] = arguments else {
            diagnostics.push(refuse(if arguments.is_empty() {
                format!(
                    "`{letter}<>` omits its width: write the width, as in `{letter}<32>`; \
                     a width is never inferred, and bare `{letter}` is the unbounded integer"
                )
            } else {
                format!(
                    "`{letter}<...>` takes exactly one width, found {} arguments",
                    arguments.len()
                )
            }));
            continue;
        };
        let width = match syntax.type_references.type_reference(*argument) {
            TypeReferenceNode::Named(name) => width_of(name),
            TypeReferenceNode::ConstExpression(expression) => {
                match syntax.expressions.expression(*expression) {
                    // A suffix selects a carrier. Typing must check that carrier
                    // against the width parameter before the number becomes a type.
                    ExpressionNode::Integer(literal) if literal.landing().is_some() => {
                        Ok(Width::Unevaluated)
                    }
                    ExpressionNode::Integer(literal) => Ok(match literal.value_u64() {
                        Some(value) => Width::Closed(i128::from(value)),
                        None => Width::TooWide,
                    }),
                    ExpressionNode::Name { members, .. } => {
                        match syntax.expressions.identifier_path_members(*members) {
                            [name] => width_of(name),
                            _ => Ok(Width::Unevaluated),
                        }
                    }
                    _ => Ok(Width::Unevaluated),
                }
            }
            _ => Ok(Width::Runtime),
        };
        let width = match width {
            Ok(width) => width,
            Err(diagnostic) => {
                diagnostics.push(diagnostic);
                continue;
            }
        };
        match width {
            Width::Closed(0) => diagnostics.push(refuse(format!(
                "`{letter}<0>` has a zero width: an integer width is a positive `u64`"
            ))),
            Width::Closed(value) => {
                match u64::try_from(value)
                    .ok()
                    .and_then(|width| FixedInteger::new(sign, width))
                {
                    Some(carrier) => rewrites.push((handle, carrier, head)),
                    None => diagnostics.push(refuse(format!(
                        "the width of `{letter}<...>` is {value}: an integer width is a \
                         positive `u64`"
                    ))),
                }
            }
            Width::TooWide => diagnostics.push(refuse(format!(
                "the width of `{letter}<...>` exceeds `u64`: an integer width is a positive `u64`"
            ))),
            Width::Runtime => diagnostics.push(refuse(format!(
                "the width of `{letter}<...>` is a runtime value: an integer width is a \
                 constant or a const parameter, known before the program runs"
            ))),
            Width::Named | Width::Unevaluated => {}
        }
    }
    if !diagnostics.is_empty() {
        return Err(diagnostics);
    }
    let carriers = rewrites.iter().map(|(_, carrier, _)| *carrier).collect();
    for (handle, carrier, head) in rewrites {
        syntax.type_references.replace_type_reference(
            handle,
            TypeReferenceNode::Named(Identifier::new(carrier.to_string(), head)),
        );
    }
    Ok(carriers)
}

#[cfg(test)]
mod tests {
    use super::*;

    /* Every named type and every surviving application head, as written after the pass. */
    fn spellings(text: &str) -> Result<(Vec<String>, Vec<String>), Vec<Diagnostic>> {
        let tokens = crate::frontend_fixture::Lexer::new(text)
            .tokenize()
            .unwrap();
        let mut sources = crate::source_inputs::SourceMap::default();
        let id = sources
            .add("widths/main.omg".into(), text.to_owned())
            .source_id;
        let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(id, &tokens).unwrap();
        normalize(&mut syntax)?;
        let mut named = Vec::new();
        let mut applied = Vec::new();
        for (_, node) in syntax.type_references.iter_type_references() {
            match node {
                TypeReferenceNode::Named(name) => named.push(name.as_str(&syntax).to_owned()),
                TypeReferenceNode::Generic { base_name, .. } => {
                    applied.push(base_name.as_str(&syntax).to_owned())
                }
                _ => {}
            }
        }
        Ok((named, applied))
    }

    #[test]
    fn a_literal_width_application_is_the_decimal_shorthand() {
        let (named, applied) =
            spellings("machine next(word: u<32>, small: i<13>, bit: i<1>) -> u<257> { 0 }")
                .unwrap();
        for carrier in ["u32", "i13", "i1", "u257"] {
            assert!(
                named.iter().any(|name| name == carrier),
                "{carrier}: {named:?}"
            );
        }
        assert!(applied.is_empty(), "{applied:?}");
    }

    /*
        A runtime parameter `count` hides the constant `count`, which only
        resolution can see; a spelling read here would fix the width to 13.
    */
    #[test]
    fn a_named_width_is_left_for_resolution_in_its_scope() {
        let (named, applied) = spellings(
            "const count: u64 = 13;
             machine next(count: u64, value: u<count>) -> u64 { count }",
        )
        .unwrap();
        assert!(!named.iter().any(|name| name == "u13"), "{named:?}");
        assert_eq!(applied, ["u"]);
    }

    #[test]
    fn a_const_parameter_width_stays_an_application() {
        let (_, applied) =
            spellings("machine next<const N: u64>(value: u<N>) -> i<N> { value }").unwrap();
        assert_eq!(applied, ["u", "i"]);
    }

    #[test]
    fn zero_repeated_and_oversized_widths_are_refused_for_their_own_reasons() {
        for source in [
            "machine next(value: u<0>) -> u32 { 1 }",
            "machine next(value: i<0>) -> u32 { 1 }",
            "machine next(value: u<18446744073709551616>) -> u32 { 1 }",
            "machine next(value: u<8, 16>) -> u32 { 1 }",
        ] {
            let stopped = spellings(source).unwrap_err();
            assert_eq!(stopped.len(), 1, "{source}: {stopped:?}");
            assert_eq!(
                stopped[0].refusal_kind,
                Some(diagnostics::ResolutionRefusalKind::InvalidIntegerWidthApplication.into()),
                "{source}: {stopped:?}"
            );
            assert!(stopped[0].source_span.is_some(), "{source}: {stopped:?}");
        }
    }
}
