// Compact, byte-bounded descriptions of the required and supplied propositions at a failed proof evidence check.
use std::fmt::{self, Write};

use semantic_vocabulary::{IntegerMathTerm, IntegerSign, IntegerValue, Proposition, ScalarTerm};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatementMismatch {
    pub required: std::sync::Arc<str>, // Truncated to `EXCERPT_LIMIT` bytes (+ ellipsis) so huge premises stay readable.
    pub supplied: std::sync::Arc<str>, // Same bound; falls back to `{:?}` when short forms collide.
}

impl StatementMismatch {
    pub(crate) fn between(required: &Proposition, supplied: &Proposition) -> std::sync::Arc<Self> {
        let brief = Self {
            required: Excerpt::render(|out| write_statement(out, required)),
            supplied: Excerpt::render(|out| write_statement(out, supplied)),
        };
        if brief.required != brief.supplied {
            return std::sync::Arc::new(brief);
        }
        // A scalar and its mathematical embedding can have the same spelling.
        // Include the representation when the short form hides the distinction.
        std::sync::Arc::new(Self {
            required: Excerpt::render(|out| write!(out, "{required:?}")),
            supplied: Excerpt::render(|out| write!(out, "{supplied:?}")),
        })
    }
}

const EXCERPT_LIMIT: usize = 192;
const ELLIPSIS: &str = "\u{2026}";

// Stop formatting as soon as the excerpt fills. A saved premise can contain
// thousands of nested terms, including when the verifier is reporting an error.
struct Excerpt {
    buffer: [u8; EXCERPT_LIMIT + ELLIPSIS.len()],
    length: usize,
}

impl Write for Excerpt {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let remaining = EXCERPT_LIMIT - self.length;
        if text.len() <= remaining {
            self.buffer[self.length..self.length + text.len()].copy_from_slice(text.as_bytes());
            self.length += text.len();
            return Ok(());
        }
        let prefix = &text[..text.floor_char_boundary(remaining)];
        self.buffer[self.length..self.length + prefix.len()].copy_from_slice(prefix.as_bytes());
        self.length += prefix.len();
        Err(fmt::Error)
    }
}

impl Excerpt {
    fn render(write: impl FnOnce(&mut Self) -> fmt::Result) -> std::sync::Arc<str> {
        // Reserve room on the stack for up to EXCERPT_LIMIT bytes plus the 3-byte UTF-8 ellipsis.
        let mut output = Self {
            buffer: [0; EXCERPT_LIMIT + ELLIPSIS.len()],
            length: 0,
        };
        if write(&mut output).is_err() {
            let ellipsis = ELLIPSIS.as_bytes();
            output.buffer[output.length..output.length + ellipsis.len()].copy_from_slice(ellipsis);
            output.length += ellipsis.len();
        }
        let text = std::str::from_utf8(&output.buffer[..output.length])
            .expect("Excerpt only writes valid UTF-8 slices");
        std::sync::Arc::from(text)
    }
}

fn write_statement(output: &mut Excerpt, statement: &Proposition) -> fmt::Result {
    if let Proposition::IntegerMathLessOrEqual(left, right) = statement {
        math_relation(output, left, " <= ", right)
    } else if let Proposition::IntegerMathLessThan(left, right) = statement {
        math_relation(output, left, " < ", right)
    } else if let Proposition::IntegerMathEqual(left, right) = statement {
        math_relation(output, left, " == ", right)
    } else if let Proposition::Equal(left, right) = statement {
        scalar_relation(output, left, " == ", right)
    } else if let Proposition::LessThan(left, right) = statement {
        scalar_relation(output, left, " < ", right)
    } else if let Proposition::LessOrEqual(left, right) = statement {
        scalar_relation(output, left, " <= ", right)
    } else if let Proposition::DeclarationIdentity(identity) = statement
        && let Some((integer_type, left, right)) = identity.integer_subjects()
        && let Some(bits) = integer_type.bits()
    {
        let sign = match integer_type.sign() {
            IntegerSign::Unsigned => 'u',
            IntegerSign::Signed => 'i',
        };
        write!(output, "Identity<{sign}{bits}>(")?;
        scalar_relation(output, left, ", ", right)?;
        output.write_char(')')
    } else {
        write!(output, "{statement:?}")
    }
}

fn scalar_relation(
    output: &mut Excerpt,
    left: &ScalarTerm,
    operator: &str,
    right: &ScalarTerm,
) -> fmt::Result {
    scalar(output, left)?;
    output.write_str(operator)?;
    scalar(output, right)
}

fn scalar(output: &mut Excerpt, term: &ScalarTerm) -> fmt::Result {
    if let ScalarTerm::Value { id, .. } = term {
        write!(output, "%{}", id.get())
    } else if let ScalarTerm::Integer { value, .. } = term {
        match value {
            IntegerValue::Unsigned(unsigned) => write!(output, "{unsigned}"),
            IntegerValue::Signed(signed) => write!(output, "{signed}"),
        }
    } else {
        write!(output, "{term:?}")
    }
}

fn math_relation(
    output: &mut Excerpt,
    left: &IntegerMathTerm,
    operator: &str,
    right: &IntegerMathTerm,
) -> fmt::Result {
    math_term(output, left, 0)?;
    output.write_str(operator)?;
    math_term(output, right, 0)
}

fn math_term(output_excerpt: &mut Excerpt, term: &IntegerMathTerm, depth: usize) -> fmt::Result {
    // Cap nesting depth so pathological trees do not blow the stack before hitting `EXCERPT_LIMIT`.
    if depth == 8 {
        return output_excerpt.write_char('…');
    }
    let (left, operator, right) = match term {
        IntegerMathTerm::IntegerLiteral(literal) => {
            if literal.negative() {
                output_excerpt.write_char('-')?;
            }
            return write!(output_excerpt, "{}", literal.magnitude());
        }
        IntegerMathTerm::MathValue { value, .. } => {
            return write!(output_excerpt, "%{}", value.get());
        }
        IntegerMathTerm::Embed(term) => return scalar(output_excerpt, term),
        IntegerMathTerm::Add(left, right) => (left, " + ", right),
        IntegerMathTerm::Subtract(left, right) => (left, " - ", right),
        IntegerMathTerm::Multiply(left, right) => (left, " * ", right),
        IntegerMathTerm::ShiftLeft { value, count } => (value, " << ", count),
        IntegerMathTerm::Quotient(left, right) => (left, " / ", right),
        IntegerMathTerm::Remainder(left, right) => (left, " % ", right),
    };
    output_excerpt.write_char('(')?;
    math_term(output_excerpt, left, depth + 1)?;
    output_excerpt.write_str(operator)?;
    math_term(output_excerpt, right, depth + 1)?;
    output_excerpt.write_char(')')
}
