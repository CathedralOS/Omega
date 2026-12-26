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
    buf: [u8; EXCERPT_LIMIT + ELLIPSIS.len()],
    len: usize,
}

impl Write for Excerpt {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let remaining = EXCERPT_LIMIT - self.len;
        if s.len() <= remaining {
            self.buf[self.len..self.len + s.len()].copy_from_slice(s.as_bytes());
            self.len += s.len();
            return Ok(());
        }
        let prefix = &s[..s.floor_char_boundary(remaining)];
        self.buf[self.len..self.len + prefix.len()].copy_from_slice(prefix.as_bytes());
        self.len += prefix.len();
        Err(fmt::Error)
    }
}

impl Excerpt {
    fn render(write: impl FnOnce(&mut Self) -> fmt::Result) -> std::sync::Arc<str> {
        // Reserve room on the stack for up to EXCERPT_LIMIT bytes plus the 3-byte UTF-8 ellipsis.
        let mut out = Self {
            buf: [0; EXCERPT_LIMIT + ELLIPSIS.len()],
            len: 0,
        };
        if write(&mut out).is_err() {
            let ellipsis = ELLIPSIS.as_bytes();
            out.buf[out.len..out.len + ellipsis.len()].copy_from_slice(ellipsis);
            out.len += ellipsis.len();
        }
        let text = std::str::from_utf8(&out.buf[..out.len])
            .expect("Excerpt only writes valid UTF-8 slices");
        std::sync::Arc::from(text)
    }
}

fn write_statement(out: &mut Excerpt, statement: &Proposition) -> fmt::Result {
    match statement {
        Proposition::IntegerMathLessOrEqual(left, right) => math_relation(out, left, " <= ", right),
        Proposition::IntegerMathLessThan(left, right) => math_relation(out, left, " < ", right),
        Proposition::IntegerMathEqual(left, right) => math_relation(out, left, " == ", right),
        Proposition::Equal(left, right) => scalar_relation(out, left, " == ", right),
        Proposition::LessThan(left, right) => scalar_relation(out, left, " < ", right),
        Proposition::LessOrEqual(left, right) => scalar_relation(out, left, " <= ", right),
        Proposition::DeclarationIdentity(identity)
            if let Some((ty, left, right)) = identity.integer_subjects()
                && let Some(bits) = ty.bits() =>
        {
            let sign = match ty.sign() {
                IntegerSign::Unsigned => 'u',
                IntegerSign::Signed => 'i',
            };
            write!(out, "Identity<{sign}{bits}>(")?;
            scalar_relation(out, left, ", ", right)?;
            out.write_char(')')
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
        | Proposition::Conjunction(_)
        | Proposition::Disjunction(_)
        | Proposition::Implication { .. }
        | Proposition::ContentConservation(_)
        | Proposition::FloatIntegerConversion(_)
        | Proposition::IeeeFloatIntegerExact { .. }
        | Proposition::IntegerIeeeFloatExact { .. }
        | Proposition::DeclarationIdentity(_)
        | Proposition::IsMere(_)
        | Proposition::Squash(_)
        | Proposition::Boxed(_)
        | Proposition::Universal { .. }
        | Proposition::PortWritten { .. }
        | Proposition::ModelSpecificWritten { .. } => write!(out, "{statement:?}"),
    }
}

fn scalar_relation(
    out: &mut Excerpt,
    left: &ScalarTerm,
    op: &str,
    right: &ScalarTerm,
) -> fmt::Result {
    scalar(out, left)?;
    out.write_str(op)?;
    scalar(out, right)
}

fn scalar(out: &mut Excerpt, term: &ScalarTerm) -> fmt::Result {
    match term {
        ScalarTerm::Value { id, .. } => write!(out, "%{}", id.get()),
        ScalarTerm::Integer {
            value: IntegerValue::Unsigned(value),
            ..
        } => write!(out, "{value}"),
        ScalarTerm::Integer {
            value: IntegerValue::Signed(value),
            ..
        } => write!(out, "{value}"),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::StructuralRead { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
        | ScalarTerm::Boolean(_)
        | ScalarTerm::BooleanNot { .. }
        | ScalarTerm::BooleanEqual { .. }
        | ScalarTerm::IntegerEqual { .. }
        | ScalarTerm::IntegerLessThan { .. }
        | ScalarTerm::IntegerLessOrEqual { .. }
        | ScalarTerm::IntegerBitwiseAnd { .. }
        | ScalarTerm::IntegerBitwiseNot { .. }
        | ScalarTerm::IntegerWiden { .. }
        | ScalarTerm::IntegerExactCast { .. }
        | ScalarTerm::IntegerBitwiseOr { .. }
        | ScalarTerm::IntegerBitwiseXor { .. }
        | ScalarTerm::WrappingIntegerShiftLeft { .. }
        | ScalarTerm::WrappingIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerShiftLeft { .. }
        | ScalarTerm::ExactIntegerShiftRight { .. }
        | ScalarTerm::ExactIntegerAdd { .. }
        | ScalarTerm::ExactIntegerSubtract { .. }
        | ScalarTerm::ExactIntegerMultiply { .. }
        | ScalarTerm::ExactIntegerDivide { .. }
        | ScalarTerm::ExactIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerDivide { .. }
        | ScalarTerm::WrappingIntegerRemainder { .. }
        | ScalarTerm::SaturatingIntegerDivide { .. }
        | ScalarTerm::SaturatingIntegerRemainder { .. }
        | ScalarTerm::WrappingIntegerAdd { .. }
        | ScalarTerm::SaturatingIntegerAdd { .. }
        | ScalarTerm::WrappingIntegerSubtract { .. }
        | ScalarTerm::SaturatingIntegerSubtract { .. }
        | ScalarTerm::WrappingIntegerMultiply { .. }
        | ScalarTerm::SaturatingIntegerMultiply { .. }
        | ScalarTerm::ByteSequencePredicate { .. }
        | ScalarTerm::WideInteger { .. }
        | ScalarTerm::IeeeFloatBits { .. } => write!(out, "{term:?}"),
    }
}

fn math_relation(
    out: &mut Excerpt,
    left: &IntegerMathTerm,
    op: &str,
    right: &IntegerMathTerm,
) -> fmt::Result {
    math_term(out, left, 0)?;
    out.write_str(op)?;
    math_term(out, right, 0)
}

fn math_term(out: &mut Excerpt, term: &IntegerMathTerm, depth: usize) -> fmt::Result {
    // Cap nesting depth so pathological trees do not blow the stack before hitting `EXCERPT_LIMIT`.
    if depth == 8 {
        return out.write_char('…');
    }
    let (left, operator, right) = match term {
        IntegerMathTerm::IntegerLiteral(literal) => {
            if literal.negative() {
                out.write_char('-')?;
            }
            return write!(out, "{}", literal.magnitude());
        }
        IntegerMathTerm::MathValue { value, .. } => return write!(out, "%{}", value.get()),
        IntegerMathTerm::Embed(term) => return scalar(out, term),
        IntegerMathTerm::Add(left, right) => (left, " + ", right),
        IntegerMathTerm::Subtract(left, right) => (left, " - ", right),
        IntegerMathTerm::Multiply(left, right) => (left, " * ", right),
        IntegerMathTerm::ShiftLeft { value, count } => (value, " << ", count),
        IntegerMathTerm::Quotient(left, right) => (left, " / ", right),
        IntegerMathTerm::Remainder(left, right) => (left, " % ", right),
    };
    out.write_char('(')?;
    math_term(out, left, depth + 1)?;
    out.write_str(operator)?;
    math_term(out, right, depth + 1)?;
    out.write_char(')')
}
