// Forms structural-domain content-projection expressions (`Quantity`
// and `IntervalSet`) and proves their natural-number and ordering obligations.

use super::{
    BindingError, Checked, ClauseBindings, Construct, MachineId, PlaceId, Proposition,
    RefusalReason, Scope, TerminalModule, Version,
};
use semantic_vocabulary::{
    ContentAlgebraKind, ContentProjectionExpression, ContentProjectionScalar, IntegerMathTerm,
    IntegerSign, IntegerValue, StructuralTypeId,
};
use terminal_semantics::domain_preservation::content_scalar_path;

pub(super) fn form<'a>(
    module: &'a TerminalModule,
    type_index: &'a terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'a>,
    diagnostic: MachineId,
    activity: &mut crate::ProofSearchActivity,
) -> Checked<()> {
    for domain in &module.types.structural_domains {
        let Some(projection) = &domain.content_projection else {
            continue;
        };
        let expression = &projection.expression;
        let owner = module
            .identities
            .text(domain.identity)
            .unwrap_or("unnamed domain");
        if projection.identity.domain.get() != domain.semantic_domain.get()
            || projection.algebra.parameter.is_empty()
            || !matches!(
                (expression, projection.algebra.kind),
                (
                    ContentProjectionExpression::Quantity(_),
                    ContentAlgebraKind::Quantity
                ) | (
                    ContentProjectionExpression::IntervalSet(_),
                    ContentAlgebraKind::IntervalSet
                )
            )
            || projection.identity.projection_report_fingerprint
                != expression.report_fingerprint(&projection.algebra)
        {
            return Err(crate::refusal(
                RefusalReason::ForeignIdentity,
                diagnostic,
                Construct::Machine,
                &format!(
                    "content projection on {owner} differs from its declared domain or algebra"
                ),
            ));
        }
        let subject = PlaceId::new(1).expect("one is a place");
        let mut scope = Scope::data_subject(
            module,
            type_index,
            diagnostic,
            subject,
            domain.carrier,
            activity,
        );
        let check = |scope: &mut Scope<'_, '_>| -> Result<(), BindingError> {
            match expression {
                ContentProjectionExpression::Quantity(value) => {
                    natural(scope, domain.carrier, subject, value)?;
                }
                ContentProjectionExpression::IntervalSet(members) => {
                    let mut previous = None;
                    for (start, end) in members {
                        let start = natural(scope, domain.carrier, subject, start)?;
                        let end = natural(scope, domain.carrier, subject, end)?;
                        if let Some(previous) = previous {
                            scope.prove(&Proposition::IntegerMathLessOrEqual(
                                previous,
                                start.clone(),
                            ))?;
                        }
                        scope.prove(&Proposition::IntegerMathLessOrEqual(start, end.clone()))?;
                        previous = Some(end);
                    }
                }
            }
            Ok(())
        };
        check(&mut scope)
            .map_err(|error| scope.error(error, &format!("content projection on {owner}")))?;
    }
    Ok(())
}

fn natural(
    scope: &mut Scope<'_, '_>,
    carrier: StructuralTypeId,
    subject: PlaceId,
    value: &ContentProjectionScalar,
) -> Result<IntegerMathTerm, BindingError> {
    let term = scalar(scope, carrier, subject, value, 0)?;
    scope.prove(&Proposition::IntegerMathLessOrEqual(
        literal(0),
        term.clone(),
    ))?;
    Ok(term)
}

fn literal(value: u128) -> IntegerMathTerm {
    IntegerMathTerm::literal(IntegerValue::Unsigned(value))
}

fn decimal(value: &str) -> Option<IntegerMathTerm> {
    let bytes = value.as_bytes();
    if bytes.is_empty()
        || (bytes.len() > 1 && bytes[0] == b'0')
        || !bytes.iter().all(u8::is_ascii_digit)
    {
        return None;
    }
    let parse_chunk = |digits: &[u8]| -> u128 {
        digits.iter().fold(0u128, |accumulator, &digit| {
            accumulator * 10 + u128::from(digit - b'0')
        })
    };
    // Each 38-digit chunk fits u128; short numerals avoid chunk-loop overhead.
    if bytes.len() <= 38 {
        return Some(literal(parse_chunk(bytes)));
    }
    let mut chunks = bytes.chunks(38);
    let mut result = literal(parse_chunk(chunks.next()?));
    for digits in chunks {
        result = IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::Multiply(
                Box::new(result),
                Box::new(literal(10u128.pow(digits.len() as u32))),
            )),
            Box::new(literal(parse_chunk(digits))),
        );
    }
    Some(result)
}

fn scalar(
    scope: &mut Scope<'_, '_>,
    carrier: StructuralTypeId,
    subject: PlaceId,
    value: &ContentProjectionScalar,
    depth: usize,
) -> Result<IntegerMathTerm, BindingError> {
    use ContentProjectionScalar as Scalar;
    // Cap recursion depth so deeply nested or malformed projection trees fail
    // closed instead of overflowing the stack.
    if depth > 256 {
        return Err(BindingError::Unsupported(
            "content projection exceeds the supported expression depth",
        ));
    }
    let operand = |scope: &mut Scope<'_, '_>, value| {
        scalar(scope, carrier, subject, value, depth + 1).map(Box::new)
    };
    Ok(match value {
        Scalar::Natural(value) => decimal(value).ok_or(BindingError::Malformed(
            "content projection has a malformed natural literal",
        ))?,
        Scalar::RuntimeScalarEmbedding(path) => {
            let (path, value_type) =
                content_scalar_path(scope.type_index, &scope.module.identities, carrier, path)
                    .ok_or(BindingError::Malformed(
                        "content projection lost its exact structural scalar field",
                    ))?;
            let integer = value_type.as_integer().ok_or(BindingError::Malformed(
                "content projection embeds a noninteger field",
            ))?;
            if !integer.is_address()
                && (integer.sign() != IntegerSign::Unsigned
                    || !matches!(integer.bits(), Some(8 | 16 | 32 | 64)))
            {
                return Err(BindingError::Malformed(
                    "content projection embedding needs a u8/u16/u32/u64/address field",
                ));
            }
            IntegerMathTerm::embed(scope.field(Version::Current, subject, &path, value_type)?)
                .ok_or(BindingError::Malformed(
                    "content projection field did not form an integer observation",
                ))?
        }
        Scalar::SubjectField(_) => {
            return Err(BindingError::Unsupported(
                "content projection needs a declared proof-natural subject field",
            ));
        }
        Scalar::Successor(term) => {
            IntegerMathTerm::Add(operand(scope, term)?, Box::new(literal(1)))
        }
        Scalar::Add(left, right) => {
            IntegerMathTerm::Add(operand(scope, left)?, operand(scope, right)?)
        }
        Scalar::Multiply(left, right) => {
            IntegerMathTerm::Multiply(operand(scope, left)?, operand(scope, right)?)
        }
        Scalar::Subtract(left, right) => {
            let left = operand(scope, left)?;
            let right = operand(scope, right)?;
            scope.prove(&Proposition::IntegerMathLessOrEqual(
                (*right).clone(),
                (*left).clone(),
            ))?;
            IntegerMathTerm::Subtract(left, right)
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn decimal_parses_single_and_multi_chunk_naturals_and_rejects_malformed() {
        assert_eq!(decimal("0"), Some(literal(0)));
        assert_eq!(decimal("4207"), Some(literal(4207)));
        assert_eq!(decimal(""), None);
        assert_eq!(decimal("01"), None);
        assert_eq!(decimal("12a4"), None);
        let big = "1000000000000000000000000000000000000000"; // 10^39 (40 digits)
        let expected = IntegerMathTerm::Add(
            Box::new(IntegerMathTerm::Multiply(
                Box::new(literal(10u128.pow(37))),
                Box::new(literal(100)),
            )),
            Box::new(literal(0)),
        );
        assert_eq!(decimal(big), Some(expected));
    }
}
