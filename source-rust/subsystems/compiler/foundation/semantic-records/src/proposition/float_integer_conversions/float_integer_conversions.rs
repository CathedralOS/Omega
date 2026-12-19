// We record a float-to-integer conversion's result as a total relation
// (`FloatIntegerConversion`) pairing an IEEE float `source`, an integer
// `result`, the float's projection contract, and the sealed `FloatSemantics`
// catalog operation. A failed conversion makes the relation false rather than
// forming a partial integer term. `float_integer_preconditions` computes the
// three canonical IEEE comparison guards (`source == source`, `source < upper`,
// and the exclusive/inclusive lower bound) from exact `BigInt` powers of two
// converted into the source format; `float_integer_failure_condition` reverses
// those bounds into the trapping converter's disjunction.

// Calls import this guarantee only after proving the converter's actual entry
// preconditions and normal completion. Exact-cast eligibility
// (`IeeeFloatIntegerExact`) is a separate, stronger source-only predicate, and
// `float_integer_failure_condition` is specifically a conversion guard rather
// than a general IEEE comparison complement.

// Validation tests authenticating projection, operation, and carrier
// commitments live in `tests.rs`.

use numerics::float_projection::{FloatProjectionContractIdentity, FloatProjectionOperation};
use numerics::float_semantics::{
    FloatSemanticContractIdentity, FloatSemanticOperation, FloatSemanticValueKind,
};
use numerics::integer_carrier::FixedInteger;

use crate::{IeeeFloatFormat, IntegerSign, IntegerType, PropositionError, ScalarTerm};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FloatIntegerConversionError {
    Source(Box<PropositionError>),
    Result(Box<PropositionError>),
    Signature(&'static str),
}

impl FloatIntegerConversionError {
    /// Clause binders that carry static diagnostics still identify which
    /// scalar failed. Proposition/codec errors retain the full typed cause.
    pub fn description(&self) -> &'static str {
        match self {
            Self::Source(_) => "integer conversion source is not a well-formed scalar term",
            Self::Result(_) => "integer conversion result is not a well-formed scalar term",
            Self::Signature(detail) => detail,
        }
    }
}

impl From<&'static str> for FloatIntegerConversionError {
    fn from(detail: &'static str) -> Self {
        Self::Signature(detail)
    }
}

/// The exact graph of a sealed integer-valued FloatSemantics operation over
/// the meaning of one actual IEEE scalar. This is not a FloatMeaning value.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, record_storage::Record)]
pub struct FloatIntegerConversion {
    pub source: ScalarTerm,                          // Valid IEEE float scalar.
    pub result: ScalarTerm,                          // Valid closed fixed-width integer.
    pub projection: FloatProjectionContractIdentity, // Matches `source`'s IEEE format.
    pub operation: FloatSemanticContractIdentity,    // Sealed `[Meaning] -> Integer` op.
}

impl FloatIntegerConversion {
    pub fn new(
        source: ScalarTerm,
        result: ScalarTerm,
        operation: FloatSemanticContractIdentity,
    ) -> Result<Self, FloatIntegerConversionError> {
        let projection = projection_contract(&source)?;
        let relation = Self {
            source,
            result,
            projection,
            operation,
        };
        relation.validate()?;
        Ok(relation)
    }

    /// Check the complete catalog signature. The consumer separately binds
    /// source/result identities and proves the callable's entry obligations.
    pub fn validate(&self) -> Result<(), FloatIntegerConversionError> {
        self.source
            .validate()
            .map_err(|error| FloatIntegerConversionError::Source(Box::new(error)))?;
        self.result
            .validate()
            .map_err(|error| FloatIntegerConversionError::Result(Box::new(error)))?;
        if self.projection != projection_contract(&self.source)? {
            return Err("integer conversion has a different float projection contract".into());
        }
        let target = self
            .result
            .scalar_type()
            .as_integer()
            .ok_or("integer conversion result has no integer carrier")?;
        let carrier = fixed_integer_type(target)?;
        let operation = FloatSemanticOperation::for_contract_identity(&self.operation)
            .ok_or("integer conversion has no exact semantic catalog contract")?;
        if operation.parameters() != [FloatSemanticValueKind::Meaning]
            || operation.result != FloatSemanticValueKind::Integer(carrier)
        {
            return Err("integer conversion differs from its complete catalog signature".into());
        }
        Ok(())
    }
}

/// The authored toward-zero converter requires a finite input whose truncated
/// value fits the destination. Exact cast eligibility implies every row, but
/// remains a separate, stronger proposition.
pub fn float_integer_preconditions(
    source: ScalarTerm,
    target: FixedInteger,
) -> Result<Vec<crate::Proposition>, &'static str> {
    Ok(float_integer_conditions(source, target)?.into())
}

fn float_integer_conditions(
    source: ScalarTerm,
    target: FixedInteger,
) -> Result<[crate::Proposition; 3], &'static str> {
    use crate::{IeeeFloatComparisonKind, IeeeFloatValue, Proposition};
    use bignum::BigInt;
    use numerics::float_semantics::{FloatFormat, FloatSemantics};
    let format = source
        .scalar_type()
        .as_ieee_float()
        .ok_or("integer conversion source has no IEEE format")?;
    let native_format = match format {
        IeeeFloatFormat::Binary32 => FloatFormat::BINARY32,
        IeeeFloatFormat::Binary64 => FloatFormat::BINARY64,
    };
    let literal = |value: &BigInt| {
        let value = FloatSemantics::from_integer(native_format, value);
        ScalarTerm::IeeeFloatLiteral(match format {
            IeeeFloatFormat::Binary32 => IeeeFloatValue::Binary32(value.to_f32().to_bits()),
            IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(value.to_f64().to_bits()),
        })
    };
    let exponent = target.width() - u64::from(target.is_signed());
    let upper = BigInt::from_u64(1).shl_bits(
        usize::try_from(exponent)
            .map_err(|_| "integer conversion width exceeds its materialization budget")?,
    );
    let minimum = if target.is_signed() {
        upper.negate()
    } else {
        BigInt::zero()
    };
    let exclusive = minimum.sub(&BigInt::from_u64(1));
    let lower_literal = literal(&exclusive);
    let (kind, lower) = if target.is_signed() {
        let min_literal = literal(&minimum);
        if lower_literal == min_literal {
            (IeeeFloatComparisonKind::LessOrEqual, min_literal)
        } else {
            (IeeeFloatComparisonKind::LessThan, lower_literal)
        }
    } else {
        (IeeeFloatComparisonKind::LessThan, lower_literal)
    };
    let predicate = |kind, left, right| Proposition::ScalarIeeeFloatComparison {
        kind,
        format,
        left,
        right,
    };
    // @Volatile: wire order (equality, upper <, lower) is relied on by
    // `float_integer_failure_condition` and wire codecs.
    Ok([
        predicate(
            IeeeFloatComparisonKind::Equal,
            source.clone(),
            source.clone(),
        ),
        predicate(
            IeeeFloatComparisonKind::LessThan,
            source.clone(),
            literal(&upper),
        ),
        predicate(kind, lower, source),
    ])
}

/// The authored Trapping converter fails exactly outside its normal input
/// conditions. The self-inequality alternative catches NaNs; with those
/// already covered, reversing each ordered bound gives its failure condition.
/// This is a conversion guard, not a general IEEE comparison complement.
pub fn float_integer_failure_condition(
    source: ScalarTerm,
    target: FixedInteger,
) -> Result<crate::Proposition, &'static str> {
    use crate::{IeeeFloatComparisonKind as Kind, Proposition};
    let [is_number, below_upper, above_lower] = float_integer_conditions(source, target)?;
    // Complementing the bounds reverses their order on the wire. The lower
    // failure compares the formal with a literal using < or <=. The upper
    // failure always compares a literal with the formal using <=.
    let mut failures = vec![is_number, above_lower, below_upper];
    for condition in &mut failures {
        let Proposition::ScalarIeeeFloatComparison {
            kind, left, right, ..
        } = condition
        else {
            return Err("integer conversion has a noncanonical normal condition");
        };
        match *kind {
            Kind::Equal => *kind = Kind::NotEqual,
            Kind::LessThan => {
                *kind = Kind::LessOrEqual;
                std::mem::swap(left, right);
            }
            Kind::LessOrEqual => {
                *kind = Kind::LessThan;
                std::mem::swap(left, right);
            }
            Kind::NotEqual | Kind::NotLessThan | Kind::NotLessOrEqual => {
                return Err("integer conversion has a noncanonical bound");
            }
        }
    }
    // Consumers substituting actual arguments must canonicalize again.
    Ok(Proposition::Disjunction(failures))
}

fn projection_contract(
    source: &ScalarTerm,
) -> Result<FloatProjectionContractIdentity, &'static str> {
    let format = source
        .scalar_type()
        .as_ieee_float()
        .ok_or("integer conversion source has no IEEE float format")?;
    Ok(match format {
        IeeeFloatFormat::Binary32 => FloatProjectionOperation::Meaning32,
        IeeeFloatFormat::Binary64 => FloatProjectionOperation::Meaning64,
    }
    .contract_identity())
}

/// Preserve signedness and the complete closed width; never round an integer
/// endpoint into a float to decide whether an integer result is representable.
pub fn fixed_integer_type(target: IntegerType) -> Result<FixedInteger, &'static str> {
    if target.is_address() {
        return Err("float conversion cannot infer an address carrier");
    }
    let bits = target
        .bits()
        .ok_or("float conversion needs a closed integer width")?;
    Ok(match target.sign() {
        IntegerSign::Signed => FixedInteger::signed(u64::from(bits)),
        IntegerSign::Unsigned => FixedInteger::unsigned(u64::from(bits)),
    })
}

#[cfg(test)]
mod tests;
