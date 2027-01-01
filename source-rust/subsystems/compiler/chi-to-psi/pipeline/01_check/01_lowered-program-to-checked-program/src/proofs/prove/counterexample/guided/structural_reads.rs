// Structural read path resolution and read-aware clause bindings for guided model evaluation.

use super::*;

#[derive(Clone, PartialEq, Eq)]
pub(super) enum ResolvedReadSegment {
    Static(semantic_vocabulary::CanonicalStructuralPathSegment),
    Referent,
    Index(IntegerType, semantic_vocabulary::IntegerValue),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct StructuralReadKey {
    pub(super) root: semantic_vocabulary::PlaceId,
    pub(super) path: Vec<ResolvedReadSegment>,
    pub(super) scalar_type: ScalarType,
}

pub(super) fn resolve_read_path<F>(
    path: &[semantic_vocabulary::ScalarReadProjection],
    values: &F,
) -> Option<Vec<ResolvedReadSegment>>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    let mut resolved = Vec::with_capacity(path.len());
    for segment in path {
        match segment {
            semantic_vocabulary::ScalarReadProjection::Static(selector) => {
                resolved.push(ResolvedReadSegment::Static(*selector));
            }
            semantic_vocabulary::ScalarReadProjection::Referent => {
                resolved.push(ResolvedReadSegment::Referent);
            }
            semantic_vocabulary::ScalarReadProjection::Index(index_term) => {
                let (value_type, index_value) = index_term
                    .integer_value()
                    .or_else(|| known_scalar_literal_with(index_term, values)?.integer_value())?;
                resolved.push(ResolvedReadSegment::Index(value_type, index_value));
            }
            semantic_vocabulary::ScalarReadProjection::Extent
            | semantic_vocabulary::ScalarReadProjection::Alignment => return None,
        }
    }
    Some(resolved)
}

pub(super) fn resolve_closed_read_path(
    path: &[semantic_vocabulary::ScalarReadProjection],
) -> Option<Vec<ResolvedReadSegment>> {
    let mut resolved = Vec::with_capacity(path.len());
    for segment in path {
        match segment {
            semantic_vocabulary::ScalarReadProjection::Static(selector) => {
                resolved.push(ResolvedReadSegment::Static(*selector));
            }
            semantic_vocabulary::ScalarReadProjection::Referent => {
                resolved.push(ResolvedReadSegment::Referent);
            }
            semantic_vocabulary::ScalarReadProjection::Index(index_term) => {
                let (value_type, index_value) = index_term.integer_value()?;
                resolved.push(ResolvedReadSegment::Index(value_type, index_value));
            }
            semantic_vocabulary::ScalarReadProjection::Extent
            | semantic_vocabulary::ScalarReadProjection::Alignment => return None,
        }
    }
    Some(resolved)
}

pub(super) fn find_read_value(
    reads: &[(StructuralReadKey, ScalarTerm)],
    root: semantic_vocabulary::PlaceId,
    path: &[ResolvedReadSegment],
    scalar_type: ScalarType,
) -> Option<ScalarTerm> {
    reads
        .iter()
        .find(|(key, _)| key.root == root && key.scalar_type == scalar_type && key.path == path)
        .map(|(_, value)| value.clone())
}

pub(super) fn term_has_structural_read(term: &ScalarTerm) -> bool {
    term_has_structural_read_bounded(term, 16)
}

fn term_has_structural_read_bounded(term: &ScalarTerm, depth: u8) -> bool {
    match term {
        ScalarTerm::StructuralRead { .. } => true,
        ScalarTerm::Value { .. }
        | ScalarTerm::Boolean(_)
        | semantic_vocabulary::scalar_integer_literal!() => false,
        _ if depth == 0 => false,
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::BooleanField { .. }
        | ScalarTerm::IntegerField { .. }
        | ScalarTerm::IeeeFloatField { .. }
        | ScalarTerm::ViewExtent { .. }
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
        | ScalarTerm::IeeeFloatBits { .. } => term
            .operands()
            .into_iter()
            .any(|operand| term_has_structural_read_bounded(operand, depth - 1)),
    }
}

pub(super) fn proposition_has_structural_read(prop: &Proposition) -> bool {
    proposition_has_structural_read_bounded(prop, 16)
}

fn proposition_has_structural_read_bounded(prop: &Proposition, depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    match prop {
        Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => parts
            .iter()
            .any(|part| proposition_has_structural_read_bounded(part, depth - 1)),
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            proposition_has_structural_read_bounded(premise, depth - 1)
                || proposition_has_structural_read_bounded(conclusion, depth - 1)
        }
        Proposition::Equal(left, right)
        | Proposition::LessThan(left, right)
        | Proposition::LessOrEqual(left, right) => {
            term_has_structural_read(left) || term_has_structural_read(right)
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
        | Proposition::IntegerMathEqual(..)
        | Proposition::IntegerMathLessThan(..)
        | Proposition::IntegerMathLessOrEqual(..)
        | Proposition::IeeeFloatComparison { .. }
        | Proposition::ScalarIeeeFloatComparison { .. }
        | Proposition::StructuralCaseMembership { .. }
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
        | Proposition::ModelSpecificWritten { .. } => false,
    }
}

pub(super) struct ReadAwareBindings<'a, F> {
    pub(super) values: &'a F,
    pub(super) reads: &'a [(StructuralReadKey, ScalarTerm)],
    pub(super) default_read_upper: Option<bool>, // Extremal fallback (`Some(true)` = max, `Some(false)` = min) for unbound reads.
}

impl<F> terminal_semantics::substitution::clauses::ClauseBindings for ReadAwareBindings<'_, F>
where
    F: Fn(ValueId) -> Option<ScalarTerm>,
{
    type Error = &'static str;

    fn value(&mut self, id: ValueId, expected: ScalarType) -> Result<ScalarTerm, Self::Error> {
        let literal = (self.values)(id).ok_or("scalar value is unavailable")?;
        if literal.scalar_type() != expected {
            return Err("scalar actual has another carrier");
        }
        match literal {
            ScalarTerm::Boolean(_) => Ok(literal),
            semantic_vocabulary::scalar_integer_literal!()
                if expected.as_integer().is_some_and(|ty| ty.bits().is_some())
                    && literal.validate().is_ok() =>
            {
                Ok(literal)
            }
            semantic_vocabulary::ScalarTerm::DeclarationApplication { .. }
            | semantic_vocabulary::ScalarTerm::Application { .. }
            | semantic_vocabulary::ScalarTerm::StructuralRead { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatLiteral(_)
            | semantic_vocabulary::ScalarTerm::Value { .. }
            | semantic_vocabulary::ScalarTerm::BooleanField { .. }
            | semantic_vocabulary::ScalarTerm::IntegerField { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatField { .. }
            | semantic_vocabulary::ScalarTerm::ViewExtent { .. }
            | semantic_vocabulary::ScalarTerm::BooleanNot { .. }
            | semantic_vocabulary::ScalarTerm::BooleanEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerLessThan { .. }
            | semantic_vocabulary::ScalarTerm::IntegerLessOrEqual { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseAnd { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseNot { .. }
            | semantic_vocabulary::ScalarTerm::IntegerWiden { .. }
            | semantic_vocabulary::ScalarTerm::IntegerExactCast { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseOr { .. }
            | semantic_vocabulary::ScalarTerm::IntegerBitwiseXor { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftLeft { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerShiftRight { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerShiftLeft { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerShiftRight { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::ExactIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerDivide { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerRemainder { .. }
            | semantic_vocabulary::ScalarTerm::Integer { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerAdd { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerSubtract { .. }
            | semantic_vocabulary::ScalarTerm::WrappingIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::SaturatingIntegerMultiply { .. }
            | semantic_vocabulary::ScalarTerm::ByteSequencePredicate { .. }
            | semantic_vocabulary::ScalarTerm::WideInteger { .. }
            | semantic_vocabulary::ScalarTerm::IeeeFloatBits { .. } => {
                Err("scalar actual has no valid closed literal")
            }
        }
    }

    fn field(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: semantic_vocabulary::PlaceId,
        _path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        Err("scalar predicate has no storage observation")
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: semantic_vocabulary::PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err("no entry storage assignment");
        }
        let resolved_path =
            resolve_closed_read_path(path).ok_or("unresolved structural read path")?;
        if let Some(lit) = find_read_value(self.reads, root, &resolved_path, value_type) {
            return Ok(lit);
        }
        if let Some(upper) = self.default_read_upper
            && let Some(lit) = scalar_type_extremal(value_type, upper)
        {
            return Ok(lit);
        }
        Err("structural read value unavailable")
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: semantic_vocabulary::PlaceId,
        _path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _case: semantic_vocabulary::StructuralCaseId,
    ) -> Result<terminal_semantics::substitution::clauses::CaseAnswer, Self::Error> {
        Err("scalar predicate has no case observation")
    }
}
