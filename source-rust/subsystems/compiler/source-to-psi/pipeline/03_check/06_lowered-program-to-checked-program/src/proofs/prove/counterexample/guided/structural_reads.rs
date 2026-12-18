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
                let (ty, val) = index_term
                    .integer_value()
                    .or_else(|| known_scalar_literal_with(index_term, values)?.integer_value())?;
                resolved.push(ResolvedReadSegment::Index(ty, val));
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
                let (ty, val) = index_term.integer_value()?;
                resolved.push(ResolvedReadSegment::Index(ty, val));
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
        .map(|(_, val)| val.clone())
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
        _ => term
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
        Proposition::Equal(a, b) | Proposition::LessThan(a, b) | Proposition::LessOrEqual(a, b) => {
            term_has_structural_read(a) || term_has_structural_read(b)
        }
        _ => false,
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
            _ => Err("scalar actual has no valid closed literal"),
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
        root: semantic_vocabulary::PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let resolved_path =
            resolve_closed_read_path(path).ok_or("unresolved structural read path")?;
        if let Some(lit) = find_read_value(self.reads, root, &resolved_path, ty) {
            return Ok(lit);
        }
        if let Some(upper) = self.default_read_upper
            && let Some(lit) = scalar_type_extremal(ty, upper)
        {
            return Ok(lit);
        }
        Err("structural read value unavailable")
    }

    fn case(
        &mut self,
        _root: semantic_vocabulary::PlaceId,
        _path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _case: semantic_vocabulary::StructuralCaseId,
    ) -> Result<terminal_semantics::substitution::clauses::CaseAnswer, Self::Error> {
        Err("scalar predicate has no case observation")
    }
}
