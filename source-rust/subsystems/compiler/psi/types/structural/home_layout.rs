// Compact zero-sentinel home-layout eligibility for two-case sums (`wiki/spec/layouts/plans.md#home-layout-realization`).
//
// A two-case sum with a payload-free first case and a single provably nonzero
// fixed-width integer payload in its second case may encode case 0 as zero and
// case 1 as the payload itself. Every producer and consumer shares this single
// predicate so size queries, recasts, interpreter value images, and native
// code generation always agree.

use super::{
    StructuralFieldDeclaration, StructuralFieldType, StructuralTypeDeclaration, StructuralTypeShape,
};
use crate::StructuralRecordStorage;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerCarrier, IntegerSign, IntegerType, IntegerValue,
    Proposition, ScalarReadProjection, ScalarRefinement, ScalarTerm, ScalarType, StructuralCaseId,
    StructuralTypeId, ValueId,
};

// Caps single-field wrapper peeling and sizes the stack-allocated path/visited buffers
// so wrapper traversal never heap-allocates and cyclic types cannot loop.
const MAX_WRAPPER_DEPTH: usize = 8;

/// Proven zero-sentinel encoding metadata for a two-case sum.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ZeroSentinelSumInfo {
    /// Fixed-width integer scalar carrying both the discriminant and case 1's payload.
    pub integer_type: IntegerType,
    /// True only when every nonzero bit pattern of `integer_type` is valid for
    /// case 1 and neither the sum nor any wrapper adds further restrictions or
    /// linear claims (so every bit pattern of the storage is a valid sum value).
    pub total: bool,
}

/// Returns whether `declaration` uses compact zero-sentinel encoding.
#[cfg(test)]
fn sum_uses_zero_sentinel<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    declaration: &StructuralTypeDeclaration,
) -> bool {
    sum_zero_sentinel_info(types, declaration).is_some()
}

pub fn sum_uses_zero_sentinel_by<'types>(
    find: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    declaration: &StructuralTypeDeclaration,
) -> bool {
    sum_zero_sentinel_info_by(&find, declaration).is_some()
}

pub fn sum_zero_sentinel_total_integer_by<'types>(
    find: impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    declaration: &StructuralTypeDeclaration,
) -> Option<IntegerType> {
    sum_zero_sentinel_info_by(&find, declaration)
        .filter(|info| info.total)
        .map(|info| info.integer_type)
}

/// Inspect `declaration` and return its zero-sentinel encoding info when
/// encoding disjointness is statically proved by the declaration's types and
/// `requires` clauses.
pub fn sum_zero_sentinel_info<'types>(
    types: impl Iterator<Item = &'types StructuralTypeDeclaration> + Clone,
    declaration: &StructuralTypeDeclaration,
) -> Option<ZeroSentinelSumInfo> {
    sum_zero_sentinel_info_by(
        &|id| {
            let mut matches = types.clone().filter(|decl| decl.id == id);
            let found = matches.next()?;
            matches.next().is_none().then_some(found)
        },
        declaration,
    )
}

struct WrapperSegments {
    segments: [CanonicalStructuralPathSegment; MAX_WRAPPER_DEPTH + 2],
    len: usize,
}

impl WrapperSegments {
    const fn new(case: StructuralCaseId, field: semantic_vocabulary::StructuralFieldId) -> Self {
        let mut segments = [CanonicalStructuralPathSegment::Referent; MAX_WRAPPER_DEPTH + 2];
        segments[0] = CanonicalStructuralPathSegment::Case(case);
        segments[1] = CanonicalStructuralPathSegment::Field(field);
        Self { segments, len: 2 }
    }

    fn as_slice(&self) -> &[CanonicalStructuralPathSegment] {
        &self.segments[..self.len]
    }

    fn push(&mut self, segment: CanonicalStructuralPathSegment) {
        self.segments[self.len] = segment;
        self.len += 1;
    }

    fn pop(&mut self) {
        self.len -= 1;
    }
}

struct WrapperVisitedBuf {
    ids: [StructuralTypeId; MAX_WRAPPER_DEPTH + 1],
    len: usize,
}

impl WrapperVisitedBuf {
    const fn new(root: StructuralTypeId) -> Self {
        Self {
            ids: [root; MAX_WRAPPER_DEPTH + 1],
            len: 1,
        }
    }

    const fn len(&self) -> usize {
        self.len
    }

    fn contains(&self, id: &StructuralTypeId) -> bool {
        self.ids[..self.len].contains(id)
    }

    fn push(&mut self, id: StructuralTypeId) {
        self.ids[self.len] = id;
        self.len += 1;
    }

    fn pop(&mut self) {
        self.len -= 1;
    }
}

pub fn sum_zero_sentinel_info_by<'types>(
    find: &impl Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
    declaration: &StructuralTypeDeclaration,
) -> Option<ZeroSentinelSumInfo> {
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return None;
    };
    let [empty_case, payload_case] = cases.as_slice() else {
        return None;
    };
    if empty_case
        .fields
        .iter()
        .any(|field| !field.relevance.is_erased())
    {
        return None;
    }
    let mut live_payload_fields = payload_case
        .fields
        .iter()
        .filter(|field| !field.relevance.is_erased());
    let payload_field = live_payload_fields.next()?;
    if live_payload_fields.next().is_some() {
        return None;
    }
    let mut sum_segments = WrapperSegments::new(payload_case.id, payload_field.id);
    let mut visited = WrapperVisitedBuf::new(declaration.id);
    let mut info = field_nonzero_info(
        find,
        payload_field,
        &declaration.requires,
        payload_case.id,
        &mut sum_segments,
        &mut visited,
    )?;
    if declaration.owns_linear_claim || declaration.scalar_restriction.is_some() {
        info.total = false;
    }
    Some(info)
}

// Share the recursive wrapper checks across declaration lookup implementations.
fn field_nonzero_info<
    'types,
    F: Fn(StructuralTypeId) -> Option<&'types StructuralTypeDeclaration>,
>(
    find: &F,
    field: &StructuralFieldDeclaration,
    sum_requires: &[Proposition],
    payload_case: StructuralCaseId,
    sum_path: &mut WrapperSegments,
    visited: &mut WrapperVisitedBuf,
) -> Option<ZeroSentinelSumInfo> {
    if field.storage.is_some() {
        return None;
    }
    match &field.field_type {
        StructuralFieldType::BoundedInteger(bounded) => {
            let integer_type = bounded.integer_type();
            if !is_fixed_native_integer(integer_type) {
                return None;
            }
            let zero = zero_value(integer_type);
            if bounded.contains(zero) {
                return None;
            }
            let total = sum_requires.is_empty() && bounded_covers_all_nonzero(bounded);
            Some(ZeroSentinelSumInfo {
                integer_type,
                total,
            })
        }
        StructuralFieldType::RefinedScalar(refinement) => {
            let integer_type = refinement.carrier().as_integer()?;
            if !is_fixed_native_integer(integer_type) {
                return None;
            }
            let target = Target::Value(ScalarRefinement::SUBJECT);
            if !proposition_proves_nonzero(refinement.predicate(), &target, None) {
                return None;
            }
            let total = sum_requires.is_empty()
                && proposition_is_exact_nonzero(
                    refinement.predicate(),
                    &target,
                    integer_type,
                    None,
                );
            Some(ZeroSentinelSumInfo {
                integer_type,
                total,
            })
        }
        StructuralFieldType::Scalar(ScalarType::Integer(integer_type)) => {
            let integer_type = *integer_type;
            if !is_fixed_native_integer(integer_type) {
                return None;
            }
            let target = Target::Path(sum_path.as_slice());
            if !sum_requires
                .iter()
                .any(|clause| proposition_proves_nonzero(clause, &target, Some(payload_case)))
            {
                return None;
            }
            let total = sum_requires.len() == 1
                && proposition_is_exact_nonzero(
                    &sum_requires[0],
                    &target,
                    integer_type,
                    Some(payload_case),
                );
            Some(ZeroSentinelSumInfo {
                integer_type,
                total,
            })
        }
        StructuralFieldType::Structural(child_id) => {
            if visited.len() > MAX_WRAPPER_DEPTH || visited.contains(child_id) {
                return None;
            }
            let child = find(*child_id)?;
            let StructuralTypeShape::Record { fields, storage } = &child.shape else {
                return None;
            };
            // Explicit authored record layouts (e.g. C ABI / custom FixedLayout)
            // commit their own geometry and cannot be assumed to be a bare scalar.
            if !matches!(
                storage,
                StructuralRecordStorage::Packed | StructuralRecordStorage::FiniteFamily
            ) {
                return None;
            }
            let mut live_fields = fields.iter().filter(|field| !field.relevance.is_erased());
            let inner = live_fields.next()?;
            if live_fields.next().is_some() || inner.storage.is_some() {
                return None;
            }
            visited.push(*child_id);
            sum_path.push(CanonicalStructuralPathSegment::Field(inner.id));
            let result = match &inner.field_type {
                StructuralFieldType::Scalar(ScalarType::Integer(integer_type))
                    if is_fixed_native_integer(*integer_type) =>
                {
                    let integer_type = *integer_type;
                    let inner_path = [CanonicalStructuralPathSegment::Field(inner.id)];
                    let inner_target = Target::Path(&inner_path);
                    let sum_target = Target::Path(sum_path.as_slice());
                    let proved = child
                        .requires
                        .iter()
                        .any(|clause| proposition_proves_nonzero(clause, &inner_target, None))
                        || sum_requires.iter().any(|clause| {
                            proposition_proves_nonzero(clause, &sum_target, Some(payload_case))
                        });
                    if !proved {
                        None
                    } else {
                        let exact_child = child.requires.len() == 1
                            && sum_requires.is_empty()
                            && proposition_is_exact_nonzero(
                                &child.requires[0],
                                &inner_target,
                                integer_type,
                                None,
                            );
                        let exact_sum = child.requires.is_empty()
                            && sum_requires.len() == 1
                            && proposition_is_exact_nonzero(
                                &sum_requires[0],
                                &sum_target,
                                integer_type,
                                Some(payload_case),
                            );
                        let total = !child.owns_linear_claim
                            && child.scalar_restriction.is_none()
                            && (exact_child || exact_sum);
                        Some(ZeroSentinelSumInfo {
                            integer_type,
                            total,
                        })
                    }
                }
                StructuralFieldType::Scalar(_)
                | StructuralFieldType::Atomic(_)
                | StructuralFieldType::AtomicBoundedInteger(_)
                | StructuralFieldType::BoundedInteger(_)
                | StructuralFieldType::RefinedScalar(_)
                | StructuralFieldType::IeeeFloat(_)
                | StructuralFieldType::ByteSequence(_)
                | StructuralFieldType::PredicateByteSequence { .. }
                | StructuralFieldType::Structural(_)
                | StructuralFieldType::Erased { .. } => {
                    let mut nested = field_nonzero_info(
                        find,
                        inner,
                        sum_requires,
                        payload_case,
                        sum_path,
                        visited,
                    )?;
                    if child.owns_linear_claim
                        || child.scalar_restriction.is_some()
                        || !child.requires.is_empty()
                    {
                        nested.total = false;
                    }
                    Some(nested)
                }
            };
            sum_path.pop();
            visited.pop();
            result
        }
        StructuralFieldType::Scalar(_)
        | StructuralFieldType::Atomic(_)
        | StructuralFieldType::AtomicBoundedInteger(_)
        | StructuralFieldType::IeeeFloat(_)
        | StructuralFieldType::ByteSequence(_)
        | StructuralFieldType::PredicateByteSequence { .. }
        | StructuralFieldType::Erased { .. } => None,
    }
}

const fn is_fixed_native_integer(integer_type: IntegerType) -> bool {
    matches!(integer_type.carrier(), IntegerCarrier::Fixed)
        && !integer_type.is_address()
        && matches!(integer_type.bits(), Some(8 | 16 | 32 | 64))
}

const fn zero_value(integer_type: IntegerType) -> IntegerValue {
    match integer_type.sign() {
        IntegerSign::Unsigned => IntegerValue::Unsigned(0),
        IntegerSign::Signed => IntegerValue::Signed(0),
    }
}

const fn bounded_covers_all_nonzero(bounded: &semantic_vocabulary::BoundedIntegerType) -> bool {
    let integer_type = bounded.integer_type();
    if !matches!(integer_type.sign(), IntegerSign::Unsigned) {
        return false;
    }
    let Some(bits) = integer_type.bits() else {
        return false;
    };
    let max = if bits == 64 {
        u64::MAX as u128
    } else {
        (1_u128 << bits) - 1
    };
    matches!(bounded.minimum(), IntegerValue::Unsigned(1))
        && matches!(bounded.maximum(), IntegerValue::Unsigned(v) if v == max)
}

enum Target<'a> {
    Value(ValueId),
    Path(&'a [CanonicalStructuralPathSegment]),
}

impl Target<'_> {
    // Declaration `requires` clauses always bind `self` to place 1.
    fn matches_scalar(&self, term: &ScalarTerm) -> bool {
        match (self, term) {
            (Target::Value(expected), ScalarTerm::Value { id, .. }) => id == expected,
            (
                Target::Path(expected),
                ScalarTerm::IntegerField {
                    root, path, ..
                },
            ) => root.get() == 1 && path.as_slice() == *expected,
            (
                Target::Path(expected),
                ScalarTerm::StructuralRead { root, path, .. },
            ) => {
                root.get() == 1
                    && path.len() == expected.len()
                    && path
                        .iter()
                        .zip(*expected)
                        .all(|(segment, expected_segment)| {
                            matches!(segment, ScalarReadProjection::Static(actual) if actual == expected_segment)
                        })
            }
            _ => false,
        }
    }

    fn matches_math(&self, term: &semantic_vocabulary::IntegerMathTerm) -> bool {
        matches!(term, semantic_vocabulary::IntegerMathTerm::Embed(inner) if self.matches_scalar(inner))
    }
}

fn scalar_constant_signum(term: &ScalarTerm) -> Option<i8> {
    let ScalarTerm::Integer { value, .. } = term else {
        return None;
    };
    Some(match *value {
        IntegerValue::Unsigned(0) | IntegerValue::Signed(0) => 0,
        IntegerValue::Unsigned(_) => 1,
        IntegerValue::Signed(v) if v > 0 => 1,
        IntegerValue::Signed(_) => -1,
    })
}

fn math_constant_signum(term: &semantic_vocabulary::IntegerMathTerm) -> Option<i8> {
    let semantic_vocabulary::IntegerMathTerm::IntegerLiteral(literal) = term else {
        return None;
    };
    if literal.magnitude() == 0 {
        Some(0)
    } else if literal.negative() {
        Some(-1)
    } else {
        Some(1)
    }
}

fn is_case_membership(prop: &Proposition, case: StructuralCaseId) -> bool {
    matches!(
        prop,
        Proposition::StructuralCaseMembership { subject, case: actual }
            if *actual == case && subject.root().get() == 1 && subject.path().is_empty()
    )
}

/// Sound check that `prop` entails `target != 0` (when `case_guard` holds, if present).
fn proposition_proves_nonzero(
    prop: &Proposition,
    target: &Target<'_>,
    case_guard: Option<StructuralCaseId>,
) -> bool {
    match prop {
        Proposition::Conjunction(parts) => parts
            .iter()
            .any(|part| proposition_proves_nonzero(part, target, case_guard)),
        Proposition::Disjunction(parts) => {
            !parts.is_empty()
                && parts
                    .iter()
                    .all(|part| proposition_proves_nonzero(part, target, case_guard))
        }
        Proposition::Implication {
            premise,
            conclusion,
        } => {
            if let Some(case) = case_guard
                && is_case_membership(premise, case)
            {
                return proposition_proves_nonzero(conclusion, target, None);
            }
            matches!(conclusion.as_ref(), Proposition::Falsehood)
                && is_equality_to_zero(premise, target)
        }
        Proposition::LessThan(left, right) => {
            (target.matches_scalar(left)
                && scalar_constant_signum(right).is_some_and(|sign| sign <= 0))
                || (target.matches_scalar(right)
                    && scalar_constant_signum(left).is_some_and(|sign| sign >= 0))
        }
        Proposition::LessOrEqual(left, right) => {
            (target.matches_scalar(left) && scalar_constant_signum(right) == Some(-1))
                || (target.matches_scalar(right) && scalar_constant_signum(left) == Some(1))
        }
        Proposition::Equal(left, right) => {
            (target.matches_scalar(left)
                && scalar_constant_signum(right).is_some_and(|sign| sign != 0))
                || (target.matches_scalar(right)
                    && scalar_constant_signum(left).is_some_and(|sign| sign != 0))
        }
        Proposition::IntegerMathLessThan(left, right) => {
            (target.matches_math(left) && math_constant_signum(right).is_some_and(|sign| sign <= 0))
                || (target.matches_math(right)
                    && math_constant_signum(left).is_some_and(|sign| sign >= 0))
        }
        Proposition::IntegerMathLessOrEqual(left, right) => {
            (target.matches_math(left) && math_constant_signum(right) == Some(-1))
                || (target.matches_math(right) && math_constant_signum(left) == Some(1))
        }
        Proposition::IntegerMathEqual(left, right) => {
            (target.matches_math(left) && math_constant_signum(right).is_some_and(|sign| sign != 0))
                || (target.matches_math(right)
                    && math_constant_signum(left).is_some_and(|sign| sign != 0))
        }
        Proposition::Truth
        | Proposition::Falsehood
        | Proposition::Atom(_)
        | Proposition::CpuSupports(_)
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

fn is_equality_to_zero(prop: &Proposition, target: &Target<'_>) -> bool {
    if let Proposition::Equal(left, right) = prop {
        (target.matches_scalar(left) && scalar_constant_signum(right) == Some(0))
            || (target.matches_scalar(right) && scalar_constant_signum(left) == Some(0))
    } else if let Proposition::IntegerMathEqual(left, right) = prop {
        (target.matches_math(left) && math_constant_signum(right) == Some(0))
            || (target.matches_math(right) && math_constant_signum(left) == Some(0))
    } else {
        false
    }
}

/// True only when `prop` is logically equivalent to `target != 0` over
/// `integer_type` (i.e. accepts every nonzero bit pattern and rejects only 0).
fn proposition_is_exact_nonzero(
    prop: &Proposition,
    target: &Target<'_>,
    integer_type: IntegerType,
    case_guard: Option<StructuralCaseId>,
) -> bool {
    if let Proposition::Implication {
        premise,
        conclusion,
    } = prop
    {
        if let Some(case) = case_guard
            && is_case_membership(premise, case)
        {
            return proposition_is_exact_nonzero(conclusion, target, integer_type, None);
        }
        matches!(conclusion.as_ref(), Proposition::Falsehood)
            && is_equality_to_zero(premise, target)
    } else if let Proposition::Disjunction(parts) = prop
        && parts.len() == 2
    {
        let lt_zero = |p: &Proposition| {
            if let Proposition::LessThan(l, r) = p {
                target.matches_scalar(l) && scalar_constant_signum(r) == Some(0)
            } else if let Proposition::IntegerMathLessThan(l, r) = p {
                target.matches_math(l) && math_constant_signum(r) == Some(0)
            } else {
                false
            }
        };
        let gt_zero = |p: &Proposition| {
            if let Proposition::LessThan(l, r) = p {
                target.matches_scalar(r) && scalar_constant_signum(l) == Some(0)
            } else if let Proposition::IntegerMathLessThan(l, r) = p {
                target.matches_math(r) && math_constant_signum(l) == Some(0)
            } else {
                false
            }
        };
        (lt_zero(&parts[0]) && gt_zero(&parts[1])) || (gt_zero(&parts[0]) && lt_zero(&parts[1]))
    } else if let Proposition::LessThan(left, right) = prop
        && integer_type.sign() == IntegerSign::Unsigned
    {
        // For unsigned integers, `0 < x` and `1 <= x` are equivalent to `x != 0`.
        target.matches_scalar(right) && scalar_constant_signum(left) == Some(0)
    } else if let Proposition::LessOrEqual(left, right) = prop
        && integer_type.sign() == IntegerSign::Unsigned
    {
        target.matches_scalar(right)
            && matches!(
                left,
                ScalarTerm::Integer {
                    value: IntegerValue::Unsigned(1),
                    ..
                }
            )
    } else if let Proposition::IntegerMathLessThan(left, right) = prop
        && integer_type.sign() == IntegerSign::Unsigned
    {
        target.matches_math(right) && math_constant_signum(left) == Some(0)
    } else {
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        BindingRelevance, StructuralCaseDeclaration, StructuralMultiplicity, TerminalIdentityIndex,
    };
    use semantic_vocabulary::{PlaceId, StructuralFieldId};

    fn u32_type() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 32).unwrap()
    }

    fn i32_type() -> IntegerType {
        IntegerType::new(IntegerSign::Signed, 32).unwrap()
    }

    fn field(id: u64, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: BindingRelevance::Relevant,
            field_type,
            storage: None,
        }
    }

    fn decl(
        id: u64,
        shape: StructuralTypeShape,
        requires: Vec<Proposition>,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            nominal_cleanup: None,
            shape,
            has_erased_lifetimes: false,
            scalar_restriction: None,
            requires,
        }
    }

    fn case(id: u64, fields: Vec<StructuralFieldDeclaration>) -> StructuralCaseDeclaration {
        StructuralCaseDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            id: StructuralCaseId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            fields,
        }
    }

    fn field_term(field_id: u64, scalar_type: IntegerType) -> ScalarTerm {
        ScalarTerm::IntegerField {
            version: semantic_vocabulary::ContentPlaceVersion::Current,
            root: PlaceId::new(1).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(field_id).unwrap(),
            )],
            scalar_type,
        }
    }

    fn const_u32(value: u32) -> ScalarTerm {
        ScalarTerm::Integer {
            scalar_type: u32_type(),
            value: IntegerValue::Unsigned(u128::from(value)),
        }
    }

    #[test]
    fn nonzero_wrapper_sum_is_eligible_and_total() {
        let nonzero = decl(
            1,
            StructuralTypeShape::Record {
                fields: vec![field(
                    1,
                    StructuralFieldType::Scalar(ScalarType::Integer(u32_type())),
                )],
                storage: StructuralRecordStorage::Packed,
            },
            vec![Proposition::Disjunction(vec![
                Proposition::LessThan(field_term(1, u32_type()), const_u32(0)),
                Proposition::LessThan(const_u32(0), field_term(1, u32_type())),
            ])],
        );
        let opt = decl(
            2,
            StructuralTypeShape::Sum {
                cases: vec![
                    case(1, vec![]),
                    case(
                        2,
                        vec![field(2, StructuralFieldType::Structural(nonzero.id))],
                    ),
                ],
            },
            vec![],
        );
        let types = [nonzero, opt];
        let info = sum_zero_sentinel_info(types.iter(), &types[1]).expect("eligible");
        assert_eq!(info.integer_type, u32_type());
        assert!(info.total);
    }

    #[test]
    fn restricted_nonzero_wrapper_is_eligible_but_not_total() {
        let at_least_five = decl(
            1,
            StructuralTypeShape::Record {
                fields: vec![field(
                    1,
                    StructuralFieldType::Scalar(ScalarType::Integer(u32_type())),
                )],
                storage: StructuralRecordStorage::Packed,
            },
            vec![Proposition::LessOrEqual(
                const_u32(5),
                field_term(1, u32_type()),
            )],
        );
        let opt = decl(
            2,
            StructuralTypeShape::Sum {
                cases: vec![
                    case(1, vec![]),
                    case(
                        2,
                        vec![field(2, StructuralFieldType::Structural(at_least_five.id))],
                    ),
                ],
            },
            vec![],
        );
        let types = [at_least_five, opt];
        let info = sum_zero_sentinel_info(types.iter(), &types[1]).expect("eligible");
        assert_eq!(info.integer_type, u32_type());
        assert!(!info.total);
    }

    #[test]
    fn zero_valid_and_unproved_payloads_are_not_eligible() {
        let plain_opt = decl(
            1,
            StructuralTypeShape::Sum {
                cases: vec![
                    case(1, vec![]),
                    case(
                        2,
                        vec![field(
                            1,
                            StructuralFieldType::Scalar(ScalarType::Integer(u32_type())),
                        )],
                    ),
                ],
            },
            vec![],
        );
        assert!(!sum_uses_zero_sentinel(
            [&plain_opt].into_iter(),
            &plain_opt
        ));

        let non_negative = decl(
            2,
            StructuralTypeShape::Record {
                fields: vec![field(
                    1,
                    StructuralFieldType::Scalar(ScalarType::Integer(i32_type())),
                )],
                storage: StructuralRecordStorage::Packed,
            },
            vec![Proposition::LessOrEqual(
                ScalarTerm::Integer {
                    scalar_type: i32_type(),
                    value: IntegerValue::Signed(0),
                },
                field_term(1, i32_type()),
            )],
        );
        let opt_non_neg = decl(
            3,
            StructuralTypeShape::Sum {
                cases: vec![
                    case(1, vec![]),
                    case(
                        2,
                        vec![field(2, StructuralFieldType::Structural(non_negative.id))],
                    ),
                ],
            },
            vec![],
        );
        let types = [non_negative, opt_non_neg];
        assert!(!sum_uses_zero_sentinel(types.iter(), &types[1]));
    }

    #[test]
    fn sum_zero_sentinel_info_rejects_duplicate_wrapper_type_ids() {
        let nonzero_wrapper = decl(
            2,
            StructuralTypeShape::Record {
                fields: vec![field(
                    1,
                    StructuralFieldType::Scalar(ScalarType::Integer(u32_type())),
                )],
                storage: StructuralRecordStorage::Packed,
            },
            vec![Proposition::LessThan(
                const_u32(0),
                field_term(1, u32_type()),
            )],
        );
        let conflicting_wrapper = decl(
            2,
            StructuralTypeShape::Record {
                fields: vec![field(
                    1,
                    StructuralFieldType::Scalar(ScalarType::Integer(u32_type())),
                )],
                storage: StructuralRecordStorage::Packed,
            },
            vec![],
        );
        let option_sum = decl(
            3,
            StructuralTypeShape::Sum {
                cases: vec![
                    case(1, vec![]),
                    case(
                        2,
                        vec![field(
                            2,
                            StructuralFieldType::Structural(nonzero_wrapper.id),
                        )],
                    ),
                ],
            },
            vec![],
        );
        let unique = [nonzero_wrapper.clone(), option_sum.clone()];
        assert!(sum_zero_sentinel_info(unique.iter(), &unique[1]).is_some());

        let duplicated = [nonzero_wrapper, conflicting_wrapper, option_sum];
        assert!(sum_zero_sentinel_info(duplicated.iter(), &duplicated[2]).is_none());
    }
}
