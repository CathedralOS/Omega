#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

//! Lowers external Chi contract propositions (`ChiPropKind`), scalar contract
//! terms (`ChiTermKind`), and termination rankings (`ChiRanking`) into
//! canonical `semantic_vocabulary::{Proposition, ScalarTerm}` and
//! `chi_internal::body::Ranking`.

use std::sync::Arc;

use chi::{
    ChiCompareOp, ChiModuleView, ChiOrigin, ChiPropId, ChiPropKind, ChiRanking, ChiScalarType,
    ChiTermBinaryOp, ChiTermId, ChiTermKind,
};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, IeeeFloatComparisonKind, IntegerType,
    IntegerValue, PlaceId, Proposition, ScalarTerm, ScalarType, ValueId,
};

use super::origins::ChiOriginTable;
use super::types::{
    ExternalTypeContext, ExternalTypeId, LoweredTypeKind, u64_integer_type, u64_scalar_type,
};
use crate::body::{Expression, ExpressionKind, Ranking, Signature, Strict, ValueType};

/// Formal binding info needed to lower contract terms and ranking expressions.
#[derive(Debug, Clone)]
pub(crate) struct FormalContractInfo {
    pub param_types: Box<[ExternalTypeId]>,
    pub formal_values: Box<[Option<ValueId>]>,
    pub formal_places: Box<[Option<PlaceId>]>,
    pub result_type: ExternalTypeId,
    pub result_value: Option<ValueId>,
    pub result_place: Option<PlaceId>,
}

impl FormalContractInfo {
    pub(crate) fn from_signature(
        signature: &Signature,
        param_types: Vec<ExternalTypeId>,
        result_type: ExternalTypeId,
    ) -> Self {
        let formal_values = signature.formal_values();
        let mut next_place = 1u64;
        let mut formal_places = Vec::with_capacity(signature.parameters.len());
        for position in 0..signature.parameters.len() {
            if signature.is_place(position) {
                formal_places.push(PlaceId::new(next_place));
                next_place += 1;
            } else {
                formal_places.push(None);
            }
        }
        let scalar_formal_count = formal_values.iter().filter(|entry| entry.is_some()).count();
        let result_value = if signature.result.and_then(ValueType::declared).is_some() {
            ValueId::new(scalar_formal_count as u64 + 1)
        } else {
            None
        };
        let result_place = signature.structural_result_place();
        Self {
            param_types: param_types.into_boxed_slice(),
            formal_values: formal_values.into_boxed_slice(),
            formal_places: formal_places.into_boxed_slice(),
            result_type,
            result_value,
            result_place,
        }
    }
}

/// Scope of a contract proposition (`requires` vs `ensures`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum ClauseScope {
    Requires,
    Ensures,
}

/// Intermediate lowered contract term: either a concrete `ScalarTerm`, a
/// structural place path (used by `SliceLength` and `Field`), or an untyped
/// integer constant waiting for its peer's integer carrier.
#[derive(Debug, Clone)]
enum LoweredTerm {
    Scalar(ScalarTerm),
    PendingInt(i128),
    Place {
        root: PlaceId,
        path: Vec<CanonicalStructuralPathSegment>,
        place_type: ExternalTypeId,
        version: ContentPlaceVersion,
    },
}

pub(crate) fn lower_proposition(
    prop_id: ChiPropId,
    scope: ClauseScope,
    view: ChiModuleView<'_>,
    types: &ExternalTypeContext,
    formals: &FormalContractInfo,
) -> Result<Proposition, String> {
    lower_proposition_polarity(prop_id, false, scope, view, types, formals)
}

fn lower_proposition_polarity(
    prop_id: ChiPropId,
    negated: bool,
    scope: ClauseScope,
    view: ChiModuleView<'_>,
    types: &ExternalTypeContext,
    formals: &FormalContractInfo,
) -> Result<Proposition, String> {
    let prop = view
        .get_prop(prop_id)
        .ok_or_else(|| format!("invalid ChiPropId({})", prop_id.raw()))?;
    match prop {
        ChiPropKind::BoolConst(value) => {
            let effective = if negated { !value } else { value };
            Ok(if effective {
                Proposition::Truth
            } else {
                Proposition::Falsehood
            })
        }
        ChiPropKind::Not(inner) => {
            lower_proposition_polarity(inner, !negated, scope, view, types, formals)
        }
        ChiPropKind::And { left, right } => {
            if negated {
                // De Morgan: !(A && B) == (!A || !B)
                let left_prop =
                    lower_proposition_polarity(left, true, scope, view, types, formals)?;
                let right_prop =
                    lower_proposition_polarity(right, true, scope, view, types, formals)?;
                terminal_codec::contract_forms::disjunction(vec![left_prop, right_prop])
            } else {
                let left_prop =
                    lower_proposition_polarity(left, false, scope, view, types, formals)?;
                let right_prop =
                    lower_proposition_polarity(right, false, scope, view, types, formals)?;
                terminal_codec::contract_forms::conjunction(vec![left_prop, right_prop])
            }
        }
        ChiPropKind::Or { left, right } => {
            if negated {
                // De Morgan: !(A || B) == (!A && !B)
                let left_prop =
                    lower_proposition_polarity(left, true, scope, view, types, formals)?;
                let right_prop =
                    lower_proposition_polarity(right, true, scope, view, types, formals)?;
                terminal_codec::contract_forms::conjunction(vec![left_prop, right_prop])
            } else {
                let left_prop =
                    lower_proposition_polarity(left, false, scope, view, types, formals)?;
                let right_prop =
                    lower_proposition_polarity(right, false, scope, view, types, formals)?;
                terminal_codec::contract_forms::disjunction(vec![left_prop, right_prop])
            }
        }
        ChiPropKind::Implies {
            premise,
            conclusion,
        } => {
            if negated {
                // !(A => B) == (A && !B)
                let premise_prop =
                    lower_proposition_polarity(premise, false, scope, view, types, formals)?;
                let conclusion_prop =
                    lower_proposition_polarity(conclusion, true, scope, view, types, formals)?;
                terminal_codec::contract_forms::conjunction(vec![premise_prop, conclusion_prop])
            } else {
                let premise_prop =
                    lower_proposition_polarity(premise, false, scope, view, types, formals)?;
                let conclusion_prop =
                    lower_proposition_polarity(conclusion, false, scope, view, types, formals)?;
                Ok(Proposition::Implication {
                    premise: Box::new(premise_prop),
                    conclusion: Box::new(conclusion_prop),
                })
            }
        }
        ChiPropKind::Compare { op, left, right } => {
            let effective_op = if negated { negate_compare(op) } else { op };
            let default_version = match scope {
                ClauseScope::Requires => ContentPlaceVersion::Entry,
                ClauseScope::Ensures => ContentPlaceVersion::Current,
            };
            let left_term = lower_term(left, default_version, view, types, formals)?;
            let right_term = lower_term(right, default_version, view, types, formals)?;
            let (left_scalar, right_scalar) = reconcile_term_pair(left_term, right_term)?;
            build_comparison_proposition(effective_op, left_scalar, right_scalar)
        }
    }
}

const fn negate_compare(op: ChiCompareOp) -> ChiCompareOp {
    match op {
        ChiCompareOp::Eq => ChiCompareOp::Ne,
        ChiCompareOp::Ne => ChiCompareOp::Eq,
        ChiCompareOp::Lt => ChiCompareOp::Ge,
        ChiCompareOp::Le => ChiCompareOp::Gt,
        ChiCompareOp::Gt => ChiCompareOp::Le,
        ChiCompareOp::Ge => ChiCompareOp::Lt,
    }
}

fn build_comparison_proposition(
    op: ChiCompareOp,
    left: ScalarTerm,
    right: ScalarTerm,
) -> Result<Proposition, String> {
    let left_type = left.scalar_type();
    if let ScalarType::IeeeFloat(format) = left_type {
        let (kind, mut lhs, mut rhs) = match op {
            ChiCompareOp::Eq => (IeeeFloatComparisonKind::Equal, left, right),
            ChiCompareOp::Ne => (IeeeFloatComparisonKind::NotEqual, left, right),
            ChiCompareOp::Lt => (IeeeFloatComparisonKind::LessThan, left, right),
            ChiCompareOp::Le => (IeeeFloatComparisonKind::LessOrEqual, left, right),
            ChiCompareOp::Gt => (IeeeFloatComparisonKind::LessThan, right, left),
            ChiCompareOp::Ge => (IeeeFloatComparisonKind::LessOrEqual, right, left),
        };
        if kind.is_symmetric() && lhs > rhs {
            std::mem::swap(&mut lhs, &mut rhs);
        }
        return Ok(Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left: lhs,
            right: rhs,
        });
    }
    if left_type.is_boolean() {
        return match op {
            ChiCompareOp::Eq => terminal_codec::contract_forms::equal(left, right),
            ChiCompareOp::Ne => terminal_codec::contract_forms::equal(
                left,
                ScalarTerm::BooleanNot {
                    operand: Box::new(right),
                },
            ),
            ChiCompareOp::Lt | ChiCompareOp::Le | ChiCompareOp::Gt | ChiCompareOp::Ge => {
                Err("ordering comparison on boolean contract terms is not supported".to_owned())
            }
        };
    }
    match op {
        ChiCompareOp::Eq => terminal_codec::contract_forms::equal(left, right),
        ChiCompareOp::Ne => terminal_codec::contract_forms::disjunction(vec![
            Proposition::LessThan(left.clone(), right.clone()),
            Proposition::LessThan(right, left),
        ]),
        ChiCompareOp::Lt => Ok(Proposition::LessThan(left, right)),
        ChiCompareOp::Le => Ok(Proposition::LessOrEqual(left, right)),
        ChiCompareOp::Gt => Ok(Proposition::LessThan(right, left)),
        ChiCompareOp::Ge => Ok(Proposition::LessOrEqual(right, left)),
    }
}

fn lower_term(
    term_id: ChiTermId,
    version: ContentPlaceVersion,
    view: ChiModuleView<'_>,
    types: &ExternalTypeContext,
    formals: &FormalContractInfo,
) -> Result<LoweredTerm, String> {
    let term = view
        .get_term(term_id)
        .ok_or_else(|| format!("invalid ChiTermId({})", term_id.raw()))?;
    match term {
        ChiTermKind::IntConst(value) => Ok(LoweredTerm::PendingInt(value)),
        ChiTermKind::Param(param_index) => {
            let slot = param_index as usize;
            let param_type = *formals
                .param_types
                .get(slot)
                .ok_or_else(|| format!("out-of-range contract param index {param_index}"))?;
            if let Some(value_id) = formals.formal_values.get(slot).copied().flatten() {
                let LoweredTypeKind::Scalar { scalar_type, .. } = types.kind(param_type) else {
                    return Err(format!(
                        "scalar contract param {param_index} has non-scalar type"
                    ));
                };
                return Ok(LoweredTerm::Scalar(ScalarTerm::value(
                    value_id,
                    scalar_type,
                )));
            }
            let place_id = formals
                .formal_places
                .get(slot)
                .copied()
                .flatten()
                .ok_or_else(|| {
                    format!("contract param {param_index} has neither value nor place")
                })?;
            Ok(LoweredTerm::Place {
                root: place_id,
                path: Vec::new(),
                place_type: types.unwrap_ref(param_type),
                version,
            })
        }
        ChiTermKind::Result => {
            if let Some(value_id) = formals.result_value {
                let LoweredTypeKind::Scalar { scalar_type, .. } = types.kind(formals.result_type)
                else {
                    return Err("scalar contract result has non-scalar type".to_owned());
                };
                return Ok(LoweredTerm::Scalar(ScalarTerm::value(
                    value_id,
                    scalar_type,
                )));
            }
            let place_id = formals
                .result_place
                .ok_or_else(|| "contract `result` term used on Unit machine".to_owned())?;
            Ok(LoweredTerm::Place {
                root: place_id,
                path: Vec::new(),
                place_type: types.unwrap_ref(formals.result_type),
                version: ContentPlaceVersion::Current,
            })
        }
        ChiTermKind::Old(inner) => {
            lower_term(inner, ContentPlaceVersion::Entry, view, types, formals)
        }
        ChiTermKind::SliceLength(inner) => {
            let base = lower_term(inner, version, view, types, formals)?;
            let LoweredTerm::Place {
                root,
                path,
                place_type,
                ..
            } = base
            else {
                return Err("`SliceLength` contract term requires a slice place".to_owned());
            };
            if !matches!(types.kind(place_type), LoweredTypeKind::Slice { .. }) {
                return Err("`SliceLength` contract term target is not a slice".to_owned());
            }
            Ok(LoweredTerm::Scalar(ScalarTerm::ViewExtent {
                root,
                path,
                scalar_type: u64_integer_type(),
            }))
        }
        ChiTermKind::Field { base, field_name } => {
            let field_text = view
                .str_text(field_name)
                .ok_or_else(|| "contract field term has invalid field name".to_owned())?;
            let base_term = lower_term(base, version, view, types, formals)?;
            let LoweredTerm::Place {
                root,
                mut path,
                place_type,
                version: place_version,
            } = base_term
            else {
                return Err(format!(
                    "contract field `.{field_text}` accessed on non-place term"
                ));
            };
            let field_meta = types.field_meta(place_type, field_text)?;
            path.push(CanonicalStructuralPathSegment::Field(field_meta.field_id));
            match types.kind(field_meta.field_type) {
                LoweredTypeKind::Scalar { scalar_type, .. } => {
                    let scalar_term = match scalar_type {
                        ScalarType::Integer(int_type) => ScalarTerm::IntegerField {
                            version: place_version,
                            root,
                            path,
                            scalar_type: int_type,
                        },
                        ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                            version: place_version,
                            root,
                            path,
                            width,
                        },
                        ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                            version: place_version,
                            root,
                            path,
                            format,
                        },
                        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                            return Err(format!(
                                "contract field `.{field_text}` has non-storable scalar carrier"
                            ));
                        }
                    };
                    Ok(LoweredTerm::Scalar(scalar_term))
                }
                LoweredTypeKind::FixedArray { .. }
                | LoweredTypeKind::Slice { .. }
                | LoweredTypeKind::Reference { .. }
                | LoweredTypeKind::LocalNominal { .. }
                | LoweredTypeKind::HostNominal { .. }
                | LoweredTypeKind::PackedVector { .. } => Ok(LoweredTerm::Place {
                    root,
                    path,
                    place_type: types.unwrap_ref(field_meta.field_type),
                    version: place_version,
                }),
                LoweredTypeKind::Unit => {
                    Err(format!("contract field `.{field_text}` cannot be Unit"))
                }
            }
        }
        ChiTermKind::Binary { op, left, right } => {
            let left_term = lower_term(left, version, view, types, formals)?;
            let right_term = lower_term(right, version, view, types, formals)?;
            let (left_scalar, right_scalar) = reconcile_term_pair(left_term, right_term)?;
            let int_type = left_scalar
                .scalar_type()
                .as_integer()
                .ok_or_else(|| "binary contract term requires integer operands".to_owned())?;
            let combined = match op {
                ChiTermBinaryOp::Add => ScalarTerm::ExactIntegerAdd {
                    scalar_type: int_type,
                    left: Box::new(left_scalar),
                    right: Box::new(right_scalar),
                },
                ChiTermBinaryOp::Sub => ScalarTerm::ExactIntegerSubtract {
                    scalar_type: int_type,
                    left: Box::new(left_scalar),
                    right: Box::new(right_scalar),
                },
                ChiTermBinaryOp::Mul => ScalarTerm::ExactIntegerMultiply {
                    scalar_type: int_type,
                    left: Box::new(left_scalar),
                    right: Box::new(right_scalar),
                },
                ChiTermBinaryOp::BitAnd => ScalarTerm::IntegerBitwiseAnd {
                    scalar_type: int_type,
                    left: Box::new(left_scalar),
                    right: Box::new(right_scalar),
                },
                ChiTermBinaryOp::BitOr => ScalarTerm::IntegerBitwiseOr {
                    scalar_type: int_type,
                    left: Box::new(left_scalar),
                    right: Box::new(right_scalar),
                },
                ChiTermBinaryOp::BitXor => ScalarTerm::IntegerBitwiseXor {
                    scalar_type: int_type,
                    left: Box::new(left_scalar),
                    right: Box::new(right_scalar),
                },
                ChiTermBinaryOp::Shl => ScalarTerm::ExactIntegerShiftLeft {
                    value_type: int_type,
                    count_type: int_type,
                    value: Box::new(left_scalar),
                    count: Box::new(right_scalar),
                },
                ChiTermBinaryOp::Shr => ScalarTerm::ExactIntegerShiftRight {
                    value_type: int_type,
                    count_type: int_type,
                    value: Box::new(left_scalar),
                    count: Box::new(right_scalar),
                },
            };
            Ok(LoweredTerm::Scalar(combined))
        }
    }
}

fn materialize_int_const(value: i128, target: IntegerType) -> Result<ScalarTerm, String> {
    let literal = match target.sign() {
        semantic_vocabulary::IntegerSign::Unsigned => {
            if value < 0 {
                return Err(format!(
                    "negative contract constant {value} does not fit unsigned integer carrier"
                ));
            }
            IntegerValue::Unsigned(value as u128)
        }
        semantic_vocabulary::IntegerSign::Signed => IntegerValue::Signed(value),
    };
    Ok(ScalarTerm::Integer {
        scalar_type: target,
        value: literal,
    })
}

fn reconcile_term_pair(
    left: LoweredTerm,
    right: LoweredTerm,
) -> Result<(ScalarTerm, ScalarTerm), String> {
    match (left, right) {
        (LoweredTerm::Scalar(left_s), LoweredTerm::Scalar(right_s)) => {
            if left_s.scalar_type() == right_s.scalar_type() {
                return Ok((left_s, right_s));
            }
            // Widen narrower integer to wider integer if compatible.
            if let (Some(left_int), Some(right_int)) = (
                left_s.scalar_type().as_integer(),
                right_s.scalar_type().as_integer(),
            ) {
                if left_int.can_widen_to(right_int) {
                    return Ok((
                        ScalarTerm::IntegerWiden {
                            source_type: left_int,
                            target_type: right_int,
                            operand: Box::new(left_s),
                        },
                        right_s,
                    ));
                }
                if right_int.can_widen_to(left_int) {
                    return Ok((
                        left_s,
                        ScalarTerm::IntegerWiden {
                            source_type: right_int,
                            target_type: left_int,
                            operand: Box::new(right_s),
                        },
                    ));
                }
            }
            Err(format!(
                "incompatible contract term carriers: {:?} vs {:?}",
                left_s.scalar_type(),
                right_s.scalar_type()
            ))
        }
        (LoweredTerm::Scalar(left_s), LoweredTerm::PendingInt(right_val)) => {
            let target = left_s.scalar_type().as_integer().ok_or_else(|| {
                "integer constant paired with non-integer contract term".to_owned()
            })?;
            let right_s = materialize_int_const(right_val, target)?;
            Ok((left_s, right_s))
        }
        (LoweredTerm::PendingInt(left_val), LoweredTerm::Scalar(right_s)) => {
            let target = right_s.scalar_type().as_integer().ok_or_else(|| {
                "integer constant paired with non-integer contract term".to_owned()
            })?;
            let left_s = materialize_int_const(left_val, target)?;
            Ok((left_s, right_s))
        }
        (LoweredTerm::PendingInt(left_val), LoweredTerm::PendingInt(right_val)) => {
            let target = if left_val < 0 || right_val < 0 {
                IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64).expect("i64")
            } else {
                u64_integer_type()
            };
            Ok((
                materialize_int_const(left_val, target)?,
                materialize_int_const(right_val, target)?,
            ))
        }
        (LoweredTerm::Place { .. }, _) | (_, LoweredTerm::Place { .. }) => {
            Err("bare structural place cannot appear directly in a scalar comparison".to_owned())
        }
    }
}

/// Lower a `ChiRanking` into `chi_internal::body::Ranking` expressions over formal slots.
pub(crate) fn lower_ranking(
    ranking: ChiRanking,
    view: ChiModuleView<'_>,
    types: &ExternalTypeContext,
    formals: &FormalContractInfo,
    origins: &mut ChiOriginTable,
) -> Result<Option<Ranking>, String> {
    match ranking {
        ChiRanking::None => Ok(None),
        ChiRanking::Term(term_id) => {
            let expr = lower_ranking_term(term_id, None, view, types, formals, origins)?;
            Ok(Some(Ranking::without_range(vec![expr])))
        }
        ChiRanking::Lexicographic(range) => {
            let term_ids = range
                .checked_slice(view.term_lists)
                .ok_or_else(|| "invalid lexicographic ranking term list".to_owned())?;
            let mut measures = Vec::with_capacity(term_ids.len());
            for &term_id in term_ids {
                measures.push(lower_ranking_term(
                    term_id, None, view, types, formals, origins,
                )?);
            }
            Ok(Some(Ranking::without_range(measures)))
        }
    }
}

fn lower_ranking_term(
    term_id: ChiTermId,
    expected_int: Option<IntegerType>,
    view: ChiModuleView<'_>,
    types: &ExternalTypeContext,
    formals: &FormalContractInfo,
    origins: &mut ChiOriginTable,
) -> Result<Expression, String> {
    let term = view
        .get_term(term_id)
        .ok_or_else(|| format!("invalid ranking ChiTermId({})", term_id.raw()))?;
    let origin: ChiOrigin = view.get_term_origin(term_id);
    let source = origins.intern(origin, view);
    match term {
        ChiTermKind::IntConst(value) => {
            let target_int = expected_int.unwrap_or_else(|| {
                if value < 0 {
                    IntegerType::new(semantic_vocabulary::IntegerSign::Signed, 64).expect("i64")
                } else {
                    u64_integer_type()
                }
            });
            let literal = match target_int.sign() {
                semantic_vocabulary::IntegerSign::Unsigned => {
                    if value < 0 {
                        return Err(format!(
                            "negative ranking constant {value} does not fit unsigned type"
                        ));
                    }
                    IntegerValue::Unsigned(value as u128)
                }
                semantic_vocabulary::IntegerSign::Signed => IntegerValue::Signed(value),
            };
            Ok(Expression::new(
                ExpressionKind::Integer(literal),
                Some(ValueType::plain(ScalarType::Integer(target_int))),
                source,
            ))
        }
        ChiTermKind::Param(param_index) => {
            let slot = param_index as usize;
            let param_type = *formals
                .param_types
                .get(slot)
                .ok_or_else(|| format!("ranking param index {param_index} out of range"))?;
            let unwrapped = types.unwrap_ref(param_type);
            let value_type = types
                .value_type(unwrapped)
                .ok_or_else(|| "ranking param cannot be Unit".to_owned())?;
            Ok(Expression::new(
                ExpressionKind::Slot(slot),
                Some(value_type),
                source,
            ))
        }
        ChiTermKind::SliceLength(inner) => {
            let base = lower_ranking_term(inner, None, view, types, formals, origins)?;
            Ok(Expression::new(
                ExpressionKind::CollectionMeasure {
                    base: Arc::new(base),
                    measure: crate::declaration_selection::CollectionMeasure::Length,
                },
                Some(ValueType::plain(u64_scalar_type())),
                source,
            ))
        }
        ChiTermKind::Field { base, field_name } => {
            let field_text = view
                .str_text(field_name)
                .ok_or_else(|| "ranking field term has invalid field name".to_owned())?;
            let base_type = infer_term_type(base, view, types, formals)?;
            let field_meta = types.field_meta(base_type, field_text)?;
            let base_expr = lower_ranking_term(base, None, view, types, formals, origins)?;
            let field_vt = types
                .value_type(field_meta.field_type)
                .ok_or_else(|| format!("ranking field `.{field_text}` cannot be Unit"))?;
            Ok(Expression::new(
                ExpressionKind::Field {
                    base: Arc::new(base_expr),
                    field: field_meta.field_index,
                },
                Some(field_vt),
                source,
            ))
        }
        ChiTermKind::Binary { op, left, right } => {
            let inferred_int = infer_term_int_type(left, view, types, formals)
                .or_else(|| infer_term_int_type(right, view, types, formals))
                .or(expected_int);
            let left_expr = lower_ranking_term(left, inferred_int, view, types, formals, origins)?;
            let right_expr =
                lower_ranking_term(right, inferred_int, view, types, formals, origins)?;
            let strict_op = match op {
                ChiTermBinaryOp::Add => Strict::Add,
                ChiTermBinaryOp::Sub => Strict::Subtract,
                ChiTermBinaryOp::Mul => Strict::Multiply,
                ChiTermBinaryOp::BitAnd => Strict::BitwiseAnd,
                ChiTermBinaryOp::BitOr => Strict::BitwiseOr,
                ChiTermBinaryOp::BitXor => Strict::BitwiseXor,
                ChiTermBinaryOp::Shl => Strict::ShiftLeft,
                ChiTermBinaryOp::Shr => Strict::ShiftRight,
            };
            let result_type = left_expr.result;
            Ok(Expression::new(
                ExpressionKind::Strict {
                    operation: strict_op,
                    policy: None,
                    left: Arc::new(left_expr),
                    right: Arc::new(right_expr),
                },
                result_type,
                source,
            ))
        }
        ChiTermKind::Result | ChiTermKind::Old(_) => {
            Err("`result` and `old` terms are not permitted in termination rankings".to_owned())
        }
    }
}

fn infer_term_type(
    term_id: ChiTermId,
    view: ChiModuleView<'_>,
    types: &ExternalTypeContext,
    formals: &FormalContractInfo,
) -> Result<ExternalTypeId, String> {
    let term = view
        .get_term(term_id)
        .ok_or_else(|| format!("invalid ChiTermId({})", term_id.raw()))?;
    match term {
        ChiTermKind::Param(param_index) => formals
            .param_types
            .get(param_index as usize)
            .copied()
            .map(|ty| types.unwrap_ref(ty))
            .ok_or_else(|| format!("param index {param_index} out of range")),
        ChiTermKind::Result => Ok(types.unwrap_ref(formals.result_type)),
        ChiTermKind::Field { base, field_name } => {
            let field_text = view
                .str_text(field_name)
                .ok_or_else(|| "invalid field name in term".to_owned())?;
            let base_ty = infer_term_type(base, view, types, formals)?;
            Ok(types.unwrap_ref(types.field_meta(base_ty, field_text)?.field_type))
        }
        ChiTermKind::Old(inner) => infer_term_type(inner, view, types, formals),
        ChiTermKind::IntConst(_) | ChiTermKind::SliceLength(_) | ChiTermKind::Binary { .. } => {
            Err("cannot project a field from a scalar contract term".to_owned())
        }
    }
}

fn infer_term_int_type(
    term_id: ChiTermId,
    view: ChiModuleView<'_>,
    types: &ExternalTypeContext,
    formals: &FormalContractInfo,
) -> Option<IntegerType> {
    let term = view.get_term(term_id)?;
    match term {
        ChiTermKind::IntConst(_) => None,
        ChiTermKind::SliceLength(_) => Some(u64_integer_type()),
        ChiTermKind::Param(param_index) => {
            let param_ty = *formals.param_types.get(param_index as usize)?;
            match types.kind(param_ty) {
                LoweredTypeKind::Scalar { scalar_type, .. } => scalar_type.as_integer(),
                LoweredTypeKind::Unit
                | LoweredTypeKind::FixedArray { .. }
                | LoweredTypeKind::Slice { .. }
                | LoweredTypeKind::Reference { .. }
                | LoweredTypeKind::LocalNominal { .. }
                | LoweredTypeKind::HostNominal { .. }
                | LoweredTypeKind::PackedVector { .. } => None,
            }
        }
        ChiTermKind::Field { base, field_name } => {
            let field_text = view.str_text(field_name)?;
            let base_ty = infer_term_type(base, view, types, formals).ok()?;
            let field = types.field_meta(base_ty, field_text).ok()?;
            match types.kind(field.field_type) {
                LoweredTypeKind::Scalar { scalar_type, .. } => scalar_type.as_integer(),
                LoweredTypeKind::Unit
                | LoweredTypeKind::FixedArray { .. }
                | LoweredTypeKind::Slice { .. }
                | LoweredTypeKind::Reference { .. }
                | LoweredTypeKind::LocalNominal { .. }
                | LoweredTypeKind::HostNominal { .. }
                | LoweredTypeKind::PackedVector { .. } => None,
            }
        }
        ChiTermKind::Binary { left, right, .. } => infer_term_int_type(left, view, types, formals)
            .or_else(|| infer_term_int_type(right, view, types, formals)),
        ChiTermKind::Old(inner) => infer_term_int_type(inner, view, types, formals),
        ChiTermKind::Result => match types.kind(formals.result_type) {
            LoweredTypeKind::Scalar { scalar_type, .. } => scalar_type.as_integer(),
            LoweredTypeKind::Unit
            | LoweredTypeKind::FixedArray { .. }
            | LoweredTypeKind::Slice { .. }
            | LoweredTypeKind::Reference { .. }
            | LoweredTypeKind::LocalNominal { .. }
            | LoweredTypeKind::HostNominal { .. }
            | LoweredTypeKind::PackedVector { .. } => None,
        },
    }
}

/// Convert `ChiScalarType` integer constant into `semantic_vocabulary::IntegerValue`.
pub(crate) fn integer_value_for_chi(
    scalar: ChiScalarType,
    value: i128,
) -> Result<IntegerValue, String> {
    if scalar.is_unsigned_integer() {
        if value < 0 {
            return Err(format!(
                "negative integer constant {value} for unsigned scalar {scalar:?}"
            ));
        }
        Ok(IntegerValue::Unsigned(value as u128))
    } else if scalar.is_signed_integer() {
        Ok(IntegerValue::Signed(value))
    } else {
        Err(format!("scalar {scalar:?} is not an integer type"))
    }
}
