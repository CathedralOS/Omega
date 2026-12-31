// We define `Proposition`, `PropositionContext`, and `PropositionError`, along
// with standalone structural validation (`Proposition::validate`) and fused
// structural+context validation (`PropositionContext::validate`).
// `PropositionContext` stores sorted, deduplicated `(ValueId, ScalarType)` and
// `(PlaceId, StructuralPlaceKind)` vectors and probes them through
// `find_sorted_id`, which checks endpoints and dense contiguous-range direct
// indexing before falling back to binary search. `PropositionContext::validate`
// checks structure and bindings in one pass using a `Cow` context (cloned only
// when entering a `Universal` binder, restoring any shadowed outer place on
// exit); if the fused pass hits a context error, `resolve_validate_error`
// re-runs `proposition.validate()` so structural errors always keep precedence.

// Validation checks syntactic well-formedness, canonical operand ordering,
// arity (>= 2 for `Conjunction`/`Disjunction`), and that every referenced
// `ValueId` and `PlaceId` exists with a compatible type or place kind. It does
// not decide logical entailment or discharge proof obligations.

// Stack-safe `Drop`, `Clone`, `Eq`, `Ord`, and `Hash` implementations live in
// `value_operations.rs`; error-precedence tests live in `fused_validation_tests`
// at the bottom of this file.

use crate::proposition::{
    IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatStructuralField, IntegerMathTerm,
    IntegerType, IntegerValue, ScalarTerm, ScalarType, StructuralCaseSubject,
};
use crate::{
    ContentConservation, ContentPlaceVersion, ContentTerm, PlaceId, PropositionId,
    StructuralCaseId, StructuralPlaceKind, ValueId,
};

use arena::IdTable;
use std::sync::Arc;

mod value_operations;

#[derive(Debug, record_storage::Record)]
pub enum Proposition {
    Truth,
    Falsehood,
    Atom(PropositionId),
    CpuSupports(language_core::cpu_features::CpuFeature),
    Equal(ScalarTerm, ScalarTerm),
    LessThan(ScalarTerm, ScalarTerm),
    LessOrEqual(ScalarTerm, ScalarTerm),
    IntegerMathEqual(IntegerMathTerm, IntegerMathTerm),
    IntegerMathLessThan(IntegerMathTerm, IntegerMathTerm),
    IntegerMathLessOrEqual(IntegerMathTerm, IntegerMathTerm),
    IeeeFloatComparison {
        kind: IeeeFloatComparisonKind,
        format: IeeeFloatFormat,
        left: IeeeFloatStructuralField,
        right: IeeeFloatStructuralField,
    },
    ScalarIeeeFloatComparison {
        kind: IeeeFloatComparisonKind,
        format: IeeeFloatFormat,
        left: ScalarTerm,
        right: ScalarTerm,
    },
    StructuralCaseMembership {
        subject: StructuralCaseSubject,
        case: StructuralCaseId,
    },
    Conjunction(Vec<Proposition>),
    Disjunction(Vec<Proposition>),
    Implication {
        premise: Box<Proposition>,
        conclusion: Box<Proposition>,
    },
    ContentConservation(ContentConservation),
    /// The total graph of an integer-valued semantic conversion. This
    /// guarantee remains separate from source exactness and FloatMeaning.
    ///
    /// Boxed: the conversion record is several times wider than any other
    /// variant, and every proposition would otherwise be as wide as it.
    FloatIntegerConversion(Box<crate::FloatIntegerConversion>),
    /// The source is finite, integral, fits the destination, and is not
    /// negative zero. This predicate never invokes a partial conversion.
    IeeeFloatIntegerExact {
        source: ScalarTerm,
        target: IntegerType,
    },
    /// The exact integer value is representable in the permanent format.
    /// It names only the live source, never the conversion's future result.
    IntegerIeeeFloatExact {
        source: ScalarTerm,
        target: crate::IeeeFloatFormat,
    },
    DeclarationIdentity(crate::ClauseIdentity),
    /// Any two witnesses of the inner proposition are propositionally equal:
    /// `(p: P) -> (q: P) -> |proof|::Identity::<P>(p, q)`.
    IsMere(Box<Proposition>),
    /// The squash of the inner proposition, `|proof|::Squash<P>`: a strict
    /// proposition that holds when `P` has a witness, and hides it.
    Squash(Box<Proposition>),
    /// The relevant type of the inner strict proposition,
    /// `|proof|::Box<S>`. A quotient's relation written as the box of a
    /// squash is a mere proposition with no further proof.
    Boxed(Box<Proposition>),
    /// For every value of the mathematical data `carrier`, `body`: a
    /// dependent product `(n: carrier) -> body`. The body names the
    /// bound value as the place `binder`, which no formal occupies.
    Universal {
        carrier: crate::StructuralTypeId,
        binder: PlaceId,
        body: Box<Proposition>,
    },
    /// A checked port write instruction (`out port, byte`) completed on every
    /// path reaching this point (`|assembly_model|::port_written(port, byte)`).
    PortWritten {
        port: ScalarTerm,
        byte: ScalarTerm,
    },
    /// A checked model-specific register write (`wrmsr index, value`)
    /// completed on every path reaching this point
    /// (`|assembly_model|::model_specific_written(index, value)`).
    ModelSpecificWritten {
        index: ScalarTerm,
        value: ScalarTerm,
    },
}

impl Proposition {
    pub fn same_commutative_predicate(&self, other: &Self) -> bool {
        if std::ptr::eq(self, other) {
            return true;
        }
        match (self, other) {
            (Self::Equal(left_a, left_b), Self::Equal(right_a, right_b)) => {
                (left_a == right_a && left_b == right_b) || (left_a == right_b && left_b == right_a)
            }
            (Self::Disjunction(left), Self::Disjunction(right))
            | (Self::Conjunction(left), Self::Conjunction(right)) => {
                if left.is_empty() || right.is_empty() {
                    return left.is_empty() && right.is_empty();
                }
                if left.len() == 1 && right.len() == 1 {
                    return left[0].same_commutative_predicate(&right[0]);
                }
                if right.len() <= 64 {
                    let mut matched_right_mask: u64 = 0;
                    for left_member in left {
                        let Some(right_index) = right.iter().position(|right_member| {
                            left_member.same_commutative_predicate(right_member)
                        }) else {
                            return false;
                        };
                        matched_right_mask |= 1u64 << right_index;
                    }
                    let full_right_mask = u64::MAX >> (64 - right.len());
                    if matched_right_mask == full_right_mask {
                        return true;
                    }
                    return right.iter().enumerate().all(|(right_index, right_member)| {
                        ((matched_right_mask >> right_index) & 1) != 0
                            || left.iter().any(|left_member| {
                                right_member.same_commutative_predicate(left_member)
                            })
                    });
                }
                left.iter().all(|row| {
                    right
                        .iter()
                        .any(|other| row.same_commutative_predicate(other))
                }) && right.iter().all(|row| {
                    left.iter()
                        .any(|other| row.same_commutative_predicate(other))
                })
            }
            _ => self == other,
        }
    }

    pub fn as_equal(&self) -> Option<(&ScalarTerm, &ScalarTerm)> {
        let Proposition::Equal(left, right) = self else {
            return None;
        };
        Some((left, right))
    }
}

const INLINE_PROP_VALIDATE_DEPTH: u8 = 32;

impl Proposition {
    #[inline]
    pub fn validate(&self) -> Result<(), PropositionError> {
        self.validate_bounded(INLINE_PROP_VALIDATE_DEPTH)
    }

    fn validate_bounded(&self, depth: u8) -> Result<(), PropositionError> {
        if depth == 0 {
            return self.validate_iterative();
        }
        match self {
            Self::Conjunction(conjuncts) => {
                if conjuncts.len() < 2 {
                    return Err(PropositionError::NonCanonicalConjunctionArity(
                        conjuncts.len(),
                    ));
                }
                for conjunct in conjuncts {
                    conjunct.validate_bounded(depth - 1)?;
                }
                Ok(())
            }
            Self::Disjunction(disjuncts) => {
                if disjuncts.len() < 2 {
                    return Err(PropositionError::NonCanonicalDisjunctionArity(
                        disjuncts.len(),
                    ));
                }
                for disjunct in disjuncts {
                    disjunct.validate_bounded(depth - 1)?;
                }
                Ok(())
            }
            Self::Implication {
                premise,
                conclusion,
            } => {
                premise.validate_bounded(depth - 1)?;
                conclusion.validate_bounded(depth - 1)
            }
            Self::IsMere(inner)
            | Self::Squash(inner)
            | Self::Boxed(inner)
            | Self::Universal { body: inner, .. } => inner.validate_bounded(depth - 1),
            crate::proposition_atomic_pattern!() => self.validate_leaf(),
        }
    }

    #[inline]
    fn validate_leaf(&self) -> Result<(), PropositionError> {
        match self {
            Self::Truth
            | Self::Falsehood
            | Self::Atom(_)
            | Self::CpuSupports(_)
            | Self::StructuralCaseMembership { .. } => Ok(()),
            Self::DeclarationIdentity(clause) => clause.validate(),
            Self::FloatIntegerConversion(clause) => clause
                .validate()
                .map_err(|error| PropositionError::InvalidFloatIntegerConversion(Box::new(error))),
            Self::IeeeFloatIntegerExact { source, target } => {
                let source_type = source.validate_and_type()?;
                if source_type.as_ieee_float().is_none() {
                    return Err(PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(
                            "exact integer cast source has no IEEE float format",
                        ),
                    )));
                }
                crate::fixed_integer_type(*target).map_err(|detail| {
                    PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(detail),
                    ))
                })?;
                Ok(())
            }
            Self::IntegerIeeeFloatExact { source, .. } => {
                let source_type = source.validate_and_type()?;
                let Some(carrier) = source_type.as_integer() else {
                    return Err(PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(
                            "exact float cast source is not an integer",
                        ),
                    )));
                };
                crate::fixed_integer_type(carrier).map_err(|detail| {
                    PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(detail),
                    ))
                })?;
                Ok(())
            }
            Self::Equal(left, right) => require_same_type(left, right).map(|_| ()),
            Self::LessThan(left, right) | Self::LessOrEqual(left, right) => {
                require_same_integer_type(left, right)
            }
            Self::IntegerMathEqual(left, right) => {
                left.validate()?;
                right.validate()?;
                if left > right {
                    return Err(PropositionError::NonCanonicalIntegerMathEqualityOperands);
                }
                Ok(())
            }
            Self::IntegerMathLessThan(left, right) | Self::IntegerMathLessOrEqual(left, right) => {
                left.validate()?;
                right.validate()
            }
            Self::IeeeFloatComparison {
                kind, left, right, ..
            } => {
                if left.path.is_empty() || right.path.is_empty() {
                    return Err(PropositionError::EmptyIeeeFloatStructuralFieldPath);
                }
                if kind.is_symmetric() && left > right {
                    return Err(PropositionError::NonCanonicalIeeeFloatComparisonOperands);
                }
                Ok(())
            }
            Self::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                require_ieee_float_operands(*format, left, right)?;
                if kind.is_symmetric() && left > right {
                    return Err(PropositionError::NonCanonicalScalarIeeeFloatComparisonOperands);
                }
                Ok(())
            }
            Self::ContentConservation(conservation) => conservation.validate(),
            Self::PortWritten { port, byte } => {
                let port_type = port.validate_and_type()?;
                let byte_type = byte.validate_and_type()?;
                let u16_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 16)
                        .expect("u16 is a valid integer carrier"),
                );
                let u8_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 8)
                        .expect("u8 is a valid integer carrier"),
                );
                if port_type != u16_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u16_ty,
                        right: port_type,
                    });
                }
                if byte_type != u8_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u8_ty,
                        right: byte_type,
                    });
                }
                Ok(())
            }
            Self::ModelSpecificWritten { index, value } => {
                let index_type = index.validate_and_type()?;
                let value_type = value.validate_and_type()?;
                let u32_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 32)
                        .expect("u32 is a valid integer carrier"),
                );
                let u64_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 64)
                        .expect("u64 is a valid integer carrier"),
                );
                if index_type != u32_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u32_ty,
                        right: index_type,
                    });
                }
                if value_type != u64_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u64_ty,
                        right: value_type,
                    });
                }
                Ok(())
            }
            Self::Conjunction(_)
            | Self::Disjunction(_)
            | Self::Implication { .. }
            | Self::IsMere(_)
            | Self::Squash(_)
            | Self::Boxed(_)
            | Self::Universal { .. } => unreachable!("recursive variants handled by caller"),
        }
    }

    #[cold]
    fn validate_iterative(&self) -> Result<(), PropositionError> {
        let mut pending = Vec::new();
        let mut next = Some(self);
        while let Some(proposition) = next.take().or_else(|| pending.pop()) {
            match proposition {
                Self::IsMere(inner)
                | Self::Squash(inner)
                | Self::Boxed(inner)
                | Self::Universal { body: inner, .. } => {
                    next = Some(inner.as_ref());
                }
                Self::Conjunction(conjuncts) => {
                    if conjuncts.len() < 2 {
                        return Err(PropositionError::NonCanonicalConjunctionArity(
                            conjuncts.len(),
                        ));
                    }
                    for conjunct in conjuncts.iter().rev() {
                        pending.push(conjunct);
                    }
                }
                Self::Disjunction(disjuncts) => {
                    if disjuncts.len() < 2 {
                        return Err(PropositionError::NonCanonicalDisjunctionArity(
                            disjuncts.len(),
                        ));
                    }
                    for disjunct in disjuncts.iter().rev() {
                        pending.push(disjunct);
                    }
                }
                Self::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(conclusion);
                    next = Some(premise);
                }
                leaf @ crate::proposition_atomic_pattern!() => leaf.validate_leaf()?,
            }
        }
        Ok(())
    }
}

// Concrete machines declare consecutive values. Contexts for individual
// proofs and generic machines may omit IDs, including rigid parameters.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
enum ValueTypes {
    #[default]
    Empty,
    Dense(Arc<IdTable<ValueId, ScalarType>>),
    Sparse(Arc<[(ValueId, ScalarType)]>),
}

impl ValueTypes {
    fn normalized(rows: Vec<(ValueId, ScalarType)>) -> Self {
        let Some(&(last, _)) = rows.last() else {
            return Self::Empty;
        };
        // Normalization has already established strictly increasing nonzero IDs.
        if last.get() == rows.len() as u64 {
            let table = IdTable::from_rows(rows)
                .expect("normalized value IDs span 1 through the row count");
            Self::Dense(Arc::new(table))
        } else {
            Self::Sparse(rows.into())
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PropositionContext {
    value_types: ValueTypes,
    structural_places: Vec<(PlaceId, StructuralPlaceKind)>, // Sorted by `PlaceId`, unique keys.
}

#[inline]
fn find_sorted_id<K: Copy + Ord, V>(
    entries: &[(K, V)],
    target: K,
    raw: impl Fn(K) -> u64,
) -> Result<usize, usize> {
    let Some(&(first, _)) = entries.first() else {
        return Err(0);
    };
    if target < first {
        return Err(0);
    }
    if target == first {
        return Ok(0);
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    let last = entries[last_index].0;
    if target > last {
        return Err(entries.len());
    }
    if target == last {
        return Ok(last_index);
    }
    if last_index <= 1 {
        return Err(1);
    }
    let first_raw = raw(first);
    let target_raw = raw(target);
    let offset = (target_raw - first_raw) as usize;
    // Dense contiguous IDs index in O(1) without binary search.
    if raw(last) - first_raw == last_index as u64 {
        return Ok(offset);
    }
    if offset < last_index && entries[offset].0 == target {
        return Ok(offset);
    }
    match entries[1..last_index].binary_search_by_key(&target, |&(entry_id, _)| entry_id) {
        Ok(interior_offset) => Ok(interior_offset + 1),
        Err(interior_offset) => Err(interior_offset + 1),
    }
}

fn normalize_bindings<Identity: Copy + Ord, Binding: Copy + Eq>(
    entries: &mut Vec<(Identity, Binding)>,
    conflict: impl FnOnce(Identity, Binding, Binding) -> PropositionError,
) -> Result<(), PropositionError> {
    if entries.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        return Ok(());
    }

    // Stable order determines which conflicting declarations are first and second.
    entries.sort_by_key(|&(id, _)| id);
    let mut retained = 0;
    for index in 0..entries.len() {
        let (id, binding) = entries[index];
        if retained > 0 && entries[retained - 1].0 == id {
            let first = entries[retained - 1].1;
            if first != binding {
                return Err(conflict(id, first, binding));
            }
        } else {
            entries[retained] = (id, binding);
            retained += 1;
        }
    }
    entries.truncate(retained);
    Ok(())
}

impl PropositionContext {
    #[inline]
    fn value_type(&self, id: ValueId) -> Option<ScalarType> {
        match &self.value_types {
            ValueTypes::Empty => None,
            ValueTypes::Dense(rows) => rows.get(id).copied(),
            ValueTypes::Sparse(rows) => find_sorted_id(rows, id, ValueId::get)
                .ok()
                .map(|index| rows[index].1),
        }
    }

    /// Share the concrete types when this context covers the entire machine.
    /// A missing interior or trailing rigid value must keep the tables separate.
    pub fn machine_value_types(&self, count: usize) -> Option<Arc<IdTable<ValueId, ScalarType>>> {
        match &self.value_types {
            ValueTypes::Dense(rows) if rows.len() == count => Some(Arc::clone(rows)),
            ValueTypes::Empty | ValueTypes::Dense(_) | ValueTypes::Sparse(_) => None,
        }
    }

    #[inline]
    fn place_kind(&self, id: PlaceId) -> Option<StructuralPlaceKind> {
        find_sorted_id(&self.structural_places, id, PlaceId::get)
            .ok()
            .map(|index| self.structural_places[index].1)
    }

    fn set_place_kind(
        &mut self,
        id: PlaceId,
        kind: StructuralPlaceKind,
    ) -> Option<StructuralPlaceKind> {
        match self.structural_places.last_mut() {
            None => {
                self.structural_places.push((id, kind));
                None
            }
            Some((last_id, last_kind)) if *last_id < id => {
                let _ = (last_id, last_kind);
                self.structural_places.push((id, kind));
                None
            }
            Some((last_id, last_kind)) if *last_id == id => {
                Some(std::mem::replace(last_kind, kind))
            }
            Some(_) => match find_sorted_id(&self.structural_places, id, PlaceId::get) {
                Ok(index) => Some(std::mem::replace(
                    &mut self.structural_places[index].1,
                    kind,
                )),
                Err(index) => {
                    self.structural_places.insert(index, (id, kind));
                    None
                }
            },
        }
    }

    fn remove_place_kind(&mut self, id: PlaceId) {
        if let Some(&(last_id, _)) = self.structural_places.last() {
            if id == last_id {
                self.structural_places.pop();
                return;
            }
            if id > last_id {
                return;
            }
        }
        if let Ok(index) = find_sorted_id(&self.structural_places, id, PlaceId::get) {
            self.structural_places.remove(index);
        }
    }

    pub fn from_value_types(
        value_types: impl IntoIterator<Item = (ValueId, ScalarType)>,
    ) -> Result<Self, PropositionError> {
        Self::from_value_types_and_places(value_types, [])
    }

    pub fn from_value_types_and_places(
        value_types: impl IntoIterator<Item = (ValueId, ScalarType)>,
        structural_places: impl IntoIterator<Item = (PlaceId, StructuralPlaceKind)>,
    ) -> Result<Self, PropositionError> {
        let mut value_types = value_types.into_iter().collect();
        Self::normalize_value_types(&mut value_types)?;
        let mut structural_places = structural_places.into_iter().collect();
        Self::normalize_structural_places(&mut structural_places)?;
        Ok(Self {
            value_types: ValueTypes::normalized(value_types),
            structural_places,
        })
    }

    // Keep the sorts independent of the callers' iterator types. Validate values
    // before consuming places so that a conflict still stops at the first input.
    fn normalize_value_types(
        entries: &mut Vec<(ValueId, ScalarType)>,
    ) -> Result<(), PropositionError> {
        normalize_bindings(entries, |id, first, second| {
            PropositionError::ConflictingValueType { id, first, second }
        })
    }

    fn normalize_structural_places(
        entries: &mut Vec<(PlaceId, StructuralPlaceKind)>,
    ) -> Result<(), PropositionError> {
        normalize_bindings(entries, |id, first, second| {
            PropositionError::ConflictingStructuralPlaceKind { id, first, second }
        })
    }

    #[inline]
    pub(crate) fn check_value_type(
        &self,
        id: ValueId,
        scalar_type: ScalarType,
    ) -> Result<(), PropositionError> {
        let Some(expected) = self.value_type(id) else {
            return Err(PropositionError::UnknownValue(id));
        };
        if expected != scalar_type {
            return Err(PropositionError::ValueTypeMismatch {
                id,
                expected,
                actual: scalar_type,
            });
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn check_place_exists(&self, root: PlaceId) -> Result<(), PropositionError> {
        if self.place_kind(root).is_none() {
            return Err(PropositionError::UnknownStructuralPlace(root));
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn check_field_place(
        &self,
        root: PlaceId,
        version: Option<ContentPlaceVersion>,
    ) -> Result<(), PropositionError> {
        let Some(kind) = self.place_kind(root) else {
            return Err(PropositionError::UnknownStructuralPlace(root));
        };
        if version == Some(ContentPlaceVersion::Entry)
            && !matches!(kind, StructuralPlaceKind::Parameter { .. })
        {
            return Err(PropositionError::EntryNonInputStructuralPlace(root));
        }
        Ok(())
    }

    /// Validate both structural well-formedness and context bindings in one pass.
    /// When the fused pass hits a context error, `resolve_validate_error` runs
    /// `proposition.validate()` so structural errors always retain precedence.
    pub fn validate(&self, proposition: &Proposition) -> Result<(), PropositionError> {
        let result = match proposition {
            Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. } => {
                let mut context = std::borrow::Cow::Borrowed(self);
                Self::validate_fused_bounded(&mut context, proposition, INLINE_PROP_VALIDATE_DEPTH)
            }
            leaf @ crate::proposition_atomic_pattern!() => self.validate_fused_leaf(leaf),
        };
        match result {
            Ok(()) => Ok(()),
            Err(error) => Self::resolve_validate_error(proposition, error),
        }
    }

    #[cold]
    #[inline(never)]
    fn resolve_validate_error(
        proposition: &Proposition,
        error: PropositionError,
    ) -> Result<(), PropositionError> {
        if matches!(
            error,
            PropositionError::UnknownValue(_)
                | PropositionError::ValueTypeMismatch { .. }
                | PropositionError::UnknownStructuralPlace(_)
                | PropositionError::EntryResultStructuralPlace(_)
                | PropositionError::UnsupportedContentLocalStructuralPlace(_)
                | PropositionError::EntryNonInputStructuralPlace(_)
        ) {
            proposition.validate()?;
        }
        Err(error)
    }

    #[inline]
    fn validate_fused_leaf(&self, proposition: &Proposition) -> Result<(), PropositionError> {
        match proposition {
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_) => Ok(()),
            Proposition::Equal(left, right) => {
                let left_type = left.validate_with_context(self)?;
                let right_type = right.validate_with_context(self)?;
                if !compatible_equality(left, right, left_type, right_type) {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: left_type,
                        right: right_type,
                    });
                }
                Ok(())
            }
            Proposition::LessThan(left, right) | Proposition::LessOrEqual(left, right) => {
                let left_type = left.validate_with_context(self)?;
                let right_type = right.validate_with_context(self)?;
                if left_type != right_type {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: left_type,
                        right: right_type,
                    });
                }
                if !matches!(left_type, ScalarType::Integer(_)) {
                    return Err(PropositionError::OrderedComparisonRequiresIntegers(
                        left_type,
                    ));
                }
                Ok(())
            }
            Proposition::IntegerMathEqual(left, right) => {
                self.validate_integer_math_fused_bounded(left, INLINE_PROP_VALIDATE_DEPTH)?;
                self.validate_integer_math_fused_bounded(right, INLINE_PROP_VALIDATE_DEPTH)?;
                if left > right {
                    return Err(PropositionError::NonCanonicalIntegerMathEqualityOperands);
                }
                Ok(())
            }
            Proposition::IntegerMathLessThan(left, right)
            | Proposition::IntegerMathLessOrEqual(left, right) => {
                self.validate_integer_math_fused_bounded(left, INLINE_PROP_VALIDATE_DEPTH)?;
                self.validate_integer_math_fused_bounded(right, INLINE_PROP_VALIDATE_DEPTH)
            }
            Proposition::ScalarIeeeFloatComparison {
                kind,
                format,
                left,
                right,
            } => {
                let left_type = left.validate_with_context(self)?;
                let right_type = right.validate_with_context(self)?;
                let expected = ScalarType::IeeeFloat(*format);
                if left_type != expected || right_type != expected {
                    return Err(PropositionError::ScalarIeeeFloatOperandTypeMismatch {
                        expected,
                        left: left_type,
                        right: right_type,
                    });
                }
                if kind.is_symmetric() && left > right {
                    return Err(PropositionError::NonCanonicalScalarIeeeFloatComparisonOperands);
                }
                Ok(())
            }
            Proposition::IeeeFloatComparison {
                kind, left, right, ..
            } => {
                if left.path.is_empty() || right.path.is_empty() {
                    return Err(PropositionError::EmptyIeeeFloatStructuralFieldPath);
                }
                if kind.is_symmetric() && left > right {
                    return Err(PropositionError::NonCanonicalIeeeFloatComparisonOperands);
                }
                for field in [left, right] {
                    self.check_place_exists(field.root)?;
                }
                Ok(())
            }
            Proposition::StructuralCaseMembership { subject, .. } => {
                self.check_place_exists(subject.root)
            }
            Proposition::DeclarationIdentity(clause) => {
                clause.validate()?;
                for source in clause.float_sources() {
                    source.validate_with_context(self)?;
                }
                for value in &clause.values {
                    match &value.operand {
                        crate::ClauseOperand::Scalar(term) => {
                            term.validate_with_context(self)?;
                        }
                        crate::ClauseOperand::ProjectedInput(subject) => {
                            self.check_place_exists(subject.root)?;
                            for index in subject.indices() {
                                index.validate_with_context(self)?;
                            }
                        }
                        crate::ClauseOperand::Input(subject) => {
                            self.check_place_exists(subject.root())?;
                        }
                        crate::ClauseOperand::ByteContents(value) => {
                            if let crate::ByteContentsClauseValue::Observation { root, .. } = value
                            {
                                self.check_place_exists(*root)?;
                            }
                            for index in value.indices() {
                                index.validate_with_context(self)?;
                            }
                        }
                        crate::ClauseOperand::Formal(_)
                        | crate::ClauseOperand::Application { .. }
                        | crate::ClauseOperand::MathematicalApplication { .. }
                        | crate::ClauseOperand::FloatMeaning(_)
                        | crate::ClauseOperand::Construction { .. }
                        | crate::ClauseOperand::CaseTest { .. } => {}
                    }
                }
                Ok(())
            }
            Proposition::FloatIntegerConversion(clause) => {
                clause.validate().map_err(|error| {
                    PropositionError::InvalidFloatIntegerConversion(Box::new(error))
                })?;
                clause.source.validate_with_context(self)?;
                clause.result.validate_with_context(self)?;
                Ok(())
            }
            Proposition::IeeeFloatIntegerExact { source, target } => {
                let source_type = source.validate_with_context(self)?;
                if source_type.as_ieee_float().is_none() {
                    return Err(PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(
                            "exact integer cast source has no IEEE float format",
                        ),
                    )));
                }
                crate::fixed_integer_type(*target).map_err(|detail| {
                    PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(detail),
                    ))
                })?;
                Ok(())
            }
            Proposition::IntegerIeeeFloatExact { source, .. } => {
                let source_type = source.validate_with_context(self)?;
                let Some(carrier) = source_type.as_integer() else {
                    return Err(PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(
                            "exact float cast source is not an integer",
                        ),
                    )));
                };
                crate::fixed_integer_type(carrier).map_err(|detail| {
                    PropositionError::InvalidFloatIntegerConversion(Box::new(
                        crate::FloatIntegerConversionError::Signature(detail),
                    ))
                })?;
                Ok(())
            }
            Proposition::ContentConservation(conservation) => {
                conservation.validate()?;
                self.validate_content_term(conservation.left())?;
                self.validate_content_term(conservation.right())
            }
            Proposition::PortWritten { port, byte } => {
                let port_type = port.validate_with_context(self)?;
                let byte_type = byte.validate_with_context(self)?;
                let u16_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 16)
                        .expect("u16 is a valid integer carrier"),
                );
                let u8_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 8)
                        .expect("u8 is a valid integer carrier"),
                );
                if port_type != u16_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u16_ty,
                        right: port_type,
                    });
                }
                if byte_type != u8_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u8_ty,
                        right: byte_type,
                    });
                }
                Ok(())
            }
            Proposition::ModelSpecificWritten { index, value } => {
                let index_type = index.validate_with_context(self)?;
                let value_type = value.validate_with_context(self)?;
                let u32_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 32)
                        .expect("u32 is a valid integer carrier"),
                );
                let u64_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 64)
                        .expect("u64 is a valid integer carrier"),
                );
                if index_type != u32_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u32_ty,
                        right: index_type,
                    });
                }
                if value_type != u64_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u64_ty,
                        right: value_type,
                    });
                }
                Ok(())
            }
            Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. } => unreachable!("recursive variants handled by caller"),
        }
    }

    fn validate_fused_bounded(
        context: &mut std::borrow::Cow<'_, Self>,
        proposition: &Proposition,
        depth: u8,
    ) -> Result<(), PropositionError> {
        if depth == 0 {
            return Self::validate_fused_iterative(context, proposition);
        }
        match proposition {
            Proposition::IsMere(inner) | Proposition::Squash(inner) | Proposition::Boxed(inner) => {
                Self::validate_fused_bounded(context, inner.as_ref(), depth - 1)
            }
            Proposition::Universal { binder, body, .. } => {
                let previous = context
                    .to_mut()
                    .set_place_kind(*binder, StructuralPlaceKind::Parameter { position: 0 });
                let result = Self::validate_fused_bounded(context, body.as_ref(), depth - 1);
                if let Some(previous) = previous {
                    context.to_mut().set_place_kind(*binder, previous);
                } else {
                    context.to_mut().remove_place_kind(*binder);
                }
                result
            }
            Proposition::Conjunction(propositions) => {
                if propositions.len() < 2 {
                    return Err(PropositionError::NonCanonicalConjunctionArity(
                        propositions.len(),
                    ));
                }
                for member in propositions {
                    Self::validate_fused_bounded(context, member, depth - 1)?;
                }
                Ok(())
            }
            Proposition::Disjunction(propositions) => {
                if propositions.len() < 2 {
                    return Err(PropositionError::NonCanonicalDisjunctionArity(
                        propositions.len(),
                    ));
                }
                for member in propositions {
                    Self::validate_fused_bounded(context, member, depth - 1)?;
                }
                Ok(())
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                Self::validate_fused_bounded(context, premise.as_ref(), depth - 1)?;
                Self::validate_fused_bounded(context, conclusion.as_ref(), depth - 1)
            }
            leaf @ crate::proposition_atomic_pattern!() => context.validate_fused_leaf(leaf),
        }
    }

    #[cold]
    fn validate_fused_iterative(
        context: &mut std::borrow::Cow<'_, Self>,
        proposition: &Proposition,
    ) -> Result<(), PropositionError> {
        enum Pending<'a> {
            Proposition(&'a Proposition),
            Restore(PlaceId, Option<StructuralPlaceKind>),
        }
        // A quantified input exists only inside its body. Restore the outer
        // meaning before visiting a sibling, including when a binder shadows it.
        let mut pending = Vec::new();
        let mut next = Some(Pending::Proposition(proposition));
        while let Some(step) = next.take().or_else(|| pending.pop()) {
            let proposition = match step {
                Pending::Proposition(proposition) => proposition,
                Pending::Restore(binder, previous) => {
                    if let Some(previous) = previous {
                        context.to_mut().set_place_kind(binder, previous);
                    } else {
                        context.to_mut().remove_place_kind(binder);
                    }
                    continue;
                }
            };
            match proposition {
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner) => {
                    next = Some(Pending::Proposition(inner.as_ref()));
                }
                Proposition::Universal { binder, body, .. } => {
                    let previous = context
                        .to_mut()
                        .set_place_kind(*binder, StructuralPlaceKind::Parameter { position: 0 });
                    pending.push(Pending::Restore(*binder, previous));
                    next = Some(Pending::Proposition(body));
                }
                Proposition::Conjunction(propositions) => {
                    if propositions.len() < 2 {
                        return Err(PropositionError::NonCanonicalConjunctionArity(
                            propositions.len(),
                        ));
                    }
                    for proposition in propositions.iter().rev() {
                        pending.push(Pending::Proposition(proposition));
                    }
                }
                Proposition::Disjunction(propositions) => {
                    if propositions.len() < 2 {
                        return Err(PropositionError::NonCanonicalDisjunctionArity(
                            propositions.len(),
                        ));
                    }
                    for proposition in propositions.iter().rev() {
                        pending.push(Pending::Proposition(proposition));
                    }
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(Pending::Proposition(conclusion));
                    next = Some(Pending::Proposition(premise));
                }
                leaf @ crate::proposition_atomic_pattern!() => context.validate_fused_leaf(leaf)?,
            }
        }
        Ok(())
    }

    fn validate_integer_math_fused_bounded(
        &self,
        term: &IntegerMathTerm,
        depth: u8,
    ) -> Result<(), PropositionError> {
        if depth == 0 {
            return self.validate_integer_math_fused_iterative(term);
        }
        match term {
            IntegerMathTerm::Embed(term) => self.validate_integer_math_embed(term),
            IntegerMathTerm::MathValue { source_type, value } => {
                self.check_value_type(*value, ScalarType::Integer(*source_type))
            }
            IntegerMathTerm::IntegerLiteral(literal) => {
                if literal.negative() && literal.magnitude() == 0 {
                    return Err(PropositionError::NegativeZeroIntegerMathLiteral);
                }
                Ok(())
            }
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right)
            | IntegerMathTerm::Quotient(left, right)
            | IntegerMathTerm::Remainder(left, right) => {
                self.validate_integer_math_fused_bounded(left, depth - 1)?;
                self.validate_integer_math_fused_bounded(right, depth - 1)
            }
            IntegerMathTerm::ShiftLeft { value, count } => {
                self.validate_integer_math_fused_bounded(value, depth - 1)?;
                self.validate_integer_math_fused_bounded(count, depth - 1)
            }
        }
    }

    #[inline]
    fn validate_integer_math_embed(&self, term: &ScalarTerm) -> Result<(), PropositionError> {
        let value_type = term.validate_with_context(self)?;
        if value_type.as_integer().is_none() {
            return Err(PropositionError::IntegerMathEmbeddingNotInteger);
        }
        if matches!(term, ScalarTerm::Value { .. } | ScalarTerm::Integer { .. }) {
            return Err(PropositionError::NonCanonicalIntegerMathEmbedding);
        }
        Ok(())
    }

    #[cold]
    fn validate_integer_math_fused_iterative(
        &self,
        term: &IntegerMathTerm,
    ) -> Result<(), PropositionError> {
        let mut pending = Vec::new();
        let mut next = Some(term);
        while let Some(term) = next.take().or_else(|| pending.pop()) {
            match term {
                IntegerMathTerm::Embed(term) => self.validate_integer_math_embed(term)?,
                IntegerMathTerm::MathValue { source_type, value } => {
                    self.check_value_type(*value, ScalarType::Integer(*source_type))?;
                }
                IntegerMathTerm::IntegerLiteral(literal) => {
                    if literal.negative() && literal.magnitude() == 0 {
                        return Err(PropositionError::NegativeZeroIntegerMathLiteral);
                    }
                }
                IntegerMathTerm::Add(left, right)
                | IntegerMathTerm::Subtract(left, right)
                | IntegerMathTerm::Multiply(left, right)
                | IntegerMathTerm::Quotient(left, right)
                | IntegerMathTerm::Remainder(left, right) => {
                    pending.push(right);
                    next = Some(left);
                }
                IntegerMathTerm::ShiftLeft { value, count } => {
                    pending.push(count);
                    next = Some(value);
                }
            }
        }
        Ok(())
    }

    fn validate_content_projection(
        &self,
        root: PlaceId,
        version: ContentPlaceVersion,
    ) -> Result<(), PropositionError> {
        let Some(kind) = self.place_kind(root) else {
            return Err(PropositionError::UnknownStructuralPlace(root));
        };
        if version == ContentPlaceVersion::Entry
            && matches!(
                kind,
                StructuralPlaceKind::Result | StructuralPlaceKind::OperationResult { .. }
            )
        {
            return Err(PropositionError::EntryResultStructuralPlace(root));
        }
        if matches!(
            kind,
            StructuralPlaceKind::TrivialAffineLocal { .. }
                | StructuralPlaceKind::BlockParameter { .. }
        ) {
            return Err(PropositionError::UnsupportedContentLocalStructuralPlace(
                root,
            ));
        }
        Ok(())
    }

    fn validate_content_term(&self, term: &ContentTerm) -> Result<(), PropositionError> {
        match term {
            ContentTerm::Projection { subject, .. } => {
                self.validate_content_projection(subject.root, subject.version)
            }
            ContentTerm::Separate(terms)
                if terms
                    .iter()
                    .all(|child| matches!(child, ContentTerm::Projection { .. })) =>
            {
                for child in terms {
                    if let ContentTerm::Projection { subject, .. } = child {
                        self.validate_content_projection(subject.root, subject.version)?;
                    }
                }
                Ok(())
            }
            _ => self.validate_content_term_iterative(term),
        }
    }

    #[cold]
    fn validate_content_term_iterative(&self, term: &ContentTerm) -> Result<(), PropositionError> {
        let mut pending = vec![term];
        while let Some(term) = pending.pop() {
            match term {
                ContentTerm::Projection { subject, .. } => {
                    self.validate_content_projection(subject.root, subject.version)?;
                }
                ContentTerm::Separate(terms) => {
                    for term in terms.iter().rev() {
                        pending.push(term);
                    }
                }
            }
        }
        Ok(())
    }

    #[cold]
    pub(crate) fn validate_term_iterative(
        &self,
        term: &ScalarTerm,
    ) -> Result<(), PropositionError> {
        let mut pending = Vec::new();
        let mut next = Some(term);
        while let Some(term) = next.take().or_else(|| pending.pop()) {
            match term {
                ScalarTerm::Value { id, scalar_type } => {
                    self.check_value_type(*id, *scalar_type)?;
                }
                ScalarTerm::StructuralRead { root, version, .. } => {
                    self.check_field_place(*root, Some(*version))?;
                    term.push_operands_reversed(&mut pending);
                }
                crate::scalar_term_predicate_quint_pattern!(root, ..) => {
                    self.check_field_place(*root, term.field_version())?;
                }
                ScalarTerm::Boolean(_)
                | crate::scalar_integer_literal!()
                | ScalarTerm::IeeeFloatLiteral(_)
                | ScalarTerm::Application { .. } => {}
                ScalarTerm::DeclarationApplication { .. }
                | crate::scalar_term_unary_operand!()
                | crate::scalar_term_binary_operands!() => {
                    term.push_operands_reversed(&mut pending)
                }
            }
        }
        Ok(())
    }
}

// Logical terms denote truth independently of the destination carrier.
// Equality between two stored values still requires identical types.
fn compatible_equality(
    left: &ScalarTerm,
    right: &ScalarTerm,
    left_type: ScalarType,
    right_type: ScalarType,
) -> bool {
    let truth = |term: &ScalarTerm| {
        matches!(
            term,
            ScalarTerm::Boolean(_)
                | ScalarTerm::BooleanField { .. }
                | ScalarTerm::ByteSequencePredicate { .. }
                | ScalarTerm::BooleanNot { .. }
                | ScalarTerm::BooleanEqual { .. }
                | ScalarTerm::IntegerEqual { .. }
                | ScalarTerm::IntegerLessThan { .. }
                | ScalarTerm::IntegerLessOrEqual { .. }
        )
    };
    left_type == right_type
        || (matches!(
            (left_type, right_type),
            (ScalarType::BooleanBits(_), ScalarType::BooleanBits(_))
        ) && (truth(left) || truth(right)))
}

fn require_same_type(
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<ScalarType, PropositionError> {
    let left_type = left.validate_and_type()?;
    let right_type = right.validate_and_type()?;
    if !compatible_equality(left, right, left_type, right_type) {
        return Err(PropositionError::MismatchedScalarTypes {
            left: left_type,
            right: right_type,
        });
    }
    Ok(left_type)
}

fn require_ieee_float_operands(
    format: IeeeFloatFormat,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    let left_type = left.validate_and_type()?;
    let right_type = right.validate_and_type()?;
    let expected = ScalarType::IeeeFloat(format);
    if left_type != expected || right_type != expected {
        return Err(PropositionError::ScalarIeeeFloatOperandTypeMismatch {
            expected,
            left: left_type,
            right: right_type,
        });
    }
    Ok(())
}

fn require_same_integer_type(
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    let left_type = require_same_type(left, right)?;
    if !matches!(left_type, ScalarType::Integer(_)) {
        return Err(PropositionError::OrderedComparisonRequiresIntegers(
            left_type,
        ));
    }
    Ok(())
}

#[macro_export]
macro_rules! scalar_comparison_operands {
    ($left:ident, $right:ident) => {
        $crate::Proposition::Equal($left, $right)
            | $crate::Proposition::LessThan($left, $right)
            | $crate::Proposition::LessOrEqual($left, $right)
            | $crate::Proposition::ScalarIeeeFloatComparison {
                left: $left,
                right: $right,
                ..
            }
    };
}

#[macro_export]
macro_rules! ordered_comparison_operands {
    ($left:ident, $right:ident) => {
        $crate::Proposition::Equal($left, $right)
            | $crate::Proposition::LessThan($left, $right)
            | $crate::Proposition::LessOrEqual($left, $right)
    };
}

#[macro_export]
macro_rules! integer_math_comparison_operands {
    ($left:ident, $right:ident) => {
        $crate::Proposition::IntegerMathEqual($left, $right)
            | $crate::Proposition::IntegerMathLessThan($left, $right)
            | $crate::Proposition::IntegerMathLessOrEqual($left, $right)
    };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PropositionError {
    WordOperationRequiresWidth,
    InvalidWideIntegerLiteral,
    OpaqueCallableInProof,
    InvalidFloatMeaningClause(&'static str),
    InvalidFloatIntegerConversion(Box<crate::FloatIntegerConversionError>),
    InvalidClauseIdentity,
    EmptyStructuralReadPath,
    NonCanonicalScalarReadProjection,
    StructuralReadIndexType(ScalarType),
    InvalidIntegerWidth(u16),
    InvalidIntegerRange {
        integer_type: IntegerType,
        minimum: IntegerValue,
        maximum: IntegerValue,
    },
    NegativeZeroIntegerMathLiteral,
    IntegerMathEmbeddingNotInteger,
    NonCanonicalIntegerMathEmbedding,
    NonCanonicalIntegerMathEqualityOperands,
    IntegerLiteralOutsideType {
        scalar_type: IntegerType,
        value: IntegerValue,
    },
    MismatchedScalarTypes {
        left: ScalarType,
        right: ScalarType,
    },
    BooleanNotTypeMismatch(ScalarType),
    BooleanEqualTypeMismatch {
        left: ScalarType,
        right: ScalarType,
    },
    IntegerBitwiseNotTypeMismatch {
        expected: ScalarType,
        operand: ScalarType,
    },
    IntegerWidenTypeMismatch {
        source: ScalarType,
        target: ScalarType,
        operand: ScalarType,
    },
    IntegerExactCastTypeMismatch {
        source: ScalarType,
        target: ScalarType,
        operand: ScalarType,
    },
    IntegerOperandTypeMismatch {
        expected: ScalarType,
        left: ScalarType,
        right: ScalarType,
    },
    IntegerShiftOperandTypeMismatch {
        expected_value: ScalarType,
        actual_value: ScalarType,
        expected_count: ScalarType,
        actual_count: ScalarType,
    },
    OrderedComparisonRequiresIntegers(ScalarType),
    ScalarIeeeFloatOperandTypeMismatch {
        expected: ScalarType,
        left: ScalarType,
        right: ScalarType,
    },
    NonCanonicalScalarIeeeFloatComparisonOperands,
    NonCanonicalConjunctionArity(usize),
    NonCanonicalDisjunctionArity(usize),
    EmptyIeeeFloatStructuralFieldPath,
    NonCanonicalIeeeFloatComparisonOperands,
    EmptyContentAlgebraParameter,
    EmptyContentCaseName,
    EmptyContentFieldName,
    ZeroContentProjectionFingerprint,
    NonCanonicalContentEquationOrder,
    NonCanonicalContentSeparationArity(usize),
    NonCanonicalContentSeparationOrder,
    NestedContentSeparation,
    UnknownValue(ValueId),
    UnknownStructuralPlace(PlaceId),
    EntryNonInputStructuralPlace(PlaceId),
    EntryResultStructuralPlace(PlaceId),
    UnsupportedContentLocalStructuralPlace(PlaceId),
    ConflictingValueType {
        id: ValueId,
        first: ScalarType,
        second: ScalarType,
    },
    ValueTypeMismatch {
        id: ValueId,
        expected: ScalarType,
        actual: ScalarType,
    },
    ConflictingStructuralPlaceKind {
        id: PlaceId,
        first: StructuralPlaceKind,
        second: StructuralPlaceKind,
    },
    EmptyProofTermTypeIdentity,
    EmptyProofTermCaseIdentity,
    EmptyProofTermFieldIdentity,
}

impl std::fmt::Display for PropositionError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{self:?}")
    }
}

impl std::error::Error for PropositionError {}

#[macro_export]
macro_rules! proposition_atomic_pattern {
    () => {
        $crate::Proposition::Truth
            | $crate::Proposition::Falsehood
            | $crate::Proposition::CpuSupports(_)
            | $crate::Proposition::Atom(_)
            | $crate::Proposition::Equal(_, _)
            | $crate::Proposition::LessThan(_, _)
            | $crate::Proposition::LessOrEqual(_, _)
            | $crate::Proposition::IntegerMathEqual(_, _)
            | $crate::Proposition::IntegerMathLessThan(_, _)
            | $crate::Proposition::IntegerMathLessOrEqual(_, _)
            | $crate::Proposition::IeeeFloatComparison { .. }
            | $crate::Proposition::ScalarIeeeFloatComparison { .. }
            | $crate::Proposition::StructuralCaseMembership { .. }
            | $crate::Proposition::ContentConservation(_)
            | $crate::Proposition::DeclarationIdentity(_)
            | $crate::Proposition::FloatIntegerConversion(_)
            | $crate::Proposition::IeeeFloatIntegerExact { .. }
            | $crate::Proposition::IntegerIeeeFloatExact { .. }
            | $crate::Proposition::PortWritten { .. }
            | $crate::Proposition::ModelSpecificWritten { .. }
    };
}

pub(crate) fn purge_thread_local_scratch() {
    value_operations::purge_thread_local_scratch();
}

#[cfg(test)]
mod fused_validation_tests {
    use super::*;

    #[test]
    fn only_complete_value_declarations_share_machine_types() {
        let first = ValueId::new(1).unwrap();
        let second = ValueId::new(2).unwrap();
        let third = ValueId::new(3).unwrap();
        let flag = ScalarType::BooleanBits(crate::BooleanWidth::BYTE);
        let word = ScalarType::Integer(IntegerType::new(crate::IntegerSign::Unsigned, 32).unwrap());
        let context =
            PropositionContext::from_value_types([(second, word), (first, flag), (first, flag)])
                .unwrap();
        let shared = context.machine_value_types(2).unwrap();
        assert!(Arc::ptr_eq(
            &shared,
            &context.machine_value_types(2).unwrap()
        ));
        assert_eq!(shared.get(first), Some(&flag));
        assert_eq!(context.value_type(second), Some(word));
        assert_eq!(context.value_type(third), None);
        assert!(context.machine_value_types(3).is_none());

        let sparse = PropositionContext::from_value_types([(third, word), (first, flag)]).unwrap();
        assert!(sparse.machine_value_types(2).is_none());
        assert_eq!(sparse.value_type(second), None);
        assert_eq!(sparse.value_type(third), Some(word));
        assert!(matches!(
            PropositionContext::from_value_types([(first, flag), (first, word)]),
            Err(PropositionError::ConflictingValueType { id, .. }) if id == first
        ));
    }

    #[test]
    fn structural_errors_keep_precedence_over_earlier_context_errors() {
        let i32_ty = IntegerType::new(crate::IntegerSign::Signed, 32).unwrap();
        let u32_ty = IntegerType::new(crate::IntegerSign::Unsigned, 32).unwrap();
        let unknown_v = ValueId::new(99).unwrap();
        let known_v = ValueId::new(1).unwrap();
        let unknown_place = PlaceId::new(77).unwrap();
        let context =
            PropositionContext::from_value_types([(known_v, ScalarType::Integer(i32_ty))]).unwrap();

        // Unknown value on left, mismatched scalar type on right -> MismatchedScalarTypes wins.
        let mismatched = Proposition::Equal(
            ScalarTerm::Value {
                id: unknown_v,
                scalar_type: ScalarType::Integer(i32_ty),
            },
            ScalarTerm::Boolean(true),
        );
        assert_eq!(
            context.validate(&mismatched),
            Err(PropositionError::MismatchedScalarTypes {
                left: ScalarType::Integer(i32_ty),
                right: ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
            })
        );

        // Conjunction: first child has unknown value, second child has non-canonical arity -> structural wins.
        let bad_conj = Proposition::Conjunction(vec![
            Proposition::Equal(
                ScalarTerm::Value {
                    id: unknown_v,
                    scalar_type: ScalarType::Integer(i32_ty),
                },
                ScalarTerm::integer(i32_ty, IntegerValue::Signed(0)).unwrap(),
            ),
            Proposition::Disjunction(vec![Proposition::Truth]),
        ]);
        assert_eq!(
            context.validate(&bad_conj),
            Err(PropositionError::NonCanonicalDisjunctionArity(1))
        );

        // StructuralRead: unknown place AND empty path -> EmptyStructuralReadPath wins.
        let bad_read = Proposition::Equal(
            ScalarTerm::StructuralRead {
                version: crate::ContentPlaceVersion::Current,
                root: unknown_place,
                path: Vec::new(),
                scalar_type: ScalarType::Integer(i32_ty),
            },
            ScalarTerm::integer(i32_ty, IntegerValue::Signed(0)).unwrap(),
        );
        assert_eq!(
            context.validate(&bad_read),
            Err(PropositionError::EmptyStructuralReadPath)
        );

        // IntegerMathEqual: unknown value on left AND non-canonical ordering -> NonCanonical wins.
        let lit_two = IntegerMathTerm::literal(IntegerValue::Unsigned(2));
        let bad_math = Proposition::IntegerMathEqual(
            IntegerMathTerm::MathValue {
                source_type: u32_ty,
                value: unknown_v,
            },
            lit_two,
        );
        let expected_structural = bad_math.validate();
        assert_eq!(context.validate(&bad_math), expected_structural);

        // Structurally valid with unknown value -> UnknownValue returned.
        let valid_shape_unknown_val = Proposition::Equal(
            ScalarTerm::Value {
                id: unknown_v,
                scalar_type: ScalarType::Integer(i32_ty),
            },
            ScalarTerm::integer(i32_ty, IntegerValue::Signed(1)).unwrap(),
        );
        assert_eq!(
            context.validate(&valid_shape_unknown_val),
            Err(PropositionError::UnknownValue(unknown_v))
        );

        // Structurally valid with wrong value type -> ValueTypeMismatch returned.
        let mismatched_value_type = Proposition::Equal(
            ScalarTerm::Value {
                id: known_v,
                scalar_type: ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
            },
            ScalarTerm::Boolean(false),
        );
        assert_eq!(
            context.validate(&mismatched_value_type),
            Err(PropositionError::ValueTypeMismatch {
                id: known_v,
                expected: ScalarType::Integer(i32_ty),
                actual: ScalarType::BooleanBits(crate::BooleanWidth::BYTE),
            })
        );
    }
}
