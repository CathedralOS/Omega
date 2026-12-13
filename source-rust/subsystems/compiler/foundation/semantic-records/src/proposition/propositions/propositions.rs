use crate::proposition::{
    IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatStructuralField, IntegerMathTerm,
    IntegerType, IntegerValue, ScalarTerm, ScalarType, StructuralCaseSubject,
};
use crate::{
    ContentConservation, ContentPlaceVersion, ContentTerm, PlaceId, PropositionId,
    StructuralCaseId, StructuralPlaceKind, ValueId,
};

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
            _ => self.validate_leaf(),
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
                source.validate()?;
                if source.scalar_type().as_ieee_float().is_none() {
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
                source.validate()?;
                let Some(carrier) = source.scalar_type().as_integer() else {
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
            Self::Equal(left, right) => require_same_type(left, right),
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
                port.validate()?;
                byte.validate()?;
                let u16_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 16)
                        .expect("u16 is a valid integer carrier"),
                );
                let u8_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 8)
                        .expect("u8 is a valid integer carrier"),
                );
                if port.scalar_type() != u16_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u16_ty,
                        right: port.scalar_type(),
                    });
                }
                if byte.scalar_type() != u8_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u8_ty,
                        right: byte.scalar_type(),
                    });
                }
                Ok(())
            }
            Self::ModelSpecificWritten { index, value } => {
                index.validate()?;
                value.validate()?;
                let u32_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 32)
                        .expect("u32 is a valid integer carrier"),
                );
                let u64_ty = ScalarType::Integer(
                    IntegerType::new(crate::IntegerSign::Unsigned, 64)
                        .expect("u64 is a valid integer carrier"),
                );
                if index.scalar_type() != u32_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u32_ty,
                        right: index.scalar_type(),
                    });
                }
                if value.scalar_type() != u64_ty {
                    return Err(PropositionError::MismatchedScalarTypes {
                        left: u64_ty,
                        right: value.scalar_type(),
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
                leaf => leaf.validate_leaf()?,
            }
        }
        Ok(())
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct PropositionContext {
    value_types: Vec<(ValueId, ScalarType)>,
    structural_places: Vec<(PlaceId, StructuralPlaceKind)>,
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

impl PropositionContext {
    #[inline]
    fn value_type(&self, id: ValueId) -> Option<ScalarType> {
        find_sorted_id(&self.value_types, id, ValueId::get)
            .ok()
            .map(|index| self.value_types[index].1)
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
        let mut sorted_values: Vec<(ValueId, ScalarType)> = value_types.into_iter().collect();
        if !sorted_values.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            sorted_values.sort_by_key(|&(id, _)| id);
            let mut write = 0usize;
            for read in 0..sorted_values.len() {
                let entry = sorted_values[read];
                if write > 0 && sorted_values[write - 1].0 == entry.0 {
                    let previous = sorted_values[write - 1].1;
                    if previous != entry.1 {
                        return Err(PropositionError::ConflictingValueType {
                            id: entry.0,
                            first: previous,
                            second: entry.1,
                        });
                    }
                } else {
                    sorted_values[write] = entry;
                    write += 1;
                }
            }
            sorted_values.truncate(write);
        }

        let mut sorted_places: Vec<(PlaceId, StructuralPlaceKind)> =
            structural_places.into_iter().collect();
        if !sorted_places.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            sorted_places.sort_by_key(|&(id, _)| id);
            let mut write_place = 0usize;
            for read in 0..sorted_places.len() {
                let entry = sorted_places[read];
                if write_place > 0 && sorted_places[write_place - 1].0 == entry.0 {
                    let previous = sorted_places[write_place - 1].1;
                    if previous != entry.1 {
                        return Err(PropositionError::ConflictingStructuralPlaceKind {
                            id: entry.0,
                            first: previous,
                            second: entry.1,
                        });
                    }
                } else {
                    sorted_places[write_place] = entry;
                    write_place += 1;
                }
            }
            sorted_places.truncate(write_place);
        }

        Ok(Self {
            value_types: sorted_values,
            structural_places: sorted_places,
        })
    }

    pub fn validate(&self, proposition: &Proposition) -> Result<(), PropositionError> {
        proposition.validate()?;
        self.validate_value_terms(proposition)
    }

    fn validate_value_terms(&self, proposition: &Proposition) -> Result<(), PropositionError> {
        let mut context = std::borrow::Cow::Borrowed(self);
        Self::validate_value_terms_bounded(&mut context, proposition, INLINE_PROP_VALIDATE_DEPTH)
    }

    fn validate_leaf_value_terms(&self, proposition: &Proposition) -> Result<(), PropositionError> {
        match proposition {
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_) => Ok(()),
            Proposition::DeclarationIdentity(clause) => {
                for source in clause.float_sources() {
                    self.validate_term(source)?;
                }
                for value in &clause.values {
                    match &value.operand {
                        crate::ClauseOperand::Scalar(term) => self.validate_term(term)?,
                        crate::ClauseOperand::ProjectedInput(subject) => {
                            if self.place_kind(subject.root).is_none() {
                                return Err(PropositionError::UnknownStructuralPlace(subject.root));
                            }
                            for index in subject.indices() {
                                self.validate_term(index)?;
                            }
                        }
                        crate::ClauseOperand::Input(subject)
                            if self.place_kind(subject.root()).is_none() =>
                        {
                            return Err(PropositionError::UnknownStructuralPlace(subject.root()));
                        }
                        _ => {}
                    }
                }
                Ok(())
            }
            Proposition::FloatIntegerConversion(clause) => {
                self.validate_term(&clause.source)?;
                self.validate_term(&clause.result)
            }
            Proposition::IeeeFloatIntegerExact { source, .. }
            | Proposition::IntegerIeeeFloatExact { source, .. } => self.validate_term(source),
            crate::ordered_comparison_operands!(left, right) => {
                self.validate_term(left)?;
                self.validate_term(right)
            }
            crate::integer_math_comparison_operands!(left, right) => {
                self.validate_integer_math_term(left)?;
                self.validate_integer_math_term(right)
            }
            Proposition::IeeeFloatComparison { left, right, .. } => {
                for field in [left, right] {
                    if self.place_kind(field.root).is_none() {
                        return Err(PropositionError::UnknownStructuralPlace(field.root));
                    }
                }
                Ok(())
            }
            Proposition::ScalarIeeeFloatComparison { left, right, .. } => {
                self.validate_term(left)?;
                self.validate_term(right)
            }
            Proposition::StructuralCaseMembership { subject, .. } => {
                if self.place_kind(subject.root).is_none() {
                    return Err(PropositionError::UnknownStructuralPlace(subject.root));
                }
                Ok(())
            }
            Proposition::ContentConservation(conservation) => {
                self.validate_content_term(conservation.left())?;
                self.validate_content_term(conservation.right())
            }
            Proposition::PortWritten { port, byte } => {
                self.validate_term(port)?;
                self.validate_term(byte)
            }
            Proposition::ModelSpecificWritten { index, value } => {
                self.validate_term(index)?;
                self.validate_term(value)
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

    fn validate_value_terms_bounded(
        context: &mut std::borrow::Cow<'_, Self>,
        proposition: &Proposition,
        depth: u8,
    ) -> Result<(), PropositionError> {
        if depth == 0 {
            return Self::validate_value_terms_iterative(context, proposition);
        }
        match proposition {
            Proposition::IsMere(inner) | Proposition::Squash(inner) | Proposition::Boxed(inner) => {
                Self::validate_value_terms_bounded(context, inner.as_ref(), depth - 1)
            }
            Proposition::Universal { binder, body, .. } => {
                let previous = context
                    .to_mut()
                    .set_place_kind(*binder, StructuralPlaceKind::Parameter { position: 0 });
                let result = Self::validate_value_terms_bounded(context, body.as_ref(), depth - 1);
                if let Some(previous) = previous {
                    context.to_mut().set_place_kind(*binder, previous);
                } else {
                    context.to_mut().remove_place_kind(*binder);
                }
                result
            }
            Proposition::Conjunction(propositions) | Proposition::Disjunction(propositions) => {
                for member in propositions {
                    Self::validate_value_terms_bounded(context, member, depth - 1)?;
                }
                Ok(())
            }
            Proposition::Implication {
                premise,
                conclusion,
            } => {
                Self::validate_value_terms_bounded(context, premise.as_ref(), depth - 1)?;
                Self::validate_value_terms_bounded(context, conclusion.as_ref(), depth - 1)
            }
            leaf => context.validate_leaf_value_terms(leaf),
        }
    }

    #[cold]
    fn validate_value_terms_iterative(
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
                Proposition::Conjunction(propositions) | Proposition::Disjunction(propositions) => {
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
                leaf => context.validate_leaf_value_terms(leaf)?,
            }
        }
        Ok(())
    }

    #[inline]
    fn validate_integer_math_term(&self, term: &IntegerMathTerm) -> Result<(), PropositionError> {
        self.validate_integer_math_term_bounded(term, INLINE_PROP_VALIDATE_DEPTH)
    }

    fn validate_integer_math_term_bounded(
        &self,
        term: &IntegerMathTerm,
        depth: u8,
    ) -> Result<(), PropositionError> {
        if depth == 0 {
            return self.validate_integer_math_term_iterative(term);
        }
        match term {
            IntegerMathTerm::Embed(term) => self.validate_term(term),
            IntegerMathTerm::MathValue { source_type, value } => {
                let Some(expected) = self.value_type(*value) else {
                    return Err(PropositionError::UnknownValue(*value));
                };
                let actual = ScalarType::Integer(*source_type);
                if expected != actual {
                    return Err(PropositionError::ValueTypeMismatch {
                        id: *value,
                        expected,
                        actual,
                    });
                }
                Ok(())
            }
            IntegerMathTerm::IntegerLiteral(_) => Ok(()),
            IntegerMathTerm::Add(left, right)
            | IntegerMathTerm::Subtract(left, right)
            | IntegerMathTerm::Multiply(left, right)
            | IntegerMathTerm::Quotient(left, right)
            | IntegerMathTerm::Remainder(left, right) => {
                self.validate_integer_math_term_bounded(left, depth - 1)?;
                self.validate_integer_math_term_bounded(right, depth - 1)
            }
            IntegerMathTerm::ShiftLeft { value, count } => {
                self.validate_integer_math_term_bounded(value, depth - 1)?;
                self.validate_integer_math_term_bounded(count, depth - 1)
            }
        }
    }

    #[cold]
    fn validate_integer_math_term_iterative(
        &self,
        term: &IntegerMathTerm,
    ) -> Result<(), PropositionError> {
        let mut pending = Vec::new();
        let mut next = Some(term);
        while let Some(term) = next.take().or_else(|| pending.pop()) {
            match term {
                IntegerMathTerm::Embed(term) => self.validate_term(term)?,
                IntegerMathTerm::MathValue { source_type, value } => {
                    let Some(expected) = self.value_type(*value) else {
                        return Err(PropositionError::UnknownValue(*value));
                    };
                    let actual = ScalarType::Integer(*source_type);
                    if expected != actual {
                        return Err(PropositionError::ValueTypeMismatch {
                            id: *value,
                            expected,
                            actual,
                        });
                    }
                }
                IntegerMathTerm::IntegerLiteral(_) => {}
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

    #[inline]
    fn validate_term(&self, term: &ScalarTerm) -> Result<(), PropositionError> {
        match term {
            ScalarTerm::Value { id, scalar_type } => {
                let Some(expected) = self.value_type(*id) else {
                    return Err(PropositionError::UnknownValue(*id));
                };
                if expected != *scalar_type {
                    return Err(PropositionError::ValueTypeMismatch {
                        id: *id,
                        expected,
                        actual: *scalar_type,
                    });
                }
                Ok(())
            }
            ScalarTerm::Boolean(_)
            | crate::scalar_integer_literal!()
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Application { .. } => Ok(()),
            _ => self.validate_term_bounded(term, INLINE_PROP_VALIDATE_DEPTH),
        }
    }

    fn validate_term_bounded(&self, term: &ScalarTerm, depth: u8) -> Result<(), PropositionError> {
        if depth == 0 {
            return self.validate_term_iterative(term);
        }
        match term {
            ScalarTerm::Value { id, scalar_type } => {
                let Some(expected) = self.value_type(*id) else {
                    return Err(PropositionError::UnknownValue(*id));
                };
                if expected != *scalar_type {
                    return Err(PropositionError::ValueTypeMismatch {
                        id: *id,
                        expected,
                        actual: *scalar_type,
                    });
                }
                Ok(())
            }
            ScalarTerm::StructuralRead { root, path, .. } => {
                if self.place_kind(*root).is_none() {
                    return Err(PropositionError::UnknownStructuralPlace(*root));
                }
                for projection in path {
                    if let crate::ScalarReadProjection::Index(index) = projection {
                        self.validate_term_bounded(index, depth - 1)?;
                    }
                }
                Ok(())
            }
            crate::scalar_term_predicate_quint_pattern!(root, ..) => {
                let Some(kind) = self.place_kind(*root) else {
                    return Err(PropositionError::UnknownStructuralPlace(*root));
                };
                if term.field_version() == Some(ContentPlaceVersion::Entry)
                    && !matches!(kind, StructuralPlaceKind::Parameter { .. })
                {
                    return Err(PropositionError::EntryNonInputStructuralPlace(*root));
                }
                Ok(())
            }
            ScalarTerm::Boolean(_)
            | crate::scalar_integer_literal!()
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Application { .. } => Ok(()),
            ScalarTerm::DeclarationApplication { arguments, .. } => {
                for argument in arguments {
                    self.validate_term_bounded(argument, depth - 1)?;
                }
                Ok(())
            }
            crate::scalar_term_unary_operand!(operand) => {
                self.validate_term_bounded(operand, depth - 1)
            }
            crate::scalar_term_binary_operands!(left, right) => {
                self.validate_term_bounded(left, depth - 1)?;
                self.validate_term_bounded(right, depth - 1)
            }
        }
    }

    #[cold]
    fn validate_term_iterative(&self, term: &ScalarTerm) -> Result<(), PropositionError> {
        let mut pending = Vec::new();
        let mut next = Some(term);
        while let Some(term) = next.take().or_else(|| pending.pop()) {
            match term {
                ScalarTerm::Value { id, scalar_type } => {
                    let Some(expected) = self.value_type(*id) else {
                        return Err(PropositionError::UnknownValue(*id));
                    };
                    if expected != *scalar_type {
                        return Err(PropositionError::ValueTypeMismatch {
                            id: *id,
                            expected,
                            actual: *scalar_type,
                        });
                    }
                }
                ScalarTerm::StructuralRead { root, .. } => {
                    if self.place_kind(*root).is_none() {
                        return Err(PropositionError::UnknownStructuralPlace(*root));
                    }
                    term.push_operands_reversed(&mut pending);
                }
                crate::scalar_term_predicate_quint_pattern!(root, ..) => {
                    let Some(kind) = self.place_kind(*root) else {
                        return Err(PropositionError::UnknownStructuralPlace(*root));
                    };
                    if term.field_version() == Some(ContentPlaceVersion::Entry)
                        && !matches!(kind, StructuralPlaceKind::Parameter { .. })
                    {
                        return Err(PropositionError::EntryNonInputStructuralPlace(*root));
                    }
                }
                ScalarTerm::Boolean(_)
                | crate::scalar_integer_literal!()
                | ScalarTerm::IeeeFloatLiteral(_) => {}
                _ => term.push_operands_reversed(&mut pending),
            }
        }
        Ok(())
    }
}

fn require_same_type(left: &ScalarTerm, right: &ScalarTerm) -> Result<(), PropositionError> {
    left.validate()?;
    right.validate()?;
    if left.scalar_type() != right.scalar_type() {
        return Err(PropositionError::MismatchedScalarTypes {
            left: left.scalar_type(),
            right: right.scalar_type(),
        });
    }
    Ok(())
}

fn require_ieee_float_operands(
    format: IeeeFloatFormat,
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    left.validate()?;
    right.validate()?;
    let expected = ScalarType::IeeeFloat(format);
    if left.scalar_type() != expected || right.scalar_type() != expected {
        return Err(PropositionError::ScalarIeeeFloatOperandTypeMismatch {
            expected,
            left: left.scalar_type(),
            right: right.scalar_type(),
        });
    }
    Ok(())
}

fn require_same_integer_type(
    left: &ScalarTerm,
    right: &ScalarTerm,
) -> Result<(), PropositionError> {
    require_same_type(left, right)?;
    if !matches!(left.scalar_type(), ScalarType::Integer(_)) {
        return Err(PropositionError::OrderedComparisonRequiresIntegers(
            left.scalar_type(),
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
