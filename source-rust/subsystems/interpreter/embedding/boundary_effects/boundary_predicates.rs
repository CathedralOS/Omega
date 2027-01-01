// Closed evaluation of boundary `scalar_requires` on entry and `scalar_ensures`
// on completion against concrete arguments, returned values, and observable storage.

use closed_predicates::ClosedIntegerEvaluator;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, IntegerMathTerm, IntegerValue, PlaceId, Proposition,
    PropositionContext, ScalarReadProjection, ScalarTerm, ScalarType, StructuralPlaceKind,
};
use terminal_psi::{BoundaryMachineDeclaration, StructuralArgument};

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    TerminalAggregateValue, TerminalScalarValue, TerminalStructuralValue,
};
use crate::engine::execution::TerminalExecution;
use terminal_semantics::substitution::substitute_proposition_values_with;

pub(crate) fn scalar_literals(
    arguments: &[TerminalScalarValue],
) -> Result<Vec<ScalarTerm>, TerminalInterpretError> {
    arguments.iter().map(scalar_literal).collect()
}

fn scalar_literal(argument: &TerminalScalarValue) -> Result<ScalarTerm, TerminalInterpretError> {
    argument
        .literal()
        .ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
            "machine values have no mathematical literal",
        ))
}

// An `UndeterminedNaN` has no concrete bit pattern, so it cannot become a
// `ScalarTerm` literal; instead we leave its value reference unbound and supply
// `FloatMeaning::NaN` via `bound_meaning` when evaluating IEEE comparisons.
enum BoundScalar {
    Literal(ScalarTerm),
    UndeterminedNaN(semantic_vocabulary::IeeeFloatFormat),
}

impl BoundScalar {
    fn new(value: &TerminalScalarValue) -> Result<Self, TerminalInterpretError> {
        if let TerminalScalarValue::UndeterminedNaN(format) = value {
            return Ok(Self::UndeterminedNaN(*format));
        }
        let literal = scalar_literal(value)?;
        literal.validate().map_err(|_| malformed())?;
        Ok(Self::Literal(literal))
    }
}

fn bound_meaning(
    source: &ScalarTerm,
    arguments: &[BoundScalar],
) -> Option<numerics::float_semantics::FloatMeaning> {
    let ScalarTerm::Value { id, scalar_type } = source else {
        return None;
    };
    // :OneBasedContractValueIds — Boundary contract formals (and the optional
    // scalar result appended after them) use 1-based `ValueId`s matching the
    // 0-based `arguments` slice.
    let index = usize::try_from(id.get()).ok()?.checked_sub(1)?;
    match arguments.get(index)? {
        BoundScalar::UndeterminedNaN(format) if scalar_type.as_ieee_float() == Some(*format) => {
            Some(numerics::float_semantics::FloatMeaning::NaN)
        }
        BoundScalar::Literal(_) | BoundScalar::UndeterminedNaN(_) => None,
    }
}

fn scalar_bindings(
    boundary: &BoundaryMachineDeclaration,
    arguments: &[TerminalScalarValue],
) -> Result<(Vec<terminal_psi::ValueDeclaration>, Vec<BoundScalar>), TerminalInterpretError> {
    let parameters = boundary
        .scalar_contract_parameters()
        .ok_or_else(malformed)?;
    if arguments.len() != parameters.len()
        || arguments
            .iter()
            .zip(&parameters)
            .any(|(actual, parameter)| actual.scalar_type() != parameter.scalar_type)
    {
        return Err(malformed());
    }
    let arguments = arguments
        .iter()
        .map(BoundScalar::new)
        .collect::<Result<_, _>>()?;
    Ok((parameters, arguments))
}

fn bind_scalars(
    predicate: &Proposition,
    arguments: &[BoundScalar],
) -> Result<Proposition, TerminalInterpretError> {
    substitute_proposition_values_with(predicate, &|identity| {
        // :OneBasedContractValueIds
        let index = usize::try_from(identity.get()).ok()?.checked_sub(1)?;
        match arguments.get(index)? {
            BoundScalar::Literal(literal) => Some(literal),
            BoundScalar::UndeterminedNaN(_) => None,
        }
    })
    .map_err(|_| malformed())
}

pub(crate) fn validate_input_requirements(
    boundary: &BoundaryMachineDeclaration,
    arguments: &[crate::boundary::values::TerminalScalarValue],
    execution: &TerminalExecution<'_>,
    structural_arguments: &[StructuralArgument],
    structural_values: &[TerminalStructuralValue],
) -> Result<(), crate::boundary::errors::TerminalInterpretError> {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    if boundary.scalar_requires.is_empty() {
        return Ok(());
    }
    let (parameters, arguments) = scalar_bindings(boundary, arguments)?;
    closed_predicates::check_predicate_evaluation_size(boundary.scalar_requires.iter()).map_err(
        |_| {
            TerminalInterpretError::UnsupportedSemanticVariant(
                "boundary input requirement evaluation exceeds the resource limit",
            )
        },
    )?;
    let context = PropositionContext::from_value_types_and_places(
        parameters
            .iter()
            .map(|parameter| (parameter.id, parameter.scalar_type)),
        boundary.structural_parameters.iter().map(|parameter| {
            (
                parameter.place,
                StructuralPlaceKind::Parameter {
                    position: parameter.position,
                },
            )
        }),
    )
    .map_err(|_| malformed())?;
    let mut integers = ClosedIntegerEvaluator::default();
    let observations = ArgumentObservations {
        execution,
        boundary,
        arguments: structural_arguments,
        values: structural_values,
        result: None,
        byte_result: None,
        phase: ObservationPhase::Entry,
    };
    for requirement in &boundary.scalar_requires {
        if requirement.validate().is_err() || context.validate(requirement).is_err() {
            return Err(malformed());
        }
        let requirement = bind_scalars(requirement, &arguments)?;
        match observations.evaluate(&requirement, &arguments, &mut integers)? {
            Some(true) => {}
            Some(false) => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "boundary input requirement is false for this invocation",
                ));
            }
            None => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "boundary input requirement has no supported closed evaluation",
                ));
            }
        }
    }
    Ok(())
}

/// Imported normal results must support the declaration's scalar promises
/// before caller values or borrowed storage are committed. Unobserved
/// storage predicates remain unknown, never assumed from an earlier image.
/// A shared borrow is observed: the host cannot write it, so the caller's
/// storage is already its completion image (`ObservationPhase::Completion`).
pub(crate) fn validate_output_guarantees(
    boundary: &BoundaryMachineDeclaration,
    arguments: &[TerminalScalarValue],
    returned: &crate::TerminalEffectResult,
    execution: &TerminalExecution<'_>,
    structural_arguments: &[StructuralArgument],
    structural_values: &[TerminalStructuralValue],
) -> Result<(), TerminalInterpretError> {
    if boundary.scalar_ensures.is_empty() {
        return Ok(());
    }
    let (mut parameters, mut arguments) = scalar_bindings(boundary, arguments)?;
    if let Some(result) = boundary.scalar_contract_result() {
        let crate::TerminalEffectResult::Scalar(value) = returned else {
            return Err(malformed());
        };
        if value.scalar_type() != result.scalar_type {
            return Err(malformed());
        }
        parameters.push(result);
        arguments.push(BoundScalar::new(value)?);
    }
    closed_predicates::check_predicate_evaluation_size(boundary.scalar_ensures.iter()).map_err(
        |_| {
            TerminalInterpretError::UnsupportedSemanticVariant(
                "boundary output guarantee evaluation exceeds the resource limit",
            )
        },
    )?;
    let result_place = boundary
        .structural_contract_result()
        .map(|(place, _)| (place, StructuralPlaceKind::Result));
    let context = PropositionContext::from_value_types_and_places(
        parameters
            .iter()
            .map(|parameter| (parameter.id, parameter.scalar_type)),
        boundary
            .structural_parameters
            .iter()
            .map(|parameter| {
                (
                    parameter.place,
                    StructuralPlaceKind::Parameter {
                        position: parameter.position,
                    },
                )
            })
            .chain(result_place),
    )
    .map_err(|_| malformed())?;
    let mut integers = ClosedIntegerEvaluator::default();
    let observations = ArgumentObservations {
        execution,
        boundary,
        arguments: structural_arguments,
        values: structural_values,
        result: match (boundary.structural_contract_result(), returned) {
            (Some((place, ty)), crate::TerminalEffectResult::Aggregate(value)) => {
                if value.structural_type != ty {
                    return Err(malformed());
                }
                Some((place, value))
            }
            _ => None,
        },
        byte_result: match (boundary.structural_contract_result(), returned) {
            (Some((place, _)), crate::TerminalEffectResult::ByteSequence(value)) => {
                Some((place, value.bytes()))
            }
            _ => None,
        },
        phase: ObservationPhase::Completion,
    };
    for guarantee in &boundary.scalar_ensures {
        if guarantee.validate().is_err() || context.validate(guarantee).is_err() {
            return Err(malformed());
        }
        let guarantee = bind_scalars(guarantee, &arguments)?;
        match observations.evaluate(&guarantee, &arguments, &mut integers)? {
            Some(true) => {}
            Some(false) => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "boundary output guarantee is false for this invocation",
                ));
            }
            None => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "boundary output guarantee has no supported closed evaluation",
                ));
            }
        }
    }
    Ok(())
}

/// When a boundary clause reads its structural arguments.
#[derive(Clone, Copy, PartialEq, Eq)]
enum ObservationPhase {
    /// Input requirements read every readable argument before the call.
    Entry,
    /// Output guarantees read only shared borrows after the call. A
    /// mutable or write-only borrow's completion contents are not yet
    /// committed and an owned argument has moved. The returned aggregate
    /// supplies its own completion image.
    Completion,
}

struct ArgumentObservations<'execution, 'artifact, 'call> {
    execution: &'execution TerminalExecution<'artifact>,
    boundary: &'call BoundaryMachineDeclaration,
    arguments: &'call [StructuralArgument],
    values: &'call [TerminalStructuralValue],
    result: Option<(PlaceId, &'call TerminalAggregateValue)>, // Populated only on Completion when the host returns an Aggregate.
    byte_result: Option<(PlaceId, &'call [u8])>, // Populated only on Completion when the host returns a ByteSequence.
    phase: ObservationPhase,
}

impl ArgumentObservations<'_, '_, '_> {
    fn evaluate(
        &self,
        predicate: &Proposition,
        arguments: &[BoundScalar],
        integers: &mut ClosedIntegerEvaluator,
    ) -> Result<Option<bool>, TerminalInterpretError> {
        let exhausted = match self.phase {
            ObservationPhase::Entry => {
                "boundary input requirement evaluation exceeds the resource limit"
            }
            ObservationPhase::Completion => {
                "boundary output guarantee evaluation exceeds the resource limit"
            }
        };
        // Close each leaf as the shared walk reaches it. A deciding child
        // still skips later siblings; an unknown child does not.
        closed_predicates::closed_guard_with(predicate, |leaf| {
            let mut closed = leaf.clone();
            self.close_predicate(&mut closed)?;
            closed_predicates::closed_guard_with_float_meanings(&closed, integers, &|term| {
                bound_meaning(term, arguments)
            })
            .map_err(|_| TerminalInterpretError::UnsupportedSemanticVariant(exhausted))
        })
    }

    /// The argument position whose storage this phase may read at `root`.
    fn observed_argument(&self, root: PlaceId) -> Result<Option<usize>, TerminalInterpretError> {
        let position = self
            .boundary
            .structural_parameters
            .iter()
            .position(|parameter| parameter.place == root);
        match (self.phase, position) {
            (ObservationPhase::Entry, None) => Err(malformed()),
            (ObservationPhase::Entry, Some(position)) => Ok(Some(position)),
            (ObservationPhase::Completion, position) => Ok(position.filter(|position| {
                self.boundary.structural_parameters[*position].access
                    == terminal_psi::StructuralAccess::SharedBorrow
            })),
        }
    }

    fn close_predicate(&self, predicate: &mut Proposition) -> Result<(), TerminalInterpretError> {
        match predicate {
            Proposition::StructuralCaseMembership { subject, case } => {
                if let Some((result, value)) = self.result
                    && subject.root() == result
                    && let Some(observed) = value.case_at_path(subject.path())
                {
                    *predicate = if observed == *case {
                        Proposition::Truth
                    } else {
                        Proposition::Falsehood
                    };
                }
            }
            semantic_vocabulary::ordered_comparison_operands!(left, right)
            | Proposition::ScalarIeeeFloatComparison { left, right, .. } => {
                self.close_scalar(left)?;
                self.close_scalar(right)?;
            }
            semantic_vocabulary::integer_math_comparison_operands!(left, right) => {
                self.close_mathematical_integer(left)?;
                self.close_mathematical_integer(right)?;
            }
            Proposition::FloatIntegerConversion(clause) => {
                self.close_scalar(&mut clause.source)?;
                self.close_scalar(&mut clause.result)?;
            }
            Proposition::IeeeFloatIntegerExact { source, .. }
            | Proposition::IntegerIeeeFloatExact { source, .. } => {
                self.close_scalar(source)?;
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::Conjunction(_)
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => {}
        }
        Ok(())
    }

    fn close_mathematical_integer(
        &self,
        term: &mut IntegerMathTerm,
    ) -> Result<(), TerminalInterpretError> {
        if let IntegerMathTerm::Embed(scalar) = term {
            self.close_scalar(scalar)?;
        } else {
            for operand in term.operands_mut() {
                self.close_mathematical_integer(operand)?;
            }
        }
        Ok(())
    }

    fn close_scalar(&self, term: &mut ScalarTerm) -> Result<(), TerminalInterpretError> {
        for operand in term.operands_mut() {
            self.close_scalar(operand)?;
        }
        let observed = match term {
            ScalarTerm::StructuralRead {
                version,
                root,
                path,
                scalar_type,
            } => {
                // At completion only a shared input is still its entry image.
                // A result has no entry image, even when it reuses input storage.
                if *version == semantic_vocabulary::ContentPlaceVersion::Entry
                    && self.observed_argument(*root)?.is_none()
                {
                    return Err(malformed());
                }
                let mut selected = Vec::with_capacity(path.len());
                let selectors = match path.as_slice() {
                    [
                        prefix @ ..,
                        ScalarReadProjection::Extent | ScalarReadProjection::Alignment,
                    ] => prefix,
                    path => path,
                };
                for segment in selectors {
                    selected.push(match segment {
                        ScalarReadProjection::Static(segment) => *segment,
                        ScalarReadProjection::Referent => CanonicalStructuralPathSegment::Referent,
                        ScalarReadProjection::Index(index) => {
                            let (_, value) = index.integer_value().ok_or(malformed())?;
                            let index = match value {
                                IntegerValue::Unsigned(value) => u64::try_from(value),
                                IntegerValue::Signed(value) => u64::try_from(value),
                            }
                            .map_err(|_| malformed())?;
                            CanonicalStructuralPathSegment::FixedIndex(index)
                        }
                        ScalarReadProjection::Extent | ScalarReadProjection::Alignment => {
                            return Err(malformed());
                        }
                    });
                }
                match path.last() {
                    Some(ScalarReadProjection::Extent) => {
                        let ScalarType::Integer(carrier) = scalar_type else {
                            return Err(malformed());
                        };
                        self.read_extent(*root, &selected, *carrier)?
                    }
                    Some(ScalarReadProjection::Alignment) => {
                        self.read_alignment(*root, &selected, *scalar_type)?
                    }
                    _ => self.read(*root, &selected, *scalar_type)?,
                }
            }
            ScalarTerm::ByteSequencePredicate {
                predicate,
                root,
                path,
            } => {
                if let Some((result_place, bytes)) = self.byte_result
                    && *root == result_place
                    && path.is_empty()
                {
                    Some(TerminalScalarValue::BooleanBits(
                        predicate.holds_for(bytes),
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))
                } else {
                    let Some(position) = self.observed_argument(*root)? else {
                        return Ok(());
                    };
                    let parameter = &self.boundary.structural_parameters[position];
                    if parameter.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "boundary byte predicate cannot read a write-only argument",
                        ));
                    }
                    let mut source = self.arguments.get(position).ok_or(malformed())?.clone();
                    source.path.extend(
                        terminal_semantics::canonical_structural_storage_path(
                            self.execution.program.structural_types(),
                            parameter.structural_type,
                            path,
                        )
                        .ok_or(malformed())?,
                    );
                    source.access = terminal_psi::StructuralAccess::SharedBorrow;
                    let bytes = self.execution.observed_byte_sequence(&source)?;
                    Some(TerminalScalarValue::BooleanBits(
                        predicate.holds_for(bytes.bytes()),
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))
                }
            }
            ScalarTerm::ViewExtent {
                root,
                path,
                scalar_type,
            } => self.read_extent(*root, path, *scalar_type)?,
            ScalarTerm::BooleanField {
                root, path, width, ..
            } => self.read(*root, path, ScalarType::BooleanBits(*width))?,
            ScalarTerm::IntegerField {
                version: _,
                root,
                path,
                scalar_type,
            } => self.read(*root, path, ScalarType::Integer(*scalar_type))?,
            ScalarTerm::IeeeFloatField {
                root, path, format, ..
            } => self.read(*root, path, ScalarType::IeeeFloat(*format))?,
            ScalarTerm::DeclarationApplication { .. }
            | ScalarTerm::Application { .. }
            | ScalarTerm::IeeeFloatLiteral(_)
            | ScalarTerm::Value { .. }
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
            | ScalarTerm::Integer { .. }
            | ScalarTerm::WrappingIntegerAdd { .. }
            | ScalarTerm::SaturatingIntegerAdd { .. }
            | ScalarTerm::WrappingIntegerSubtract { .. }
            | ScalarTerm::SaturatingIntegerSubtract { .. }
            | ScalarTerm::WrappingIntegerMultiply { .. }
            | ScalarTerm::SaturatingIntegerMultiply { .. }
            | ScalarTerm::WideInteger { .. }
            | ScalarTerm::IeeeFloatBits { .. } => None,
        };
        if let Some(value) = observed {
            *term = scalar_literal(&value)?;
        }
        Ok(())
    }

    fn read_alignment(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        let Some(position) = self.observed_argument(root)? else {
            return Ok(None);
        };
        let parameter = &self.boundary.structural_parameters[position];
        let ScalarType::Integer(carrier) = scalar_type else {
            return Err(malformed());
        };
        if !terminal_psi::StorageLocationQuery::Alignment.admits_result(scalar_type)
            || parameter.access == terminal_psi::StructuralAccess::WriteOnlyBorrow
        {
            return Err(malformed());
        }
        let mut source = self.arguments.get(position).ok_or(malformed())?.clone();
        let relative = terminal_semantics::canonical_structural_storage_path(
            self.execution.program.structural_types(),
            parameter.structural_type,
            path,
        )
        .ok_or(malformed())?;
        source.path.extend_from_slice(&relative);
        source.access = terminal_psi::StructuralAccess::SharedBorrow;
        let alignment = self.execution.observed_location_alignment(
            &source,
            parameter.structural_type,
            &relative,
        )?;
        Ok(Some(TerminalScalarValue::Integer {
            scalar_type: carrier,
            value: IntegerValue::Unsigned(u128::from(alignment)),
        }))
    }

    fn read_extent(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        carrier: semantic_vocabulary::IntegerType,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        use terminal_psi::{StructuralAccess, StructuralTypeShape};
        let Some(position) = self.observed_argument(root)? else {
            return Ok(None);
        };
        let parameter = &self.boundary.structural_parameters[position];
        let actual = self.arguments.get(position).ok_or(malformed())?;
        self.values.get(position).ok_or(malformed())?;
        let relative = terminal_semantics::canonical_structural_storage_path(
            self.execution.program.structural_types(),
            parameter.structural_type,
            path,
        )
        .ok_or(malformed())?;
        let mut source = actual.clone();
        source.path.extend(relative);
        let access = match parameter.access {
            StructuralAccess::Owned
            | StructuralAccess::SharedBorrow
            | StructuralAccess::MutableBorrow => {
                self.execution
                    .validate_descriptor_borrow(&source, StructuralAccess::SharedBorrow)?;
                StructuralAccess::SharedBorrow
            }
            StructuralAccess::WriteOnlyBorrow => {
                if source
                    .path
                    .iter()
                    .any(|step| matches!(step, terminal_psi::StructuralPathSegment::Referent))
                {
                    return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                        "boundary write-only descriptor extent cannot cross a reference",
                    ));
                }
                StructuralAccess::WriteOnlyBorrow
            }
        };
        source.access = access;
        let selected =
            self.execution
                .resolve_live_projection(source.place, &source.path, access)?;
        let length = match self
            .execution
            .program
            .structural_types()
            .get(&selected.structural_type)
            .map(|row| &row.shape)
        {
            Some(StructuralTypeShape::ElementView { .. }) => u64::try_from(
                self.execution
                    .element_view_argument(&source, &selected)?
                    .len(),
            )
            .map_err(|_| malformed())?,
            Some(StructuralTypeShape::ByteSequence(_))
                if access != StructuralAccess::WriteOnlyBorrow =>
            {
                let binding = self.execution.byte_descriptor_binding(&source, &selected)?;
                self.execution.byte_descriptor_length(&binding, &selected)?
            }
            _ => {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "boundary extent requires an observable live view descriptor",
                ));
            }
        };
        let value = match carrier.sign() {
            semantic_vocabulary::IntegerSign::Signed => IntegerValue::Signed(i128::from(length)),
            semantic_vocabulary::IntegerSign::Unsigned => {
                IntegerValue::Unsigned(u128::from(length))
            }
        };
        if !carrier.admits(value) {
            return Err(malformed());
        }
        Ok(Some(TerminalScalarValue::Integer {
            scalar_type: carrier,
            value,
        }))
    }

    fn read(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        let Some(position) = self.observed_argument(root)? else {
            return Ok(None);
        };
        let parameter = &self.boundary.structural_parameters[position];
        if !matches!(
            parameter.access,
            terminal_psi::StructuralAccess::Owned
                | terminal_psi::StructuralAccess::SharedBorrow
                | terminal_psi::StructuralAccess::MutableBorrow
        ) {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "boundary input predicate cannot observe a write-only argument",
            ));
        }
        let argument = self.arguments.get(position).ok_or(malformed())?;
        let value = self.values.get(position).ok_or(malformed())?;
        let path = terminal_semantics::canonical_structural_storage_path(
            self.execution.program.structural_types(),
            parameter.structural_type,
            path,
        )
        .ok_or(malformed())?;
        self.execution
            .read_primitive_argument(argument, value, &path, scalar_type)
            .map(Some)
    }
}

pub(crate) use closed_predicates::closed_guard;

#[cfg(test)]
pub(crate) mod tests {
    use super::{ArgumentObservations, ObservationPhase, closed_guard};
    use closed_predicates::ClosedIntegerEvaluator;
    use semantic_vocabulary::{
        IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, Proposition, PropositionId,
        ScalarTerm,
    };

    fn unknown() -> Proposition {
        Proposition::Atom(PropositionId::new(1).unwrap())
    }

    fn binary32(bits: u32) -> ScalarTerm {
        ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(bits))
    }

    fn float_guard(kind: IeeeFloatComparisonKind, left: u32, right: u32) -> Proposition {
        Proposition::ScalarIeeeFloatComparison {
            kind,
            format: IeeeFloatFormat::Binary32,
            left: binary32(left),
            right: binary32(right),
        }
    }

    fn empty_execution() -> crate::engine::execution::TerminalExecution<'static> {
        crate::engine::execution::TerminalExecution::start_with_program(
            crate::engine::calls::frames::tests::empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap()
    }

    /// Scalar guarantees of a boundary with no structural arguments.
    fn validate_output(
        boundary: &terminal_psi::BoundaryMachineDeclaration,
        arguments: &[crate::TerminalScalarValue],
        returned: &crate::TerminalEffectResult,
    ) -> Result<(), crate::TerminalInterpretError> {
        super::validate_output_guarantees(
            boundary,
            arguments,
            returned,
            &empty_execution(),
            &[],
            &[],
        )
    }

    #[test]
    fn completion_observes_only_shared_borrows() {
        // A host cannot write a shared borrow, so its storage after the
        // call is what a guarantee names. A mutable borrow's contents are
        // not committed yet, and a place that is no argument (the result)
        // has nothing to read: both stay unknown after the call. Before
        // it, every argument is readable and an unknown place is malformed.
        use semantic_vocabulary::PlaceId;
        use terminal_psi::{StructuralAccess, StructuralParameterDeclaration};
        let execution = empty_execution();
        let mut boundary = idle_boundary();
        let parameter = |place, position, access| StructuralParameterDeclaration {
            place: PlaceId::new(place).unwrap(),
            position,
            structural_type: semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
        };
        boundary.structural_parameters = vec![
            parameter(1, 0, StructuralAccess::SharedBorrow),
            parameter(2, 1, StructuralAccess::MutableBorrow),
        ];
        let observed = |phase| {
            let observations = ArgumentObservations {
                execution: &execution,
                boundary: &boundary,
                arguments: &[],
                values: &[],
                result: None,
                byte_result: None,
                phase,
            };
            [1, 2, 3].map(|place| {
                observations
                    .observed_argument(PlaceId::new(place).unwrap())
                    .ok()
            })
        };
        assert_eq!(
            observed(ObservationPhase::Completion),
            [Some(Some(0)), Some(None), Some(None)]
        );
        assert_eq!(
            observed(ObservationPhase::Entry),
            [Some(Some(0)), Some(Some(1)), None]
        );
    }

    #[test]
    fn closed_guard_keeps_a_deciding_child_beside_an_unknown_sibling() {
        // `false && unknown` is false, and a true conclusion does not
        // depend on an unknown premise. The interpreter walker used to
        // stop at the first unknown.
        let mut integers = ClosedIntegerEvaluator::default();
        let conjunction = Proposition::Conjunction(vec![Proposition::Falsehood, unknown()]);
        let implication = Proposition::Implication {
            premise: Box::new(unknown()),
            conclusion: Box::new(Proposition::Truth),
        };
        assert_eq!(
            (
                closed_guard(&conjunction, &mut integers).unwrap(),
                closed_guard(&implication, &mut integers).unwrap(),
            ),
            (Some(false), Some(true))
        );
    }

    #[test]
    fn input_observations_false_conjunct_ignores_child_order() {
        let program = crate::engine::calls::frames::tests::empty_program();
        let execution = crate::engine::execution::TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let boundary = idle_boundary();
        let observations = ArgumentObservations {
            execution: &execution,
            boundary: &boundary,
            arguments: &[],
            values: &[],
            result: None,
            byte_result: None,
            phase: ObservationPhase::Entry,
        };
        let mut integers = ClosedIntegerEvaluator::default();
        let false_then_unknown = Proposition::Conjunction(vec![Proposition::Falsehood, unknown()]);
        let unknown_then_false = Proposition::Conjunction(vec![unknown(), Proposition::Falsehood]);
        assert_eq!(
            observations
                .evaluate(&false_then_unknown, &[], &mut integers)
                .unwrap(),
            Some(false)
        );
        assert_eq!(
            observations
                .evaluate(&unknown_then_false, &[], &mut integers)
                .unwrap(),
            Some(false)
        );
    }

    #[test]
    fn float_guard_decides_literal_ieee_comparison() {
        // Binary32 1.0 is less than 2.0, and a NaN is not equal to itself.
        // Build-time admission decides these same two guards.
        let mut integers = ClosedIntegerEvaluator::default();
        assert_eq!(
            closed_guard(
                &float_guard(IeeeFloatComparisonKind::LessThan, 0x3f80_0000, 0x4000_0000),
                &mut integers,
            )
            .unwrap(),
            Some(true)
        );
        assert_eq!(
            closed_guard(
                &float_guard(IeeeFloatComparisonKind::Equal, 0x7fc0_0000, 0x7fc0_0000),
                &mut integers,
            )
            .unwrap(),
            Some(false)
        );
        let mismatched = Proposition::ScalarIeeeFloatComparison {
            kind: IeeeFloatComparisonKind::LessThan,
            format: IeeeFloatFormat::Binary32,
            left: binary32(0x3f80_0000),
            right: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary64(0x4000_0000_0000_0000)),
        };
        assert_eq!(closed_guard(&mismatched, &mut integers).unwrap(), None);
    }

    #[test]
    fn undetermined_nan_closes_meaning_and_ieee_boundary_promises() {
        use crate::{TerminalEffectResult, TerminalScalarValue};
        use semantic_vocabulary::{ClauseIdentity, ScalarType, ValueId};

        let format = IeeeFloatFormat::Binary32;
        let scalar = ScalarType::IeeeFloat(format);
        let mut boundary = idle_boundary();
        boundary.result = terminal_psi::BoundaryMachineResult::Scalar(scalar.into());
        let returned = ScalarTerm::value(ValueId::new(1).unwrap(), scalar);
        let actual = TerminalEffectResult::Scalar(TerminalScalarValue::UndeterminedNaN(format));
        let ieee = |kind| Proposition::ScalarIeeeFloatComparison {
            kind,
            format,
            left: returned.clone(),
            right: returned.clone(),
        };
        boundary.scalar_ensures = vec![
            Proposition::DeclarationIdentity(
                ClauseIdentity::float_conversion_roundtrip(
                    returned.clone(),
                    IeeeFloatFormat::Binary64,
                )
                .unwrap(),
            ),
            ieee(IeeeFloatComparisonKind::NotEqual),
        ];
        validate_output(&boundary, &[], &actual).unwrap();
        boundary.scalar_ensures = vec![ieee(IeeeFloatComparisonKind::Equal)];
        assert!(matches!(
            validate_output(&boundary, &[], &actual),
            Err(crate::TerminalInterpretError::UnsupportedSemanticVariant(
                "boundary output guarantee is false for this invocation"
            ))
        ));
        assert!(
            TerminalScalarValue::UndeterminedNaN(format)
                .literal()
                .is_none()
        );
    }

    #[test]
    fn a_boundary_guarantee_observes_the_returned_case() {
        use semantic_vocabulary::{StructuralCaseId, StructuralCaseSubject, StructuralTypeId};
        use terminal_psi::{
            BoundaryMachineResult, BoundaryStructuralResultDeclaration, StructuralMultiplicity,
        };

        let mut boundary = idle_boundary();
        let structural_type_id = StructuralTypeId::new(1).unwrap();
        boundary.result = BoundaryMachineResult::Structural(BoundaryStructuralResultDeclaration {
            structural_type: structural_type_id,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
        });
        let (place, _) = boundary.structural_contract_result().unwrap();
        let expected = StructuralCaseId::new(1).unwrap();
        boundary.scalar_ensures = vec![Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::new(place, Vec::new()),
            case: expected,
        }];
        let returned = |selected| {
            crate::TerminalEffectResult::Aggregate(crate::TerminalAggregateValue::from_scalars(
                structural_type_id,
                selected,
                Vec::new(),
            ))
        };
        validate_output(&boundary, &[], &returned(Some(expected))).unwrap();
        assert!(matches!(
            validate_output(&boundary, &[], &returned(StructuralCaseId::new(2))),
            Err(crate::TerminalInterpretError::UnsupportedSemanticVariant(
                "boundary output guarantee is false for this invocation"
            ))
        ));
        assert!(matches!(
            validate_output(&boundary, &[], &returned(None)),
            Err(crate::TerminalInterpretError::UnsupportedSemanticVariant(
                "boundary output guarantee has no supported closed evaluation"
            ))
        ));
    }

    #[test]
    fn boundary_scalar_postconditions_use_actual_formals_and_result() {
        use crate::{TerminalEffectResult, TerminalInterpretError, TerminalScalarValue};
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};
        let carrier = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let kind = ScalarType::Integer(carrier);
        let scalar = |value| TerminalScalarValue::Integer {
            scalar_type: carrier,
            value: IntegerValue::Unsigned(value),
        };
        let mut declaration = idle_boundary();
        declaration.parameter_order = vec![terminal_psi::BoundaryParameterKind::Scalar];
        declaration.scalar_parameters = vec![kind];
        declaration.result = terminal_psi::BoundaryMachineResult::Scalar(kind.into());
        declaration.scalar_ensures = vec![Proposition::Equal(
            ScalarTerm::value(ValueId::new(2).unwrap(), kind),
            ScalarTerm::value(ValueId::new(1).unwrap(), kind),
        )];
        validate_output(
            &declaration,
            &[scalar(17)],
            &TerminalEffectResult::Scalar(scalar(17)),
        )
        .unwrap();
        let false_return = validate_output(
            &declaration,
            &[scalar(17)],
            &TerminalEffectResult::Scalar(scalar(18)),
        )
        .unwrap_err();
        declaration.scalar_ensures = vec![unknown()];
        let unknown_return = validate_output(
            &declaration,
            &[scalar(17)],
            &TerminalEffectResult::Scalar(scalar(17)),
        )
        .unwrap_err();
        declaration.scalar_ensures = vec![Proposition::Equal(
            ScalarTerm::value(ValueId::new(3).unwrap(), kind),
            ScalarTerm::value(ValueId::new(2).unwrap(), kind),
        )];
        let foreign_formal = validate_output(
            &declaration,
            &[scalar(17)],
            &TerminalEffectResult::Scalar(scalar(17)),
        )
        .unwrap_err();
        let observed = [
            (
                "false returned value",
                false_return,
                "boundary output guarantee is false for this invocation",
            ),
            (
                "unknown promise",
                unknown_return,
                "boundary output guarantee has no supported closed evaluation",
            ),
        ];
        for (name, verdict, _) in &observed {
            eprintln!("{name}: {verdict:?}");
        }
        eprintln!("foreign formal: {foreign_formal:?}");
        for (name, verdict, expected) in observed {
            assert!(
                matches!(verdict, TerminalInterpretError::UnsupportedSemanticVariant(reason) if reason == expected),
                "{name}: {verdict:?}"
            );
        }
        assert!(
            matches!(
                foreign_formal,
                TerminalInterpretError::VerifiedOperationMalformed { .. }
            ),
            "{foreign_formal:?}"
        );
        let mut unit = idle_boundary();
        unit.scalar_ensures = vec![Proposition::Truth];
        validate_output(&unit, &[], &TerminalEffectResult::Unit).unwrap();
    }

    pub(crate) fn idle_boundary() -> terminal_psi::BoundaryMachineDeclaration {
        let identity = terminal_psi::TerminalIdentityIndex(0);
        terminal_psi::BoundaryMachineDeclaration {
            numeric_intrinsic: None,
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            declaration: None,
            role: terminal_psi::BoundaryDeclarationRole::Callable,
            id: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            kind: semantic_vocabulary::BoundaryRequirementKind::Machine,
            completion: semantic_vocabulary::BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: terminal_psi::NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order: Vec::new(),
            scalar_parameters: Vec::new(),
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result: terminal_psi::BoundaryMachineResult::Unit,
            requires: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            result_lifetimes: None,
            reference_outputs: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_synchronous_entries: Vec::new(),
            published_service_ceiling: Vec::new(),
        }
    }
}
