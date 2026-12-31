// Tracks byte-sequence predicate sets across parameters, literals, subslices,
// concatenations, and calls, and provides per-machine scalar constant folding.

use crate::runtime_structural_path_tip;
use semantic_vocabulary::StructuralTypeId;
use semantic_vocabulary::{BlockId, PlaceId, StructuralPlaceKind};
use std::cell::OnceCell;
use terminal_psi::Operation;
use terminal_psi::StructuralMultiplicity;
use terminal_psi::StructuralPathSegment;
use terminal_psi::call_structural_pair_pattern;
use terminal_psi::{
    ByteSequencePredicate, ByteSequencePredicateSet, OperationKind, StructuralAccess,
    StructuralArgument, StructuralParameterDeclaration, StructuralTypeShape, TerminalMachine,
    TerminalModule, live_field_by_id,
};

pub fn byte_predicate_requirement(
    required: ByteSequencePredicateSet,
    established: ByteSequencePredicateSet,
    root: PlaceId,
    path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
) -> semantic_vocabulary::Proposition {
    use semantic_vocabulary::{Proposition, ScalarTerm};
    let missing = established.missing(required);
    if missing.is_empty() {
        return Proposition::Truth;
    }
    let mut requirements = missing.predicates().map(|predicate| {
        Proposition::Equal(
            ScalarTerm::ByteSequencePredicate {
                predicate,
                root,
                path: path.to_vec(),
            },
            ScalarTerm::Boolean(true),
        )
    });
    let count = missing.bits().count_ones() as usize;
    if count == 1 {
        return requirements.next().expect("one missing byte predicate");
    }
    let mut clauses = Vec::with_capacity(count);
    clauses.extend(requirements);
    if !clauses.is_sorted() {
        clauses.sort_unstable();
    }
    Proposition::Conjunction(clauses)
}

pub(crate) fn byte_field_root(
    module: &TerminalModule,
    machine: &TerminalMachine,
    source: PlaceId,
) -> Option<(StructuralTypeId, StructuralAccess)> {
    if machine
        .entry_claims
        .iter()
        .any(|claim| claim.input == source)
        || machine
            .content_entry_claims
            .iter()
            .any(|claim| claim.input.root == source)
    {
        return None;
    }
    let place = machine.structural_place(source)?;
    let parameter = match place.kind {
        StructuralPlaceKind::Parameter { .. } | StructuralPlaceKind::BlockParameter { .. } => {
            crate::storage::arrival_storage::arrival_parameter(machine, source)?
        }
        StructuralPlaceKind::OperationResult {
            producer,
            structural_type,
        } => {
            let operation = machine.operation(producer)?;
            let result = operation.result.structural()?;
            return (result.place == source
                && result.structural_type == structural_type
                && matches!(
                    result.multiplicity,
                    StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
                )
                && pure_byte_qualifications(
                    module.types.structural_types.iter(),
                    module.types.structural_domains.iter(),
                    structural_type,
                    &result.qualifications,
                    &result.projected_qualifications,
                )
                && result.qualification_establishments.is_empty()
                && result.claims.is_empty())
            .then_some((structural_type, StructuralAccess::Owned));
        }
        _ => return None,
    };
    (matches!(
        parameter.multiplicity,
        StructuralMultiplicity::Unrestricted | StructuralMultiplicity::Affine
    ) && pure_byte_qualifications(
        module.types.structural_types.iter(),
        module.types.structural_domains.iter(),
        parameter.structural_type,
        &parameter.qualifications,
        &parameter.projected_qualifications,
    ))
    .then_some((parameter.structural_type, parameter.access))
}

pub fn byte_parameter_predicates(
    module: &TerminalModule,
    parameter: &StructuralParameterDeclaration,
) -> Option<ByteSequencePredicateSet> {
    byte_parameter_predicates_from_domains(&module.types.structural_domains, parameter)
}

pub(crate) fn byte_parameter_predicates_from_domains(
    domains: &[terminal_psi::StructuralDomainDeclaration],
    parameter: &StructuralParameterDeclaration,
) -> Option<ByteSequencePredicateSet> {
    byte_parameter_predicates_in(domains.iter(), parameter)
}

pub fn byte_parameter_predicates_in<'domain>(
    domains: impl Iterator<Item = &'domain terminal_psi::StructuralDomainDeclaration> + Clone,
    parameter: &StructuralParameterDeclaration,
) -> Option<ByteSequencePredicateSet> {
    if !parameter.projected_qualifications.is_empty() {
        return None;
    }
    byte_qualification_predicates_in(
        domains,
        parameter.structural_type,
        &parameter.qualifications,
    )
}

/// The octet predicate may represent only its own complete logical
/// theory, never an additional generic clause on the same domain.
pub(crate) fn primitive_byte_domain_theory_matches(
    domain: &terminal_psi::StructuralDomainDeclaration,
) -> bool {
    if !domain.complete_predicate_theory {
        return false;
    }
    let Some(primitive) = domain.byte_predicate else {
        return false;
    };
    let Some(theory) = &domain.predicate else {
        return true;
    };
    if theory.proposition == semantic_vocabulary::Proposition::Truth {
        return true;
    }
    matches!(
        &theory.proposition,
        semantic_vocabulary::Proposition::Equal(
            semantic_vocabulary::ScalarTerm::ByteSequencePredicate {
                predicate,
                root,
                path,
            },
            semantic_vocabulary::ScalarTerm::Boolean(true),
        ) if *predicate == primitive && *root == theory.subject && path.is_empty()
    )
}

pub fn byte_qualification_predicates_in<'domain>(
    domains: impl Iterator<Item = &'domain terminal_psi::StructuralDomainDeclaration> + Clone,
    carrier: StructuralTypeId,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
) -> Option<ByteSequencePredicateSet> {
    if qualifications.is_empty() {
        return Some(ByteSequencePredicateSet::EMPTY);
    }
    if qualifications.len() > 1 && qualifications.windows(2).any(|pair| pair[0] >= pair[1]) {
        return None;
    }
    let mut predicates = ByteSequencePredicateSet::EMPTY;
    for identity in qualifications {
        let domain = domains.clone().find(|domain| domain.id == *identity)?;
        if domain.carrier != carrier
            || domain.content_projection.is_some()
            || domain.establishment_routes.is_some()
            || !domain.has_no_required_memberships()
            || !primitive_byte_domain_theory_matches(domain)
        {
            return None;
        }
        predicates.insert(domain.byte_predicate?);
    }
    Some(predicates)
}

pub fn byte_predicate_carrier<'types>(
    types: impl crate::StructuralDeclarations<'types>,
    carrier: StructuralTypeId,
) -> bool {
    let Some(declaration) = types.unique(carrier) else {
        return false;
    };
    match declaration.shape {
        StructuralTypeShape::ByteSequence(_) => true,
        StructuralTypeShape::FixedArray { element, .. } => {
            types.unique(element).is_some_and(|row| {
                matches!(row.shape, StructuralTypeShape::PrimitiveScalar(
                    semantic_vocabulary::ScalarType::Integer(integer)
                ) if integer.sign() == semantic_vocabulary::IntegerSign::Unsigned && integer.bits() == Some(8) && !integer.is_address())
            })
        }
        _ => false,
    }
}

pub fn pure_byte_qualifications<'types, 'domain>(
    types: impl crate::StructuralDeclarations<'types>,
    domains: impl Iterator<Item = &'domain terminal_psi::StructuralDomainDeclaration> + Clone,
    root: StructuralTypeId,
    whole: &[semantic_vocabulary::StructuralDomainId],
    projected: &[terminal_psi::StructuralPathQualification],
) -> bool {
    (whole.is_empty()
        || byte_predicate_carrier(types.clone(), root)
            && byte_qualification_predicates_in(domains.clone(), root, whole).is_some())
        && projected.iter().all(|row| {
            crate::qualification_path_carrier(types.clone(), root, &row.path).is_some_and(
                |carrier| {
                    byte_predicate_carrier(types.clone(), carrier)
                        && byte_qualification_predicates_in(domains.clone(), carrier, &[row.domain])
                            .is_some()
                },
            )
        })
}

fn operation_producer(
    machine: &TerminalMachine,
    source: PlaceId,
) -> Option<(&Operation, StructuralTypeId)> {
    machine.producing_operation(source)
}

fn authenticated_call_result<'machine>(
    module: &TerminalModule,
    machine: &'machine TerminalMachine,
    source: PlaceId,
) -> Option<&'machine terminal_psi::StructuralOperationResult> {
    let (operation, structural_type) = operation_producer(machine, source)?;
    let signature = match &operation.kind {
        call_structural_pair_pattern!(callee, ..) => module
            .invocation_machine_contract(*callee, operation.required_contract)?
            .result
            .structural()?,
        OperationKind::CallMachine { contract, .. } => {
            if operation.required_contract.is_some() {
                return None;
            }
            let callable = module.execution.callables.contract(*contract)?;
            // The callable's public result owns the guarantee. Its shape
            // columns and declared lifetime frontier must agree before an
            // operation annotation can establish any byte predicate.
            crate::references::callable_reference_result(&module.types.structural_types, callable)
                .ok()?;
            callable.proof_result.structural()?
        }
        _ => return None,
    };
    let result = operation.result.structural()?;
    (result.place == source
        && result.structural_type == structural_type
        && signature.structural_type == structural_type
        && result.multiplicity == StructuralMultiplicity::Unrestricted
        && signature.multiplicity == result.multiplicity
        && signature.qualifications == result.qualifications
        && signature.projected_qualifications.is_empty()
        && signature.reference_sources.is_empty()
        && result.projected_qualifications.is_empty()
        && result.qualification_establishments.is_empty()
        && result.claims.is_empty())
    .then_some(result)
}

pub fn byte_owned_call_result<'machine>(
    module: &TerminalModule,
    machine: &'machine TerminalMachine,
    source: PlaceId,
) -> Option<&'machine terminal_psi::StructuralOperationResult> {
    let result = authenticated_call_result(module, machine, source)?;
    module
        .types
        .structural_types
        .iter()
        .any(|declaration| {
            declaration.id == result.structural_type
                && declaration.shape.is_bounded_owned_byte_sequence()
        })
        .then_some(result)
}

pub fn byte_owned_result_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    source: PlaceId,
) -> Option<ByteSequencePredicateSet> {
    let declaration = machine.structural_place(source)?;
    let StructuralPlaceKind::OperationResult {
        structural_type, ..
    } = declaration.kind
    else {
        return None;
    };
    if !module
        .structural_type(structural_type)
        .is_some_and(|declaration| declaration.is_bounded_owned_byte_sequence())
    {
        return None;
    }
    byte_result_predicates(module, machine, source)
}

fn byte_result_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    source: PlaceId,
) -> Option<ByteSequencePredicateSet> {
    let (operation, structural_type) = operation_producer(machine, source)?;
    let result = if matches!(
        operation.kind,
        call_structural_pair_pattern!(..) | OperationKind::CallMachine { .. }
    ) {
        authenticated_call_result(module, machine, source)?
    } else {
        let result = operation.result.structural()?;
        (result.place == source
            && result.structural_type == structural_type
            && result.multiplicity == StructuralMultiplicity::Unrestricted
            && result.projected_qualifications.is_empty()
            && result.qualification_establishments.is_empty()
            && result.claims.is_empty())
        .then_some(result)?
    };
    if !module
        .structural_type(structural_type)
        .is_some_and(|declaration| declaration.shape.is_owned_or_shared_byte_carrier())
    {
        return None;
    }
    let mut predicates = byte_qualification_predicates_in(
        module.types.structural_domains.iter(),
        structural_type,
        &result.qualifications,
    )?;
    match &operation.kind {
        call_structural_pair_pattern!(callee, ..) => {
            if let Some(contract) =
                module.invocation_machine_contract(*callee, operation.required_contract)
                && let Some(callee_result) = contract.result.structural()
            {
                shared_clause_byte_predicates(
                    contract.ensures.iter().map(|clause| &clause.proposition),
                    callee_result.place,
                    &mut predicates,
                );
            }
        }
        OperationKind::CallMachine { contract, .. } => {
            if let Some(callable) = module.execution.callables.contract(*contract)
                && let Some(callee_result) = callable.proof_result.structural()
            {
                shared_clause_byte_predicates(
                    callable
                        .proof
                        .ensures
                        .iter()
                        .map(|clause| &clause.proposition),
                    callee_result.place,
                    &mut predicates,
                );
            }
        }
        terminal_psi::OperationKind::CpuSupports { .. }
        | terminal_psi::OperationKind::ActivateTaskRegister { .. }
        | terminal_psi::OperationKind::PackedIntegerUnary { .. }
        | terminal_psi::OperationKind::PackedIntegerBinary { .. }
        | terminal_psi::OperationKind::PackedIntegerTernary { .. }
        | terminal_psi::OperationKind::PackedFloatUnary { .. }
        | terminal_psi::OperationKind::PackedFloatBinary { .. }
        | terminal_psi::OperationKind::PackedFloatTernary { .. }
        | terminal_psi::OperationKind::ReadTaskRegister { .. }
        | terminal_psi::OperationKind::ReloadSegmentDescriptors { .. }
        | terminal_psi::OperationKind::ReadSegmentSelector { .. }
        | terminal_psi::OperationKind::ReadScalarApplication { .. }
        | terminal_psi::OperationKind::EstablishNativeCodeLayout { .. }
        | terminal_psi::OperationKind::MachineAddress { .. }
        | terminal_psi::OperationKind::BorrowAt { .. }
        | terminal_psi::OperationKind::UpgradeMutability { .. }
        | terminal_psi::OperationKind::StorageAddress { .. }
        | terminal_psi::OperationKind::StorageAlignment { .. }
        | terminal_psi::OperationKind::FixedArrayLength { .. }
        | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
        | terminal_psi::OperationKind::FxState { .. }
        | terminal_psi::OperationKind::EstablishAccessReference { .. }
        | terminal_psi::OperationKind::EstablishReference { .. }
        | terminal_psi::OperationKind::ReleaseReference { .. }
        | terminal_psi::OperationKind::EstablishScalarArray { .. }
        | terminal_psi::OperationKind::EstablishActivationClaim { .. }
        | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
        | terminal_psi::OperationKind::SplitActivationClaim { .. }
        | terminal_psi::OperationKind::MergeActivationClaim { .. }
        | terminal_psi::OperationKind::EstablishStructuralArray { .. }
        | terminal_psi::OperationKind::EstablishZeroedStructural { .. }
        | terminal_psi::OperationKind::EstablishStructuralLocal { .. }
        | terminal_psi::OperationKind::EstablishPrimitiveLocal { .. }
        | terminal_psi::OperationKind::PrimitiveScalarRead { .. }
        | terminal_psi::OperationKind::StructuralByteSequenceFieldLength { .. }
        | terminal_psi::OperationKind::StructuralByteSequenceFieldByteStore { .. }
        | terminal_psi::OperationKind::WriteOnlyPrimitiveStore { .. }
        | terminal_psi::OperationKind::ByteSequenceStore { .. }
        | terminal_psi::OperationKind::StructuralByteSequenceFieldStore { .. }
        | terminal_psi::OperationKind::StructuralByteViewFieldStore { .. }
        | terminal_psi::OperationKind::StructuralByteSequenceFieldRead { .. }
        | terminal_psi::OperationKind::StructuralScalarFieldStore { .. }
        | terminal_psi::OperationKind::MoveStructuralField { .. }
        | terminal_psi::OperationKind::StoreStructuralField { .. }
        | terminal_psi::OperationKind::EstablishScalarCase { .. }
        | terminal_psi::OperationKind::EstablishStructuralCase { .. }
        | terminal_psi::OperationKind::StructuralCaseMembership { .. }
        | terminal_psi::OperationKind::MoveStructuralValue { .. }
        | terminal_psi::OperationKind::DecomposeStructuralValue { .. }
        | terminal_psi::OperationKind::TransformContent { .. }
        | terminal_psi::OperationKind::StructuralLeafCopy { .. }
        | terminal_psi::OperationKind::StructuralCaseLeafCopy { .. }
        | terminal_psi::OperationKind::EstablishByteSequenceConcatenation { .. }
        | terminal_psi::OperationKind::EstablishByteSequenceLiteral { .. }
        | terminal_psi::OperationKind::ByteSequenceLength { .. }
        | terminal_psi::OperationKind::ByteSequenceRead { .. }
        | terminal_psi::OperationKind::ByteSequenceWrite { .. }
        | terminal_psi::OperationKind::ByteSequenceSubslice { .. }
        | terminal_psi::OperationKind::ByteSequencePredicate { .. }
        | terminal_psi::OperationKind::ByteSequenceEqual { .. }
        | terminal_psi::OperationKind::EstablishElementView { .. }
        | terminal_psi::OperationKind::EstablishMutableElementView { .. }
        | terminal_psi::OperationKind::ElementViewLength { .. }
        | terminal_psi::OperationKind::ElementViewRead { .. }
        | terminal_psi::OperationKind::ElementViewSubslice { .. }
        | terminal_psi::OperationKind::ElementViewFixedArray { .. }
        | terminal_psi::OperationKind::ElementViewWrite { .. }
        | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
        | terminal_psi::OperationKind::EstablishRecord { .. }
        | terminal_psi::OperationKind::SelectMachine { .. }
        | terminal_psi::OperationKind::Call { .. }
        | terminal_psi::OperationKind::CallUnit { .. }
        | terminal_psi::OperationKind::CallStructuralScalar { .. }
        | terminal_psi::OperationKind::BoundaryCall { .. }
        | terminal_psi::OperationKind::PortWrite { .. }
        | terminal_psi::OperationKind::RegisterAccess { .. }
        | terminal_psi::OperationKind::IntegerConstant { .. }
        | terminal_psi::OperationKind::BooleanConstant { .. }
        | terminal_psi::OperationKind::IeeeFloatConstant { .. }
        | terminal_psi::OperationKind::FloatResultPolicy { .. }
        | terminal_psi::OperationKind::IeeeFloatCompare { .. }
        | terminal_psi::OperationKind::ScalarRepresentationView { .. }
        | terminal_psi::OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
        | terminal_psi::OperationKind::ScalarStructuralField { .. }
        | terminal_psi::OperationKind::BooleanNot { .. }
        | terminal_psi::OperationKind::BooleanEqual { .. }
        | terminal_psi::OperationKind::IntegerEqual { .. }
        | terminal_psi::OperationKind::IntegerLessThan { .. }
        | terminal_psi::OperationKind::IntegerLessOrEqual { .. }
        | terminal_psi::OperationKind::IntegerBitwiseNot { .. }
        | terminal_psi::OperationKind::IntegerBitOp { .. }
        | terminal_psi::OperationKind::IntegerWiden { .. }
        | terminal_psi::OperationKind::IntegerExactCast { .. }
        | terminal_psi::OperationKind::IntegerBitwiseAnd { .. }
        | terminal_psi::OperationKind::IntegerBitwiseOr { .. }
        | terminal_psi::OperationKind::IntegerBitwiseXor { .. }
        | terminal_psi::OperationKind::WrappingIntegerShiftLeft { .. }
        | terminal_psi::OperationKind::WrappingIntegerShiftRight { .. }
        | terminal_psi::OperationKind::ExactIntegerShiftLeft { .. }
        | terminal_psi::OperationKind::ExactIntegerShiftRight { .. }
        | terminal_psi::OperationKind::ExactIntegerAdd { .. }
        | terminal_psi::OperationKind::ExactIntegerSubtract { .. }
        | terminal_psi::OperationKind::ExactIntegerMultiply { .. }
        | terminal_psi::OperationKind::ExactIntegerDivide { .. }
        | terminal_psi::OperationKind::ExactIntegerRemainder { .. }
        | terminal_psi::OperationKind::WrappingIntegerDivide { .. }
        | terminal_psi::OperationKind::WrappingIntegerRemainder { .. }
        | terminal_psi::OperationKind::SaturatingIntegerDivide { .. }
        | terminal_psi::OperationKind::SaturatingIntegerRemainder { .. }
        | terminal_psi::OperationKind::WrappingIntegerAdd { .. }
        | terminal_psi::OperationKind::SaturatingIntegerAdd { .. }
        | terminal_psi::OperationKind::WrappingIntegerSubtract { .. }
        | terminal_psi::OperationKind::SaturatingIntegerSubtract { .. }
        | terminal_psi::OperationKind::WrappingIntegerMultiply { .. }
        | terminal_psi::OperationKind::SaturatingIntegerMultiply { .. }
        | terminal_psi::OperationKind::TrappingInteger { .. }
        | terminal_psi::OperationKind::AtomicAccess { .. }
        | terminal_psi::OperationKind::AtomicFence { .. }
        | terminal_psi::OperationKind::ScalarSelect { .. }
        | terminal_psi::OperationKind::ScalarClassify { .. }
        | terminal_psi::OperationKind::ScalarDeclassify { .. }
        | terminal_psi::OperationKind::ReclassifyStorage { .. } => {}
    }
    Some(predicates)
}

pub fn shared_byte_field_copy_predicates<'a>(
    types: impl crate::StructuralDeclarations<'a>,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<ByteSequencePredicateSet> {
    let (StructuralPathSegment::Field(identity), parent_path) = path.split_last()? else {
        return None;
    };
    let parent = runtime_structural_path_tip(types.clone(), root, parent_path)?;
    let fields = parent.shape.record_fields()?;
    let field = terminal_psi::live_field_by_identity(fields, *identity)?;
    if !field
        .field_type
        .byte_sequence_carrier()
        .is_some_and(|carrier| carrier.is_shared_readable_view())
    {
        return None;
    }
    Some(field.field_type.byte_predicates())
}

/// Read the predicates of the actual argument, including a stored view
/// projection. A write-only argument supplies no observation of its bytes.
pub fn byte_sequence_argument_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    source: &terminal_psi::StructuralArgument,
) -> Option<ByteSequencePredicateSet> {
    if source.access == StructuralAccess::WriteOnlyBorrow {
        return None;
    }
    if let Some(predicates) = super::fixed_arrays::argument_predicates(module, machine, source) {
        return Some(predicates);
    }
    if source.path.is_empty() {
        return byte_sequence_source_predicates(module, machine, source.place);
    }
    let (root, access) = byte_field_root(module, machine, source.place)?;
    if access == StructuralAccess::WriteOnlyBorrow {
        return None;
    }
    shared_byte_field_copy_predicates(module.types.structural_types.iter(), root, &source.path)
}

/// Recover facts about the bytes a shared view reads. An entry view
/// must keep the same contents on every path. A view of a fixed array
/// can use facts proved about that array when the view was formed.
pub fn incoming_byte_sequence_argument_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    position: crate::descriptor_results::DescriptorPosition,
    source: &terminal_psi::StructuralArgument,
) -> Option<ByteSequencePredicateSet> {
    if source.access == StructuralAccess::WriteOnlyBorrow || !source.path.is_empty() {
        return None;
    }
    // The fixed-array proof requires the exact producer immediately
    // before this use, or an owned arrival proved on every incoming edge.
    if let Some(facts) = super::fixed_arrays::immediate_argument_predicates(
        module, machine, position.0, position.1, source,
    ) {
        return Some(facts);
    }
    unchanged_shared_view_predicates(module, machine, analysis, position, source.place).or_else(
        || {
            if !module
                .structural_type(machine.structural_place_type(source.place)?)?
                .shape
                .is_shared_readable_byte_view()
            {
                return None;
            }
            let mut recovered_array = false;
            let predicates = byte_sequence_source_predicates_with(
                module,
                machine,
                source.place,
                |operation, backing| {
                    let facts = super::fixed_arrays::referenced_array_predicates(
                        module, machine, analysis, operation, backing,
                    )?;
                    recovered_array |= !facts.is_empty();
                    Some(facts)
                },
            );
            predicates.filter(|_| recovered_array)
        },
    )
}

fn unchanged_shared_view_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    analysis: &mut crate::descriptor_results::DescriptorAnalysis<'_>,
    position: crate::descriptor_results::DescriptorPosition,
    source: PlaceId,
) -> Option<ByteSequencePredicateSet> {
    use crate::borrowed_storage::Projection;
    use crate::descriptor_results::{
        DescriptorCallOrigin, DescriptorLocation, DescriptorSourceOrigin,
    };

    let origins = analysis.unchanged_incoming_source_origins(
        &module.types.structural_types,
        machine.id,
        position,
        &DescriptorLocation::whole(source),
    )?;
    let mut common: Option<ByteSequencePredicateSet> = None;
    for origin in origins {
        let (entry, projection) = match origin {
            DescriptorSourceOrigin::IncomingSlot(entry) => (entry, None),
            DescriptorSourceOrigin::IncomingContents { query, projection } => {
                (query.exact_location()?, Some(projection))
            }
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument {
                source,
                projection,
            }) => (DescriptorLocation::whole(source), Some(projection)),
            _ => return None,
        };
        let whole = !projection
            .as_ref()
            .is_some_and(|projection| !(*projection == Projection::new(&[])));
        if !whole && !projection.as_ref()?.is_captured_whole_descriptor_window() {
            return None;
        }
        if !entry.path.is_empty()
            || !matches!(
                machine.structural_place(entry.root)?.kind,
                StructuralPlaceKind::Parameter { .. }
            )
        {
            return None;
        }
        let formal = machine.structural_parameter(entry.root)?;
        if formal.access != StructuralAccess::SharedBorrow
            || !module
                .structural_type(formal.structural_type)?
                .shape
                .is_shared_readable_byte_view()
        {
            return None;
        }
        let mut facts = byte_sequence_argument_predicates(
            module,
            machine,
            &terminal_psi::StructuralArgument::whole(entry.root, StructuralAccess::SharedBorrow),
        )?;
        if !whole {
            facts = facts.subslice();
        }
        common = Some(match common {
            None => facts,
            Some(previous) => {
                let mut shared = ByteSequencePredicateSet::EMPTY;
                for predicate in ByteSequencePredicate::ALL {
                    let mut required = ByteSequencePredicateSet::EMPTY;
                    required.insert(predicate);
                    if previous.implies(required) && facts.implies(required) {
                        shared.insert(predicate);
                    }
                }
                shared
            }
        });
    }
    common
}

/// A transfer must establish its byte qualifications from the source.
/// Its own result annotations cannot justify the qualifications they add.
pub fn byte_transfer_qualifications_hold(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
) -> Result<Option<bool>, &'static str> {
    byte_transfer_qualifications_hold_indexed(module, machine, operation, None, false)
}

pub fn byte_transfer_qualifications_hold_indexed(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operation: &Operation,
    provided_types: Option<&crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_>>,
    canonical_ids: bool,
) -> Result<Option<bool>, &'static str> {
    let Some((source, source_path, access)) = (match &operation.kind {
        OperationKind::StructuralLeafCopy { source, path } => {
            Some((*source, path.as_slice(), StructuralAccess::SharedBorrow))
        }
        OperationKind::MoveStructuralValue { source } => {
            Some((source.place, source.path.as_slice(), source.access))
        }
        _ => None,
    }) else {
        return Ok(None);
    };
    let result = operation
        .result
        .structural()
        .ok_or("byte transfer has no structural result")?;
    if result.qualifications.is_empty() && result.projected_qualifications.is_empty() {
        return Ok(None);
    }
    let lazy_types = std::cell::LazyCell::new(|| {
        crate::descriptor_lifetimes::locations::StructuralTypeIndex::new(
            &module.types.structural_types,
        )
    });
    let mut checked = false;
    for (path, id) in result.qualifications.iter().map(|id| (&[][..], id)).chain(
        result
            .projected_qualifications
            .iter()
            .map(|row| (row.path.as_ref(), &row.domain)),
    ) {
        let domains = &module.types.structural_domains;
        let domain = if canonical_ids {
            let index = domains
                .binary_search_by_key(id, |row| row.id)
                .map_err(|_| "byte transfer domain is absent")?;
            if (index > 0 && domains[index - 1].id == *id)
                || (index + 1 < domains.len() && domains[index + 1].id == *id)
            {
                return Err("byte transfer domain is ambiguous");
            }
            &domains[index]
        } else {
            let mut matching = domains.iter().filter(|row| row.id == *id);
            let domain = matching.next().ok_or("byte transfer domain is absent")?;
            if matching.next().is_some() {
                return Err("byte transfer domain is ambiguous");
            }
            domain
        };
        if domain.byte_predicate.is_none() {
            continue;
        }
        let types: &crate::descriptor_lifetimes::locations::StructuralTypeIndex<'_> =
            provided_types.unwrap_or_else(|| &*lazy_types);
        let carrier = crate::qualification_path_carrier(types, result.structural_type, path)
            .ok_or("byte transfer qualification has no exact carrier")?;
        if !byte_predicate_carrier(types, carrier) {
            return Err("byte transfer qualification carrier is not bytes");
        }
        let required = byte_qualification_predicates_in(
            module.types.structural_domains.iter(),
            carrier,
            std::slice::from_ref(id),
        )
        .ok_or("byte transfer qualification is not a complete primitive byte domain")?;
        if source == result.place {
            return Err("byte transfer cannot use its own result as evidence");
        }
        let mut combined_path = Vec::with_capacity(source_path.len() + path.len());
        combined_path.extend_from_slice(source_path);
        combined_path.extend_from_slice(path);
        let argument = terminal_psi::StructuralArgument {
            place: source,
            path: combined_path.into(),
            access,
        };
        // A copy of an aggregate can carry an element-wise contract.
        // Match it against the original source at the selected path. A
        // wildcard is not a runtime index for a scalar byte query.
        if !argument.path.is_empty()
            && access != StructuralAccess::WriteOnlyBorrow
            && let Some((root, granted)) = byte_field_root(module, machine, source)
            && granted != StructuralAccess::WriteOnlyBorrow
            && crate::qualification_path_carrier(types, root, &argument.path) == Some(carrier)
            && let Some(projected) = (if canonical_ids {
                crate::arrival_parameter_canonical(machine, source)
            } else {
                crate::arrival_parameter(machine, source)
            })
            .map(|parameter| parameter.projected_qualifications.as_slice())
            .or_else(|| {
                machine
                    .producing_operation(source)?
                    .0
                    .result
                    .structural()
                    .map(|result| result.projected_qualifications.as_slice())
            })
            && projected.iter().any(|row| {
                row.domain == *id
                    && terminal_psi::StructuralPathQualification::selected_suffix(
                        &row.path,
                        &argument.path,
                    ) == Some(&[])
            })
        {
            checked = true;
            continue;
        }
        let supplied = byte_sequence_argument_predicates(module, machine, &argument)
            .ok_or("byte transfer source predicates are unavailable")?;
        checked = true;
        if !supplied.implies(required) {
            return Ok(Some(false));
        }
    }
    Ok(checked.then_some(true))
}

fn concatenation_operand_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    operand: &terminal_psi::control_flow::ByteSequenceOperand,
    resolve_whole: &mut impl FnMut(PlaceId) -> Option<ByteSequencePredicateSet>,
) -> Option<ByteSequencePredicateSet> {
    match operand {
        terminal_psi::control_flow::ByteSequenceOperand::Whole { source, .. } => {
            if source.access != StructuralAccess::SharedBorrow {
                return None;
            }
            if source.path.is_empty() {
                return resolve_whole(source.place);
            }
            let (root, _) = byte_field_root(module, machine, source.place)?;
            let selected = runtime_structural_path_tip(
                module.types.structural_types.iter(),
                root,
                &source.path,
            )?;
            if !matches!(selected.shape, StructuralTypeShape::ByteSequence(_)) {
                return None;
            }
            Some(
                crate::runtime_structural_field(
                    module.types.structural_types.iter(),
                    root,
                    &source.path,
                )
                .filter(|field| field.field_type.byte_sequence_carrier().is_some())
                .map_or(ByteSequencePredicateSet::EMPTY, |field| {
                    field.field_type.byte_predicates()
                }),
            )
        }
        terminal_psi::control_flow::ByteSequenceOperand::Field { source, field, .. } => {
            let (structural_type, access) = byte_field_root(module, machine, source.place)?;
            if source.access != StructuralAccess::SharedBorrow
                || !matches!(
                    access,
                    StructuralAccess::Owned | terminal_psi::borrowed_access_pair_pattern!()
                )
            {
                return None;
            }
            let declaration = runtime_structural_path_tip(
                module.types.structural_types.iter(),
                structural_type,
                &source.path,
            )?;
            let fields = declaration.shape.record_fields()?;
            let field = live_field_by_id(fields, *field)?;
            field.field_type.byte_sequence_carrier()?;
            Some(field.field_type.byte_predicates())
        }
    }
}

fn may_change_owned_source(operation: &Operation, source: PlaceId) -> bool {
    match &operation.kind {
        OperationKind::ByteSequenceWrite { destination, .. } => destination.place == source,
        OperationKind::ByteSequenceStore { destination, .. }
        | OperationKind::WriteOnlyPrimitiveStore { destination, .. }
        | OperationKind::StructuralByteSequenceFieldStore { destination, .. }
        | OperationKind::StructuralByteSequenceFieldByteStore { destination, .. }
        | OperationKind::StoreStructuralField { destination, .. } => *destination == source,
        OperationKind::MoveStructuralField { source: moved, .. } => *moved == source,
        kind => kind.structural_arguments().iter().any(|argument| {
            argument.place == source
                && matches!(
                    argument.access,
                    StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                        | StructuralAccess::Owned
                )
        }),
    }
}

/// A whole-window view has the same bytes as its source. Authenticate the
/// zero start and the immediately preceding measurement of that exact
/// descriptor; equal lengths of unrelated views establish nothing.
pub fn byte_subslice_is_whole(machine: &TerminalMachine, operation: &Operation) -> bool {
    let OperationKind::ByteSequenceSubslice {
        source,
        start,
        end,
        length,
        ..
    } = &operation.kind
    else {
        return false;
    };
    if end != length {
        return false;
    }
    let count = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .expect("u64 is valid"),
    );
    let mut locations = machine.blocks.iter().flat_map(|block| {
        block
            .operations
            .iter()
            .enumerate()
            .filter_map(move |(ordinal, candidate)| {
                (candidate.id == operation.id).then_some((block, ordinal, candidate))
            })
    });
    let Some((block, ordinal, candidate)) = locations.next() else {
        return false;
    };
    if locations.next().is_some() || candidate != operation {
        return false;
    }
    let Some(measurement) = ordinal
        .checked_sub(1)
        .and_then(|ordinal| block.operations.get(ordinal))
    else {
        return false;
    };
    if !matches!(&measurement.kind, OperationKind::ByteSequenceLength { source: measured }
        if measured == source)
        || !measurement
            .result
            .scalar_ref()
            .is_some_and(|result| result.id == *length && result.scalar_type == count)
    {
        return false;
    }
    let mut starts = machine.operations().filter(|producer| {
        producer
            .result
            .scalar_ref()
            .is_some_and(|result| result.id == *start)
    });
    let Some(zero) = starts.next() else {
        return false;
    };
    starts.next().is_none()
        && zero
            .result
            .scalar_ref()
            .is_some_and(|result| result.scalar_type == count)
        && matches!(
            zero.kind,
            OperationKind::IntegerConstant {
                value: semantic_vocabulary::IntegerValue::Unsigned(0)
            }
        )
}

type IncomingArguments<'a> = (BlockId, &'a [StructuralArgument]);

fn incoming_arguments(machine: &TerminalMachine) -> Option<Vec<IncomingArguments<'_>>> {
    let mut incoming = Vec::new();
    for block in &machine.blocks {
        for (_, target, arguments) in block.terminator.successor_edge_transfers() {
            incoming.push((target, arguments));
        }
    }
    if incoming.len() > 1 && !incoming.is_sorted_by_key(|(target, _)| *target) {
        incoming.sort_by_key(|(target, _)| *target);
    }
    Some(incoming)
}

fn equal_range_by_key<T, K: Ord>(rows: &[T], target: K, key: impl Fn(&T) -> K) -> &[T] {
    let Some(first) = rows.first() else {
        return &[];
    };
    let first_key = key(first);
    if target < first_key {
        return &[];
    }
    let last_index = rows.len() - 1;
    let last_key = key(&rows[last_index]);
    if target > last_key {
        return &[];
    }
    if target == first_key {
        if target == last_key {
            return rows;
        }
        if key(&rows[1]) != target {
            return &rows[..1];
        }
        let count = 2 + rows[2..last_index].partition_point(|row| key(row) == target);
        return &rows[..count];
    }
    if last_index <= 1 {
        return if target == last_key { &rows[1..2] } else { &[] };
    }
    let start = 1 + rows[1..last_index].partition_point(|row| key(row) < target);
    if target == last_key {
        return &rows[start..];
    }
    let tail = &rows[start..];
    if key(&tail[0]) != target {
        return &[];
    }
    if key(&tail[1]) != target {
        return &tail[..1];
    }
    let count = 2 + tail[2..tail.len() - 1].partition_point(|row| key(row) == target);
    &tail[..count]
}

fn arrivals_to<'edges, 'machine>(
    incoming: &'edges [IncomingArguments<'machine>],
    block: BlockId,
) -> Option<&'edges [IncomingArguments<'machine>]> {
    let slice = equal_range_by_key(incoming, block, |(target, _)| *target);
    (!slice.is_empty()).then_some(slice)
}

pub fn byte_sequence_source_predicates(
    module: &TerminalModule,
    machine: &TerminalMachine,
    source: PlaceId,
) -> Option<ByteSequencePredicateSet> {
    byte_sequence_source_predicates_with(module, machine, source, |_, _| None)
}

fn byte_sequence_source_predicates_with(
    module: &TerminalModule,
    machine: &TerminalMachine,
    source: PlaceId,
    mut referenced_array: impl FnMut(
        &Operation,
        &terminal_psi::StructuralArgument,
    ) -> Option<ByteSequencePredicateSet>,
) -> Option<ByteSequencePredicateSet> {
    fn source_predicates<'a>(
        module: &TerminalModule,
        machine: &'a TerminalMachine,
        source: PlaceId,
        work: usize,
        memo: &mut Vec<(PlaceId, Option<ByteSequencePredicateSet>)>,
        incoming: &OnceCell<Option<Vec<IncomingArguments<'a>>>>,
        referenced_array: &mut impl FnMut(
            &Operation,
            &terminal_psi::StructuralArgument,
        ) -> Option<ByteSequencePredicateSet>,
    ) -> Option<ByteSequencePredicateSet> {
        if let Some((_, result)) = memo.iter().find(|(place, _)| *place == source) {
            return *result;
        }
        let work = work.checked_sub(1)?;
        let place = machine.structural_place(source)?;
        let index = memo.len();
        memo.push((source, None));
        let result = (|| match place.kind {
            StructuralPlaceKind::Parameter { .. } | StructuralPlaceKind::BlockParameter { .. } => {
                let parameter =
                    crate::storage::arrival_storage::arrival_parameter(machine, source)?;
                // A join owns its shared descriptor, whose byte facts
                // arrive with the parameter just as a buffer's do.
                let owned_readable = parameter.access == StructuralAccess::Owned
                    && module
                        .structural_type(parameter.structural_type)
                        .is_some_and(|row| row.shape.is_owned_or_shared_byte_carrier());
                if !owned_readable
                    && !matches!(
                        parameter.access,
                        terminal_psi::reading_borrow_pair_pattern!()
                    )
                {
                    return None;
                }
                let mut predicates = byte_parameter_predicates(module, parameter)?;
                if matches!(place.kind, StructuralPlaceKind::Parameter { .. })
                    && parameter.access == StructuralAccess::SharedBorrow
                    && module
                        .structural_type(parameter.structural_type)
                        .is_some_and(|declaration| declaration.shape.is_shared_readable_byte_view())
                {
                    shared_entry_byte_predicates(machine, source, &mut predicates);
                }
                if let StructuralPlaceKind::BlockParameter { block, position } = place.kind
                    && parameter.access == StructuralAccess::Owned
                    && module
                        .structural_type(parameter.structural_type)
                        .is_some_and(|row| row.shape.is_shared_readable_byte_view())
                    && let Some(arrivals) = incoming
                        .get_or_init(|| incoming_arguments(machine))
                        .as_ref()
                        .and_then(|incoming| arrivals_to(incoming, block))
                {
                    // A shared view keeps the same bytes on each incoming
                    // edge, even when the edge removes a displayed domain.
                    // A fact survives only when every actual argument
                    // establishes it. Unknown or cyclic sources add nothing.
                    let mut common = ByteSequencePredicateSet::EMPTY;
                    for fact in ByteSequencePredicate::ALL {
                        common.insert(fact);
                    }
                    for (_, arguments) in arrivals {
                        let supplied = arguments
                            .get(position as usize)
                            .filter(|argument| {
                                matches!(
                                    argument.access,
                                    StructuralAccess::Owned | StructuralAccess::SharedBorrow
                                )
                            })
                            .and_then(|argument| {
                                if argument.path.is_empty() {
                                    source_predicates(
                                        module,
                                        machine,
                                        argument.place,
                                        work,
                                        memo,
                                        incoming,
                                        referenced_array,
                                    )
                                } else {
                                    byte_sequence_argument_predicates(module, machine, argument)
                                }
                            })
                            .unwrap_or(ByteSequencePredicateSet::EMPTY);
                        let mut retained = ByteSequencePredicateSet::EMPTY;
                        for fact in common.predicates() {
                            if supplied
                                .predicates()
                                .any(|candidate| candidate.implies(fact))
                            {
                                retained.insert(fact);
                            }
                        }
                        common = retained;
                        if common.is_empty() {
                            break;
                        }
                    }
                    for fact in common.predicates() {
                        predicates.insert(fact);
                    }
                }
                Some(predicates)
            }
            StructuralPlaceKind::ByteSequenceLiteral { .. } => {
                let mut producers =
                    machine
                        .operations()
                        .filter_map(|operation| match &operation.kind {
                            OperationKind::EstablishByteSequenceLiteral {
                                destination,
                                bytes,
                                ..
                            } if *destination == source => Some(bytes),
                            _ => None,
                        });
                let bytes = producers.next()?;
                if producers.next().is_some() {
                    return None;
                }
                Some(ByteSequencePredicateSet::holding(bytes))
            }
            StructuralPlaceKind::OperationResult {
                producer,
                structural_type,
            } => {
                let operation = machine.operation(producer)?;
                let result = operation.result.structural()?;
                if result.place != source || result.structural_type != structural_type {
                    return None;
                }
                if let OperationKind::EstablishElementView {
                    source: backing,
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                } = &operation.kind
                    && backing.access == StructuralAccess::SharedBorrow
                    && result.multiplicity == StructuralMultiplicity::Unrestricted
                    && result.qualifications.is_empty()
                    && result.projected_qualifications.is_empty()
                    && result.qualification_establishments.is_empty()
                    && result.claims.is_empty()
                    && module
                        .structural_type(structural_type)
                        .is_some_and(|row| row.shape.is_shared_readable_byte_view())
                {
                    return referenced_array(operation, backing).or_else(|| {
                        super::fixed_arrays::argument_predicates(module, machine, backing)
                    });
                }
                if let OperationKind::ByteSequenceSubslice {
                    source: backing, ..
                } = &operation.kind
                {
                    if result.multiplicity != StructuralMultiplicity::Unrestricted
                        || !result.qualifications.is_empty()
                        || !result.projected_qualifications.is_empty()
                        || !result.qualification_establishments.is_empty()
                        || !result.claims.is_empty()
                        || !module
                            .structural_type(structural_type)
                            .is_some_and(|declaration| {
                                declaration.shape.is_shared_readable_byte_view()
                            })
                    {
                        return None;
                    }
                    let predicates = if let Some(predicates) =
                        super::fixed_arrays::argument_predicates(module, machine, backing)
                    {
                        predicates
                    } else if backing.path.is_empty() {
                        source_predicates(
                            module,
                            machine,
                            backing.place,
                            work,
                            memo,
                            incoming,
                            referenced_array,
                        )?
                    } else {
                        byte_sequence_argument_predicates(module, machine, backing)?
                    };
                    return Some(if byte_subslice_is_whole(machine, operation) {
                        predicates
                    } else {
                        predicates.subslice()
                    });
                }
                let declared = byte_result_predicates(module, machine, source)?;
                let copy = match &operation.kind {
                    OperationKind::MoveStructuralValue { source } => {
                        Some((source.place, source.path.as_slice()))
                    }
                    OperationKind::StructuralLeafCopy { source, path } => {
                        Some((*source, path.as_slice()))
                    }
                    _ => None,
                };
                if let Some((backing, path)) = copy
                    && module
                        .structural_type(structural_type)
                        .is_some_and(|declaration| declaration.shape.is_borrowed_byte_view())
                {
                    let captured = if path.is_empty() {
                        source_predicates(
                            module,
                            machine,
                            backing,
                            work,
                            memo,
                            incoming,
                            referenced_array,
                        )?
                    } else {
                        let (root, access) = byte_field_root(module, machine, backing)?;
                        if access == StructuralAccess::WriteOnlyBorrow {
                            return None;
                        }
                        shared_byte_field_copy_predicates(
                            module.types.structural_types.iter(),
                            root,
                            path,
                        )?
                    };
                    let mut predicates = declared;
                    for predicate in captured.predicates() {
                        predicates.insert(predicate);
                    }
                    return Some(predicates);
                }
                let OperationKind::EstablishByteSequenceConcatenation { left, right, .. } =
                    &operation.kind
                else {
                    return Some(declared);
                };
                if machine
                    .operations()
                    .any(|candidate| may_change_owned_source(candidate, source))
                {
                    return byte_owned_result_predicates(module, machine, source);
                }
                let mut resolve = |source| {
                    source_predicates(
                        module,
                        machine,
                        source,
                        work,
                        memo,
                        incoming,
                        referenced_array,
                    )
                };
                Some(
                    concatenation_operand_predicates(module, machine, left, &mut resolve)?
                        .concatenation(concatenation_operand_predicates(
                            module,
                            machine,
                            right,
                            &mut resolve,
                        )?),
                )
            }
            _ => None,
        })();
        memo[index].1 = result;
        result
    }
    source_predicates(
        module,
        machine,
        source,
        machine.structural_places.len().saturating_add(1),
        &mut Vec::new(),
        &OnceCell::new(),
        &mut referenced_array,
    )
}

// An entry fact remains true of the same shared descriptor. Only a
// required positive atom establishes a predicate over its whole backing.
fn shared_entry_byte_predicates(
    machine: &TerminalMachine,
    source: PlaceId,
    predicates: &mut ByteSequencePredicateSet,
) {
    shared_clause_byte_predicates(machine.contract.requires.iter(), source, predicates);
}

fn shared_clause_byte_predicates<'a>(
    clauses: impl IntoIterator<Item = &'a semantic_vocabulary::Proposition>,
    source: PlaceId,
    predicates: &mut ByteSequencePredicateSet,
) {
    use semantic_vocabulary::{Proposition, ScalarTerm};

    let mut pending: Vec<&'a Proposition> = clauses.into_iter().collect();
    if pending.is_empty() {
        return;
    }
    while let Some(clause) = pending.pop() {
        match clause {
            Proposition::Conjunction(parts) => pending.extend(parts),
            Proposition::Equal(ScalarTerm::Boolean(true), term)
            | Proposition::Equal(term, ScalarTerm::Boolean(true)) => {
                if let ScalarTerm::ByteSequencePredicate {
                    predicate,
                    root,
                    path,
                } = term
                    && *root == source
                    && path.is_empty()
                {
                    predicates.insert(*predicate);
                }
            }
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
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
            | Proposition::ModelSpecificWritten { .. } => {}
        }
    }
}

pub fn byte_literal_qualifications_hold(
    domains: &[terminal_psi::StructuralDomainDeclaration],
    carrier: StructuralTypeId,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    bytes: &[u8],
) -> bool {
    byte_literal_qualifications_hold_in(domains.iter(), carrier, qualifications, bytes)
}

pub fn byte_literal_qualifications_hold_in<'domain>(
    domains: impl Iterator<Item = &'domain terminal_psi::StructuralDomainDeclaration> + Clone,
    carrier: StructuralTypeId,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    bytes: &[u8],
) -> bool {
    if qualifications.is_empty() {
        return true;
    }
    !(qualifications.len() > 1 && qualifications.windows(2).any(|pair| pair[0] >= pair[1]))
        && qualifications.iter().all(|identity| {
            domains
                .clone()
                .find(|domain| domain.id == *identity)
                .is_some_and(|domain| {
                    domain.carrier == carrier
                        && domain.is_pure_predicate()
                        && primitive_byte_domain_theory_matches(domain)
                        && domain
                            .byte_predicate
                            .is_some_and(|predicate| predicate.holds_for(bytes))
                })
        })
}

pub fn scalar_array_qualifications_hold<'row>(
    types: impl crate::StructuralDeclarations<'row>,
    domains: impl Iterator<Item = &'row terminal_psi::StructuralDomainDeclaration> + Clone,
    carrier: StructuralTypeId,
    qualifications: &[semantic_vocabulary::StructuralDomainId],
    elements: &[semantic_vocabulary::ValueId],
    mut literal: impl FnMut(
        semantic_vocabulary::ValueId,
    ) -> Option<(
        semantic_vocabulary::ScalarType,
        semantic_vocabulary::IntegerValue,
    )>,
) -> bool {
    if qualifications.is_empty() {
        return true;
    }
    let Some(StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    }) = crate::structural_shape(types.clone(), carrier)
    else {
        return false;
    };
    let byte_type = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
            .expect("u8 is valid"),
    );
    if u64::try_from(elements.len()).ok() != Some(*length)
        || crate::structural_shape(types.clone(), *element)
            != Some(&StructuralTypeShape::PrimitiveScalar(byte_type))
    {
        return false;
    }
    let bytes = elements
        .iter()
        .map(|element| {
            let (scalar_type, semantic_vocabulary::IntegerValue::Unsigned(value)) =
                literal(*element)?
            else {
                return None;
            };
            (scalar_type == byte_type)
                .then(|| u8::try_from(value).ok())
                .flatten()
        })
        .collect::<Option<Vec<_>>>();
    bytes.is_some_and(|bytes| {
        byte_literal_qualifications_hold_in(domains, carrier, qualifications, &bytes)
    })
}

pub enum ScalarConstantOrigin {
    Literal(
        semantic_vocabulary::ScalarType,
        semantic_vocabulary::IntegerValue,
    ),
    Incoming(Vec<semantic_vocabulary::ValueId>),
    /// One operation's typed denotation, not an expanded operand graph.
    Computed(semantic_vocabulary::ScalarTerm),
}

type KnownScalar = (
    semantic_vocabulary::ScalarType,
    semantic_vocabulary::IntegerValue,
);

enum ScalarConstantState {
    Unseen,
    Active,
    Complete(Option<KnownScalar>),
}

/// Resolve each actual scalar definition once. The prepared rows contain
/// only this owner's real IDs, so sparse or hostile IDs cannot size an arena.
/// Arithmetic stays with the existing typed evaluator; cycles and unavailable
/// inputs supply no constant.
pub struct ScalarConstants {
    values: Vec<(semantic_vocabulary::ValueId, ScalarConstantState)>, // Sorted by strictly increasing `ValueId`; populated only with this owner's declared IDs.
    valid: bool, // False if duplicate or out-of-order IDs were registered; causes all queries to fail closed with `None`.
}

impl Default for ScalarConstants {
    fn default() -> Self {
        Self {
            values: Vec::new(),
            valid: true,
        }
    }
}

fn validate_known_scalar_literal(
    value_type: semantic_vocabulary::ScalarType,
    literal: semantic_vocabulary::IntegerValue,
) -> Option<KnownScalar> {
    use semantic_vocabulary::{IntegerValue, ScalarType};
    match (value_type, literal) {
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            IntegerValue::Unsigned(value @ 0..=1),
        ) => Some((
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            IntegerValue::Unsigned(value),
        )),
        (ScalarType::Integer(integer), value)
            if integer.bits().is_some() && integer.admits(value) =>
        {
            Some((ScalarType::Integer(integer), value))
        }
        _ => None,
    }
}

impl ScalarConstants {
    pub fn for_values(values: impl IntoIterator<Item = semantic_vocabulary::ValueId>) -> Self {
        let mut values = values
            .into_iter()
            .map(|id| (id, ScalarConstantState::Unseen))
            .collect::<Vec<_>>();
        if values.len() > 1 && !values.is_sorted_by_key(|(id, _)| *id) {
            values.sort_unstable_by_key(|(id, _)| *id);
        }
        let valid = values.windows(2).all(|pair| pair[0].0 < pair[1].0);
        Self { values, valid }
    }

    pub fn registered_count(&self) -> usize {
        self.values.len()
    }

    /// A draft owner appends its actual newly declared IDs in order. An
    /// out-of-order or repeated declaration invalidates this query's scope.
    pub fn register(&mut self, id: semantic_vocabulary::ValueId) -> bool {
        if !self.valid || self.values.last().is_some_and(|(last, _)| *last >= id) {
            self.valid = false;
            return false;
        }
        self.values.push((id, ScalarConstantState::Unseen));
        true
    }

    fn index(&self, value: semantic_vocabulary::ValueId) -> Option<usize> {
        // Fast path: when ValueIds are contiguous (the common case in a machine),
        // probe the exact slot in O(1) before falling back to binary search.
        let &(first_id, _) = self.values.first()?;
        if value <= first_id {
            return (value == first_id).then_some(0);
        }
        let last_index = self.values.len() - 1;
        let last_id = self.values[last_index].0;
        if value >= last_id {
            return (value == last_id).then_some(last_index);
        }
        if last_index <= 1 {
            return None;
        }
        if let Some(offset) = value.get().checked_sub(first_id.get())
            && let Ok(offset) = usize::try_from(offset)
            && let Some(&(candidate, _)) = self.values.get(offset)
            && candidate == value
        {
            return Some(offset);
        }
        self.values[1..last_index]
            .binary_search_by_key(&value, |(id, _)| *id)
            .ok()
            .map(|offset| 1 + offset)
    }

    fn known(&self, value: semantic_vocabulary::ValueId) -> Option<KnownScalar> {
        match &self.values.get(self.index(value)?)?.1 {
            ScalarConstantState::Complete(value) => *value,
            _ => None,
        }
    }

    pub fn value(
        &mut self,
        value: semantic_vocabulary::ValueId,
        mut origin: impl FnMut(semantic_vocabulary::ValueId) -> Option<ScalarConstantOrigin>,
    ) -> Option<KnownScalar> {
        use semantic_vocabulary::ValueId;
        if !self.valid {
            return None;
        }
        let root_index = self.index(value)?;
        if let ScalarConstantState::Complete(existing) = self.values[root_index].1 {
            return existing;
        }
        let Some(root_definition) = origin(value) else {
            self.values[root_index].1 = ScalarConstantState::Complete(None);
            return None;
        };
        if let ScalarConstantOrigin::Literal(ty, literal) = root_definition {
            let result = validate_known_scalar_literal(ty, literal);
            self.values[root_index].1 = ScalarConstantState::Complete(result);
            return result;
        }
        enum Step {
            Visit(ValueId),
            Complete,
        }
        // Keep queued visits ID-sized. Each completion owns one active
        // definition, in the same stack order as its marker in pending.
        let mut pending = Vec::new();
        let mut active = Vec::<(usize, ScalarConstantOrigin)>::new();
        // Cap traversal at 8191 steps (8192 total including the root) so
        // adversarial or deep expression DAGs fail closed instead of blowing
        // the checker's time budget.
        let mut remaining = 8191usize;
        pending.push(Step::Complete);
        let root_fits = match &root_definition {
            ScalarConstantOrigin::Literal(..) => unreachable!(),
            ScalarConstantOrigin::Incoming(values) if values.len() <= remaining => {
                pending.extend(values.iter().rev().copied().map(Step::Visit));
                true
            }
            ScalarConstantOrigin::Incoming(_) => false,
            ScalarConstantOrigin::Computed(term) => {
                let start = pending.len();
                let fits = term.visit_value_ids(|dependency| {
                    if pending.len() - start == remaining {
                        return false;
                    }
                    pending.push(Step::Visit(dependency));
                    true
                });
                pending[start..].reverse();
                fits
            }
        };
        if !root_fits {
            self.values[root_index].1 = ScalarConstantState::Complete(None);
            return None;
        }
        self.values[root_index].1 = ScalarConstantState::Active;
        active.push((root_index, root_definition));
        while let Some(step) = pending.pop() {
            let Some(next) = remaining.checked_sub(1) else {
                for (index, _) in active {
                    if matches!(self.values[index].1, ScalarConstantState::Active) {
                        self.values[index].1 = ScalarConstantState::Complete(None);
                    }
                }
                return None;
            };
            remaining = next;
            match step {
                Step::Visit(id) => {
                    let Some(index) = self.index(id) else {
                        continue;
                    };
                    match self.values[index].1 {
                        ScalarConstantState::Complete(_) => continue,
                        ScalarConstantState::Active => {
                            self.values[index].1 = ScalarConstantState::Complete(None);
                            continue;
                        }
                        ScalarConstantState::Unseen => {}
                    }
                    let Some(definition) = origin(id) else {
                        self.values[index].1 = ScalarConstantState::Complete(None);
                        continue;
                    };
                    if let ScalarConstantOrigin::Literal(ty, literal) = definition {
                        // Match the step budget of visiting and completing a literal node.
                        let Some(next) = remaining.checked_sub(1) else {
                            self.values[index].1 = ScalarConstantState::Complete(None);
                            for (active_index, _) in active {
                                if matches!(
                                    self.values[active_index].1,
                                    ScalarConstantState::Active
                                ) {
                                    self.values[active_index].1 =
                                        ScalarConstantState::Complete(None);
                                }
                            }
                            return None;
                        };
                        remaining = next;
                        let result = validate_known_scalar_literal(ty, literal);
                        self.values[index].1 = ScalarConstantState::Complete(result);
                        continue;
                    }
                    let marker = pending.len();
                    pending.push(Step::Complete);
                    let fits = match &definition {
                        ScalarConstantOrigin::Literal(..) => unreachable!(),
                        ScalarConstantOrigin::Incoming(values) if values.len() <= remaining => {
                            pending.extend(values.iter().rev().copied().map(Step::Visit));
                            true
                        }
                        ScalarConstantOrigin::Incoming(_) => false,
                        ScalarConstantOrigin::Computed(term) => {
                            let start = pending.len();
                            let fits = term.visit_value_ids(|dependency| {
                                if pending.len() - start == remaining {
                                    return false;
                                }
                                pending.push(Step::Visit(dependency));
                                true
                            });
                            pending[start..].reverse();
                            fits
                        }
                    };
                    if !fits {
                        pending.truncate(marker);
                        self.values[index].1 = ScalarConstantState::Complete(None);
                        continue;
                    }
                    self.values[index].1 = ScalarConstantState::Active;
                    active.push((index, definition));
                }
                Step::Complete => {
                    let (index, definition) = active.pop()?;
                    if matches!(self.values[index].1, ScalarConstantState::Complete(_)) {
                        continue;
                    }
                    let known = |value| self.known(value);
                    let result = match definition {
                        ScalarConstantOrigin::Literal(ty, literal) => {
                            validate_known_scalar_literal(ty, literal)
                        }
                        ScalarConstantOrigin::Incoming(values) => {
                            let mut values = values.into_iter();
                            values
                                .next()
                                .and_then(known)
                                .filter(|first| values.all(|value| known(value) == Some(*first)))
                        }
                        ScalarConstantOrigin::Computed(term) => {
                            if term.visit_value_ids(|dependency| known(dependency).is_some()) {
                                crate::inhabitation::known_scalar_value_with(&term, known)
                            } else {
                                None
                            }
                        }
                    };
                    self.values[index].1 = ScalarConstantState::Complete(result);
                }
            }
        }
        self.known(value)
    }
}

/// Borrow the canonical scalar operation meaning. Merely knowing its
/// result does not discharge the operation's independent safety obligation.
pub fn scalar_operation_origin(
    operation: &Operation,
    value: semantic_vocabulary::ValueId,
    types: &(impl crate::ValueTypes + ?Sized),
) -> Option<ScalarConstantOrigin> {
    let result = operation.result.scalar_ref()?;
    if result.id != value || types.value_type(value) != Some(result.scalar_type) {
        return None;
    }
    if let Some((ty, literal)) = scalar_operation_literal(operation, value) {
        return Some(ScalarConstantOrigin::Literal(ty, literal));
    }
    if let Some(denotation) =
        crate::scalars::proof_bearing_scalar::proof_bearing_scalar_leaf_denotation(operation, types)
            .ok()?
    {
        return Some(ScalarConstantOrigin::Computed(denotation));
    }
    if let Some(denotation) =
        crate::scalars::scalar_leaf_semantics::goal_free_scalar_leaf_denotation(operation, types)
            .ok()?
    {
        return Some(ScalarConstantOrigin::Computed(denotation));
    }
    let mut equation = crate::trapping_integer_semantics(operation, types)
        .ok()??
        .into_result_equation();
    let semantic_vocabulary::Proposition::Equal(left, right) = &mut equation else {
        return None;
    };
    (*left == semantic_vocabulary::ScalarTerm::value(value, result.scalar_type)).then(|| {
        ScalarConstantOrigin::Computed(std::mem::replace(
            right,
            semantic_vocabulary::ScalarTerm::Boolean(false),
        ))
    })
}

/// Read a literal from the exact operation that owns this value. The
/// caller borrows it from the same machine's draft coordinates or final
/// index, never from a coincident numeric ID in another machine. This
/// function authenticates the operation's result ID and scalar tag; a
/// signature placeholder alone supplies no operation.
pub fn scalar_operation_literal(
    operation: &Operation,
    value: semantic_vocabulary::ValueId,
) -> Option<(
    semantic_vocabulary::ScalarType,
    semantic_vocabulary::IntegerValue,
)> {
    let result = operation.result.scalar_ref()?;
    if result.id != value {
        return None;
    }
    let literal = match (&operation.kind, result.scalar_type) {
        (
            terminal_psi::OperationKind::IntegerConstant { value },
            semantic_vocabulary::ScalarType::Integer(_),
        ) => *value,
        (
            terminal_psi::OperationKind::BooleanConstant { value },
            semantic_vocabulary::ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        ) => semantic_vocabulary::IntegerValue::Unsigned(u128::from(u8::from(*value))),
        _ => return None,
    };
    Some((result.scalar_type, literal))
}

pub struct MachineScalarIndex<'machine> {
    machine: &'machine terminal_psi::TerminalMachine,
    dominators: std::cell::OnceCell<Option<crate::control_graph::DominatorTree>>, // Lazily built only when `scalar_type_at_block_end` crosses blocks.
    definitions: Vec<(
        semantic_vocabulary::ValueId,
        &'machine terminal_psi::Block,
        usize,
    )>, // Sorted by `ValueId`; retains duplicates so `scalar_definition` can reject multiply-defined values.
    parameters: Vec<(
        semantic_vocabulary::ValueId,
        semantic_vocabulary::BlockId,
        usize,
        semantic_vocabulary::ScalarType,
    )>, // Sorted by `ValueId`; combines block parameters and machine entry parameters.
    constants: std::cell::OnceCell<std::cell::RefCell<ScalarConstants>>, // Lazily memoized constant evaluator over `definitions` and `parameters`.
    incoming: std::cell::OnceCell<
        Vec<(
            semantic_vocabulary::BlockId,
            &'machine terminal_psi::Block,
            Option<&'machine [semantic_vocabulary::ValueId]>,
        )>,
    >, // Lazily sorted table of forwarded scalar arguments indexed by target `BlockId`.
}

impl<'machine> MachineScalarIndex<'machine> {
    pub fn new(machine: &'machine terminal_psi::TerminalMachine) -> Self {
        let mut definitions = Vec::new();
        let mut parameters = Vec::new();
        for block in &machine.blocks {
            for (ordinal, parameter) in block.parameters.iter().enumerate() {
                parameters.push((parameter.id, block.id, ordinal, parameter.scalar_type));
            }
            for (position, operation) in block.operations.iter().enumerate() {
                if let Some(result) = operation.result.scalar_ref() {
                    definitions.push((result.id, block, position));
                }
            }
        }
        parameters.extend(
            machine
                .parameters
                .iter()
                .enumerate()
                .map(|(ordinal, parameter)| {
                    (parameter.id, machine.entry, ordinal, parameter.scalar_type)
                }),
        );
        if definitions.len() > 1 && !definitions.is_sorted_by_key(|(value, ..)| *value) {
            definitions.sort_by_key(|(value, ..)| *value);
        }
        if parameters.len() > 1 && !parameters.is_sorted_by_key(|(value, _, _, _)| *value) {
            parameters.sort_by_key(|(value, _, _, _)| *value);
        }
        Self {
            machine,
            dominators: std::cell::OnceCell::new(),
            definitions,
            parameters,
            incoming: std::cell::OnceCell::new(),
            constants: std::cell::OnceCell::new(),
        }
    }

    pub(crate) fn new_with_types(
        machine: &'machine terminal_psi::TerminalMachine,
    ) -> (
        Self,
        crate::descriptor_results::FlatIdMap<
            semantic_vocabulary::ValueId,
            semantic_vocabulary::ScalarType,
        >,
    ) {
        let mut block_param_count = 0usize;
        for block in &machine.blocks {
            block_param_count += block.parameters.len();
        }
        let mut parameters = Vec::with_capacity(machine.parameters.len() + block_param_count);
        let mut definitions = Vec::new();
        for block in &machine.blocks {
            for (ordinal, parameter) in block.parameters.iter().enumerate() {
                parameters.push((parameter.id, block.id, ordinal, parameter.scalar_type));
            }
            for (position, operation) in block.operations.iter().enumerate() {
                if let Some(result) = operation.result.scalar_ref() {
                    definitions.push((result.id, block, position));
                }
            }
        }
        let mut raw_types =
            Vec::with_capacity(machine.parameters.len() + block_param_count + definitions.len());
        raw_types.extend(
            machine
                .parameters
                .iter()
                .map(|value| (value.id, value.scalar_type)),
        );
        raw_types.extend(
            parameters
                .iter()
                .map(|&(id, _, _, scalar_type)| (id, scalar_type)),
        );
        raw_types.extend(definitions.iter().map(|&(id, block, position)| {
            let scalar_type = block.operations[position]
                .result
                .scalar_ref()
                .expect("definition recorded from scalar operation result")
                .scalar_type;
            (id, scalar_type)
        }));
        parameters.extend(
            machine
                .parameters
                .iter()
                .enumerate()
                .map(|(ordinal, parameter)| {
                    (parameter.id, machine.entry, ordinal, parameter.scalar_type)
                }),
        );
        if definitions.len() > 1 && !definitions.is_sorted_by_key(|(value, ..)| *value) {
            definitions.sort_by_key(|(value, ..)| *value);
        }
        if parameters.len() > 1 && !parameters.is_sorted_by_key(|(value, _, _, _)| *value) {
            parameters.sort_by_key(|(value, _, _, _)| *value);
        }
        let types = raw_types.into_iter().collect();
        (
            Self {
                machine,
                dominators: std::cell::OnceCell::new(),
                definitions,
                parameters,
                incoming: std::cell::OnceCell::new(),
                constants: std::cell::OnceCell::new(),
            },
            types,
        )
    }

    pub fn machine(&self) -> &'machine terminal_psi::TerminalMachine {
        self.machine
    }

    pub fn definitions(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> impl Iterator<Item = &'machine Operation> + '_ {
        self.definition_sites(value)
            .map(|(block, position)| &block.operations[position])
    }

    pub(crate) fn definition_sites(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> impl Iterator<Item = (&'machine terminal_psi::Block, usize)> + '_ {
        equal_range_by_key(&self.definitions, value, |(id, ..)| *id)
            .iter()
            .map(|(_, block, position)| (*block, *position))
    }

    pub fn unique_scalar_operation(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<&'machine Operation> {
        let mut definitions = self.definitions(value);
        let operation = definitions.next()?;
        definitions.next().is_none().then_some(operation)
    }

    pub fn unique_scalar_declaration(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<&'machine terminal_psi::ValueDeclaration> {
        let matching_parameters = equal_range_by_key(&self.parameters, value, |(id, ..)| *id);
        if matching_parameters.len() > 1 {
            return None;
        }
        let mut definitions = self.definition_sites(value);
        match definitions.next() {
            Some((block, position))
                if definitions.next().is_none() && matching_parameters.is_empty() =>
            {
                block.operations[position].result.scalar_ref()
            }
            Some(_) => None,
            None => {
                let (_, block_id, ordinal, _) = matching_parameters.first()?;
                if *block_id == self.machine.entry {
                    self.machine.parameters.get(*ordinal)
                } else {
                    self.machine.block(block_id)?.parameters.get(*ordinal)
                }
            }
        }
    }

    fn constant_origin(&self, value: semantic_vocabulary::ValueId) -> Option<ScalarConstantOrigin> {
        if let Some((scalar_type, literal)) = self
            .definitions(value)
            .find_map(|operation| scalar_operation_literal(operation, value))
        {
            return Some(ScalarConstantOrigin::Literal(scalar_type, literal));
        }
        self.incoming_value_ids(value)
            .map(ScalarConstantOrigin::Incoming)
    }

    pub(crate) fn has_no_definition(&self, value: semantic_vocabulary::ValueId) -> bool {
        equal_range_by_key(&self.definitions, value, |(id, ..)| *id).is_empty()
    }

    pub(crate) fn block_parameter(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<(semantic_vocabulary::BlockId, usize)> {
        let (_, owner, ordinal, _) =
            *equal_range_by_key(&self.parameters, value, |(id, ..)| *id).first()?;
        (owner != self.machine.entry).then_some((owner, ordinal))
    }

    fn incoming_table(
        &self,
    ) -> &[(
        semantic_vocabulary::BlockId,
        &'machine terminal_psi::Block,
        Option<&'machine [semantic_vocabulary::ValueId]>,
    )] {
        self.incoming.get_or_init(|| {
            let mut incoming: Vec<_> = self
                .machine
                .blocks
                .iter()
                .flat_map(|block| {
                    crate::control_graph::forwarded_bindings(block)
                        .map(move |binding| (binding.target, block, binding.arguments))
                })
                .collect();
            if incoming.len() > 1 && !incoming.is_sorted_by_key(|(target, ..)| *target) {
                incoming.sort_by_key(|(target, ..)| *target);
            }
            incoming
        })
    }

    fn incoming_value_ids(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<Vec<semantic_vocabulary::ValueId>> {
        let (owner, ordinal) = self.block_parameter(value)?;
        let incoming = self.incoming_table();
        equal_range_by_key(incoming, owner, |(target, ..)| *target)
            .iter()
            .map(|(_, _, arguments)| arguments.as_ref()?.get(ordinal).copied())
            .collect()
    }

    /// Every predecessor must bind this block parameter. Machine entry inputs
    /// and case payloads have no list of forwarded scalar values.
    pub fn incoming_values(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<Vec<(&'machine terminal_psi::Block, semantic_vocabulary::ValueId)>> {
        let (owner, ordinal) = self.block_parameter(value)?;
        let incoming = self.incoming_table();
        equal_range_by_key(incoming, owner, |(target, ..)| *target)
            .iter()
            .map(|(_, block, arguments)| Some((*block, *arguments.as_ref()?.get(ordinal)?)))
            .collect()
    }

    pub fn constant_value(&self, value: semantic_vocabulary::ValueId) -> Option<KnownScalar> {
        let constants = self.constants.get_or_init(|| {
            std::cell::RefCell::new(ScalarConstants::for_values(
                self.definitions
                    .iter()
                    .map(|(id, ..)| *id)
                    .chain(self.parameters.iter().map(|(id, ..)| *id)),
            ))
        });
        let known = constants
            .borrow_mut()
            .value(value, |value| self.computed_origin(value, self))?;
        (known.0 == crate::ValueTypes::value_type(self, value)?).then_some(known)
    }

    /// A definition must have exactly one actual producer. The receiving
    /// owner supplies this same machine's complete, checked value types.
    fn computed_origin(
        &self,
        value: semantic_vocabulary::ValueId,
        types: &(impl crate::ValueTypes + ?Sized),
    ) -> Option<ScalarConstantOrigin> {
        let mut definitions = self.definitions(value);
        if let Some(operation) = definitions.next() {
            if definitions.next().is_some() {
                return None;
            }
            return scalar_operation_origin(operation, value, types);
        }
        self.constant_origin(value)
    }

    /// The unique runtime declaration must be available by the end of this block.
    pub fn scalar_type_at_block_end(
        &self,
        value: semantic_vocabulary::ValueId,
        block: semantic_vocabulary::BlockId,
    ) -> Option<semantic_vocabulary::ScalarType> {
        let (owner, scalar_type) = self.scalar_definition(value)?;
        if owner == block {
            return Some(scalar_type);
        }
        let dominators = self
            .dominators
            .get_or_init(|| crate::control_graph::checked_dominators(self.machine).ok())
            .as_ref()?;
        dominators.dominates(owner, block).then_some(scalar_type)
    }

    fn scalar_definition(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<(
        semantic_vocabulary::BlockId,
        semantic_vocabulary::ScalarType,
    )> {
        let matching_parameters = equal_range_by_key(&self.parameters, value, |(id, ..)| *id);
        if matching_parameters.len() > 1 {
            return None;
        }
        let parameter = matching_parameters.first();
        let mut definitions = self.definition_sites(value);
        match definitions.next() {
            Some((block, position)) if definitions.next().is_none() && parameter.is_none() => {
                let result = block.operations[position].result.scalar_ref()?;
                Some((block.id, result.scalar_type))
            }
            Some(_) => None,
            None => parameter.map(|(_, block, _, ty)| (*block, *ty)),
        }
    }
}

impl crate::ValueTypes for MachineScalarIndex<'_> {
    fn value_type(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Option<semantic_vocabulary::ScalarType> {
        self.scalar_definition(value).map(|(_, ty)| ty)
    }
}

#[cfg(test)]
mod tests;
