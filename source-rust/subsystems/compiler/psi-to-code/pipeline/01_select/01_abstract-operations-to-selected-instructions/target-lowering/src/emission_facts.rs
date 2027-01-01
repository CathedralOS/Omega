// Projects source occurrences, descriptor producers, primitive locals, scalar
// call results, and RAM obligations into `SemanticEmissionFacts` before
// target lowering drops the abstract graphs.

use abstract_operations::{AbstractOperation as Operation, AbstractStructuralCallResult};
use verified_optimization_input::publication::{
    DescriptorProducer, DescriptorProducerFact, EmissionFunctionFacts, EmissionOperationProvenance,
    PrimitiveLocalFact, RamObligation, RamSource, ScalarCallOrigin, ScalarCallResultFact,
};

#[inline]
fn record_operation_facts(
    source: &abstract_operations::AbstractFunction,
    operation: &Operation,
    identity: Option<semantic_vocabulary::OperationId>,
    source_occurrences: &mut Vec<EmissionOperationProvenance>,
    descriptors: &mut Vec<DescriptorProducerFact>,
    primitive_locals: &mut Vec<PrimitiveLocalFact>,
    scalar_call_results: &mut Vec<ScalarCallResultFact>,
    ram_obligations: &mut Vec<RamObligation>,
) {
    let mut boundary = None;
    match operation {
        Operation::BoundaryCall {
            boundary: boundary_id,
            psi_operation,
            result,
            ..
        } => {
            let (machine, original) = source
                .inlined_origins
                .resolve_operation(source.machine, *psi_operation);
            boundary = Some((
                *boundary_id,
                machine,
                semantic_vocabulary::InvocationSite::Operation(original),
            ));
            if let abstract_operations::AbstractBoundaryResult::Scalar(scalar_result) = result {
                scalar_call_results.push(ScalarCallResultFact {
                    operation: *psi_operation,
                    target: ScalarCallOrigin::Boundary(*boundary_id),
                    result: *scalar_result,
                });
            }
            ram_obligations.push(RamObligation {
                operation: identity,
                source: RamSource::Boundary(*psi_operation),
            });
        }
        Operation::ExternalCompletion {
            boundary: boundary_id,
            psi_edge,
            ..
        } => {
            boundary = Some((
                *boundary_id,
                source.machine,
                semantic_vocabulary::InvocationSite::ExternalCompletion(*psi_edge),
            ));
            ram_obligations.push(RamObligation {
                operation: identity,
                source: RamSource::ExternalCompletion(*psi_edge),
            });
        }
        Operation::CallStructural {
            psi_operation,
            result,
            callee,
            ..
        } => {
            if let AbstractStructuralCallResult::Scalar(scalar_result) = result {
                scalar_call_results.push(ScalarCallResultFact {
                    operation: *psi_operation,
                    target: ScalarCallOrigin::Authored(*callee),
                    result: *scalar_result,
                });
            }
        }
        Operation::ByteSequenceSubslice {
            psi_operation,
            result,
            ..
        } => {
            descriptors.push(DescriptorProducerFact {
                operation: *psi_operation,
                descriptor: DescriptorProducer::ByteSubslice(result.clone()),
            });
        }
        Operation::ElementViewSubslice {
            psi_operation,
            result,
            ..
        }
        | Operation::EstablishElementView {
            psi_operation,
            result,
            ..
        } => {
            descriptors.push(DescriptorProducerFact {
                operation: *psi_operation,
                descriptor: DescriptorProducer::ElementView(result.clone()),
            });
        }
        Operation::EstablishByteSequenceLiteral {
            psi_operation,
            place,
            structural_type,
            ..
        } => {
            descriptors.push(DescriptorProducerFact {
                operation: *psi_operation,
                descriptor: DescriptorProducer::ByteLiteral {
                    place: place.id,
                    structural_type: structural_type.id,
                },
            });
        }
        Operation::EstablishPrimitiveLocal {
            psi_operation,
            result,
            value,
            ..
        } => {
            primitive_locals.push(PrimitiveLocalFact {
                operation: *psi_operation,
                result: result.clone(),
                initializer: *value,
            });
        }
        Operation::EstablishAccessReference { .. } => {
            ram_obligations.push(RamObligation {
                operation: identity,
                source: RamSource::PlacedBacking,
            });
        }
        Operation::EstablishActivationClaim { .. }
        | Operation::ReleaseActivationClaim { .. }
        | Operation::SplitActivationClaim { .. }
        | Operation::MergeActivationClaim { .. }
        | Operation::EstablishNativeCodeLayout { .. }
        | Operation::MachineAddress { .. }
        | Operation::ActivateTaskRegister { .. }
        | Operation::ReloadSegmentDescriptors { .. }
        | Operation::ReadSegmentSelector { .. }
        | Operation::ReadTaskRegister { .. }
        | Operation::GlobalDescriptorTable { .. }
        | Operation::FxState { .. }
        | Operation::ObserveStorageLocation { .. }
        | Operation::EstablishScalarArray { .. }
        | Operation::EstablishStructuralArray { .. }
        | Operation::PrimitiveLocalStore { .. }
        | Operation::PrimitiveScalarRead { .. }
        | Operation::StructuralCaseMembership { .. }
        | Operation::ByteSequenceRead { .. }
        | Operation::ByteSequencePredicate { .. }
        | Operation::ByteSequenceEqual { .. }
        | Operation::ByteSequenceWrite { .. }
        | Operation::StructuralByteSequenceFieldByteStore { .. }
        | Operation::ByteSequenceStore { .. }
        | Operation::StructuralByteSequenceFieldStore { .. }
        | Operation::StructuralByteViewFieldStore { .. }
        | Operation::StructuralByteSequenceFieldRead { .. }
        | Operation::StructuralByteSequenceFieldLength { .. }
        | Operation::ByteSequenceLength { .. }
        | Operation::ElementViewLength { .. }
        | Operation::ElementViewRead { .. }
        | Operation::ElementViewWrite { .. }
        | Operation::ElementViewFixedArray { .. }
        | Operation::WriteOnlyPrimitiveStore { .. }
        | Operation::StructuralScalarFieldStore { .. }
        | Operation::MoveStructuralField { .. }
        | Operation::MoveStructuralValue { .. }
        | Operation::DecomposeStructuralValue { .. }
        | Operation::TransformContent { .. }
        | Operation::PackedIntegerUnary { .. }
        | Operation::PackedIntegerBinary { .. }
        | Operation::PackedFloatUnary { .. }
        | Operation::PackedFloatBinary { .. }
        | Operation::PackedIntegerTernary { .. }
        | Operation::PackedFloatTernary { .. }
        | Operation::StructuralLeafCopy { .. }
        | Operation::StoreStructuralField { .. }
        | Operation::AtomicEvent { .. }
        | Operation::EstablishCase { .. }
        | Operation::EstablishByteSequenceConcatenation { .. }
        | Operation::EstablishTrivialAffineLocal { .. }
        | Operation::EstablishZeroedStructural { .. }
        | Operation::EstablishStructuralLocal { .. }
        | Operation::EstablishRecord { .. }
        | Operation::SelectMachine { .. }
        | Operation::PortWrite { .. }
        | Operation::RegisterAccess { .. }
        | Operation::IntegerConstant { .. }
        | Operation::WideIntegerConstant { .. }
        | Operation::IeeeFloatConstant { .. }
        | Operation::FloatResultPolicy { .. }
        | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | Operation::IeeeFloatCompare { .. }
        | Operation::BooleanConstant { .. }
        | Operation::StructuralScalarFieldRead { .. }
        | Operation::BooleanNot { .. }
        | Operation::BooleanEqual { .. }
        | Operation::IntegerEqual { .. }
        | Operation::IntegerLessThan { .. }
        | Operation::IntegerLessOrEqual { .. }
        | Operation::IntegerBitwiseNot { .. }
        | Operation::IntegerBitOp { .. }
        | Operation::IntegerWiden { .. }
        | Operation::IntegerExactCast { .. }
        | Operation::ScalarRepresentationView { .. }
        | Operation::ScalarSelect { .. }
        | Operation::ScalarClassify { .. }
        | Operation::ScalarDeclassify { .. }
        | Operation::IntegerBitwiseAnd { .. }
        | Operation::IntegerBitwiseOr { .. }
        | Operation::IntegerBitwiseXor { .. }
        | Operation::IntegerShift { .. }
        | Operation::IntegerArithmetic { .. }
        | Operation::TrappingInteger { .. }
        | Operation::Jump { .. }
        | Operation::Conditional { .. }
        | Operation::StructuralCase { .. }
        | Operation::Return { .. }
        | Operation::ReturnUnit { .. }
        | Operation::ReturnStructural { .. }
        | Operation::BorrowAt { .. }
        | Operation::UpgradeMutability { .. }
        | Operation::EstablishReference { .. }
        | Operation::ReleaseReference { .. }
        | Operation::EliminateEmpty { .. }
        | Operation::InvokeNoNormal { .. }
        | Operation::Crash { .. }
        | Operation::PrivilegeExit { .. } => {}
    }
    source_occurrences.push(EmissionOperationProvenance {
        operation: identity,
        admitted_boundary: boundary,
    });
}

/// Publish operation identities and emission facts in one ordered walk over flat block slices.
pub(crate) fn capture_function_by_blocks<'a>(
    source: &abstract_operations::AbstractFunction,
    count: usize,
    visit_blocks: impl FnOnce(
        &mut dyn FnMut(&'a [Operation]) -> Result<(), String>,
    ) -> Result<(), String>,
    mut record_site: impl FnMut(
        u32,
        &Operation,
        Option<semantic_vocabulary::OperationId>,
    ) -> Result<(), String>,
) -> Result<EmissionFunctionFacts, String> {
    let mut source_occurrences = Vec::with_capacity(count);
    let mut descriptors = Vec::new();
    let mut primitive_locals = Vec::new();
    let mut scalar_call_results = Vec::new();
    let mut ram_obligations = Vec::new();
    let mut next_ordinal = 0u32;
    let mut visit_slice = |slice: &'a [Operation]| -> Result<(), String> {
        for operation in slice {
            let ordinal = next_ordinal;
            next_ordinal = next_ordinal
                .checked_add(1)
                .ok_or_else(|| "publication source ordinal exceeds its wire range".to_owned())?;
            let identity = operation.psi_operation();
            record_site(ordinal, operation, identity)?;
            record_operation_facts(
                source,
                operation,
                identity,
                &mut source_occurrences,
                &mut descriptors,
                &mut primitive_locals,
                &mut scalar_call_results,
                &mut ram_obligations,
            );
        }
        Ok(())
    };
    visit_blocks(&mut visit_slice)?;
    Ok(EmissionFunctionFacts {
        machine: source.machine,
        attachment: source.attachment,
        parameters: std::sync::Arc::clone(&source.parameters),
        structural_parameters: std::sync::Arc::clone(&source.structural_parameters),
        result: source.result.clone(),
        entry_claims: std::sync::Arc::clone(&source.entry_claims),
        source_occurrences: source_occurrences.into(),
        descriptors: descriptors.into(),
        primitive_locals: primitive_locals.into(),
        scalar_call_results: scalar_call_results.into(),
        ram_obligations: ram_obligations.into(),
    })
}
