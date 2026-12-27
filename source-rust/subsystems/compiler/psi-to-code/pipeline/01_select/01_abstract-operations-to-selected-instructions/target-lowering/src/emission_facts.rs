// Projects source occurrences, descriptor producers, primitive locals, scalar
// call results, and RAM obligations into `SemanticEmissionFacts` before
// target lowering drops the abstract graphs.

use abstract_operations::{AbstractOperation as Operation, AbstractStructuralCallResult};
use verified_optimization_input::publication::{
    DescriptorProducer, DescriptorProducerFact, EmissionFunctionFacts, EmissionProgramFacts,
    OptimizedProgramProjection, PrimitiveLocalFact, RamObligation, RamSource, ScalarCallOrigin,
    ScalarCallResultFact, SemanticEmissionFacts,
};

pub(crate) fn project<Workers: legalized_operations::function_ranges::FunctionRanges>(
    optimized: &optimization_unit::OptimizedAbstractProgram,
    lowering: &verified_optimization_input::AdmittedLoweringFacts,
) -> SemanticEmissionFacts {
    let plan = optimized.plan();
    SemanticEmissionFacts::new(
        lowering.emission_admission(),
        EmissionProgramFacts {
            psi: plan.psi,
            entry: plan.entry,
            functions: legalized_operations::function_ranges::map_ranges::<Workers, _>(
                plan.functions.len(),
                |range| {
                    range
                        .map(|index| {
                            function(&plan.functions[index], &optimized.unit().functions[index])
                        })
                        .collect::<Vec<_>>()
                },
            )
            .into_iter()
            .flatten()
            .collect(),
        },
        OptimizedProgramProjection {
            selection: optimized.selections().identity(),
            terminal: optimized.unit().psi,
            final_unit: optimized.unit().identity,
        },
    )
}

fn function(
    source: &abstract_operations::AbstractFunction,
    unit: &optimization_unit::PsiOptimizationFunction,
) -> EmissionFunctionFacts {
    let mut source_occurrences = Vec::new();
    let mut descriptors = Vec::new();
    let mut primitive_locals = Vec::new();
    let mut scalar_call_results = Vec::new();
    let mut ram_obligations = Vec::new();
    for operation in unit.operations() {
        let identity = operation.psi_operation();
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let boundary = match operation {
            Operation::BoundaryCall {
                boundary,
                psi_operation,
                ..
            } => {
                let (machine, original) = source
                    .inlined_origins
                    .resolve_operation(source.machine, *psi_operation);
                Some((
                    *boundary,
                    machine,
                    semantic_vocabulary::InvocationSite::Operation(original),
                ))
            }
            Operation::ExternalCompletion {
                boundary, psi_edge, ..
            } => Some((
                *boundary,
                source.machine,
                semantic_vocabulary::InvocationSite::ExternalCompletion(*psi_edge),
            )),
            _ => None,
        };
        source_occurrences.push(
            verified_optimization_input::publication::EmissionOperationProvenance {
                operation: identity,
                admitted_boundary: boundary,
            },
        );
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let descriptor = match operation {
            Operation::ByteSequenceSubslice {
                psi_operation,
                result,
                ..
            } => Some((
                *psi_operation,
                DescriptorProducer::ByteSubslice(result.clone()),
            )),
            Operation::ElementViewSubslice {
                psi_operation,
                result,
                ..
            }
            | Operation::EstablishElementView {
                psi_operation,
                result,
                ..
            } => Some((
                *psi_operation,
                DescriptorProducer::ElementView(result.clone()),
            )),
            Operation::EstablishByteSequenceLiteral {
                psi_operation,
                place,
                structural_type,
                ..
            } => Some((
                *psi_operation,
                DescriptorProducer::ByteLiteral {
                    place: place.id,
                    structural_type: structural_type.id,
                },
            )),
            _ => None,
        };
        if let Some((operation, descriptor)) = descriptor {
            descriptors.push(DescriptorProducerFact {
                operation,
                descriptor,
            });
        }
        if let Operation::EstablishPrimitiveLocal {
            psi_operation,
            result,
            value,
            ..
        } = operation
        {
            primitive_locals.push(PrimitiveLocalFact {
                operation: *psi_operation,
                result: result.clone(),
                initializer: *value,
            });
        }
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let scalar = match operation {
            Operation::CallStructural {
                psi_operation,
                result: AbstractStructuralCallResult::Scalar(result),
                callee,
                ..
            } => Some((*psi_operation, ScalarCallOrigin::Authored(*callee), *result)),
            Operation::BoundaryCall {
                psi_operation,
                result: abstract_operations::AbstractBoundaryResult::Scalar(result),
                boundary,
                ..
            } => Some((
                *psi_operation,
                ScalarCallOrigin::Boundary(*boundary),
                *result,
            )),
            _ => None,
        };
        if let Some((operation, target, result)) = scalar {
            scalar_call_results.push(ScalarCallResultFact {
                operation,
                target,
                result,
            });
        }
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "subset dispatch over full 100+ variant operation catalog"
        )]
        let source = match operation {
            Operation::EstablishAccessReference { .. } => Some(RamSource::PlacedBacking),
            Operation::BoundaryCall { psi_operation, .. } => {
                Some(RamSource::Boundary(*psi_operation))
            }
            Operation::ExternalCompletion { psi_edge, .. } => {
                Some(RamSource::ExternalCompletion(*psi_edge))
            }
            _ => None,
        };
        if let Some(source) = source {
            ram_obligations.push(RamObligation {
                operation: identity,
                source,
            });
        }
    }
    EmissionFunctionFacts {
        machine: source.machine,
        attachment: source.attachment,
        parameters: std::sync::Arc::from(source.parameters.as_slice()),
        structural_parameters: std::sync::Arc::from(source.structural_parameters.as_slice()),
        result: source.result.clone(),
        entry_claims: std::sync::Arc::from(source.entry_claims.as_slice()),
        source_occurrences: source_occurrences.into(),
        descriptors: descriptors.into(),
        primitive_locals: primitive_locals.into(),
        scalar_call_results: scalar_call_results.into(),
        ram_obligations: ram_obligations.into(),
    }
}
