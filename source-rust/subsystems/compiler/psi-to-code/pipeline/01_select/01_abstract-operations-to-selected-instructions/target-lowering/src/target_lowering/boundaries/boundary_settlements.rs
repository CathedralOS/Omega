// Checks whether a boundary call is an exact claim-completion-only handoff that transfers linear entry claims directly to boundary receipts without scalar arguments or results.

use crate::target_lowering::dense_id_map::DenseIdMap;
use abstract_operations::CompletionClaimSource;
use semantic_vocabulary::{PlaceId, ValueId};
use target_operations::TargetStructuralParameter;

pub(super) fn claim_completion_only_boundary_is_exact(
    function: &optimization_unit::PsiOptimizationFunction,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    scalar_arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    completion_claim_sources: &[CompletionClaimSource],
    completion_receipts: &[terminal_psi::CompletionReceipt],
    parameters_by_place: &DenseIdMap<PlaceId, &TargetStructuralParameter>,
) -> bool {
    if !scalar_arguments.is_empty()
        || !declaration.scalar_parameters.is_empty()
        || !declaration.result.is_unit()
        || !declaration.program_local_root_introductions.is_empty()
        || !declaration.content_guarantees.is_empty()
        || !declaration.published_service_ceiling.is_empty()
        || structural_arguments.is_empty()
        || structural_arguments.len() != declaration.structural_parameters.len()
        || declaration.requires.iter().any(|requirement| {
            requirement.argument_index as usize >= declaration.structural_parameters.len()
        })
        || completion_receipts.is_empty()
        // Require strictly sorted, duplicate-free claim sources and receipts so
        // the 1:1 matching against `function.entry_claim_declarations` below is unambiguous.
        || completion_claim_sources
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
        || completion_receipts
            .windows(2)
            .any(|pair| pair[0] >= pair[1])
    {
        return false;
    }

    for (index, (argument, boundary_parameter)) in structural_arguments
        .iter()
        .zip(&declaration.structural_parameters)
        .enumerate()
    {
        let Some(source) = parameters_by_place.get(&argument.place).copied() else {
            return false;
        };
        let Some(caller_parameter) = function.structural_parameter(argument.place) else {
            return false;
        };
        let mut expected_qualifications = boundary_parameter.qualifications.clone();
        let mut expected_projected = boundary_parameter.projected_qualifications.clone();
        for requirement in declaration
            .requires
            .iter()
            .filter(|requirement| requirement.argument_index as usize == index)
        {
            if requirement.path.is_empty() {
                expected_qualifications.push(requirement.domain);
            } else {
                expected_projected.push(terminal_psi::StructuralPathQualification {
                    path: requirement.path.as_slice().into(),
                    domain: requirement.domain,
                });
            }
        }
        expected_projected.sort_unstable();
        expected_projected.dedup();
        expected_qualifications.sort_unstable();
        expected_qualifications.dedup();
        if !argument.path.is_empty()
            || argument.access != terminal_psi::StructuralAccess::Owned
            || source.access != terminal_psi::StructuralAccess::Owned
            || boundary_parameter.access != terminal_psi::StructuralAccess::Owned
            || source.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            || boundary_parameter.multiplicity != terminal_psi::StructuralMultiplicity::Linear
            || boundary_parameter.position != index as u32
            || source.structural_type != boundary_parameter.structural_type
            || caller_parameter.qualifications != expected_qualifications
            || caller_parameter.projected_qualifications != expected_projected
        {
            return false;
        }
    }

    if completion_claim_sources.len() != function.entry_claim_declarations.len()
        || !completion_claim_sources
            .iter()
            .zip(function.entry_claim_declarations.iter())
            .all(|(source, entry)| {
                source.claim == entry.claim
                    && source.content.is_none()
                    && source.entry.as_ref() == Some(entry)
            })
    {
        return false;
    }

    let mut expected: Vec<_> = structural_arguments
        .iter()
        .enumerate()
        .flat_map(|(argument_index, argument)| {
            completion_claim_sources.iter().filter_map(move |source| {
                (source.input() == argument.place).then_some((argument_index as u32, source.claim))
            })
        })
        .collect();
    if expected.len() > 1 {
        if !expected.is_sorted() {
            expected.sort_unstable();
        }
        expected.dedup();
    }
    let mut actual: Vec<_> = completion_receipts
        .iter()
        .map(|receipt| (receipt.argument_index, receipt.claim))
        .collect();
    if actual.len() > 1 {
        if !actual.is_sorted() {
            actual.sort_unstable();
        }
        actual.dedup();
    }
    expected == actual && actual.len() == completion_receipts.len()
}
