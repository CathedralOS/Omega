// Resolves and attaches `TargetDescriptorOrigin` backing alternatives to structural call
// results that carry inline views before handing `TargetOperationPlan` to selection.
//
// When no nonlinear structural call result has inline views, `retain` returns immediately
// without constructing the descriptor graph. Otherwise, it borrows the existing
// `PsiOptimizationUnit` (substituting resolved `BoundaryCall`s on the fly) to run
// `DescriptorAnalysis::for_native_returned_views` and records only the resulting
// `TargetDescriptorOrigin` alternatives on each call row. Views hidden inside a checked
// `ExecutionOwnerHome` stay on that owner's stack and do not require inline backing.

use crate::target_lowering::{LoweringError, selected_boundary_calls};
use abstract_operations::{AbstractFunction, AbstractOperation, AbstractOperationPlan};
use semantic_vocabulary::{MachineId, PlaceId};
use std::borrow::Cow;
use target_operations::{
    TargetCallResult, TargetDescriptorOrigin, TargetOperationPlan, TargetUnitOperation,
};
use terminal_semantics::descriptor_results::{
    DescriptorAnalysis, DescriptorCallOrigin, DescriptorSlotKind,
};

pub(crate) fn retain(
    source: &AbstractOperationPlan,
    unit: &optimization_unit::PsiOptimizationUnit,
    selected: &selected_boundary_calls::SelectedCallsByCall,
    functions_by_machine: &crate::target_lowering::dense_id_map::DenseIdMap<
        MachineId,
        &AbstractFunction,
    >,
    target: &mut TargetOperationPlan,
) -> Result<(), LoweringError> {
    let pending = target.functions.iter().find_map(|function| {
        function
            .graph
            .blocks
            .iter()
            .flat_map(|block| block.operations())
            .find_map(|operation| {
                let TargetUnitOperation::Call {
                    result: TargetCallResult::Structural { result, .. },
                    ..
                } = operation
                else {
                    return None;
                };
                (matches!(
                    result.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                ) && has_inline_views(&source.structural_types, result) != Some(false))
                .then_some((function.machine, result.place))
            })
    });
    let Some((caller, result_place)) = pending else {
        return Ok(());
    };
    let invalid = |machine, result, reason| LoweringError::DescriptorCallOrigins {
        machine,
        result,
        reason,
    };
    let graph = optimization_unit_semantics::descriptor_results::optimized_catalog_graph(
        unit.functions.iter(),
        &source.boundary_machines,
        &source.structural_types,
        &source.callables,
        |function, node| {
            if let AbstractOperation::BoundaryCall {
                psi_operation,
                boundary,
                ..
            } = &node.operation
                && let Some(call) =
                    selected.get(&(function.machine, (*psi_operation).into(), *boundary))
            {
                return crate::target_lowering::control_flow::selected_boundary_calls::resolve(
                    &node.operation,
                    call,
                    functions_by_machine.get(&call.callee).copied(),
                )
                .ok()
                .map(|(operation, _)| Cow::Owned(operation));
            }
            Some(Cow::Borrowed(&node.operation))
        },
    )
    .ok_or_else(|| {
        invalid(
            caller,
            result_place,
            "descriptor backing graph is unresolved",
        )
    })?;
    let mut analysis =
        DescriptorAnalysis::for_native_returned_views(&source.structural_types, &graph);
    for function in &mut target.functions {
        for operation in function
            .graph
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .map(|instruction| &mut instruction.kind)
        {
            let TargetUnitOperation::Call {
                result:
                    TargetCallResult::Structural {
                        result,
                        descriptor_origins,
                        ..
                    },
                ..
            } = operation
            else {
                continue;
            };
            if !matches!(
                result.multiplicity,
                terminal_psi::nonlinear_multiplicity_pair_pattern!()
            ) {
                continue;
            }
            let has_views =
                has_inline_views(&source.structural_types, result).ok_or_else(|| {
                    invalid(
                        function.machine,
                        result.place,
                        "call result has unresolved descriptor slots",
                    )
                })?;
            if !has_views {
                continue;
            }
            *descriptor_origins = analysis
                .try_call_origins(function.machine, result.place)
                .map_err(|reason| invalid(function.machine, result.place, reason))?
                .into_iter()
                .map(|origin| project(function.machine, result.place, origin))
                .collect::<Result<_, _>>()?;
        }
    }
    Ok(())
}

fn has_inline_views(
    types: &abstract_operations::StructuralTypeCatalog,
    result: &terminal_psi::StructuralOperationResult,
) -> Option<bool> {
    use terminal_semantics::descriptor_lifetimes::{
        DescriptorPathSegment, descriptor_location_type,
    };
    use terminal_semantics::descriptor_results::UnknownContentsKind;

    let inventory =
        DescriptorSlotKind::Views.owned_inventory(types, result.place, result.structural_type)?;
    // A checked execution owner carries its stack address. Any views retained
    // inside that stack stay there when the caller copies its result record.
    let owners = types.storage_inputs().execution_owners;
    for contents in inventory.unknown_contents {
        let path = contents
            .location
            .path
            .strip_suffix(&[DescriptorPathSegment::UnknownContents])?;
        let ty = descriptor_location_type(types, result.structural_type, path)?;
        if contents.kind != UnknownContentsKind::Value || !owners.iter().any(|home| home.ty() == ty)
        {
            return None;
        }
    }
    Some(!inventory.slots.is_empty())
}

fn project(
    machine: MachineId,
    result: PlaceId,
    origin: DescriptorCallOrigin,
) -> Result<TargetDescriptorOrigin, LoweringError> {
    Ok(match origin {
        DescriptorCallOrigin::Empty => TargetDescriptorOrigin::Empty,
        DescriptorCallOrigin::Literal { machine, place } => {
            TargetDescriptorOrigin::Literal { machine, place }
        }
        DescriptorCallOrigin::Argument { source, projection } => {
            let projection = projection.without_runtime_coordinates();
            TargetDescriptorOrigin::Argument {
                source: terminal_psi::StructuralArgument {
                    place: source,
                    path: projection.path,
                    access: terminal_psi::StructuralAccess::SharedBorrow,
                },
                exact: projection.exact,
                indirect: projection.indirect,
            }
        }
        DescriptorCallOrigin::NativeAddress { .. }
        | DescriptorCallOrigin::Invocation { .. }
        | DescriptorCallOrigin::AccessFormation { .. } => {
            return Err(LoweringError::DescriptorCallOrigins {
                machine,
                result,
                reason: "call result backing has no supported storage origin",
            });
        }
    })
}

#[cfg(test)]
#[test]
fn only_a_checked_worker_home_can_hide_views_outside_the_result() {
    use crate::test_support::{place, structural_result, ty};
    use terminal_psi::{
        ByteSequenceCarrier, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex, TerminalIdentityTableBuilder,
    };
    let owner = StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        requires: Vec::new(),
        quotient_carrier: None,
        id: ty(1),
        identity: TerminalIdentityIndex::ABSENT,
        owns_linear_claim: true,
        multiplicity: StructuralMultiplicity::Linear,
        no_code_affine_cleanup: false,
        nominal_cleanup: None,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        shape: StructuralTypeShape::BorrowingOpaque {
            lifetime_count: std::num::NonZeroU32::MIN,
        },
        scalar_restriction: None,
    };
    let home =
        runtime_abi::ExecutionOwnerHome::for_target(owner.id, target::NativeTarget::linux_x64())
            .unwrap();
    let mut result = structural_result(place(1), ty(2));
    result.multiplicity = StructuralMultiplicity::Affine;
    let mut names = TerminalIdentityTableBuilder::default();
    let view_name = names.intern("backing");
    let mut fields = vec![StructuralFieldDeclaration {
        declaration_identity: Default::default(),
        inline_carrier: None,
        id: semantic_vocabulary::StructuralFieldId::new(1).unwrap(),
        identity: names.intern("owner"),
        relevance: language_core::BindingRelevance::Relevant,
        field_type: StructuralFieldType::Structural(owner.id),
        storage: None,
    }];
    let mut classify = |fields: &[StructuralFieldDeclaration], homes| {
        let identity = names.intern("Result");
        let mut outcome = crate::test_support::sum_type(2, identity, &mut names, fields);
        outcome.multiplicity = StructuralMultiplicity::Affine;
        outcome.owns_linear_claim = true;
        let types = abstract_operations::StructuralTypeCatalog::from(vec![owner.clone(), outcome])
            .with_execution_owners(homes);
        has_inline_views(&types, &result)
    };
    assert_eq!(classify(&fields, vec![]), None);
    assert_eq!(classify(&fields, vec![home]), Some(false));
    let mut sibling = fields[0].clone();
    sibling.id = semantic_vocabulary::StructuralFieldId::new(2).unwrap();
    sibling.identity = view_name;
    sibling.field_type =
        StructuralFieldType::ByteSequence(ByteSequenceCarrier::BorrowedView { access: None });
    fields.push(sibling);
    assert_eq!(classify(&fields, vec![home]), Some(true));
}
