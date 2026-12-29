// Lowers `AccessorScalarAccess` boundary builtins (read, write, and swap of
// scalar or structural fields through an access-view carrier) and relocates
// stored reference descriptors when a structural resident contains references.

use super::RowSite;
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::unit::known_integers::insert_scalar_home;
use abstract_operations::{AbstractBoundaryResult, AbstractOperation};
use semantic_vocabulary::BoundaryMachineId;
use target_operations::storage::AccessorTransfer;
use target_operations::{
    BoundaryRealization, BoundarySettlementBinding, BoundarySettlementRealization,
    TargetUnitOperation, TargetUnitScalarHomeRequirement,
};
use terminal_psi::{AccessorValue, StructuralAccess, TerminalAccessorKind};

pub(crate) fn lower<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    settlements: &DenseIdMap<BoundaryMachineId, BoundarySettlementBinding>,
) -> Result<(), LoweringError> {
    let (function, types, live, operations, provenance) = site.parts();
    macro_rules! invalid {
        () => {
            LoweringError::unsupported_control_flow(function.machine)
        };
    }
    let AbstractOperation::BoundaryCall {
        psi_operation,
        suspension_crossing,
        boundary,
        arguments,
        structural_arguments,
        result,
        completion_claim_sources: _,
        completion_receipts,
    } = operation
    else {
        return Err(invalid!());
    };
    let binding = settlements.get(boundary).ok_or_else(|| invalid!())?;
    let BoundarySettlementRealization::Builtin(BoundaryRealization::AccessorScalarAccess(
        realization,
    )) = binding.realization
    else {
        return Err(invalid!());
    };
    let demand = realization.demand;
    let Some((argument, replacements)) = structural_arguments.split_first() else {
        return Err(invalid!());
    };
    if suspension_crossing.is_some()
        || argument.access != demand.access
        || super::references::reference_source_type(function, live, types, argument)
            != Some(demand.accessor)
    {
        return Err(invalid!());
    }
    let backing = super::references::normalized_source(function, live, types, argument)?;
    let writes = matches!(
        demand.operation,
        TerminalAccessorKind::Write | TerminalAccessorKind::Swap
    );
    let yields_value = demand.operation != TerminalAccessorKind::Write;
    let (transfer, result_home) = match demand.value {
        AccessorValue::Scalar(scalar) => {
            if !replacements.is_empty() || !completion_receipts.is_empty() {
                return Err(invalid!());
            }
            let replacement = match (writes, arguments.as_slice()) {
                (true, [value]) => {
                    let source = super::scalar_sources::source(*value, function, live)?;
                    if source.scalar_type() != scalar {
                        return Err(invalid!());
                    }
                    Some(source)
                }
                (false, []) => None,
                _ => return Err(invalid!()),
            };
            let home = match (yields_value, result) {
                (true, AbstractBoundaryResult::Scalar(result)) if result.scalar_type == scalar => {
                    let home = TargetUnitScalarHomeRequirement {
                        defining_operation: *psi_operation,
                        source_value: result.value,
                        scalar_type: scalar,
                        shape: crate::target_lowering::scalar_abi::fixed_native_scalar_shape(
                            scalar,
                        )
                        .ok_or_else(|| invalid!())?,
                    };
                    insert_scalar_home(&mut live.integers, &mut live.scalar_homes, home)?;
                    Some(home)
                }
                (false, AbstractBoundaryResult::Unit) => None,
                _ => return Err(invalid!()),
            };
            (AccessorTransfer::Scalar { replacement }, home)
        }
        AccessorValue::Structural(ty) => {
            // Terminal ownership evidence transfers the replacement's claims into
            // the resident. The receiver remains a borrow. The target instruction
            // carries those completion receipts in its ownership metadata.
            if !arguments.is_empty()
                || !demand.uses_stable_observation()
                || completion_receipts
                    .iter()
                    .any(|receipt| !writes || receipt.argument_index != 1)
            {
                return Err(invalid!());
            }
            let replacement = match (writes, replacements) {
                (true, [value])
                    if value.access == StructuralAccess::Owned
                        && super::references::direct_storage_type(function, live, types, value)
                            == Some(ty) =>
                {
                    Some((
                        value.clone(),
                        super::scalar_sources::projection_indices(function, types, live, value)?,
                    ))
                }
                (false, []) => None,
                _ => return Err(invalid!()),
            };
            let displaced = match (yields_value, result) {
                (true, AbstractBoundaryResult::Structural(result))
                    if result.structural_type == ty =>
                {
                    Some(super::aggregate_results::established_home(
                        live,
                        *psi_operation,
                        result,
                        types,
                        function.machine,
                    )?)
                }
                (false, AbstractBoundaryResult::Unit) => None,
                _ => return Err(invalid!()),
            };
            if super::references::contains_reference(types, ty) {
                transfer_descriptor_origins(
                    function,
                    types,
                    live,
                    &backing,
                    &demand,
                    ty,
                    replacement.as_ref().map(|(argument, _)| argument),
                    displaced.as_ref().map(|home| home.place()),
                )?;
            }
            let shape = super::aggregate_results::lookup_home_layout(ty, types)?.shape();
            (
                AccessorTransfer::Structural {
                    replacement,
                    displaced,
                    shape,
                },
                None,
            )
        }
    };
    let indices = super::scalar_sources::projection_indices(function, types, live, argument)?;
    operations.push(TargetUnitOperation::AccessorScalarAccess {
        psi_operation: *psi_operation,
        boundary: *boundary,
        realization: realization.into(),
        indices: indices.into(),
        location: argument.clone(),
        transfer,
        result_home,
    });
    provenance.operations.push(*psi_operation);
    Ok(())
}

fn transfer_descriptor_origins(
    function: &optimization_unit::PsiOptimizationFunction,
    types: &crate::target_lowering::structural_type_lookup::StructuralTypeLookup<'_>,
    live: &mut super::LiveDefinitions<'_>,
    backing: &target_operations::ReferenceRoot,
    demand: &terminal_psi::AccessorScalarBoundaryDemand,
    type_id: semantic_vocabulary::StructuralTypeId,
    replacement: Option<&terminal_psi::StructuralArgument>,
    displaced: Option<semantic_vocabulary::PlaceId>,
) -> Result<(), LoweringError> {
    let invalid = || LoweringError::unsupported_control_flow(function.machine);
    // A placed carrier names the field in its view. Stored descriptor
    // origins belong to the corresponding field in the RAM record.
    let origins = backing.origins();
    let [origin] = origins.as_slice() else {
        return Err(invalid());
    };
    let place = origin.base.root_place().ok_or_else(invalid)?;
    let mut path = origin.exact_path().ok_or_else(invalid)?;
    let field = types
        .catalog()
        .access_views()
        .iter()
        .find(|plan| plan.carrier == demand.carrier)
        .and_then(|plan| {
            plan.fields
                .iter()
                .find(|field| field.access_slot == demand.access_slot)
        })
        .ok_or_else(invalid)?;
    let segment = path
        .iter_mut()
        .rev()
        .find(|segment| **segment == terminal_psi::StructuralPathSegment::Field(field.view_field))
        .ok_or_else(invalid)?;
    *segment = terminal_psi::StructuralPathSegment::Field(field.schema_field);
    let resident = terminal_psi::StructuralArgument {
        place,
        path: path.into(),
        access: StructuralAccess::Owned,
    };
    let mut outgoing = Vec::new();
    let mut incoming = Vec::new();
    let mut moved = Vec::new();
    if displaced.is_some() {
        super::references::subtree_leaves(
            function,
            types,
            live,
            &[],
            type_id,
            &resident,
            demand.operation != TerminalAccessorKind::Read,
            &mut outgoing,
            &mut moved,
        )?;
    }
    if let Some(value) = replacement {
        super::references::subtree_leaves(
            function,
            types,
            live,
            &resident.path,
            type_id,
            value,
            true,
            &mut incoming,
            &mut moved,
        )?;
    }
    if demand.operation == TerminalAccessorKind::Write {
        super::references::discard_subtree(function, types, live, place, &resident.path)?;
    }
    super::references::relocate_leaves(live, displaced, outgoing, moved);
    super::references::relocate_leaves(live, Some(place), incoming, Default::default());
    Ok(())
}
