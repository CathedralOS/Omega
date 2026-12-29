// Role: validates retained `AccessReferenceBacking` plans and derives borrowed-view formations from view lifecycle declarations.

use operation_operands::access_references::AccessReferenceBacking;
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::find_structural_type;
use terminal_psi::{StructuralTypeDeclaration, TerminalAccessViewPlan};
use terminal_semantics::validate_resident_owner_geometry_in_types;

pub fn validate_backing(
    types: &[StructuralTypeDeclaration],
    plans: &[TerminalAccessViewPlan],
    plan: &TerminalAccessViewPlan,
    source: StructuralTypeId,
    backing: &AccessReferenceBacking,
) -> Result<(), &'static str> {
    if backing.source_type() != source
        || backing.schema() != plan.schema
        || backing.carrier() != plan.carrier
    {
        return Err("placed backing changed its source, schema or view carrier");
    }
    match backing {
        AccessReferenceBacking::OrdinaryRam(correspondence) => {
            let expected =
                terminal_semantics::access_ram_plan_correspondence(types, plans, plan, source)
                    .map_err(|_| "ordinary placed backing has incompatible storage geometry")?;
            if correspondence != &expected {
                return Err("ordinary placed backing changed its storage correspondence");
            }
        }
        AccessReferenceBacking::Resident(resident) => {
            if resident.placement_commitment != plan.placement.content_interpretation().commitment()
            {
                return Err("resident placed backing changed its complete placement");
            }
            if find_structural_type(types, resident.owner).is_none() {
                return Err("resident placed backing lost its owner declaration");
            }
            validate_resident_owner_geometry_in_types(
                types,
                resident.owner,
                resident.roles.base,
                resident.roles.length,
            )?;
            if resident.roles.granted == resident.roles.resident {
                return Err("resident placed backing aliased its qualification roles");
            }
        }
        AccessReferenceBacking::BorrowedExtent(backing) => {
            if backing.placement_commitment != plan.placement.content_interpretation().commitment()
            {
                return Err("borrowed placed backing changed its complete placement");
            }
            if find_structural_type(types, backing.owner).is_none() {
                return Err("borrowed placed backing lost its owner declaration");
            }
            validate_resident_owner_geometry_in_types(
                types,
                backing.owner,
                backing.base,
                backing.length,
            )?;
        }
    }
    Ok(())
}

pub fn borrowed_view_formation(
    types: &structural_storage::structural_type_catalog::StructuralTypeCatalog,
    declaration: &terminal_psi::BoundaryMachineDeclaration,
    result: &terminal_psi::StructuralOperationResult,
) -> Option<(
    Vec<terminal_psi::StructuralPathSegment>,
    AccessReferenceBacking,
)> {
    if declaration
        .declaration
        .as_ref()?
        .execution
        .placement_operation()
        != Some(terminal_psi::TerminalAccessLifecycleOperation::View)
    {
        return None;
    }
    let terminal_psi::BoundaryMachineResult::Structural(declared) = &declaration.result else {
        return None;
    };
    if declared.structural_type != result.structural_type {
        return None;
    }
    let plan = types
        .access_lifecycles()
        .iter()
        .find(|plan| plan.boundary == declaration.id)?;
    // Vacant and resident roles belong to owning/resident lifecycles, not pure borrowed views.
    if plan.operation != terminal_psi::TerminalAccessLifecycleOperation::View
        || plan.storage.vacant.is_some()
        || plan.storage.resident.is_some()
    {
        return None;
    }
    let (path, carrier) =
        terminal_semantics::access_view_reference_slot(types, result.structural_type)?;
    let record = find_structural_type(types, carrier)?;
    // Target specialization replaces TargetLayout with its fixed authored
    // realization. This is still the same borrowed schema, not an accessor.
    let resolved_schema = plan.target.is_some()
        && carrier == plan.schema
        && matches!(&record.shape, terminal_psi::StructuralTypeShape::Record {
            storage: terminal_psi::StructuralRecordStorage::Authored(storage), ..
        } if Some(storage.byte_size) == plan.placement.layout().size
            && storage.byte_alignment == plan.placement.layout().align);
    if !resolved_schema
        && !terminal_semantics::borrowed_view_matches_lifecycle(record, types.access_views(), plan)
    {
        return None;
    }
    Some((
        path,
        AccessReferenceBacking::BorrowedExtent(
            operation_operands::access_references::BorrowedExtentBacking {
                owner: plan.storage.carrier,
                schema: plan.schema,
                carrier,
                base: plan.storage.base,
                length: plan.storage.length,
                granted: plan.storage.granted,
                placement_commitment: plan.placement.content_interpretation().commitment(),
            },
        ),
    ))
}
