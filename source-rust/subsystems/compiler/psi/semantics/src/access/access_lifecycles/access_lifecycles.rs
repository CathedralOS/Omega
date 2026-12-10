use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use terminal_psi::{
    BoundaryDeclarationRole, BoundaryMachineResult, StructuralAccess, StructuralTypeShape,
    TerminalAccessLifecycleExecution, TerminalAccessLifecycleOperation, TerminalModule,
};

pub(crate) mod result_contract;
pub use result_contract::{
    AccessResultContract, access_result_contract, access_view_reference_slot,
};
use terminal_psi::StructuralFieldType;
use terminal_psi::StructuralMultiplicity;

pub fn validate_access_lifecycle_plans(module: &TerminalModule) -> Result<(), &'static str> {
    for boundary in &module.interfaces.boundary_machines {
        if let Some(operation) = boundary
            .declaration
            .as_ref()
            .and_then(|declaration| declaration.execution.placement_operation())
            && !module.access.access_lifecycle_plans.iter().any(|plan| {
                plan.boundary == boundary.id
                    && plan.operation == operation
                    && matches!(
                        plan.execution,
                        TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
                    )
            })
        {
            return Err("compiler placement primitive lost its mandatory lifecycle obligation");
        }
    }
    if module.access.access_lifecycle_plans.is_empty() {
        return Ok(());
    }
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    let mut previous = None;
    for (position, plan) in module.access.access_lifecycle_plans.iter().enumerate() {
        let key = (
            plan.boundary,
            plan.target.as_ref().map(|target| target.target.as_str()),
        );
        if previous.is_some_and(|previous| previous >= key) {
            return Err("access lifecycle boundary/target pairs are not unique and ordered");
        }
        previous = Some(key);
        if let Some(target) = &plan.target {
            layout_plans::LayoutTargetFacts {
                profile: target.target.clone(),
                pointer_size: target.pointer_size,
                pointer_alignment: target.pointer_alignment,
                case_tag_size: target.case_tag_size,
                case_tag_alignment: target.case_tag_alignment,
                little_endian: target.little_endian,
            }
            .validate()?;
        }
        let boundary = module
            .boundary_machine(plan.boundary)
            .ok_or("access lifecycle boundary is absent")?;
        if boundary.role != BoundaryDeclarationRole::Callable {
            return Err("access lifecycle names non-callable contract evidence");
        }
        let schema = type_index
            .find(plan.schema)
            .ok_or("access lifecycle schema is absent")?;
        if !matches!(schema.shape, StructuralTypeShape::Record { .. }) {
            return Err("access lifecycle schema is not a record");
        }
        for identity in [
            plan.policy_identity,
            plan.policy_plan_machine_identity,
            plan.schema_identity,
        ] {
            if module.identities.text(identity).is_none_or(str::is_empty) {
                return Err("access lifecycle declaration identity is absent");
            }
        }
        if !boundary.scalar_parameters.is_empty() {
            return Err("access lifecycle requires structural inputs");
        }
        let profile_type = match &plan.execution {
            TerminalAccessLifecycleExecution::SelectedProvider => {
                if boundary.kind != semantic_vocabulary::BoundaryRequirementKind::Trait {
                    return Err("provider lifecycle does not name a trait requirement");
                }
                None
            }
            TerminalAccessLifecycleExecution::CompilerPrimitive {
                profile_type,
                profile_requirements,
            } => {
                if boundary.kind != semantic_vocabulary::BoundaryRequirementKind::Machine {
                    return Err("compiler placement primitive does not name an exact machine");
                }
                if boundary
                    .declaration
                    .as_ref()
                    .and_then(|declaration| declaration.execution.placement_operation())
                    != Some(plan.operation)
                {
                    return Err("placement primitive obligation differs from its declaration");
                }
                match profile_type {
                    Some(profile_type) => {
                        let expected = plan.operation.profile_operands().len();
                        if profile_requirements.len() != expected {
                            return Err("placement operation lost its exact supply-role roster");
                        }
                        for requirement in profile_requirements {
                            let supply = module.boundary_machine(requirement.boundary).ok_or(
                                "placement initialization lost its profile supply requirement",
                            )?;
                            let [storage] = supply.structural_parameters.as_slice() else {
                                return Err("profile supply lost its borrowed extent input");
                            };
                            if supply.role != BoundaryDeclarationRole::Callable
                                || supply.kind
                                    != semantic_vocabulary::BoundaryRequirementKind::Trait
                                || !requirement.owner.same_identity_as(
                                    &module.identities,
                                    &supply.owner,
                                    &module.identities,
                                )
                                || module
                                    .identities
                                    .text(requirement.callable)
                                    .filter(|identity| !identity.is_empty())
                                    .is_none_or(|identity| {
                                        module.identities.text(supply.identity) != Some(identity)
                                    })
                                || !supply.scalar_parameters.is_empty()
                                || storage.structural_type != plan.storage.carrier
                                || storage.access != StructuralAccess::SharedBorrow
                                || !storage.qualifications.contains(&plan.storage.granted)
                                || !matches!(&supply.result, BoundaryMachineResult::Structural(result)
                                if result.structural_type == *profile_type)
                            {
                                return Err(
                                    "profile supply differs from its exact core declaration or extent/result contract",
                                );
                            }
                        }
                        if type_index.find(*profile_type).is_none_or(|declaration| {
                            !matches!(declaration.shape, StructuralTypeShape::Record { .. })
                        }) {
                            return Err(
                                "placement primitive profile is not a retained record type",
                            );
                        }
                    }
                    _ => {
                        return Err("placement primitive operation and profile input disagree");
                    }
                }
                *profile_type
            }
        };
        match plan.operation {
            TerminalAccessLifecycleOperation::Relocate => {
                let [run, destination, source_profile, destination_profile] =
                    boundary.structural_parameters.as_slice()
                else {
                    return Err("run relocation lost its owners or their profile inputs");
                };
                let (vacant, _) = plan.storage.owned_content()?;
                if !matches!(
                    plan.storage.owner,
                    terminal_psi::TerminalAccessOwner::Run { .. }
                ) || run.access != StructuralAccess::Owned
                    || destination.access != StructuralAccess::Owned
                    || destination.multiplicity != StructuralMultiplicity::Linear
                    || destination.structural_type != plan.storage.carrier
                    || destination.qualifications.len() != 2
                    || !destination.qualifications.contains(&plan.storage.granted)
                    || !destination.qualifications.contains(&vacant)
                    || !destination.projected_qualifications.is_empty()
                    || [source_profile, destination_profile].iter().any(|profile| {
                        profile.access != StructuralAccess::SharedBorrow
                            || Some(profile.structural_type) != profile_type
                    })
                {
                    return Err(
                        "run relocation must own live and vacant backing and borrow both original profiles",
                    );
                }
            }
            TerminalAccessLifecycleOperation::View => {
                let [storage, profile] = boundary.structural_parameters.as_slice() else {
                    return Err("borrowed placement lost its storage and profile inputs");
                };
                if !matches!(storage.access, terminal_psi::reading_borrow_pair_pattern!())
                    || profile.access != StructuralAccess::SharedBorrow
                    || Some(profile.structural_type) != profile_type
                {
                    return Err(
                        "borrowed placement must retain its storage loan and original shared profile loan",
                    );
                }
            }
            TerminalAccessLifecycleOperation::Initialize => {
                let parameters = boundary.structural_parameters.as_slice();
                let expected = if profile_type.is_some() { 3 } else { 2 };
                if parameters.len() != expected {
                    return Err("placement initialization lost its storage/value inputs");
                }
                let value = &parameters[1];
                if value.structural_type != plan.schema
                    || parameters[..2]
                        .iter()
                        .any(|parameter| parameter.access != StructuralAccess::Owned)
                {
                    return Err("placement initialization value differs from its schema");
                }
                if let Some(profile_type) = profile_type
                    && (parameters[2].structural_type != profile_type
                        || parameters[2].access != StructuralAccess::SharedBorrow)
                {
                    return Err(
                        "placement initialization profile differs from its exact input type",
                    );
                }
            }
            TerminalAccessLifecycleOperation::MoveOut => {
                let parameters = &boundary.structural_parameters;
                if parameters.len() != if profile_type.is_some() { 2 } else { 1 } {
                    return Err("placement extraction lost its storage input");
                }
                if boundary.structural_parameters[0].access != StructuralAccess::Owned {
                    return Err("placement extraction must own its resident storage");
                }
                if let Some(profile_type) = profile_type
                    && (parameters[1].structural_type != profile_type
                        || parameters[1].access != StructuralAccess::SharedBorrow)
                {
                    return Err("placement extraction must borrow its original profile");
                }
            }
        }
        validate_storage_with(module, plan, boundary, &type_index)?;
        if plan.operation == TerminalAccessLifecycleOperation::View {
            validate_access_view_content_with(&type_index, plan)?;
        }
        result_contract::access_result_contract_with(module, plan, boundary, &type_index)?;
        validate_image_fields_with(module, plan, &type_index)?;
        for view in module.access.access_view_plans.iter().filter(|view| {
            view.policy_identity == plan.policy_identity
                && view.schema_identity == plan.schema_identity
        }) {
            if !crate::access_view_matches_lifecycle(view, plan) {
                return Err("access lifecycle and field view disagree on normalized policy");
            }
            for field in &view.fields {
                let image_field = plan
                    .image_fields
                    .get(field.access_slot as usize)
                    .and_then(|identity| match &schema.shape {
                        StructuralTypeShape::Record { fields, .. } => {
                            fields.iter().find(|field| field.id == *identity)
                        }
                        _ => None,
                    })
                    .ok_or("placement view lost its whole-value field correspondence")?;
                if image_field.identity != field.schema_field {
                    return Err("placement view and whole-value image select different fields");
                }
            }
        }
        for earlier in module.access.access_lifecycle_plans[..position]
            .iter()
            .filter(|earlier| {
                earlier.policy_identity == plan.policy_identity
                    && earlier.schema_identity == plan.schema_identity
                    && earlier.target.as_ref().map(|target| target.target.as_str())
                        == plan.target.as_ref().map(|target| target.target.as_str())
            })
        {
            if earlier.schema != plan.schema
                || earlier.image_fields != plan.image_fields
                || earlier.storage.carrier != plan.storage.carrier
                || earlier.storage.base != plan.storage.base
                || earlier.storage.length != plan.storage.length
                || earlier.storage.granted != plan.storage.granted
                || (earlier.operation != TerminalAccessLifecycleOperation::View
                    && plan.operation != TerminalAccessLifecycleOperation::View
                    && earlier.storage.owner_carrier() == plan.storage.owner_carrier()
                    && earlier.storage.owned_content()? != plan.storage.owned_content()?)
                || earlier.policy_plan_machine_identity != plan.policy_plan_machine_identity
                || earlier.placement != plan.placement
                || earlier.target != plan.target
            {
                return Err("access lifecycle operations disagree on normalized policy");
            }
        }
    }
    Ok(())
}

pub fn validate_access_view_content(
    module: &TerminalModule,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
) -> Result<(), &'static str> {
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    validate_access_view_content_with(&type_index, plan)
}

fn validate_access_view_content_with(
    type_index: &StructuralTypeIndex<'_>,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
) -> Result<(), &'static str> {
    fn scalar(value: semantic_vocabulary::ScalarType) -> Result<(), &'static str> {
        match value {
            // Every bit pattern of an integer or inert `address` is a valid
            // value (unlike `bool` or restricted/reference carriers).
            semantic_vocabulary::ScalarType::Integer(_) => Ok(()),
            _ => Err("nonresident access View requires total scalar decoding evidence"),
        }
    }
    fn visit(
        type_index: &StructuralTypeIndex<'_>,
        identity: semantic_vocabulary::StructuralTypeId,
        active: &mut Vec<semantic_vocabulary::StructuralTypeId>,
    ) -> Result<(), &'static str> {
        if active.contains(&identity) {
            return Err("nonresident access View cannot decode cyclic inline content");
        }
        let declaration = type_index
            .find(identity)
            .ok_or("nonresident access View lost its exact content declaration")?;
        if declaration.multiplicity == StructuralMultiplicity::Linear
            || declaration.owns_linear_claim
            || declaration.quotient_carrier.is_some()
            || declaration.scalar_restriction.is_some()
        {
            return Err("nonresident access View requires content validity or custody evidence");
        }
        if let StructuralTypeShape::PrimitiveScalar(value) = declaration.shape {
            return scalar(value);
        }
        active.push(identity);
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_) => unreachable!(),
            StructuralTypeShape::FixedArray { element, .. } => visit(type_index, *element, active)?,
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    match field.field_type {
                        StructuralFieldType::Scalar(value) => scalar(value)?,
                        StructuralFieldType::IeeeFloat(_) => {}
                        StructuralFieldType::Structural(child) => visit(type_index, child, active)?,
                        _ => {
                            return Err(
                                "nonresident access View requires total field decoding evidence",
                            );
                        }
                    }
                }
            }
            _ => {
                return Err(
                    "nonresident access View requires explicit content validity or custody evidence",
                );
            }
        }
        active.pop();
        Ok(())
    }
    visit(type_index, plan.schema, &mut Vec::new())
}

struct LifecycleTargetStorage<'module> {
    module: &'module TerminalModule,
    target: Option<&'module terminal_psi::TargetLayoutInput>,
}

impl crate::RecordStorageResolver for LifecycleTargetStorage<'_> {
    fn realization(
        &self,
        record: semantic_vocabulary::StructuralTypeId,
        id: terminal_psi::LayoutApplicationId,
    ) -> Result<&terminal_psi::TargetLayoutRealization, crate::StorageGeometryError> {
        let application = self
            .module
            .layouts
            .target_layout_applications
            .iter()
            .find(|application| application.id == id && application.record == record)
            .ok_or(crate::StorageGeometryError::UnresolvedLayout(record))?;
        if let Some(target) = self.target {
            application
                .realizations
                .iter()
                .find(|row| {
                    row.target == target.target
                        && row.pointer_size == target.pointer_size
                        && row.pointer_alignment == target.pointer_alignment
                        && row.case_tag_size == target.case_tag_size
                        && row.case_tag_alignment == target.case_tag_alignment
                        && row.little_endian == target.little_endian
                })
                .ok_or(crate::StorageGeometryError::UnresolvedLayout(record))
        } else {
            let first = application
                .realizations
                .first()
                .ok_or(crate::StorageGeometryError::UnresolvedLayout(record))?;
            if application.realizations[1..].iter().all(|row| {
                row.storage.byte_size == first.storage.byte_size
                    && row.storage.byte_alignment == first.storage.byte_alignment
            }) {
                Ok(first)
            } else {
                Err(crate::StorageGeometryError::UnresolvedLayout(record))
            }
        }
    }
}

fn validate_image_fields_with(
    module: &TerminalModule,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
    type_index: &StructuralTypeIndex<'_>,
) -> Result<(), &'static str> {
    let Some(StructuralTypeShape::Record { fields, .. }) = type_index
        .find(plan.schema)
        .map(|declaration| &declaration.shape)
    else {
        return Err("placement image schema is absent");
    };
    if plan.image_fields.len() != plan.placement.access().plan().entries().len() {
        return Err("placement image fields differ from the complete normalized slot roster");
    }
    for (position, identity) in plan.image_fields.iter().enumerate() {
        let field = fields
            .iter()
            .find(|field| field.id == *identity)
            .ok_or("placement image names an absent schema field")?;
        if field.relevance.is_erased() || plan.image_fields[..position].contains(identity) {
            return Err("placement image repeats a field or represents erased custody");
        }
    }
    let carriers = plan
        .target
        .as_ref()
        .map(|target| {
            crate::references::representation_geometry::target_carriers(target)
                .ok_or("placement image descriptor footprint overflows")
        })
        .transpose()?;
    let mut geometry = crate::ReferenceStorageGeometry::new(type_index, |application| {
        Err(crate::StorageGeometryError::UnresolvedExtent(application))
    })
    .with_target_carriers(carriers)
    .with_record_storage(LifecycleTargetStorage {
        module,
        target: plan.target.as_ref(),
    });
    for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
        let size = if let Some(scalar) = field.field_type.scalar_type() {
            crate::reference_storage_byte_width(scalar)
                .map(u64::from)
                .or_else(|| {
                    matches!(
                        scalar,
                        semantic_vocabulary::ScalarType::Integer(integer) if integer.is_address()
                    )
                    .then(|| carriers.map_or(1, |layout| layout.pointer_byte_size))
                })
        } else {
            let child = field
                .field_type
                .as_structural()
                .ok_or("placement image field has no structural carrier")?;
            Some(
                geometry
                    .layout(child)
                    .map_err(|error| match error {
                        crate::StorageGeometryError::MissingCarrierLayout => {
                            "placement image requires explicit target carrier geometry"
                        }
                        crate::StorageGeometryError::InvalidCarrierLayout => {
                            "placement image has invalid target carrier geometry"
                        }
                        crate::StorageGeometryError::Overflow => {
                            "placement image field geometry overflows"
                        }
                        crate::StorageGeometryError::UnresolvedExtent(_) => {
                            "placement image field has an unresolved array extent"
                        }
                        crate::StorageGeometryError::UnresolvedLayout(_) => {
                            "placement image field has an unresolved record layout"
                        }
                        _ => {
                            "placement image field has no supported closed physical representation"
                        }
                    })?
                    .0,
            )
        }
        .ok_or("placement image field has no closed physical representation")?;
        if (size != 0) != plan.image_fields.contains(&field.id) {
            return Err(
                "placement image omits represented content or represents a zero-byte field",
            );
        }
    }
    Ok(())
}

fn validate_storage_with(
    module: &TerminalModule,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    type_index: &StructuralTypeIndex<'_>,
) -> Result<(), &'static str> {
    let storage = &plan.storage;
    crate::references::resident_references::validate_resident_owner_geometry(
        module,
        storage.carrier,
        storage.base,
        storage.length,
    )?;
    let backing_segment = match storage.owner {
        terminal_psi::TerminalAccessOwner::Extent => None,
        terminal_psi::TerminalAccessOwner::Run {
            carrier,
            storage: backing,
            count,
            singleton,
        } => {
            if plan.operation == TerminalAccessLifecycleOperation::View
                || singleton.is_some()
                    != (plan.operation == TerminalAccessLifecycleOperation::Initialize)
            {
                return Err("typed run owner disagrees with its lifecycle operation");
            }
            let owner = type_index
                .find(carrier)
                .ok_or("typed run owner is absent")?;
            let StructuralTypeShape::Record { fields, .. } = &owner.shape else {
                return Err("typed run owner must be a linear record");
            };
            let backing = fields
                .iter()
                .find(|field| field.id == backing)
                .ok_or("typed run backing field is absent")?;
            let count = fields
                .iter()
                .find(|field| field.id == count)
                .ok_or("typed run count field is absent")?;
            if owner.owns_linear_claim
                || owner.multiplicity != StructuralMultiplicity::Linear
                || backing.id == count.id
                || backing.relevance.is_erased()
                || count.relevance.is_erased()
                || backing.field_type.as_structural() != Some(storage.carrier)
                || count
                    .field_type
                    .scalar_type()
                    .and_then(|scalar| scalar.as_integer())
                    .is_none_or(|integer| {
                        integer.is_address()
                            || integer.sign() != semantic_vocabulary::IntegerSign::Unsigned
                            || integer.bits() != Some(64)
                    })
            {
                return Err("typed run changed its owned backing or u64 count roles");
            }
            if let Some(singleton) = singleton
                && !module
                    .types
                    .structural_domains
                    .iter()
                    .any(|domain| domain.id == singleton && domain.carrier == carrier)
            {
                return Err("typed run singleton qualification belongs to another carrier");
            }
            Some(terminal_psi::StructuralPathSegment::Field(backing.identity))
        }
    };
    let mut domains = [(storage.granted, storage.carrier); 3];
    let mut domain_count = 1usize;
    let content = match plan.operation {
        TerminalAccessLifecycleOperation::View => {
            if storage.vacant.is_some() || storage.resident.is_some() {
                return Err("borrowed placement cannot declare owned content qualification roles");
            }
            None
        }
        operation => {
            let (vacant, resident) = storage.owned_content()?;
            domains[1] = (vacant, storage.carrier);
            domains[2] = (resident, storage.owner_carrier());
            domain_count = 3;
            Some(
                if operation == TerminalAccessLifecycleOperation::Initialize {
                    vacant
                } else {
                    resident
                },
            )
        }
    };
    let domains = &domains[..domain_count];
    if domains.iter().enumerate().any(|(position, (identity, _))| {
        domains[..position]
            .iter()
            .any(|(previous, _)| previous == identity)
    }) || domains.iter().any(|(identity, carrier)| {
        !module
            .types
            .structural_domains
            .iter()
            .any(|domain| domain.id == *identity && domain.carrier == *carrier)
    }) {
        return Err("placement extent qualification roles are absent or aliased");
    }
    let parameter = boundary
        .structural_parameters
        .first()
        .ok_or("placement extent input is absent")?;
    let input_multiplicity = match plan.operation {
        TerminalAccessLifecycleOperation::View => StructuralMultiplicity::Unrestricted,
        TerminalAccessLifecycleOperation::Initialize
        | TerminalAccessLifecycleOperation::MoveOut
        | TerminalAccessLifecycleOperation::Relocate => StructuralMultiplicity::Linear,
    };
    let extracting = matches!(
        plan.operation,
        TerminalAccessLifecycleOperation::MoveOut | TerminalAccessLifecycleOperation::Relocate
    );
    let input_carrier = if extracting {
        storage.owner_carrier()
    } else {
        storage.carrier
    };
    let backing_path = if extracting {
        backing_segment.as_slice()
    } else {
        &[]
    };
    let (backing_qualifications, _) = terminal_psi::StructuralPathQualification::select(
        &parameter.qualifications,
        &parameter.projected_qualifications,
        backing_path,
    );
    if parameter.structural_type != input_carrier
        || parameter.multiplicity != input_multiplicity
        || !backing_qualifications.contains(&storage.granted)
        || content.is_some_and(|content| !parameter.qualifications.contains(&content))
    {
        return Err("placement extent input does not retain its exact grant and content");
    }
    Ok(())
}
