// Anchor for placed-access lifecycle validation in `TerminalModule`.
// We check every `TerminalAccessLifecyclePlan` against its boundary machine
// declaration, schema record, backing storage owner (`Extent` or typed `Run`),
// and normalized placement:
// - Every compiler placement primitive declared on a boundary machine must have
//   a matching `CompilerPrimitive` lifecycle plan, and `(boundary, target)`
//   keys must be strictly ordered and unique.
// - Operation signatures (`View`, `Initialize`, `MoveOut`, `Relocate`) must
//   preserve exact ownership, multiplicity, profile-borrow, and grant/content
//   qualification contracts, with result sum shapes checked by `result_contract`.
// - Nonresident `View` plans run a 3-color DAG walk over `plan.schema` so only
//   acyclic, total-decoding inline content (integers, IEEE floats, records, and
//   fixed arrays without linear claims or restrictions) is admitted.
// - Whole-value `image_fields` must partition the non-zero-byte, non-erased
//   schema fields and agree with both `access_view_plans` and sibling lifecycle
//   plans sharing the same `(policy_identity, schema_identity, target)`.
//
// This module only validates the declared lifecycle contracts and storage
// geometry; tracing dynamic call origins or lowering placements to target code
// lives outside `access_lifecycles`.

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
    let mut view_content_color = Vec::new();
    let mut previous = None;
    for (position, plan) in module.access.access_lifecycle_plans.iter().enumerate() {
        let key = (
            plan.boundary,
            plan.target.as_ref().map(|target| target.target.as_ref()),
        );
        if previous.is_some_and(|previous| previous >= key) {
            return Err("access lifecycle boundary/target pairs are not unique and ordered");
        }
        previous = Some(key);
        if let Some(target) = &plan.target {
            layout_plans::LayoutTargetFacts {
                profile: std::sync::Arc::clone(&target.target),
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
            if !module
                .identities
                .text(identity)
                .is_some_and(|text| !text.is_empty())
            {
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
                                || !module
                                    .identities
                                    .text(requirement.callable)
                                    .filter(|identity| !identity.is_empty())
                                    .is_some_and(|identity| {
                                        module.identities.text(supply.identity) == Some(identity)
                                    })
                                || !supply.scalar_parameters.is_empty()
                                || storage.structural_type != plan.storage.carrier
                                || storage.access != StructuralAccess::SharedBorrow
                                || !crate::references::resident_references::backing_has_granted_domain(
                                    module,
                                    plan.storage.carrier,
                                    plan.storage.granted,
                                    &storage.qualifications,
                                    &storage.projected_qualifications,
                                )
                                || !matches!(&supply.result, BoundaryMachineResult::Structural(result)
                                if result.structural_type == *profile_type)
                            {
                                return Err(
                                    "profile supply differs from its exact core declaration or extent/result contract",
                                );
                            }
                        }
                        if !type_index.find(*profile_type).is_some_and(|declaration| {
                            matches!(declaration.shape, StructuralTypeShape::Record { .. })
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
        }
        validate_storage_with(module, plan, boundary)?;
        match plan.operation {
            TerminalAccessLifecycleOperation::View => {
                validate_access_view_content_with(
                    &type_index,
                    &module.types.scalar_qualifications,
                    plan,
                    &mut view_content_color,
                )?;
            }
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
                    && earlier.target.as_ref().map(|target| target.target.as_ref())
                        == plan.target.as_ref().map(|target| target.target.as_ref())
            })
        {
            // A single layout can be observed through ReadOnly and ReadWrite
            // BackedRange specializations. Each has its own field IDs and
            // Backed grant, checked against its parameter and profile above.
            // Never let two uses of the same carrier disagree on those IDs.
            if earlier.storage.carrier == plan.storage.carrier
                && (earlier.storage.base != plan.storage.base
                    || earlier.storage.length != plan.storage.length
                    || earlier.storage.granted != plan.storage.granted)
            {
                return Err("access lifecycle operations disagree on backing geometry or grant");
            }
            if earlier.schema != plan.schema
                || earlier.image_fields != plan.image_fields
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
    let mut color = Vec::new();
    validate_access_view_content_with(
        &type_index,
        &module.types.scalar_qualifications,
        plan,
        &mut color,
    )
}

fn validate_access_view_content_with(
    type_index: &StructuralTypeIndex<'_>,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
    color: &mut Vec<u8>,
) -> Result<(), &'static str> {
    validate_access_view_schema_with(type_index, qualifications, plan.schema, color)
}

fn validate_access_view_schema_with(
    type_index: &StructuralTypeIndex<'_>,
    qualifications: &terminal_psi::ScalarQualificationCatalog,
    schema: semantic_vocabulary::StructuralTypeId,
    color: &mut Vec<u8>,
) -> Result<(), &'static str> {
    const WHITE: u8 = 0;
    const GRAY: u8 = 1;
    const BLACK: u8 = 2;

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
        qualifications: &terminal_psi::ScalarQualificationCatalog,
        identity: semantic_vocabulary::StructuralTypeId,
        color: &mut [u8],
    ) -> Result<(), &'static str> {
        let position = type_index
            .position(identity)
            .ok_or("nonresident access View lost its exact content declaration")?;
        match color[position] {
            BLACK => return Ok(()),
            GRAY => return Err("nonresident access View cannot decode cyclic inline content"),
            _ => {}
        }
        let declaration = type_index.get(position);
        if declaration.multiplicity == StructuralMultiplicity::Linear
            || declaration.owns_linear_claim
            || declaration.quotient_carrier.is_some()
            || declaration.scalar_restriction.is_some()
            || !declaration.requires.is_empty()
        {
            return Err("nonresident access View requires content validity or custody evidence");
        }
        if let StructuralTypeShape::PrimitiveScalar(value) = declaration.shape {
            scalar(value)?;
            if qualifications.primitives.iter().any(|row| {
                row.structural_type == declaration.id
                    && row.value_type.qualifications
                        != semantic_vocabulary::ScalarQualificationSetId::ZERO
            }) {
                return Err(
                    "nonresident access View requires content validity or custody evidence",
                );
            }
            color[position] = BLACK;
            return Ok(());
        }
        color[position] = GRAY;
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(_) => unreachable!(),
            StructuralTypeShape::FixedArray { element, .. } => {
                visit(type_index, qualifications, *element, color)?
            }
            StructuralTypeShape::Record { fields, storage }
                if !matches!(
                    storage,
                    terminal_psi::StructuralRecordStorage::AccessView(_)
                        | terminal_psi::StructuralRecordStorage::Accessor(_)
                ) =>
            {
                for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                    if qualifications.fields.iter().any(|row| {
                        row.field == field.id
                            && row.value_type.qualifications
                                != semantic_vocabulary::ScalarQualificationSetId::ZERO
                    }) {
                        return Err(
                            "nonresident access View requires total field decoding evidence",
                        );
                    }
                    match field.field_type {
                        StructuralFieldType::Scalar(value) => scalar(value)?,
                        StructuralFieldType::IeeeFloat(_) => {}
                        StructuralFieldType::Structural(child) => {
                            visit(type_index, qualifications, child, color)?
                        }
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
        color[position] = BLACK;
        Ok(())
    }

    if color.len() != type_index.len() {
        color.clear();
        color.resize(type_index.len(), WHITE);
    }
    visit(type_index, qualifications, schema, color)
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
) -> Result<(), &'static str> {
    let storage = &plan.storage;
    crate::references::resident_references::validate_resident_owner_geometry(
        module,
        storage.carrier,
        storage.base,
        storage.length,
    )?;
    match storage.owner {
        terminal_psi::TerminalAccessOwner::Extent => {}
    }
    let Some((region_identity, granted_carrier)) =
        crate::references::resident_references::backing_range_region_field(module, storage.carrier)
    else {
        return Err("placement extent lost linear custody or distinct geometry fields");
    };
    if !module
        .types
        .structural_domains
        .iter()
        .any(|domain| domain.id == storage.granted && domain.carrier == granted_carrier)
    {
        return Err("placement extent qualification roles are absent or aliased");
    }
    let parameter = boundary
        .structural_parameters
        .first()
        .ok_or("placement extent input is absent")?;
    let input_multiplicity = match plan.operation {
        TerminalAccessLifecycleOperation::View => StructuralMultiplicity::Unrestricted,
    };
    let backing_path_segments = [terminal_psi::StructuralPathSegment::Field(region_identity)];
    let (backing_qualifications, _) = terminal_psi::StructuralPathQualification::select(
        &parameter.qualifications,
        &parameter.projected_qualifications,
        &backing_path_segments,
    );
    if parameter.structural_type != storage.carrier
        || parameter.multiplicity != input_multiplicity
        || !backing_qualifications.contains(&storage.granted)
    {
        return Err("placement extent input does not retain its exact grant and content");
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, ScalarType, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralRecordStorage,
        StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn test_type(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            id: StructuralTypeId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn structural_field(id: u64, child: u64) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(StructuralTypeId::new(child).unwrap()),
            storage: None,
        }
    }

    #[test]
    fn validate_access_view_schema_memoizes_deep_diamond_dag_and_rejects_faults() {
        // 32-level diamond DAG (2^32 paths from root id=33 down to leaf id=1):
        // without 3-color memoization this takes O(2^32) work.
        let mut types = Vec::with_capacity(33);
        types.push(test_type(
            1,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            )),
        ));
        for level in 2u64..=33u64 {
            types.push(test_type(
                level,
                StructuralTypeShape::Record {
                    fields: vec![
                        structural_field(1, level - 1),
                        structural_field(2, level - 1),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ));
        }
        let root = StructuralTypeId::new(33).unwrap();
        let qualifications = terminal_psi::ScalarQualificationCatalog::default();
        let type_index = StructuralTypeIndex::new(&types);
        let mut color = Vec::new();
        assert_eq!(
            validate_access_view_schema_with(&type_index, &qualifications, root, &mut color),
            Ok(())
        );
        // Reusing color across another plan in the same module returns immediately.
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &qualifications,
                StructuralTypeId::new(16).unwrap(),
                &mut color
            ),
            Ok(())
        );

        // Negative twin 1: non-total bool leaf rejected across the DAG.
        types[0].shape = StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
            semantic_vocabulary::BooleanWidth::BYTE,
        ));
        let non_total_index = StructuralTypeIndex::new(&types);
        assert_eq!(
            validate_access_view_schema_with(
                &non_total_index,
                &qualifications,
                root,
                &mut Vec::new()
            ),
            Err("nonresident access View requires total scalar decoding evidence")
        );

        // Negative twin 2: cyclic record back-edge rejected cleanly.
        types[0].shape = StructuralTypeShape::Record {
            fields: vec![structural_field(1, 33)],
            storage: StructuralRecordStorage::Packed,
        };
        let cyclic_index = StructuralTypeIndex::new(&types);
        assert_eq!(
            validate_access_view_schema_with(&cyclic_index, &qualifications, root, &mut Vec::new()),
            Err("nonresident access View cannot decode cyclic inline content")
        );
    }

    #[test]
    fn validate_access_view_schema_rejects_requires_scalar_qualifications_and_access_records() {
        use semantic_vocabulary::{
            AuthoredRecordStorage, Proposition, QualifiedScalarType, ScalarQualificationSetId,
        };
        use terminal_psi::{
            ScalarFieldQualification, ScalarPrimitiveQualification, ScalarQualificationCatalog,
        };

        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let scalar_field = |id: u64| StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::ABSENT,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Scalar(u32_scalar),
            storage: None,
        };
        let authored = AuthoredRecordStorage {
            byte_size: 4,
            byte_alignment: 4,
        };

        let mut requires_record = test_type(
            2,
            StructuralTypeShape::Record {
                fields: vec![scalar_field(1)],
                storage: StructuralRecordStorage::Packed,
            },
        );
        requires_record.requires.push(Proposition::Truth);

        let types = vec![
            test_type(1, StructuralTypeShape::PrimitiveScalar(u32_scalar)),
            requires_record,
            test_type(
                3,
                StructuralTypeShape::Record {
                    fields: vec![scalar_field(2)],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            test_type(
                4,
                StructuralTypeShape::Record {
                    fields: vec![scalar_field(3)],
                    storage: StructuralRecordStorage::AccessView(authored),
                },
            ),
            test_type(
                5,
                StructuralTypeShape::Record {
                    fields: vec![scalar_field(4)],
                    storage: StructuralRecordStorage::Accessor(authored),
                },
            ),
        ];
        let type_index = StructuralTypeIndex::new(&types);
        let empty = ScalarQualificationCatalog::default();

        // Positive baseline: unqualified primitive scalar and plain packed record.
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &empty,
                StructuralTypeId::new(1).unwrap(),
                &mut Vec::new()
            ),
            Ok(())
        );
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &empty,
                StructuralTypeId::new(3).unwrap(),
                &mut Vec::new()
            ),
            Ok(())
        );

        // Negative: requires clause on schema record.
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &empty,
                StructuralTypeId::new(2).unwrap(),
                &mut Vec::new()
            ),
            Err("nonresident access View requires content validity or custody evidence")
        );

        // Negative: access-view and accessor records.
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &empty,
                StructuralTypeId::new(4).unwrap(),
                &mut Vec::new()
            ),
            Err("nonresident access View requires explicit content validity or custody evidence")
        );
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &empty,
                StructuralTypeId::new(5).unwrap(),
                &mut Vec::new()
            ),
            Err("nonresident access View requires explicit content validity or custody evidence")
        );

        // Negative: non-zero scalar primitive qualification and scalar field qualification.
        let mut qualified = ScalarQualificationCatalog::default();
        qualified.primitives.push(ScalarPrimitiveQualification {
            structural_type: StructuralTypeId::new(1).unwrap(),
            value_type: QualifiedScalarType {
                scalar_type: u32_scalar,
                qualifications: ScalarQualificationSetId::new(1),
                secrecy: Default::default(),
            },
        });
        qualified.fields.push(ScalarFieldQualification {
            field: StructuralFieldId::new(2).unwrap(),
            value_type: QualifiedScalarType {
                scalar_type: u32_scalar,
                qualifications: ScalarQualificationSetId::new(1),
                secrecy: Default::default(),
            },
        });
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &qualified,
                StructuralTypeId::new(1).unwrap(),
                &mut Vec::new()
            ),
            Err("nonresident access View requires content validity or custody evidence")
        );
        assert_eq!(
            validate_access_view_schema_with(
                &type_index,
                &qualified,
                StructuralTypeId::new(3).unwrap(),
                &mut Vec::new()
            ),
            Err("nonresident access View requires total field decoding evidence")
        );
    }
}
