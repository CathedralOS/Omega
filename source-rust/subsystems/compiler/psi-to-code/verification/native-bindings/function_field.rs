// Resolves Build-evaluated function-pointer fields to native byte offsets and
// traces borrowed function-table provenance back to an admitted external supplier.

use build_providers::plans::EvaluatedFunctionField;
use calling_conventions::FunctionFieldLocation;
use semantic_vocabulary::ScalarType;
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryParameterKind, StructuralFieldType, StructuralTypeShape,
    TerminalModule,
};

pub fn resolve_function_field(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
) -> Result<FunctionFieldLocation, String> {
    let selector = evaluated.selector();
    let (formal, table) = selected_table(module, boundary, evaluated)?;
    let record = module
        .structural_type(table.structural_type)
        .ok_or("function table formal lost its borrowed type")?;
    let StructuralTypeShape::Record { fields, storage } = &record.shape else {
        return Err("function table formal does not borrow a record".into());
    };
    if matches!(
        storage,
        terminal_psi::StructuralRecordStorage::AccessView(_)
    ) {
        return resolve_access_view_function_field(module, evaluated, formal, record.id);
    }
    if module
        .identities
        .text(record.declaration_identity)
        .map(str::as_bytes)
        != Some(selector.field.owner_identity.as_slice())
    {
        return Err("function field owner differs from the borrowed table".into());
    }
    let field = resolve_unique_live_address_field(module, fields, &selector.field.member_identity)?;
    let target = evaluated.target();
    let mut geometry = terminal_semantics::ReferenceStorageGeometry::new(
        module.types.structural_types.iter(),
        |extent| {
            Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                extent,
            ))
        },
    )
    .with_target_carriers(Some(runtime_abi::target_carrier_layout(
        target.native_target(),
    )))
    .with_record_storage(crate::layout::TerminalRecordStorage { module, target });
    let placement = geometry
        .record_fields(record.id)
        .map_err(|error| format!("function table has no closed native layout: {error}"))?
        .into_iter()
        .find(|placement| placement.declaration.id == field.id)
        .ok_or("function field has no native address storage")?;
    if placement.repeated.is_some()
        || placement
            .storage
            .and_then(|storage| storage.stored_scalar())
            .is_some_and(|stored| Some(stored) != field.field_type.scalar_type())
    {
        return Err("function field has no single native address representation".into());
    }
    let byte_offset = placement
        .byte_offset
        .and_then(|offset| u32::try_from(offset).ok())
        .ok_or("function field has no single native address offset")?;
    Ok(FunctionFieldLocation {
        selector: evaluated.receipt().locator_identity_digest(),
        formal,
        byte_offset,
    })
}

fn resolve_unique_live_address_field<'module>(
    module: &TerminalModule,
    fields: &'module [terminal_psi::StructuralFieldDeclaration],
    member_identity: &[u8],
) -> Result<&'module terminal_psi::StructuralFieldDeclaration, String> {
    let mut matching_fields = fields.iter().filter(|field| {
        module
            .identities
            .text(field.declaration_identity)
            .is_some_and(|identity| identity.as_bytes() == member_identity)
    });
    let field = matching_fields
        .next()
        .ok_or("function field has no declared member in the borrowed table")?;
    if matching_fields.next().is_some()
        || !matches!(field.field_type, StructuralFieldType::Scalar(ScalarType::Integer(integer)) if integer.is_address())
        || field.relevance.is_erased()
    {
        return Err("function field must be one live non-atomic address".into());
    }
    Ok(field)
}

fn parameter_has_backing_grant(
    module: &TerminalModule,
    parameter: &terminal_psi::StructuralParameterDeclaration,
    carrier: semantic_vocabulary::StructuralTypeId,
    granted: semantic_vocabulary::StructuralDomainId,
) -> bool {
    let Some((region_identity, _)) =
        terminal_semantics::backing_range_region_field(module, carrier)
    else {
        return false;
    };
    let region_path = [terminal_psi::StructuralPathSegment::Field(region_identity)];
    let (projected, _) = terminal_psi::StructuralPathQualification::select(
        &parameter.qualifications,
        &parameter.projected_qualifications,
        &region_path,
    );
    projected.contains(&granted)
        || parameter
            .additional_input_qualifications
            .iter()
            .any(|qualification| {
                qualification.path.as_ref() == region_path.as_slice()
                    && qualification.domain == granted
            })
}

/// Resolve a function-pointer field through a placed `AccessView` carrier
/// (`|access|::view_backing`), verifying that the semantic schema owns the exact
/// live non-atomic `address` field, that the access policy permits reading it,
/// and that its physical offset and pointer width match the target layout.
fn resolve_access_view_function_field(
    module: &TerminalModule,
    evaluated: &EvaluatedFunctionField,
    formal: u32,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> Result<FunctionFieldLocation, String> {
    let selector = evaluated.selector();
    let mut matching_views = module
        .access
        .access_view_plans
        .iter()
        .filter(|plan| plan.carrier == carrier);
    let view_plan = match (matching_views.next(), matching_views.next()) {
        (Some(plan), None) => plan,
        (None, _) => {
            return Err("function table access view lost its validated access plan".into());
        }
        (Some(_), Some(_)) => {
            return Err("function table access view matched multiple access plans".into());
        }
    };
    let schema = module
        .structural_type(view_plan.schema)
        .ok_or("function table access view lost its semantic schema")?;
    if module
        .identities
        .text(schema.declaration_identity)
        .map(str::as_bytes)
        != Some(selector.field.owner_identity.as_slice())
    {
        return Err("function field owner differs from the borrowed table".into());
    }
    let StructuralTypeShape::Record { fields, .. } = &schema.shape else {
        return Err("function table formal does not borrow a record".into());
    };
    let field = resolve_unique_live_address_field(module, fields, &selector.field.member_identity)?;
    let mut matching_view_fields = view_plan
        .fields
        .iter()
        .filter(|view_field| view_field.schema_field == field.identity);
    let view_field = match (matching_view_fields.next(), matching_view_fields.next()) {
        (Some(view_field), None) => view_field,
        (None, _) => {
            return Err("function field is not readable through the borrowed access view".into());
        }
        (Some(_), Some(_)) => {
            return Err("function field matched multiple slots in the borrowed access view".into());
        }
    };
    if !view_field
        .operations
        .iter()
        .any(|operation| operation.kind == terminal_psi::TerminalAccessorKind::Read)
    {
        return Err("function field is not readable through the borrowed access view".into());
    }
    let access_entry = view_plan
        .placement
        .access()
        .plan()
        .entries()
        .get(view_field.access_slot as usize)
        .ok_or("function field lost its validated access slot")?;
    if !access_entry.access().operation_names().contains(&"read") {
        return Err("function field is not readable through the borrowed access view".into());
    }
    let descriptor = view_plan
        .placement
        .access()
        .field_descriptor(access_entry.key());
    let region = view_plan
        .placement
        .access()
        .field_region(access_entry.key());
    let offset = descriptor
        .map(|field_descriptor| field_descriptor.container_byte_offset())
        .or_else(|| region.map(|field_region| field_region.byte_offset()))
        .ok_or("function field has no single native address offset")?;
    let byte_length = region
        .map(|field_region| field_region.byte_length())
        .or_else(|| {
            descriptor.map(|field_descriptor| field_descriptor.effect_footprint().length_bytes())
        })
        .ok_or("function field has no single native address representation")?;
    let pointer_bytes =
        runtime_abi::target_carrier_layout(evaluated.target().native_target()).pointer_byte_size;
    if byte_length != pointer_bytes {
        return Err("function field has no single native address representation".into());
    }
    let byte_offset =
        u32::try_from(offset).map_err(|_| "function field has no single native address offset")?;
    Ok(FunctionFieldLocation {
        selector: evaluated.receipt().locator_identity_digest(),
        formal,
        byte_offset,
    })
}

const MISSING_TABLE_ISSUER: &str = "native function table needs provenance from an admitted foreign issuer; a readable record alone cannot establish its function address";

fn selected_table<'module>(
    module: &TerminalModule,
    boundary: &'module BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
) -> Result<(u32, &'module terminal_psi::StructuralParameterDeclaration), String> {
    let selector = evaluated.selector();
    let formal = u32::try_from(selector.table.declaration_position)
        .map_err(|_| "function table formal exceeds its native coordinate")?;
    // A selector names a source formal. Terminal Psi indexes scalar and
    // structural arguments separately and retains their interleaving here.
    let (selected, prior) = boundary
        .parameter_order
        .get(..=formal as usize)
        .and_then(|parameters| parameters.split_last())
        .ok_or("function table formal is outside the boundary signature")?;
    if *selected != BoundaryParameterKind::Structural {
        return Err("function table formal must be structural".into());
    }
    let lane = prior
        .iter()
        .filter(|&&kind| kind == BoundaryParameterKind::Structural)
        .count();
    let table = boundary
        .structural_parameters
        .get(lane)
        .filter(|parameter| {
            parameter.position as usize == lane
                && matches!(
                    parameter.access,
                    terminal_psi::reading_borrow_pair_pattern!()
                )
        })
        .ok_or("function table formal must be a readable record borrow")?;
    // Both layout resolution and admission must reject a plain table with
    // no possible issuer. Access views have a separate lifecycle proof.
    if table.qualifications.is_empty()
        && !table
            .additional_input_qualifications
            .iter()
            .any(|qualification| qualification.path.is_empty())
        && !is_access_view_carrier(module, table.structural_type)
    {
        return Err(MISSING_TABLE_ISSUER.into());
    }
    if module.identities.text(boundary.identity).map(str::as_bytes)
        != Some(selector.table.requirement_application.as_slice())
    {
        return Err("function table formal belongs to a different requirement application".into());
    }
    Ok((formal, table))
}

// Hybrid bitset for dense `MachineId` values (< 1M) with a sorted overflow vec
// for sparse IDs, avoiding a HashSet during transitive call-closure walks.
struct DenseMachineSet {
    words: Vec<u64>,
    overflow: Vec<semantic_vocabulary::MachineId>, // Kept sorted for binary search.
}

impl DenseMachineSet {
    const MAX_BITSET_ID: u64 = 1 << 20;

    fn new() -> Self {
        Self {
            words: Vec::new(),
            overflow: Vec::new(),
        }
    }

    fn contains(&self, id: semantic_vocabulary::MachineId) -> bool {
        let raw = id.get();
        if raw < Self::MAX_BITSET_ID {
            let bit = raw as usize;
            let word = bit >> 6;
            self.words
                .get(word)
                .is_some_and(|bits| (bits & (1u64 << (bit & 63))) != 0)
        } else {
            self.overflow.binary_search(&id).is_ok()
        }
    }

    fn insert(&mut self, id: semantic_vocabulary::MachineId) -> bool {
        let raw = id.get();
        if raw < Self::MAX_BITSET_ID {
            let bit = raw as usize;
            let word = bit >> 6;
            if word >= self.words.len() {
                self.words.resize(word + 1, 0);
            }
            let mask = 1u64 << (bit & 63);
            let prev = self.words[word];
            self.words[word] = prev | mask;
            (prev & mask) == 0
        } else {
            match self.overflow.binary_search(&id) {
                Ok(_) => false,
                Err(insert_position) => {
                    self.overflow.insert(insert_position, id);
                    true
                }
            }
        }
    }
}

/// Lazily populated sorted-slice lookups scoped to a single `check_table_issuers`
/// verification pass, avoiding repeated full-module scans across recursive domain
/// and route checks.
#[derive(Default)]
struct TableProvenanceIndex {
    local_established_referents: Option<Vec<semantic_vocabulary::StructuralTypeId>>,
    access_views_by_carrier: Option<Vec<(semantic_vocabulary::StructuralTypeId, usize)>>,
    boundaries_by_identity: Option<Vec<(terminal_psi::TerminalIdentityIndex, usize)>>,
    boundaries_by_decl_id: Option<Vec<(terminal_psi::TerminalIdentityIndex, usize)>>,
    machines_by_decl_id: Option<Vec<(terminal_psi::TerminalIdentityIndex, usize)>>,
    provider_candidates_by_identity: Option<Vec<(terminal_psi::TerminalIdentityIndex, usize)>>,
    conformance_rows_by_requirement:
        Option<Vec<(terminal_psi::TerminalIdentityIndex, usize, usize)>>,
    provider_candidate_pairs: Option<
        Vec<(
            semantic_vocabulary::BoundaryMachineId,
            semantic_vocabulary::MachineId,
        )>,
    >,
    native_rows_by_decl_id: Option<Vec<(terminal_psi::TerminalIdentityIndex, usize)>>,
}

impl TableProvenanceIndex {
    fn has_local_access_view_establishment(
        &mut self,
        module: &TerminalModule,
        carrier: semantic_vocabulary::StructuralTypeId,
    ) -> bool {
        let referents = self.local_established_referents.get_or_insert_with(|| {
            let mut found = Vec::new();
            for (machine_slot, machine) in module.machines.iter().enumerate() {
                if let Some((slab, span)) = module.machine_body(machine_slot) {
                    for op_row in slab.ops(span) {
                        if op_row.op_tag()
                            != Some(
                                terminal_psi::machines::body_slab::OpTag::EstablishAccessReference,
                            )
                        {
                            continue;
                        }
                        if let Some(result) = op_row.structural_result(slab)
                            && let Some(ty) = module.structural_type(result.structural_type)
                            && let StructuralTypeShape::Reference { referent, .. } = ty.shape
                        {
                            found.push(referent);
                        }
                    }
                } else {
                    for block in &machine.blocks {
                        for operation in &block.operations {
                            if !matches!(
                                operation.kind,
                                terminal_psi::OperationKind::EstablishAccessReference { .. }
                            ) {
                                continue;
                            }
                            if let Some(result) = operation.result.structural()
                                && let Some(ty) = module.structural_type(result.structural_type)
                                && let StructuralTypeShape::Reference { referent, .. } = ty.shape
                            {
                                found.push(referent);
                            }
                        }
                    }
                }
            }
            if !found.is_sorted() {
                found.sort_unstable();
            }
            found.dedup();
            found
        });
        referents.binary_search(&carrier).is_ok()
    }

    fn access_view_indices(
        &mut self,
        module: &TerminalModule,
        carrier: semantic_vocabulary::StructuralTypeId,
    ) -> &[(semantic_vocabulary::StructuralTypeId, usize)] {
        let entries = self.access_views_by_carrier.get_or_insert_with(|| {
            let mut rows = module
                .access
                .access_view_plans
                .iter()
                .enumerate()
                .map(|(index, plan)| (plan.carrier, index))
                .collect::<Vec<_>>();
            if !rows.is_sorted_by_key(|(key, _)| *key) {
                rows.sort_unstable_by_key(|(key, _)| *key);
            }
            rows
        });
        let start = entries.partition_point(|(key, _)| *key < carrier);
        let end = entries[start..].partition_point(|(key, _)| *key == carrier) + start;
        &entries[start..end]
    }

    fn boundary_indices_by_identity(
        &mut self,
        module: &TerminalModule,
        identity: terminal_psi::TerminalIdentityIndex,
    ) -> &[(terminal_psi::TerminalIdentityIndex, usize)] {
        let entries = self.boundaries_by_identity.get_or_insert_with(|| {
            let mut rows = module
                .interfaces
                .boundary_machines
                .iter()
                .enumerate()
                .map(|(index, boundary)| (boundary.identity, index))
                .collect::<Vec<_>>();
            if !rows.is_sorted_by_key(|(key, _)| *key) {
                rows.sort_unstable_by_key(|(key, _)| *key);
            }
            rows
        });
        let start = entries.partition_point(|(key, _)| *key < identity);
        let end = entries[start..].partition_point(|(key, _)| *key == identity) + start;
        &entries[start..end]
    }

    fn boundary_indices_by_decl_id(
        &mut self,
        module: &TerminalModule,
        decl_id: terminal_psi::TerminalIdentityIndex,
    ) -> &[(terminal_psi::TerminalIdentityIndex, usize)] {
        let entries = self.boundaries_by_decl_id.get_or_insert_with(|| {
            let mut rows = Vec::with_capacity(module.interfaces.boundary_machines.len());
            for (index, boundary) in module.interfaces.boundary_machines.iter().enumerate() {
                let Some(contract) = boundary.declaration.as_ref() else {
                    continue;
                };
                let state_id = contract.source.state.identity();
                rows.push((state_id, index));
                if let Some(spec) = contract.source.specialization.as_ref()
                    && spec.template_semantic_declaration != state_id
                {
                    rows.push((spec.template_semantic_declaration, index));
                }
            }
            if !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows.dedup();
            rows
        });
        let start = entries.partition_point(|(key, _)| *key < decl_id);
        let end = entries[start..].partition_point(|(key, _)| *key == decl_id) + start;
        &entries[start..end]
    }

    fn machine_indices_by_decl_id(
        &mut self,
        module: &TerminalModule,
        decl_id: terminal_psi::TerminalIdentityIndex,
    ) -> &[(terminal_psi::TerminalIdentityIndex, usize)] {
        let entries = self.machines_by_decl_id.get_or_insert_with(|| {
            let mut rows = Vec::with_capacity(module.machines.len());
            for (index, machine) in module.machines.iter().enumerate() {
                let Some(contract) = machine.declaration.as_ref() else {
                    continue;
                };
                rows.push((contract.semantic_declaration, index));
                if let Some(spec) = contract.specialization.as_ref()
                    && spec.template_semantic_declaration != contract.semantic_declaration
                {
                    rows.push((spec.template_semantic_declaration, index));
                }
            }
            if !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows.dedup();
            rows
        });
        let start = entries.partition_point(|(key, _)| *key < decl_id);
        let end = entries[start..].partition_point(|(key, _)| *key == decl_id) + start;
        &entries[start..end]
    }

    fn route_authorizes_any_checked_body(
        &mut self,
        module: &TerminalModule,
        declaration: &terminal_psi::NominalDeclarationIdentity,
        requirement_identity: terminal_psi::TerminalIdentityIndex,
    ) -> bool {
        let candidate_entries = self.provider_candidates_by_identity.get_or_insert_with(|| {
            let mut rows = Vec::with_capacity(module.interfaces.provider_candidates.len());
            for (index, candidate) in module.interfaces.provider_candidates.iter().enumerate() {
                rows.push((candidate.source_requirement_identity, index));
                if let Some(boundary_decl) = module
                    .boundary_machine(candidate.boundary)
                    .and_then(|boundary| boundary.declaration.as_ref())
                {
                    if boundary_decl.source.callable != candidate.source_requirement_identity {
                        rows.push((boundary_decl.source.callable, index));
                    }
                    if let Some(spec) = boundary_decl.source.specialization.as_ref()
                        && spec.template_callable != candidate.source_requirement_identity
                        && spec.template_callable != boundary_decl.source.callable
                    {
                        rows.push((spec.template_callable, index));
                    }
                }
            }
            if !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows.dedup();
            rows
        });
        let c_start = candidate_entries.partition_point(|(key, _)| *key < requirement_identity);
        for &(key, candidate_index) in &candidate_entries[c_start..] {
            if key != requirement_identity {
                break;
            }
            let candidate = &module.interfaces.provider_candidates[candidate_index];
            let matched = candidate.source_requirement_identity == requirement_identity
                || module
                    .boundary_machine(candidate.boundary)
                    .and_then(|boundary| boundary.declaration.as_ref())
                    .is_some_and(|boundary_decl| {
                        let same_direct = boundary_decl.source.state == *declaration
                            && (candidate.source_requirement_identity == requirement_identity
                                || boundary_decl.source.callable == requirement_identity);
                        let same_specialized = boundary_decl
                            .source
                            .specialization
                            .as_ref()
                            .is_some_and(|spec| spec.template_callable == requirement_identity);
                        same_direct || same_specialized
                    });
            if matched {
                return true;
            }
        }
        let conformance_entries = self.conformance_rows_by_requirement.get_or_insert_with(|| {
            let mut rows = Vec::new();
            for (app_index, application) in module
                .proofs
                .closed_conformance_applications
                .iter()
                .enumerate()
            {
                for (row_index, row) in application.rows.iter().enumerate() {
                    if row.realization_callable_identity.is_some() {
                        rows.push((row.public_requirement_identity, app_index, row_index));
                    }
                }
            }
            if !rows.is_sorted_by_key(|(key, _, _)| *key) {
                rows.sort_unstable_by_key(|(key, _, _)| *key);
            }
            rows
        });
        let r_start =
            conformance_entries.partition_point(|(key, _, _)| *key < requirement_identity);
        for &(key, app_index, row_index) in &conformance_entries[r_start..] {
            if key != requirement_identity {
                break;
            }
            let row = &module.proofs.closed_conformance_applications[app_index].rows[row_index];
            if row.requirement_declaration == *declaration {
                return true;
            }
        }
        false
    }

    fn has_provider_candidate_pair(
        &mut self,
        module: &TerminalModule,
        boundary: semantic_vocabulary::BoundaryMachineId,
        machine: semantic_vocabulary::MachineId,
    ) -> bool {
        let pairs = self.provider_candidate_pairs.get_or_insert_with(|| {
            let mut rows = module
                .interfaces
                .provider_candidates
                .iter()
                .map(|candidate| (candidate.boundary, candidate.candidate))
                .collect::<Vec<_>>();
            if !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows.dedup();
            rows
        });
        pairs.binary_search(&(boundary, machine)).is_ok()
    }

    fn native_row_indices_by_decl_id(
        &mut self,
        module: &TerminalModule,
        retained: &super::RetainedNativeBindings,
        decl_id: terminal_psi::TerminalIdentityIndex,
    ) -> &[(terminal_psi::TerminalIdentityIndex, usize)] {
        let entries = self.native_rows_by_decl_id.get_or_insert_with(|| {
            let mut rows = Vec::with_capacity(retained.rows.len());
            for (index, row) in retained.rows.iter().enumerate() {
                match &row.binding {
                    build_providers::plans::EvaluatedNativeBinding::Import(_)
                    | build_providers::plans::EvaluatedNativeBinding::Syscall(_)
                    | build_providers::plans::EvaluatedNativeBinding::FunctionField(_) => {}
                }
                let Some(issuer) = module.boundary_machine(row.boundary) else {
                    continue;
                };
                let Some(contract) = issuer.declaration.as_ref() else {
                    continue;
                };
                let state_id = contract.source.state.identity();
                rows.push((state_id, index));
                if let Some(specialization) = contract.source.specialization.as_ref()
                    && specialization.template_semantic_declaration != state_id
                {
                    rows.push((specialization.template_semantic_declaration, index));
                }
            }
            if !rows.is_sorted() {
                rows.sort_unstable();
            }
            rows.dedup();
            rows
        });
        let start = entries.partition_point(|(key, _)| *key < decl_id);
        let end = entries[start..].partition_point(|(key, _)| *key == decl_id) + start;
        &entries[start..end]
    }
}

/// Trace the table's protection to an external supplier in this Product. An
/// arbitrary source record can contain exactly the same `address` bits.
/// A checked helper may preserve an issued domain while forwarding its table,
/// an admitted `FunctionFieldBinding` on a parent table may issue a child table
/// (forming an acyclic foreign provenance chain such as COM or CLAP factories),
/// and `|access|::view_backing` may project a checked `@T` view from a
/// `BackedRange in Granted` whose own provenance traces back to an admitted
/// external, entry, or firmware table supplier.
pub(super) fn check_table_issuers(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
) -> Result<(), String> {
    let (_, table) = selected_table(module, boundary, evaluated)?;
    let mut visited = Vec::new();
    let mut index = TableProvenanceIndex::default();
    if admits_table_parameter_provenance(module, table, retained, profile, &mut visited, &mut index)
    {
        return Ok(());
    }
    Err(MISSING_TABLE_ISSUER.into())
}

fn admits_table_parameter_provenance(
    module: &TerminalModule,
    table: &terminal_psi::StructuralParameterDeclaration,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    let required = table
        .additional_input_qualifications
        .iter()
        .filter(|qualification| qualification.path.is_empty())
        .map(|qualification| qualification.domain);
    for id in table.qualifications.iter().copied().chain(required) {
        if admits_table_domain(
            module,
            retained,
            profile,
            table.structural_type,
            id,
            visited,
            index,
        ) {
            return true;
        }
    }
    admits_access_view_table(
        module,
        retained,
        profile,
        table.structural_type,
        visited,
        index,
    )
}

fn admits_selected_table_provenance(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    let Ok((_, table)) = selected_table(module, boundary, evaluated) else {
        return false;
    };
    admits_table_parameter_provenance(module, table, retained, profile, visited, index)
}

/// Evaluate the exact sealed establishment routes governing `domain`, whether
/// recorded directly in `establishment_routes` or in a checked `access_policy`
/// (`Issuance::Only { routes }`), without allocating a temporary `Vec`.
/// Returns `false` when issuance is unrestricted or unevaluated.
fn check_domain_routes<S>(
    domain: &terminal_psi::StructuralDomainDeclaration,
    state: &mut S,
    on_empty: impl FnOnce(&mut S) -> bool,
    mut on_route: impl FnMut(&mut S, &terminal_psi::StructuralEstablishmentRoute) -> bool,
) -> bool {
    let Some(direct) = domain.establishment_routes.as_ref() else {
        return false;
    };
    if !direct.is_empty() {
        return direct.iter().all(|route| on_route(state, route));
    }
    let Some(plan_routes) = domain
        .access_policy
        .as_ref()
        .and_then(|plan| plan.issuance.as_ref())
    else {
        return false;
    };
    if plan_routes.is_empty() {
        on_empty(state)
    } else {
        plan_routes.iter().all(|(_, route)| on_route(state, route))
    }
}

fn admits_table_domain(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    id: semantic_vocabulary::StructuralDomainId,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    if visited.contains(&id) {
        return false;
    }
    let Some(domain) = module.structural_domain(id) else {
        return false;
    };
    if domain.carrier != carrier {
        return false;
    }
    visited.push(id);
    let admitted = check_domain_routes(
        domain,
        index,
        |index| admits_external_entry_table_supplier(module, retained, profile, id, index),
        |index, route| {
            admits_table_issuer(
                module, retained, profile, carrier, id, route, visited, index,
            )
        },
    );
    visited.pop();
    admitted
}

fn admits_table_issuer(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    domain: semantic_vocabulary::StructuralDomainId,
    route: &terminal_psi::StructuralEstablishmentRoute,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    match route {
        terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
            declaration,
            requirement_identity,
        } => {
            if admits_native_binding_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
                visited,
                index,
            ) {
                return true;
            }
            if admits_handoff_entry_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
                index,
            ) {
                return true;
            }
            admits_view_extent_route(
                module,
                retained,
                profile,
                carrier,
                declaration,
                *requirement_identity,
                visited,
                index,
            )
        }
        terminal_psi::StructuralEstablishmentRoute::ExactMachine {
            declaration,
            machine_identity,
        } => {
            admits_view_extent_wrapper_machine(
                module,
                retained,
                profile,
                carrier,
                declaration,
                *machine_identity,
                visited,
                index,
            ) || admits_installed_entry_issuer_machine(
                module,
                retained,
                profile,
                carrier,
                domain,
                declaration,
                *machine_identity,
                index,
            )
        }
        terminal_psi::StructuralEstablishmentRoute::CheckedRequirement { .. } => false,
    }
}

/// Admits a function-pointer table whose carrier is a single-`address` record
/// governed by a read-only (`writers.is_empty()`) sealed domain issued
/// exclusively by a checked machine taking a borrowed record carrying a sealed,
/// read-only custody domain whose own issuing machines reach a Build-admitted
/// native memory boundary (such as `{system}/executable_installation`'s
/// `resolve_installed_entry(@CodePlacement, offset)`).
fn admits_installed_entry_issuer_machine(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    domain: semantic_vocabulary::StructuralDomainId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    machine_identity: terminal_psi::TerminalIdentityIndex,
    index: &mut TableProvenanceIndex,
) -> bool {
    let Some(carrier_decl) = module.structural_type(carrier) else {
        return false;
    };
    let StructuralTypeShape::Record { fields, .. } = &carrier_decl.shape else {
        return false;
    };
    let live_fields: Vec<_> = fields
        .iter()
        .filter(|field| !field.relevance.is_erased())
        .collect();
    if live_fields.len() != 1
        || !matches!(
            live_fields[0].field_type,
            StructuralFieldType::Scalar(ScalarType::Integer(integer)) if integer.is_address()
        )
    {
        return false;
    }
    let Some(domain_decl) = module.structural_domain(domain) else {
        return false;
    };
    let Some(policy) = domain_decl.access_policy.as_ref() else {
        return false;
    };
    if !policy_denies_all_writes(policy) {
        return false;
    }

    let matching_issuers: Vec<usize> = index
        .machine_indices_by_decl_id(module, declaration.identity())
        .iter()
        .filter_map(|&(_, machine_index)| {
            let machine = &module.machines[machine_index];
            machine
                .declaration
                .as_ref()
                .is_some_and(|contract| {
                    machine_matches_route(module, contract, declaration, machine_identity)
                })
                .then_some(machine_index)
        })
        .collect();
    if matching_issuers.is_empty() {
        return false;
    }

    let mut type_search = StructuralTypeSearchScratch::default();
    for machine_index in matching_issuers {
        let issuer = &module.machines[machine_index];
        // Prevent laundering an unsealed carrier through the issuer's inputs.
        if issuer.structural_parameters.iter().any(|parameter| {
            structural_type_contains(module, parameter.structural_type, carrier, &mut type_search)
        }) {
            return false;
        }
        // Require a borrowed placement parameter carrying a sealed, read-only
        // custody domain (either on the parameter itself or on a projected
        // field, e.g. `CodePlacement.custody: CodePlacementCustody::Live`)
        // whose root-creating issuers reach a Build-admitted native `Import`
        // or `Syscall` binding (such as `ExecutableMemoryHost` -> `mmap`/
        // `mprotect`/`VirtualAlloc`/`VirtualProtect`).
        let has_sealed_custody_parameter = issuer.structural_parameters.iter().any(|parameter| {
            if !matches!(
                parameter.access,
                terminal_psi::StructuralAccess::SharedBorrow
                    | terminal_psi::StructuralAccess::MutableBorrow
            ) {
                return false;
            }
            parameter
                .qualifications
                .iter()
                .copied()
                .chain(
                    parameter
                        .projected_qualifications
                        .iter()
                        .map(|projected| projected.domain),
                )
                .chain(
                    parameter
                        .additional_input_qualifications
                        .iter()
                        .map(|qualification| qualification.domain),
                )
                .any(|custody_domain_id| {
                    custody_domain_id != domain
                        && custody_domain_backed_by_native_binding(
                            module,
                            retained,
                            profile,
                            custody_domain_id,
                            index,
                        )
                })
        });
        if !has_sealed_custody_parameter {
            return false;
        }
    }
    true
}

fn policy_denies_all_writes(policy: &terminal_psi::StructuralDomainAccessPlan) -> bool {
    policy.writers.iter().any(|((node, path), callers)| {
        *node == policy.schema.root() && path.as_deref() == Some(&[]) && callers.is_empty()
    })
}

fn parameter_carries_domain(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    parameter.qualifications.contains(&domain)
        || parameter
            .projected_qualifications
            .iter()
            .any(|projected| projected.domain == domain)
        || parameter
            .additional_input_qualifications
            .iter()
            .any(|qualification| qualification.domain == domain)
}

fn boundary_is_admitted_native_import_or_syscall(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> bool {
    retained.rows.iter().any(|row| {
        row.boundary == boundary
            && matches!(
                row.binding,
                build_providers::plans::EvaluatedNativeBinding::Import(_)
                    | build_providers::plans::EvaluatedNativeBinding::Syscall(_)
            )
            && super::CheckedNativeBinding::admit_requirement(
                row,
                &retained.identities,
                module,
                profile,
            )
            .is_ok()
    })
}

fn machine_reaches_admitted_native_binding(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    root_machine: semantic_vocabulary::MachineId,
) -> bool {
    let mut visited = Vec::new();
    let mut worklist = vec![root_machine];
    while let Some(machine_id) = worklist.pop() {
        if visited.contains(&machine_id) || visited.len() >= 64 {
            continue;
        }
        visited.push(machine_id);
        let Some(machine_slot) = module
            .machines
            .iter()
            .position(|machine| machine.id == machine_id)
        else {
            continue;
        };
        let machine = &module.machines[machine_slot];
        if let Some((slab, span)) = module.machine_body(machine_slot) {
            for block_row in slab.blocks(span) {
                for op_row in slab.block_ops(block_row) {
                    let operation = op_row.decode_operation(slab);
                    if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } =
                        &operation.kind
                    {
                        if boundary_is_admitted_native_import_or_syscall(
                            module, retained, profile, *boundary,
                        ) {
                            return true;
                        }
                        for candidate in &module.interfaces.provider_candidates {
                            if candidate.boundary == *boundary {
                                worklist.push(candidate.candidate);
                            }
                        }
                    }
                    if let Some(call) = operation.module_invocation() {
                        worklist.push(call.callee);
                    }
                }
                let terminator = slab.terminator(block_row);
                if let Some(callee) = terminator.direct_callee(slab) {
                    worklist.push(callee);
                }
                if let terminal_psi::Terminator::ExternalCompletion { boundary, .. } =
                    terminator.decode_terminator(slab)
                {
                    if boundary_is_admitted_native_import_or_syscall(
                        module, retained, profile, boundary,
                    ) {
                        return true;
                    }
                    for candidate in &module.interfaces.provider_candidates {
                        if candidate.boundary == boundary {
                            worklist.push(candidate.candidate);
                        }
                    }
                }
            }
        } else {
            for block in &machine.blocks {
                for operation in &block.operations {
                    if let terminal_psi::OperationKind::BoundaryCall { boundary, .. } =
                        &operation.kind
                    {
                        if boundary_is_admitted_native_import_or_syscall(
                            module, retained, profile, *boundary,
                        ) {
                            return true;
                        }
                        for candidate in &module.interfaces.provider_candidates {
                            if candidate.boundary == *boundary {
                                worklist.push(candidate.candidate);
                            }
                        }
                    }
                    if let Some(call) = operation.module_invocation() {
                        worklist.push(call.callee);
                    }
                }
                match &block.terminator {
                    terminal_psi::Terminator::InvokeNoNormal { callee, .. } => {
                        worklist.push(*callee);
                    }
                    terminal_psi::Terminator::ExternalCompletion { boundary, .. } => {
                        if boundary_is_admitted_native_import_or_syscall(
                            module, retained, profile, *boundary,
                        ) {
                            return true;
                        }
                        for candidate in &module.interfaces.provider_candidates {
                            if candidate.boundary == *boundary {
                                worklist.push(candidate.candidate);
                            }
                        }
                    }
                    terminal_psi::Terminator::EliminateEmpty { .. }
                    | terminal_psi::Terminator::Jump { .. }
                    | terminal_psi::Terminator::Conditional { .. }
                    | terminal_psi::Terminator::StructuralCase { .. }
                    | terminal_psi::Terminator::Return { .. }
                    | terminal_psi::Terminator::ReturnUnit { .. }
                    | terminal_psi::Terminator::ReturnStructural { .. }
                    | terminal_psi::Terminator::Crash { .. }
                    | terminal_psi::Terminator::PrivilegeExit { .. } => {}
                }
            }
        }
    }
    false
}

fn custody_domain_backed_by_native_binding(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    custody_domain_id: semantic_vocabulary::StructuralDomainId,
    index: &mut TableProvenanceIndex,
) -> bool {
    let Some(custody_domain) = module.structural_domain(custody_domain_id) else {
        return false;
    };
    let Some(policy) = custody_domain.access_policy.as_ref() else {
        return false;
    };
    if !policy_denies_all_writes(policy) {
        return false;
    }

    let mut routes: Vec<&terminal_psi::StructuralEstablishmentRoute> = Vec::new();
    match custody_domain.establishment_routes.as_ref() {
        Some(direct) if !direct.is_empty() => routes.extend(direct.iter()),
        Some(_) => {
            let Some(plan_routes) = policy.issuance.as_ref() else {
                return false;
            };
            routes.extend(plan_routes.iter().map(|(_, route)| route));
        }
        None => return false,
    }
    if routes.is_empty() {
        return false;
    }

    let mut issuer_machines = Vec::new();
    for route in routes {
        let terminal_psi::StructuralEstablishmentRoute::ExactMachine {
            declaration,
            machine_identity,
        } = route
        else {
            return false;
        };
        // Unreferenced issuer machines (for example unused lifecycle helpers
        // like `pin_entry`/`unpin_entry`) are pruned from `module.machines`
        // and cannot execute in this module; every live issuer machine present
        // in `module.machines` must still pass inductive custody verification.
        for &(_, machine_index) in index.machine_indices_by_decl_id(module, declaration.identity())
        {
            let machine = &module.machines[machine_index];
            if machine.declaration.as_ref().is_some_and(|contract| {
                machine_matches_route(module, contract, declaration, *machine_identity)
            }) {
                issuer_machines.push(machine.id);
            }
        }
    }

    // Inductive soundness: every live custody issuer that creates fresh custody
    // without consuming an existing `custody_domain_id` input must reach a
    // Build-admitted native `Import` or `Syscall` binding, and at least one
    // such root creator must exist (preventing unrooted custody cycles or
    // all-dead route lists).
    let mut verified_root_creators = 0usize;
    for machine_id in issuer_machines {
        let Some(machine) = module.machine(machine_id) else {
            return false;
        };
        let preserves_existing_custody = machine
            .structural_parameters
            .iter()
            .any(|parameter| parameter_carries_domain(parameter, custody_domain_id));
        if preserves_existing_custody {
            continue;
        }
        if !machine_reaches_admitted_native_binding(module, retained, profile, machine_id) {
            return false;
        }
        verified_root_creators += 1;
    }
    verified_root_creators > 0
}

fn machine_matches_route(
    module: &TerminalModule,
    contract: &terminal_psi::CheckedMachineDeclaration,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    machine_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    let direct = contract.semantic_declaration == declaration.identity()
        && module
            .identities
            .text(machine_identity)
            .zip(module.identities.text(contract.callable))
            .is_some_and(|(issued, callable)| {
                issued
                    == terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
                        callable,
                        contract
                            .specialization
                            .as_ref()
                            .map(|application| &application.commitment),
                    )
            });
    if direct {
        return true;
    }
    contract.specialization.as_ref().is_some_and(|spec| {
        spec.template_semantic_declaration == declaration.identity()
            && spec.template_callable == machine_identity
            && module
                .identities
                .text(spec.template_callable)
                .is_some_and(|identity| !identity.is_empty())
    })
}

fn boundary_matches_route(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
) -> bool {
    boundary.declaration.as_ref().is_some_and(|contract| {
        let direct = contract.source.state == *declaration
            && (boundary.identity == requirement_identity
                || contract.source.callable == requirement_identity
                || module
                    .identities
                    .text(requirement_identity)
                    .zip(module.identities.text(contract.source.callable))
                    .is_some_and(|(issued, callable)| {
                        issued
                            == terminal_psi::CheckedMachineDeclaration::callable_evidence_identity(
                                callable,
                                contract
                                    .source
                                    .specialization
                                    .as_ref()
                                    .map(|application| &application.commitment),
                            )
                    }));
        if direct {
            return true;
        }
        contract.source.specialization.as_ref().is_some_and(|spec| {
            spec.template_callable == requirement_identity
                && (contract.source.state == *declaration
                    || spec.template_semantic_declaration == declaration.identity())
        })
    })
}

// Generation-stamped scratch for structural-type reachability walks. Bumping
// `current_stamp` resets the dense visited table in O(1) instead of zeroing
// the vector on every query; IDs >= `DENSE_TYPE_STAMP_CAP` spill to `sparse_visited`.
const DENSE_TYPE_STAMP_CAP: usize = 65_536;

#[derive(Default)]
struct StructuralTypeSearchScratch {
    visited_stamp: Vec<u32>,
    current_stamp: u32, // 0 is reserved for "unvisited"; wraps back to 1 after clearing.
    sparse_visited: Vec<semantic_vocabulary::StructuralTypeId>,
    worklist: Vec<semantic_vocabulary::StructuralTypeId>,
}

impl StructuralTypeSearchScratch {
    fn reset_for_search(&mut self) {
        self.worklist.clear();
        self.sparse_visited.clear();
        self.current_stamp = self.current_stamp.wrapping_add(1);
        if self.current_stamp == 0 {
            self.visited_stamp.fill(0);
            self.current_stamp = 1;
        }
    }

    fn mark_visited(&mut self, type_id: semantic_vocabulary::StructuralTypeId) -> bool {
        let raw_index = type_id.get() as usize;
        if raw_index < DENSE_TYPE_STAMP_CAP {
            if raw_index >= self.visited_stamp.len() {
                self.visited_stamp.resize(raw_index + 1, 0);
            }
            if self.visited_stamp[raw_index] == self.current_stamp {
                return false;
            }
            self.visited_stamp[raw_index] = self.current_stamp;
            true
        } else {
            if self.sparse_visited.contains(&type_id) {
                return false;
            }
            self.sparse_visited.push(type_id);
            true
        }
    }
}

fn for_each_child_structural_type(
    shape: &StructuralTypeShape,
    mut visit: impl FnMut(semantic_vocabulary::StructuralTypeId) -> bool,
) -> bool {
    match shape {
        StructuralTypeShape::Reference { referent, .. } => visit(*referent),
        StructuralTypeShape::FixedArray { element, .. }
        | StructuralTypeShape::ElementView { element, .. } => visit(*element),
        StructuralTypeShape::Record { fields, .. } => {
            for field in fields {
                if let Some(child_type_id) = field.field_type.as_structural()
                    && visit(child_type_id)
                {
                    return true;
                }
            }
            false
        }
        StructuralTypeShape::Sum { cases } => {
            for case in cases {
                for field in &case.fields {
                    if let Some(child_type_id) = field.field_type.as_structural()
                        && visit(child_type_id)
                    {
                        return true;
                    }
                }
            }
            false
        }
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => {
            for field in fields {
                if let Some(child_type_id) = field.field_type.as_structural()
                    && visit(child_type_id)
                {
                    return true;
                }
            }
            for case in cases {
                for field in &case.fields {
                    if let Some(child_type_id) = field.field_type.as_structural()
                        && visit(child_type_id)
                    {
                        return true;
                    }
                }
            }
            false
        }
        terminal_psi::StructuralTypeShape::Opaque
        | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
        | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
        | terminal_psi::StructuralTypeShape::ByteSequence(_)
        | terminal_psi::StructuralTypeShape::AtomicCell(_)
        | terminal_psi::StructuralTypeShape::TypeParameter => false,
    }
}

fn structural_type_contains(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
    target: semantic_vocabulary::StructuralTypeId,
    scratch: &mut StructuralTypeSearchScratch,
) -> bool {
    if root == target {
        return true;
    }
    scratch.reset_for_search();
    scratch.mark_visited(root);
    scratch.worklist.push(root);

    while let Some(current_type_id) = scratch.worklist.pop() {
        let Some(declaration) = module.structural_type(current_type_id) else {
            continue;
        };
        let found = for_each_child_structural_type(&declaration.shape, |child_type_id| {
            if child_type_id == target {
                return true;
            }
            if scratch.mark_visited(child_type_id) {
                scratch.worklist.push(child_type_id);
            }
            false
        });
        if found {
            return true;
        }
    }
    false
}

/// Checks reachability of `(forbidden_extent, target_carrier)` from `root` in a
/// single generation-stamped traversal, short-circuiting as soon as `forbidden_extent`
/// is encountered.
fn structural_type_contains_pair(
    module: &TerminalModule,
    root: semantic_vocabulary::StructuralTypeId,
    forbidden_extent: semantic_vocabulary::StructuralTypeId,
    target_carrier: semantic_vocabulary::StructuralTypeId,
    scratch: &mut StructuralTypeSearchScratch,
) -> (bool, bool) {
    let mut contains_carrier = root == target_carrier;
    if root == forbidden_extent {
        return (true, contains_carrier);
    }
    scratch.reset_for_search();
    scratch.mark_visited(root);
    scratch.worklist.push(root);

    while let Some(current_type_id) = scratch.worklist.pop() {
        let Some(declaration) = module.structural_type(current_type_id) else {
            continue;
        };
        let hit_forbidden = for_each_child_structural_type(&declaration.shape, |child_type_id| {
            if child_type_id == target_carrier {
                contains_carrier = true;
            }
            if child_type_id == forbidden_extent {
                return true;
            }
            if scratch.mark_visited(child_type_id) {
                scratch.worklist.push(child_type_id);
            }
            false
        });
        if hit_forbidden {
            return (true, contains_carrier);
        }
    }
    (false, contains_carrier)
}

fn is_access_view_carrier(
    module: &TerminalModule,
    carrier: semantic_vocabulary::StructuralTypeId,
) -> bool {
    module.structural_type(carrier).is_some_and(|record| {
        matches!(
            record.shape,
            StructuralTypeShape::Record {
                storage: terminal_psi::StructuralRecordStorage::AccessView(_),
                ..
            }
        )
    })
}

/// Admit an exact wrapper only for a sealed table domain. A target-laid
/// record is its own lifecycle schema; unlike an AccessView it can also
/// be constructed locally, so it never qualifies for the unsealed fallback.
/// 1. There is no local `EstablishAccessReference` in
///    the module, and every lifecycle plan producing `carrier` on `profile` is
///    a compiler-primitive `View` over `TerminalAccessOwner::Extent`.
/// 2. Every specialization of the issuer machine takes no parameter containing
///    `carrier` or its raw schema record (preventing laundering an unsealed
///    view), requires at least one readable `Extent` carrying `Granted` plus an
///    admitted `Extent` provenance domain, and requires an admitted `Extent`
///    domain on every `Extent`-bearing parameter it accepts.
/// 3. Walking the issuer's transitive machine call closure finds at least one
///    validated compiler-primitive `View` boundary call for `carrier` and no
///    indirect calls, raw `BorrowAt`, or operations/boundaries that construct
///    or introduce a fresh `Extent`.
fn admits_view_extent_wrapper_machine(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    machine_identity: terminal_psi::TerminalIdentityIndex,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    if index.has_local_access_view_establishment(module, carrier) {
        return false;
    }
    let view_schema = match module.structural_type(carrier).map(|record| &record.shape) {
        Some(StructuralTypeShape::Record {
            storage: terminal_psi::StructuralRecordStorage::TargetLayout(_),
            ..
        }) => None,
        Some(StructuralTypeShape::Record {
            storage: terminal_psi::StructuralRecordStorage::AccessView(_),
            ..
        }) => index
            .access_view_indices(module, carrier)
            .first()
            .map(|&(_, plan_index)| module.access.access_view_plans[plan_index].schema),
        _ => return false,
    };
    let mut extent_carrier_and_granted = None;
    let mut allowed_view_boundaries = Vec::new();
    for plan in &module.access.access_lifecycle_plans {
        if !plan
            .target
            .as_ref()
            .is_none_or(|target| target.target.as_ref() == profile.target_name())
            || !view_lifecycle_produces_carrier(module, plan, carrier, index)
        {
            continue;
        }
        if plan.operation != terminal_psi::TerminalAccessLifecycleOperation::View
            || !matches!(
                plan.execution,
                terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
            )
            || plan.storage.owner != terminal_psi::TerminalAccessOwner::Extent
        {
            return false;
        }
        let pair = (plan.storage.carrier, plan.storage.granted);
        if let Some(existing) = extent_carrier_and_granted {
            if existing != pair {
                return false;
            }
        } else {
            extent_carrier_and_granted = Some(pair);
        }
        allowed_view_boundaries.push(plan.boundary);
    }
    let Some((extent_carrier, granted)) = extent_carrier_and_granted else {
        return false;
    };
    if allowed_view_boundaries.len() > 8 && !allowed_view_boundaries.is_sorted() {
        allowed_view_boundaries.sort_unstable();
    }

    let matching_issuers = index
        .machine_indices_by_decl_id(module, declaration.identity())
        .iter()
        .filter_map(|&(_, machine_index)| {
            let machine = &module.machines[machine_index];
            machine
                .declaration
                .as_ref()
                .is_some_and(|contract| {
                    machine_matches_route(module, contract, declaration, machine_identity)
                })
                .then_some(machine_index)
        })
        .collect::<Vec<_>>();
    let mut saw_issuer = false;
    let mut type_search = StructuralTypeSearchScratch::default();
    for machine_index in matching_issuers {
        let issuer = &module.machines[machine_index];
        saw_issuer = true;
        // Prevent laundering an existing unsealed AccessView or schema record.
        for parameter in &issuer.structural_parameters {
            if structural_type_contains(
                module,
                parameter.structural_type,
                carrier,
                &mut type_search,
            ) {
                return false;
            }
            if let Some(schema) = view_schema
                && structural_type_contains(
                    module,
                    parameter.structural_type,
                    schema,
                    &mut type_search,
                )
            {
                return false;
            }
        }
        // Every Extent-bearing parameter must carry Granted + an admitted Extent domain,
        // and at least one direct readable Extent parameter must be present.
        let mut saw_admitted_extent = false;
        for parameter in &issuer.structural_parameters {
            if !structural_type_contains(
                module,
                parameter.structural_type,
                extent_carrier,
                &mut type_search,
            ) {
                continue;
            }
            if parameter.structural_type != extent_carrier
                || !matches!(
                    parameter.access,
                    terminal_psi::StructuralAccess::Owned
                        | terminal_psi::reading_borrow_pair_pattern!()
                )
            {
                return false;
            }
            if !parameter_has_backing_grant(module, parameter, extent_carrier, granted) {
                return false;
            }
            let has_admitted_extent = parameter
                .qualifications
                .iter()
                .copied()
                .chain(
                    parameter
                        .additional_input_qualifications
                        .iter()
                        .filter(|qualification| qualification.path.is_empty())
                        .map(|qualification| qualification.domain),
                )
                .any(|extent_domain| {
                    admits_extent_domain(
                        module,
                        retained,
                        profile,
                        extent_carrier,
                        extent_domain,
                        visited,
                        index,
                    )
                });
            if !has_admitted_extent {
                return false;
            }
            saw_admitted_extent = true;
        }
        if !saw_admitted_extent
            || !wrapper_closure_only_views_input_extent(
                module,
                issuer.id,
                carrier,
                extent_carrier,
                &allowed_view_boundaries,
            )
        {
            return false;
        }
    }
    saw_issuer
}

fn contains_allowed_boundary(
    allowed_view_boundaries: &[semantic_vocabulary::BoundaryMachineId],
    boundary: &semantic_vocabulary::BoundaryMachineId,
) -> bool {
    if allowed_view_boundaries.len() <= 8 {
        allowed_view_boundaries.contains(boundary)
    } else {
        allowed_view_boundaries.binary_search(boundary).is_ok()
    }
}

fn wrapper_closure_only_views_input_extent(
    module: &TerminalModule,
    root_machine: semantic_vocabulary::MachineId,
    carrier: semantic_vocabulary::StructuralTypeId,
    extent_carrier: semantic_vocabulary::StructuralTypeId,
    allowed_view_boundaries: &[semantic_vocabulary::BoundaryMachineId],
) -> bool {
    let mut stack = vec![root_machine];
    let mut visited = DenseMachineSet::new();
    let mut type_search = StructuralTypeSearchScratch::default();
    let mut invoked_view_boundary = false;

    while let Some(machine_id) = stack.pop() {
        if !visited.insert(machine_id) {
            continue;
        }
        let Some(machine_slot) = module
            .machines
            .iter()
            .position(|candidate| candidate.id == machine_id)
        else {
            return false;
        };
        let machine = &module.machines[machine_slot];
        let mut inspect_operation = |operation: &terminal_psi::Operation,
                                     stack: &mut Vec<semantic_vocabulary::MachineId>|
         -> bool {
            // Only invocation and structural-establishment operations affect reachability/construction.
            match &operation.kind {
                terminal_psi::OperationKind::CallMachine { .. }
                | terminal_psi::OperationKind::BorrowAt { .. } => {
                    return false;
                }
                terminal_psi::OperationKind::Call { callee, .. }
                | terminal_psi::OperationKind::CallUnit { callee, .. }
                | terminal_psi::OperationKind::CallStructuralScalar { callee, .. }
                | terminal_psi::OperationKind::CallStructural { callee, .. }
                | terminal_psi::OperationKind::CallStructuralWithScalarArguments {
                    callee, ..
                } => {
                    if !visited.contains(*callee) {
                        stack.push(*callee);
                    }
                }
                terminal_psi::OperationKind::BoundaryCall { boundary, .. } => {
                    let Some(decl) = module.boundary_machine(*boundary) else {
                        return false;
                    };
                    if let terminal_psi::BoundaryMachineResult::Structural(result) = &decl.result {
                        let (contains_extent, contains_carrier) = structural_type_contains_pair(
                            module,
                            result.structural_type,
                            extent_carrier,
                            carrier,
                            &mut type_search,
                        );
                        if contains_extent {
                            return false;
                        }
                        if contains_carrier {
                            if contains_allowed_boundary(allowed_view_boundaries, boundary) {
                                invoked_view_boundary = true;
                            } else {
                                return false;
                            }
                        }
                    } else if contains_allowed_boundary(allowed_view_boundaries, boundary) {
                        invoked_view_boundary = true;
                    }
                }
                // A target-laid record is constructible. A legitimate view
                // elsewhere in the wrapper cannot justify a separate table
                // built locally or reinterpreted from unrelated storage.
                terminal_psi::OperationKind::EstablishReference {
                    storage: Some(_), ..
                }
                | terminal_psi::OperationKind::EstablishAccessReference { .. } => {
                    if let Some(result) = operation.result.structural()
                        && structural_type_contains(
                            module,
                            result.structural_type,
                            carrier,
                            &mut type_search,
                        )
                    {
                        return false;
                    }
                }
                terminal_psi::OperationKind::EstablishRecord { .. }
                | terminal_psi::OperationKind::EstablishZeroedStructural {}
                | terminal_psi::OperationKind::EstablishStructuralLocal {}
                | terminal_psi::OperationKind::EstablishTrivialAffineLocal { .. }
                | terminal_psi::OperationKind::EstablishStructuralCase { .. }
                | terminal_psi::OperationKind::EstablishStructuralArray { .. } => {
                    if let Some(result) = operation.result.structural()
                        && (result.structural_type == carrier
                            || structural_type_contains(
                                module,
                                result.structural_type,
                                extent_carrier,
                                &mut type_search,
                            ))
                    {
                        return false;
                    }
                }
                terminal_psi::OperationKind::EstablishReference { storage: None, .. }
                | terminal_psi::OperationKind::ReleaseReference { .. }
                | terminal_psi::OperationKind::UpgradeMutability { .. }
                | terminal_psi::OperationKind::CpuSupports { .. }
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
                | terminal_psi::OperationKind::StorageAddress { .. }
                | terminal_psi::OperationKind::StorageAlignment { .. }
                | terminal_psi::OperationKind::FixedArrayLength { .. }
                | terminal_psi::OperationKind::GlobalDescriptorTable { .. }
                | terminal_psi::OperationKind::FxState { .. }
                | terminal_psi::OperationKind::EstablishScalarArray { .. }
                | terminal_psi::OperationKind::EstablishActivationClaim { .. }
                | terminal_psi::OperationKind::ReleaseActivationClaim { .. }
                | terminal_psi::OperationKind::SplitActivationClaim { .. }
                | terminal_psi::OperationKind::MergeActivationClaim { .. }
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
                | terminal_psi::OperationKind::SelectMachine { .. }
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
                | terminal_psi::OperationKind::ScalarSelect { .. }
                | terminal_psi::OperationKind::ScalarClassify { .. }
                | terminal_psi::OperationKind::ScalarDeclassify { .. }
                | terminal_psi::OperationKind::ReclassifyStorage { .. }
                | terminal_psi::OperationKind::AtomicFence { .. } => {}
            };
            true
        };
        if let Some((slab, span)) = module.machine_body(machine_slot) {
            for block_row in slab.blocks(span) {
                for op_row in slab.block_ops(block_row) {
                    let operation = op_row.decode_operation(slab);
                    if !inspect_operation(&operation, &mut stack) {
                        return false;
                    }
                }
                if let Some(callee) = slab.terminator(block_row).direct_callee(slab)
                    && slab.terminator(block_row).term_tag()
                        == Some(terminal_psi::machines::body_slab::TermTag::InvokeNoNormal)
                    && !visited.contains(callee)
                {
                    stack.push(callee);
                }
            }
        } else {
            for block in &machine.blocks {
                for operation in &block.operations {
                    if !inspect_operation(operation, &mut stack) {
                        return false;
                    }
                }
                if let terminal_psi::Terminator::InvokeNoNormal { callee, .. } = &block.terminator
                    && !visited.contains(*callee)
                {
                    stack.push(*callee);
                }
            }
        }
    }
    invoked_view_boundary
}

fn admits_native_binding_route(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    let matching_rows: Vec<usize> = index
        .native_row_indices_by_decl_id(module, retained, declaration.identity())
        .iter()
        .filter_map(|&(_, row_index)| {
            let row = &retained.rows[row_index];
            let issuer = module.boundary_machine(row.boundary)?;
            (boundary_matches_route(module, issuer, declaration, requirement_identity)
                && boundary_returns_or_qualifies_domain(issuer, domain))
            .then_some(row_index)
        })
        .collect();
    matching_rows.into_iter().any(|row_index| {
        let row = &retained.rows[row_index];
        let Some(issuer) = module.boundary_machine(row.boundary) else {
            return false;
        };
        if super::CheckedNativeBinding::admit_requirement(
            row,
            &retained.identities,
            module,
            profile,
        )
        .is_err()
        {
            return false;
        }
        match &row.binding {
            build_providers::plans::EvaluatedNativeBinding::Import(_)
            | build_providers::plans::EvaluatedNativeBinding::Syscall(_) => true,
            build_providers::plans::EvaluatedNativeBinding::FunctionField(evaluated) => {
                resolve_function_field(module, issuer, evaluated).is_ok()
                    && admits_selected_table_provenance(
                        module, issuer, evaluated, retained, profile, visited, index,
                    )
            }
        }
    })
}

fn boundary_returns_or_qualifies_domain(
    issuer: &BoundaryMachineDeclaration,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    let returns_domain = matches!(
        &issuer.result,
        terminal_psi::BoundaryMachineResult::Structural(output)
            if output.qualifications.contains(&domain)
                || output
                    .projected_qualifications
                    .iter()
                    .any(|qualification| qualification.domain == domain)
    );
    let ensures_domain = issuer.membership_ensures.iter().any(|membership| {
        matches!(
            membership,
            terminal_psi::RuntimeDomainMembership::Structural {
                domain: ensured,
                ..
            } if *ensured == domain
        )
    });
    returns_domain
        || ensures_domain
        || issuer
            .normal_qualifications
            .iter()
            .any(|qualification| qualification.domain == domain)
}

/// An `AccessView` record cannot be constructed by ordinary source literals.
/// Admit it as a function table only when every `TerminalAccessLifecyclePlan`
/// targeting this profile that produces it is a compiler-primitive `View` over
/// an admitted `Extent in Granted`, and no machine establishes a local
/// `AccessReference` to it.
fn admits_access_view_table(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    if !is_access_view_carrier(module, carrier)
        || index.has_local_access_view_establishment(module, carrier)
    {
        return false;
    }
    let mut saw_matching_plan = false;
    for plan in &module.access.access_lifecycle_plans {
        if !plan
            .target
            .as_ref()
            .is_none_or(|target| target.target.as_ref() == profile.target_name())
            || !view_lifecycle_produces_carrier(module, plan, carrier, index)
        {
            continue;
        }
        saw_matching_plan = true;
        let Some(issuer) = module.boundary_machine(plan.boundary) else {
            return false;
        };
        if !admits_view_extent_plan(module, retained, profile, issuer, plan, visited, index) {
            return false;
        }
    }
    saw_matching_plan
}

fn view_lifecycle_produces_carrier(
    module: &TerminalModule,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
    carrier: semantic_vocabulary::StructuralTypeId,
    index: &mut TableProvenanceIndex,
) -> bool {
    plan.schema == carrier
        || index
            .access_view_indices(module, carrier)
            .iter()
            .any(|&(_, view_index)| {
                terminal_semantics::access_view_matches_lifecycle(
                    &module.access.access_view_plans[view_index],
                    plan,
                )
            })
}

/// Admit a `BoundaryRequirement` route when it names a compiler-primitive
/// `|access|::view_extent` (`view_from_profile` / `view_mut_from_profile`)
/// lifecycle over an `Extent in Granted` with admitted provenance.
fn admits_view_extent_route(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    carrier: semantic_vocabulary::StructuralTypeId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    if index.route_authorizes_any_checked_body(module, declaration, requirement_identity) {
        return false;
    }
    let Some(issuer) = index
        .boundary_indices_by_identity(module, requirement_identity)
        .iter()
        .map(|&(_, boundary_index)| &module.interfaces.boundary_machines[boundary_index])
        .find(|boundary| {
            boundary
                .declaration
                .as_ref()
                .is_some_and(|contract| contract.source.state == *declaration)
        })
    else {
        return false;
    };
    module.access.access_lifecycle_plans.iter().any(|plan| {
        plan.boundary == issuer.id
            && plan
                .target
                .as_ref()
                .is_none_or(|target| target.target.as_ref() == profile.target_name())
            && view_lifecycle_produces_carrier(module, plan, carrier, index)
            && admits_view_extent_plan(module, retained, profile, issuer, plan, visited, index)
    })
}

fn admits_view_extent_plan(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    issuer: &BoundaryMachineDeclaration,
    plan: &terminal_psi::TerminalAccessLifecyclePlan,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    if plan.operation != terminal_psi::TerminalAccessLifecycleOperation::View
        || !matches!(
            plan.execution,
            terminal_psi::TerminalAccessLifecycleExecution::CompilerPrimitive { .. }
        )
        || plan.storage.owner != terminal_psi::TerminalAccessOwner::Extent
    {
        return false;
    }
    let Some(storage) = issuer.structural_parameters.first() else {
        return false;
    };
    if storage.structural_type != plan.storage.carrier
        || !matches!(storage.access, terminal_psi::reading_borrow_pair_pattern!())
    {
        return false;
    }
    if !parameter_has_backing_grant(module, storage, plan.storage.carrier, plan.storage.granted) {
        return false;
    }
    storage
        .qualifications
        .iter()
        .copied()
        .chain(
            storage
                .additional_input_qualifications
                .iter()
                .filter(|qualification| qualification.path.is_empty())
                .map(|qualification| qualification.domain),
        )
        .any(|extent_domain| {
            admits_extent_domain(
                module,
                retained,
                profile,
                plan.storage.carrier,
                extent_domain,
                visited,
                index,
            )
        })
}

/// Verify that an `Extent` domain (either `Extent::Granted` itself or a
/// narrower sealing domain required alongside `Granted`) can only be issued by
/// an admitted external binding, entry supplier, or firmware table supplier.
fn admits_extent_domain(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    extent_carrier: semantic_vocabulary::StructuralTypeId,
    id: semantic_vocabulary::StructuralDomainId,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    if visited.contains(&id) {
        return false;
    }
    let Some(domain) = module.structural_domain(id) else {
        return false;
    };
    if domain.carrier != extent_carrier {
        return false;
    }
    visited.push(id);
    let admitted = check_domain_routes(
        domain,
        index,
        |index| admits_external_entry_table_supplier(module, retained, profile, id, index),
        |index, route| admits_extent_issuer(module, retained, profile, id, route, visited, index),
    );
    visited.pop();
    admitted
}

fn admits_extent_issuer(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    route: &terminal_psi::StructuralEstablishmentRoute,
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    match route {
        terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
            declaration,
            requirement_identity,
        } => {
            if admits_native_binding_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
                visited,
                index,
            ) || admits_handoff_entry_route(
                module,
                retained,
                profile,
                domain,
                declaration,
                *requirement_identity,
                index,
            ) {
                return true;
            }
            // A boundary requirement that projects an extent from an already
            // admitted firmware table (such as a table-owned pointer field).
            let matching_boundaries = index
                .boundary_indices_by_decl_id(module, declaration.identity())
                .iter()
                .filter_map(|&(_, boundary_index)| {
                    let issuer = &module.interfaces.boundary_machines[boundary_index];
                    (boundary_matches_route(module, issuer, declaration, *requirement_identity)
                        && boundary_returns_or_qualifies_domain(issuer, domain))
                    .then_some(boundary_index)
                })
                .collect::<Vec<_>>();
            matching_boundaries.into_iter().any(|boundary_index| {
                let issuer = &module.interfaces.boundary_machines[boundary_index];
                parameters_require_admitted_table(
                    module,
                    retained,
                    profile,
                    &issuer.structural_parameters,
                    visited,
                    index,
                )
            })
        }
        terminal_psi::StructuralEstablishmentRoute::ExactMachine {
            declaration,
            machine_identity,
        } => {
            let matching_machines = index
                .machine_indices_by_decl_id(module, declaration.identity())
                .iter()
                .filter_map(|&(_, machine_index)| {
                    let issuer = &module.machines[machine_index];
                    issuer
                        .declaration
                        .as_ref()
                        .is_some_and(|contract| {
                            machine_matches_route(module, contract, declaration, *machine_identity)
                        })
                        .then_some(machine_index)
                })
                .collect::<Vec<_>>();
            matching_machines.into_iter().any(|machine_index| {
                let issuer = &module.machines[machine_index];
                parameters_require_admitted_table(
                    module,
                    retained,
                    profile,
                    &issuer.structural_parameters,
                    visited,
                    index,
                )
            })
        }
        terminal_psi::StructuralEstablishmentRoute::CheckedRequirement { .. } => false,
    }
}

fn parameters_require_admitted_table(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    parameters: &[terminal_psi::StructuralParameterDeclaration],
    visited: &mut Vec<semantic_vocabulary::StructuralDomainId>,
    index: &mut TableProvenanceIndex,
) -> bool {
    parameters.iter().any(|parameter| {
        let readable = matches!(
            parameter.access,
            terminal_psi::StructuralAccess::Owned | terminal_psi::reading_borrow_pair_pattern!()
        );
        if !readable {
            return false;
        }
        let required = parameter
            .additional_input_qualifications
            .iter()
            .filter(|qualification| qualification.path.is_empty())
            .map(|qualification| qualification.domain);
        parameter
            .qualifications
            .iter()
            .copied()
            .chain(required)
            .any(|parent_domain| {
                admits_table_domain(
                    module,
                    retained,
                    profile,
                    parameter.structural_type,
                    parent_domain,
                    visited,
                    index,
                )
            })
    })
}

/// A bodyless handoff or physical-entry boundary requirement (such as
/// `ProgramStorageEntry::enter`) may appear in `Issuance::Only` only when no
/// checked Omega machine implements it and an admitted entry/export contract
/// for this target actually supplies the domain on arrival.
fn admits_handoff_entry_route(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    declaration: &terminal_psi::NominalDeclarationIdentity,
    requirement_identity: terminal_psi::TerminalIdentityIndex,
    index: &mut TableProvenanceIndex,
) -> bool {
    if index.route_authorizes_any_checked_body(module, declaration, requirement_identity) {
        return false;
    }
    let handoff_boundary_supplies_domain = index
        .boundary_indices_by_identity(module, requirement_identity)
        .iter()
        .any(|&(_, boundary_index)| {
            let boundary = &module.interfaces.boundary_machines[boundary_index];
            boundary
                .declaration
                .as_ref()
                .is_some_and(|contract| contract.source.state == *declaration)
                && boundary
                    .structural_parameters
                    .iter()
                    .any(|parameter| parameter_supplies_domain(parameter, domain))
        });
    handoff_boundary_supplies_domain
        && admits_external_entry_table_supplier(module, retained, profile, domain, index)
}

fn parameter_supplies_domain(
    parameter: &terminal_psi::StructuralParameterDeclaration,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    let readable = matches!(
        parameter.access,
        terminal_psi::StructuralAccess::Owned | terminal_psi::reading_borrow_pair_pattern!()
    );
    readable
        && (parameter.qualifications.contains(&domain)
            || parameter
                .projected_qualifications
                .iter()
                .any(|qualification| qualification.domain == domain)
            || parameter
                .additional_input_qualifications
                .iter()
                .any(|qualification| qualification.domain == domain))
}

fn machine_supplies_domain(
    machine: &terminal_psi::TerminalMachine,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    machine.declaration.is_some()
        && machine
            .structural_parameters
            .iter()
            .any(|parameter| parameter_supplies_domain(parameter, domain))
}

fn boundary_supplies_domain(
    boundary: &BoundaryMachineDeclaration,
    domain: semantic_vocabulary::StructuralDomainId,
) -> bool {
    boundary
        .structural_parameters
        .iter()
        .any(|parameter| parameter_supplies_domain(parameter, domain))
}

/// Verify that an admitted physical entry, handoff adapter, component provider
/// export, or foreign shared-library export receives `domain` on an inbound
/// readable parameter for `profile`.
fn admits_external_entry_table_supplier(
    module: &TerminalModule,
    retained: &super::RetainedNativeBindings,
    profile: target::TargetProfile,
    domain: semantic_vocabulary::StructuralDomainId,
    index: &mut TableProvenanceIndex,
) -> bool {
    let entry_contract = module.program_entry_contract(profile.target_name()).ok();
    // 1. Target physical entry contract recorded directly in `TerminalModule`
    // (survives saved Psi with no extra metadata).
    if let Some(contract) = entry_contract
        && module
            .machine(contract.entry)
            .is_some_and(|machine| machine_supplies_domain(machine, domain))
    {
        return true;
    }
    // 2. Independently compiled component provider exports recorded directly in
    // `TerminalModule` (survives saved Psi). Check member domain supply before
    // running full export member validation.
    let supplied_by_provider_export = module.interfaces.provider_exports.iter().any(|export| {
        export.members.iter().any(|member| {
            module
                .boundary_machine(member.boundary)
                .is_some_and(|boundary| boundary_supplies_domain(boundary, domain))
                && module
                    .machine(member.machine)
                    .is_some_and(|machine| machine_supplies_domain(machine, domain))
        }) && export.check_members(module).is_ok()
    });
    if supplied_by_provider_export {
        return true;
    }
    // 3. Admitted physical entry adapters (for example `UefiPhysicalEntry`) and
    // Build-exported foreign shared-library entries (`Build::export_native`),
    // committed into `RetainedNativeBindings` during proposal projection.
    retained
        .entry_table_suppliers
        .iter()
        .any(|supplier| match *supplier {
            super::EntryTableSupplier::PhysicalEntry { machine, boundary } => {
                let Some(entry_machine) = module.machine(machine) else {
                    return false;
                };
                if !machine_supplies_domain(entry_machine, domain) {
                    return false;
                }
                match boundary {
                    Some(boundary_id) => {
                        entry_contract.is_some()
                            && module
                                .boundary_machine(boundary_id)
                                .is_some_and(|decl| boundary_supplies_domain(decl, domain))
                            && index.has_provider_candidate_pair(module, boundary_id, machine)
                    }
                    None => entry_contract.is_some_and(|contract| contract.entry == machine),
                }
            }
            super::EntryTableSupplier::ForeignExport { machine } => module
                .machine(machine)
                .is_some_and(|entry_machine| machine_supplies_domain(entry_machine, domain)),
        })
}

/// The calling plan owns whether the declared table formal is passed to the native callee.
pub struct FunctionFieldDispatch {
    pub byte_offset: u32, // Byte offset of the function-pointer field inside the borrowed table record.
    pub table_operand: u32, // Calling-plan operand index supplying the table pointer.
    pub dispatch_only: bool, // True when the table pointer is consumed only to load the callee address and omitted from the native argument list.
}

pub fn function_field_dispatch(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
    evaluated: &EvaluatedFunctionField,
    application: &calling_conventions::BoundaryCallingApplication,
) -> Result<FunctionFieldDispatch, String> {
    let FunctionFieldLocation {
        formal,
        byte_offset,
        ..
    } = resolve_function_field(module, boundary, evaluated)?;
    if application
        .dispatch_only_formal
        .is_some_and(|selected| selected != formal)
    {
        return Err("calling plan omits a different table formal".into());
    }
    Ok(FunctionFieldDispatch {
        byte_offset,
        table_operand: application.call_projection()?.operand_for_formal(formal)?,
        dispatch_only: application.dispatch_only_formal == Some(formal),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, TerminalIdentityTableBuilder,
    };

    #[test]
    fn structural_type_contains_handles_deep_diamond_dag_and_cycles_in_linear_time() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let mut module = TerminalModule::declarations();
        let make_decl =
            |id: u64, name: terminal_psi::TerminalIdentityIndex, shape: StructuralTypeShape| {
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: StructuralTypeId::new(id).unwrap(),
                    identity: name,
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape,
                    scalar_restriction: None,
                    requires: Vec::new(),
                }
            };
        let make_field =
            |field_id: u64, name: terminal_psi::TerminalIdentityIndex, child: StructuralTypeId| {
                StructuralFieldDeclaration {
                    declaration_identity: Default::default(),
                    inline_carrier: None,
                    id: StructuralFieldId::new(field_id).unwrap(),
                    identity: name,
                    relevance: BindingRelevance::Relevant,
                    field_type: StructuralFieldType::Structural(child),
                    storage: None,
                }
            };

        // 40-layer diamond DAG (each layer points twice to the next layer -> 2^40 paths).
        let layers: u64 = 40;
        let left_name = identities.intern("left");
        let right_name = identities.intern("right");
        let mut declarations = Vec::new();
        for layer in 1..=layers {
            let next_id = StructuralTypeId::new(layer + 1).unwrap();
            let type_name = identities.intern(&format!("layer_{layer}"));
            declarations.push(make_decl(
                layer,
                type_name,
                StructuralTypeShape::Record {
                    fields: vec![
                        make_field(1, left_name, next_id),
                        make_field(2, right_name, next_id),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ));
        }
        // Terminal leaf at layer + 1, plus an unrelated cyclic pair (100 <-> 101) and a sparse ID.
        let leaf_id = StructuralTypeId::new(layers + 1).unwrap();
        let leaf_name = identities.intern("leaf");
        declarations.push(make_decl(
            layers + 1,
            leaf_name,
            StructuralTypeShape::Opaque,
        ));
        let cycle_a = StructuralTypeId::new(100).unwrap();
        let cycle_b = StructuralTypeId::new(101).unwrap();
        let cycle_a_name = identities.intern("cycle_a");
        let cycle_b_name = identities.intern("cycle_b");
        declarations.push(make_decl(
            100,
            cycle_a_name,
            StructuralTypeShape::Reference {
                referent: cycle_b,
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
        ));
        declarations.push(make_decl(
            101,
            cycle_b_name,
            StructuralTypeShape::Reference {
                referent: cycle_a,
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
        ));
        let sparse_id = StructuralTypeId::new(70_000).unwrap();
        let sparse_name = identities.intern("sparse");
        declarations.push(make_decl(
            70_000,
            sparse_name,
            StructuralTypeShape::Reference {
                referent: leaf_id,
                access: terminal_psi::StructuralAccess::SharedBorrow,
            },
        ));

        module.identities = identities.build();
        module.types.structural_types = declarations;

        let root_id = StructuralTypeId::new(1).unwrap();
        let mut scratch = StructuralTypeSearchScratch::default();
        assert!(structural_type_contains(
            &module,
            root_id,
            leaf_id,
            &mut scratch
        ));
        assert!(!structural_type_contains(
            &module,
            root_id,
            cycle_a,
            &mut scratch
        ));
        assert!(structural_type_contains(
            &module,
            cycle_a,
            cycle_b,
            &mut scratch
        ));
        assert!(!structural_type_contains(
            &module,
            cycle_a,
            leaf_id,
            &mut scratch
        ));
        assert!(structural_type_contains(
            &module,
            sparse_id,
            leaf_id,
            &mut scratch
        ));

        // Single-pass pair search must match separate queries across DAG, cycles, and sparse IDs.
        let mid_id = StructuralTypeId::new(20).unwrap();
        assert_eq!(
            structural_type_contains_pair(&module, root_id, cycle_a, leaf_id, &mut scratch),
            (false, true)
        );
        assert_eq!(
            structural_type_contains_pair(&module, root_id, cycle_a, cycle_b, &mut scratch),
            (false, false)
        );
        assert!(structural_type_contains_pair(&module, root_id, leaf_id, mid_id, &mut scratch).0);
        assert!(structural_type_contains_pair(&module, root_id, mid_id, leaf_id, &mut scratch).0);
        assert_eq!(
            structural_type_contains_pair(&module, root_id, root_id, leaf_id, &mut scratch),
            (true, false)
        );
        assert_eq!(
            structural_type_contains_pair(&module, cycle_a, leaf_id, cycle_b, &mut scratch),
            (false, true)
        );
        assert_eq!(
            structural_type_contains_pair(&module, sparse_id, cycle_a, leaf_id, &mut scratch),
            (false, true)
        );
    }
}
