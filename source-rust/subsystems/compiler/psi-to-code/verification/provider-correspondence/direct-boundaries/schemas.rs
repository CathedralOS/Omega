// Projects canonical `ServiceSchema` contracts for hosted and numeric compiler
// primitives directly from the accepted `TerminalModule` without requiring an
// unrelated selected provider.

use build_providers::plans::{ServiceMethod, ServiceSchema, ServiceSurface};
use language_core::sealed_intrinsics::HostedOperation;
use semantic_vocabulary::BoundaryMachineId;
use service_surface::ServiceReceiverApplication;
use terminal_psi::{CheckedBoundaryExecution, TerminalModule};

/// Project the complete supported hosted requirement, preserving declared type
/// identities even when its physical result occupies no storage. The caller
/// supplies an already admitted declaration; this is not source authentication
/// or an authority grant. This native schema uses the canonical module's service
/// application and package-qualified type coordinates, rather than source
/// display paths and ordinary type coordinates.
pub fn hosted_requirement_schema(
    module: &TerminalModule,
    operation: HostedOperation,
    requirement: BoundaryMachineId,
) -> Result<ServiceSchema, String> {
    let boundary = module
        .boundary_machine(requirement)
        .ok_or("hosted schema has no canonical requirement")?;
    let declaration = boundary
        .declaration
        .as_ref()
        .ok_or("hosted schema has no complete declared callable")?;
    let method_name = match operation {
        HostedOperation::ProcessExit => "exit_process",
        HostedOperation::ConsoleWriteByte | HostedOperation::ConsoleReadByte => {
            return Err("hosted operation has no complete canonical schema projection".into());
        }
    };
    // The supported canonical contract has no receiver arguments, structural
    // claim, or progress-profile parameter. Do not invent empty rows for an
    // interface whose declaration actually carries one of those obligations.
    if !boundary.structural_parameters.is_empty()
        || !boundary.result_reference_regions.is_empty()
        || boundary
            .result_lifetimes
            .as_ref()
            .is_some_and(|groups| !groups.is_empty())
        || !boundary.requires.is_empty()
        || !boundary.normal_qualifications.is_empty()
        || !boundary.scalar_domain_requirements.is_empty()
        || !boundary.membership_requires.is_empty()
        || !boundary.membership_ensures.is_empty()
        || !boundary.scalar_requires.is_empty()
        || !boundary.scalar_ensures.is_empty()
        || !boundary.crash_routes.is_empty()
        || !boundary.reference_outputs.is_empty()
        || !boundary.program_local_root_introductions.is_empty()
        || !boundary.content_guarantees.is_empty()
        || !boundary.unconditional_termination
        || !declaration.method_arguments.is_empty()
        || declaration.source.specialization.is_some()
        || declaration.source.parameter_types.len() != boundary.parameter_order.len()
    {
        return Err("hosted schema needs its complete canonical contract projection".into());
    }
    let owner_service = boundary
        .owning_service
        .ok_or("hosted schema lost its declaring service")?;
    let owner_declaration = find_service_declaration(
        &module.interfaces.services,
        owner_service,
        module.interfaces.services.len() > 8
            && module
                .interfaces
                .services
                .is_sorted_by_key(|service| service.id),
    )
    .ok_or("hosted schema lost its declaring service")?;
    if !owner_declaration.parents.is_empty() {
        return Err("hosted schema needs its complete inherited service projection".into());
    }
    requirement_schema(
        module,
        boundary,
        text(module, owner_declaration.identity)?,
        text(module, owner_declaration.identity)?,
        method_name,
    )
}

fn find_service_declaration(
    services: &[terminal_psi::ServiceDeclaration],
    id: semantic_vocabulary::ServiceId,
    services_sorted: bool,
) -> Option<&terminal_psi::ServiceDeclaration> {
    if services_sorted {
        let start = services.partition_point(|service| service.id < id);
        services.get(start).filter(|service| service.id == id)
    } else {
        services.iter().find(|service| service.id == id)
    }
}

fn text(
    module: &TerminalModule,
    identity: terminal_psi::TerminalIdentityIndex,
) -> Result<&str, String> {
    module
        .identities
        .text(identity)
        .filter(|text| !text.is_empty())
        .ok_or_else(|| "primitive schema lost a declared identity".to_owned())
}

/// Hosted and numeric primitives use this function to build their callable schemas.
fn requirement_schema(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
    schema_name: &str,
    owner: &str,
    method_name: &str,
) -> Result<ServiceSchema, String> {
    let declaration = boundary
        .declaration
        .as_ref()
        .ok_or("primitive schema has no checked declaration")?;
    let text = |identity| text(module, identity);
    let services_sorted = module.interfaces.services.len() > 8
        && module
            .interfaces
            .services
            .is_sorted_by_key(|service| service.id);
    let service_name = |id| {
        let service = find_service_declaration(&module.interfaces.services, id, services_sorted)
            .ok_or_else(|| "primitive schema lost a declared service".to_owned())?;
        text(service.identity)
    };
    let mut surface = ServiceSurface::default();
    surface.trait_name = surface.identities.intern(schema_name);
    let parameter_type_identities = declaration
        .source
        .parameter_types
        .iter()
        .map(|identity| text(*identity).map(|text| surface.identities.intern(text)))
        .collect::<Result<Vec<_>, _>>()?;
    let result_type_identity = surface
        .identities
        .intern(text(declaration.source.result_type)?);
    let requirement_identity = surface.identities.intern(text(boundary.identity)?);
    if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Trait {
        surface
            .receiver_applications
            .push(ServiceReceiverApplication {
                application: surface.trait_name,
                trait_name: surface.trait_name,
                trait_package_identity: None,
                argument_identities: Vec::new(),
                lifetime_argument_identities: Vec::new(),
                requirement_identities: vec![requirement_identity],
            });
    }
    let services = |row: &[semantic_vocabulary::ServiceId]| {
        let mut names = row
            .iter()
            .map(|id| service_name(*id).map(str::to_owned))
            .collect::<Result<Vec<_>, _>>()?;
        if names.len() > 1 {
            if !names.is_sorted() {
                names.sort_unstable();
            }
            names.dedup();
        }
        Ok::<_, String>(names)
    };
    let envelope = module
        .execution
        .callables
        .boundary_envelope(boundary.id)
        .ok_or("primitive schema lost its checked invocation contract")?;
    let mut synchronous_invocations = envelope
        .invocations
        .iter()
        .map(|entry| entry.try_map_service(|id| service_name(*id).map(str::to_owned)))
        .collect::<Result<Vec<_>, String>>()?;
    if synchronous_invocations.len() > 1 {
        if !synchronous_invocations.is_sorted() {
            synchronous_invocations.sort_unstable();
        }
        synchronous_invocations.dedup();
    }
    let declared_type_signature = service_surface::declared_type_signature(
        parameter_type_identities
            .iter()
            .map(|&identity| surface.identities.text(identity)),
        surface.identities.text(result_type_identity),
    )
    .map_err(|reason| format!("primitive declared type signature: {reason:?}"))?;
    surface.methods.push(ServiceMethod {
        completion: boundary.completion,
        name: method_name.into(),
        requirement_owner: owner.into(),
        requirement_identity,
        parameter_count: boundary.parameter_order.len(),
        declared_type_signature,
        parameter_type_identities,
        has_result: !boundary.result.is_unit(),
        result_type_identity,
        service_reach: services(&boundary.published_service_ceiling)?,
        synchronous_invocations,
        may_suspend: declaration.source.published_may_suspend,
        may_block: declaration.source.published_may_block,
        terminates_guarantee: boundary.unconditional_termination,
        ..Default::default()
    });
    Ok(ServiceSchema::from_declaration(std::sync::Arc::new(
        surface,
    )))
}

const SEEN_SLOT_EMPTY: u32 = u32::MAX;

struct SeenBoundaryIds {
    entries: Vec<BoundaryMachineId>, // Distinct boundary IDs in insertion order.
    slots: Option<Box<[u32]>>, // Open-addressed table promoted once `entries.len() > INLINE_LIMIT`; `SEEN_SLOT_EMPTY` marks vacant slots.
}

impl SeenBoundaryIds {
    const INLINE_LIMIT: usize = 16;

    fn new() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }

    fn mix(id: BoundaryMachineId) -> usize {
        let mut x = id.get();
        x ^= x >> 33;
        x = x.wrapping_mul(0xff51_afd7_ed55_8ccd);
        x ^= x >> 33;
        x as usize
    }

    fn contains(&self, id: BoundaryMachineId) -> bool {
        let Some(slots) = &self.slots else {
            return self.entries.contains(&id);
        };
        let mask = slots.len() - 1;
        let mut pos = Self::mix(id) & mask;
        loop {
            let slot = slots[pos];
            if slot == SEEN_SLOT_EMPTY {
                return false;
            }
            if self.entries[slot as usize] == id {
                return true;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn insert(&mut self, id: BoundaryMachineId) {
        if self.slots.is_none() {
            self.entries.push(id);
            if self.entries.len() > Self::INLINE_LIMIT {
                self.rebuild_slots((Self::INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return;
        }
        // Integer 70% load-factor threshold without floating-point or division.
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots = self.slots.as_mut().expect("promoted slots exist");
        let mask = slots.len() - 1;
        let mut pos = Self::mix(id) & mask;
        loop {
            let slot = slots[pos];
            if slot == SEEN_SLOT_EMPTY {
                let compact =
                    u32::try_from(self.entries.len()).expect("boundary count fits in u32");
                self.entries.push(id);
                slots[pos] = compact;
                return;
            }
            if self.entries[slot as usize] == id {
                return;
            }
            pos = (pos + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![SEEN_SLOT_EMPTY; capacity].into_boxed_slice();
        let mask = capacity - 1;
        for (entry_index, &id) in self.entries.iter().enumerate() {
            let compact = u32::try_from(entry_index).expect("boundary count fits in u32");
            let mut pos = Self::mix(id) & mask;
            while slots[pos] != SEEN_SLOT_EMPTY {
                pos = (pos + 1) & mask;
            }
            slots[pos] = compact;
        }
        self.slots = Some(slots);
    }
}

pub fn compiler_primitive_schemas(module: &TerminalModule) -> Result<Vec<ServiceSchema>, String> {
    let mut projected = Vec::new();
    let mut requirements = SeenBoundaryIds::new();
    for boundary in &module.interfaces.boundary_machines {
        let Some(declaration) = &boundary.declaration else {
            continue;
        };
        enum DirectPrimitiveKind {
            Hosted {
                operation: HostedOperation,
                requirement: semantic_vocabulary::BoundaryMachineId,
            },
            Numeric {
                requirement: semantic_vocabulary::BoundaryMachineId,
            },
        }
        let kind = match declaration.execution {
            CheckedBoundaryExecution::HostedPrimitive {
                operation,
                requirement,
            } => DirectPrimitiveKind::Hosted {
                operation,
                requirement,
            },
            CheckedBoundaryExecution::NumericPrimitive => DirectPrimitiveKind::Numeric {
                requirement: boundary.id,
            },
            CheckedBoundaryExecution::Provider
            | CheckedBoundaryExecution::LayoutTargetFacts
            | CheckedBoundaryExecution::OwnedActivation(_)
            | CheckedBoundaryExecution::AccessInitialize
            | CheckedBoundaryExecution::AccessMoveOut
            | CheckedBoundaryExecution::AccessRelocate
            | CheckedBoundaryExecution::AccessView
            | CheckedBoundaryExecution::EmptyRunRelease
            | CheckedBoundaryExecution::RunPartition(_)
            | CheckedBoundaryExecution::RunSlice(_)
            | CheckedBoundaryExecution::ByteRun(_)
            | CheckedBoundaryExecution::ZeroedRun { .. }
            | CheckedBoundaryExecution::CoreResident(_)
            | CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
            | CheckedBoundaryExecution::CoreEach(_)
            | CheckedBoundaryExecution::StaticInterruptInstall
            | CheckedBoundaryExecution::StaticInterruptContext
            | CheckedBoundaryExecution::StaticInterruptBeginCompletion
            | CheckedBoundaryExecution::StaticInterruptFinishCompletion
            | CheckedBoundaryExecution::StaticInterruptArrivalFrame
            | CheckedBoundaryExecution::AlphaConsoleReadByte
            | CheckedBoundaryExecution::AlphaConsoleWriteByte => continue,
        };
        let requirement = match kind {
            DirectPrimitiveKind::Hosted { requirement, .. }
            | DirectPrimitiveKind::Numeric { requirement } => requirement,
        };
        if requirements.contains(requirement) {
            continue;
        }
        projected.push(match kind {
            DirectPrimitiveKind::Hosted {
                operation,
                requirement,
            } => hosted_requirement_schema(module, operation, requirement)?,
            DirectPrimitiveKind::Numeric { .. } => numeric_requirement_schema(module, boundary)?,
        });
        requirements.insert(requirement);
    }
    Ok(projected)
}

pub(crate) fn numeric_requirement_schema(
    module: &TerminalModule,
    boundary: &terminal_psi::BoundaryMachineDeclaration,
) -> Result<ServiceSchema, String> {
    terminal_semantics::numeric_primitives::validate_boundary(module, boundary)
        .map_err(str::to_owned)?;
    let meaning = boundary
        .numeric_intrinsic
        .ok_or("numeric primitive has no complete top-level requirement")?;
    let declaration = terminal_semantics::numeric_primitives::declaration_path(meaning)?;
    let (owner, method) = if boundary.kind == semantic_vocabulary::BoundaryRequirementKind::Operator
    {
        (text(module, boundary.identity)?, "realize")
    } else {
        let operation = language_core::float_operations::canonical_exact_entry(&declaration)
            .ok_or("numeric primitive has no declaration owner")?;
        (operation.owner_name, operation.member)
    };
    requirement_schema(
        module,
        boundary,
        text(module, boundary.identity)?,
        owner,
        method,
    )
}

#[cfg(test)]
mod seen_boundary_tests {
    use super::SeenBoundaryIds;
    use semantic_vocabulary::BoundaryMachineId;

    #[test]
    fn seen_boundary_ids_promotes_past_inline_limit_and_dedups() {
        let mut seen = SeenBoundaryIds::new();
        for raw in (1u64..=48).rev() {
            let id = BoundaryMachineId::new(raw).unwrap();
            assert!(!seen.contains(id));
            seen.insert(id);
            assert!(seen.contains(id));
        }
        assert!(seen.slots.is_some());
        assert_eq!(seen.entries.len(), 48);
        assert!(!seen.contains(BoundaryMachineId::new(99).unwrap()));
        seen.insert(BoundaryMachineId::new(1).unwrap());
        assert_eq!(seen.entries.len(), 48);
    }
}
