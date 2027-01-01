// Frontend-free native boundary service attachment onto `Elaboration`.

use super::provider_contracts::{append_default_calling_abi, ensure_boundary_scalar_storage};
use super::*;
use service_surface::{ServiceMethod, ServiceSurface};
use std::sync::Arc;

fn declaration_package(
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    declaration: terminal_psi::TerminalIdentityIndex,
) -> Option<semantic_vocabulary::PackageKeyIdentity> {
    use application_identity::type_identity::{
        TypeIdentityPackageOwnerVisitor, TypeIdentityVisitError, visit_type_identity_package_owners,
    };
    struct SingleOwner {
        package: Option<semantic_vocabulary::PackageKeyIdentity>,
        depth: usize,
        remaining: usize,
    }
    impl TypeIdentityPackageOwnerVisitor for SingleOwner {
        fn enter(&mut self) -> Result<(), TypeIdentityVisitError> {
            if self.depth == 128 {
                return Err(TypeIdentityVisitError::ResourceLimitExceeded);
            }
            self.depth += 1;
            Ok(())
        }
        fn leave(&mut self) {
            self.depth -= 1;
        }
        fn reserve(&mut self, bytes: usize) -> Result<(), TypeIdentityVisitError> {
            self.remaining = self
                .remaining
                .checked_sub(bytes)
                .ok_or(TypeIdentityVisitError::ResourceLimitExceeded)?;
            Ok(())
        }
        fn package_owner(&mut self, digest: [u8; 32]) -> Result<(), TypeIdentityVisitError> {
            let package = semantic_vocabulary::PackageKeyIdentity::from_digest(digest)
                .ok_or(TypeIdentityVisitError::MalformedIdentity)?;
            if self.package.replace(package).is_some() {
                return Err(TypeIdentityVisitError::MalformedIdentity);
            }
            Ok(())
        }
        fn embedded_name(&mut self, _: &str) -> Result<(), TypeIdentityVisitError> {
            Err(TypeIdentityVisitError::MalformedIdentity)
        }
    }
    let text = identities.text(declaration)?;
    let mut visitor = SingleOwner {
        package: None,
        depth: 0,
        remaining: text.len(),
    };
    visit_type_identity_package_owners(text, &mut visitor).ok()?;
    visitor.package
}

// Only packages selected by native inputs can be queried. Assign their
// full digests compact slots, then count schemas per (application, package).
fn schema_package_slot(
    identities: &terminal_psi::TerminalIdentityTableBuilder,
    declaration: terminal_psi::TerminalIdentityIndex,
    packages: &[[u8; 32]],
) -> Option<u64> {
    if packages.is_empty() {
        return None;
    }
    let package = declaration_package(identities, declaration)?;
    packages
        .binary_search(&package.digest())
        .ok()
        .map(|slot| slot as u64)
}

fn count_schema_package(
    counts: &mut arena::FlatFnvMap<(u32, u64), usize>,
    application: terminal_psi::TerminalIdentityIndex,
    slot: Option<u64>,
) {
    if let Some(slot) = slot {
        let key = (application.0, slot);
        counts.insert(key, counts.get(key).copied().unwrap_or(0) + 1);
    }
}

// Qualification can move rows to a new application during attachment. Keep
// publication order in the tables and move only their scratch positions.
type ApplicationRows = arena::FlatFnvMap<u32, Vec<usize>>;

fn add_position<Key: arena::FnvKey>(
    rows: &mut arena::FlatFnvMap<Key, Vec<usize>>,
    key: Key,
    position: usize,
) {
    if let Some(positions) = rows.get_mut(key) {
        positions.push(position);
    } else {
        rows.insert(key, vec![position]);
    }
}

fn application_rows(
    applications: impl Iterator<Item = terminal_psi::TerminalIdentityIndex>,
) -> ApplicationRows {
    let mut rows = ApplicationRows::new();
    for (position, application) in applications.enumerate() {
        add_position(&mut rows, application.0, position);
    }
    rows
}

fn move_applications(
    rows: &mut ApplicationRows,
    previous: u32,
    qualified: u32,
    mut rename: impl FnMut(usize) -> bool,
) {
    let Some(positions) = rows.get_mut(previous) else {
        return;
    };
    for position in std::mem::take(positions) {
        let key = if rename(position) {
            qualified
        } else {
            previous
        };
        add_position(rows, key, position);
    }
}

// Hashes select candidates only. Qualification still compares the full name.
fn index_schema_references(
    rows: &mut arena::FlatFnvMap<u64, Vec<usize>>,
    position: usize,
    surface: &ServiceSurface,
) {
    let mut record =
        |name: &str| add_position(rows, arena::fnv1a_hash_bytes(name.as_bytes()), position);
    record(surface.identity_text(surface.trait_name));
    for receiver in &surface.receiver_applications {
        record(surface.identity_text(receiver.application));
        record(surface.identity_text(receiver.trait_name));
    }
    for method in &surface.methods {
        record(&method.requirement_owner);
        for name in &method.service_reach {
            record(name);
        }
        for invocation in &method.synchronous_invocations {
            if let semantic_vocabulary::SynchronousInvocation::Service(name) = invocation {
                record(name);
            }
        }
    }
}

pub fn attach_native_services(
    mut elaboration: Elaboration,
    lowered: &[LoweredRequirement],
    surfaces: &[NativeServiceAttachInput<'_>],
    roots: &SideTableLoweredRoots,
    sources: &SourceOriginMap,
) -> Result<Elaboration, &'static str> {
    if surfaces.is_empty() {
        return Ok(elaboration);
    }
    let static_conformances = &mut elaboration.static_conformances;
    let module = &mut elaboration.module;
    let mut identities = std::mem::take(&mut module.identities).into_builder();
    use semantic_vocabulary::{
        BoundaryRequirementKind, CallingDeclarationOwner, CallingSignatureId, NativeParameterId,
    };
    use terminal_psi::{
        BoundaryDeclarationRole, BoundaryMachineResult, BoundaryParameterKind,
        CallingAbiDeclaration, CallingAbiParameter, CallingAbiStorage, CallingRuntimeFormal,
        CallingSignatureDeclaration, CallingSignatureTelescope, CheckedBoundaryExecution,
        ServiceDeclaration, StructuralAccess, TerminalServiceSchema,
    };

    let mut updated_services = false;
    let mut updated_schemas = false;
    let mut updated_calling = false;
    use arena::FlatFnvMap;
    let interfaces = &module.interfaces;
    let mut boundaries: Vec<_> = interfaces
        .boundary_machines
        .iter()
        .enumerate()
        .map(|(slot, row)| (row.id, slot))
        .collect();
    boundaries.sort_unstable();
    let boundary_slot = |id| {
        let slot = boundaries.partition_point(|row| row.0 < id);
        boundaries
            .get(slot)
            .filter(|row| row.0 == id)
            .map(|row| row.1)
    };
    // Include future insertions without interning any names ahead of their
    // original publication point. Sparse service IDs never size the table.
    let mut service_ids: Vec<_> = interfaces
        .services
        .iter()
        .map(|row| row.id)
        .chain(lowered.iter().map(|row| row.service))
        .collect();
    service_ids.sort_unstable();
    service_ids.dedup();
    let mut services = vec![None; service_ids.len()];
    let mut owners = FlatFnvMap::new();
    for (position, service) in interfaces.services.iter().enumerate().rev() {
        services[service_ids
            .binary_search(&service.id)
            .expect("indexed service")] = Some(position);
        let (owner, count) = owners
            .get(service.identity.0)
            .copied()
            .unwrap_or((Some(service.id), 0usize));
        owners.insert(
            service.identity.0,
            (owner.filter(|id| *id == service.id), count + 1),
        );
    }
    let mut packages: Vec<_> = surfaces
        .iter()
        .filter_map(|input| {
            input
                .service
                .declaring_package
                .map(|package| package.digest())
        })
        .collect();
    packages.sort_unstable();
    packages.dedup();
    let mut package_counts = FlatFnvMap::new();
    let mut schema_packages = vec![None; interfaces.service_schemas.len()];
    let mut schemas = FlatFnvMap::new();
    let mut references = FlatFnvMap::new();
    for (position, schema) in interfaces.service_schemas.iter().enumerate().rev() {
        let package = schema_package_slot(&identities, schema.declaration, &packages);
        schema_packages[position] = package;
        count_schema_package(&mut package_counts, schema.application, package);
        schemas.insert((schema.declaration.0, schema.application.0), Some(position));
        index_schema_references(&mut references, position, &schema.surface);
    }
    let mut applications =
        application_rows(interfaces.service_schemas.iter().map(|row| row.application));
    let mut selections = application_rows(
        interfaces
            .provider_selections
            .iter()
            .map(|row| row.schema_application),
    );
    let mut exports = application_rows(
        interfaces
            .provider_exports
            .iter()
            .map(|row| row.schema_application),
    );
    let mut contracts = application_rows(
        interfaces
            .program_entry_contracts
            .iter()
            .map(|row| row.schema_application),
    );
    let mut conformances = FlatFnvMap::new();
    for (position, question) in static_conformances.iter().enumerate() {
        add_position(
            &mut conformances,
            arena::fnv1a_hash_bytes(question.application.as_bytes()),
            position,
        );
    }
    let mut qualified_provider_schemas = FlatFnvMap::new();
    let mut signatures = FlatFnvMap::new();
    let mut abis = FlatFnvMap::new();
    for row in &interfaces.calling_signatures {
        signatures.insert(row.boundary.get(), ());
    }
    for row in &interfaces.calling_abi_signatures {
        abis.insert(row.id.get(), ());
    }
    let requirement_key = |requirement: BoundaryRequirementKey| {
        (
            requirement.owner_symbol,
            (u64::from(requirement.signature_generation) << 32)
                | u64::from(requirement.signature_index),
        )
    };
    let mut receivers = FlatFnvMap::new();
    let mut methods = FlatFnvMap::new();
    for (service_index, input) in surfaces.iter().enumerate() {
        for &requirement in &input.selected {
            let key = requirement_key(requirement);
            if let Some(receiver) = receivers.get_mut(key) {
                if *receiver != Some(service_index) {
                    *receiver = None;
                }
            } else {
                receivers.insert(key, Some(service_index));
            }
        }
        for (position, method) in input.service.methods.iter().enumerate().rev() {
            let signature = requirement_key(BoundaryRequirementKey::new(
                input.service.owner_symbol,
                method.signature_index,
                method.signature_generation,
            ))
            .1;
            methods.insert((service_index as u64, signature), position);
        }
    }
    let mut policy_signatures = PolicySignatureBuckets::new(surfaces.len());
    for binding in lowered {
        let key = requirement_key(binding.requirement);
        let Some(&receiver) = receivers.get(key) else {
            continue;
        };
        let service_index = receiver.ok_or("native requirement has competing receivers")?;
        let input = &surfaces[service_index];
        let service = input.service;
        let &method_index = methods
            .get((service_index as u64, key.1))
            .filter(|_| binding.requirement.owner_symbol == service.owner_symbol)
            .ok_or("missing native method declaration")?;
        let surface = &service.surface;
        let method = surface
            .methods
            .get(method_index)
            .ok_or("missing native service method")?;
        let owner_name = surface.identity_text(surface.trait_name);
        let requirement_text = surface.identity_text(method.requirement_identity);
        let boundary_id = binding.boundary;
        let boundary_index =
            boundary_slot(boundary_id).ok_or("missing selected native boundary")?;
        let boundary = &module.interfaces.boundary_machines[boundary_index];
        let declaration = boundary
            .declaration
            .as_ref()
            .ok_or("missing native declaration")?;
        if boundary.kind != BoundaryRequirementKind::Trait
            || boundary.role != BoundaryDeclarationRole::Callable
            || boundary.numeric_intrinsic.is_some()
            || boundary
                .owning_service
                .is_some_and(|existing| existing != binding.service)
            || declaration.execution != CheckedBoundaryExecution::Provider
            || declaration.method_arguments.is_empty()
                != declaration.source.specialization.is_none()
        {
            return Err("invalid selected native boundary");
        }
        let owner_declaration = boundary.owner.identity();
        let parameter_order = boundary.parameter_order.clone();
        let scalar_parameters = boundary.scalar_parameters.clone();
        let structural_parameters = boundary.structural_parameters.clone();
        let result = boundary.result.clone();
        if method.parameter_count != parameter_order.len()
            || method.has_result == matches!(result, BoundaryMachineResult::Unit)
        {
            return Err("native declaration and lowered signature disagree");
        }
        let service_identity = identities.intern(owner_name);
        let service_id = binding.service;
        let (owner, count) = owners.get(service_identity.0).copied().unwrap_or((None, 0));
        if count > 0 && owner != Some(service_id) {
            return Err("different native services share a publication identity");
        }
        let service_slot = service_ids
            .binary_search(&service_id)
            .expect("indexed binding");
        if let Some(position) = services[service_slot] {
            let existing = &mut module.interfaces.services[position];
            if existing.identity != service_identity {
                let previous = existing.identity;
                existing.identity = service_identity;
                if owners.get(previous.0) != Some(&(Some(service_id), 1)) {
                    return Err("ambiguous service identity before native qualification");
                }
                owners.insert(previous.0, (None, 0));
                owners.insert(service_identity.0, (Some(service_id), count + 1));
                let previous_name = identities
                    .text(previous)
                    .ok_or("missing service identity")?;
                let old_key = arena::fnv1a_hash_bytes(previous_name.as_bytes());
                let new_key = arena::fnv1a_hash_bytes(owner_name.as_bytes());
                let mut affected = references.get(old_key).cloned().unwrap_or_default();
                if let Some(rows) = applications.get(previous.0) {
                    affected.extend_from_slice(rows);
                }
                affected.sort_unstable();
                affected.dedup();
                let mut renamed = FlatFnvMap::new();
                for position in affected {
                    let schema = &mut module.interfaces.service_schemas[position];
                    qualify_service_references(&mut schema.surface, previous_name, owner_name)?;
                    add_position(&mut references, new_key, position);
                    if schema.application == previous
                        && schema.surface.root_application_identity() == Some(owner_name)
                    {
                        if let Some(slot) = schema_packages[position] {
                            *package_counts
                                .get_mut((previous.0, slot))
                                .expect("indexed package") -= 1;
                            count_schema_package(&mut package_counts, service_identity, Some(slot));
                        }
                        schema.application = service_identity;
                        updated_schemas = true;
                        renamed.insert(schema.declaration.0, ());
                        let key = (schema.declaration.0, service_identity.0);
                        qualified_provider_schemas.insert(key, ());
                        let first = schemas
                            .get(key)
                            .copied()
                            .flatten()
                            .map_or(position, |old| old.min(position));
                        schemas.insert(key, Some(first));
                        schemas.insert((schema.declaration.0, previous.0), None);
                    }
                }
                if !renamed.is_empty() {
                    move_applications(
                        &mut applications,
                        previous.0,
                        service_identity.0,
                        |position| {
                            let schema = &module.interfaces.service_schemas[position];
                            if schema.application == previous {
                                let key = (schema.declaration.0, previous.0);
                                if !matches!(
                                    schemas.get(key).copied().flatten(),
                                    Some(old) if old <= position
                                ) {
                                    schemas.insert(key, Some(position));
                                }
                                false
                            } else {
                                true
                            }
                        },
                    );
                    move_applications(
                        &mut selections,
                        previous.0,
                        service_identity.0,
                        |position| {
                            let row = &mut module.interfaces.provider_selections[position];
                            if renamed.contains_key(row.schema_declaration.0) {
                                row.schema_application = service_identity;
                                true
                            } else {
                                false
                            }
                        },
                    );
                    move_applications(&mut exports, previous.0, service_identity.0, |position| {
                        let row = &mut module.interfaces.provider_exports[position];
                        if renamed.contains_key(row.schema_declaration.0) {
                            row.schema_application = service_identity;
                            true
                        } else {
                            false
                        }
                    });
                    move_applications(&mut contracts, previous.0, service_identity.0, |position| {
                        let row = &mut module.interfaces.program_entry_contracts[position];
                        if renamed.contains_key(row.schema_declaration.0) {
                            row.schema_application = service_identity;
                            true
                        } else {
                            false
                        }
                    });
                    if let Some(rows) = conformances.get_mut(old_key) {
                        for position in std::mem::take(rows) {
                            let question = &mut static_conformances[position];
                            if question.application.as_ref() == previous_name
                                && question.provider.as_ref().is_some_and(|provider| {
                                    boundary_slot(provider.boundary).is_some_and(|slot| {
                                        let boundary = &module.interfaces.boundary_machines[slot];
                                        boundary.owning_service == Some(service_id)
                                            || renamed.contains_key(boundary.owner.identity().0)
                                    })
                                })
                            {
                                question.application = Box::from(owner_name);
                                add_position(&mut conformances, new_key, position);
                            } else {
                                add_position(&mut conformances, old_key, position);
                            }
                        }
                    }
                }
            }
        } else {
            services[service_slot] = Some(module.interfaces.services.len());
            owners.insert(service_identity.0, (Some(service_id), count + 1));
            module.interfaces.services.push(ServiceDeclaration {
                id: service_id,
                identity: service_identity,
                parents: Vec::new(),
            });
            updated_services = true;
        }
        module.interfaces.boundary_machines[boundary_index].owning_service = Some(service_id);
        let declaration = module.interfaces.boundary_machines[boundary_index]
            .declaration
            .as_mut()
            .ok_or("missing native declaration")?;
        let provisional = declaration.source.clone();
        declaration.service_declaration = service.commitment();
        if declaration.source.specialization.is_none()
            && let Some(operands) = roots.specialized_boundary_operands(boundary_id)
            && !operands.is_empty()
        {
            use application_identity::{
                conformance_identity::{
                    MachineOperandSelectionIdentity, requirement_application_commitment,
                },
                type_identity::{
                    encoding::{
                        CoordinateTag as Tag, atom, byte_atom, callable_declaration_path, compound,
                    },
                    package_declaration_identity,
                    vocabulary::{Label, NameForm, OwnerForm},
                },
            };
            let source_file = roots
                .boundary_source(boundary_id)
                .and_then(|source_id| sources.get(source_id));
            let owner_atom = if let Some(package) = surface
                .trait_package_identity
                .or_else(|| source_file.and_then(|file| file.package_identity))
            {
                Some((
                    Some(package),
                    byte_atom(OwnerForm::Package, &package.digest()),
                ))
            } else if source_file.is_some_and(|file| file.origin.is_toolchain()) {
                Some((None, atom(OwnerForm::Toolchain, "")))
            } else {
                None
            };
            if let Some((package, owner_atom)) = owner_atom {
                let raw_path = &service.methods[method_index].path;
                let method_nominal_text =
                    compound(NameForm::Nominal, [owner_atom, atom(Label::Path, raw_path)]);
                let declared_path = callable_declaration_path(raw_path, requirement_text);
                let template_semantic_text = match package {
                    Some(package) => package_declaration_identity(package, &declared_path),
                    None => format!("toolchain::{declared_path}"),
                };
                let mut commitment_arguments = Vec::with_capacity(operands.len());
                let mut method_arguments = Vec::with_capacity(operands.len());
                let mut parameter_entries = Vec::with_capacity(operands.len());
                let mut raw_operand_texts = Vec::with_capacity(operands.len());
                for (kind, operand_text) in operands {
                    let operand_id = identities.intern(operand_text);
                    let operand_owned = operand_text.as_ref().to_owned();
                    match kind {
                        semantic_vocabulary::CallingOperandKind::Const => {
                            commitment_arguments.push(MachineOperandSelectionIdentity::Const(
                                std::sync::Arc::clone(operand_text),
                            ));
                            method_arguments
                                .push(terminal_psi::ClosedReachArgument::Const(operand_id));
                            parameter_entries.push(compound(
                                Tag::Parameter,
                                [atom(Label::Kind, "const"), operand_owned.clone()],
                            ));
                        }
                        semantic_vocabulary::CallingOperandKind::Type => {
                            commitment_arguments.push(MachineOperandSelectionIdentity::Type(
                                std::sync::Arc::clone(operand_text),
                            ));
                            method_arguments
                                .push(terminal_psi::ClosedReachArgument::Type(operand_id));
                            parameter_entries.push(compound(
                                Tag::Parameter,
                                [atom(Label::Kind, "type"), operand_owned.clone()],
                            ));
                        }
                        _ => return Err("unsupported specialized native boundary operand"),
                    }
                    raw_operand_texts.push(operand_owned);
                }
                let commitment =
                    requirement_application_commitment(requirement_text, &commitment_arguments)
                        .map_err(|_| "invalid native specialization commitment")?;
                let closed_semantic = compound(
                    Tag::ClosedRequirement,
                    [
                        atom(Tag::Template, &template_semantic_text),
                        atom(Tag::TraitApplication, owner_name),
                        compound(Tag::LocalArguments, parameter_entries),
                    ],
                );
                let closed_parameters = compound(
                    Tag::ClosedRequirement,
                    [
                        atom(Tag::Template, requirement_text),
                        atom(Tag::TraitApplication, owner_name),
                        compound(Tag::LocalArguments, raw_operand_texts),
                        atom(Tag::Parameters, ""),
                    ],
                );
                let closed_callable = compound(
                    Tag::NamedCallable,
                    [
                        atom(Tag::Path, &method_nominal_text),
                        atom(Tag::Parameters, &closed_parameters),
                        atom(Tag::ResultDispatch, ""),
                    ],
                );
                let closed_callable_id = identities.intern(&closed_callable);
                let method_nominal_id = terminal_psi::NominalDeclarationIdentity::new(
                    identities.intern(&method_nominal_text),
                );
                declaration.method_arguments = method_arguments;
                declaration.source.callable = closed_callable_id;
                declaration.source.semantic_declaration = identities.intern(&closed_semantic);
                declaration.source.specialization =
                    Some(terminal_psi::CheckedMachineSpecialization {
                        capture: None,
                        template: method_nominal_id.clone(),
                        template_entry: method_nominal_id,
                        template_callable: identities.intern(requirement_text),
                        template_semantic_declaration: identities.intern(&template_semantic_text),
                        commitment,
                    });
                let previous_identity =
                    module.interfaces.boundary_machines[boundary_index].identity;
                module.interfaces.boundary_machines[boundary_index].identity = closed_callable_id;
                rewrite_boundary_requirement_identity(
                    module,
                    previous_identity,
                    closed_callable_id,
                );
            }
        } else if declaration.source.specialization.is_none() {
            let canonical_callable = match roots
                .application_ordinal(binding.requirement, boundary_id)
            {
                Some(ordinal) => std::borrow::Cow::Owned(format!("{requirement_text}#{ordinal}")),
                None => std::borrow::Cow::Borrowed(requirement_text),
            };
            if identities.text(declaration.source.callable) != Some(canonical_callable.as_ref()) {
                let canonical_callable_id = identities.intern(canonical_callable.as_ref());
                declaration.source.callable = canonical_callable_id;
                let previous_identity =
                    module.interfaces.boundary_machines[boundary_index].identity;
                module.interfaces.boundary_machines[boundary_index].identity =
                    canonical_callable_id;
                rewrite_boundary_requirement_identity(
                    module,
                    previous_identity,
                    canonical_callable_id,
                );
            }
        }
        let declaration = module.interfaces.boundary_machines[boundary_index]
            .declaration
            .as_ref()
            .ok_or("missing native declaration")?;
        if declaration.source != provisional {
            let scope = &mut module.scalars.scalar_applications.proof_scope;
            if let Some(id) = scope
                .callable_declaration(terminal_psi::TargetMachineCallable::Boundary(boundary_id))
            {
                let index =
                    id.0.checked_sub(1)
                        .ok_or("invalid native proof declaration ID")? as usize;
                let handle = scope
                    .declarations
                    .iter()
                    .nth(index)
                    .map(|(handle, _)| handle)
                    .ok_or("missing native proof declaration")?;
                let terminal_psi::ProofScopeDeclaration::Callable(previous) =
                    scope.declarations.get_mut(handle)
                else {
                    return Err("native proof declaration is not callable");
                };
                if previous != &provisional {
                    return Err("native proof scope did not describe the original requirement");
                }
                let key = scope
                    .callable_headers
                    .iter()
                    .find(|(_, header)| header.declaration == id)
                    .map(|(key, _)| key)
                    .ok_or("missing native proof header")?;
                let header = scope.callable_headers.get_mut(key);
                if header.callable.as_ref() != Ok(&provisional.callable) {
                    return Err("native proof header did not describe the original requirement");
                }
                header.callable = Ok(declaration.source.callable);
                *previous = declaration.source.clone();
            }
        }
        let schema_key = (owner_declaration.0, service_identity.0);
        if let Some(position) = schemas.get(schema_key).copied().flatten() {
            let existing = &module.interfaces.service_schemas[position];
            let qualified_same_trait =
                qualified_provider_schemas.contains_key(schema_key)
                    && existing.surface.methods.len() == surface.methods.len()
                    && existing.surface.methods.iter().zip(&surface.methods).all(
                        |(left, right)| {
                            left.name == right.name
                                && left.requirement_owner_package_identity
                                    == right.requirement_owner_package_identity
                                && left.parameter_count == right.parameter_count
                                && left.has_result == right.has_result
                                && left.declared_type_signature == right.declared_type_signature
                        },
                    );
            if !Arc::ptr_eq(&existing.surface, surface) && !qualified_same_trait {
                return Err("competing native service declarations");
            }
        } else {
            let package = schema_package_slot(&identities, owner_declaration, &packages);
            schema_packages.push(package);
            count_schema_package(&mut package_counts, service_identity, package);
            let position = module.interfaces.service_schemas.len();
            schemas.insert((owner_declaration.0, service_identity.0), Some(position));
            add_position(&mut applications, service_identity.0, position);
            index_schema_references(&mut references, position, surface);
            module
                .interfaces
                .service_schemas
                .push(TerminalServiceSchema {
                    declaration: owner_declaration,
                    application: service_identity,
                    surface: Arc::clone(surface),
                });
            updated_schemas = true;
        }
        if let Some(pkg) = service.declaring_package
            && package_counts
                .get((
                    service_identity.0,
                    packages
                        .binary_search(&pkg.digest())
                        .expect("indexed package") as u64,
                ))
                .copied()
                .unwrap_or(0)
                == 0
        {
            use application_identity::type_identity::encoding::{
                CoordinateTag, atom, byte_atom, compound,
            };
            use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
            let canonical_declaration = identities.intern(&compound(
                NameForm::Nominal,
                [
                    byte_atom(OwnerForm::Package, &pkg.digest()),
                    atom(CoordinateTag::Path, owner_name),
                ],
            ));
            if canonical_declaration != owner_declaration
                && schemas
                    .get((canonical_declaration.0, service_identity.0))
                    .copied()
                    .flatten()
                    .is_none()
            {
                let package = schema_package_slot(&identities, canonical_declaration, &packages);
                schema_packages.push(package);
                count_schema_package(&mut package_counts, service_identity, package);
                let position = module.interfaces.service_schemas.len();
                schemas.insert(
                    (canonical_declaration.0, service_identity.0),
                    Some(position),
                );
                add_position(&mut applications, service_identity.0, position);
                index_schema_references(&mut references, position, surface);
                module
                    .interfaces
                    .service_schemas
                    .push(TerminalServiceSchema {
                        declaration: canonical_declaration,
                        application: service_identity,
                        surface: Arc::clone(surface),
                    });
                updated_schemas = true;
            }
        }
        let (abi_requirement_text, abi_static_operands): (
            String,
            Vec<(
                u32,
                semantic_vocabulary::CallingOperandKind,
                terminal_psi::TerminalIdentityIndex,
                String,
            )>,
        ) = {
            let decl = &declaration;
            let req = decl
                .source
                .specialization
                .as_ref()
                .and_then(|app| identities.text(app.template_callable))
                .or_else(|| identities.text(decl.source.callable))
                .unwrap_or(requirement_text)
                .to_owned();
            let mut ops = Vec::with_capacity(decl.method_arguments.len());
            for (ordinal, argument) in decl.method_arguments.iter().enumerate() {
                let (kind, identity_index) = match argument {
                    terminal_psi::ClosedReachArgument::Type(index) => {
                        (semantic_vocabulary::CallingOperandKind::Type, *index)
                    }
                    terminal_psi::ClosedReachArgument::Const(index) => {
                        (semantic_vocabulary::CallingOperandKind::Const, *index)
                    }
                    terminal_psi::ClosedReachArgument::Conformance { identity, .. } => (
                        semantic_vocabulary::CallingOperandKind::Implementation,
                        *identity,
                    ),
                    terminal_psi::ClosedReachArgument::Machine { identity, .. } => {
                        (semantic_vocabulary::CallingOperandKind::Machine, *identity)
                    }
                    terminal_psi::ClosedReachArgument::Proposition(_) => continue,
                };
                if let Some(text) = identities.text(identity_index) {
                    ops.push((ordinal as u32, kind, identity_index, text.to_owned()));
                }
            }
            (req, ops)
        };
        let abi_id = CallingSignatureId::for_application(
            &abi_requirement_text,
            owner_name,
            abi_static_operands
                .iter()
                .map(|(ordinal, kind, _, text)| (*ordinal, *kind, text.as_str())),
        );
        if input.policy.is_some() {
            policy_signatures.push(service_index, abi_id);
        }
        let registrar_callbacks = roots.native_callbacks_for_registrar(boundary_id);
        for callback in &registrar_callbacks {
            if signatures
                .insert(callback.inbound_boundary.get(), ())
                .is_some()
            {
                continue;
            }
            let position = boundary_slot(callback.inbound_boundary)
                .ok_or("default calling convention lost its boundary")?;
            let snapshot = module.interfaces.boundary_machines[position].clone();
            append_default_calling_abi(
                module,
                &mut identities,
                &snapshot,
                &callback.inbound_owner_name,
                |_, id| abis.insert(id.get(), ()).is_none(),
            )?;
        }
        if abis.insert(abi_id.get(), ()).is_none() {
            let mut abi_binders = Vec::with_capacity(registrar_callbacks.len());
            let mut abi_direct_callbacks = Vec::with_capacity(registrar_callbacks.len());
            let mut occupied_callback_ordinals = Vec::with_capacity(registrar_callbacks.len());
            for callback in &registrar_callbacks {
                let inbound_row = boundary_slot(callback.inbound_boundary)
                    .map(|position| &module.interfaces.boundary_machines[position])
                    .ok_or("native callback lost its inbound boundary")?;
                let inbound_req_text = identities
                    .text(inbound_row.identity)
                    .filter(|text| !text.is_empty())
                    .ok_or("native callback lost its requirement identity")?
                    .to_owned();
                let inbound_req_id =
                    semantic_vocabulary::callback_requirement_id(&inbound_req_text);
                let inbound_req_index = identities.intern(&inbound_req_text);
                if !abi_binders
                    .iter()
                    .any(|existing: &terminal_psi::CallingCallbackBinder| {
                        existing.binder == callback.binder_id
                    })
                {
                    abi_binders.push(terminal_psi::CallingCallbackBinder {
                        binder: callback.binder_id,
                        requirement: inbound_req_id,
                        requirement_identity: inbound_req_index,
                        static_machine_ordinal: callback.static_machine_ordinal,
                        invokes_synchronously: false,
                    });
                }
                let native_ordinal = callback
                    .native_ordinal
                    .ok_or("installed binder cannot occupy a native parameter")?;
                abi_direct_callbacks.push(terminal_psi::CallingDirectCallback {
                    identity: NativeParameterId::new((native_ordinal as u64) + 1)
                        .expect("nonzero native callback parameter id"),
                    native_ordinal,
                    binder: callback.binder_id,
                    requirement: inbound_req_id,
                });
                occupied_callback_ordinals.push(native_ordinal);
            }
            abi_binders.sort_unstable_by_key(|row| row.static_machine_ordinal);
            abi_direct_callbacks.sort_unstable_by_key(|row| row.native_ordinal);
            occupied_callback_ordinals.sort_unstable();

            let mut scalar_iter = scalar_parameters.iter().copied();
            let mut structural_iter = structural_parameters.iter();
            let mut abi_parameters = Vec::with_capacity(parameter_order.len());
            let mut abi_formals = Vec::with_capacity(parameter_order.len());
            let mut next_native_ordinal = 0u32;

            for kind in &parameter_order {
                while occupied_callback_ordinals.contains(&next_native_ordinal) {
                    next_native_ordinal = next_native_ordinal
                        .checked_add(1)
                        .ok_or("native parameter ordinal overflow")?;
                }
                match kind {
                    BoundaryParameterKind::Scalar => {
                        let Some(scalar) = scalar_iter.next() else {
                            return Err("native requirement lost ABI storage");
                        };
                        let structural_type = ensure_boundary_scalar_storage(
                            module,
                            &mut identities,
                            scalar,
                            "missing native scalar type",
                        )?;
                        abi_parameters.push(CallingAbiParameter {
                            structural_type,
                            callback_backing: Some(structural_type),
                            access: StructuralAccess::Owned,
                        });
                    }
                    BoundaryParameterKind::Structural => {
                        let Some(parameter) = structural_iter.next() else {
                            return Err("native requirement lost ABI storage");
                        };
                        abi_parameters.push(CallingAbiParameter {
                            structural_type: parameter.structural_type,
                            callback_backing: Some(parameter.structural_type),
                            access: parameter.access,
                        });
                    }
                }
                abi_formals.push(CallingRuntimeFormal {
                    identity: NativeParameterId::new((next_native_ordinal as u64) + 1)
                        .expect("nonzero native parameter id"),
                    native_ordinal: next_native_ordinal,
                });
                next_native_ordinal = next_native_ordinal
                    .checked_add(1)
                    .ok_or("native parameter ordinal overflow")?;
            }
            if scalar_iter.next().is_some() || structural_iter.next().is_some() {
                return Err("unclaimed native parameter storage");
            }
            let abi_result = match result {
                BoundaryMachineResult::Unit => None,
                BoundaryMachineResult::Scalar(qualified) => Some(ensure_boundary_scalar_storage(
                    module,
                    &mut identities,
                    qualified.scalar_type,
                    "missing native scalar result",
                )?),
                BoundaryMachineResult::Structural(structural) => Some(structural.structural_type),
            };
            let requirement_identity = identities.intern(&abi_requirement_text);
            let mut abi_operands: Vec<terminal_psi::CallingStaticOperand> = abi_static_operands
                .iter()
                .filter(|&&(ordinal, _, _, _)| {
                    !registrar_callbacks
                        .iter()
                        .any(|cb| cb.generic_formal_ordinal == ordinal)
                })
                .map(
                    |&(ordinal, kind, identity, _)| terminal_psi::CallingStaticOperand {
                        ordinal,
                        kind,
                        identity,
                    },
                )
                .collect();
            let mut abi_generic_formals: Vec<semantic_vocabulary::CallingGenericFormal> =
                abi_static_operands
                    .iter()
                    .filter(|&&(ordinal, _, _, _)| {
                        !registrar_callbacks
                            .iter()
                            .any(|cb| cb.generic_formal_ordinal == ordinal)
                    })
                    .map(
                        |&(ordinal, kind, _, _)| semantic_vocabulary::CallingGenericFormal {
                            ordinal,
                            kind,
                            callback: None,
                        },
                    )
                    .collect();
            for callback in &registrar_callbacks {
                if !abi_generic_formals
                    .iter()
                    .any(|formal| formal.callback == Some(callback.binder_id))
                {
                    abi_generic_formals.push(semantic_vocabulary::CallingGenericFormal {
                        ordinal: callback.generic_formal_ordinal,
                        kind: semantic_vocabulary::CallingOperandKind::Machine,
                        callback: Some(callback.binder_id),
                    });
                }
            }
            abi_operands.sort_unstable_by_key(|row| row.ordinal);
            abi_generic_formals.sort_unstable_by_key(|row| row.ordinal);
            module
                .interfaces
                .calling_abi_signatures
                .push(CallingAbiDeclaration {
                    id: abi_id,
                    requirement_identity,
                    declaring_application: service_identity,
                    operands: abi_operands,
                    formals: abi_generic_formals,
                    default_eligible: input.policy.is_none(),
                    physical_owner: Ok(CallingDeclarationOwner::TopLevelRequirement),
                    storage: Ok(CallingAbiStorage {
                        parameters: abi_parameters,
                        result: abi_result,
                        telescope: CallingSignatureTelescope {
                            parameters: abi_formals,
                            binders: abi_binders,
                            direct_callbacks: abi_direct_callbacks,
                        },
                    }),
                });
        }
        if signatures.insert(boundary_id.get(), ()).is_some() {
            return Err("duplicate native calling signature");
        }
        module
            .interfaces
            .calling_signatures
            .push(CallingSignatureDeclaration {
                boundary: boundary_id,
                application: Ok(abi_id),
            });
        updated_calling = true;
    }

    let mut attached = FlatFnvMap::new();
    for schema in &module.interfaces.service_schemas {
        attached.insert(Arc::as_ptr(&schema.surface) as usize, ());
    }
    for input in surfaces {
        let surface = &input.service.surface;
        if attached.contains_key(Arc::as_ptr(surface) as usize) {
            continue;
        }
        let owner_name = surface.identity_text(surface.trait_name);
        let service_identity = identities.intern(owner_name);
        let declaration = if let Some(pkg) = input.service.declaring_package {
            use application_identity::type_identity::encoding::{
                CoordinateTag, atom, byte_atom, compound,
            };
            use application_identity::type_identity::vocabulary::{NameForm, OwnerForm};
            identities.intern(&compound(
                NameForm::Nominal,
                [
                    byte_atom(OwnerForm::Package, &pkg.digest()),
                    atom(CoordinateTag::Path, owner_name),
                ],
            ))
        } else {
            service_identity
        };
        let key = (declaration.0, service_identity.0);
        if schemas.get(key).copied().flatten().is_none() {
            schemas.insert(key, Some(module.interfaces.service_schemas.len()));
            attached.insert(Arc::as_ptr(surface) as usize, ());
            module
                .interfaces
                .service_schemas
                .push(TerminalServiceSchema {
                    declaration,
                    application: service_identity,
                    surface: Arc::clone(surface),
                });
            updated_schemas = true;
        }
    }

    if !roots.native_callbacks().is_empty() {
        let mut next_application_index = module
            .interfaces
            .callback_applications
            .iter()
            .chain(
                module
                    .interfaces
                    .installed_interrupt_registrations
                    .iter()
                    .flat_map(|registration| &registration.callbacks),
            )
            .map(|row| row.application_index)
            .max()
            .map_or(0, |max| max.saturating_add(1));
        let mut new_callback_applications = Vec::new();
        for machine in &module.machines {
            for operation in machine.operations() {
                let terminal_psi::OperationKind::BoundaryCall { boundary, .. } = operation.kind
                else {
                    continue;
                };
                if !signatures.contains_key(boundary.get()) {
                    continue;
                }
                let callbacks = roots.native_callbacks_for_registrar(boundary);
                if callbacks.is_empty() {
                    continue;
                }
                for callback in callbacks {
                    let inbound_boundary = boundary_slot(callback.inbound_boundary)
                        .map(|position| &module.interfaces.boundary_machines[position])
                        .ok_or("native callback lost its inbound boundary")?;
                    let inbound_callable = inbound_boundary
                        .declaration
                        .as_ref()
                        .ok_or("native callback lost its boundary callable")?;
                    let requirement = identities
                        .text(inbound_boundary.identity)
                        .filter(|text| !text.is_empty())
                        .ok_or("native callback lost its requirement identity")?
                        .into();
                    let body = module
                        .machine(callback.body_machine)
                        .and_then(|row| row.declaration.as_ref())
                        .ok_or("native callback lost its checked body declaration")?
                        .clone();
                    let application_index = next_application_index;
                    next_application_index = next_application_index
                        .checked_add(1)
                        .ok_or("too many callback applications")?;
                    new_callback_applications.push(terminal_psi::TerminalCallbackApplication {
                        application_index,
                        registrar_machine: machine.id,
                        registrar: operation.id,
                        static_machine_ordinal: callback.static_machine_ordinal,
                        requirement,
                        calling_owner_application: Arc::clone(&callback.inbound_owner_name),
                        boundary: Some(callback.inbound_boundary),
                        published_contract: inbound_callable.source.contract,
                        entry_admitted: true,
                        body,
                    });
                }
            }
        }
        module
            .interfaces
            .callback_applications
            .extend(new_callback_applications);
    }

    let mut pending_policy_requests = Vec::new();
    for (service_index, service) in surfaces.iter().enumerate() {
        let Some(symbol) = service.policy.as_ref() else {
            continue;
        };
        let signatures = policy_signatures.collect_sorted_dedup(service_index);
        let machine = roots
            .machine_for_symbol(symbol.policy_member_symbol)
            .ok_or("native Calling lost its lowered plan machine")?;
        let owner = service.service.name();
        let declaring_application = identities.intern(owner);
        pending_policy_requests.push((
            symbol.origin.clone(),
            owner,
            declaring_application,
            terminal_psi::TargetMachineCallable::Machine(machine),
            signatures,
        ));
    }
    if updated_services {
        module
            .interfaces
            .services
            .sort_unstable_by_key(|row| row.id);
    }
    if updated_schemas {
        module
            .interfaces
            .service_schemas
            .sort_unstable_by_key(|row| (row.declaration, row.application));
    }
    if updated_calling {
        module
            .interfaces
            .calling_abi_signatures
            .sort_unstable_by_key(|row| row.id);
        module
            .interfaces
            .calling_signatures
            .sort_unstable_by_key(|row| row.boundary);
    }
    module.identities = identities.build();
    // Populate the proof scope only after boundary specializations and
    // canonical callable identities have been finalized in `module`.
    if !pending_policy_requests.is_empty() {
        populate_side_table_proof_scope(
            &mut elaboration,
            semantic_vocabulary::compiler_evaluation::DeclarationCustody::UnownedUser,
            Some((roots, sources)),
        );
        let module = &mut elaboration.module;
        for (origin, owner, declaring_application, policy, signatures) in pending_policy_requests {
            let policy_declaration = module
                .scalars
                .scalar_applications
                .proof_scope
                .callable_declaration(policy)
                .ok_or("native Calling lost its plan proof declaration")?;
            elaboration.calling_policy_requests.push(
                terminal_check_tables::program::LoweredCallingPolicyRequest {
                    origin,
                    request: terminal_psi::CallingPolicyRequest {
                        declaration: Ok(declaring_application),
                        display_name: owner.into(),
                        instances: Ok(vec![terminal_psi::CallingPolicyInstance {
                            declaring_application,
                            policy_declaration: Ok(policy_declaration),
                            policy: Ok(policy),
                            signatures: Ok(signatures),
                        }]),
                    },
                },
            );
        }
    }
    Ok(elaboration)
}

// Intrusive per-service linked lists over a single flat `nodes` arena so we
// avoid a `Vec<Vec<_>>` allocation per service when collecting policy signatures.
pub struct PolicySignatureBuckets {
    heads: Vec<u32>, // One head index per service; `NONE` marks an empty bucket.
    nodes: Vec<(semantic_vocabulary::CallingSignatureId, u32)>, // `(signature, next_node_index)`.
}

impl PolicySignatureBuckets {
    const NONE: u32 = u32::MAX;

    pub fn new(service_count: usize) -> Self {
        Self {
            heads: vec![Self::NONE; service_count],
            nodes: Vec::new(),
        }
    }

    pub fn push(
        &mut self,
        service_index: usize,
        signature: semantic_vocabulary::CallingSignatureId,
    ) {
        let prev = self.heads[service_index];
        let node_index = self.nodes.len() as u32;
        self.nodes.push((signature, prev));
        self.heads[service_index] = node_index;
    }

    pub fn collect_sorted_dedup(
        &self,
        service_index: usize,
    ) -> Vec<semantic_vocabulary::CallingSignatureId> {
        let mut cursor = self.heads[service_index];
        if cursor == Self::NONE {
            return Vec::new();
        }
        let mut output_calling_signature_ids = Vec::new();
        while cursor != Self::NONE {
            let (signature, next) = self.nodes[cursor as usize];
            output_calling_signature_ids.push(signature);
            cursor = next;
        }
        output_calling_signature_ids.sort_unstable();
        output_calling_signature_ids.dedup();
        output_calling_signature_ids
    }
}

// Provider surfaces freeze names from the checked ServiceId ceilings before
// native attachment qualifies the same service. Preserve that exact mapping
// for both forms of authority without inferring ownership from a suffix.
pub fn qualify_service_references(
    surface: &mut Arc<ServiceSurface>,
    previous: &str,
    qualified: &str,
) -> Result<(), &'static str> {
    use semantic_vocabulary::SynchronousInvocation::Service;
    let references_method = |method: &ServiceMethod| {
        &*method.requirement_owner == previous
            || method.service_reach.iter().any(|name| &**name == previous)
            || method
                .synchronous_invocations
                .iter()
                .any(|entry| matches!(entry, Service(name) if &**name == previous))
    };
    let references_owner = surface.identity_text(surface.trait_name) == previous;
    let references_receiver = surface.receiver_applications.iter().any(|application| {
        surface.identity_text(application.application) == previous
            || surface.identity_text(application.trait_name) == previous
    });
    if !references_owner && !references_receiver && !surface.methods.iter().any(references_method) {
        return Ok(());
    }
    let surface = Arc::make_mut(surface);
    if references_owner || references_receiver {
        let qualified_id = surface.identities.intern(qualified);
        if references_owner {
            surface.trait_name = qualified_id;
        }
        for application in &mut surface.receiver_applications {
            if surface.identities.text(application.application) == previous {
                application.application = qualified_id;
            }
            if surface.identities.text(application.trait_name) == previous {
                application.trait_name = qualified_id;
            }
        }
        if surface
            .receiver_applications
            .iter()
            .enumerate()
            .any(|(left_index, left)| {
                surface.receiver_applications[left_index + 1..]
                    .iter()
                    .any(|right| {
                        left.trait_package_identity == right.trait_package_identity
                            && left.trait_name == right.trait_name
                            && left.application == right.application
                            && left.argument_identities == right.argument_identities
                            && left.lifetime_argument_identities
                                == right.lifetime_argument_identities
                            && left.requirement_identities == right.requirement_identities
                    })
            })
        {
            return Err("native service qualification collides with an existing receiver");
        }
    }
    for method in surface
        .methods
        .iter_mut()
        .filter(|method| references_method(method))
    {
        if &*method.requirement_owner == previous {
            method.requirement_owner = Box::from(qualified);
        }
        for name in &mut method.service_reach {
            if &**name == previous {
                *name = Box::from(qualified);
            }
        }
        for entry in &mut method.synchronous_invocations {
            if let Service(name) = entry
                && &**name == previous
            {
                *name = Box::from(qualified);
            }
        }
        method.service_reach.sort_unstable();
        method.synchronous_invocations.sort_unstable();
        if method
            .service_reach
            .windows(2)
            .any(|pair| pair[0] == pair[1])
            || method
                .synchronous_invocations
                .windows(2)
                .any(|pair| pair[0] == pair[1])
        {
            return Err("native service qualification collides with an existing authority");
        }
    }
    Ok(())
}

fn rewrite_boundary_requirement_identity(
    module: &mut terminal_psi::TerminalModule,
    previous_identity: terminal_psi::TerminalIdentityIndex,
    updated_identity: terminal_psi::TerminalIdentityIndex,
) {
    if previous_identity == updated_identity {
        return;
    }
    let rewrite_routes = |routes: &mut [terminal_psi::StructuralEstablishmentRoute]| {
        for route in routes.iter_mut() {
            if let terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                requirement_identity,
                ..
            } = route
                && *requirement_identity == previous_identity
            {
                *requirement_identity = updated_identity;
            }
        }
    };
    for domain in &mut module.types.structural_domains {
        if let Some(routes) = domain.establishment_routes.as_mut() {
            rewrite_routes(routes);
        }
    }
    for domain in &mut module.types.scalar_qualifications.domains {
        if let Some(routes) = domain.establishment_routes.as_mut() {
            rewrite_routes(routes);
        }
    }
}
