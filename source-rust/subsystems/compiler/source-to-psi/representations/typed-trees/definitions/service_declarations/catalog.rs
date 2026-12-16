use super::projection::{self, ServiceRequirementSource};
use super::{ProjectedServiceSurface, ProviderSchemaDeclaration};
use crate::source_state::ScalarAccessorDeclaration;
use crate::source_state::provider_declarations::ProviderPlanningContext;
use crate::source_state::trait_definition::AppliedTraitScope;
use crate::source_state::type_identity::TypeIdentityId;
use crate::source_state::types::TypeReferenceHandle;
use arena::{Arena, Handle, HandleSpan};
use diagnostics::{Diagnostic, TypingRefusalKind};
use semantic_vocabulary::PackageKeyIdentity;
use service_surface::ServiceSurface;
use std::hash::BuildHasher;
use std::sync::Arc;
use symbols::SymbolHandle;

#[derive(Default)]
struct OriginIndex {
    slots: Vec<Option<(ServiceOrigin, Option<Handle<ServiceRecord>>)>>,
    len: usize,
}

impl OriginIndex {
    fn hash_key(origin: ServiceOrigin) -> usize {
        arena::BuildIndexHasher.hash_one(origin) as usize
    }

    fn get(&self, origin: ServiceOrigin) -> Option<Option<Handle<ServiceRecord>>> {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(origin) & mask;
        while let Some((existing, value)) = self.slots[slot_index] {
            if existing == origin {
                return Some(value);
            }
            slot_index = (slot_index + 1) & mask;
        }
        None
    }

    fn contains_key(&self, origin: ServiceOrigin) -> bool {
        self.get(origin).is_some()
    }

    fn insert_or_mark_ambiguous(&mut self, origin: ServiceOrigin, handle: Handle<ServiceRecord>) {
        if self.slots.is_empty() || (self.len + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot_index = Self::hash_key(origin) & mask;
        while let Some((existing, slot)) = &mut self.slots[slot_index] {
            if *existing == origin {
                *slot = None;
                return;
            }
            slot_index = (slot_index + 1) & mask;
        }
        self.slots[slot_index] = Some((origin, Some(handle)));
        self.len += 1;
    }

    fn grow(&mut self) {
        let new_capacity = (self.slots.len() * 2).max(8);
        let mut new_slots: Vec<Option<(ServiceOrigin, Option<Handle<ServiceRecord>>)>> =
            vec![None; new_capacity];
        let mask = new_capacity - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot_index = Self::hash_key(entry.0) & mask;
            while new_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & mask;
            }
            new_slots[slot_index] = Some(entry);
        }
        self.slots = new_slots;
    }
}

fn lookup_boundary_declaration(
    declarations: &[(SymbolHandle, Handle<ServiceRecord>)],
    symbol: SymbolHandle,
) -> Option<Handle<ServiceRecord>> {
    declarations
        .binary_search_by_key(&(symbol.arena_index(), symbol.generation()), |&(s, _)| {
            (s.arena_index(), s.generation())
        })
        .ok()
        .map(|idx| declarations[idx].1)
}

pub struct PreparedServiceRequirement {
    pub source: ServiceRequirementSource,
    pub nominal_identity: Result<String, Diagnostic>,
}

impl Default for PreparedServiceRequirement {
    fn default() -> Self {
        Self {
            source: ServiceRequirementSource::default(),
            nominal_identity: Err(missing_declaration_owner()),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum ServiceOrigin {
    Declaration(ProviderSchemaDeclaration),
    Application {
        declaration: SymbolHandle,
        argument_owner: SymbolHandle,
        application: TypeIdentityId,
    },
    ServiceApplication {
        declaration: SymbolHandle,
        application: TypeIdentityId,
    },
    Named {
        declaration: SymbolHandle,
        capture: Handle<crate::source_state::CapturedMachineApplication>,
        receiver: SymbolHandle,
    },
}

struct ServiceRecord {
    origin: ServiceOrigin,
    schema: ProviderSchemaDeclaration,
    argument_owner: SymbolHandle,
    package: Option<PackageKeyIdentity>,
    path: String,
    nominal_identity: Result<String, Diagnostic>,
    declaration: Option<Arc<ServiceSurface>>,
    requirements: HandleSpan<PreparedServiceRequirement>,
    arguments: HandleSpan<TypeReferenceHandle>,
    correspondence: Result<(), Diagnostic>,
}

impl Default for ServiceRecord {
    fn default() -> Self {
        let schema = ProviderSchemaDeclaration::BoundaryTrait(SymbolHandle::invalid());
        Self {
            origin: ServiceOrigin::Declaration(schema),
            schema,
            argument_owner: SymbolHandle::invalid(),
            package: None,
            path: String::new(),
            nominal_identity: Err(missing_declaration_owner()),
            declaration: None,
            requirements: HandleSpan::default(),
            arguments: HandleSpan::default(),
            correspondence: Ok(()),
        }
    }
}

pub struct PreparedServiceCatalog {
    owner_identity: u64,
    owner_address: usize,
    scope: source_provenance::DependencyScope,
    exact_toolchain_sources: Box<[(source_text::SourceId, [u8; 32])]>,
    records: Arena<ServiceRecord>,
    origin_index: OriginIndex,
    requirements: Arena<PreparedServiceRequirement>,
    arguments: Arena<TypeReferenceHandle>,
    signatures: Arc<super::signatures::PreparedBoundarySignatures>,
}

#[derive(Clone, Copy)]
pub struct ServiceCatalog<'catalog> {
    context: ProviderPlanningContext<'catalog>,
    catalog: &'catalog Arc<PreparedServiceCatalog>,
}

#[derive(Clone)]
pub struct RetainedServiceSurface {
    catalog: Arc<PreparedServiceCatalog>,
    record: Handle<ServiceRecord>,
}

impl std::fmt::Debug for RetainedServiceSurface {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("RetainedServiceSurface")
            .field("owner", &self.catalog.owner_identity)
            .field("record", &self.record)
            .finish()
    }
}

impl RetainedServiceSurface {
    pub fn surface(&self) -> Result<PreparedServiceSurface<'_>, Diagnostic> {
        self.catalog
            .required_surface(self.catalog.records.get(self.record))
    }
}

pub struct PreparedServiceDeclaration<'catalog> {
    pub schema: ProviderSchemaDeclaration,
    pub package: Option<PackageKeyIdentity>,
    pub path: &'catalog str,
    pub nominal_identity: &'catalog Result<String, Diagnostic>,
    pub surface: Result<PreparedServiceSurface<'catalog>, Diagnostic>,
}

pub struct PreparedServiceSurface<'catalog> {
    pub schema: ProviderSchemaDeclaration,
    pub argument_owner: SymbolHandle,
    pub package: Option<PackageKeyIdentity>,
    pub path: &'catalog str,
    pub declaration: &'catalog Arc<ServiceSurface>,
    pub nominal_identity: &'catalog Result<String, Diagnostic>,
    pub requirements: &'catalog [PreparedServiceRequirement],
    pub boundary_arguments: &'catalog [TypeReferenceHandle],
    correspondence: &'catalog Result<(), Diagnostic>,
}

impl PreparedServiceSurface<'_> {
    pub fn exact_requirements(&self) -> Result<Vec<SymbolHandle>, Diagnostic> {
        self.correspondence.as_ref().map_err(Clone::clone)?;
        Ok(self
            .requirements
            .iter()
            .map(|requirement| requirement.source.symbol)
            .collect())
    }
}

impl PreparedServiceCatalog {
    pub fn prepare(
        context: ProviderPlanningContext<'_>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Self {
        if worker_budget::current_workers() <= 1 {
            return Self::prepare_sequential(context, exact_toolchain_sources);
        }
        let boundary_reaching = context.typed.boundary_reaching_traits();
        let applied_roots = context
            .typed
            .applied_boundary_trait_roots(&boundary_reaching);
        let (signatures, mut catalog) = worker_budget::join(
            || {
                Arc::new(
                    super::signatures::PreparedBoundarySignatures::prepare_with_roots_mode(
                        context.typed,
                        &applied_roots,
                        true,
                    ),
                )
            },
            || {
                Self::assemble(
                    context,
                    Arc::new(super::signatures::PreparedBoundarySignatures::empty()),
                    &applied_roots,
                    &boundary_reaching,
                    exact_toolchain_sources,
                    true,
                )
            },
        );
        catalog.signatures = signatures;
        catalog
    }

    /// Prepare a service catalog without invoking `worker_budget` parallelism.
    /// Safe to run inside `OnceLock::get_or_init` when multiple pool workers
    /// may initialize the same lock concurrently.
    pub fn prepare_sequential(
        context: ProviderPlanningContext<'_>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) -> Self {
        let boundary_reaching = context.typed.boundary_reaching_traits();
        let applied_roots = context
            .typed
            .applied_boundary_trait_roots(&boundary_reaching);
        let signatures = Arc::new(
            super::signatures::PreparedBoundarySignatures::prepare_with_roots_mode(
                context.typed,
                &applied_roots,
                false,
            ),
        );
        let mut catalog = Self::assemble(
            context,
            Arc::clone(&signatures),
            &applied_roots,
            &boundary_reaching,
            exact_toolchain_sources,
            false,
        );
        catalog.signatures = signatures;
        catalog
    }

    /// Prepare a service catalog reusing already-prepared boundary signatures.
    pub fn prepare_with_signatures(
        context: ProviderPlanningContext<'_>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        signatures: Arc<super::signatures::PreparedBoundarySignatures>,
        parallel: bool,
    ) -> Self {
        let boundary_reaching = context.typed.boundary_reaching_traits();
        let applied_roots = context
            .typed
            .applied_boundary_trait_roots(&boundary_reaching);
        Self::assemble(
            context,
            signatures,
            &applied_roots,
            &boundary_reaching,
            exact_toolchain_sources,
            parallel,
        )
    }

    /// Prepare a service catalog containing only the boundary service scopes
    /// demanded by a module's service namespace, without walking the whole
    /// program for unrelated boundary traits or application occurrences.
    pub fn prepare_for_service_scopes(
        context: ProviderPlanningContext<'_>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        scopes: &[AppliedTraitScope<'_>],
        signatures: Arc<super::signatures::PreparedBoundarySignatures>,
    ) -> Self {
        let program = context.typed;
        let mut catalog = Self {
            owner_identity: program.identity.get(),
            owner_address: std::ptr::from_ref(program) as usize,
            scope: context.scope,
            exact_toolchain_sources: exact_toolchain_sources.into(),
            records: Arena::new(),
            origin_index: OriginIndex::default(),
            requirements: Arena::new(),
            arguments: Arena::new(),
            signatures,
        };
        for scope in scopes {
            if !scope.declaration.is_boundary || !context.contains(scope.declaration.symbol) {
                continue;
            }
            let schema = ProviderSchemaDeclaration::BoundaryTrait(scope.declaration.symbol);
            if scope.is_abstract_projection_equivalent(program) {
                let origin = ServiceOrigin::Declaration(schema);
                if !catalog.has_origin(origin) {
                    catalog.retain(
                        context,
                        exact_toolchain_sources,
                        origin,
                        schema,
                        projection::from_typed(context, scope.declaration),
                        &[],
                    );
                }
                continue;
            }
            if let Some(canonical_id) = scope.canonical_service_application_identity(program)
                && scope.portable_application_identity(program) != Some(canonical_id)
            {
                let service_origin = ServiceOrigin::ServiceApplication {
                    declaration: scope.declaration.symbol,
                    application: canonical_id,
                };
                if !catalog.has_origin(service_origin) {
                    catalog.retain(
                        context,
                        exact_toolchain_sources,
                        service_origin,
                        schema,
                        projection::from_typed_service_application(context, scope.clone()),
                        &[],
                    );
                }
            } else {
                let origin = ServiceOrigin::Application {
                    declaration: scope.declaration.symbol,
                    argument_owner: scope.argument_owner,
                    application: scope.application_identity(program).unwrap_or_default(),
                };
                if !catalog.has_origin(origin) {
                    catalog.retain(
                        context,
                        exact_toolchain_sources,
                        origin,
                        schema,
                        projection::from_typed_application(context, scope.clone()),
                        &[],
                    );
                }
            }
        }
        catalog
    }

    /// Compute the exact requirement symbols for a single declared boundary
    /// trait without assembling records for unrelated traits.
    pub fn boundary_trait_exact_requirements(
        context: ProviderPlanningContext<'_>,
        symbol: SymbolHandle,
    ) -> Option<Result<Vec<SymbolHandle>, Diagnostic>> {
        let declaration = context.typed.trait_definition_by_symbol(symbol)?;
        if !declaration.is_boundary || !context.contains(declaration.symbol) {
            return None;
        }
        let projected = projection::from_typed(context, declaration).ok()?;
        Some(projected.validate_correspondence().map(|()| {
            projected
                .requirements
                .into_iter()
                .map(|requirement| requirement.symbol)
                .collect()
        }))
    }

    fn assemble(
        context: ProviderPlanningContext<'_>,
        signatures: Arc<super::signatures::PreparedBoundarySignatures>,
        applied_roots: &[AppliedTraitScope<'_>],
        boundary_reaching: &crate::storage::HandleSet<symbols::Symbol>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        parallel: bool,
    ) -> Self {
        let program = context.typed;
        let mut catalog = Self {
            owner_identity: program.identity.get(),
            owner_address: std::ptr::from_ref(program) as usize,
            scope: context.scope,
            exact_toolchain_sources: exact_toolchain_sources.into(),
            records: Arena::new(),
            origin_index: OriginIndex::default(),
            requirements: Arena::new(),
            arguments: Arena::new(),
            signatures,
        };
        let declared_boundary_traits: Vec<_> = program
            .traits()
            .iter()
            .filter(|declaration| declaration.is_boundary && context.contains(declaration.symbol))
            .collect();
        let mut boundary_trait_declarations: Vec<(SymbolHandle, Handle<ServiceRecord>)> =
            Vec::with_capacity(declared_boundary_traits.len());
        if parallel && declared_boundary_traits.len() >= 4 {
            use worker_budget::prelude::*;
            let projected: Vec<_> = declared_boundary_traits
                .par_iter()
                .map(|declaration| {
                    let schema = ProviderSchemaDeclaration::BoundaryTrait(declaration.symbol);
                    (
                        declaration.symbol,
                        prepare_retained_record(
                            context,
                            exact_toolchain_sources,
                            ServiceOrigin::Declaration(schema),
                            schema,
                            projection::from_typed(context, declaration),
                        ),
                    )
                })
                .collect();
            for (symbol, prepared) in projected {
                let handle = catalog.commit_prepared_record(prepared, &[]);
                boundary_trait_declarations.push((symbol, handle));
            }
        } else {
            for declaration in declared_boundary_traits {
                let schema = ProviderSchemaDeclaration::BoundaryTrait(declaration.symbol);
                let handle = catalog.retain(
                    context,
                    exact_toolchain_sources,
                    ServiceOrigin::Declaration(schema),
                    schema,
                    projection::from_typed(context, declaration),
                    &[],
                );
                boundary_trait_declarations.push((declaration.symbol, handle));
            }
        }
        if boundary_trait_declarations.len() > 1
            && !boundary_trait_declarations.windows(2).all(|pair| {
                (pair[0].0.arena_index(), pair[0].0.generation())
                    < (pair[1].0.arena_index(), pair[1].0.generation())
            })
        {
            boundary_trait_declarations.sort_by_key(|&(s, _)| (s.arena_index(), s.generation()));
            let mut write = 0usize;
            for read in 0..boundary_trait_declarations.len() {
                let entry = boundary_trait_declarations[read];
                if write > 0 && boundary_trait_declarations[write - 1].0 == entry.0 {
                    boundary_trait_declarations[write - 1].1 = entry.1;
                } else {
                    boundary_trait_declarations[write] = entry;
                    write += 1;
                }
            }
            boundary_trait_declarations.truncate(write);
        }

        enum PendingAppliedRecord<'program> {
            CloneAbstract {
                origin: ServiceOrigin,
                declared: Handle<ServiceRecord>,
            },
            Project {
                origin: ServiceOrigin,
                schema: ProviderSchemaDeclaration,
                scope: AppliedTraitScope<'program>,
                service_application: bool,
            },
        }
        let mut pending_applied: Vec<PendingAppliedRecord<'_>> = Vec::new();
        let mut queued_origins =
            std::collections::HashSet::<ServiceOrigin, arena::BuildIndexHasher>::default();
        let origin_is_deduped = |origin: ServiceOrigin| !matches!(origin, ServiceOrigin::Application { application, .. } if !application.is_valid());
        for root in applied_roots {
            root.visit(program, &mut |scope| {
                if !scope.declaration.is_boundary || !context.contains(scope.declaration.symbol) {
                    return;
                }
                let schema = ProviderSchemaDeclaration::BoundaryTrait(scope.declaration.symbol);
                let origin = ServiceOrigin::Application {
                    declaration: scope.declaration.symbol,
                    argument_owner: scope.argument_owner,
                    application: scope.application_identity(program).unwrap_or_default(),
                };
                if catalog.has_origin(origin)
                    || (origin_is_deduped(origin) && !queued_origins.insert(origin))
                {
                    return;
                }
                if scope.is_abstract_projection_equivalent(program)
                    && let Some(declared) = lookup_boundary_declaration(
                        &boundary_trait_declarations,
                        scope.declaration.symbol,
                    )
                {
                    pending_applied.push(PendingAppliedRecord::CloneAbstract { origin, declared });
                    return;
                }
                let service_origin = scope
                    .canonical_service_application_identity(program)
                    .filter(|&canonical_id| {
                        scope.portable_application_identity(program) != Some(canonical_id)
                    })
                    .map(|canonical_id| ServiceOrigin::ServiceApplication {
                        declaration: scope.declaration.symbol,
                        application: canonical_id,
                    })
                    .filter(|&service_origin| {
                        !catalog.has_origin(service_origin) && queued_origins.insert(service_origin)
                    });
                pending_applied.push(PendingAppliedRecord::Project {
                    origin,
                    schema,
                    scope: scope.clone(),
                    service_application: false,
                });
                if let Some(service_origin) = service_origin {
                    pending_applied.push(PendingAppliedRecord::Project {
                        origin: service_origin,
                        schema,
                        scope: scope.clone(),
                        service_application: true,
                    });
                }
            });
        }
        let project_count = pending_applied
            .iter()
            .filter(|item| matches!(item, PendingAppliedRecord::Project { .. }))
            .count();
        if parallel && project_count >= 4 {
            use worker_budget::prelude::*;
            enum ResolvedAppliedRecord {
                CloneAbstract {
                    origin: ServiceOrigin,
                    declared: Handle<ServiceRecord>,
                },
                Prepared(PreparedRetainedRecord),
            }
            let resolved: Vec<_> = pending_applied
                .into_par_iter()
                .map(|item| match item {
                    PendingAppliedRecord::CloneAbstract { origin, declared } => {
                        ResolvedAppliedRecord::CloneAbstract { origin, declared }
                    }
                    PendingAppliedRecord::Project {
                        origin,
                        schema,
                        scope,
                        service_application,
                    } => {
                        let projected = if service_application {
                            projection::from_typed_service_application(context, scope)
                        } else {
                            projection::from_typed_application(context, scope)
                        };
                        ResolvedAppliedRecord::Prepared(prepare_retained_record(
                            context,
                            exact_toolchain_sources,
                            origin,
                            schema,
                            projected,
                        ))
                    }
                })
                .collect();
            for item in resolved {
                match item {
                    ResolvedAppliedRecord::CloneAbstract { origin, declared } => {
                        catalog.clone_projected_record(origin, declared, &[]);
                    }
                    ResolvedAppliedRecord::Prepared(prepared) => {
                        catalog.commit_prepared_record(prepared, &[]);
                    }
                }
            }
        } else {
            for item in pending_applied {
                match item {
                    PendingAppliedRecord::CloneAbstract { origin, declared } => {
                        catalog.clone_projected_record(origin, declared, &[]);
                    }
                    PendingAppliedRecord::Project {
                        origin,
                        schema,
                        scope,
                        service_application,
                    } => {
                        let projected = if service_application {
                            projection::from_typed_service_application(context, scope)
                        } else {
                            projection::from_typed_application(context, scope)
                        };
                        catalog.retain(
                            context,
                            exact_toolchain_sources,
                            origin,
                            schema,
                            projected,
                            &[],
                        );
                    }
                }
            }
        }

        for declaration in program.conformances().iter().filter(|declaration| {
            boundary_reaching.contains(&declaration.trait_symbol)
                && context.contains(declaration.symbol)
        }) {
            catalog.retain_named(
                context,
                exact_toolchain_sources,
                &boundary_trait_declarations,
                declaration.symbol,
                Handle::default(),
                AppliedTraitScope::from_conformance(program, declaration),
                program.type_reference_handles(declaration.arguments),
            );
        }
        for (capture, application) in program.captured_machine_applications.iter() {
            let Some(declaration) = program
                .conformance_by_symbol(application.conformance_application.declaration)
                .filter(|declaration| {
                    boundary_reaching.contains(&declaration.trait_symbol)
                        && context.contains(declaration.symbol)
                })
            else {
                continue;
            };
            catalog.retain_named(
                context,
                exact_toolchain_sources,
                &boundary_trait_declarations,
                declaration.symbol,
                capture,
                application
                    .conformance_application
                    .trait_scope
                    .scope(program),
                program.type_reference_handles(declaration.arguments),
            );
        }

        for operator in program
            .operators()
            .iter()
            .filter(|operator| operator.is_boundary && context.contains(operator.symbol))
        {
            let schema = ProviderSchemaDeclaration::BoundaryOperator(operator.symbol);
            catalog.retain(
                context,
                exact_toolchain_sources,
                ServiceOrigin::Declaration(schema),
                schema,
                projection::from_typed_operator(context, operator),
                &[],
            );
        }
        for machine in program.machines().iter().filter(|machine| {
            context.contains(machine.symbol)
                && machine.supply_mode
                    == source_declarations::MachineSupplyMode::TopLevelRequirement
                && !machine.body_is_present
        }) {
            let schema = ProviderSchemaDeclaration::BoundaryRequirement(machine.symbol);
            catalog.retain(
                context,
                exact_toolchain_sources,
                ServiceOrigin::Declaration(schema),
                schema,
                projection::from_typed_boundary_requirement(context, machine),
                &[],
            );
        }
        catalog.retain_sealed(context, exact_toolchain_sources);
        catalog
    }

    pub fn declared_traits(&self) -> impl Iterator<Item = PreparedServiceDeclaration<'_>> {
        self.records
            .iter()
            .filter(|(_, record)| {
                matches!(
                    record.origin,
                    ServiceOrigin::Declaration(ProviderSchemaDeclaration::BoundaryTrait(_))
                )
            })
            .map(move |(_, record)| PreparedServiceDeclaration {
                schema: record.schema,
                package: record.package,
                path: &record.path,
                nominal_identity: &record.nominal_identity,
                surface: self.required_surface(record),
            })
    }

    pub fn bind<'catalog>(
        self: &'catalog Arc<Self>,
        context: ProviderPlanningContext<'catalog>,
    ) -> Result<ServiceCatalog<'catalog>, Diagnostic> {
        if self.owner_identity != context.typed.identity.get()
            || self.owner_address != std::ptr::from_ref(context.typed) as usize
            || self.scope != context.scope
        {
            return Err(Diagnostic::error(
                "service catalog belongs to another source snapshot or dependency purpose",
            )
            .with_refusal_kind(TypingRefusalKind::ServiceCatalogOwnerMismatch));
        }
        Ok(ServiceCatalog {
            context,
            catalog: self,
        })
    }

    fn record(&self, origin: ServiceOrigin) -> Handle<ServiceRecord> {
        self.origin_index.get(origin).flatten().unwrap_or_default()
    }

    fn lookup(&self, origin: ServiceOrigin) -> Option<PreparedServiceSurface<'_>> {
        self.view(self.records.get(self.record(origin)))
    }
}

impl<'catalog> ServiceCatalog<'catalog> {
    pub fn signatures(self) -> &'catalog super::signatures::PreparedBoundarySignatures {
        &self.catalog.signatures
    }

    pub fn context(self) -> ProviderPlanningContext<'catalog> {
        self.context
    }

    /// The issued registry used to construct this catalog's exact source identities.
    pub fn exact_toolchain_sources(self) -> &'catalog [(source_text::SourceId, [u8; 32])] {
        &self.catalog.exact_toolchain_sources
    }

    pub fn declaration(
        self,
        schema: ProviderSchemaDeclaration,
    ) -> Option<PreparedServiceSurface<'catalog>> {
        self.catalog.lookup(ServiceOrigin::Declaration(schema))
    }

    pub fn retain_application(
        self,
        scope: AppliedTraitScope<'_>,
    ) -> Option<RetainedServiceSurface> {
        let origin = ServiceOrigin::Application {
            declaration: scope.declaration.symbol,
            argument_owner: scope.argument_owner,
            application: scope.application_identity(self.context.typed)?,
        };
        let record = self.catalog.record(origin);
        self.catalog.view(self.catalog.records.get(record))?;
        Some(RetainedServiceSurface {
            catalog: Arc::clone(self.catalog),
            record,
        })
    }

    /// Join a service namespace's exact applications in one catalog walk.
    /// Equivalent declaration/application views share the same surface;
    /// disagreement or missing source metadata cannot supply a schema.
    pub fn retain_service_applications(
        self,
        applications: &[(SymbolHandle, &str)],
    ) -> Result<Vec<RetainedServiceSurface>, Diagnostic> {
        if applications.is_empty() {
            return Ok(Vec::new());
        }
        let mut wanted = applications
            .iter()
            .enumerate()
            .map(|(position, (symbol, application))| {
                (
                    (symbol.arena_index(), symbol.generation(), *application),
                    position,
                )
            })
            .collect::<Vec<_>>();
        if wanted.len() > 1 && !wanted.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            wanted.sort_unstable_by(|left, right| left.0.cmp(&right.0));
            if wanted.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(Diagnostic::error(
                    "service namespace repeats an exact schema application",
                )
                .with_refusal_kind(TypingRefusalKind::ServiceCatalogInvalid));
            }
        }
        let mut retained = vec![None::<RetainedServiceSurface>; applications.len()];
        for (handle, record) in self.catalog.records.iter() {
            let Some(application) = record
                .declaration
                .as_ref()
                .and_then(|surface| surface.root_application_identity())
            else {
                continue;
            };
            let symbol = record.schema.symbol();
            let key = (symbol.arena_index(), symbol.generation(), application);
            let position = if wanted.len() == 1 {
                if wanted[0].0 != key {
                    continue;
                }
                0
            } else {
                let Ok(position) = wanted.binary_search_by(|candidate| candidate.0.cmp(&key))
                else {
                    continue;
                };
                position
            };
            let selected = wanted[position].1;
            let surface = self.catalog.required_surface(record)?;
            surface.exact_requirements()?;
            let nominal = surface.nominal_identity.as_ref().map_err(Clone::clone)?;
            if let Some(previous) = &retained[selected] {
                let previous = previous.surface()?;
                if previous.declaration != surface.declaration
                    || previous.nominal_identity.as_ref().map_err(Clone::clone)? != nominal
                {
                    return Err(Diagnostic::error(
                        "service application has conflicting complete source schemas",
                    )
                    .with_refusal_kind(TypingRefusalKind::ServiceCatalogInvalid));
                }
            } else {
                retained[selected] = Some(RetainedServiceSurface {
                    catalog: Arc::clone(self.catalog),
                    record: handle,
                });
            }
        }
        retained.into_iter().map(|surface| surface.ok_or_else(|| {
            Diagnostic::error("service namespace has no complete prepared schema for its exact application")
                .with_refusal_kind(TypingRefusalKind::ServiceCatalogInvalid)
        })).collect()
    }

    pub fn declared_traits(self) -> impl Iterator<Item = PreparedServiceDeclaration<'catalog>> {
        self.catalog.declared_traits()
    }
}

impl PreparedServiceCatalog {
    fn view<'catalog>(
        &'catalog self,
        record: &'catalog ServiceRecord,
    ) -> Option<PreparedServiceSurface<'catalog>> {
        Some(PreparedServiceSurface {
            schema: record.schema,
            argument_owner: record.argument_owner,
            package: record.package,
            path: &record.path,
            declaration: record.declaration.as_ref()?,
            nominal_identity: &record.nominal_identity,
            requirements: self.requirements.span_or_empty(record.requirements),
            boundary_arguments: self.arguments.span_or_empty(record.arguments),
            correspondence: &record.correspondence,
        })
    }

    fn required_surface<'catalog>(
        &'catalog self,
        record: &'catalog ServiceRecord,
    ) -> Result<PreparedServiceSurface<'catalog>, Diagnostic> {
        self.view(record).ok_or_else(|| {
            record
                .correspondence
                .as_ref()
                .err()
                .cloned()
                .unwrap_or_else(|| {
                    Diagnostic::error("retained service declaration lost its prepared surface")
                        .with_refusal_kind(TypingRefusalKind::ServiceCatalogInvalid)
                })
        })
    }

    fn has_origin(&self, origin: ServiceOrigin) -> bool {
        if matches!(origin, ServiceOrigin::Application { application, .. } if !application.is_valid())
        {
            return false;
        }
        self.origin_index.contains_key(origin)
    }

    fn insert_record(&mut self, record: ServiceRecord) -> Handle<ServiceRecord> {
        let origin = record.origin;
        let handle = self.records.insert(record);
        self.origin_index.insert_or_mark_ambiguous(origin, handle);
        handle
    }

    fn clone_projected_record(
        &mut self,
        origin: ServiceOrigin,
        source: Handle<ServiceRecord>,
        arguments: &[TypeReferenceHandle],
    ) -> Handle<ServiceRecord> {
        let base = self.records.get(source);
        let schema = base.schema;
        let argument_owner = base.argument_owner;
        let package = base.package;
        let path = base.path.clone();
        let nominal_identity = base.nominal_identity.clone();
        let declaration = base.declaration.clone();
        let requirements = base.requirements;
        let correspondence = base.correspondence.clone();
        let arguments = self.arguments.insert_many(arguments.iter().copied());
        self.insert_record(ServiceRecord {
            origin,
            schema,
            argument_owner,
            package,
            path,
            nominal_identity,
            declaration,
            requirements,
            arguments,
            correspondence,
        })
    }

    fn commit_prepared_record(
        &mut self,
        prepared: PreparedRetainedRecord,
        arguments: &[TypeReferenceHandle],
    ) -> Handle<ServiceRecord> {
        let mut record = prepared.record;
        record.arguments = self.arguments.insert_many(arguments.iter().copied());
        if !prepared.requirements.is_empty() {
            record.requirements = self.requirements.insert_many(prepared.requirements);
        }
        self.insert_record(record)
    }

    fn retain(
        &mut self,
        context: ProviderPlanningContext<'_>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        origin: ServiceOrigin,
        schema: ProviderSchemaDeclaration,
        projected: Result<ProjectedServiceSurface<'_>, Diagnostic>,
        arguments: &[TypeReferenceHandle],
    ) -> Handle<ServiceRecord> {
        let prepared =
            prepare_retained_record(context, exact_toolchain_sources, origin, schema, projected);
        self.commit_prepared_record(prepared, arguments)
    }

    #[allow(clippy::too_many_arguments)]
    fn retain_named<'program>(
        &mut self,
        context: ProviderPlanningContext<'program>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
        boundary_trait_declarations: &[(SymbolHandle, Handle<ServiceRecord>)],
        declaration: SymbolHandle,
        capture: Handle<crate::source_state::CapturedMachineApplication>,
        root: Option<AppliedTraitScope<'program>>,
        arguments: &[TypeReferenceHandle],
    ) {
        let Some(root) = root else {
            return;
        };
        let mut receivers = Vec::new();
        root.visit(context.typed, &mut |scope| {
            if scope.declaration.is_boundary
                && context.contains(scope.declaration.symbol)
                && !receivers.contains(&scope.declaration.symbol)
            {
                receivers.push(scope.declaration.symbol);
            }
        });
        for receiver in receivers {
            let schema = ProviderSchemaDeclaration::BoundaryTrait(receiver);
            let origin = ServiceOrigin::Named {
                declaration,
                capture,
                receiver,
            };
            let scope = root.declaring_scope(context.typed, receiver);
            if let Some(scope) = &scope
                && scope.is_abstract_projection_equivalent(context.typed)
                && let Some(declared) =
                    lookup_boundary_declaration(boundary_trait_declarations, receiver)
            {
                self.clone_projected_record(origin, declared, arguments);
                continue;
            }
            let projected = scope
                .ok_or_else(|| {
                    projection::projection_failure(
                        context.typed,
                        receiver,
                        "the named application has no exact declaring scope",
                    )
                })
                .and_then(|scope| projection::from_typed_application(context, scope));
            self.retain(
                context,
                exact_toolchain_sources,
                origin,
                schema,
                projected,
                arguments,
            );
        }
    }

    fn retain_sealed(
        &mut self,
        context: ProviderPlanningContext<'_>,
        exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    ) {
        let program = context.typed;
        if program.access_view_plans.is_empty() {
            return;
        }
        let mut symbols = Vec::new();
        for view in &program.access_view_plans {
            for field in &view.fields {
                for target in &field.accessor_targets {
                    symbols.push(target.machine_symbol);
                    symbols.push(target.state_symbol);
                }
            }
        }
        if symbols.len() > 1
            && !symbols.windows(2).all(|pair| {
                (pair[0].arena_index(), pair[0].generation())
                    < (pair[1].arena_index(), pair[1].generation())
            })
        {
            symbols.sort_unstable_by_key(|symbol| (symbol.arena_index(), symbol.generation()));
            symbols.dedup();
        }
        for symbol in symbols {
            let declaration =
                ScalarAccessorDeclaration::authenticate(program, symbol).map(|declaration| {
                    declaration.filter(|declaration| context.contains(declaration.machine()))
                });
            if let Ok(Some(declaration)) = &declaration {
                let schema = ProviderSchemaDeclaration::SealedAccessor(declaration.machine());
                if !self.has_origin(ServiceOrigin::Declaration(schema)) {
                    let projected = program
                        .machine(declaration.machine())
                        .ok_or_else(|| {
                            projection::projection_failure(
                                program,
                                schema.symbol(),
                                "the sealed accessor has no source machine",
                            )
                        })
                        .and_then(|machine| {
                            projection::project_boundary_machine_schema(context, machine, schema)
                        });
                    self.retain(
                        context,
                        exact_toolchain_sources,
                        ServiceOrigin::Declaration(schema),
                        schema,
                        projected,
                        &[],
                    );
                }
            }
        }
    }
}

struct PreparedRetainedRecord {
    record: ServiceRecord,
    requirements: Vec<PreparedServiceRequirement>,
}

fn prepare_retained_record(
    context: ProviderPlanningContext<'_>,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
    origin: ServiceOrigin,
    schema: ProviderSchemaDeclaration,
    projected: Result<ProjectedServiceSurface<'_>, Diagnostic>,
) -> PreparedRetainedRecord {
    let mut record = ServiceRecord {
        origin,
        schema,
        package: context
            .typed
            .symbols
            .symbol_package_identity(schema.symbol()),
        path: context.typed.symbols.display_path(schema.symbol(), "::"),
        nominal_identity: exact_identity(context.typed, schema.symbol(), exact_toolchain_sources),
        ..ServiceRecord::default()
    };
    let projected = match projected {
        Ok(projected) => projected,
        Err(diagnostic) => {
            record.correspondence = Err(diagnostic);
            return PreparedRetainedRecord {
                record,
                requirements: Vec::new(),
            };
        }
    };
    record.correspondence = projected.validate_correspondence();
    record.argument_owner = projected.argument_owner;
    let requirements = projected
        .requirements
        .into_iter()
        .map(|source| PreparedServiceRequirement {
            nominal_identity: exact_identity(context.typed, source.symbol, exact_toolchain_sources),
            source,
        })
        .collect();
    record.declaration = Some(projected.declaration);
    PreparedRetainedRecord {
        record,
        requirements,
    }
}

pub fn exact_identity(
    typed: &crate::source_state::TypedTrees,
    symbol: SymbolHandle,
    sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<String, Diagnostic> {
    typed
        .exact_owner_nominal_identity(symbol, sources)
        .and_then(|identity| typed.type_identity_text(identity))
        .ok_or_else(missing_declaration_owner)
}

fn missing_declaration_owner() -> Diagnostic {
    Diagnostic::error("service declaration has no exact package or toolchain owner")
        .with_refusal_kind(TypingRefusalKind::ServiceCatalogInvalid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::TypedTrees;
    use crate::source_state::trait_definition::{TraitDefinition, TraitRequirement};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn boundary_reaching_traits_closes_transitively_and_excludes_ordinary_traits() {
        let mut symbols = SymbolTableBuilder::default();
        let root_boundary =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("RootBoundary"));
        let mid_refines =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("MidRefines"));
        let top_requires =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("TopRequires"));
        let ordinary_parent =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("OrdinaryParent"));
        let ordinary_child =
            symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("OrdinaryChild"));

        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let requires_mid = program
            .tables
            .trait_requirements
            .insert_many([TraitRequirement {
                symbol: mid_refines,
                ..Default::default()
            }]);
        let requires_ordinary = program
            .tables
            .trait_requirements
            .insert_many([TraitRequirement {
                symbol: ordinary_parent,
                ..Default::default()
            }]);
        program.push_trait_definition(TraitDefinition {
            symbol: root_boundary,
            is_boundary: true,
            ..Default::default()
        });
        program.push_trait_definition(TraitDefinition {
            symbol: mid_refines,
            refines: Some(TraitRequirement {
                symbol: root_boundary,
                ..Default::default()
            }),
            ..Default::default()
        });
        program.push_trait_definition(TraitDefinition {
            symbol: top_requires,
            requires: requires_mid,
            ..Default::default()
        });
        program.push_trait_definition(TraitDefinition {
            symbol: ordinary_parent,
            ..Default::default()
        });
        program.push_trait_definition(TraitDefinition {
            symbol: ordinary_child,
            requires: requires_ordinary,
            ..Default::default()
        });

        let reaching = program.boundary_reaching_traits();
        assert!(reaching.contains(&root_boundary));
        assert!(reaching.contains(&mid_refines));
        assert!(reaching.contains(&top_requires));
        assert!(!reaching.contains(&ordinary_parent));
        assert!(!reaching.contains(&ordinary_child));

        let roots = program.applied_boundary_trait_roots(&reaching);
        let root_symbols: Vec<_> = roots.iter().map(|scope| scope.declaration.symbol).collect();
        assert_eq!(root_symbols, vec![root_boundary, mid_refines, top_requires]);
    }

    #[test]
    fn parallel_and_sequential_service_catalogs_agree_across_boundary_traits() {
        let mut symbols = SymbolTableBuilder::default();
        let names = ["B0", "B1", "B2", "B3", "B4", "B5"];
        let trait_symbols: Vec<_> = names
            .iter()
            .map(|name| symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static(name)))
            .collect();
        let ordinary = symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("Ordinary"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        for &symbol in &trait_symbols {
            program.push_trait_definition(TraitDefinition {
                symbol,
                is_boundary: true,
                ..Default::default()
            });
        }
        program.push_trait_definition(TraitDefinition {
            symbol: ordinary,
            ..Default::default()
        });

        let context =
            ProviderPlanningContext::new(&program, source_provenance::DependencyScope::Product);
        let boundary_reaching = program.boundary_reaching_traits();
        let applied_roots = program.applied_boundary_trait_roots(&boundary_reaching);
        let sequential = PreparedServiceCatalog::prepare_sequential(context, &[]);
        let parallel_signatures = Arc::new(
            super::super::signatures::PreparedBoundarySignatures::prepare_with_roots_mode(
                &program,
                &applied_roots,
                true,
            ),
        );
        let parallel = PreparedServiceCatalog::assemble(
            context,
            parallel_signatures,
            &applied_roots,
            &boundary_reaching,
            &[],
            true,
        );
        let seq_paths: Vec<_> = sequential
            .declared_traits()
            .map(|decl| (decl.schema.symbol(), decl.path.to_owned()))
            .collect();
        let par_paths: Vec<_> = parallel
            .declared_traits()
            .map(|decl| (decl.schema.symbol(), decl.path.to_owned()))
            .collect();
        assert_eq!(seq_paths, par_paths);
        assert_eq!(seq_paths.len(), names.len());
        assert_eq!(
            sequential.signatures.declarations().count(),
            parallel.signatures.declarations().count()
        );
    }

    #[test]
    fn prepare_for_service_scopes_projects_only_selected_scopes_and_matches_full_catalog() {
        let mut symbols = SymbolTableBuilder::default();
        let wanted = symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("Wanted"));
        let unused = symbols.insert_root(SymbolKind::Trait, SymbolNameRef::Static("Unused"));
        let mut program = TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        for symbol in [wanted, unused] {
            program.push_trait_definition(TraitDefinition {
                symbol,
                is_boundary: true,
                ..Default::default()
            });
        }
        let context =
            ProviderPlanningContext::new(&program, source_provenance::DependencyScope::Product);
        let full = Arc::new(PreparedServiceCatalog::prepare_sequential(context, &[]));
        let wanted_scope =
            AppliedTraitScope::abstract_scope(program.trait_definition_by_symbol(wanted).unwrap());
        let scoped = Arc::new(PreparedServiceCatalog::prepare_for_service_scopes(
            context,
            &[],
            &[wanted_scope],
            Arc::new(super::super::signatures::PreparedBoundarySignatures::empty()),
        ));

        let scoped_traits: Vec<_> = scoped
            .declared_traits()
            .map(|decl| decl.schema.symbol())
            .collect();
        assert_eq!(scoped_traits, vec![wanted]);

        let full_bound = full.bind(context).unwrap();
        let scoped_bound = scoped.bind(context).unwrap();
        let full_surface = full_bound
            .declaration(ProviderSchemaDeclaration::BoundaryTrait(wanted))
            .unwrap();
        let scoped_surface = scoped_bound
            .declaration(ProviderSchemaDeclaration::BoundaryTrait(wanted))
            .unwrap();
        assert_eq!(full_surface.declaration, scoped_surface.declaration);
        assert_eq!(
            full_surface.exact_requirements().unwrap(),
            PreparedServiceCatalog::boundary_trait_exact_requirements(context, wanted)
                .unwrap()
                .unwrap()
        );
        assert!(
            scoped_bound
                .declaration(ProviderSchemaDeclaration::BoundaryTrait(unused))
                .is_none()
        );
    }
}
