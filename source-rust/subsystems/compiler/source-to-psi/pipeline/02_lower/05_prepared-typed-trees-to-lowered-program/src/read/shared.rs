//! Program-wide indices shared across the closure, conformance witnesses, and
//! generic check forms of one typed program.

use crate::source_state::TypedTrees;
use symbols::SymbolHandle;

/// What every elaboration of one typed program reads in common. A
/// compilation, or a public entry point, prepares it once and lends it to
/// the closure, each conformance witness and each generic form it reads, so
/// none of them derives it again.
pub(crate) type SharedReading = std::sync::Arc<SharedProgram>;
pub(crate) fn shared_reading(typed: &TypedTrees) -> SharedReading {
    std::sync::Arc::new(SharedProgram {
        incomplete_scopes: {
            use crate::source_state::machine::MachineBodyStatus;
            let mut incomplete_scopes = arena::HandleKeyMap::<SymbolHandle, _>::default();
            for machine in typed.machines().iter() {
                if machine.body_status != MachineBodyStatus::Deferred {
                    continue;
                }
                let mut scope = typed.symbols.get(machine.symbol).parent;
                while let Some(enclosing) = typed.machine_by_symbol(scope) {
                    if incomplete_scopes.insert(scope, ()).is_some() {
                        break;
                    }
                    scope = typed.symbols.get(enclosing.symbol).parent;
                }
            }
            incomplete_scopes
        },
        layout_plans: {
            let mut plans: Vec<_> = typed
                .plan_laid_layouts
                .iter()
                .enumerate()
                .filter(|(_, plan)| plan.application.is_valid())
                .map(|(index, plan)| (typed.normalized_type_identity(plan.application), index))
                .collect();
            plans.sort_unstable();
            plans
        },
        captures: crate::source_state::NamedConformanceCaptureIndex::new(typed),
        exact_toolchain_sources: Default::default(),
        calling_catalogs: Default::default(),
        service_declaration_commitments: Default::default(),
        sealed_collections: Default::default(),
        declaration_references: Default::default(),
        width_parameter_types: Default::default(),
    })
}

pub(crate) type WidthParameterTypes = arena::HandleKeyMap<
    (semantic_vocabulary::IntegerSign, symbols::SymbolHandle),
    crate::source_state::types::TypeReferenceHandle,
>;

pub(crate) struct SharedProgram {
    /// Plain integer source types indexed by the declaration that supplies
    /// the width. Each generic reading uses its own machine/value bindings.
    pub(crate) width_parameter_types: std::sync::OnceLock<WidthParameterTypes>,
    pub(crate) incomplete_scopes: arena::HandleKeyMap<SymbolHandle, ()>,
    pub(crate) layout_plans: Vec<(
        crate::source_state::type_identity::NormalizedTypeIdentity,
        usize,
    )>,
    pub(crate) captures: crate::source_state::NamedConformanceCaptureIndex,
    exact_toolchain_sources:
        std::sync::OnceLock<Result<Vec<(source_text::SourceId, [u8; 32])>, String>>,
    /// The service catalog that supplies boundary calling ABIs, one slot per
    /// dependency purpose (`Product`, `Build`). The catalog depends only on
    /// the typed program and that purpose, so the first reading that asks for
    /// boundary metadata prepares it and every later reading of the same
    /// program and purpose borrows the same one.
    calling_catalogs: [std::sync::OnceLock<CallingCatalog>; 2],
    /// Commitment digests for boundary service traits, computed once per
    /// owning trait symbol and reused across boundary methods and witnesses.
    service_declaration_commitments: std::sync::Mutex<
        arena::HandleKeyMap<SymbolHandle, Result<[u8; 32], diagnostics::Diagnostic>>,
    >,
    /// Authenticated `core::indexing` collection primitive declarations,
    /// indexed once per dependency scope (`Product`, `Build`) instead of
    /// scanning every machine on each array/byte indexing operation.
    sealed_collections: [std::sync::OnceLock<SealedCollectionCatalog>; 2],
    /// Which declarations refer to each symbol. The closure and every
    /// conformance witness check their private helpers' input boundary
    /// against the same program (`Program::private_input_contracts`), so the
    /// first reading that asks walks the program and the rest borrow it.
    declaration_references: std::sync::OnceLock<crate::declare::references::DeclarationReferences>,
}

type CallingCatalog = Result<
    std::sync::Arc<crate::source_state::service_declarations::PreparedServiceCatalog>,
    String,
>;

type SealedCollectionCatalog = arena::HandleKeyMap<
    language_core::sealed_intrinsics::CollectionPrimitive,
    Result<SymbolHandle, &'static str>,
>;

impl SharedProgram {
    pub(crate) fn exact_toolchain_sources(
        &self,
        typed: &TypedTrees,
    ) -> Result<&[(source_text::SourceId, [u8; 32])], &str> {
        self.exact_toolchain_sources
            .get_or_init(|| {
                typed
                    .symbols
                    .toolchain_source_identities()
                    .map(<[(source_text::SourceId, [u8; 32])]>::to_vec)
            })
            .as_deref()
            .map_err(String::as_str)
    }

    pub(crate) fn calling_catalog(
        &self,
        typed: &TypedTrees,
        purpose: source_provenance::DependencyScope,
    ) -> &CallingCatalog {
        let slot = match purpose {
            source_provenance::DependencyScope::Product => 0,
            source_provenance::DependencyScope::Build => 1,
        };
        self.calling_catalogs[slot].get_or_init(|| {
            let context = crate::source_state::service_declarations::provider_declarations::ProviderPlanningContext::new(
                typed, purpose,
            );
            // This catalog supplies source signatures, not selection
            // authority. The coordinator authenticates the nominated handles
            // against its admitted source registry before constructing the
            // compilation.
            let sources = self.exact_toolchain_sources(typed).map_err(str::to_owned)?;
            Ok(std::sync::Arc::new(
                crate::source_state::service_declarations::PreparedServiceCatalog::prepare(
                    context, sources,
                ),
            ))
        })
    }

    /// Computes a boundary trait's v9 declaration commitment once per trait
    /// symbol, reusing an already-prepared service catalog when its scope
    /// matches the trait's own declaration scope.
    pub(crate) fn service_declaration_commitment(
        &self,
        typed: &TypedTrees,
        owner: &crate::source_state::trait_definition::TraitDefinition,
    ) -> Result<[u8; 32], diagnostics::Diagnostic> {
        {
            let guard = self
                .service_declaration_commitments
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Some(existing) = guard.get(&owner.symbol) {
                return existing.clone();
            }
        }
        let computed = (|| {
            let scope = crate::source_state::service_declarations::service_declaration_scope(
                typed,
                owner.symbol,
            )
            .map_err(|message| {
                diagnostics::Diagnostic::error(message)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::ServiceCatalogInvalid)
            })?;
            let slot = match scope {
                source_provenance::DependencyScope::Product => 0,
                source_provenance::DependencyScope::Build => 1,
            };
            if let Some(Ok(catalog)) = self.calling_catalogs[slot].get() {
                let context = crate::source_state::service_declarations::provider_declarations::ProviderPlanningContext::new(
                    typed, scope,
                );
                if let Ok(bound) = catalog.bind(context)
                    && let Some(surface) = bound.declaration(
                        crate::source_state::service_declarations::ProviderSchemaDeclaration::BoundaryTrait(
                            owner.symbol,
                        ),
                    )
                {
                    return Ok(surface.declaration.declaration_commitment());
                }
            }
            crate::source_state::service_declarations::service_declaration_commitment(typed, owner)
        })();
        let mut guard = self
            .service_declaration_commitments
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        guard
            .entry(owner.symbol)
            .or_insert_with(|| computed.clone())
            .clone()
    }

    pub(crate) fn sealed_collection_declaration(
        &self,
        typed: &TypedTrees,
        purpose: source_provenance::DependencyScope,
        primitive: language_core::sealed_intrinsics::CollectionPrimitive,
    ) -> Result<SymbolHandle, &'static str> {
        use language_core::sealed_intrinsics::{CompilerPrimitive, SealedIntrinsic};
        let slot = match purpose {
            source_provenance::DependencyScope::Product => 0,
            source_provenance::DependencyScope::Build => 1,
        };
        let catalog = self.sealed_collections[slot].get_or_init(|| {
            let mut entries = SealedCollectionCatalog::default();
            for machine in typed.machines() {
                // Specialized applications of a generic core indexing declaration
                // inherit `sealed_callable` from their template but do not carry
                // the generic template's schema binders.
                if typed
                    .executable_application_template(machine.symbol)
                    .ok()
                    .flatten()
                    .is_some()
                {
                    continue;
                }
                let Some(SealedIntrinsic::CompilerPrimitive(CompilerPrimitive::Collection(
                    declared_primitive,
                ))) = typed.sealed_callable(machine.symbol)
                else {
                    continue;
                };
                if typed
                    .symbols
                    .symbol_source_span(machine.symbol)
                    .and_then(|span| typed.symbols.source_file(span))
                    .is_some_and(|file| file.dependency_scope != purpose)
                {
                    continue;
                }
                if matches!(entries.get(&declared_primitive), Some(Err(_))) {
                    continue;
                }
                let outcome = match typed.compiler_primitive_schema(machine.symbol) {
                    Err(_) => Err("core indexing declaration has no complete authenticated schema"),
                    Ok(Some((CompilerPrimitive::Collection(checked), _))) => {
                        if checked != declared_primitive {
                            Err("core indexing declaration schema differs from its primitive")
                        } else if entries.contains_key(&declared_primitive) {
                            Err("core indexing operation has duplicate authenticated declarations")
                        } else {
                            Ok(machine.symbol)
                        }
                    }
                    Ok(_) => Err("core indexing declaration lost exact catalog custody"),
                };
                entries.insert(declared_primitive, outcome);
            }
            entries
        });
        match catalog.get(&primitive) {
            Some(result) => *result,
            None => {
                Err("core indexing operation has no authenticated declaration in core::indexing")
            }
        }
    }

    pub(crate) fn declaration_references(
        &self,
        typed: &TypedTrees,
    ) -> &crate::declare::references::DeclarationReferences {
        self.declaration_references
            .get_or_init(|| crate::declare::references::DeclarationReferences::new(typed))
    }

    /// How many purposes have prepared a calling catalog, for tests that pin
    /// one preparation per program and purpose.
    #[cfg(test)]
    pub(crate) fn prepared_calling_catalogs(&self) -> usize {
        self.calling_catalogs
            .iter()
            .filter(|slot| slot.get().is_some())
            .count()
    }
}
