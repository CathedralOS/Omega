//! Program-wide indices shared across the closure, conformance witnesses, and
//! generic check forms of one typed program.

use crate::source_state::TypedTrees;
use language_core::cpu_features::{CpuFeature, TargetCpuFeaturePolicies};
use symbols::SymbolHandle;

/// What every elaboration of one typed program reads in common. A
/// compilation, or a public entry point, prepares it once and lends it to
/// the closure, each conformance witness and each generic form it reads, so
/// none of them derives it again.
pub(crate) type SharedReading = std::sync::Arc<SharedProgram>;
#[cfg(any(test, feature = "test-support"))]
pub(crate) fn shared_reading(typed: &TypedTrees) -> SharedReading {
    shared_reading_with_cpu_policies(typed, &[])
}

pub(crate) fn shared_reading_with_cpu_policies(
    typed: &TypedTrees,
    cpu_feature_policies: &[Option<TargetCpuFeaturePolicies>],
) -> SharedReading {
    std::sync::Arc::new(SharedProgram {
        cpu_feature_policies: cpu_feature_policies.to_vec(),
        incomplete_scopes: {
            use crate::source_state::machine::MachineBodyStatus;
            let mut entries = Vec::new();
            for machine in typed.machines().iter() {
                if machine.body_status != MachineBodyStatus::Deferred {
                    continue;
                }
                let mut scope = typed.symbols.get(machine.symbol).parent;
                while let Some(enclosing) = typed.machine_by_symbol(scope) {
                    let key = (scope.arena_index(), scope.generation());
                    match entries.binary_search(&key) {
                        Ok(_) => break,
                        Err(index) => entries.insert(index, key),
                    }
                    scope = typed.symbols.get(enclosing.symbol).parent;
                }
            }
            IncompleteScopes(entries)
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
        width_parameter_types: Default::default(),
    })
}

pub(crate) struct IncompleteScopes(Vec<(u32, u32)>);

impl IncompleteScopes {
    pub(crate) fn contains_key(&self, symbol: &SymbolHandle) -> bool {
        self.0
            .binary_search(&(symbol.arena_index(), symbol.generation()))
            .is_ok()
    }
}

type WidthParameterKey = (semantic_vocabulary::IntegerSign, (u32, u32));

#[derive(Default)]
pub(crate) struct WidthParameterTypes {
    entries: Vec<(
        WidthParameterKey,
        crate::source_state::types::TypeReferenceHandle,
    )>,
}

pub(crate) struct WidthParameterEntry<'a> {
    table: &'a mut WidthParameterTypes,
    key: WidthParameterKey,
    position: Result<usize, usize>,
}

impl<'a> WidthParameterEntry<'a> {
    pub(crate) fn or_insert(
        self,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> &'a mut crate::source_state::types::TypeReferenceHandle {
        match self.position {
            Ok(index) => &mut self.table.entries[index].1,
            Err(index) => {
                self.table.entries.insert(index, (self.key, reference));
                &mut self.table.entries[index].1
            }
        }
    }
}

impl WidthParameterTypes {
    fn key(sign: semantic_vocabulary::IntegerSign, symbol: SymbolHandle) -> WidthParameterKey {
        (sign, (symbol.arena_index(), symbol.generation()))
    }

    pub(crate) fn entry(
        &mut self,
        (sign, symbol): (semantic_vocabulary::IntegerSign, SymbolHandle),
    ) -> WidthParameterEntry<'_> {
        let key = Self::key(sign, symbol);
        let position = self
            .entries
            .binary_search_by_key(&key, |(existing, _)| *existing);
        WidthParameterEntry {
            table: self,
            key,
            position,
        }
    }

    pub(crate) fn get(
        &self,
        (sign, symbol): &(semantic_vocabulary::IntegerSign, SymbolHandle),
    ) -> Option<&crate::source_state::types::TypeReferenceHandle> {
        let key = Self::key(*sign, *symbol);
        self.entries
            .binary_search_by_key(&key, |(existing, _)| *existing)
            .ok()
            .map(|index| &self.entries[index].1)
    }
}

pub(crate) struct SharedProgram {
    cpu_feature_policies: Vec<Option<TargetCpuFeaturePolicies>>,
    /// Plain integer source types indexed by the declaration that supplies
    /// the width. Each generic reading uses its own machine/value bindings.
    pub(crate) width_parameter_types: std::sync::OnceLock<WidthParameterTypes>,
    pub(crate) incomplete_scopes: IncompleteScopes,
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
    service_declaration_commitments:
        std::sync::Mutex<Vec<((u32, u32), Result<[u8; 32], diagnostics::Diagnostic>)>>,
    /// Authenticated `core::indexing` collection primitive declarations,
    /// indexed once per dependency scope (`Product`, `Build`) instead of
    /// scanning every machine on each array/byte indexing operation.
    sealed_collections: [std::sync::OnceLock<SealedCollectionCatalog>; 2],
}

type CallingCatalog = Result<
    std::sync::Arc<crate::source_state::service_declarations::PreparedServiceCatalog>,
    String,
>;

type SealedCollectionCatalog = Vec<(
    language_core::sealed_intrinsics::CollectionPrimitive,
    Result<SymbolHandle, &'static str>,
)>;

impl SharedProgram {
    pub(crate) fn packed_obligations(
        &self,
        primitive: language_core::sealed_intrinsics::PackedIntegerPrimitive,
    ) -> Vec<(CpuFeature, language_core::cpu_features::CpuFeaturePolicy)> {
        use language_core::cpu_features::{
            Aarch64FeatureSet, CpuFeaturePolicy, X86FeatureSet, packed_primitive_features,
        };
        let required = packed_primitive_features(primitive);
        let mut obligations = Vec::new();
        let mut include = |feature, policy| {
            if policy != CpuFeaturePolicy::Guaranteed && !obligations.contains(&(feature, policy)) {
                obligations.push((feature, policy));
            }
        };
        for row in self.cpu_feature_policies.iter().copied().flatten() {
            match row {
                TargetCpuFeaturePolicies::X86_64 { .. } => {
                    for feature in required.x86_64.iter().map(CpuFeature::X86_64) {
                        include(feature, row.policy(feature).expect("x86 requirement"));
                    }
                }
                TargetCpuFeaturePolicies::Aarch64 { .. } => {
                    for feature in required.aarch64.iter().map(CpuFeature::Aarch64) {
                        include(feature, row.policy(feature).expect("AArch64 requirement"));
                    }
                }
            }
        }
        if self.cpu_feature_policies.is_empty() || self.cpu_feature_policies.contains(&None) {
            for feature in required
                .x86_64
                .iter()
                .filter(|feature| !X86FeatureSet::BASELINE_X86_64.contains(*feature))
            {
                include(CpuFeature::X86_64(feature), CpuFeaturePolicy::Runtime);
            }
            for feature in required
                .aarch64
                .iter()
                .filter(|feature| !Aarch64FeatureSet::BASELINE_AARCH64.contains(*feature))
            {
                include(CpuFeature::Aarch64(feature), CpuFeaturePolicy::Runtime);
            }
        }
        obligations
    }

    pub(crate) fn folded_cpu_support(&self, feature: CpuFeature) -> Option<bool> {
        common_cpu_feature_value(&self.cpu_feature_policies, feature)
    }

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
        let owner_key = (owner.symbol.arena_index(), owner.symbol.generation());
        {
            let guard = self
                .service_declaration_commitments
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner);
            if let Ok(index) = guard.binary_search_by_key(&owner_key, |(existing, _)| *existing) {
                return guard[index].1.clone();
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
        match guard.binary_search_by_key(&owner_key, |(existing, _)| *existing) {
            Ok(index) => guard[index].1.clone(),
            Err(index) => {
                guard.insert(index, (owner_key, computed.clone()));
                computed
            }
        }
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
            let mut entries = SealedCollectionCatalog::new();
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
                let existing = entries
                    .iter()
                    .position(|(known, _)| *known == declared_primitive);
                if existing.is_some_and(|index| entries[index].1.is_err()) {
                    continue;
                }
                let outcome = match typed.compiler_primitive_schema(machine.symbol) {
                    Err(_) => Err("core indexing declaration has no complete authenticated schema"),
                    Ok(Some((CompilerPrimitive::Collection(checked), _))) => {
                        if checked != declared_primitive {
                            Err("core indexing declaration schema differs from its primitive")
                        } else if existing.is_some() {
                            Err("core indexing operation has duplicate authenticated declarations")
                        } else {
                            Ok(machine.symbol)
                        }
                    }
                    Ok(_) => Err("core indexing declaration lost exact catalog custody"),
                };
                match existing {
                    Some(index) => entries[index].1 = outcome,
                    None => entries.push((declared_primitive, outcome)),
                }
            }
            entries
        });
        match catalog
            .iter()
            .find(|(known, _)| *known == primitive)
            .map(|(_, result)| *result)
        {
            Some(result) => result,
            None => {
                Err("core indexing operation has no authenticated declaration in core::indexing")
            }
        }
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

/// Psi shared by several target entries can use a constant only when every
/// entry agrees on that exact observation.
fn static_target_cpu_feature_value(
    policy: TargetCpuFeaturePolicies,
    feature: CpuFeature,
) -> Option<bool> {
    match policy.policy(feature) {
        Some(language_core::cpu_features::CpuFeaturePolicy::Guaranteed) => Some(true),
        Some(language_core::cpu_features::CpuFeaturePolicy::Disabled) => Some(false),
        Some(language_core::cpu_features::CpuFeaturePolicy::Runtime) => None,
        // A target architecture never supports another architecture's ISA extensions.
        None => Some(false),
    }
}

fn common_cpu_feature_value(
    policies: &[Option<TargetCpuFeaturePolicies>],
    feature: CpuFeature,
) -> Option<bool> {
    let (first, remaining) = policies.split_first()?;
    let value = static_target_cpu_feature_value((*first)?, feature)?;
    remaining
        .iter()
        .all(|policy| {
            policy.and_then(|row| static_target_cpu_feature_value(row, feature)) == Some(value)
        })
        .then_some(value)
}

#[cfg(test)]
mod cpu_feature_tests {
    use super::common_cpu_feature_value;
    use language_core::cpu_features::{
        CpuFeature, TargetCpuFeaturePolicies, X86FeatureSet, X86TargetFeature,
    };

    #[test]
    fn cpu_queries_fold_only_when_the_active_targets_agree() {
        let feature = CpuFeature::X86_64(X86TargetFeature::Avx);
        let guaranteed = Some(TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::from_feature(X86TargetFeature::Avx2).with_implied(),
            disabled: X86FeatureSet::EMPTY,
        });
        let disabled = Some(TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::EMPTY,
            disabled: X86FeatureSet::from_feature(X86TargetFeature::Avx),
        });
        let runtime = Some(TargetCpuFeaturePolicies::X86_64 {
            guaranteed: X86FeatureSet::EMPTY,
            disabled: X86FeatureSet::EMPTY,
        });

        assert_eq!(common_cpu_feature_value(&[guaranteed], feature), Some(true));
        assert_eq!(common_cpu_feature_value(&[disabled], feature), Some(false));
        assert_eq!(common_cpu_feature_value(&[runtime], feature), None);
        assert_eq!(
            common_cpu_feature_value(&[guaranteed, disabled], feature),
            None
        );
        assert_eq!(common_cpu_feature_value(&[guaranteed, None], feature), None);

        let arm_pmull =
            CpuFeature::Aarch64(language_core::cpu_features::Aarch64TargetFeature::Pmull);
        let arm_neon = CpuFeature::Aarch64(language_core::cpu_features::Aarch64TargetFeature::Neon);
        let x86_sse2 = CpuFeature::X86_64(X86TargetFeature::Sse2);
        let arm_target = Some(TargetCpuFeaturePolicies::Aarch64 {
            guaranteed: language_core::cpu_features::Aarch64FeatureSet::BASELINE_AARCH64,
            disabled: language_core::cpu_features::Aarch64FeatureSet::EMPTY,
        });
        assert_eq!(
            common_cpu_feature_value(&[guaranteed], arm_pmull),
            Some(false)
        );
        assert_eq!(
            common_cpu_feature_value(&[guaranteed], arm_neon),
            Some(false)
        );
        assert_eq!(
            common_cpu_feature_value(&[arm_target], x86_sse2),
            Some(false)
        );
        assert_eq!(
            common_cpu_feature_value(&[guaranteed, arm_target], arm_neon),
            None
        );
        assert_eq!(
            common_cpu_feature_value(&[guaranteed, arm_target], x86_sse2),
            None
        );
    }
}
