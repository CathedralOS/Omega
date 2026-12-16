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
            let mut scopes = IncompleteScopes::default();
            for machine in typed.machines().iter() {
                if machine.body_status != MachineBodyStatus::Deferred {
                    continue;
                }
                let mut scope = typed.symbols.get(machine.symbol).parent;
                while let Some(enclosing) = typed.machine_by_symbol(scope) {
                    if !scopes.insert_key((scope.arena_index(), scope.generation())) {
                        break;
                    }
                    scope = typed.symbols.get(enclosing.symbol).parent;
                }
            }
            scopes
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
        boundary_signatures: Default::default(),
        calling_catalogs: Default::default(),
        service_declaration_commitments: Default::default(),
        sealed_collections: Default::default(),
        width_parameter_types: Default::default(),
        private_reference_queries: Default::default(),
        private_target_references: Default::default(),
        machine_sidecars: Default::default(),
        selection_product_inputs: Default::default(),
    })
}

const SHARED_INLINE_LIMIT: usize = 16;

fn hash_symbol_pair_key(key: (u32, u32)) -> usize {
    let arena_bits = u64::from(key.0);
    let generation_bits = u64::from(key.1);
    let mut mixed = arena_bits ^ (generation_bits << 17) ^ (generation_bits >> 11);
    mixed ^= mixed >> 30;
    mixed ^= (mixed & 0xFFFF_FFFF) << 27;
    mixed ^= mixed >> 31;
    mixed as usize
}

#[derive(Default)]
pub(crate) struct IncompleteScopes {
    entries: Vec<(u32, u32)>,
    slots: Vec<Option<usize>>,
}

impl IncompleteScopes {
    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &entry_key) in self.entries.iter().enumerate() {
            let mut slot_index = hash_symbol_pair_key(entry_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn insert_key(&mut self, key: (u32, u32)) -> bool {
        if self.slots.is_empty() {
            if self.entries.contains(&key) {
                return false;
            }
            self.entries.push(key);
            if self.entries.len() > SHARED_INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return true;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = hash_symbol_pair_key(key) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index] == key {
                        return false;
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push(key);
                    self.slots[slot_index] = Some(entry_index);
                    return true;
                }
            }
        }
    }

    pub(crate) fn contains_key(&self, symbol: &SymbolHandle) -> bool {
        let key = (symbol.arena_index(), symbol.generation());
        if self.slots.is_empty() {
            return self.entries.contains(&key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = hash_symbol_pair_key(key) & slot_mask;
        while let Some(entry_index) = self.slots[slot_index] {
            if self.entries[entry_index] == key {
                return true;
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
        false
    }
}

type WidthParameterKey = (semantic_vocabulary::IntegerSign, (u32, u32));

#[derive(Default)]
pub(crate) struct WidthParameterTypes {
    entries: Vec<(
        WidthParameterKey,
        crate::source_state::types::TypeReferenceHandle,
    )>,
    slots: Vec<Option<usize>>,
}

pub(crate) struct WidthParameterEntry<'a> {
    table: &'a mut WidthParameterTypes,
    key: WidthParameterKey,
    existing_index: Option<usize>,
}

impl<'a> WidthParameterEntry<'a> {
    pub(crate) fn or_insert(
        self,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> &'a mut crate::source_state::types::TypeReferenceHandle {
        if let Some(entry_index) = self.existing_index {
            return &mut self.table.entries[entry_index].1;
        }
        let entry_index = self.table.insert_absent(self.key, reference);
        &mut self.table.entries[entry_index].1
    }
}

impl WidthParameterTypes {
    fn key(sign: semantic_vocabulary::IntegerSign, symbol: SymbolHandle) -> WidthParameterKey {
        (sign, (symbol.arena_index(), symbol.generation()))
    }

    fn key_hash(key: WidthParameterKey) -> usize {
        let sign_bit = u64::from(matches!(key.0, semantic_vocabulary::IntegerSign::Signed));
        let arena_bits = u64::from((key.1).0);
        let generation_bits = u64::from((key.1).1);
        let mut mixed =
            arena_bits ^ (generation_bits << 17) ^ (sign_bit << 29) ^ (generation_bits >> 11);
        mixed ^= mixed >> 30;
        mixed ^= (mixed & 0xFFFF_FFFF) << 27;
        mixed ^= mixed >> 31;
        mixed as usize
    }

    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &(entry_key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = Self::key_hash(entry_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn find_entry_index(&self, key: WidthParameterKey) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        loop {
            let entry_index = self.slots[slot_index]?;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    fn insert_absent(
        &mut self,
        key: WidthParameterKey,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> usize {
        let entry_index = self.entries.len();
        self.entries.push((key, reference));
        if self.slots.is_empty() {
            if self.entries.len() > SHARED_INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return entry_index;
        }
        if self.entries.len() * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
            return entry_index;
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = Self::key_hash(key) & slot_mask;
        while self.slots[slot_index].is_some() {
            slot_index = (slot_index + 1) & slot_mask;
        }
        self.slots[slot_index] = Some(entry_index);
        entry_index
    }

    pub(crate) fn entry(
        &mut self,
        (sign, symbol): (semantic_vocabulary::IntegerSign, SymbolHandle),
    ) -> WidthParameterEntry<'_> {
        let key = Self::key(sign, symbol);
        let existing_index = self.find_entry_index(key);
        WidthParameterEntry {
            table: self,
            key,
            existing_index,
        }
    }

    pub(crate) fn get(
        &self,
        (sign, symbol): &(semantic_vocabulary::IntegerSign, SymbolHandle),
    ) -> Option<&crate::source_state::types::TypeReferenceHandle> {
        self.find_entry_index(Self::key(*sign, *symbol))
            .map(|entry_index| &self.entries[entry_index].1)
    }
}

#[derive(Default)]
struct ServiceDeclarationCommitments {
    entries: Vec<((u32, u32), Result<[u8; 32], diagnostics::Diagnostic>)>,
    slots: Vec<Option<usize>>,
}

impl ServiceDeclarationCommitments {
    fn rebuild_slots(&mut self, slot_capacity: usize) {
        let mut next_slots = vec![None; slot_capacity];
        let slot_mask = slot_capacity - 1;
        for (entry_index, &(entry_key, _)) in self.entries.iter().enumerate() {
            let mut slot_index = hash_symbol_pair_key(entry_key) & slot_mask;
            while next_slots[slot_index].is_some() {
                slot_index = (slot_index + 1) & slot_mask;
            }
            next_slots[slot_index] = Some(entry_index);
        }
        self.slots = next_slots;
    }

    fn find_entry_index(&self, key: (u32, u32)) -> Option<usize> {
        if self.slots.is_empty() {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = hash_symbol_pair_key(key) & slot_mask;
        loop {
            let entry_index = self.slots[slot_index]?;
            if self.entries[entry_index].0 == key {
                return Some(entry_index);
            }
            slot_index = (slot_index + 1) & slot_mask;
        }
    }

    fn get_cloned(&self, key: (u32, u32)) -> Option<Result<[u8; 32], diagnostics::Diagnostic>> {
        self.find_entry_index(key)
            .map(|entry_index| self.entries[entry_index].1.clone())
    }

    fn get_or_insert_cloned(
        &mut self,
        key: (u32, u32),
        computed: Result<[u8; 32], diagnostics::Diagnostic>,
    ) -> Result<[u8; 32], diagnostics::Diagnostic> {
        if self.slots.is_empty() {
            if let Some(entry_index) = self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == key)
            {
                return self.entries[entry_index].1.clone();
            }
            self.entries.push((key, computed.clone()));
            if self.entries.len() > SHARED_INLINE_LIMIT {
                self.rebuild_slots(64);
            }
            return computed;
        }
        if (self.entries.len() + 1) * 10 >= self.slots.len() * 7 {
            self.rebuild_slots(self.slots.len() * 2);
        }
        let slot_mask = self.slots.len() - 1;
        let mut slot_index = hash_symbol_pair_key(key) & slot_mask;
        loop {
            match self.slots[slot_index] {
                Some(entry_index) => {
                    if self.entries[entry_index].0 == key {
                        return self.entries[entry_index].1.clone();
                    }
                    slot_index = (slot_index + 1) & slot_mask;
                }
                None => {
                    let entry_index = self.entries.len();
                    self.entries.push((key, computed.clone()));
                    self.slots[slot_index] = Some(entry_index);
                    return computed;
                }
            }
        }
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
    /// Prepared boundary signatures and calling-policy requests, independent of
    /// dependency purpose (`Product` vs `Build`), shared across all readings of
    /// the typed program without assembling full service catalog records.
    boundary_signatures: std::sync::OnceLock<
        std::sync::Arc<
            crate::source_state::service_declarations::signatures::PreparedBoundarySignatures,
        >,
    >,
    /// The service catalog that supplies boundary service schemas, one slot per
    /// dependency purpose (`Product`, `Build`). The catalog depends only on
    /// the typed program and that purpose, so the first reading that asks for
    /// full service metadata prepares it and every later reading of the same
    /// program and purpose borrows the same one.
    calling_catalogs: [std::sync::OnceLock<CallingCatalog>; 2],
    /// Commitment digests for boundary service traits, computed once per
    /// owning trait symbol and reused across boundary methods and witnesses.
    service_declaration_commitments: std::sync::Mutex<ServiceDeclarationCommitments>,
    /// Authenticated `core::indexing` collection primitive declarations,
    /// indexed once per dependency scope (`Product`, `Build`) instead of
    /// scanning every machine on each array/byte indexing operation.
    sealed_collections: [std::sync::OnceLock<SealedCollectionCatalog>; 2],
    /// Count of small-module outside-reference queries answered directly
    /// before building `private_target_references` for repeated callers.
    private_reference_queries: std::sync::atomic::AtomicUsize,
    /// References to private non-conformance machines and their state symbols,
    /// indexed once per typed program when multiple small modules query the
    /// same program (such as generic forms and closures).
    private_target_references:
        std::sync::OnceLock<crate::declare::references::PrivateTargetReferences>,
    /// Shared per-program machine sidecar index (`product_operands` and
    /// `requirement_invocations`) reused across selection capture and
    /// outside-reference scans.
    machine_sidecars: crate::source_state::references::MachineSidecarIndex,
    /// Shared Product alias instances and formed Product operand inputs reused
    /// across selection capture for the closure, generic forms, and witnesses.
    selection_product_inputs:
        std::sync::OnceLock<crate::publication::selection_questions::SharedProductInputs>,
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

    pub(crate) fn machine_sidecars(&self) -> &crate::source_state::references::MachineSidecarIndex {
        &self.machine_sidecars
    }

    pub(crate) fn selection_product_inputs(
        &self,
        typed: &TypedTrees,
    ) -> &crate::publication::selection_questions::SharedProductInputs {
        self.selection_product_inputs.get_or_init(|| {
            crate::publication::selection_questions::SharedProductInputs::build(typed)
        })
    }

    /// Pre-builds `private_target_references` outside `OnceLock` so multi-form
    /// waves (such as `prepare_generic_forms`) can shard the whole-program scan
    /// across workers without risking cooperative-helping `OnceLock` deadlock
    /// and without repeating direct scans on the first two forms.
    pub(crate) fn prebuild_private_target_references(&self, typed: &TypedTrees) {
        if self.private_target_references.get().is_some() {
            return;
        }
        let table = crate::declare::references::PrivateTargetReferences::build_with_sidecars(
            typed,
            &self.machine_sidecars,
            true,
        );
        let _ = self.private_target_references.set(table);
    }

    pub(crate) fn targets_referenced_outside(
        &self,
        typed: &TypedTrees,
        targets: &[SymbolHandle],
        lowered: &crate::declare::references::LoweredSymbols,
    ) -> Vec<(u32, u32)> {
        if let Some(table) = self.private_target_references.get() {
            return table.targets_referenced_outside_with_sidecars(
                typed,
                targets,
                lowered,
                &self.machine_sidecars,
            );
        }
        // A full-program module (such as the main closure) skips most
        // declarations during a direct walk, so indexing every declaration
        // would do more work than scanning only the unlowered remainder.
        if lowered.len().saturating_mul(2) >= typed.machines().len() {
            return crate::declare::references::DeclarationReferences::targets_referenced_outside_with_sidecars(
                typed,
                targets,
                lowered,
                &self.machine_sidecars,
            );
        }
        // Only build the shared index once several small modules (such as
        // generic forms) query the same typed program, so single- or
        // two-query programs keep the direct early-exiting scan.
        if self
            .private_reference_queries
            .fetch_add(1, std::sync::atomic::Ordering::Relaxed)
            < 2
        {
            return crate::declare::references::DeclarationReferences::targets_referenced_outside_with_sidecars(
                typed,
                targets,
                lowered,
                &self.machine_sidecars,
            );
        }
        self.private_target_references
            .get_or_init(|| {
                crate::declare::references::PrivateTargetReferences::build_with_sidecars(
                    typed,
                    &self.machine_sidecars,
                    false,
                )
            })
            .targets_referenced_outside_with_sidecars(
                typed,
                targets,
                lowered,
                &self.machine_sidecars,
            )
    }

    /// Pre-builds `boundary_signatures` outside `OnceLock` using parallel
    /// signature preparation before storing into the shared slot.
    pub(crate) fn prebuild_boundary_signatures(&self, typed: &TypedTrees) {
        if self.boundary_signatures.get().is_some() {
            return;
        }
        let prepared = std::sync::Arc::new(
            crate::source_state::service_declarations::signatures::PreparedBoundarySignatures::prepare_parallel(typed),
        );
        let _ = self.boundary_signatures.set(prepared);
    }

    pub(crate) fn boundary_signatures(
        &self,
        typed: &TypedTrees,
    ) -> &std::sync::Arc<
        crate::source_state::service_declarations::signatures::PreparedBoundarySignatures,
    > {
        self.boundary_signatures.get_or_init(|| {
            // Prepare sequentially under `OnceLock::get_or_init`: invoking
            // `worker_budget` here would let cooperative helping steal a
            // sibling task onto the initializing thread and self-deadlock.
            std::sync::Arc::new(
                crate::source_state::service_declarations::signatures::PreparedBoundarySignatures::prepare_sequential(typed),
            )
        })
    }

    pub(crate) fn boundary_signatures_if_prepared(
        &self,
    ) -> Option<
        &std::sync::Arc<
            crate::source_state::service_declarations::signatures::PreparedBoundarySignatures,
        >,
    > {
        self.boundary_signatures.get()
    }

    /// Returns a service catalog covering `scopes` for `purpose`.
    /// Reuses an already-prepared full catalog for that purpose; otherwise
    /// projects only the demanded service scopes without scanning the whole
    /// program for unrelated boundary traits or application occurrences.
    pub(crate) fn service_catalog_for_scopes(
        &self,
        typed: &TypedTrees,
        purpose: source_provenance::DependencyScope,
        scopes: &[crate::source_state::trait_definition::AppliedTraitScope<'_>],
    ) -> CallingCatalog {
        let slot = match purpose {
            source_provenance::DependencyScope::Product => 0,
            source_provenance::DependencyScope::Build => 1,
        };
        if let Some(existing) = self.calling_catalogs[slot].get() {
            return existing.clone();
        }
        let context =
            crate::source_state::service_declarations::provider_declarations::ProviderPlanningContext::new(
                typed, purpose,
            );
        let sources = self.exact_toolchain_sources(typed).map_err(str::to_owned)?;
        let signatures = self
            .boundary_signatures
            .get()
            .cloned()
            .unwrap_or_else(|| {
                std::sync::Arc::new(
                    crate::source_state::service_declarations::signatures::PreparedBoundarySignatures::empty(),
                )
            });
        Ok(std::sync::Arc::new(
            crate::source_state::service_declarations::PreparedServiceCatalog::prepare_for_service_scopes(
                context, sources, scopes, signatures,
            ),
        ))
    }

    #[cfg(test)]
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
            let signatures = std::sync::Arc::clone(self.boundary_signatures(typed));
            // Prepare sequentially under `OnceLock::get_or_init`: invoking
            // `worker_budget::join` here would let cooperative helping steal a
            // sibling task onto the initializing thread and self-deadlock.
            Ok(std::sync::Arc::new(
                crate::source_state::service_declarations::PreparedServiceCatalog::prepare_with_signatures(
                    context, sources, signatures, false,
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
            if let Some(existing) = guard.get_cloned(owner_key) {
                return existing;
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
        guard.get_or_insert_cloned(owner_key, computed)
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

    /// How many purposes have prepared a full calling catalog.
    #[cfg(test)]
    pub(crate) fn prepared_calling_catalogs(&self) -> usize {
        self.calling_catalogs
            .iter()
            .filter(|slot| slot.get().is_some())
            .count()
    }

    /// Whether shared boundary signatures have been prepared for this program.
    #[cfg(test)]
    pub(crate) fn has_prepared_boundary_signatures(&self) -> bool {
        self.boundary_signatures.get().is_some()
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

    #[test]
    fn shared_tables_handle_inline_and_open_spill() {
        use super::{IncompleteScopes, ServiceDeclarationCommitments, WidthParameterTypes};
        use crate::source_state::types::TypeReferenceHandle;
        use semantic_vocabulary::IntegerSign;
        use symbols::SymbolHandle;

        let mut scopes = IncompleteScopes::default();
        for arena_index in (1u32..=64u32).rev() {
            assert!(scopes.insert_key((arena_index, 1)));
        }
        assert!(!scopes.slots.is_empty());
        assert!(!scopes.insert_key((32, 1)));
        assert!(scopes.contains_key(&SymbolHandle::from_parts(32, 1)));
        assert!(!scopes.contains_key(&SymbolHandle::from_parts(32, 2)));

        let mut widths = WidthParameterTypes::default();
        let sym_five = SymbolHandle::from_parts(5, 1);
        let ref_signed = TypeReferenceHandle::from_parts(50, 1);
        let ref_unsigned = TypeReferenceHandle::from_parts(51, 1);
        assert_eq!(
            *widths
                .entry((IntegerSign::Signed, sym_five))
                .or_insert(ref_signed),
            ref_signed
        );
        // Existing entry is preserved without overwriting.
        assert_eq!(
            *widths
                .entry((IntegerSign::Signed, sym_five))
                .or_insert(ref_unsigned),
            ref_signed
        );
        assert_eq!(
            *widths
                .entry((IntegerSign::Unsigned, sym_five))
                .or_insert(ref_unsigned),
            ref_unsigned
        );
        assert!(widths.slots.is_empty());
        for arena_index in (10u32..=80u32).rev() {
            let sym = SymbolHandle::from_parts(arena_index, 1);
            let handle = TypeReferenceHandle::from_parts(arena_index + 100, 1);
            widths.entry((IntegerSign::Signed, sym)).or_insert(handle);
        }
        assert!(!widths.slots.is_empty());
        assert_eq!(
            widths.get(&(IntegerSign::Signed, sym_five)),
            Some(&ref_signed)
        );
        assert_eq!(
            widths.get(&(IntegerSign::Unsigned, sym_five)),
            Some(&ref_unsigned)
        );
        assert_eq!(
            widths.get(&(IntegerSign::Signed, SymbolHandle::from_parts(42, 1))),
            Some(&TypeReferenceHandle::from_parts(142, 1))
        );
        assert_eq!(
            widths.get(&(IntegerSign::Signed, SymbolHandle::from_parts(999, 1))),
            None
        );

        let mut commitments = ServiceDeclarationCommitments::default();
        for arena_index in (1u32..=64u32).rev() {
            let digest = [arena_index as u8; 32];
            assert_eq!(
                commitments.get_or_insert_cloned((arena_index, 1), Ok(digest)),
                Ok(digest)
            );
        }
        assert!(!commitments.slots.is_empty());
        // First-inserted value wins on duplicate insert.
        assert_eq!(
            commitments.get_or_insert_cloned((20, 1), Ok([255u8; 32])),
            Ok([20u8; 32])
        );
        assert_eq!(commitments.get_cloned((20, 1)), Some(Ok([20u8; 32])));
        assert_eq!(commitments.get_cloned((999, 1)), None);
    }
}
