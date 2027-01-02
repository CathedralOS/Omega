// Sealed program-wide ABI rosters, publication/execution facts, target feature flags, and proved/selected value ranges carried past instruction selection.

use std::sync::{Arc, OnceLock};

use semantic_vocabulary::{MachineId, OperationId};
use target::TargetProfile;
use target_vocabulary::function_abi::LegalizedFunctionAbi;

/// Evidence that an internal callee machine was inlined into a caller machine
/// at a specific legalized call operation during selected-instruction rewrites.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct InlinedCalleeRecord {
    pub callee: MachineId,
    pub caller: MachineId,
    pub call_operation: OperationId,
}

/// Evidence that an internal callee machine was cloned and specialized for
/// compile-time constant arguments during selected-instruction rewrites.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct SpecializedCalleeRecord {
    pub clone: MachineId,
    pub original: MachineId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SelectedProgramContracts {
    pub borrowed_storage_layouts: runtime_abi::NativeBorrowedStorageLayouts,
    profile: Option<TargetProfile>,
    function_abis: Arc<[LegalizedFunctionAbi]>, // Strictly sorted by `MachineId` with no duplicates.
    publication: target_vocabulary::NativePublicationFacts,
    execution: Option<target_vocabulary::NativeExecutionFacts>, // `Some` iff `function_abis` is non-empty.
    allow_opportunistic_vector_registers: bool,
    allow_auto_vectorization: bool,
    x86_deployment_features: target::X86FeatureSet,
    x86_disabled_features: target::X86FeatureSet,
    aarch64_features: target::Aarch64FeatureSet,
    aarch64_disabled_features: target::Aarch64FeatureSet,
    microarch_profile: Option<target::MicroarchProfile>,
    pgo_profile: optimization_core::PgoProfile,
    proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
    selected_value_ranges: Option<Arc<[(MachineId, Arc<crate::SelectedValueRanges>)]>>, // Sorted unique by `MachineId`.
    inlined_callees: Option<Arc<[InlinedCalleeRecord]>>,
    inlined_origins: Option<
        Arc<
            [(
                MachineId,
                operation_operands::place_facts::InlinedProvenanceOrigins,
            )],
        >,
    >, // Sorted unique by `MachineId`.
    specialized_clones: Option<Arc<[SpecializedCalleeRecord]>>, // Sorted unique by `clone`.
    // Reuse selection's closed-world entry census in later rewrites.
    // Absent execution facts require normalization on every entry.
    external_entries: Option<ExternalEntries>,
    metadata_identity: [u8; 32], // Derived once in `new()` over `profile` and `function_abis`.
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ExternalEntries {
    machines: Arc<[MachineId]>,
    identity: [u8; 32],
}

impl SelectedProgramContracts {
    pub fn uses_private_windows_x64(
        &self,
        target: target::NativeTarget,
        machine: MachineId,
    ) -> bool {
        target == target::NativeTarget::windows_x64()
            && self.function_abi(machine).is_some_and(|abi| {
                abi.call_plan.policy == calling_conventions::CallingPolicy::SystemVAMD64
            })
    }

    pub fn new(
        borrowed_storage_layouts: runtime_abi::NativeBorrowedStorageLayouts,
        profile: Option<TargetProfile>,
        function_abis: Arc<[LegalizedFunctionAbi]>,
        publication: target_vocabulary::NativePublicationFacts,
        execution: Option<target_vocabulary::NativeExecutionFacts>,
    ) -> Result<Self, &'static str> {
        if function_abis
            .windows(2)
            .any(|rows| rows[0].machine >= rows[1].machine)
        {
            return Err("function ABI rows are unordered or repeated");
        }
        if publication.functions().len() != function_abis.len()
            || publication
                .functions()
                .iter()
                .zip(function_abis.iter())
                .any(|(source, abi)| source.machine != abi.machine)
        {
            return Err("publication functions differ from the ABI roster");
        }
        // @Volatile: domain separator and field encoding feed `SelectedProgramContracts::identity_bytes`.
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.selected-program-publication-metadata.v1\0",
        );
        match profile {
            None => digest.byte(0),
            Some(profile) => {
                digest.byte(1);
                let identity = profile.identity().as_str().as_bytes();
                digest.raw(&(identity.len() as u64).to_le_bytes());
                digest.raw(identity);
            }
        }
        digest.raw(&(function_abis.len() as u64).to_le_bytes());
        let mut row_bytes = Vec::new();
        for abi in function_abis.iter() {
            if abi.entry_scalar_codecs.len() != abi.call_plan.parameters.len() {
                return Err("function ABI entry conversions have another parameter count");
            }
            for (placement, codec) in abi
                .call_plan
                .parameters
                .iter()
                .zip(abi.entry_scalar_codecs.iter())
            {
                let valid = if placement.shape.class
                    == calling_conventions::ValueClass::BorrowedScalarReference
                {
                    codec.is_none_or(|word| runtime_abi::ScalarStorageCodec::decode(word).is_some())
                } else {
                    *codec == Some(0)
                };
                if !valid {
                    return Err("function ABI has an incompatible entry conversion");
                }
            }
            if abi.scalar_values().any(|value| {
                semantic_vocabulary::ClosedScalarType::try_from(value.scalar_type).is_err()
            }) {
                return Err("function ABI contains an unclosed scalar type");
            }
            row_bytes.clear();
            target_vocabulary::identity::function_abi::encode_function_abi(&mut row_bytes, abi);
            digest.raw(&row_bytes);
        }
        if function_abis.is_empty() != execution.is_none() {
            return Err("execution context differs from the function ABI roster");
        }
        if let Some(facts) = &execution
            && function_abis
                .binary_search_by_key(&facts.roots().entry, |row| row.machine)
                .is_err()
        {
            return Err("execution context entry has no current function ABI");
        }
        Ok(Self {
            borrowed_storage_layouts,
            profile,
            function_abis,
            publication,
            execution,
            allow_opportunistic_vector_registers: true,
            allow_auto_vectorization: false,
            x86_deployment_features: target::X86FeatureSet::EMPTY,
            x86_disabled_features: target::X86FeatureSet::EMPTY,
            aarch64_features: target::Aarch64FeatureSet::EMPTY,
            aarch64_disabled_features: target::Aarch64FeatureSet::EMPTY,
            microarch_profile: None,
            pgo_profile: optimization_core::PgoProfile::empty(),
            proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges::empty(),
            selected_value_ranges: None,
            inlined_callees: None,
            inlined_origins: None,
            specialized_clones: None,
            external_entries: None,
            metadata_identity: digest.finish(),
        })
    }

    pub fn with_proved_value_ranges(
        mut self,
        proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
    ) -> Self {
        self.proved_value_ranges = proved_value_ranges;
        self
    }

    pub fn with_inlined_origins(
        mut self,
        inlined_origins: Arc<
            [(
                MachineId,
                operation_operands::place_facts::InlinedProvenanceOrigins,
            )],
        >,
    ) -> Self {
        self.inlined_origins = (!inlined_origins.is_empty()).then_some(inlined_origins);
        self
    }

    pub fn inlined_origins_for(
        &self,
        machine: MachineId,
    ) -> Option<&operation_operands::place_facts::InlinedProvenanceOrigins> {
        let rows = self.inlined_origins.as_deref()?;
        let index = rows.binary_search_by_key(&machine, |(id, _)| *id).ok()?;
        Some(&rows[index].1)
    }

    pub fn resolve_inlined_operation(
        &self,
        machine: MachineId,
        operation: OperationId,
    ) -> (MachineId, OperationId) {
        match self.inlined_origins_for(machine) {
            Some(origins) => origins.resolve_operation(machine, operation),
            None => (machine, operation),
        }
    }

    pub fn resolve_inlined_block(
        &self,
        machine: MachineId,
        block: semantic_vocabulary::BlockId,
    ) -> (MachineId, semantic_vocabulary::BlockId) {
        match self.inlined_origins_for(machine) {
            Some(origins) => origins.resolve_block(machine, block),
            None => (machine, block),
        }
    }

    pub fn resolve_inlined_value(
        &self,
        machine: MachineId,
        value: semantic_vocabulary::ValueId,
    ) -> (MachineId, semantic_vocabulary::ValueId) {
        match self.inlined_origins_for(machine) {
            Some(origins) => origins.resolve_value(machine, value),
            None => (machine, value),
        }
    }

    pub fn resolve_inlined_obligation(
        &self,
        machine: MachineId,
        operation: OperationId,
        obligation: semantic_vocabulary::ObligationId,
    ) -> (MachineId, OperationId, semantic_vocabulary::ObligationId) {
        match self.inlined_origins_for(machine) {
            Some(origins) => origins.resolve_obligation(machine, operation, obligation),
            None => (machine, operation, obligation),
        }
    }

    pub fn with_selected_value_ranges(
        mut self,
        mut entries: Vec<(MachineId, Arc<crate::SelectedValueRanges>)>,
    ) -> Self {
        entries.retain(|(_, ranges)| !ranges.is_empty());
        if entries.is_empty() {
            self.selected_value_ranges = None;
        } else {
            if !entries.is_sorted_by_key(|(machine, _)| *machine) {
                entries.sort_unstable_by_key(|(machine, _)| *machine);
            }
            entries.dedup_by_key(|(machine, _)| *machine);
            self.selected_value_ranges = Some(entries.into());
        }
        self
    }

    /// Drops `SelectedValueRanges` for every machine in `changed_machines`
    /// after an X->X pass rewrites or prunes its virtual registers without
    /// remapping ranges.
    pub fn without_selected_value_ranges_for(&self, changed_machines: &[MachineId]) -> Self {
        let mut updated = self.clone();
        let Some(existing) = &self.selected_value_ranges else {
            return updated;
        };
        let retained: Vec<_> = existing
            .iter()
            .filter(|(machine, _)| changed_machines.binary_search(machine).is_err())
            .cloned()
            .collect();
        updated.selected_value_ranges = (!retained.is_empty()).then(|| retained.into());
        updated
    }

    pub fn with_inlined_callees(&self, mut records: Vec<InlinedCalleeRecord>) -> Self {
        let mut updated = self.clone();
        if let Some(existing) = &self.inlined_callees {
            records.extend_from_slice(existing);
        }
        if records.is_empty() {
            updated.inlined_callees = None;
        } else {
            records.sort_unstable();
            records.dedup();
            updated.inlined_callees = Some(records.into());
        }
        updated
    }

    pub fn inlined_callees(&self) -> &[InlinedCalleeRecord] {
        self.inlined_callees.as_deref().unwrap_or(&[])
    }

    pub fn specialized_clones(&self) -> &[SpecializedCalleeRecord] {
        self.specialized_clones.as_deref().unwrap_or(&[])
    }

    /// Maps a specialized clone back to its original authored `MachineId`, or
    /// returns `machine` unchanged when it is not a clone.
    pub fn original_machine(&self, machine: MachineId) -> MachineId {
        self.specialized_clones
            .as_deref()
            .and_then(|rows| {
                rows.binary_search_by_key(&machine, |record| record.clone)
                    .ok()
                    .map(|position| rows[position].original)
            })
            .unwrap_or(machine)
    }

    /// Registers newly created constant-specialized callee clones by cloning
    /// each original machine's ABI and publication facts under its fresh clone
    /// `MachineId` while keeping all rosters strictly sorted and validated.
    pub fn with_specialized_clones(
        &self,
        mut records: Vec<SpecializedCalleeRecord>,
    ) -> Result<Self, &'static str> {
        if records.is_empty() {
            return Ok(self.clone());
        }
        records.sort_unstable_by_key(|record| record.clone);
        if records
            .windows(2)
            .any(|pair| pair[0].clone == pair[1].clone)
        {
            return Err("specialized callee clones repeat a clone machine id");
        }
        let mut next_abis: Vec<LegalizedFunctionAbi> = self.function_abis.to_vec();
        let mut next_publications: Vec<target_vocabulary::NativeFunctionPublication> =
            self.publication.functions().to_vec();
        for record in &records {
            if record.clone == record.original {
                return Err("specialized callee clone cannot alias its original machine id");
            }
            if self.function_abi(record.clone).is_some()
                || self.publication.function(record.clone).is_some()
            {
                return Err("specialized callee clone collides with an existing machine id");
            }
            let original_abi = self
                .function_abi(record.original)
                .ok_or("specialized callee original has no function ABI")?;
            let original_publication = self
                .publication
                .function(record.original)
                .ok_or("specialized callee original has no publication facts")?;
            let mut cloned_abi = original_abi.clone();
            cloned_abi.machine = record.clone;
            next_abis.push(cloned_abi);
            let mut cloned_publication = original_publication.clone();
            cloned_publication.machine = record.clone;
            next_publications.push(cloned_publication);
        }
        next_abis.sort_unstable_by_key(|row| row.machine);
        next_publications.sort_unstable_by_key(|row| row.machine);
        let next_publication =
            target_vocabulary::NativePublicationFacts::seal_with_boundary_owners(
                next_publications,
                self.publication.code_catalogs().clone(),
                self.publication.boundary_owners().to_vec(),
            )?;
        let mut updated = Self::new(
            self.borrowed_storage_layouts.clone(),
            self.profile,
            next_abis.into(),
            next_publication,
            self.execution.clone(),
        )?;
        updated.allow_opportunistic_vector_registers = self.allow_opportunistic_vector_registers;
        updated.allow_auto_vectorization = self.allow_auto_vectorization;
        updated.x86_deployment_features = self.x86_deployment_features;
        updated.x86_disabled_features = self.x86_disabled_features;
        updated.aarch64_features = self.aarch64_features;
        updated.aarch64_disabled_features = self.aarch64_disabled_features;
        updated.microarch_profile = self.microarch_profile;
        updated.pgo_profile = self.pgo_profile.clone();
        updated.proved_value_ranges = self.proved_value_ranges.clone();
        updated.selected_value_ranges = self.selected_value_ranges.clone();
        updated.inlined_callees = self.inlined_callees.clone();
        updated.inlined_origins = self.inlined_origins.clone();
        updated.external_entries = self.external_entries.clone();
        if let Some(existing) = &self.specialized_clones {
            records.extend_from_slice(existing);
            records.sort_unstable_by_key(|record| record.clone);
            if records
                .windows(2)
                .any(|pair| pair[0].clone == pair[1].clone)
            {
                return Err("specialized callee clone collides with an existing clone");
            }
        }
        updated.specialized_clones = Some(records.into());
        Ok(updated)
    }

    /// Add selection-specific exclusions to the mandatory external roots.
    /// A missing execution contract never grants the direct-call convention.
    pub fn with_entry_exclusions(
        mut self,
        mut entries: Vec<MachineId>,
        selected: &terminal_psi::execution::callable_reach::ReachableCallableInvocations,
    ) -> Self {
        use terminal_psi::execution::callable_reach::ReachedCallableTarget;
        let Some(execution) = self.execution.as_ref() else {
            return self;
        };
        entries.push(execution.roots().entry);
        let record_summary =
            |summary: &terminal_psi::execution::callable_reach::ReachableCallableInvocations,
             entries: &mut Vec<semantic_vocabulary::MachineId>| {
                entries.extend(summary.roots.iter().copied());
                for invocation in &summary.invocations {
                    if !matches!(invocation.target, ReachedCallableTarget::Declaration(_)) {
                        entries.extend(invocation.selected_machines.iter().copied());
                    }
                }
            };
        record_summary(execution.callable_invocations(), &mut entries);
        for (entry, summary) in execution.entry_callable_invocations() {
            entries.push(*entry);
            record_summary(summary, &mut entries);
        }
        record_summary(selected, &mut entries);
        if let Some(previous) = &self.external_entries {
            entries.extend_from_slice(&previous.machines);
        }
        entries.sort_unstable();
        entries.dedup();
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.selected-external-entries.v1\0",
        );
        digest.raw(&(entries.len() as u64).to_le_bytes());
        for machine in &entries {
            digest.raw(&machine.get().to_le_bytes());
        }
        self.external_entries = Some(ExternalEntries {
            machines: entries.into(),
            identity: digest.finish(),
        });
        self
    }

    pub fn requires_entry_integer_normalization(&self, machine: MachineId) -> bool {
        self.external_entries.as_ref().is_none_or(|entries| {
            entries.machines.binary_search(&machine).is_ok() || self.function_abi(machine).is_none()
        })
    }

    pub const fn proved_value_ranges(
        &self,
    ) -> &operation_evidence::value_ranges::ProvedValueRanges {
        &self.proved_value_ranges
    }

    pub fn selected_value_ranges(&self, machine: MachineId) -> Option<&crate::SelectedValueRanges> {
        let rows = self.selected_value_ranges.as_deref()?;
        rows.binary_search_by_key(&machine, |(candidate, _)| *candidate)
            .ok()
            .map(|position| rows[position].1.as_ref())
    }

    pub fn all_selected_value_ranges(&self) -> &[(MachineId, Arc<crate::SelectedValueRanges>)] {
        self.selected_value_ranges.as_deref().unwrap_or(&[])
    }

    pub const fn with_opportunistic_vector_registers(mut self, allowed: bool) -> Self {
        self.allow_opportunistic_vector_registers = allowed;
        self
    }

    pub const fn allows_opportunistic_vector_registers(&self) -> bool {
        self.allow_opportunistic_vector_registers
    }

    /// Selection owns the AutoVectorize decision. Packed promotion can expose
    /// a new lane conversion without reopening the target phase's selections.
    pub const fn with_auto_vectorization(mut self, allowed: bool) -> Self {
        self.allow_auto_vectorization = allowed;
        self
    }

    pub const fn allows_auto_vectorization(&self) -> bool {
        self.allow_auto_vectorization && self.allow_opportunistic_vector_registers
    }

    /// Conversions exposed by inlining use the same deployment guarantees as selection.
    pub const fn with_x86_deployment_features(mut self, features: target::X86FeatureSet) -> Self {
        self.x86_deployment_features = features;
        self
    }

    pub const fn x86_deployment_features(&self) -> target::X86FeatureSet {
        self.x86_deployment_features
    }

    /// Features explicitly disabled by build policy (`CpuFeaturePolicy::Disabled`).
    pub const fn with_x86_disabled_features(mut self, features: target::X86FeatureSet) -> Self {
        self.x86_disabled_features = features;
        self
    }

    pub const fn x86_disabled_features(&self) -> target::X86FeatureSet {
        self.x86_disabled_features
    }

    pub const fn with_aarch64_features(mut self, features: target::Aarch64FeatureSet) -> Self {
        self.aarch64_features = features;
        self
    }

    pub const fn aarch64_features(&self) -> target::Aarch64FeatureSet {
        self.aarch64_features
    }

    pub const fn with_aarch64_disabled_features(
        mut self,
        features: target::Aarch64FeatureSet,
    ) -> Self {
        self.aarch64_disabled_features = features;
        self
    }

    pub const fn aarch64_disabled_features(&self) -> target::Aarch64FeatureSet {
        self.aarch64_disabled_features
    }

    /// Effective per-target CPU feature policies combining baseline, guaranteed
    /// deployment features, and explicitly disabled features.
    pub fn x86_feature_policies(
        &self,
        profile: TargetProfile,
    ) -> Option<target::TargetCpuFeaturePolicies> {
        let disabled_overrides: Vec<_> = self
            .x86_disabled_features
            .iter()
            .map(|feature| {
                (
                    target::CpuFeature::X86_64(feature),
                    target::CpuFeaturePolicy::Disabled,
                )
            })
            .collect();
        target::target_cpu_feature_policies(
            profile,
            self.x86_deployment_features.with_implied(),
            &disabled_overrides,
        )
        .ok()
        .flatten()
    }

    /// Select an explicit CPU microarchitecture tuning profile for all downstream
    /// native selectors and schedulers.
    pub const fn with_microarch_profile(mut self, profile: target::MicroarchProfile) -> Self {
        self.microarch_profile = Some(profile);
        self
    }

    pub const fn with_optional_microarch_profile(
        mut self,
        profile: Option<target::MicroarchProfile>,
    ) -> Self {
        self.microarch_profile = profile;
        self
    }

    pub const fn microarch_profile(&self) -> Option<target::MicroarchProfile> {
        self.microarch_profile
    }

    /// Effective tuning profile for `target`, falling back to
    /// `MicroarchProfile::default_for_target(target)` when unset or incompatible.
    pub const fn effective_microarch_profile(
        &self,
        target: target::NativeTarget,
    ) -> target::MicroarchProfile {
        match self.microarch_profile {
            Some(profile) if profile.is_compatible_with(target.architecture) => profile,
            _ => target::MicroarchProfile::default_for_target(target),
        }
    }

    /// Attach an empirical PGO edge-count profile loaded once at compilation
    /// entry for shared consumption across selection, rewrites, allocation, and layout.
    pub fn with_pgo_profile(mut self, profile: optimization_core::PgoProfile) -> Self {
        self.pgo_profile = profile;
        self
    }

    /// Empirical PGO edge-count profile carried by this program (empty when unset).
    pub const fn pgo_profile(&self) -> &optimization_core::PgoProfile {
        &self.pgo_profile
    }

    pub const fn profile(&self) -> Option<TargetProfile> {
        self.profile
    }

    pub fn function_abis(&self) -> &Arc<[LegalizedFunctionAbi]> {
        &self.function_abis
    }

    pub fn function_abi(&self, machine: MachineId) -> Option<&LegalizedFunctionAbi> {
        self.function_abis
            .binary_search_by_key(&machine, |row| row.machine)
            .ok()
            .map(|index| &self.function_abis[index])
    }

    pub const fn publication(&self) -> &target_vocabulary::NativePublicationFacts {
        &self.publication
    }

    pub const fn execution(&self) -> Option<&target_vocabulary::NativeExecutionFacts> {
        self.execution.as_ref()
    }

    /// Bind every publication field using only fixed-size commitments. Layout
    /// replacement remains visible without rehashing either roster's body.
    // @Volatile: bump the domain tag whenever committed contract fields change.
    pub fn identity_bytes(&self) -> [u8; 32] {
        let mut digest = crate::digest_encoder::DomainDigestEncoder::new(
            b"omega.selected-program-contracts.v8\0",
        );
        digest.raw(&self.borrowed_storage_layouts.identity_bytes());
        digest.raw(&self.metadata_identity);
        match &self.external_entries {
            None => digest.byte(0),
            Some(entries) => {
                digest.byte(1);
                digest.raw(&entries.identity);
            }
        }
        digest.raw(&self.publication.identity_bytes());
        match &self.execution {
            None => digest.byte(0),
            Some(facts) => {
                digest.byte(1);
                digest.raw(&facts.identity_bytes());
            }
        }
        digest.byte(
            u8::from(self.allow_opportunistic_vector_registers)
                | (u8::from(self.allow_auto_vectorization) << 1),
        );
        for feature in self.x86_deployment_features.iter() {
            digest.byte(feature.tag());
        }
        digest.byte(0xff);
        for feature in self.x86_disabled_features.iter() {
            digest.byte(feature.tag());
        }
        digest.byte(0xff);
        for feature in self.aarch64_features.iter() {
            digest.byte(feature.tag());
        }
        digest.byte(0xff);
        for feature in self.aarch64_disabled_features.iter() {
            digest.byte(feature.tag());
        }
        match self.microarch_profile {
            None => digest.byte(0),
            Some(profile) => {
                digest.byte(1);
                digest.byte(profile.tag());
            }
        }
        match self.pgo_profile.identity_bytes() {
            None => digest.byte(0),
            Some(identity) => {
                digest.byte(1);
                digest.raw(&identity);
            }
        }
        digest.finish()
    }
}

impl Default for SelectedProgramContracts {
    fn default() -> Self {
        static EMPTY: OnceLock<SelectedProgramContracts> = OnceLock::new();
        EMPTY
            .get_or_init(|| {
                Self::new(
                    Default::default(),
                    None,
                    Arc::from([]),
                    Default::default(),
                    None,
                )
                .expect("the empty ABI and publication rosters are ordered")
            })
            .clone()
    }
}

#[cfg(test)]
mod tests;
