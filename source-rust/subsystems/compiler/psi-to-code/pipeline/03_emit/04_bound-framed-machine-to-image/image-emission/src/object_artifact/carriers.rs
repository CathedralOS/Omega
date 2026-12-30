// Support module for `object_artifact`: defines `ObjectArtifact` and all of
// its placed function, private-body, stack, attribution, and boundary carrier
// structs along with indexed lookup helpers.

use machine_code::{BoundarySettlementRecord, PortEffectRecord, SemanticCodeAttribution};
use native_object::{ObjectPlan, ObjectSymbolHandle, RelocationPlan};
use program_entry_contracts::hosted_receiver::AdmittedHostedReceiver;
use published_object::{ObjectByteLiteralPool, ObjectForeignCall};
use semantic_vocabulary::MachineId;
use target::NativeTarget;
use target_vocabulary::{CallSiteOwner, TerminalPsiProvenance};
use terminal_psi::TerminalPsiIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectArtifact {
    // Issued Stage 14 inputs and retained replay/composition provenance.
    pub(crate) emission_input: std::sync::Arc<crate::object_input::ObjectEmissionInput>,
    pub(crate) image_data: crate::function_fragments::image_data::ObjectImageData,
    pub(crate) foreign_call_plans:
        std::sync::Arc<machine_code::foreign_call_plans::PhysicalForeignCallPlans>,
    pub(crate) imports: std::sync::Arc<machine_code::import_code::EncodedImportProgram>,
    pub(crate) windows_internet: Option<std::sync::Arc<machine_code::WindowsInternetProviderCode>>,
    pub(crate) projected: crate::function_fragments::ProjectedObject,
    pub(crate) hosted_entry: Option<crate::hosted_program::EncodedHostedProgramEntry>, // Mutually exclusive with `physical_entry` and `cohort_dispatch`.
    pub(crate) cohort_dispatch: Option<crate::hosted_cohort::HostedCohortDispatch>, // Mutually exclusive with `hosted_entry` and `physical_entry`.
    pub(crate) physical_entry: Option<crate::PhysicalEntryBinding>, // Mutually exclusive with `hosted_entry` and `cohort_dispatch`.
    pub(crate) foreign_export_entries: std::sync::Arc<[published_object::CallableEntryTransport]>, // Sorted by `context().entry`; inbound ABI adapters for `Build::export_native` machines and `PrivateCallbackSlot` targets.
    pub(crate) retained_entry_storage: ObjectSymbolHandle, // Invalid handle unless the body uses shared image-residence storage.
    pub(crate) fragment_replay: Option<crate::function_fragments::replay::FragmentReplay>,
    pub(crate) composition_source: Option<std::sync::Arc<ObjectArtifact>>, // Pre-composition root snapshot when `private_functions` were linked with retention.
    // Identity, target, and entry selection.
    pub(crate) psi: TerminalPsiIdentity,
    pub(crate) target: NativeTarget,
    pub(crate) profile: Option<target::TargetProfile>,
    pub(crate) entry: MachineId, // Active entry (may be switched via `select_hosted_cohort_entry`).
    pub(crate) cohort_primary_entry: Option<MachineId>, // Compiled root for every selected cohort member, including the root itself.
    // Placed object sections, symbols, relocations, and derived lookup indices.
    pub(crate) object: std::sync::Arc<ObjectPlan>,
    pub(crate) relocations: std::sync::Arc<RelocationPlan>,
    pub(crate) text_bytes: std::sync::Arc<Vec<u8>>,
    pub(crate) data_bytes: std::sync::Arc<Vec<u8>>,
    pub(crate) functions: std::sync::Arc<[ObjectFunction]>,
    pub(crate) private_functions: std::sync::Arc<[ObjectCompilerPrivateFunction]>,
    pub(crate) semantic_code_attribution: std::sync::Arc<[ObjectCodeAttribution]>,
    pub(crate) machine_attribution_ranges: Vec<std::ops::Range<usize>>, // Parallel to `functions`; slices `semantic_code_attribution` per machine.
    pub(crate) text_relocation_spans: Vec<(usize, usize)>, // Sorted `(start, prefix_max_end)` over `.text` relocations for O(log N) range intersection.
    pub(crate) port_effects: std::sync::Arc<[ObjectPortEffect]>,
    pub(crate) boundary_settlements: std::sync::Arc<[ObjectBoundarySettlement]>,
    pub(crate) foreign_calls: std::sync::Arc<[ObjectForeignCall]>,
    pub(crate) byte_literal_pool: Option<std::sync::Arc<ObjectByteLiteralPool>>,
    pub(crate) native_code_layout_pool: Option<
        std::sync::Arc<crate::function_fragments::native_code_layouts::NativeCodeLayoutPool>,
    >,
    pub(crate) code_descriptor_pool: Option<
        std::sync::Arc<crate::function_fragments::code_descriptors::ObjectCodeDescriptorPool>,
    >,
}

impl ObjectArtifact {
    pub fn publication(&self) -> &published_object::ObjectPublication {
        self.emission_input.publication()
    }

    pub fn emitted_byte_count(&self) -> u64 {
        (self.text_bytes.len() + self.data_bytes.len()) as u64
    }

    pub fn has_native_code_layout_pool(&self) -> bool {
        self.native_code_layout_pool.is_some()
    }

    pub fn emission_facts(&self) -> &target_vocabulary::publication::SemanticEmissionFacts {
        &self.emission_input.emission_facts().semantic
    }

    pub(crate) fn physical_facts(&self) -> &physical_program::PhysicalEmissionFacts {
        &self.emission_input.emission_facts().physical
    }

    pub fn foreign_call_plans(
        &self,
    ) -> &std::sync::Arc<machine_code::foreign_call_plans::PhysicalForeignCallPlans> {
        &self.foreign_call_plans
    }
    pub fn call_origins(&self) -> &std::sync::Arc<machine_code::call_origins::PhysicalCallOrigins> {
        &self.physical_facts().calls
    }

    pub(crate) fn has_free_unit_entry(&self) -> Result<bool, diagnostics::Diagnostic> {
        self.is_free_unit_machine(self.entry)
    }

    pub(crate) fn is_free_unit_machine(
        &self,
        machine: MachineId,
    ) -> Result<bool, diagnostics::Diagnostic> {
        let (function, _) = self.machine_entry_facts(machine)?;
        Ok(matches!(
            function.result,
            operation_operands::values::AbstractFunctionResult::Unit
        ) && function.entry_claims.is_empty()
            && function.parameters.is_empty()
            && function.structural_parameters.is_empty())
    }

    pub fn entry_call_plan(&self) -> Option<&calling_conventions::CallPlan> {
        self.physical_facts()
            .contracts
            .function_abi(self.entry)
            .map(|abi| &abi.call_plan)
    }

    pub(crate) fn entry_facts(
        &self,
    ) -> Result<
        (
            &target_vocabulary::publication::EmissionFunctionFacts,
            &target_vocabulary::LegalizedFunctionAbi,
        ),
        diagnostics::Diagnostic,
    > {
        self.machine_entry_facts(self.entry)
    }

    fn machine_entry_facts(
        &self,
        machine: MachineId,
    ) -> Result<
        (
            &target_vocabulary::publication::EmissionFunctionFacts,
            &target_vocabulary::LegalizedFunctionAbi,
        ),
        diagnostics::Diagnostic,
    > {
        let absent = || {
            diagnostics::Diagnostic::error("entry has no current function or calling contract")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        };
        let functions = &self.emission_facts().program.functions;
        let index = functions
            .binary_search_by_key(&machine, |row| row.machine)
            .map_err(|_| absent())?;
        let function = &functions[index];
        let abi = self
            .physical_facts()
            .contracts
            .function_abi(machine)
            .ok_or_else(absent)?;
        Ok((function, abi))
    }

    /// Audit inputs for the root body before any private functions were composed.
    pub fn retained_body_replay(&self) -> Option<&crate::FragmentReplay> {
        self.composition_source
            .as_deref()
            .unwrap_or(self)
            .fragment_replay
            .as_ref()
    }

    /// Borrows the retained producer for the root object, including after
    /// private-body composition. Private bodies retain their own producers.
    pub fn retained_fragment_source(
        &self,
    ) -> Option<&published_object::StagedOptimizedRelocationFreeObjectContainer> {
        self.retained_body_replay()
            .map(crate::FragmentReplay::fragment_source)
    }

    pub fn native_instruction_source_rows(&self) -> Option<NativeInstructionSourceRows<'_>> {
        let physical = &self.retained_body_replay()?.original_encoding()?.physical;
        Some(NativeInstructionSourceRows {
            selected: physical,
            physical: physical
                .machine
                .functions()
                .iter()
                .flat_map(|function| {
                    function
                        .instructions()
                        .map(move |instruction| (function.machine, instruction.instruction))
                })
                .collect(),
        })
    }

    pub(crate) fn installed_entry_execution(
        &self,
    ) -> Option<&provider_cohorts::AdmittedInstalledEntryExecution> {
        self.emission_input
            .installation_authority()
            .installed_entry_execution()
    }

    pub fn installation_environment_assumptions(
        &self,
    ) -> Vec<&installation_conditions::InstallationEnvironmentAssumption> {
        fn collect<'a>(
            object: &'a ObjectArtifact,
            rows: &mut Vec<&'a installation_conditions::InstallationEnvironmentAssumption>,
        ) {
            let source = object.composition_source.as_deref().unwrap_or(object);
            for scope in source
                .emission_input
                .installation_authority()
                .installed_interrupts()
                .scopes()
            {
                rows.extend(scope.installation_assumptions());
            }
            for private in object.private_functions.iter() {
                collect(&private.body, rows);
            }
        }
        let mut rows = Vec::new();
        collect(self, &mut rows);
        if rows.len() > 1 {
            // Sort by the cheap `(entry, installation, condition_tag)` key so
            // full structural equality deduplication only scans within each
            // equal-key run instead of O(N^2) across all rows.
            rows.sort_unstable_by_key(|row| (row.entry(), row.installation(), row.condition_tag()));
            let mut write_index = 0usize;
            let mut run_start = 0usize;
            let mut read_index = 0usize;
            while read_index < rows.len() {
                let candidate = rows[read_index];
                let candidate_key = (
                    candidate.entry(),
                    candidate.installation(),
                    candidate.condition_tag(),
                );
                if write_index == 0 {
                    rows[0] = candidate;
                    write_index = 1;
                    run_start = 0;
                    read_index += 1;
                    continue;
                }
                let previous = rows[write_index - 1];
                let previous_key = (
                    previous.entry(),
                    previous.installation(),
                    previous.condition_tag(),
                );
                if candidate_key != previous_key {
                    run_start = write_index;
                    rows[write_index] = candidate;
                    write_index += 1;
                } else if !rows[run_start..write_index].contains(&candidate) {
                    rows[write_index] = candidate;
                    write_index += 1;
                }
                read_index += 1;
            }
            rows.truncate(write_index);
        }
        rows
    }

    pub const fn physical_entry_binding(&self) -> Option<&crate::PhysicalEntryBinding> {
        self.physical_entry.as_ref()
    }

    pub fn byte_literal_pool(&self) -> Option<&ObjectByteLiteralPool> {
        self.byte_literal_pool.as_deref()
    }

    pub const fn hosted_receiver_binding(&self) -> Option<&AdmittedHostedReceiver> {
        match &self.hosted_entry {
            Some(entry) => entry.context().receiver(),
            None => None,
        }
    }
    pub const fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }

    pub const fn target(&self) -> NativeTarget {
        self.target
    }

    /// Returns the retained deployment, never inferred from machine geometry.
    pub const fn profile(&self) -> Option<target::TargetProfile> {
        self.profile
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub(crate) const fn compiled_root_entry(&self) -> MachineId {
        match self.cohort_primary_entry {
            Some(entry) => entry,
            None => self.entry,
        }
    }

    pub fn select_hosted_cohort_entry(
        &mut self,
        entry: MachineId,
    ) -> Result<(), diagnostics::Diagnostic> {
        let invalid = |reason: &str| {
            diagnostics::Diagnostic::error(reason)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        };
        if self.physical_entry.is_some()
            || self.hosted_entry.is_some()
            || self.cohort_dispatch.is_some()
            || self.function_on_machine(entry).is_none()
        {
            return Err(invalid(
                "cohort entry selection requires a pre-hosted object containing the requested function",
            ));
        }
        // Stack planning distinguishes a cohort member from a standalone
        // entry even when both machine IDs are the compiled root.
        self.cohort_primary_entry.get_or_insert(self.entry);
        self.entry = entry;
        if !self.has_free_unit_entry()? {
            return Err(invalid("cohort entry must be a free Unit machine"));
        }
        Ok(())
    }

    /// Rejoins the functions selected for native execution with this object.
    /// Objects without retained admission return no scope; their consumers
    /// must validate the full module or refuse, rather than assume no work.
    pub fn native_execution_scope(
        &self,
        identity: terminal_psi::TerminalPsiIdentity,
        selected_provider_closure: [u8; 32],
    ) -> Result<Option<&native_execution_reach::ExecutionReach>, &'static str> {
        let facts = self.emission_facts().admission.entry_facts();
        facts.selected_terminal_entry(identity, self.compiled_root_entry(), self.target)?;
        facts.native_execution_scope_for(
            identity,
            self.target,
            self.compiled_root_entry(),
            selected_provider_closure,
        )
    }

    pub fn validate_terminal_entry(
        &self,
        identity: terminal_psi::TerminalPsiIdentity,
    ) -> Result<(), &'static str> {
        let entry = self.emission_facts().admission.entry_facts();
        if self.psi != identity || !entry.has_entry_body(self.entry) {
            return Err("native object entry has no exact Terminal body or identity");
        }
        let installed_entry = entry.selected_terminal_entry(identity, self.entry, self.target)?;
        let selected_entry = if let Some(entry) = installed_entry {
            entry
        } else {
            match entry.original_entry() {
                Some(terminal_psi::TargetMachineCallable::Machine(machine)) => machine,
                Some(terminal_psi::TargetMachineCallable::Boundary(_)) | None => {
                    return Err("native entry requires retained deployment selection");
                }
            }
        };
        if selected_entry != self.entry {
            return Err("native object entry substituted the exact installed Terminal member");
        }
        Ok(())
    }

    pub fn object(&self) -> &ObjectPlan {
        &self.object
    }

    pub fn relocations(&self) -> &RelocationPlan {
        &self.relocations
    }

    pub fn text_bytes(&self) -> &[u8] {
        &self.text_bytes
    }

    pub fn data_bytes(&self) -> &[u8] {
        &self.data_bytes
    }

    pub fn functions(&self) -> &[ObjectFunction] {
        &self.functions
    }

    fn function_index_on_machine(&self, machine: MachineId) -> Option<usize> {
        if let Ok(index) = usize::try_from(machine.get().saturating_sub(1))
            && let Some(function) = self.functions.get(index)
            && function.machine == machine
        {
            return Some(index);
        }
        self.functions
            .iter()
            .position(|function| function.machine == machine)
    }

    pub fn function_on_machine(&self, machine: MachineId) -> Option<&ObjectFunction> {
        self.function_index_on_machine(machine)
            .map(|function_index| &self.functions[function_index])
    }

    pub fn borrowed_storage_layouts(&self) -> &runtime_abi::NativeBorrowedStorageLayouts {
        &self.physical_facts().contracts.borrowed_storage_layouts
    }

    pub fn private_functions(&self) -> &[ObjectCompilerPrivateFunction] {
        &self.private_functions
    }

    pub(crate) fn entry_function(&self) -> &ObjectFunction {
        self.function_on_machine(self.entry)
            .expect("artifact construction requires one entry function")
    }

    pub fn boundary_settlements(&self) -> &[ObjectBoundarySettlement] {
        &self.boundary_settlements
    }

    pub fn foreign_calls(&self) -> &[ObjectForeignCall] {
        &self.foreign_calls
    }

    pub fn port_effects(&self) -> &[ObjectPortEffect] {
        &self.port_effects
    }

    pub fn semantic_code_attribution(&self) -> &[ObjectCodeAttribution] {
        &self.semantic_code_attribution
    }

    pub fn semantic_code_attribution_for_machine(
        &self,
        machine: MachineId,
    ) -> &[ObjectCodeAttribution] {
        let Some(function_index) = self.function_index_on_machine(machine) else {
            return &[];
        };
        let Some(range) = self.machine_attribution_ranges.get(function_index).cloned() else {
            return &self.semantic_code_attribution;
        };
        &self.semantic_code_attribution[range]
    }

    pub fn semantic_code_attribution_for_ordinal(
        &self,
        machine: MachineId,
        operation_ordinal: usize,
    ) -> &[ObjectCodeAttribution] {
        let machine_rows = self.semantic_code_attribution_for_machine(machine);
        let start_index = machine_rows
            .partition_point(|row| row.attribution.operation_ordinal < operation_ordinal);
        let end_index = machine_rows
            .partition_point(|row| row.attribution.operation_ordinal <= operation_ordinal);
        &machine_rows[start_index..end_index]
    }

    /// Returns whether any `.text` relocation `[r_start, r_start + r_width)` intersects `[start, end)`.
    pub fn has_text_relocation_in_range(&self, start: usize, end: usize) -> bool {
        text_relocation_spans_hit(&self.text_relocation_spans, start, end)
    }

    // Build a prefix-max interval index over `.text` relocations: after sorting
    // by `span_start`, we replace each `span_end` with `max(end[0..=i])`. Then
    // any interval with `span_start < query_end` intersects `[query_start, query_end)`
    // iff the last such interval has `prefix_max_end > query_start`.
    pub(crate) fn build_text_relocation_spans(relocations: &RelocationPlan) -> Vec<(usize, usize)> {
        let mut spans = relocations
            .records()
            .filter_map(|(_, relocation)| {
                (relocation.section == native_object::SectionKind::Text).then_some((
                    relocation.offset,
                    relocation.offset.saturating_add(relocation.byte_width),
                ))
            })
            .collect::<Vec<_>>();
        if !spans.is_sorted_by_key(|&(span_start, _)| span_start) {
            spans.sort_unstable_by_key(|&(span_start, _)| span_start);
        }
        let mut running_max_end = 0usize;
        for (_, span_end) in &mut spans {
            if *span_end > running_max_end {
                running_max_end = *span_end;
            } else {
                *span_end = running_max_end;
            }
        }
        spans
    }
}

fn text_relocation_spans_hit(spans: &[(usize, usize)], start: usize, end: usize) -> bool {
    let candidate_count = spans.partition_point(|&(span_start, _)| span_start < end);
    candidate_count > 0 && spans[candidate_count - 1].1 > start
}

pub struct NativeInstructionSourceRows<'a> {
    pub selected: &'a post_allocation_machine::PostAllocationMachineProgram,
    pub physical: Vec<(MachineId, selected_instructions::SelectedInstructionId)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectFunction {
    pub location: published_object::ObjectFunctionLocation,
    pub assembly_verbatim: bool,
    pub attachment: Option<semantic_vocabulary::StructuralTypeId>,
    pub scalar_abi: Option<target_vocabulary::ScalarFunctionAbi>,
    pub mixed_structural_scalar_abi: Option<target_vocabulary::MixedStructuralScalarFunctionAbi>,
    pub parameter_abi: Option<machine_code::ParameterFunctionAbiRecord>,
    pub provenance: TerminalPsiProvenance,
    pub unit_stack: Option<ObjectUnitStack>,
    pub scalar_stack: Option<ObjectScalarStack>,
    pub unit_call_stacks: Vec<ObjectUnitCallStack>,
    pub scalar_call_stacks: Vec<ObjectScalarCallStack>,
    pub internal_unit_calls: Vec<machine_code::InternalUnitCallRecord>,
    pub unit_parameters: Vec<machine_code::UnitParameterRecord>,
    pub unit_parameter_homes: Vec<machine_code::UnitParameterHomeRecord>,
    pub scalar_structural_parameters: Vec<machine_code::UnitParameterRecord>,
    pub scalar_structural_parameter_homes: Vec<machine_code::UnitParameterHomeRecord>,
}

impl std::ops::Deref for ObjectFunction {
    type Target = published_object::ObjectFunctionLocation;

    fn deref(&self) -> &Self::Target {
        &self.location
    }
}
impl AsRef<published_object::ObjectFunctionLocation> for ObjectFunction {
    fn as_ref(&self) -> &published_object::ObjectFunctionLocation {
        &self.location
    }
}
impl ObjectFunction {
    pub fn call_arguments(
        &self,
    ) -> impl Iterator<Item = &machine_code::InternalUnitCallArgumentRecord> + '_ {
        machine_code::unit_call_arguments(&self.internal_unit_calls)
    }
}

impl ObjectFunction {
    pub fn scalar_structural_parameter(
        &self,
        place: semantic_vocabulary::PlaceId,
    ) -> Option<&machine_code::UnitParameterRecord> {
        self.scalar_structural_parameters
            .iter()
            .find(|parameter| parameter.place == place)
    }

    pub fn bytes<'artifact>(&self, artifact: &'artifact ObjectArtifact) -> &'artifact [u8] {
        &artifact.text_bytes[self.text_offset..self.text_offset + self.byte_count]
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectCompilerPrivateFunction {
    pub identity: function_identity::MachineFunctionIdentity,
    pub source_psi: TerminalPsiIdentity,
    pub function: ObjectPrivateFunctionEntry, // Points to `entry_bridge` when present, otherwise the body's entry function.
    pub body: std::sync::Arc<ObjectArtifact>, // Original uncomposed private artifact.
    pub entry_bridge: Option<published_object::NativeEntryBridge>,
    pub entry_effects: calling_conventions::StateEffectsEvidence,
    pub inbound: calling_conventions::BoundaryEntryPlan,
    pub inbound_ordinals: Vec<u32>,
    pub text_offset: usize, // 16-byte aligned base of `body`'s `.text` in the composed artifact.
    pub data_offset: usize, // 16-byte aligned base of `body`'s `.data` in the composed artifact.
    pub symbol_bindings: arena::Arena<PrivateObjectSymbolBinding>, // Maps `body`-local symbol handles to composed handles.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectPrivateFunctionEntry {
    pub machine: MachineId,
    pub scalar_abi: Option<target_vocabulary::ScalarFunctionAbi>,
    pub symbol: ObjectSymbolHandle,
    pub text_offset: usize,
    pub byte_count: usize,
}

impl ObjectPrivateFunctionEntry {
    pub(crate) fn from_function(
        function: &ObjectFunction,
        symbol: ObjectSymbolHandle,
        text_offset: usize,
    ) -> Self {
        Self {
            machine: function.machine,
            scalar_abi: function.scalar_abi.clone(),
            symbol,
            text_offset,
            byte_count: function.byte_count,
        }
    }

    pub fn bytes<'artifact>(&self, artifact: &'artifact ObjectArtifact) -> &'artifact [u8] {
        &artifact.text_bytes[self.text_offset..self.text_offset + self.byte_count]
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PrivateObjectSymbolBinding {
    pub local: ObjectSymbolHandle,
    pub linked: ObjectSymbolHandle,
}

pub struct PrivateFunctionObject {
    pub identity: function_identity::MachineFunctionIdentity,
    pub body: std::sync::Arc<ObjectArtifact>,
    pub entry_bridge: Option<published_object::NativeEntryBridge>,
    pub entry_effects: calling_conventions::StateEffectsEvidence,
    pub inbound: calling_conventions::BoundaryEntryPlan,
    pub inbound_ordinals: Vec<u32>,
}

impl ObjectCompilerPrivateFunction {
    pub fn bytes<'artifact>(&self, artifact: &'artifact ObjectArtifact) -> &'artifact [u8] {
        self.function.bytes(artifact)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjectUnitCallStack {
    pub owner: CallSiteOwner,
    pub target: MachineId,
    pub text_offset: usize,
    pub active_frame_bytes: u32,
    pub transient_bytes: u32,
    pub caller_live_bytes: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjectScalarCallStack {
    pub owner: CallSiteOwner,
    pub target: MachineId,
    pub text_offset: usize,
    pub caller_live_bytes: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjectUnitStack {
    pub frame_bytes: u32,
    pub local_peak_bytes: u32,
    pub stack_alignment: u32,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ObjectScalarStack {
    pub local_peak_bytes: u32,
    pub stack_alignment: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectBoundarySettlement {
    pub machine: MachineId,
    pub settlement: BoundarySettlementRecord,
    pub text_offset: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectPortEffect {
    pub machine: MachineId,
    pub effect: PortEffectRecord,
    pub text_offset: usize,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ObjectCodeAttribution {
    pub machine: MachineId,
    pub attribution: SemanticCodeAttribution,
    pub text_offset: usize,
}

#[cfg(test)]
mod indexed_lookup_tests {
    use super::*;
    use native_object::{
        ObjectSymbolHandle, RelocationKind, RelocationOrigin, RelocationRecord, SectionKind,
    };

    #[test]
    fn text_relocation_prefix_max_index_matches_exhaustive_intersection() {
        let mut plan = RelocationPlan::with_target(NativeTarget::linux_x64());
        let raw_intervals = [
            (40usize, 4usize),
            (10usize, 12usize),
            (12usize, 4usize),
            (25usize, 0usize),
            (60usize, 8usize),
            (10usize, 2usize),
        ];
        let origin = RelocationOrigin::Materialization {
            object_symbol_handle: ObjectSymbolHandle::from_arena_index(0),
        };
        for &(offset, byte_width) in &raw_intervals {
            plan.push_record(RelocationRecord {
                origin,
                section: SectionKind::Text,
                offset,
                byte_width,
                symbol_handle: ObjectSymbolHandle::from_arena_index(0),
                addend: 0,
                kind: RelocationKind::X86_64Relative32,
            });
        }
        // Data-section relocation must be ignored by the `.text` index.
        plan.push_record(RelocationRecord {
            origin,
            section: SectionKind::Data,
            offset: 0,
            byte_width: 100,
            symbol_handle: ObjectSymbolHandle::from_arena_index(0),
            addend: 0,
            kind: RelocationKind::Absolute64,
        });
        let spans = ObjectArtifact::build_text_relocation_spans(&plan);
        for query_start in 0..=75 {
            for query_end in query_start..=75 {
                let expected = raw_intervals.iter().any(|&(r_start, r_width)| {
                    let r_end = r_start.saturating_add(r_width);
                    query_start < r_end && r_start < query_end
                });
                assert_eq!(
                    text_relocation_spans_hit(&spans, query_start, query_end),
                    expected,
                    "mismatch for [{query_start}, {query_end})"
                );
            }
        }
    }
}
