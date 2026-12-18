// We bind, prepare, and verify UEFI x86-64 physical entry wrappers (`omega_physical_entry`)
// that switch from the firmware arrival stack onto a private BSS-backed stack before calling
// the sealed body.
//
// `bind_encoded_physical_entry` attaches an `EncodedPhysicalEntry` to an `ObjectArtifact` and
// places its `PhysicalEntryRequirements` against `original_bss_bytes()`. `validate_binding`
// recomputes the entry bridge request, body stack demand, installed root reserve, and
// requirements from scratch and verifies both the bridge and `StackSwitch` bytes. `prepare`
// extends BSS with a 24-byte `omega_physical_saved_state` slot (`SavedStack` +0,
// `SavedAccumulator` +8, `SavedScratch` +16) followed by the aligned private stack and
// `omega_physical_stack_top`, appends the stack-switch wrapper to `.text`, and emits
// `X86_64Relative32` fixups. After linking, `validate_image` re-resolves those rel32
// displacements against final virtual addresses and verifies the PE entry point.

use crate::entries::callable_entry_transport::native_entry_request;
use crate::object_artifact::stack_demand::derive_body_stack_demand;
use calling_conventions::BoundaryEntryPlan;
use diagnostics::Diagnostic;
use native_object::{
    ObjectPlan, ObjectSymbolHandle, RelocationKind, RelocationOrigin, SectionKind, SectionPlan,
    SymbolKind, SymbolPlan, SymbolSection,
};
use published_object::NativeEntryBridge;
use semantic_vocabulary::MachineId;

use crate::ObjectArtifact;
use crate::entries::hosted_unit_entry::{EntrySurface, PreparedEntry};

#[path = "requirements/requirements.rs"]
mod requirements;

use physical_recipes::physical_stack_switch::{Destination, StackSwitch};
pub use requirements::{
    InstalledPhysicalCpuRequirement, PhysicalEntryRequirements, PhysicalEntryStackRequirement,
};

#[cfg(test)]
mod tests;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PhysicalEntryBinding {
    entry: MachineId,
    semantic_entry: MachineId,
    installed_reserve_bytes: u64,
    plan: BoundaryEntryPlan,
    bridge: NativeEntryBridge,
    body_demand: crate::StackDemand,
    arrival_stack: target::TargetEntryStackGuarantee,
    stack_switch: StackSwitch,
    requirements: PhysicalEntryRequirements,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalEntryPartitions {
    pub retained_start_offset: u64, // End of the body's original BSS before physical entry storage.
    pub saved_state_offset: u64, // Aligned BSS offset of the 24-byte `omega_physical_saved_state` slot.
    pub stack_offset: u64,       // Aligned BSS offset where the private stack begins.
    pub stack_byte_count: u64,   // Aligned stack size (>= `minimum_stack_bytes` and total demand).
    pub end_offset: u64, // `stack_offset + stack_byte_count`; `omega_physical_stack_top` and total BSS size.
}

impl PhysicalEntryBinding {
    pub fn requirements(&self) -> &PhysicalEntryRequirements {
        &self.requirements
    }

    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub const fn semantic_entry(&self) -> MachineId {
        self.semantic_entry
    }

    pub const fn installed_reserve_bytes(&self) -> u64 {
        self.installed_reserve_bytes
    }

    pub const fn plan(&self) -> &BoundaryEntryPlan {
        &self.plan
    }

    pub const fn arrival_stack(&self) -> &target::TargetEntryStackGuarantee {
        &self.arrival_stack
    }

    pub fn stack_overhead_bytes(&self) -> u64 {
        u64::from(self.bridge.frame_bytes())
            + u64::from(self.bridge.call_stack_bias())
            + self.stack_switch.stack_overhead_bytes()
    }

    pub fn partitions(
        &self,
        existing_bss_bytes: u64,
    ) -> Result<PhysicalEntryPartitions, Diagnostic> {
        requirements::partitions(
            existing_bss_bytes,
            &self.plan,
            &self.body_demand,
            &self.bridge,
            &self.stack_switch,
            &self.arrival_stack,
            self.installed_reserve_bytes,
        )
    }
}

impl PhysicalEntryPartitions {
    fn derive(
        existing_bss_bytes: u64,
        alignment: u64,
        stack_demand: u64,
        minimum_stack_bytes: u64,
    ) -> Result<Self, Diagnostic> {
        let saved_state_offset = align(existing_bss_bytes, alignment)?;
        let stack_offset = align(
            saved_state_offset
                .checked_add(24)
                .ok_or_else(|| invalid("saved entry state extent overflows"))?,
            alignment,
        )?;
        let stack_byte_count = align(stack_demand.max(minimum_stack_bytes), alignment)?;
        let end_offset = stack_offset
            .checked_add(stack_byte_count)
            .ok_or_else(|| invalid("private entry stack extent overflows"))?;
        Ok(Self {
            retained_start_offset: existing_bss_bytes,
            saved_state_offset,
            stack_offset,
            stack_byte_count,
            end_offset,
        })
    }
}

pub type EncodedPhysicalEntry = published_object::PhysicalProgramObject<
    physical_recipes::physical_entry::PhysicalEntryContext<
        program_entry_contracts::AdmittedPhysicalEntry,
        program_entry_contracts::ProgramEntryPhysicalContractPlan,
    >,
>;

pub fn bind_encoded_physical_entry(
    artifact: &mut ObjectArtifact,
    encoded: EncodedPhysicalEntry,
) -> Result<(), Diagnostic> {
    let (plan, bridge, stack_switch) = encoded.into_parts();
    let selection = plan.selection.as_ref();
    if artifact.physical_entry.is_some() || artifact.hosted_entry.is_some() {
        return Err(invalid("object already has an arrival binding"));
    }
    if artifact.psi() != selection.psi
        || artifact.entry() != selection.adapter
        || artifact.target() != plan.target
        || artifact.profile != Some(target::TargetProfile::UefiX64)
    {
        return Err(invalid(
            "physical entry plan belongs to another body or target",
        ));
    }
    // Only storage placement remains: stack size, effects, calls and frame
    // geometry were fixed before encoding the executable program.
    let requirements = requirements::place(plan.requirements, artifact.original_bss_bytes()?)?;
    artifact.physical_entry = Some(PhysicalEntryBinding {
        entry: selection.adapter,
        semantic_entry: selection.semantic_entry,
        installed_reserve_bytes: plan.installed_reserve_bytes,
        plan: plan.plan,
        bridge,
        body_demand: plan.body_demand,
        arrival_stack: plan.arrival_stack,
        stack_switch,
        requirements,
    });
    Ok(())
}

pub(crate) fn validate_binding(artifact: &ObjectArtifact) -> Result<(), Diagnostic> {
    let Some(binding) = &artifact.physical_entry else {
        return Ok(());
    };
    if binding.entry != artifact.entry || artifact.hosted_entry.is_some() {
        return Err(invalid("selected ordinary body or arrival kind changed"));
    }
    // Avoid heap allocation for ordinary entry signatures with <= 16 parameters.
    let params = &binding.bridge.request().parameters;
    let mut stack_ordinals = [0u32; 16];
    let mut heap_ordinals = Vec::new();
    let ordinals: &[u32] = if params.len() <= stack_ordinals.len() {
        for (slot, (_, parameter)) in stack_ordinals.iter_mut().zip(params.iter()) {
            *slot = parameter.inbound_ordinal;
        }
        &stack_ordinals[..params.len()]
    } else {
        heap_ordinals.reserve_exact(params.len());
        heap_ordinals.extend(
            params
                .iter()
                .map(|(_, parameter)| parameter.inbound_ordinal),
        );
        &heap_ordinals
    };
    let request = native_entry_request(artifact, &binding.plan, ordinals)
        .map_err(|error| invalid(&error.to_string()))?;
    if request != *binding.bridge.request() {
        return Err(invalid(
            "physical plan differs from the retained body transport",
        ));
    }
    crate::published_entry_bytes::verify_entry_bridge_bytes(
        &binding.bridge,
        binding.bridge.bytes(),
    )
    .map_err(|error| invalid(&error.to_string()))?;
    let demand = derive_body_stack_demand(artifact, artifact.entry)
        .map_err(|error| invalid(&format!("ordinary body stack demand: {error}")))?;
    let installed_reserve = crate::object_artifact::installed_stack::root_reserve(
        artifact,
        installation_conditions::InstalledPhysicalStackRoot {
            semantic_entry: binding.semantic_entry,
            adapter: binding.entry,
        },
    )
    .map_err(|error| invalid(&error.to_string()))?;
    if binding.requirements.contract().boundary_entry_plan() != &binding.plan
        || binding.requirements.contract().guaranteed_entry_stack() != Some(&binding.arrival_stack)
        || installed_reserve != binding.installed_reserve_bytes
        || demand != binding.body_demand
    {
        return Err(invalid("private stack differs from its exact invocation"));
    }
    let expected_memory = requirements::derive(
        artifact,
        binding.semantic_entry,
        binding.requirements.contract(),
        &demand,
        &binding.bridge,
        &binding.stack_switch,
        installed_reserve,
    )?;
    if binding.requirements != expected_memory {
        return Err(invalid("private stack differs from its exact invocation"));
    }
    binding.stack_switch.validate_bridge(&binding.bridge)?;
    crate::published_entry_bytes::verify_stack_switch_bytes(
        &binding.stack_switch,
        &binding.stack_switch.bytes,
    )
}

fn prepare_metadata(
    artifact: &ObjectArtifact,
) -> Result<
    (
        ObjectPlan,
        PhysicalEntryPartitions,
        native_object::RelocationPlan,
        ObjectSymbolHandle,
        usize,
    ),
    Diagnostic,
> {
    let binding = artifact
        .physical_entry
        .as_ref()
        .ok_or_else(|| invalid("physical entry binding is missing"))?;
    let (mut object, partitions, saved_state, stack_top) = provision_stack(artifact, binding)?;
    let (symbol, offset) = crate::entries::hosted_unit_entry::install_entry_shim_metadata(
        &mut object,
        artifact.text_bytes.len(),
        binding.stack_switch.bytes.len(),
        "omega_physical_entry",
        &|| invalid("object has no text section"),
    )?;
    let mut relocations = artifact.relocations.clone();
    for (_, fixup) in binding.stack_switch.fixups.iter() {
        let (destination, addend) = match fixup.destination {
            Destination::SavedStack => (saved_state, 0),
            Destination::SavedAccumulator => (saved_state, 8),
            Destination::SavedScratch => (saved_state, 16),
            Destination::StackTop => (stack_top, 0),
            Destination::Body => (artifact.entry_function().symbol, 0),
        };
        relocations.push_record(native_object::RelocationRecord {
            origin: RelocationOrigin::Materialization {
                object_symbol_handle: symbol,
            },
            section: SectionKind::Text,
            offset: offset
                .checked_add(fixup.field)
                .ok_or_else(|| invalid("physical call offset overflows"))?,
            byte_width: 4,
            symbol_handle: destination,
            addend,
            kind: RelocationKind::X86_64Relative32,
        });
    }
    Ok((object, partitions, relocations, symbol, offset))
}

pub(crate) fn prepare(artifact: &ObjectArtifact) -> Result<PreparedEntry, Diagnostic> {
    let binding = artifact
        .physical_entry
        .as_ref()
        .ok_or_else(|| invalid("physical entry binding is missing"))?;
    let (object, _partitions, relocations, symbol, offset) = prepare_metadata(artifact)?;
    let mut text = Vec::with_capacity(artifact.text_bytes.len() + binding.stack_switch.bytes.len());
    text.extend_from_slice(&artifact.text_bytes);
    text.extend_from_slice(&binding.stack_switch.bytes);
    Ok(PreparedEntry {
        object,
        text,
        relocations,
        shim: EntrySurface::Physical.shim(symbol, offset),
    })
}

pub(crate) fn generated_state_effects(
    artifact: &ObjectArtifact,
) -> Option<(
    &physical_recipes::physical_stack_switch::StackSwitch,
    &calling_conventions::StateEffectsEvidence,
)> {
    let binding = artifact.physical_entry.as_ref()?;
    Some((
        &binding.stack_switch,
        &binding.stack_switch.complete_effects,
    ))
}

pub(crate) fn validate_image(
    artifact: &ObjectArtifact,
    object: &ObjectPlan,
    text: &[u8],
    relocations: &native_object::RelocationPlan,
    symbol: ObjectSymbolHandle,
    offset: usize,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let binding = artifact
        .physical_entry
        .as_ref()
        .ok_or_else(|| invalid("image has no retained physical binding"))?;
    let end = offset
        .checked_add(binding.stack_switch.bytes.len())
        .ok_or_else(|| invalid("physical entry extent overflows"))?;
    if binding.entry != artifact.entry
        || object.layout.entry_symbol != symbol
        || offset != artifact.text_bytes.len()
        || text.get(offset..end) != Some(binding.stack_switch.bytes.as_slice())
        || !crate::entries::hosted_unit_entry::unique_region(
            object,
            symbol,
            offset,
            binding.stack_switch.bytes.len(),
            output,
        )
    {
        return Err(invalid("physical entry lost its exact executable region"));
    }
    if text.len() != end || text[..offset] != *artifact.text_bytes.as_slice() {
        return Err(invalid("physical stack residences or relocations changed"));
    }
    let (expected_object, partitions, expected_relocations, _, _) = prepare_metadata(artifact)?;
    if expected_object != *object || expected_relocations != *relocations {
        return Err(invalid("physical stack residences or relocations changed"));
    }
    let bss = output.final_image_layout.bss_address;
    let alignment = u64::from(binding.plan.call.stack_alignment);
    if partitions.end_offset != output.bss_bytes as u64
        || [
            partitions.saved_state_offset,
            partitions.stack_offset,
            partitions.end_offset,
        ]
        .iter()
        .any(|offset| {
            bss.checked_add(*offset)
                .is_none_or(|address| !address.is_multiple_of(alignment))
        })
    {
        return Err(invalid(
            "private stack is not the exact aligned mapped BSS residence",
        ));
    }
    if artifact.retained_entry_storage.is_valid() {
        let marker = object.layout.symbols.get(artifact.retained_entry_storage);
        if marker.section != SymbolSection::Section(SectionKind::Bss)
            || marker.offset as u64 != partitions.retained_start_offset
            || marker.size != 0
        {
            return Err(invalid(
                "retained entry boundary does not exclude private alignment",
            ));
        }
        let destination = bss
            .checked_add(partitions.retained_start_offset)
            .ok_or_else(|| invalid("retained entry boundary overflows"))?;
        for (_, relocation) in relocations
            .records()
            .filter(|(_, row)| row.symbol_handle == artifact.retained_entry_storage)
        {
            let field_end = relocation
                .offset
                .checked_add(4)
                .ok_or_else(|| invalid("image observation field overflows"))?;
            let bytes: [u8; 4] = output
                .final_text_bytes
                .get(relocation.offset..field_end)
                .and_then(|bytes| bytes.try_into().ok())
                .ok_or_else(|| invalid("image observation field is truncated"))?;
            let origin = output
                .final_image_layout
                .text_address
                .checked_add(field_end as u64)
                .ok_or_else(|| invalid("image observation origin overflows"))?;
            if relocation.kind != RelocationKind::X86_64Relative32
                || relocation.section != SectionKind::Text
                || relocation.addend != 0
                || relocation.byte_width != 4
                || origin.checked_add_signed(i64::from(i32::from_le_bytes(bytes)))
                    != Some(destination)
            {
                return Err(invalid(
                    "image observation does not resolve to the retained suffix",
                ));
            }
        }
    }
    let mut expected = binding.stack_switch.bytes.clone();
    let text_address = output.final_image_layout.text_address;
    for (_, fixup) in binding.stack_switch.fixups.iter() {
        let (base, destination_offset) = match fixup.destination {
            Destination::SavedStack => (bss, partitions.saved_state_offset),
            Destination::SavedAccumulator => (bss, partitions.saved_state_offset + 8),
            Destination::SavedScratch => (bss, partitions.saved_state_offset + 16),
            Destination::StackTop => (bss, partitions.end_offset),
            Destination::Body => (text_address, artifact.entry_function().text_offset as u64),
        };
        let destination = base
            .checked_add(destination_offset)
            .ok_or_else(|| invalid("physical entry relocation destination overflows"))?;
        let origin = text_address
            .checked_add(offset as u64)
            .and_then(|address| address.checked_add(fixup.field as u64 + 4))
            .ok_or_else(|| invalid("physical entry relocation origin overflows"))?;
        let distance = i32::try_from(i128::from(destination) - i128::from(origin))
            .map_err(|_| invalid("physical entry residence is outside rel32 range"))?;
        expected[fixup.field..fixup.field + 4].copy_from_slice(&distance.to_le_bytes());
    }
    if output.final_text_bytes.get(offset..end) != Some(expected.as_slice())
        || !crate::entries::hosted_unit_entry::pe_entry_points_to(
            &output.bytes,
            artifact.target(),
            offset,
            &expected,
        )
    {
        return Err(invalid(
            "PE entry or physical call differs from the selected body",
        ));
    }
    Ok(())
}

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("physical image entry: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

fn align(bytes: u64, alignment: u64) -> Result<u64, Diagnostic> {
    if !alignment.is_power_of_two() {
        return Err(invalid("private stack alignment is not a power of two"));
    }
    bytes
        .checked_add(alignment - 1)
        .map(|bytes| bytes & !(alignment - 1))
        .ok_or_else(|| invalid("private stack alignment overflows"))
}

fn provision_stack(
    artifact: &ObjectArtifact,
    binding: &PhysicalEntryBinding,
) -> Result<
    (
        ObjectPlan,
        PhysicalEntryPartitions,
        ObjectSymbolHandle,
        ObjectSymbolHandle,
    ),
    Diagnostic,
> {
    let existing = artifact.original_bss()?;
    let partitions = binding.partitions(existing.map_or(0, |(_, size, _)| size as u64))?;
    let size = usize::try_from(partitions.end_offset)
        .map_err(|_| invalid("private stack exceeds host object coordinates"))?;
    let alignment = usize::from(binding.plan.call.stack_alignment);
    let mut object = artifact.object.clone();
    if let Some((handle, _, previous_alignment)) = existing {
        let section = object.layout.sections.get_mut(handle);
        section.size = size;
        section.alignment = previous_alignment.max(alignment);
    } else {
        object.layout.sections.insert(SectionPlan {
            kind: SectionKind::Bss,
            size,
            alignment,
        });
    }
    if artifact.retained_entry_storage.is_valid() {
        let marker = object
            .layout
            .symbols
            .get_mut(artifact.retained_entry_storage);
        marker.section = SymbolSection::Section(SectionKind::Bss);
        marker.offset = usize::try_from(partitions.retained_start_offset)
            .map_err(|_| invalid("retained entry boundary exceeds host coordinates"))?;
    }
    let mut symbol_at = |name: &str, offset: u64, size| -> Result<_, Diagnostic> {
        Ok(object.layout.symbols.insert(SymbolPlan {
            name: name.into(),
            section: SymbolSection::Section(SectionKind::Bss),
            offset: usize::try_from(offset)
                .map_err(|_| invalid("entry storage offset exceeds host coordinates"))?,
            size,
            kind: SymbolKind::Object,
        }))
    };
    let saved = symbol_at(
        "omega_physical_saved_state",
        partitions.saved_state_offset,
        24,
    )?;
    let stack_top = symbol_at("omega_physical_stack_top", partitions.end_offset, 0)?;
    Ok((object, partitions, saved, stack_top))
}
