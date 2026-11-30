use crate::NativeEntryBridge;
use crate::entries::callable_entry_transport::native_entry_request;
use crate::object_artifact::stack_demand::derive_body_stack_demand;
use calling_conventions::BoundaryEntryPlan;
use diagnostics::Diagnostic;
use native_object::{
    ObjectPlan, ObjectSymbolHandle, RelocationKind, RelocationOrigin, SectionKind, SectionPlan,
    SymbolKind, SymbolPlan, SymbolSection,
};
use semantic_vocabulary::MachineId;

use crate::ObjectArtifact;
use crate::entries::hosted_unit_entry::{EntrySurface, PreparedEntry};

mod requirements {
    use super::{PhysicalEntryPartitions, StackSwitch, invalid};
    use crate::NativeEntryBridge;
    use crate::{ObjectArtifact, StackDemand};
    use calling_conventions::BoundaryEntryPlan;
    use diagnostics::Diagnostic;
    use program_entry_contracts::ProgramEntryPhysicalContractPlan;
    use semantic_vocabulary::{MachineId, OperationId};

    mod cpu {
        use crate::ObjectArtifact;
        use diagnostics::Diagnostic;
        use semantic_vocabulary::{MachineId, OperationId};

        use physical_recipes::physical_entry::InstalledPhysicalCpuRequirement;

        pub(super) fn derive(
            artifact: &ObjectArtifact,
            scopes: &[(MachineId, OperationId)],
        ) -> Result<Option<InstalledPhysicalCpuRequirement>, Diagnostic> {
            if scopes.is_empty() {
                return Ok(None);
            }
            let invalid = super::super::invalid;
            if artifact.target().architecture != target::Architecture::X86_64 {
                return Err(invalid(
                    "installed physical CPU requirements have no supported transition",
                ));
            }
            let mut observed = vec![false; scopes.len()];
            for private in artifact.private_functions() {
                let Some(bridge) = &private.entry_bridge else {
                    continue;
                };
                let Some(plan) = bridge.installed_interrupt() else {
                    continue;
                };
                let execution = private.body.installed_entry_execution().ok_or_else(|| {
                    invalid("installed CPU transition has no admitted parent execution")
                })?;
                let operation = (execution.scope().machine(), execution.scope().operation());
                let Ok(index) = scopes.binary_search(&operation) else {
                    continue;
                };
                if bridge.request().target != artifact.target()
                    || private.body.psi() != artifact.psi()
                    || private.body.target() != artifact.target()
                    || bridge.request().inbound.call.entry_control
                        != calling_conventions::EntryControl::InterruptReturn
                    || !plan.has_canonical_geometry()
                {
                    return Err(invalid(
                        "installed CPU transition changed its physical owner or protocol",
                    ));
                }
                match plan.protocol {
                    runtime_abi::static_interrupts::InstalledInterruptProtocol::Acknowledgement
                    | runtime_abi::static_interrupts::InstalledInterruptProtocol::FatalContext {
                        ..
                    } => {
                        observed[index] = true;
                    }
                }
            }
            if observed.iter().any(|present| !present) {
                return Err(invalid(
                    "installed CPU requirement has no actual entry transition",
                ));
            }
            Ok(Some(
                InstalledPhysicalCpuRequirement::X86LongModeCpl0WithoutCet,
            ))
        }
    }

    pub use physical_recipes::physical_entry::InstalledPhysicalCpuRequirement;

    pub use physical_recipes::physical_stack_switch::PhysicalIncomingStackRequirement;

    pub use physical_recipes::physical_entry::PhysicalEntryStackRequirement;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct PhysicalEntryRequirements {
        psi: terminal_psi::TerminalPsiIdentity,
        target: target::NativeTarget,
        semantic_entry: MachineId,
        adapter: MachineId,
        contract: ProgramEntryPhysicalContractPlan,
        stack: PhysicalEntryStackRequirement,
        retained_storage: PhysicalEntryPartitions,
        installed_scopes: Vec<(MachineId, OperationId)>,
        installed_cpu: Option<InstalledPhysicalCpuRequirement>,
    }

    impl PhysicalEntryRequirements {
        pub const fn psi(&self) -> terminal_psi::TerminalPsiIdentity {
            self.psi
        }
        pub const fn target(&self) -> target::NativeTarget {
            self.target
        }
        pub const fn semantic_entry(&self) -> MachineId {
            self.semantic_entry
        }
        pub const fn adapter(&self) -> MachineId {
            self.adapter
        }
        pub fn contract(&self) -> &ProgramEntryPhysicalContractPlan {
            &self.contract
        }
        pub const fn stack(&self) -> PhysicalEntryStackRequirement {
            self.stack
        }
        pub const fn retained_storage(&self) -> PhysicalEntryPartitions {
            self.retained_storage
        }
        pub fn installed_scopes(&self) -> &[(MachineId, OperationId)] {
            &self.installed_scopes
        }
        pub const fn installed_cpu(&self) -> Option<InstalledPhysicalCpuRequirement> {
            self.installed_cpu
        }
    }

    pub(super) fn partitions(
        existing_bss_bytes: u64,
        plan: &BoundaryEntryPlan,
        demand: &StackDemand,
        bridge: &NativeEntryBridge,
        switch: &StackSwitch,
        arrival: &target::TargetEntryStackGuarantee,
        installed_reserve: u64,
    ) -> Result<PhysicalEntryPartitions, Diagnostic> {
        let stack_demand = demand
            .ceiling_bytes()
            .ok_or_else(|| {
                invalid("private entry requires an admitted finite foreign-stack bound")
            })?
            .checked_add(u64::from(bridge.frame_bytes()))
            .and_then(|bytes| bytes.checked_add(u64::from(bridge.call_stack_bias())))
            .and_then(|bytes| bytes.checked_add(switch.stack_overhead_bytes()))
            .and_then(|bytes| bytes.checked_add(arrival.admission_reserve_bytes()))
            .and_then(|bytes| bytes.checked_add(installed_reserve))
            .ok_or_else(|| invalid("private entry stack demand overflows"))?;
        PhysicalEntryPartitions::derive(
            existing_bss_bytes,
            u64::from(plan.call.stack_alignment),
            stack_demand,
            arrival.guaranteed_available_bytes(),
        )
    }

    pub(super) fn place(
        plan: physical_recipes::physical_entry::PlannedRequirements<
            program_entry_contracts::ProgramEntryPhysicalContractPlan,
        >,
        existing_bss: u64,
    ) -> Result<PhysicalEntryRequirements, Diagnostic> {
        let retained_storage = PhysicalEntryPartitions::derive(
            existing_bss,
            plan.alignment,
            plan.stack_bytes,
            plan.minimum_stack_bytes,
        )?;
        Ok(PhysicalEntryRequirements {
            psi: plan.psi,
            target: plan.target,
            semantic_entry: plan.semantic_entry,
            adapter: plan.adapter,
            contract: plan.contract,
            stack: plan.stack,
            retained_storage,
            installed_scopes: plan.installed_scopes,
            installed_cpu: plan.installed_cpu,
        })
    }

    pub(super) fn derive(
        artifact: &ObjectArtifact,
        semantic_entry: MachineId,
        contract: &ProgramEntryPhysicalContractPlan,
        demand: &StackDemand,
        bridge: &NativeEntryBridge,
        switch: &StackSwitch,
        installed_reserve: u64,
    ) -> Result<PhysicalEntryRequirements, Diagnostic> {
        if contract.target_slot().owner != target::TargetProfile::UefiX64
            || artifact.profile != Some(contract.target_slot().owner)
            || contract.target_slot().owner.native_target() != artifact.target()
        {
            return Err(invalid(
                "physical memory requirement changed its selected target contract",
            ));
        }
        let arrival = contract
            .guaranteed_entry_stack()
            .ok_or_else(|| invalid("physical memory requirement lost its arrival contract"))?;
        if !arrival.admits_demand(
            switch.incoming.bytes_below_entry_rsp,
            switch.incoming.caller_alignment,
        ) || switch.incoming.caller_alignment
            != u64::from(contract.boundary_entry_plan().call.stack_alignment)
        {
            return Err(invalid(
                "physical switch incoming demand changed its target contract",
            ));
        }
        let stack = PhysicalEntryStackRequirement::CheckedPrivateImage {
            incoming: switch.incoming,
            minimum_private_stack_bytes: arrival.guaranteed_available_bytes(),
        };
        let retained_storage = partitions(
            artifact.original_bss_bytes()?,
            contract.boundary_entry_plan(),
            demand,
            bridge,
            switch,
            arrival,
            installed_reserve,
        )?;
        let source = artifact.composition_source.as_deref().unwrap_or(artifact);
        let mut installed_scopes = Vec::new();
        for requirement in source
            .emission_input
            .installation_authority()
            .installed_stack_requirements()
        {
            let Some(arrival) = &requirement.arrival else {
                continue;
            };
            if arrival.physical_entry.semantic_entry != semantic_entry
                || arrival.physical_entry.adapter != artifact.entry()
                || requirement.psi != artifact.psi()
                || requirement.target != artifact.target()
            {
                return Err(invalid(
                    "physical memory requirement changed its installed occurrence",
                ));
            }
            installed_scopes.push((requirement.installation_machine, requirement.operation));
        }
        installed_scopes.sort_unstable();
        installed_scopes.dedup();
        let installed_cpu = cpu::derive(artifact, &installed_scopes)?;
        Ok(PhysicalEntryRequirements {
            psi: artifact.psi(),
            target: artifact.target(),
            semantic_entry,
            adapter: artifact.entry(),
            contract: contract.clone(),
            stack,
            retained_storage,
            installed_scopes,
            installed_cpu,
        })
    }
}

use physical_recipes::physical_stack_switch::{Destination, StackSwitch};
pub use requirements::{
    InstalledPhysicalCpuRequirement, PhysicalEntryRequirements, PhysicalEntryStackRequirement,
    PhysicalIncomingStackRequirement,
};

#[cfg(test)]
mod tests {
    use arena::Arena;
    use calling_conventions::{
        CallSignature, CallingPolicy, ValueShape, evaluate_ordinary_boundary_entry_plan,
    };
    use entry_planning::native_entry_bridge::{
        NativeEntryBridgeRequest, NativeEntryParameter, plan_native_entry_bridge,
    };

    #[test]
    fn retained_suffix_includes_alignment_after_nonempty_program_bss() {
        for existing in [0, 1, 15, 16, 17, 255, 4097] {
            let partitions = super::PhysicalEntryPartitions::derive(existing, 16, 131_073, 131_072)
                .expect("bounded partition geometry");
            assert_eq!(partitions.retained_start_offset, existing);
            assert!(partitions.retained_start_offset <= partitions.saved_state_offset);
            assert!(partitions.saved_state_offset + 24 <= partitions.stack_offset);
            assert_eq!(partitions.stack_byte_count, 131_088);
            assert_eq!(partitions.end_offset, partitions.stack_offset + 131_088);
            for aligned in [
                partitions.saved_state_offset,
                partitions.stack_offset,
                partitions.end_offset,
            ] {
                assert!(aligned.is_multiple_of(16));
            }
        }
        assert!(super::PhysicalEntryPartitions::derive(u64::MAX, 16, 128, 131_072).is_err());
        assert!(super::PhysicalEntryPartitions::derive(17, 3, 128, 131_072).is_err());
        assert!(super::PhysicalEntryPartitions::derive(17, 16, u64::MAX, 131_072).is_err());
    }

    #[test]
    fn private_stack_realizes_target_floor_and_larger_checked_demand() {
        let target = target::TargetSemantics::close_guaranteed_entry_stack::<target::UefiX86_64>(
            target::TargetProfile::UefiX64,
        )
        .unwrap();
        let floor = target.guaranteed_available_bytes();
        for (demand, expected) in [
            (0, floor),
            (4096, floor),
            (floor, floor),
            (floor + 1, floor + 16),
        ] {
            let partitions = super::PhysicalEntryPartitions::derive(17, 16, demand, floor).unwrap();
            assert_eq!(partitions.stack_byte_count, expected);
            assert_eq!(partitions.end_offset - partitions.stack_offset, expected);
            assert!(partitions.saved_state_offset + 24 <= partitions.stack_offset);
        }
        assert!(super::PhysicalEntryPartitions::derive(17, 16, 0, u64::MAX).is_err());
    }

    #[test]
    fn private_stack_prefix_copies_abi_stack_arguments_and_preserves_return() {
        use iced_x86::{Decoder, DecoderOptions, Mnemonic, Register};
        for parameter_count in [2, 6] {
            let signature = CallSignature {
                parameters: vec![ValueShape::integer(8, 8); parameter_count],
                result: Some(ValueShape::integer(8, 8)),
            };
            let plan =
                evaluate_ordinary_boundary_entry_plan(CallingPolicy::MicrosoftX64, &signature)
                    .unwrap();
            let mut parameters = Arena::with_capacity(parameter_count);
            for ordinal in 0..parameter_count {
                parameters.insert(NativeEntryParameter {
                    inbound_ordinal: ordinal as u32,
                    scalar_codec: 0,
                });
            }
            let physical = plan_native_entry_bridge(NativeEntryBridgeRequest {
                target: target::NativeTarget::uefi_x64(),
                internal: plan.plan().call.clone(),
                inbound: plan.plan().clone(),
                body_footprint: Some(calling_conventions::StateEffectsEvidence::empty()),
                parameters,
            })
            .unwrap();
            let switch = entry_planning::physical_stack_switch::plan(physical).unwrap();
            let (bridge, wrapper) =
                native_encoding::test_support::encode_physical_stack_switch(switch).unwrap();
            crate::published_entry_bytes::verify_stack_switch_bytes(&wrapper, &wrapper.bytes)
                .unwrap();
            let mut relocated = wrapper.bytes.clone();
            let field = wrapper.fixups.iter().next().unwrap().1.field;
            relocated[field..field + 4].copy_from_slice(&512_i32.to_le_bytes());
            crate::published_entry_bytes::verify_stack_switch_bytes(&wrapper, &relocated).unwrap();
            relocated[0] ^= 1;
            assert!(
                crate::published_entry_bytes::verify_stack_switch_bytes(&wrapper, &relocated)
                    .unwrap_err()
                    .message
                    .contains("outside its declared relocation fields")
            );
            assert_eq!(wrapper.incoming.bytes_below_entry_rsp, 0);
            assert_eq!(wrapper.incoming.caller_alignment, 16);
            assert_eq!(wrapper.incoming.caller_rsp_bias, 8);
            assert_eq!(
                wrapper.incoming.readable_bytes_from_entry_rsp,
                if parameter_count == 6 { 56 } else { 8 },
            );
            let instructions = Decoder::new(64, &wrapper.bytes, DecoderOptions::NONE)
                .into_iter()
                .take_while(|instruction| instruction.mnemonic() != Mnemonic::Ret)
                .collect::<Vec<_>>();
            assert!(
                instructions
                    .iter()
                    .all(|instruction| !instruction.is_invalid())
            );
            let call = instructions
                .iter()
                .position(|instruction| instruction.mnemonic() == Mnemonic::Call)
                .unwrap();
            assert_eq!(instructions[call - 2].op0_register(), Register::RAX);
            assert_eq!(instructions[call - 1].op0_register(), Register::R10);
            assert_eq!(instructions[call + 1].mnemonic(), Mnemonic::Mov);
            assert_eq!(instructions[call + 1].op0_register(), Register::RSP);
            assert_eq!(instructions.len(), call + 2);
            let bridge_offset = instructions[call].near_branch_target() as usize;
            assert_eq!(&wrapper.bytes[bridge_offset..], bridge.bytes());
            let copies = instructions
                .iter()
                .filter(|instruction| instruction.memory_base() == Register::R10)
                .map(|instruction| instruction.memory_displacement64())
                .collect::<Vec<_>>();
            assert_eq!(
                copies,
                if parameter_count == 6 {
                    vec![40, 48]
                } else {
                    vec![]
                }
            );
            assert!(
                copies
                    .iter()
                    .all(|offset| offset + 8 <= wrapper.incoming.readable_bytes_from_entry_rsp)
            );
            let switch = instructions
                .iter()
                .position(|instruction| {
                    instruction.mnemonic() == Mnemonic::Lea
                        && instruction.op0_register() == Register::RSP
                })
                .unwrap();
            assert!(instructions[..switch].iter().all(|instruction| !matches!(
                instruction.mnemonic(),
                Mnemonic::Push | Mnemonic::Call
            ) && instruction.memory_base()
                != Register::RSP));
            assert_eq!(
                wrapper.outgoing_frame_bytes,
                if parameter_count == 6 { 48 } else { 32 }
            );
            assert_eq!(
                wrapper.stack_overhead_bytes(),
                u64::from(wrapper.outgoing_frame_bytes) + 8
            );
        }
    }
}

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
    pub retained_start_offset: u64,
    pub saved_state_offset: u64,
    pub stack_offset: u64,
    pub stack_byte_count: u64,
    pub end_offset: u64,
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
    let ordinals = binding
        .bridge
        .request()
        .parameters
        .iter()
        .map(|(_, parameter)| parameter.inbound_ordinal)
        .collect::<Vec<_>>();
    let request = native_entry_request(artifact, &binding.plan, &ordinals)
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
    let expected_memory = requirements::derive(
        artifact,
        binding.semantic_entry,
        binding.requirements.contract(),
        &demand,
        &binding.bridge,
        &binding.stack_switch,
        installed_reserve,
    )?;
    if binding.requirements != expected_memory
        || binding.requirements.contract().boundary_entry_plan() != &binding.plan
        || binding.requirements.contract().guaranteed_entry_stack() != Some(&binding.arrival_stack)
        || installed_reserve != binding.installed_reserve_bytes
        || demand != binding.body_demand
    {
        return Err(invalid("private stack differs from its exact invocation"));
    }
    binding.stack_switch.validate_bridge(&binding.bridge)?;
    crate::published_entry_bytes::verify_stack_switch_bytes(
        &binding.stack_switch,
        &binding.stack_switch.bytes,
    )
}

pub(crate) fn prepare(artifact: &ObjectArtifact) -> Result<PreparedEntry, Diagnostic> {
    let binding = artifact
        .physical_entry
        .as_ref()
        .ok_or_else(|| invalid("physical entry binding is missing"))?;
    let (mut object, _partitions, saved_state, stack_top) = provision_stack(artifact, binding)?;
    let mut text = artifact.text_bytes.clone();
    let (symbol, offset) = crate::entries::hosted_unit_entry::install_entry_shim(
        &mut object,
        &mut text,
        &binding.stack_switch.bytes,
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
    let prepared = prepare(artifact)?;
    if prepared.object != *object || prepared.text != text || prepared.relocations != *relocations {
        return Err(invalid("physical stack residences or relocations changed"));
    }
    let partitions = binding.partitions(artifact.original_bss_bytes()?)?;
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
                || i128::from(origin) + i128::from(i32::from_le_bytes(bytes))
                    != i128::from(destination)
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
