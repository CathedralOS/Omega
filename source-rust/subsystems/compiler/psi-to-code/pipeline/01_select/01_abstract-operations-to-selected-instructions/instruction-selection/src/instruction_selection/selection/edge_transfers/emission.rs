// Shared instruction, virtual-register, and memory-access builder used by
// edge-transfer emitters (`addresses`, `descriptors`, `scalar_references`).

use super::VirtualRegisterId;
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::constraints::store_registers;
use crate::instruction_selection::selection::edge_transfers::invalid;
use register_model::PreparedRegisterConstraintCatalog;
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedConstraintKeys, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, SelectedMemoryAccess,
    SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, VirtualRegister, VirtualRegisterOrigin,
};
use semantic_vocabulary::{EdgeId, PlaceId};

pub(crate) struct Emission<'state> {
    pub(crate) function: usize, // Function index for error attribution.
    pub(crate) registers: &'state mut Vec<VirtualRegister>,
    pub(crate) memory: &'state mut Vec<SelectedMemoryAccess>,
    pub(crate) instructions: &'state mut Vec<SelectedInstruction>,
    pub(crate) next_instruction: &'state mut usize, // Monotonic instruction ID counter shared across the bridge block.
    pub(crate) edge: EdgeId, // Psi edge stamped onto emitted provenance and memory accesses.
    pub(crate) environment: &'state register_environment::ValidatedTargetRegisterEnvironment,
    pub(crate) constraints: &'state SelectedConstraintKeys,
    pub(crate) catalog: &'state PreparedRegisterConstraintCatalog,
    pub(crate) allow_vector128_copy: bool,
    pub(crate) x86_deployment_features: target::X86FeatureSet,
    pub(crate) allow_vector512_copy: bool, // True only when the function already admitted ZMM loads and has structural bindings.
}

impl Emission<'_> {
    pub(crate) fn instruction_id(
        &mut self,
    ) -> Result<SelectedInstructionId, SelectedInstructionError> {
        let function = self.function;
        let id = SelectedInstructionId(
            (*self.next_instruction)
                .try_into()
                .map_err(|_| invalid(function))?,
        );
        *self.next_instruction += 1;
        Ok(id)
    }

    pub(crate) fn emit(
        &mut self,
        kind: SelectedInstructionKind,
        key: register_model::RegisterConstraintKey,
        inputs: &[VirtualRegisterId],
        place: PlaceId,
        byte_offset: u32,
        access: Option<(u32, SelectedMemoryAccessRole)>,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let scalar_type = pointer_type(self.function)?;
        self.emit_typed(kind, key, inputs, place, byte_offset, scalar_type, access)
    }

    pub(crate) fn emit_typed(
        &mut self,
        kind: SelectedInstructionKind,
        key: register_model::RegisterConstraintKey,
        inputs: &[VirtualRegisterId],
        place: PlaceId,
        byte_offset: u32,
        scalar_type: semantic_vocabulary::ScalarType,
        access: Option<(u32, SelectedMemoryAccessRole)>,
    ) -> Result<VirtualRegisterId, SelectedInstructionError> {
        let function = self.function;
        let instruction_id = self.instruction_id()?;
        let output = VirtualRegisterId(
            self.registers
                .len()
                .try_into()
                .map_err(|_| invalid(function))?,
        );
        // Keep the common <= 3 input operand list on the stack to avoid a per-
        // instruction heap allocation in the hot edge-copy loop.
        let instruction = if inputs.len() <= 3 {
            let mut inline_operands = [output; 4];
            inline_operands[..inputs.len()].copy_from_slice(inputs);
            crate::instruction_selection::selection::constraints::instruction(
                instruction_id,
                kind,
                key,
                &inline_operands[..=inputs.len()],
                provenance(self.edge),
                self.catalog,
            )?
        } else {
            let mut operands = Vec::with_capacity(inputs.len() + 1);
            operands.extend_from_slice(inputs);
            operands.push(output);
            crate::instruction_selection::selection::constraints::instruction(
                instruction_id,
                kind,
                key,
                &operands,
                provenance(self.edge),
                self.catalog,
            )?
        };
        let class = instruction
            .operands
            .last()
            .ok_or_else(|| invalid(function))?
            .class;
        self.registers.push(VirtualRegister {
            id: output,
            scalar_type,
            class,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: instruction_id,
                place,
                byte_offset,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        if let Some((byte_count, role)) = access {
            self.memory.push(SelectedMemoryAccess {
                instruction: instruction_id,
                origin: SelectedMemoryAccessOrigin::Edge(self.edge),
                place,
                byte_offset,
                byte_count,
                role,
            });
        }
        self.instructions.push(instruction);
        Ok(output)
    }

    pub(crate) fn store_local_word(
        &mut self,
        slot: LocalStorageSlotId,
        byte_offset: u32,
        value: VirtualRegisterId,
        place: PlaceId,
    ) -> Result<(), SelectedInstructionError> {
        let function = self.function;
        let instruction_id = self.instruction_id()?;
        let key = self.constraints.store64.ok_or_else(|| invalid(function))?;
        let (row, units) = crate::instruction_selection::selection::constraints::row_with_units(
            self.catalog,
            key,
        )?;
        let operands = store_registers(instruction_id, &[value], row, &mut *self.registers)?;
        self.instructions.push(
            crate::instruction_selection::selection::constraints::instruction_from_row_with_units(
                instruction_id,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset,
                },
                operands.as_slice(),
                provenance(self.edge),
                row,
                units,
            )?,
        );
        self.memory.push(SelectedMemoryAccess {
            instruction: instruction_id,
            origin: SelectedMemoryAccessOrigin::Edge(self.edge),
            place,
            byte_offset,
            byte_count: 8,
            role: SelectedMemoryAccessRole::WriteLocal { slot },
        });
        Ok(())
    }

    pub(crate) fn source_reads(
        &mut self,
        binding: &selected_instructions::SelectedStructuralBinding,
        byte_offset: u32,
    ) -> Result<(), SelectedInstructionError> {
        let function = self.function;
        let instruction = self
            .instructions
            .last()
            .ok_or_else(|| invalid(function))?
            .id;
        self.memory.extend(
            binding
                .source_read_roles()
                .map(|role| SelectedMemoryAccess {
                    instruction,
                    origin: SelectedMemoryAccessOrigin::Edge(self.edge),
                    place: binding.semantic.argument.place,
                    byte_offset,
                    byte_count: 8,
                    role,
                }),
        );
        Ok(())
    }
}

pub(crate) fn pointer_type(
    function: usize,
) -> Result<semantic_vocabulary::ScalarType, SelectedInstructionError> {
    semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
        .map(semantic_vocabulary::ScalarType::Integer)
        .map_err(|_| invalid(function))
}

pub(crate) fn provenance(edge: EdgeId) -> selected_instructions::SelectedInstructionProvenance {
    selected_instructions::SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            edges: vec![edge],
            ..Default::default()
        },
    )
}
