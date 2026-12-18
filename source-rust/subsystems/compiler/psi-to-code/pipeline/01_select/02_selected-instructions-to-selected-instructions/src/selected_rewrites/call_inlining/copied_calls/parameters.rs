// Support module for `copied_calls`: audits the parameter-transfer prefix left
// in the caller block after inlining, matching source registers by fixed ABI
// view independently of the inliner's argument plan.

use super::Source;
use operation_evidence::provenance::PsiProvenance;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterConstraintKey, RegisterOperandAccess};
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionKind as Kind, SelectedTerminator,
    VirtualRegisterId, VirtualRegisterOrigin as Origin,
};
use semantic_vocabulary::{IeeeFloatFormat, OperationId, ScalarType};

impl Source {
    pub(super) fn check_parameters(
        &self,
        caller: &SelectedFunction,
        callee: &SelectedFunction,
        operation: OperationId,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Result<(), &'static str> {
        let prefix = &caller.blocks[self.block];
        let Some(transfers) = prefix.instructions.get(self.position..) else {
            return Err("missing argument prefix");
        };
        let entry = callee
            .block_index(callee.entry_block)
            .ok_or("missing entry")?;
        let destination = caller
            .blocks
            .get(self.first_block + entry)
            .ok_or("missing cloned entry")?;
        if !matches!(&prefix.terminator, SelectedTerminator::Jump { instruction, successor }
            if instruction.kind == Kind::Jump
                && instruction.provenance.operations.as_slice() == [operation]
                && instruction.provenance.work.is_empty()
                && instruction.provenance.obligations.is_empty()
                && instruction.provenance.edges.is_empty()
                && successor.block == destination.id && successor.source_target == self.source_block
                && successor.role == selected_instructions::SelectedSuccessorRole::OperationContinuation { operation }
                && successor.psi_edge.is_none() && successor.bindings.is_empty()
                && successor.structural_bindings.is_empty() && successor.structural_case.is_none()
                && successor.work.is_empty())
        {
            return Err("wrong parameter continuation");
        }
        for input in &self.inputs {
            if caller.virtual_registers.get(input.id.0 as usize) != Some(input) {
                return Err("changed argument register");
            }
        }
        let keys = environment.selected_keys();
        let mut copies = transfers.iter();
        let mut scratch = self.first_register + callee.virtual_registers.len();
        let mut first = true;
        for (index, formal) in callee.virtual_registers.iter().enumerate() {
            let Some(view) = formal.entry_fixed_view else {
                if matches!(
                    formal.origin,
                    Origin::EntryParameter { .. } | Origin::StructuralParameter { .. }
                ) {
                    return Err("missing formal view");
                }
                continue;
            };
            if callee.virtual_registers[..index]
                .iter()
                .any(|previous| previous.entry_fixed_view == Some(view))
            {
                return Err("repeated formal view");
            }
            let mut uses = self.instruction.operands.iter().filter(|operand| {
                operand.access == RegisterOperandAccess::Use && operand.fixed_view == Some(view)
            });
            let actual = uses.next().ok_or("missing argument view")?;
            if actual.class != formal.class || uses.next().is_some() {
                return Err("ambiguous argument view");
            }
            let mut source = actual.virtual_register;
            let mut transfer = copies.next().ok_or("missing parameter copy")?;
            let call = &self.instruction.provenance;
            let exit = self.tail_edge.map(PsiProvenance::Edge);
            let work = call
                .work
                .iter()
                .filter(|item| first && Some(item.site) != exit);
            if !transfer.provenance.work.iter().eq(work) {
                return Err("changed parameter work");
            }
            let edges = call
                .edges
                .iter()
                .copied()
                .filter(|edge| first && Some(*edge) != self.tail_edge);
            if !transfer.provenance.edges.iter().copied().eq(edges.clone()) {
                return Err("changed parameter edges");
            }
            let expected = if first {
                self.instruction.provenance.obligations.as_slice()
            } else {
                &[]
            };
            if transfer.provenance.obligations != expected {
                return Err("changed parameter obligations");
            }
            // A floating-point parameter can occupy a packed register class.
            // Derive the transfer from the target's constraints independently
            // of the instructions emitted at this call site.
            let direct = [
                (Kind::CopyI64, Some(keys.copy_i64)),
                (Kind::PackedCopy128Reg, keys.packed_copy_128_reg),
                (Kind::PackedCopy256Reg, keys.packed_copy_256_reg),
                (Kind::PackedCopy512Reg, keys.packed_copy_512_reg),
            ]
            .into_iter()
            .find(|(_, key)| {
                key.and_then(|key| environment.constraint(key))
                    .is_some_and(|row| {
                        matches!(row.operands.as_slice(), [source, target]
                            if source.access == RegisterOperandAccess::Use
                                && target.access == RegisterOperandAccess::Def
                                && source.class == formal.class
                                && target.class == formal.class)
                    })
            });
            let (kind, key) = if let Some(copy) = direct {
                copy
            } else if let ScalarType::IeeeFloat(format) = formal.scalar_type {
                let (to_bits, to_key, from_bits, from_key) = match format {
                    IeeeFloatFormat::Binary32 => (
                        Kind::Float32ToBits,
                        keys.float32_to_bits,
                        Kind::BitsToFloat32,
                        keys.bits_to_float32,
                    ),
                    IeeeFloatFormat::Binary64 => (
                        Kind::Float64ToBits,
                        keys.float64_to_bits,
                        Kind::BitsToFloat64,
                        keys.bits_to_float64,
                    ),
                };
                let temporary = VirtualRegisterId(scratch as u32);
                check_step(
                    transfer,
                    source,
                    temporary,
                    to_bits,
                    to_key,
                    operation,
                    environment,
                )?;
                let register = caller
                    .virtual_registers
                    .get(scratch)
                    .ok_or("missing bit transfer")?;
                if register.id != temporary
                    || register.class != transfer.operands[1].class
                    || register.entry_fixed_view.is_some()
                    || register.definition_site.is_some()
                    || register.origin
                        != (Origin::InstructionScratch {
                            instruction: transfer.id,
                            operand: 1,
                        })
                    || register.scalar_type
                        != ScalarType::Integer(
                            semantic_vocabulary::IntegerType::new(
                                semantic_vocabulary::IntegerSign::Unsigned,
                                64,
                            )
                            .unwrap(),
                        )
                {
                    return Err("changed bit transfer");
                }
                source = temporary;
                scratch += 1;
                transfer = copies.next().ok_or("missing parameter conversion")?;
                if !transfer.provenance.work.is_empty() {
                    return Err("changed conversion work");
                }
                if !transfer.provenance.edges.iter().copied().eq(edges) {
                    return Err("changed conversion edges");
                }
                if transfer.provenance.obligations != expected {
                    return Err("changed conversion obligations");
                }
                (from_bits, from_key)
            } else {
                return Err("missing parameter transfer class");
            };
            first = false;
            let position = self.first_register + index;
            let target = VirtualRegisterId(position as u32);
            check_step(transfer, source, target, kind, key, operation, environment)?;
            let register = caller
                .virtual_registers
                .get(position)
                .ok_or("missing receiver")?;
            let instruction = transfer.id;
            let origin = match formal.origin {
                Origin::EntryParameter { source_value, .. } => Origin::InstructionResult {
                    instruction,
                    source_value,
                },
                Origin::StructuralParameter { place, .. } => Origin::AbiTransport {
                    instruction,
                    place,
                    byte_offset: 0,
                },
                Origin::AbiTransport {
                    place, byte_offset, ..
                } => Origin::AbiTransport {
                    instruction,
                    place,
                    byte_offset,
                },
                Origin::InstructionScratch {
                    instruction: selected_instructions::SelectedInstructionId(0),
                    operand: 0,
                } => Origin::InstructionScratch {
                    instruction,
                    operand: 1,
                },
                Origin::ActivationOwner
                | Origin::InstructionScratch { .. }
                | Origin::StructuralObservation { .. }
                | Origin::ScalarAbiAddress { .. }
                | Origin::SpillAddress { .. }
                | Origin::BlockParameter { .. }
                | Origin::InstructionResult { .. } => return Err("unknown parameter origin"),
            };
            if register.id != target
                || register.origin != origin
                || register.class != formal.class
                || register.definition_site != formal.definition_site
                || register.scalar_type != formal.scalar_type
                || register.entry_fixed_view.is_some()
            {
                return Err("changed parameter receiver");
            }
        }
        if copies.next().is_some() {
            return Err("extra parameter transfer");
        }
        Ok(())
    }
}

fn check_step(
    transfer: &SelectedInstruction,
    source: VirtualRegisterId,
    target: VirtualRegisterId,
    kind: Kind,
    key: Option<RegisterConstraintKey>,
    operation: OperationId,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), &'static str> {
    let row = key
        .and_then(|key| environment.constraint(key))
        .ok_or("missing parameter constraint")?;
    if transfer.kind != kind
        || transfer.constraint != row.key
        || transfer.provenance.operations.as_slice() != [operation]
        || transfer.implicit_uses != row.implicit_uses
        || transfer.implicit_defs != row.implicit_defs
        || transfer.clobbers != row.clobbers
        || transfer.operands.len() != 2
        || row.operands.len() != 2
        || transfer
            .operands
            .iter()
            .zip(&row.operands)
            .any(|(operand, expected)| {
                operand.operand != expected.operand
                    || operand.class != expected.class
                    || operand.fixed_view != expected.fixed_view
                    || operand.access != expected.access
                    || operand.tied_to != expected.tied_to
                    || operand.early_clobber != expected.early_clobber
            })
    {
        return Err("changed parameter instruction");
    }
    if transfer.operands[0].virtual_register != source {
        return Err("changed parameter source");
    }
    if transfer.operands[1].virtual_register != target {
        return Err("changed parameter destination");
    }
    Ok(())
}
