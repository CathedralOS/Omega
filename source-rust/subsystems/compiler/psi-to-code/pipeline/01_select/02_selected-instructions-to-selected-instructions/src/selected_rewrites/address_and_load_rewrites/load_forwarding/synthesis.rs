//! Emit a replacement at the original load, using only target-declared forms.

use super::{
    ForwardingWork, StoredLoadForwardingError as Error, admission::Admission, frame::FrameLoad,
};
use register_model::RegisterOperandAccess::{Def, Use};
use selected_instruction_analyses::{
    liveness::compute::compute_function_units_filtered, machine_effects::machine_semantic_kind,
    rewriting::instruction,
};
use selected_instructions::{
    SelectedInstruction, SelectedInstructionId, SelectedInstructionKind as Kind, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, instructions::SseIntegerOp,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

// Four lane masks, three shifts and two partial ORs before the final OR.
pub(crate) const MAX_PREFIX: usize = 9;

struct Builder<'a> {
    site: &'a FrameLoad<'a>,
    last_id: u32,
    prefix: Vec<SelectedInstruction>,
    scratch: Vec<VirtualRegister>,
}

impl<'a> Builder<'a> {
    fn new(site: &'a FrameLoad<'a>) -> Result<Self, Error> {
        let last_id = site
            .function()
            .blocks
            .maximum_instruction_id()
            .ok_or(Error::SourceMismatch)?
            .0;
        Ok(Self {
            site,
            last_id,
            prefix: Vec::new(),
            scratch: Vec::new(),
        })
    }

    fn emit(
        &self,
        id: SelectedInstructionId,
        kind: Kind,
        registers: &[VirtualRegisterId],
    ) -> Result<SelectedInstruction, Error> {
        let environment = self.site.environment;
        let row = environment
            .selected_keys_ref()
            .for_semantic(machine_semantic_kind(kind))
            .and_then(|key| environment.constraint(key))
            .ok_or(Error::ConstraintMismatch)?;
        if row.operands.len() != registers.len() || !row.implicit_uses.is_empty() {
            return Err(Error::ConstraintMismatch);
        }
        let function = self.site.function();
        for (position, (&register, operand)) in registers.iter().zip(&row.operands).enumerate() {
            let declaration = function.virtual_register(register).or_else(|| {
                self.scratch
                    .get((register.0 as usize).checked_sub(function.virtual_registers.len())?)
            });
            let access = if position + 1 == registers.len() {
                Def
            } else {
                Use
            };
            if operand.operand as usize != position
                || operand.access != access
                || operand.fixed_view.is_some()
                || operand.early_clobber
                || declaration.is_none_or(|declaration| declaration.class != operand.class)
            {
                return Err(Error::ConstraintMismatch);
            }
        }
        Ok(instruction(id, kind, row, registers))
    }

    fn temporary(
        &mut self,
        kind: Kind,
        inputs: &[VirtualRegisterId],
    ) -> Result<VirtualRegisterId, Error> {
        let function = self.site.function();
        let register = VirtualRegisterId(
            u32::try_from(function.virtual_registers.len() + self.scratch.len())
                .map_err(|_| Error::IdentityOverflow)?,
        );
        self.last_id = self.last_id.checked_add(1).ok_or(Error::IdentityOverflow)?;
        let id = SelectedInstructionId(self.last_id);
        let vector = kind == Kind::PackedFromGpr64ZeroExtend;
        let bits = if vector { 128 } else { 64 };
        // All intermediate values share the final result's register class.
        let class = self.site.result()?.class;
        self.scratch.push(VirtualRegister {
            id: register,
            scalar_type: ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, bits)
                    .map_err(|_| Error::ConstraintMismatch)?,
            ),
            class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: id,
                operand: inputs.len() as u16,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let emitted = match inputs {
            [value] => self.emit(id, kind, &[*value, register])?,
            [left, right] => self.emit(id, kind, &[*left, *right, register])?,
            _ => return Err(Error::ConstraintMismatch),
        };
        self.prefix.push(emitted);
        Ok(register)
    }

    fn finish(
        self,
        kind: Kind,
        inputs: &[VirtualRegisterId],
        work: &mut ForwardingWork,
    ) -> Result<Admission, Error> {
        let site = self.site;
        let function = site.function();
        let body = &function.blocks[site.block_index].instructions;
        let load = &body[site.position];
        let output = site.result()?.virtual_register;
        // A packed frame load also defines a GPR used internally for address
        // materialization. Its declaration can stay as an unreferenced dense
        // ID only if no instruction or successor consumes that definition.
        if matches!(load.kind, Kind::PackedLoad128Frame { .. }) {
            use selected_instruction_analyses::rewriting::{function_scan, register_occurs_once};
            let address = load
                .operands
                .get(1)
                .ok_or(Error::ConstraintMismatch)?
                .virtual_register;
            work.scan(function_scan(function).ok_or(Error::IdentityOverflow)?)?;
            work.scan(
                function
                    .blocks
                    .total_operand_count()
                    .ok_or(Error::IdentityOverflow)?,
            )?;
            work.scan(
                function
                    .blocks
                    .total_transport_count()
                    .ok_or(Error::IdentityOverflow)?,
            )?;
            if !matches!(function.virtual_register(address).map(|register| register.origin),
                Some(VirtualRegisterOrigin::InstructionScratch {instruction, operand: 1}) if instruction == load.id)
                || !register_occurs_once(function, address)
            {
                return Err(Error::UnsupportedUse);
            }
        }
        let mut replacement = match inputs {
            [value] => self.emit(load.id, kind, &[*value, output])?,
            [left, right] => self.emit(load.id, kind, &[*left, *right, output])?,
            _ => return Err(Error::ConstraintMismatch),
        };
        replacement.provenance = load.provenance.clone();

        work.scan(site.plan.functions.len())?;
        work.scan(function.blocks.len())?;
        work.scan(body.len())?;
        work.scan(function.memory_accesses.len())?;
        work.scan(function.virtual_registers.len())?;
        work.scan(function.boundary_settlements.len())?;
        work.scan(self.prefix.len() + 1)?;
        // A shift or OR can overwrite x86 condition flags across a block edge.
        let mut units = Vec::new();
        for instruction in self.prefix.iter().chain([&replacement]) {
            for unit in instruction
                .implicit_defs
                .iter()
                .chain(&instruction.clobbers)
            {
                if !units.contains(unit) {
                    units.push(*unit);
                }
            }
        }
        if !units.is_empty() {
            work.scan(
                function
                    .blocks
                    .total_operand_count()
                    .ok_or(Error::IdentityOverflow)?,
            )?;
            work.scan(
                function
                    .blocks
                    .total_transport_count()
                    .ok_or(Error::IdentityOverflow)?,
            )?;
            let mut needed = vec![false; function.blocks.len()];
            needed[site.block_index] = true;
            let live =
                compute_function_units_filtered(site.function_index, function, &units, &needed)
                    .map_err(|_| Error::UnsupportedUse)?;
            let instructions = &live.blocks[site.block_index].instructions;
            if !instructions.is_empty()
                && instructions
                    .get(site.position)
                    .is_none_or(|row| row.instruction != load.id || !row.unit_live_out.is_empty())
            {
                return Err(Error::UnsupportedUse);
            }
        }
        Ok(Admission {
            load_access: site.load_access,
            replacement,
            prefix: self.prefix,
            scratch: self.scratch,
        })
    }
}

fn extension(width: u32) -> Result<Kind, Error> {
    match width {
        1 => Ok(Kind::ZeroExtendU8),
        2 => Ok(Kind::ZeroExtendU16),
        4 => Ok(Kind::ZeroExtendU32),
        _ => Err(Error::UnsupportedPair),
    }
}

pub(super) fn extract(
    site: &FrameLoad<'_>,
    value: VirtualRegisterId,
    offset: u32,
    work: &mut ForwardingWork,
) -> Result<Admission, Error> {
    let mut builder = Builder::new(site)?;
    let shifted = if offset == 0 {
        value
    } else {
        builder.temporary(
            Kind::ShiftRightU64Immediate {
                shift: (offset * 8) as u8,
            },
            &[value],
        )?
    };
    // The raw load zero-extends. Signed consumers already have a separate
    // SignExtend instruction, and other uses must still see the raw bits.
    let width = site.function().memory_accesses[site.load_access].byte_count;
    builder.finish(extension(width)?, &[shifted], work)
}

pub(super) fn combine(
    site: &FrameLoad<'_>,
    lanes: &[Option<VirtualRegisterId>],
    width: u32,
    work: &mut ForwardingWork,
) -> Result<Admission, Error> {
    let mut builder = Builder::new(site)?;
    if width == 8 {
        let [Some(low), Some(high)] = lanes else {
            return Err(Error::UnsupportedPair);
        };
        // The x86 form-selection pass already ran. Without a deployment-wide
        // AVX guarantee, materialize the two SSE2 halves and tie the unpack.
        if site.plan.target.architecture == target::Architecture::X86_64
            && !site
                .plan
                .contracts
                .x86_deployment_features()
                .with_implied()
                .contains(target::X86TargetFeature::Avx)
        {
            let left = builder.temporary(Kind::PackedFromGpr64ZeroExtend, &[*low])?;
            let right = builder.temporary(Kind::PackedFromGpr64ZeroExtend, &[*high])?;
            return builder.finish(
                Kind::PackedSseBinary128Reg {
                    operation: SseIntegerOp::UnpackLowQuadwords,
                },
                &[left, right],
                work,
            );
        }
        return builder.finish(Kind::PackedFromGpr64Pair, &[*low, *high], work);
    }
    let mut words = [VirtualRegisterId(0); 4];
    for (position, input) in lanes.iter().enumerate() {
        let mut value = input.ok_or(Error::UnsupportedPair)?;
        let shift = position as u8 * width as u8 * 8;
        // Shifting into bit 63 discards all excess bits of the top lane.
        if u32::from(shift) + width * 8 < 64 {
            value = builder.temporary(extension(width)?, &[value])?;
        }
        if shift != 0 {
            value = builder.temporary(Kind::ShiftLeftI64Immediate { shift }, &[value])?;
        }
        words[position] = value;
    }
    if lanes.len() == 4 {
        words[0] = builder.temporary(Kind::BitwiseOrI64, &words[..2])?;
        words[1] = builder.temporary(Kind::BitwiseOrI64, &words[2..])?;
    }
    builder.finish(Kind::BitwiseOrI64, &words[..2], work)
}
