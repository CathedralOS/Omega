// Emits runtime guards verifying x86-64 IDT gate presence, attributes, IST assignment,
// reassembled 64-bit callback addresses, and ring-0 64-bit GDT code-segment descriptors.

use super::*;
pub(crate) fn validate_table(
    builder: &mut Builder<'_>,
    checks: &Checks<'_>,
    table: VirtualRegisterId,
    prefix: u32,
    indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    bytes: u32,
    entries: &[GuardEntry<'_>],
) -> Result<(), SelectedInstructionError> {
    let count = checks.constant(builder, u64::from(bytes / 16))?;
    checks.iterate(builder, GATE_INDEX, count, |builder, index| {
        let pointer = checks.address(builder, table, index, 16)?;
        let attributes = checks.load(
            builder,
            checks.anchor,
            pointer,
            5,
            1,
            StorageAccess::Backing,
        )?;
        let mask = checks.constant(builder, 0x80)?;
        let present = checks.binary(
            builder,
            SelectedInstructionKind::BitwiseAndI64,
            attributes,
            mask,
        )?;
        let mut selected = checks.constant(builder, 0)?;
        for entry in entries {
            let expected = checks.constant(builder, u64::from(entry.gate_byte_offset / 16))?;
            let matches = checks.equal(builder, index, expected)?;
            selected = checks.binary(
                builder,
                SelectedInstructionKind::BitwiseOrI64,
                selected,
                matches,
            )?;
        }
        let zero = checks.constant(builder, 0)?;
        let absent = checks.equal(builder, present, zero)?;
        let permitted = checks.binary(
            builder,
            SelectedInstructionKind::BitwiseOrI64,
            selected,
            absent,
        )?;
        checks.require(builder, permitted)
    })?;
    for entry in entries {
        let access = StorageAccess::Place {
            indices,
            byte_offset: prefix,
        };
        let offset = entry.gate_byte_offset;
        let attributes = checks.load(builder, checks.anchor, table, offset + 5, 1, access)?;
        validate_gate_attributes(builder, checks, attributes)?;
        let reserved = checks.load(builder, checks.anchor, table, offset + 12, 4, access)?;
        checks.equal_constant(builder, reserved, 0)?;
        let ist = checks.load(builder, checks.anchor, table, offset + 4, 1, access)?;
        match entry.entry.callback.inbound.state.stack {
            calling_conventions::EntryStack::Dedicated { .. } => {
                checks.require(builder, ist)?;
                let seven = checks.constant(builder, 7)?;
                checks.at_most(builder, ist, seven)?;
            }
            calling_conventions::EntryStack::Interrupted => {
                checks.equal_constant(builder, ist, 0)?
            }
            calling_conventions::EntryStack::ProviderSelected => {
                return Err(failure("gate has no selected stack domain"));
            }
        }
        // Reassemble the 64-bit x86-64 IDT gate target address from its split 16/16/32-bit fields
        // at gate offsets 0..2, 6..8, and 8..12 and verify it matches the materialized entry address.
        let low = checks.load(builder, checks.anchor, table, offset, 2, access)?;
        let middle = checks.load(builder, checks.anchor, table, offset + 6, 2, access)?;
        let high = checks.load(builder, checks.anchor, table, offset + 8, 4, access)?;
        let middle = scalar::shift(builder, checks.row, checks.anchor, middle, 16, true)?;
        let high = scalar::shift(builder, checks.row, checks.anchor, high, 32, true)?;
        let address = checks.binary(builder, SelectedInstructionKind::BitwiseOrI64, low, middle)?;
        let address = checks.binary(
            builder,
            SelectedInstructionKind::BitwiseOrI64,
            address,
            high,
        )?;
        let same = checks.equal(builder, address, entry.address)?;
        checks.require(builder, same)?;
    }
    Ok(())
}

pub(crate) fn validate_code_selector(
    builder: &mut Builder<'_>,
    checks: &Checks<'_>,
    table: VirtualRegisterId,
    table_prefix: u32,
    table_indices: &[legalized_operations::LegalizedRuntimeIndexOperand],
    gdt: VirtualRegisterId,
    gdt_place: PlaceId,
    gdt_bytes: u32,
    entry: &GuardEntry<'_>,
) -> Result<(), SelectedInstructionError> {
    let selector = checks.load(
        builder,
        checks.anchor,
        table,
        entry.gate_byte_offset + 2,
        2,
        StorageAccess::Place {
            indices: table_indices,
            byte_offset: table_prefix,
        },
    )?;
    checks.require(builder, selector)?;
    let low_mask = checks.constant(builder, 7)?;
    let low = checks.binary(
        builder,
        SelectedInstructionKind::BitwiseAndI64,
        selector,
        low_mask,
    )?;
    checks.equal_constant(builder, low, 0)?;
    let last = checks.constant(builder, u64::from(gdt_bytes - 8))?;
    checks.at_most(builder, selector, last)?;
    let descriptor = checks.add(builder, gdt, selector)?;
    // GDT access byte masked with `0xfc` == `0x98` requires Present=1, DPL=0, S=1, Executable=1
    // (ignoring Readable/Accessed bits); flags masked with `0x60` == `0x20` requires Long=1, D/B=0.
    let access = checks.load(builder, gdt_place, descriptor, 5, 1, StorageAccess::Backing)?;
    let access_mask = checks.constant(builder, 0xfc)?;
    let access = checks.binary(
        builder,
        SelectedInstructionKind::BitwiseAndI64,
        access,
        access_mask,
    )?;
    checks.equal_constant(builder, access, 0x98)?;
    let flags = checks.load(builder, gdt_place, descriptor, 6, 1, StorageAccess::Backing)?;
    let mode_mask = checks.constant(builder, 0x60)?;
    let mode = checks.binary(
        builder,
        SelectedInstructionKind::BitwiseAndI64,
        flags,
        mode_mask,
    )?;
    checks.equal_constant(builder, mode, 0x20)
}

/// Accepts a present 64-bit x86-64 interrupt gate at either `DPL = 0` (`0x8e`)
/// or `DPL = 3` (`0xee`). Gate privilege policy belongs to the OS's
/// `StaticInterruptTableValidation` validator; trap gates, non-present gates,
/// and other descriptor types remain rejected.
pub(crate) fn validate_gate_attributes(
    builder: &mut Builder<'_>,
    checks: &Checks<'_>,
    attributes: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    let dpl0 = checks.constant(builder, 0x8e)?;
    let is_dpl0 = checks.equal(builder, attributes, dpl0)?;
    let dpl3 = checks.constant(builder, 0xee)?;
    let is_dpl3 = checks.equal(builder, attributes, dpl3)?;
    let permitted = checks.binary(
        builder,
        SelectedInstructionKind::BitwiseOrI64,
        is_dpl0,
        is_dpl3,
    )?;
    checks.require(builder, permitted)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::{
        self, OpenBlock,
    };
    use crate::instruction_selection::selection::construction::scalar_graph::structural::access_lifecycles::tests::with_builder;
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedInstructionKind, SelectedTerminator,
    };
    use semantic_vocabulary::{BlockId, IntegerValue, PlaceId};
    use target::NativeTarget;

    #[test]
    fn gate_attributes_accept_dpl0_and_dpl3_interrupt_gates_and_reject_all_other_bytes() {
        let mut emitted = Vec::new();
        let mut condition_register = None;
        let mut attr_register = None;
        with_builder(NativeTarget::linux_x64(), |builder, row| {
            let source_block = BlockId::new(1).unwrap();
            let anchor = PlaceId::new(1).unwrap();
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(source_block),
                start: 0,
            });
            builder.next_block = 1;
            let region = operation_control::begin_refusal_region(builder, row).unwrap();
            let home = transport_register(builder, anchor, 0).unwrap();
            let attributes = transport_register(builder, anchor, 5).unwrap();
            let checks = Checks {
                row,
                region: &region,
                anchor,
                home,
            };
            validate_gate_attributes(builder, &checks, attributes).unwrap();
            let sealed = builder
                .pending_blocks
                .first()
                .expect("validate_gate_attributes must seal the checking block");
            match &sealed.block.terminator {
                SelectedTerminator::ConditionalBranch {
                    when_nonzero,
                    when_zero,
                    ..
                } => {
                    assert_ne!(when_nonzero.block, when_zero.block);
                }
                other @ SelectedTerminator::EliminateEmpty { .. }
                | other @ SelectedTerminator::InvokeNoNormal { .. }
                | other @ SelectedTerminator::OperationInvokeNoNormal { .. }
                | other @ SelectedTerminator::OperationTrap { .. }
                | other @ SelectedTerminator::Crash { .. }
                | other @ SelectedTerminator::PrivilegeExit { .. }
                | other @ SelectedTerminator::HostedExitProcess { .. }
                | other @ SelectedTerminator::Jump { .. }
                | other @ SelectedTerminator::ConditionalBranchZero { .. }
                | other @ SelectedTerminator::ConditionalBranchU64LessThan { .. }
                | other @ SelectedTerminator::ConditionalBranchI64LessThan { .. }
                | other @ SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                | other @ SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                | other @ SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                | other @ SelectedTerminator::ConditionalBranchU64GreaterThan { .. }
                | other @ SelectedTerminator::Return { .. }
                | other @ SelectedTerminator::TailCall { .. } => {
                    panic!("expected ConditionalBranch terminator, got {other:?}")
                }
            }
            let (last, body) = builder.instructions[sealed.body.clone()]
                .split_last()
                .expect("checking block must end with CompareI64Zero");
            assert_eq!(last.kind, SelectedInstructionKind::CompareI64Zero);
            condition_register = Some(last.operands[0].virtual_register);
            emitted = body.to_vec();
            attr_register = Some(attributes);
        });

        let attr_register = attr_register.expect("attribute register");
        let condition_register = condition_register.expect("branch condition register");
        let max_register = emitted
            .iter()
            .flat_map(|ins| {
                ins.operands
                    .iter()
                    .map(|operand| operand.virtual_register.0 as usize)
            })
            .chain([attr_register.0 as usize, condition_register.0 as usize])
            .max()
            .unwrap_or(0)
            + 1;
        let mut registers = vec![0u64; max_register];

        // Evaluate the emitted selected instructions on every possible byte value.
        for byte in 0u8..=u8::MAX {
            registers.fill(0);
            let mut last_compare = None;
            registers[attr_register.0 as usize] = u64::from(byte);
            for ins in &emitted {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "test dispatches over full 595+ variant SelectedInstructionKind ISA catalog"
                )]
                match ins.kind {
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(value),
                    } => {
                        registers[ins.operands[0].virtual_register.0 as usize] = value as u64;
                    }
                    SelectedInstructionKind::CompareI64 => {
                        let lhs = registers[ins.operands[0].virtual_register.0 as usize];
                        let rhs = registers[ins.operands[1].virtual_register.0 as usize];
                        last_compare = Some((lhs, rhs));
                    }
                    SelectedInstructionKind::MaterializeBooleanEqual => {
                        let (lhs, rhs) = last_compare.expect("CompareI64 must precede materialize");
                        registers[ins.operands[0].virtual_register.0 as usize] =
                            u64::from(lhs == rhs);
                    }
                    SelectedInstructionKind::BitwiseOrI64 => {
                        let lhs = registers[ins.operands[0].virtual_register.0 as usize];
                        let rhs = registers[ins.operands[1].virtual_register.0 as usize];
                        registers[ins.operands[2].virtual_register.0 as usize] = lhs | rhs;
                    }
                    other => panic!("unexpected instruction in gate attribute guard: {other:?}"),
                }
            }
            let accepted = registers[condition_register.0 as usize] != 0;
            let expected = matches!(byte, 0x8e | 0xee);
            assert_eq!(
                accepted, expected,
                "IDT gate attribute byte {byte:#04x}: expected accepted={expected}, got {accepted}"
            );
        }
    }
}
