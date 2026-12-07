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

/// Admit present 64-bit interrupt gates with either DPL=0 (`0x8e`) or
/// OS-validated DPL=3 (`0xee`), while still refusing DPL=1/2 (`0xae`/`0xce`),
/// trap gates (`0x8f`/`0xef`), and non-present gates.
fn validate_gate_attributes(
    builder: &mut Builder<'_>,
    checks: &Checks<'_>,
    attributes: VirtualRegisterId,
) -> Result<(), SelectedInstructionError> {
    let dpl0_gate = checks.constant(builder, 0x8e)?;
    let is_dpl0 = checks.equal(builder, attributes, dpl0_gate)?;
    let dpl3_gate = checks.constant(builder, 0xee)?;
    let is_dpl3 = checks.equal(builder, attributes, dpl3_gate)?;
    let permitted = checks.binary(
        builder,
        SelectedInstructionKind::BitwiseOrI64,
        is_dpl0,
        is_dpl3,
    )?;
    checks.require(builder, permitted)
}

#[allow(clippy::too_many_arguments)]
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

#[cfg(test)]
mod tests {
    use super::{Checks, validate_gate_attributes};
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::{
        OpenBlock, begin_refusal_region,
    };
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use crate::instruction_selection::selection::structural::transport_register;
    use legalized_operations::{LegalizedScalarInstruction, LegalizedScalarInstructionKind};
    use operation_evidence::provenance::EffectLink;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedInstructionKind,
        SelectedTerminator, VirtualRegisterId,
    };
    use semantic_vocabulary::{BlockId, IntegerValue, OperationId, PlaceId};
    use std::collections::BTreeMap;
    use target::NativeTarget;

    fn evaluate_gate_attribute_guard(
        block: &SelectedBlock,
        attributes_reg: VirtualRegisterId,
        attribute_byte: u8,
    ) -> bool {
        let mut regs: BTreeMap<VirtualRegisterId, u64> = BTreeMap::new();
        regs.insert(attributes_reg, u64::from(attribute_byte));
        let mut equal_flag = false;
        let mut nonzero_flag = false;
        for instruction in &block.instructions {
            match instruction.kind {
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(v),
                } => {
                    let dst = instruction.operands[0].virtual_register;
                    regs.insert(dst, u64::try_from(v).expect("u64 constant"));
                }
                SelectedInstructionKind::CompareI64 => {
                    let left = regs[&instruction.operands[0].virtual_register];
                    let right = regs[&instruction.operands[1].virtual_register];
                    equal_flag = left == right;
                }
                SelectedInstructionKind::MaterializeBooleanEqual => {
                    let dst = instruction.operands[0].virtual_register;
                    regs.insert(dst, u64::from(equal_flag));
                }
                SelectedInstructionKind::BitwiseOrI64 => {
                    let left = regs[&instruction.operands[0].virtual_register];
                    let right = regs[&instruction.operands[1].virtual_register];
                    let dst = instruction.operands[2].virtual_register;
                    regs.insert(dst, left | right);
                }
                SelectedInstructionKind::CompareI64Zero => {
                    let value = regs[&instruction.operands[0].virtual_register];
                    nonzero_flag = value != 0;
                }
                other => panic!("unexpected gate attribute guard instruction: {other:?}"),
            }
        }
        assert!(
            matches!(
                &block.terminator,
                SelectedTerminator::ConditionalBranch { instruction, .. }
                    if instruction.kind == SelectedInstructionKind::ConditionalBranchNonZero
            ),
            "expected ConditionalBranchNonZero refusal guard, got {:?}",
            block.terminator
        );
        nonzero_flag
    }

    #[test]
    fn idt_gate_attribute_guard_admits_only_present_dpl0_and_dpl3_interrupt_gates() {
        let mut guard_block: Option<SelectedBlock> = None;
        let mut attributes_reg = None;
        with_builder(NativeTarget::host(), |builder, _| {
            let block_id = BlockId::new(1).unwrap();
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                start: 0,
            });
            builder.next_block = 1;
            let anchor = PlaceId::new(1).unwrap();
            let row = LegalizedScalarInstruction {
                operation: OperationId::new(1).unwrap(),
                result: None,
                kind: LegalizedScalarInstructionKind::RegisterAccess {
                    service: None,
                    event: terminal_psi::RegisterAccessEvent::SwapGs,
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new(),
            };
            let home = transport_register(builder, anchor, 0).unwrap();
            let attributes = transport_register(builder, anchor, 5).unwrap();
            let region = begin_refusal_region(builder, &row).unwrap();
            let checks = Checks {
                row: &row,
                region: &region,
                anchor,
                home,
            };
            validate_gate_attributes(builder, &checks, attributes).unwrap();
            assert_eq!(builder.implementation_blocks.len(), 1);
            guard_block = Some(builder.implementation_blocks[0].clone());
            attributes_reg = Some(attributes);
        });
        let block = guard_block.expect("emitted gate attribute guard block");
        let attributes = attributes_reg.expect("attributes register");

        // Admitted: present 64-bit interrupt gate with DPL=0 (0x8e) or DPL=3 (0xee).
        assert!(evaluate_gate_attribute_guard(&block, attributes, 0x8e));
        assert!(evaluate_gate_attribute_guard(&block, attributes, 0xee));

        // Refused: DPL=1 (0xae), DPL=2 (0xce), trap gates (0x8f/0xef), non-present (0x0e/0x6e/0x00).
        for rejected in [0xae, 0xce, 0x8f, 0xef, 0x0e, 0x6e, 0x00, 0xff] {
            assert!(
                !evaluate_gate_attribute_guard(&block, attributes, rejected),
                "gate attributes 0x{rejected:02x} must be refused"
            );
        }
        // Exhaustively verify no other byte value is admitted.
        for byte in 0u8..=u8::MAX {
            let admitted = evaluate_gate_attribute_guard(&block, attributes, byte);
            assert_eq!(
                admitted,
                byte == 0x8e || byte == 0xee,
                "unexpected admission decision for gate attributes 0x{byte:02x}"
            );
        }
    }
}
