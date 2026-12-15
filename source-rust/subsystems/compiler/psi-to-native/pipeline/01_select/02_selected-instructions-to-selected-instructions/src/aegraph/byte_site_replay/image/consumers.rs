//! Recognize bounded straight-line consumers of a decoded literal address.
//! Check each live use once, even when the allocator emits a second LEA.
use super::{Consumer, Literal, Reference};
use iced_x86::{Code, Decoder, DecoderOptions, Instruction, OpKind, Register};

fn next(decoder: &mut Decoder<'_>) -> Instruction {
    let instruction = decoder.decode();
    assert!(!instruction.is_invalid() && !instruction.has_segment_prefix());
    instruction
}

// iced-x86 lists each general-purpose register bank in encoding order.
fn same_word(low: Register, wide: Register) -> bool {
    (Register::EAX..=Register::R15D).contains(&low)
        && (Register::RAX..=Register::R15).contains(&wide)
        && low as usize - Register::EAX as usize == wide as usize - Register::RAX as usize
}

fn stack_slot(instruction: Instruction, code: Code) -> u64 {
    assert_eq!(instruction.code(), code);
    assert_eq!(instruction.memory_base(), Register::RSP);
    assert_eq!(instruction.memory_index(), Register::None);
    let offset = instruction.memory_displacement64();
    assert!(offset.is_multiple_of(8) && offset <= i32::MAX as u64);
    offset
}

fn descriptor(decoder: &mut Decoder<'_>, pointer: Register, length: usize) {
    let store = next(decoder);
    let slot = stack_slot(store, Code::Mov_rm64_r64);
    assert_eq!(store.op1_register(), pointer, "wrong descriptor pointer");
    let count = next(decoder);
    assert_eq!(count.code(), Code::Mov_r32_imm32);
    assert_eq!(count.immediate32() as usize, length, "wrong literal length");
    let size = next(decoder);
    assert_eq!(stack_slot(size, Code::Mov_rm64_r64), slot + 8);
    assert_ne!(size.op1_register(), Register::RSP);
    assert!(same_word(count.op0_register(), size.op1_register()));
    let address = next(decoder);
    assert_eq!(stack_slot(address, Code::Lea_r64_m), slot);
    assert_ne!(address.op0_register(), Register::RSP);
}

fn guarded_byte(decoder: &mut Decoder<'_>, length: usize) -> Instruction {
    let mut bound = next(decoder);
    if bound.code() == Code::Nop_rm16 {
        bound = next(decoder);
    }
    assert_eq!(bound.code(), Code::Cmp_rm64_imm8);
    assert_eq!(bound.op0_kind(), OpKind::Register);
    assert_eq!(bound.immediate8to64(), length as i64);
    let branch = next(decoder);
    assert_eq!(branch.code(), Code::Jae_rel8_64);
    let load = next(decoder);
    while decoder.ip() < branch.near_branch_target() {
        next(decoder);
    }
    assert_eq!(decoder.ip(), branch.near_branch_target());
    assert!(decoder.can_decode());
    assert_eq!(
        load.memory_index(),
        bound.op0_register(),
        "wrong guarded index"
    );
    assert_eq!(load.code(), Code::Movzx_r32_rm8);
    load
}

fn load_operands(load: Instruction, base: Register, width: usize) {
    let code = match width {
        1 => Code::Movzx_r32_rm8,
        4 => Code::Mov_r32_rm32,
        8 => Code::Mov_r64_rm64,
        _ => panic!("unsupported indexed literal width"),
    };
    assert_eq!(load.code(), code);
    assert_eq!(load.op1_kind(), OpKind::Memory);
    assert_eq!(load.memory_base(), base, "wrong literal base");
    assert_ne!(load.memory_index(), Register::None);
    assert_ne!(load.memory_index(), base);
    assert_eq!(
        load.memory_index_scale() as usize,
        width,
        "wrong literal scale"
    );
    assert_eq!(load.memory_displacement64(), 0);
    assert!(!matches!(
        load.op0_register(),
        Register::ESP | Register::RSP
    ));
}

// Return false only for a full overwrite before the address was read.
fn indexed(decoder: &mut Decoder<'_>, address: &Reference, literal: &Literal) -> bool {
    let base = address.register;
    let width = literal.alignment;
    let mut load = if width == 1 {
        guarded_byte(decoder, literal.bytes.len())
    } else {
        next(decoder)
    };
    if load.code() == Code::Mov_r64_rm64 && load.memory_base() == Register::RSP {
        stack_slot(load, Code::Mov_r64_rm64);
        let index = load.op0_register();
        assert_ne!(index, Register::RSP);
        if index == base {
            return false;
        }
        load = next(decoder);
        assert_eq!(load.memory_index(), index);
    } else if load.code() == Code::Lea_r64_m {
        // Index bias followed by sign extension. Neither input may read the pointer.
        assert!((Register::RAX..=Register::R15).contains(&load.memory_base()));
        assert_ne!(load.memory_base(), base);
        assert_eq!(load.memory_index(), Register::None);
        let index = load.op0_register();
        assert_ne!(index, Register::RSP);
        if index == base {
            return false;
        }
        let extend = next(decoder);
        assert_eq!(extend.code(), Code::Movsxd_r64_rm32);
        assert_eq!(extend.op0_register(), index);
        assert!(same_word(extend.op1_register(), index));
        load = next(decoder);
        if load.code() == Code::Lea_r64_m {
            // The second reference is independently checked by the outer census.
            assert_eq!(load.memory_base(), Register::RIP);
            assert_eq!(load.ip_rel_memory_address(), address.offset as u64);
            let replacement = load.op0_register();
            if replacement != base {
                let overwrite = next(decoder);
                load_operands(overwrite, replacement, width);
                assert_eq!(overwrite.memory_index(), index);
                assert!(same_word(overwrite.op0_register(), base));
            }
            return false;
        }
        assert_eq!(load.memory_index(), index);
    }
    load_operands(load, base, width);
    true
}

pub(super) fn check(code: &[u8], address: &Reference, literal: &Literal) -> bool {
    let mut decoder = Decoder::with_ip(
        64,
        &code[address.end..],
        address.end as u64,
        DecoderOptions::NONE,
    );
    assert_ne!(address.register, Register::RSP);
    match literal.consumer {
        Consumer::Descriptor(_) => {
            descriptor(&mut decoder, address.register, literal.bytes.len());
            true
        }
        Consumer::Indexed(_) => indexed(&mut decoder, address, literal),
        Consumer::AddressOnly => unreachable!(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verify(
        instructions: &[u8],
        register: Register,
        consumer: Consumer,
        changes: &[(usize, u8)],
    ) {
        let address = Reference {
            register,
            offset: instructions.len(),
            start: 0,
            end: 0,
        };
        let literal = Literal {
            consumer,
            follows: false,
            alignment: if let Consumer::Indexed(width) = consumer {
                width
            } else {
                1
            },
            bytes: vec![0; 24],
        };
        assert!(check(instructions, &address, &literal));
        for &(offset, replacement) in changes {
            let mut changed = instructions.to_vec();
            changed[offset] = replacement;
            assert!(
                std::panic::catch_unwind(|| check(&changed, &address, &literal)).is_err(),
                "accepted mutation at {offset}"
            );
        }
    }

    #[test]
    fn byte_indexed_consumer_requires_pointer_scale_and_guard() {
        verify(
            &[0x48, 0x8b, 0x04, 0xc1],
            Register::RCX,
            Consumer::Indexed(8),
            &[(3, 0xc2), (3, 0x81), (3, 0xc9), (0, 0x40)],
        );
        // cmp rdi, 24 / jae done / movzx r9d, [r10+rdi] / done: ret
        verify(
            &[
                0x48, 0x83, 0xff, 24, 0x73, 5, 0x45, 0x0f, 0xb6, 0x0c, 0x3a, 0xc3,
            ],
            Register::R10,
            Consumer::Indexed(1),
            &[(3, 25), (4, 0x72), (5, 4), (10, 0x32)],
        );
    }

    #[test]
    fn byte_descriptor_requires_pointer_length_and_contiguous_slots() {
        verify(
            &[
                0x48, 0x89, 0x4c, 0x24, 0x38, 0xb9, 24, 0, 0, 0, 0x48, 0x89, 0x4c, 0x24, 0x40,
                0x48, 0x8d, 0x4c, 0x24, 0x38,
            ],
            Register::RCX,
            Consumer::Descriptor(24),
            &[(2, 0x54), (6, 23), (12, 0x54), (14, 0x38), (19, 0x40)],
        );
    }
}
