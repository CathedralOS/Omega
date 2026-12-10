pub const ASM_SCRATCH_SLOT_COUNT: usize = 51;
pub const ASM_ZERO_FLAG_SLOT: usize = 14;
pub const ASM_SCRATCH_NAMES: [&str; ASM_SCRATCH_SLOT_COUNT] = [
    "eax",
    "ebx",
    "ecx",
    "edx",
    "esi",
    "edi",
    "r8d",
    "r9d",
    "r10d",
    "r11d",
    "r12d",
    "r13d",
    "r14d",
    "r15d",
    "zf",
    "asm#flags",
    "asm#flags_environment",
    "asm#sub_left",
    "asm#sub_right",
    "asm#flags_mask",
    "asm#flags_snapshot",
    "asm#comparison_result",
    "w0",
    "w1",
    "w2",
    "w3",
    "w4",
    "w5",
    "w6",
    "w7",
    "w8",
    "w9",
    "w10",
    "w11",
    "w12",
    "w13",
    "w14",
    "w15",
    "w16",
    "w17",
    "w18",
    "w19",
    "w20",
    "w21",
    "w22",
    "w23",
    "w24",
    "w25",
    "w26",
    "w27",
    "w28",
];
pub const ASM_SCRATCH_CLOBBERS: [&str; ASM_ZERO_FLAG_SLOT] = [
    "rax", "rbx", "rcx", "rdx", "rsi", "rdi", "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15",
];

pub fn is_unmodeled_x86_scratch_view(name: &str) -> bool {
    matches!(
        name,
        "rax"
            | "rbx"
            | "rcx"
            | "rdx"
            | "rsi"
            | "rdi"
            | "rsp"
            | "rbp"
            | "esp"
            | "ebp"
            | "ax"
            | "bx"
            | "cx"
            | "dx"
            | "si"
            | "di"
            | "sp"
            | "bp"
            | "al"
            | "ah"
            | "bl"
            | "bh"
            | "cl"
            | "ch"
            | "dl"
            | "dh"
            | "sil"
            | "dil"
            | "spl"
            | "bpl"
            | "r8"
            | "r9"
            | "r10"
            | "r11"
            | "r12"
            | "r13"
            | "r14"
            | "r15"
            | "r8w"
            | "r9w"
            | "r10w"
            | "r11w"
            | "r12w"
            | "r13w"
            | "r14w"
            | "r15w"
            | "r8b"
            | "r9b"
            | "r10b"
            | "r11b"
            | "r12b"
            | "r13b"
            | "r14b"
            | "r15b"
            | "rflags"
            | "eflags"
            | "flags"
            | "cf"
            | "of"
            | "sf"
            | "af"
            | "pf"
    )
}

pub const ASM_ARM_REGISTER_START: usize = 22;
pub const ASM_ARM_CLOBBERS: [&str; 29] = [
    "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13", "x14",
    "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26", "x27",
    "x28",
];

pub fn scratch_register(
    name: &str,
) -> Option<(usize, super::AsmTargetApplicability, &'static str)> {
    let x86 = |index: usize| {
        Some((
            index,
            super::AsmTargetApplicability::X86_64,
            ASM_SCRATCH_CLOBBERS[index],
        ))
    };
    match name {
        "eax" => x86(0),
        "ebx" => x86(1),
        "ecx" => x86(2),
        "edx" => x86(3),
        "esi" => x86(4),
        "edi" => x86(5),
        "r8d" => x86(6),
        "r9d" => x86(7),
        "r10d" => x86(8),
        "r11d" => x86(9),
        "r12d" => x86(10),
        "r13d" => x86(11),
        "r14d" => x86(12),
        "r15d" => x86(13),
        _ => {
            let bytes = name.as_bytes();
            if bytes.first() != Some(&b'w') {
                return None;
            }
            let reg = match bytes {
                [b'w', d0 @ b'0'..=b'9'] => (d0 - b'0') as usize,
                [b'w', d0 @ b'1'..=b'2', d1 @ b'0'..=b'9'] => {
                    let value = ((d0 - b'0') * 10 + (d1 - b'0')) as usize;
                    if value <= 28 {
                        value
                    } else {
                        return None;
                    }
                }
                _ => return None,
            };
            Some((
                ASM_ARM_REGISTER_START + reg,
                super::AsmTargetApplicability::Aarch64,
                ASM_ARM_CLOBBERS[reg],
            ))
        }
    }
}

pub fn is_unmodeled_aarch64_scratch_view(name: &str) -> bool {
    matches!(name, "wsp" | "xzr" | "wzr" | "x31" | "w31" | "w29" | "w30")
        || name
            .strip_prefix('x')
            .is_some_and(|number| number.parse::<u8>().is_ok_and(|register| register <= 30))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn direct_scratch_register_lookup_matches_all_51_slots() {
        for (slot, name) in ASM_SCRATCH_NAMES.iter().enumerate() {
            let got = scratch_register(name);
            if slot < ASM_ZERO_FLAG_SLOT {
                assert_eq!(
                    got,
                    Some((
                        slot,
                        super::super::AsmTargetApplicability::X86_64,
                        ASM_SCRATCH_CLOBBERS[slot]
                    ))
                );
            } else if slot >= ASM_ARM_REGISTER_START {
                assert_eq!(
                    got,
                    Some((
                        slot,
                        super::super::AsmTargetApplicability::Aarch64,
                        ASM_ARM_CLOBBERS[slot - ASM_ARM_REGISTER_START]
                    ))
                );
            } else {
                assert_eq!(got, None);
            }
        }
        assert_eq!(scratch_register("w00"), None);
        assert_eq!(scratch_register("w29"), None);
        assert_eq!(scratch_register("rax"), None);
    }
}
