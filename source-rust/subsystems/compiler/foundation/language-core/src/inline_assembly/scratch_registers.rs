// Maps x86-64 and AArch64 inline-assembly scratch register names to dense slot
// indices, target applicability, and clobber spellings, and classifies
// unmodeled hardware register views for refusal.

// @Volatile: slot layout across `ASM_SCRATCH_NAMES`, `ASM_SCRATCH_CLOBBERS`,
// `ASM_ARM_CLOBBERS`, and `scratch_register` must stay in lockstep:
//   0..14  -> 32-bit x86 GPR views (`eax`..`r15d`), indexed identically to `ASM_SCRATCH_CLOBBERS`
//   14..22 -> `zf` (`ASM_ZERO_FLAG_SLOT`) and synthetic `asm#*` flags/comparison slots
//   22..51 -> AArch64 `w0`..`w28` (`ASM_ARM_REGISTER_START..`), indexed identically to `ASM_ARM_CLOBBERS`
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

// Hardware x86 register views that exist on the CPU (16/8-bit aliases,
// stack/frame pointers, non-ZF flags) but are intentionally refused by the
// whole-register scratch model so diagnostics can distinguish them from typos.
pub fn is_unmodeled_x86_scratch_view(name: &str) -> bool {
    matches!(
        name,
        "rsp"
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
        "eax" | "rax" => x86(0),
        "ebx" | "rbx" => x86(1),
        "ecx" | "rcx" => x86(2),
        "edx" | "rdx" => x86(3),
        "esi" | "rsi" => x86(4),
        "edi" | "rdi" => x86(5),
        "r8d" | "r8" => x86(6),
        "r9d" | "r9" => x86(7),
        "r10d" | "r10" => x86(8),
        "r11d" | "r11" => x86(9),
        "r12d" | "r12" => x86(10),
        "r13d" | "r13" => x86(11),
        "r14d" | "r14" => x86(12),
        "r15d" | "r15" => x86(13),
        _ => {
            let bytes = name.as_bytes();
            if !matches!(bytes.first(), Some(b'w' | b'x')) {
                return None;
            }
            // Match raw ASCII bytes rather than `str::parse` so leading zeros
            // (`w00`), signs, and reserved registers (`w29` fp, `w30` lr, `w31`/`wzr`)
            // are rejected directly.
            let register = match bytes {
                [_, d0 @ b'0'..=b'9'] => (d0 - b'0') as usize,
                [_, d0 @ b'1'..=b'2', d1 @ b'0'..=b'9'] => {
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
                ASM_ARM_REGISTER_START + register,
                super::AsmTargetApplicability::Aarch64,
                ASM_ARM_CLOBBERS[register],
            ))
        }
    }
}

// Hardware AArch64 views intentionally excluded from the scratch
// model (frame/link registers `29`/`30`, and `wsp`/`xzr`/`wzr`).
pub fn is_unmodeled_aarch64_scratch_view(name: &str) -> bool {
    matches!(
        name,
        "wsp" | "xzr" | "wzr" | "x31" | "w31" | "w29" | "w30" | "x29" | "x30"
    )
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
        for slot in 0..ASM_SCRATCH_SLOT_COUNT {
            let Some(narrow) = super::super::AsmRegisterView::from_scratch_slot(slot) else {
                continue;
            };
            let wide = super::super::AsmRegisterView::from_name(narrow.clobber()).unwrap();
            assert_eq!(wide.slot(), narrow.slot());
            assert_eq!(wide.parent(), narrow.parent());
            assert_eq!((narrow.bits(), wide.bits()), (32, 64));
            for view in [narrow, wide] {
                assert_eq!(
                    super::super::AsmRegisterView::from_tag(view.tag()),
                    Some(view)
                );
            }
        }
        for name in ["x00", "x29", "sp", "wsp", "xzr", "ax", "ah", "r8w", "rsp"] {
            assert_eq!(scratch_register(name), None);
        }
    }
}
