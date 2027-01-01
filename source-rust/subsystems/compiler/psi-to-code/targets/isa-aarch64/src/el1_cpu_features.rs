// Privileged EL1 CPU feature probes for freestanding AArch64 targets (hosted
// profiles must query the OS feature API instead).
use target::Aarch64TargetFeature;

const CPACR_EL1: u32 = 0xd538_1040;
const ID_AA64PFR0_EL1: u32 = 0xd538_0400;
const ID_AA64ISAR0_EL1: u32 = 0xd538_0600;
const ID_AA64ISAR1_EL1: u32 = 0xd538_0620;
const ID_AA64ISAR2_EL1: u32 = 0xd538_0640;

// Encode a stack-free EL1 feature probe that writes 0 or 1 into `destination`
// and clobbers `NZCV`. Vector probes read `CPACR_EL1` and bail to `movz Wd, #0` if
// `FPEN[0]` (bit 20) — or `ZEN[0]` (bit 16) for SVE — is clear, because EL1
// vector access is gated independently of EL0 and probing a disabled unit
// would report an unusable feature.
pub fn encode(feature: Aarch64TargetFeature, destination: u8) -> Option<Vec<u8>> {
    use Aarch64TargetFeature::*;
    if destination > 30 {
        return None;
    }
    let register = u32::from(destination);
    let mut words = Vec::with_capacity(9);
    let vector = !matches!(feature, Lse | Crc32 | Cssc | Dit | Sb);
    if vector {
        words.push(CPACR_EL1 | register);
        // TBZ to the final MOVZ. Only SVE also needs ZEN.
        let sve = feature == Sve;
        words.push(0x3600_0000 | (20 << 19) | ((6 + u32::from(sve)) << 5) | register);
        if sve {
            words.push(0x3600_0000 | (16 << 19) | (6 << 5) | register);
        }
    }
    // `ID_AA64PFR0_EL1.AdvSIMD` encodes absence as `0xf` and implemented
    // levels as `0x0`/`0x1`, so Neon tests `< 2` (`LO`). FP16 requires both
    // AdvSIMD and FP fields to be exactly 1. PMULL and LSE start at level 2.
    let (identification, shift, threshold, condition) = match feature {
        Neon => (ID_AA64PFR0_EL1, 20, 2, 3), // LO
        Sve => (ID_AA64PFR0_EL1, 32, 1, 2),  // HS
        Pmull => (ID_AA64ISAR0_EL1, 4, 2, 2),
        Sha3 => (ID_AA64ISAR0_EL1, 32, 1, 2),
        DotProd => (ID_AA64ISAR0_EL1, 44, 1, 2),
        Lse => (ID_AA64ISAR0_EL1, 20, 2, 2),
        Fp16 => (ID_AA64PFR0_EL1, 16, 0x11, 0),
        Rdm => (ID_AA64ISAR0_EL1, 28, 1, 2),
        Crc32 => (ID_AA64ISAR0_EL1, 16, 1, 2),
        Aes => (ID_AA64ISAR0_EL1, 4, 1, 2),
        Sha2 => (ID_AA64ISAR0_EL1, 12, 1, 2),
        I8mm => (ID_AA64ISAR1_EL1, 52, 1, 2),
        Cssc => (ID_AA64ISAR2_EL1, 52, 1, 2),
        Dit => (ID_AA64PFR0_EL1, 48, 1, 2),
        Sb => (ID_AA64ISAR1_EL1, 36, 1, 2),
    };
    let last_bit = shift + if feature == Fp16 { 7 } else { 3 };
    words.extend([
        identification | register,
        0xd340_0000 | (shift << 16) | (last_bit << 10) | (register << 5) | register,
        0xf100_001f | (threshold << 10) | (register << 5), // CMP
        0x1a9f_07e0 | ((condition ^ 1) << 12) | register,  // CSET
    ]);
    if vector {
        words.extend([0x1400_0002, 0x5280_0000 | register]); // B done; MOVZ Wd, #0
    }
    Some(words.into_iter().flat_map(u32::to_le_bytes).collect())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn el1_cpu_features_gate_the_identification_field_on_vector_access() {
        use Aarch64TargetFeature::*;
        for (feature, identification, shift, threshold, inverse) in [
            (Neon, 0xc020, 20, 2, 2),
            (Pmull, 0xc030, 4, 2, 3),
            (DotProd, 0xc030, 44, 1, 3),
            (Sha3, 0xc030, 32, 1, 3),
            (Sve, 0xc020, 32, 1, 3),
            (Lse, 0xc030, 20, 2, 3),
            (Fp16, 0xc020, 16, 0x11, 1),
            (Rdm, 0xc030, 28, 1, 3),
            (Crc32, 0xc030, 16, 1, 3),
            (Aes, 0xc030, 4, 1, 3),
            (Sha2, 0xc030, 12, 1, 3),
            (I8mm, 0xc031, 52, 1, 3),
            (Cssc, 0xc032, 52, 1, 3),
            (Dit, 0xc020, 48, 1, 3),
            (Sb, 0xc031, 36, 1, 3),
        ] {
            assert!(encode(feature, 31).is_none());
            for destination in 0..=30 {
                let bytes = encode(feature, destination).unwrap();
                let words: Vec<_> = bytes
                    .as_chunks::<4>()
                    .0
                    .iter()
                    .map(|word| u32::from_le_bytes(*word))
                    .collect();
                let register = u32::from(destination);
                let scalar = matches!(feature, Lse | Crc32 | Cssc | Dit | Sb);
                let start = if scalar {
                    0
                } else if feature == Sve {
                    3
                } else {
                    2
                };
                if !scalar {
                    assert_eq!(words[0], 0xd538_1040 | register);
                }
                for (index, word) in words.iter().enumerate().take(start).skip(1) {
                    assert_eq!(word & 0xff00_001f, 0x3600_0000 | register);
                    assert_eq!((word >> 19) & 31, if index == 1 { 20 } else { 16 });
                    assert_eq!(index + ((word >> 5) & 0x3fff) as usize, words.len() - 1);
                }
                let body = &words[start..];
                assert_eq!(body[0], 0xd520_0000 | (identification << 5) | register);
                assert_eq!((body[1] >> 16) & 63, shift);
                assert_eq!(
                    (body[1] >> 10) & 63,
                    shift + if feature == Fp16 { 7 } else { 3 }
                );
                assert_eq!((body[2] >> 10) & 4095, threshold);
                assert_eq!((body[3] >> 12) & 15, inverse);
                if scalar {
                    assert_eq!(body.len(), 4);
                } else {
                    assert_eq!(body[4], 0x1400_0002);
                    assert_eq!(body[5], 0x5280_0000 | register);
                }
            }
        }
    }
}
