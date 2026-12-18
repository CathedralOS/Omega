// Privileged EL1 CPU feature probes for freestanding AArch64 targets (hosted
// profiles must query the OS feature API instead).
use target::Aarch64TargetFeature;

const CPACR_EL1: u32 = 0xd538_1040;
const ID_AA64PFR0_EL1: u32 = 0xd538_0400;
const ID_AA64ISAR0_EL1: u32 = 0xd538_0600;

// Encode a stack-free EL1 feature probe that writes 0 or 1 into `destination`
// and clobbers `NZCV`. We read `CPACR_EL1` first and bail to `movz Wd, #0` if
// `FPEN[0]` (bit 20) — or `ZEN[0]` (bit 16) for SVE — is clear, because EL1
// vector access is gated independently of EL0 and probing a disabled unit
// would report an unusable feature.
pub fn encode(feature: Aarch64TargetFeature, destination: u8) -> Option<Vec<u8>> {
    use Aarch64TargetFeature::*;
    if destination > 30 {
        return None;
    }
    let register = u32::from(destination);
    let mut words = vec![CPACR_EL1 | register];
    // TBZ to the final MOVZ. Only SVE also needs ZEN.
    let sve = feature == Sve;
    words.push(0x3600_0000 | (20 << 19) | ((6 + u32::from(sve)) << 5) | register);
    if sve {
        words.push(0x3600_0000 | (16 << 19) | (6 << 5) | register);
    }
    // `ID_AA64PFR0_EL1.AdvSIMD` encodes absence as `0xf` and implemented
    // levels as `0x0`/`0x1`, so Neon tests `< 2` (`LO`). PMULL requires AES
    // level 2 (`>= 2`, `HS`); all other fields are absent at 0 (`>= 1`, `HS`).
    let (identification, shift, threshold, condition) = match feature {
        Neon => (ID_AA64PFR0_EL1, 20, 2, 3), // LO
        Sve => (ID_AA64PFR0_EL1, 32, 1, 2),  // HS
        Pmull => (ID_AA64ISAR0_EL1, 4, 2, 2),
        Sha3 => (ID_AA64ISAR0_EL1, 32, 1, 2),
        DotProd => (ID_AA64ISAR0_EL1, 44, 1, 2),
    };
    words.extend([
        identification | register,
        // UBFX Xd, Xd, #shift, #4
        0xd340_0000 | (shift << 16) | ((shift + 3) << 10) | (register << 5) | register,
        0xf100_001f | (threshold << 10) | (register << 5), // CMP
        0x1a9f_07e0 | ((condition ^ 1) << 12) | register,  // CSET
        0x1400_0002,                                       // B done
        0x5280_0000 | register,                            // MOVZ Wd, #0
    ]);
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
                assert_eq!(words[0], 0xd538_1040 | register);
                let start = words.len() - 6;
                assert_eq!(start, if feature == Sve { 3 } else { 2 });
                for (index, word) in words.iter().enumerate().take(start).skip(1) {
                    assert_eq!(word & 0xff00_001f, 0x3600_0000 | register);
                    assert_eq!((word >> 19) & 31, if index == 1 { 20 } else { 16 });
                    assert_eq!(index + ((word >> 5) & 0x3fff) as usize, words.len() - 1);
                }
                let body = &words[start..];
                assert_eq!(body[0], 0xd520_0000 | (identification << 5) | register);
                assert_eq!((body[1] >> 16) & 63, shift);
                assert_eq!((body[1] >> 10) & 63, shift + 3);
                assert_eq!((body[2] >> 10) & 4095, threshold);
                assert_eq!((body[3] >> 12) & 15, inverse);
                assert_eq!(body[4], 0x1400_0002);
                assert_eq!(body[5], 0x5280_0000 | register);
            }
        }
    }
}
