// Encodes hosted AArch64 CPU feature probes as register-transparent call stubs
// that preserve caller-saved GPRs, all vector lanes, LR, and NZCV.
use super::{
    Aarch64SelectedFormEncodingError as Error, ValidatedAarch64SelectedFormEncoding as Encoded,
    selected_forms,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeKey, RegisterOperation, SelectedInstructionKind as Kind,
};
use target::{Aarch64TargetFeature as Feature, CpuFeature, NativeTarget, ObjectFormat};
use target_aarch64::form_effects::register_access::PROBE_BYTES;

// @Volatile: must match the relocation patch offset expected by the object
// emitter for hosted CPU probe imports (36 instructions = 144 bytes).
pub const PROBE_CALL_OFFSET: usize = 36 * 4;

pub fn encode_cpu_probe(
    target: NativeTarget,
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
    if target.architecture != target::Architecture::Aarch64 {
        return Err(Error::AlternativeMismatch);
    }
    selected_forms::validate_request(physical, kind, alternative, operands)?;
    let Kind::RegisterAccess {
        operation: RegisterOperation::CpuFeatureProbe(CpuFeature::Aarch64(feature)),
    } = kind
    else {
        return Err(Error::AlternativeMismatch);
    };
    let destination = selected_forms::resolve_gpr64(physical, operands[0])?;
    Ok(Encoded {
        bytes: probe(target.object_format, feature, destination)?,
        footprint: selected_forms::footprint(kind, operands),
    })
}

fn probe(format: ObjectFormat, feature: Feature, destination: u8) -> Result<Vec<u8>, Error> {
    // [0,144) x0..x17, [144,160) LR/NZCV, [160,672) q0..q31,
    // [672,688) result and size_t. Linux uses the latter slot to preserve x18.
    const FRAME: u32 =
        selected_instructions::MachineEncodedStackEffect::AARCH64_CPU_PROBE_BYTES as u32;
    const NAME: usize = 320;
    let pair = |base: u32, first: u32, second: u32, offset: u32| {
        base | (offset << 15) | (second << 10) | (31 << 5) | first
    };
    let mut words = vec![0xd100_03ff | (FRAME << 10)]; // sub sp,sp,#FRAME
    for first in (0..18).step_by(2) {
        words.push(pair(0xa900_0000, first, first + 1, first));
    }
    words.push(0xd53b_4209); // mrs x9,nzcv
    words.push(pair(0xa900_0000, 30, 9, 18));
    for first in (0..32).step_by(2) {
        words.push(pair(0xad00_0000, first, first + 1, 10 + first));
    }
    let mut name = &[][..];
    let (auxiliary_key, first_bit, width) = target::aarch64_linux_probe(feature);
    match format {
        ObjectFormat::Elf => {
            words.push(0xf900_03f2 | (85 << 10)); // str x18,[sp,#680]
            words.push(0xd280_0000 | ((auxiliary_key as u32) << 5)); // getauxval
        }
        ObjectFormat::Coff => {
            let Some(processor_feature) = target::aarch64_windows_probe(feature) else {
                // Object emission reserves a BL relocation at +144 for every
                // probe. Return false and jump over that slot without calling
                // IsProcessorFeaturePresent with an unrelated feature ID.
                let word_count = usize::from(PROBE_BYTES) / 4;
                let mut unavailable = vec![0xd503_201fu32; word_count];
                unavailable[0] = 0x5280_0000 | u32::from(destination);
                unavailable[1] = 0x1400_0000 | (word_count as u32 - 1);
                unavailable[PROBE_CALL_OFFSET / 4] = 0x9400_0000;
                return Ok(unavailable.into_iter().flat_map(u32::to_le_bytes).collect());
            };
            words.push(0x5280_0000 | processor_feature << 5);
        }
        ObjectFormat::MachO => {
            name = target::aarch64_macos_probe(feature).to_bytes_with_nul();
            if name.len() > usize::from(PROBE_BYTES) - NAME {
                return Err(Error::AlternativeMismatch);
            }
            // sysctlbyname(name, &result, &size, NULL, 0)
            words.push(0x1000_0000 | ((NAME as u32 / 4 - words.len() as u32) << 5));
            words.extend([
                0x9100_03e1 | (672 << 10),
                0x9100_03e2 | (680 << 10),
                0xd280_0089,
                0xf900_0049,
                0xf900_003f,
                0xd280_0003,
                0xd280_0004,
            ]);
        }
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent | ObjectFormat::AlphaTape => {
            return Err(Error::AlternativeMismatch);
        }
    }
    // Pad per-OS argument setup with NOPs so the BL always lands at
    // PROBE_CALL_OFFSET and the emitter can relocate a single fixed offset.
    words.resize(PROBE_CALL_OFFSET / 4, 0xd503_201f);
    words.push(0x9400_0000); // BL, relocated against the hosted import
    if format == ObjectFormat::Elf {
        words.push(0xf940_03f2 | (85 << 10)); // ldr x18,[sp,#680]
        let last_bit = first_bit + width - 1;
        words.push(0xd340_0000 | (u32::from(first_bit) << 16) | (u32::from(last_bit) << 10)); // ubfx x0,x0,#first_bit,#width
        if width == 2 {
            words.extend([0x7100_0c1f, 0x1a9f_17e0]); // cmp w0,#3; cset w0,eq
        }
    } else {
        if format == ObjectFormat::MachO {
            words.extend([0x7100_001f, 0xb940_03e9 | (168 << 10), 0x1a9f_0120]); // success ? result : 0
        }
        words.extend([0x7100_001f, 0x1a9f_07e0]); // cmp w0,#0; cset w0,ne
    }
    // Stage the boolean in the scratch slot [sp, #672] before restoring
    // x0..x17; destination may be one of those registers, so we load it after
    // the restore loop and branch past the inline Mach-O sysctl name bytes.
    words.push(0xf900_03e0 | (84 << 10));
    for first in (0..32).step_by(2) {
        words.push(pair(0xad40_0000, first, first + 1, 10 + first));
    }
    words.push(pair(0xa940_0000, 30, 9, 18));
    words.push(0xd51b_4209); // msr nzcv,x9
    for first in (0..18).step_by(2) {
        words.push(pair(0xa940_0000, first, first + 1, first));
    }
    words.push(0xf940_03e0 | (84 << 10) | u32::from(destination));
    words.push(0x9100_03ff | (FRAME << 10));
    words.push(0x1400_0000 | (u32::from(PROBE_BYTES) / 4 - words.len() as u32));
    let mut bytes: Vec<_> = words.into_iter().flat_map(u32::to_le_bytes).collect();
    bytes.resize(usize::from(PROBE_BYTES), 0);
    bytes[NAME..NAME + name.len()].copy_from_slice(name);
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn hosted_cpu_probe_preserves_call_field_and_returns_a_boolean() {
        let physical = crate::validated_aarch64_physical_register_model();
        let alternative = MachineAlternativeKey {
            family: selected_instructions::MachineAlternativeFamily::CpuFeatureProbe,
            variant: 0,
        };
        for (feature, auxiliary_key, first_bit, last_bit, flag, key) in [
            (Feature::Neon, 16, 1, 1, Some(19), "hw.optional.neon"),
            (
                Feature::DotProd,
                16,
                20,
                20,
                Some(43),
                "hw.optional.arm.FEAT_DotProd",
            ),
            (
                Feature::Pmull,
                16,
                4,
                4,
                Some(30),
                "hw.optional.arm.FEAT_PMULL",
            ),
            (
                Feature::Sha3,
                16,
                17,
                17,
                Some(64),
                "hw.optional.arm.FEAT_SHA3",
            ),
            (
                Feature::Sve,
                16,
                22,
                22,
                Some(46),
                "hw.optional.arm.FEAT_SVE",
            ),
            (Feature::Lse, 16, 8, 8, Some(34), "hw.optional.arm.FEAT_LSE"),
            (
                Feature::Fp16,
                16,
                9,
                10,
                Some(67),
                "hw.optional.arm.FEAT_FP16",
            ),
            (Feature::Rdm, 16, 12, 12, None, "hw.optional.arm.FEAT_RDM"),
            (
                Feature::Crc32,
                16,
                7,
                7,
                Some(31),
                "hw.optional.arm.FEAT_CRC32",
            ),
            (Feature::Aes, 16, 3, 3, Some(30), "hw.optional.arm.FEAT_AES"),
            (
                Feature::Sha2,
                16,
                6,
                6,
                Some(30),
                "hw.optional.arm.FEAT_SHA256",
            ),
            (
                Feature::I8mm,
                26,
                13,
                13,
                Some(66),
                "hw.optional.arm.FEAT_I8MM",
            ),
            (Feature::Cssc, 26, 34, 34, None, "hw.optional.arm.FEAT_CSSC"),
            (Feature::Dit, 16, 24, 24, None, "hw.optional.arm.FEAT_DIT"),
            (Feature::Sb, 16, 29, 29, None, "hw.optional.arm.FEAT_SB"),
        ] {
            let kind = Kind::RegisterAccess {
                operation: RegisterOperation::CpuFeatureProbe(CpuFeature::Aarch64(feature)),
            };
            for target in [
                NativeTarget::linux_arm64(),
                NativeTarget::macos_arm64(),
                NativeTarget::windows_arm64(),
            ] {
                let destination = physical.model().view_named("x12").unwrap().id;
                let encoded =
                    encode_cpu_probe(target, physical, kind, alternative, &[destination]).unwrap();
                assert_eq!(encoded.footprint().encoded, crate::cpu_probe_effects());
                let bytes = encoded.bytes();
                let word = |index: usize| {
                    u32::from_le_bytes(bytes[index * 4..index * 4 + 4].try_into().unwrap())
                };
                assert_eq!(word(PROBE_CALL_OFFSET / 4), 0x9400_0000);
                assert_eq!(bytes.len(), usize::from(PROBE_BYTES));
                if target.object_format == ObjectFormat::Coff && flag.is_none() {
                    assert_eq!(word(0), 0x5280_000c); // mov w12,#0
                    assert_eq!(word(1), 0x1400_0057); // b +348
                    continue;
                }
                assert_eq!(word(0), 0xd10a_c3ff);
                assert!(
                    bytes
                        .as_chunks::<4>()
                        .0
                        .contains(&0xf941_53ecu32.to_le_bytes())
                );
                match target.object_format {
                    ObjectFormat::Elf => {
                        assert_eq!(word(29), 0xd280_0000 | (auxiliary_key << 5));
                        assert_eq!(word(38), 0xd340_0000 | (first_bit << 16) | (last_bit << 10));
                        if feature == Feature::Fp16 {
                            assert_eq!(word(39), 0x7100_0c1f);
                            assert_eq!(word(40), 0x1a9f_17e0);
                        }
                    }
                    ObjectFormat::Coff => assert_eq!(word(28), 0x5280_0000 | flag.unwrap() << 5),
                    ObjectFormat::MachO => {
                        assert!(key.len() <= 31);
                        assert_eq!(word(28), 0x1000_0680);
                        assert!(bytes[320..].starts_with(key.as_bytes()));
                        assert_eq!(bytes[320 + key.len()], 0);
                    }
                    ObjectFormat::WasmModule
                    | ObjectFormat::WasmComponent
                    | ObjectFormat::AlphaTape => unreachable!(),
                }
            }
        }
    }
}
