// Emits self-contained x86-64 `cpuid` and `xgetbv` feature probes without
// assuming the build host's CPU or OS state.

use super::{Error, mov_reg};
use target::X86TargetFeature;

#[derive(Clone, Copy)]
enum Register {
    Eax = 0,
    Ecx = 1,
    Edx = 2,
    Ebx = 3,
}

fn cpuid(bytes: &mut Vec<u8>, leaf: u32, subleaf: u32) {
    bytes.push(0xb8);
    bytes.extend(leaf.to_le_bytes());
    bytes.push(0xb9);
    bytes.extend(subleaf.to_le_bytes());
    bytes.extend([0x0f, 0xa2]);
}

fn require_mask(bytes: &mut Vec<u8>, register: Register, mask: u32) -> usize {
    // AND and CMP the requested bits, then jump to the common false result.
    bytes.extend([0x81, 0xe0 | register as u8]);
    bytes.extend(mask.to_le_bytes());
    bytes.extend([0x81, 0xf8 | register as u8]);
    bytes.extend(mask.to_le_bytes());
    bytes.extend([0x75, 0]);
    bytes.len() - 1
}

pub(super) fn encode(feature: X86TargetFeature, destination: u8) -> Result<Vec<u8>, Error> {
    use Register::*;
    use X86TargetFeature::*;
    if destination > 15 || destination == 4 {
        return Err(Error::EncodedFormMismatch);
    }
    let (leaf, register, bit) = match feature {
        Sse2 => (1, Edx, 26),
        Sse3 => (1, Ecx, 0),
        Pclmulqdq => (1, Ecx, 1),
        Ssse3 => (1, Ecx, 9),
        Fma3 => (1, Ecx, 12),
        CompareExchange16Bytes => (1, Ecx, 13),
        Sse4_1 => (1, Ecx, 19),
        Sse4_2 => (1, Ecx, 20),
        AesNi => (1, Ecx, 25),
        Avx => (1, Ecx, 28),
        F16c => (1, Ecx, 29),
        Avx2 => (7, Ebx, 5),
        Bmi1 => (7, Ebx, 3),
        Bmi2 => (7, Ebx, 8),
        Avx512f => (7, Ebx, 16),
        Avx512dq => (7, Ebx, 17),
        ShaNi => (7, Ebx, 29),
        Avx512bw => (7, Ebx, 30),
        Avx512vl => (7, Ebx, 31),
        Avx512Vnni => (7, Ecx, 11),
        AvxVnni => (7, Eax, 4),
    };
    let required = target::X86FeatureSet::from_feature(feature).with_implied();
    let needs_vector_state = required.contains(Avx);
    let capacity = match (needs_vector_state, leaf) {
        (true, _) => 128,
        (false, 7) => 64,
        (false, _) => 32,
    };
    let mut bytes = Vec::with_capacity(capacity);
    // At most four guards branch to the same false result. A displacement
    // always follows an opcode, so zero marks a guard that was not emitted.
    let mut failure_offsets = [0usize; 4];
    // CPUID overwrites the nonvolatile RBX. Preserve it without touching the stack.
    mov_reg(&mut bytes, 3, 11, true);
    if leaf == 7 {
        cpuid(&mut bytes, 0, 0);
        bytes.extend([0x83, 0xf8, 7, 0x72, 0]); // cmp eax,7; jb false
        failure_offsets[0] = bytes.len() - 1;
    }
    if needs_vector_state {
        cpuid(&mut bytes, 1, 0);
        // Require XSAVE, OSXSAVE and AVX before executing XGETBV.
        failure_offsets[1] = require_mask(&mut bytes, Ecx, 7 << 26);
        bytes.extend([0x31, 0xc9, 0x0f, 0x01, 0xd0]);
        // XCR0 bits 1+2 (`0x06`) verify OS XMM/YMM saving; AVX-512 also
        // requires bits 5+6+7 (opmask, ZMM_Hi256, Hi16_ZMM), giving `0xe6`.
        let state = if required.contains(Avx512f) { 0xe6 } else { 6 };
        failure_offsets[2] = require_mask(&mut bytes, Eax, state);
    }
    cpuid(&mut bytes, leaf, 0);
    if feature == AvxVnni {
        bytes.extend([0x85, 0xc0, 0x74, 0]); // subleaf one must exist
        failure_offsets[3] = bytes.len() - 1;
        cpuid(&mut bytes, 7, 1);
    }
    // BT, SETC and MOVZX materialize a canonical bool even for bit 31.
    bytes.extend([
        0x0f,
        0xba,
        0xe0 | register as u8,
        bit,
        0x0f,
        0x92,
        0xc0,
        0x0f,
        0xb6,
        0xc0,
    ]);
    if failure_offsets != [0; 4] {
        bytes.extend([0xeb, 2]);
        for displacement in failure_offsets.into_iter().filter(|offset| *offset != 0) {
            bytes[displacement] = i8::try_from(bytes.len() - displacement - 1)
                .map_err(|_| Error::EncodedFormMismatch)? as u8;
        }
        bytes.extend([0x31, 0xc0]);
    }
    mov_reg(&mut bytes, 11, 3, true);
    mov_reg(&mut bytes, 0, destination, false);
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bmi_probes_read_distinct_leaf_seven_bits() {
        for (feature, bit) in [(X86TargetFeature::Bmi1, 3), (X86TargetFeature::Bmi2, 8)] {
            let bytes = encode(feature, 0).unwrap();
            let query = [
                0xb8, 7, 0, 0, 0, 0xb9, 0, 0, 0, 0, 0x0f, 0xa2, 0x0f, 0xba, 0xe3, bit,
            ];
            assert!(bytes.windows(query.len()).any(|window| window == query));
        }
    }

    #[test]
    fn every_catalog_probe_fits_and_only_vector_state_queries_execute_xgetbv() {
        for feature in X86TargetFeature::ALL {
            for destination in (0..16).filter(|register| *register != 4) {
                let bytes = encode(feature, destination).unwrap();
                assert!(bytes.len() <= 128, "{feature:?}");
                let instructions = |pattern: &[u8]| {
                    bytes
                        .windows(pattern.len())
                        .position(|part| part == pattern)
                };
                let cpuid = instructions(&[0x0f, 0xa2]).unwrap();
                let xgetbv = instructions(&[0x0f, 0x01, 0xd0]);
                let needs_state = target::X86FeatureSet::from_feature(feature)
                    .with_implied()
                    .contains(X86TargetFeature::Avx);
                assert_eq!(xgetbv.is_some(), needs_state, "{feature:?}");
                if let Some(position) = xgetbv {
                    assert!(position > cpuid);
                    assert!(instructions(&[0x81, 0xf9, 0, 0, 0, 0x1c, 0x75]).unwrap() < position);
                }
            }
        }
    }
}
