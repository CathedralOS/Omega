// Unit tests for `runtime_scalar_custody`: ensures AArch64 hosted byte-output
// decoding binds the exact operating system and rejects cross-OS/cross-ISA targets.

use super::{MachineRegister, NativeTarget, decode_selected_byte_output};

#[test]
fn selected_hosted_output_decoder_binds_the_exact_operating_system() {
    let linux = [
        0x3900_03e9_u32,
        0xd280_0020,
        0x9100_03e1,
        0xd280_0022,
        0xd280_0808,
        0xd400_0001,
        0xf100_001f,
        0x5400_004c,
        0xd420_0000,
    ];
    let macos = [
        0x3900_03e9_u32,
        0xd280_0020,
        0x9100_03e1,
        0xd280_0022,
        0xd280_0090,
        0xd400_1001,
        0x5400_0062,
        0xf100_041f,
        0x5400_0040,
        0xd420_0000,
    ];
    for (target, words) in [
        (NativeTarget::linux_arm64(), linux.as_slice()),
        (NativeTarget::macos_arm64(), macos.as_slice()),
    ] {
        let bytes = words
            .iter()
            .flat_map(|word| word.to_le_bytes())
            .collect::<Vec<_>>();
        assert_eq!(
            decode_selected_byte_output(target, &bytes),
            Some((MachineRegister::Aarch64X(9), 0))
        );
        for wrong in [
            NativeTarget::linux_x64(),
            NativeTarget::windows_x64(),
            if target == NativeTarget::linux_arm64() {
                NativeTarget::macos_arm64()
            } else {
                NativeTarget::linux_arm64()
            },
        ] {
            assert_eq!(
                decode_selected_byte_output(wrong, &bytes),
                None,
                "wrong target {wrong:?}"
            );
        }
    }
}
