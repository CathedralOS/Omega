// We define target architectures, object formats, physical register identities,
// and the integer result register banks of ordinary native calling conventions
// so that both the native plan evaluator and embedded target admission agree on
// one register numbering and ABI table. `MachineRegister` maps each physical
// register to a `(class, index)` wire pair and packs the non-Alpha classes into
// disjoint byte ranges in `codec_index` via `BANK_BASE` and `BANK_LANES`.
// `NativeCallingConvention::for_target` pairs `(Architecture, ObjectFormat)`
// into the calling convention that governs direct register returns.

// We intentionally stop at target identity, register numbering, and integer
// result banks here; full ABI parameter assignment, stack-frame layout, and
// relocation emission belong to `psi-to-code`.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Architecture {
    Aarch64,
    X86_64,
    Wasm32,
    Wasm64,
    Alpha,
    Riscv64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ObjectFormat {
    Elf,
    MachO,
    Coff,
    WasmModule,
    WasmComponent,
    AlphaTape,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum MachineRegister {
    X86Rax,
    X86Rcx,
    X86Rdx,
    X86Rbx,
    X86Rsp,
    X86Rbp,
    X86Rsi,
    X86Rdi,
    X86R8,
    X86R9,
    X86R10,
    X86R11,
    X86R12,
    X86R13,
    X86R14,
    X86R15,
    X86Xmm(u8),
    Aarch64X(u8),
    Aarch64V(u8),
    Alpha(u8),
    RiscvX(u8),
    RiscvF(u8),
}

impl MachineRegister {
    // @Volatile: flat byte encoding must stay in sync with Psi wire codecs.
    // Non-Alpha banks occupy disjoint ranges indexed by wire class:
    //   class 1 (x86 GPR):   0..16   (base 0,   16 lanes)
    //   class 2 (x86 XMM):   32..48  (base 32,  16 lanes)
    //   class 3 (AArch64 X): 64..96  (base 64,  32 lanes)
    //   class 4 (AArch64 V): 128..160 (base 128, 32 lanes)
    //   class 6 (RISC-V X): 160..192 (base 160, 32 lanes)
    //   class 7 (RISC-V F): 192..224 (base 192, 32 lanes)
    // Alpha registers bypass the table and emit their raw tape register index.
    pub const fn codec_index(self) -> u8 {
        if let Self::Alpha(index) = self {
            return index;
        }
        const BANK_BASE: [u8; 8] = [0, 0, 32, 64, 128, 0, 160, 192];
        const BANK_LANES: [u8; 8] = [1, 16, 16, 32, 32, 1, 32, 32];
        let (class, index) = self.wire_class_index();
        let bank = class as usize;
        BANK_BASE[bank] + index % BANK_LANES[bank]
    }

    pub const fn wire_class_index(self) -> (u8, u8) {
        match self {
            Self::X86Rax => (1, 0),
            Self::X86Rcx => (1, 1),
            Self::X86Rdx => (1, 2),
            Self::X86Rbx => (1, 3),
            Self::X86Rsp => (1, 4),
            Self::X86Rbp => (1, 5),
            Self::X86Rsi => (1, 6),
            Self::X86Rdi => (1, 7),
            Self::X86R8 => (1, 8),
            Self::X86R9 => (1, 9),
            Self::X86R10 => (1, 10),
            Self::X86R11 => (1, 11),
            Self::X86R12 => (1, 12),
            Self::X86R13 => (1, 13),
            Self::X86R14 => (1, 14),
            Self::X86R15 => (1, 15),
            Self::X86Xmm(index) => (2, index),
            Self::Aarch64X(index) => (3, index),
            Self::Aarch64V(index) => (4, index),
            Self::Alpha(index) => (5, index),
            Self::RiscvX(index) => (6, index),
            Self::RiscvF(index) => (7, index),
        }
    }

    pub const fn architecture(self) -> Architecture {
        match self {
            Self::X86Rax
            | Self::X86Rcx
            | Self::X86Rdx
            | Self::X86Rbx
            | Self::X86Rsp
            | Self::X86Rbp
            | Self::X86Rsi
            | Self::X86Rdi
            | Self::X86R8
            | Self::X86R9
            | Self::X86R10
            | Self::X86R11
            | Self::X86R12
            | Self::X86R13
            | Self::X86R14
            | Self::X86R15
            | Self::X86Xmm(_) => Architecture::X86_64,
            Self::Aarch64X(_) | Self::Aarch64V(_) => Architecture::Aarch64,
            Self::Alpha(_) => Architecture::Alpha,
            Self::RiscvX(_) | Self::RiscvF(_) => Architecture::Riscv64,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NativeCallingConvention {
    MicrosoftX64,
    SystemVAMD64,
    Aapcs64,
    DarwinAapcs64,
    WasmCore,
    WasmCanonicalAbi,
    Alpha,
    RiscvLp64d,
}

impl NativeCallingConvention {
    pub const fn for_target(architecture: Architecture, format: ObjectFormat) -> Self {
        match (architecture, format) {
            (Architecture::Alpha, ObjectFormat::AlphaTape) => Self::Alpha,
            (Architecture::Alpha, _) | (_, ObjectFormat::AlphaTape) => {
                panic!("invalid Alpha target")
            }
            (Architecture::Riscv64, ObjectFormat::Elf) => Self::RiscvLp64d,
            (Architecture::Riscv64, _) => panic!("invalid RISC-V target"),
            (Architecture::X86_64, ObjectFormat::Coff) => Self::MicrosoftX64,
            (Architecture::X86_64, ObjectFormat::Elf | ObjectFormat::MachO) => Self::SystemVAMD64,
            (Architecture::Aarch64, ObjectFormat::Elf | ObjectFormat::Coff) => Self::Aapcs64,
            (Architecture::Aarch64, ObjectFormat::MachO) => Self::DarwinAapcs64,
            (Architecture::Wasm32 | Architecture::Wasm64, ObjectFormat::WasmModule) => {
                Self::WasmCore
            }
            (Architecture::Wasm32 | Architecture::Wasm64, ObjectFormat::WasmComponent) => {
                Self::WasmCanonicalAbi
            }
            // Remaining mismatched pairings (such as x86 with WasmModule) fall
            // back to `WasmCore` rather than panicking because `for_target` is
            // `const fn` and only Alpha and RISC-V pairings are structurally
            // rejected here.
            (
                Architecture::Wasm32 | Architecture::Wasm64,
                ObjectFormat::Elf | ObjectFormat::MachO | ObjectFormat::Coff,
            )
            | (
                Architecture::Aarch64 | Architecture::X86_64,
                ObjectFormat::WasmModule | ObjectFormat::WasmComponent,
            ) => Self::WasmCore,
        }
    }

    /// Integer components in return order for a result transported directly in registers.
    pub const fn integer_result_registers(self) -> &'static [MachineRegister] {
        use MachineRegister::*;
        match self {
            Self::Alpha => &[Alpha(0)],
            Self::RiscvLp64d => &[RiscvX(10), RiscvX(11)],
            Self::MicrosoftX64 => &[X86Rax],
            Self::SystemVAMD64 => &[X86Rax, X86Rdx],
            Self::Aapcs64 | Self::DarwinAapcs64 => &[Aarch64X(0), Aarch64X(1)],
            Self::WasmCore | Self::WasmCanonicalAbi => &[],
        }
    }
}

/// Architecture and object format of a concrete target accepted by the checked instruction catalog.
pub fn target_platform(name: &str) -> Option<(Architecture, ObjectFormat)> {
    use Architecture::*;
    use ObjectFormat::*;
    Some(match name {
        "alpha_bootstrap" => (Alpha, AlphaTape),
        "linux_x86_64" => (X86_64, Elf),
        "linux_arm64" => (Aarch64, Elf),
        "linux_riscv64" => (Riscv64, Elf),
        "macos_x86_64" => (X86_64, MachO),
        "macos_arm64" => (Aarch64, MachO),
        "windows_x86_64" | "uefi_x86_64" => (X86_64, Coff),
        "windows_arm64" => (Aarch64, Coff),
        "wasm32_wasi" | "wasm32_freestanding" => (Wasm32, WasmModule),
        "wasm32_wasi_p2" => (Wasm32, WasmComponent),
        "wasm64_wasi" | "wasm64_freestanding" => (Wasm64, WasmModule),
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        Architecture, MachineRegister, NativeCallingConvention, ObjectFormat, target_platform,
    };

    #[test]
    fn riscv64_target_platform_abi_and_register_encoding_match_contract() {
        assert_eq!(
            target_platform("linux_riscv64"),
            Some((Architecture::Riscv64, ObjectFormat::Elf))
        );
        let abi = NativeCallingConvention::for_target(Architecture::Riscv64, ObjectFormat::Elf);
        assert_eq!(abi, NativeCallingConvention::RiscvLp64d);
        assert_eq!(
            abi.integer_result_registers(),
            &[MachineRegister::RiscvX(10), MachineRegister::RiscvX(11)]
        );
        let a0 = MachineRegister::RiscvX(10);
        let fa0 = MachineRegister::RiscvF(10);
        assert_eq!(a0.wire_class_index(), (6, 10));
        assert_eq!(fa0.wire_class_index(), (7, 10));
        assert_eq!(a0.codec_index(), 170);
        assert_eq!(fa0.codec_index(), 202);
        assert_eq!(a0.architecture(), Architecture::Riscv64);
        assert_eq!(fa0.architecture(), Architecture::Riscv64);
    }
}
