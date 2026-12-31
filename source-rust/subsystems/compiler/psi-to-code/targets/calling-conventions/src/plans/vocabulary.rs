// We define the calling-plan and machine-state vocabulary (`RegisterSet`, `ValueShape`, `ValueLocation`, `CallingPolicy`, `CallPlan`, `StatePlan`) along with canonical `StatePlan` identity encoding and register metadata helpers.

use crate::callback_materializations::CallbackMaterialization;
use semantic_vocabulary::{ClosedIntegerType, ClosedScalarType, IntegerType, ScalarType};
use target::Architecture;

pub use language_core::native_call::MachineRegister;

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct RegisterSet(Vec<MachineRegister>); // Kept strictly sorted and deduplicated by `register_code`.

impl RegisterSet {
    pub fn new(registers: impl IntoIterator<Item = MachineRegister>) -> Self {
        let mut registers = registers.into_iter().collect::<Vec<_>>();
        if registers.len() > 1
            && !registers
                .windows(2)
                .all(|pair| register_code(pair[0]) < register_code(pair[1]))
        {
            if !registers.is_sorted_by_key(|register| register_code(*register)) {
                registers.sort_unstable_by_key(|register| register_code(*register));
            }
            registers.dedup();
        }
        Self(registers)
    }

    pub fn as_slice(&self) -> &[MachineRegister] {
        &self.0
    }

    pub fn contains(&self, register: MachineRegister) -> bool {
        self.0
            .binary_search_by_key(&register_code(register), |candidate| {
                register_code(*candidate)
            })
            .is_ok()
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SystemVEightbyteClass {
    Integer,
    Sse,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueClass {
    Integer,
    /// A non-HFA composite whose Darwin stack slot follows AAPCS64 B.5/C.14.
    /// Its register movement is integer-like; it is not a scalar stack value.
    IntegerAggregate,
    Float,
    /// Internal 128-bit packed SIMD vector passed/returned in a single vector
    /// register (`v0..v7` on AArch64, `xmm0..xmm7` on x86-64).
    Vector128,
    BorrowedReference,
    BorrowedScalarReference,
    HomogeneousFloatAggregate {
        members: u8,
    },
    SystemVAggregate {
        first: SystemVEightbyteClass,
        second: SystemVEightbyteClass,
    },
}

impl ValueClass {
    /// Integer register fragments, including a classified composite.
    pub const fn is_integer(self) -> bool {
        matches!(self, Self::Integer | Self::IntegerAggregate)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ValueShape {
    pub class: ValueClass,
    pub byte_size: u32, // Storage footprint in bytes; 0 is only valid for canonical `Integer` ZSTs or borrowed references.
    pub alignment: u16, // Must be a nonzero power of two.
}

impl ValueShape {
    pub fn for_integer(integer: IntegerType) -> Option<Self> {
        Self::for_closed_integer(integer.try_into().ok()?)
    }

    /// Geometry reads an already closed width. A symbolic checking carrier
    /// must pass the fallible metadata boundary above before reaching it.
    pub fn for_closed_integer(integer: ClosedIntegerType) -> Option<Self> {
        if integer.is_address() && matches!(integer.bits(), 32 | 64) {
            let bytes = integer.bits() / 8;
            return Some(Self::integer(u32::from(bytes), bytes));
        }
        if integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
            || !matches!(integer.bits(), 8 | 16 | 32 | 64)
        {
            return None;
        }
        let bytes = integer.bits() / 8;
        Some(Self::integer(u32::from(bytes), bytes))
    }

    /// Enough whole bytes for the integer, aligned to the smallest power of
    /// two covering that size, with alignment capped at 8.
    ///
    /// The spec leaves integer alignment to the target's layout selection, so
    /// schema reflection and native placement share the selected defaults
    /// through `layout_plans`.
    pub fn standalone_integer(integer: ClosedIntegerType) -> Self {
        Self::integer_geometry(layout_planning::standalone_integer_geometry(integer.bits()))
    }

    /// The same integer as a structural record field: alignment capped at 16.
    pub fn field_integer(integer: ClosedIntegerType) -> Self {
        Self::integer_geometry(layout_planning::field_integer_geometry(integer.bits()))
    }

    fn integer_geometry(geometry: Option<layout_plans::StorageGeometry>) -> Self {
        let geometry = geometry.expect("closed integer has a supported width");
        // IntegerType admits at most 128 bits, so both native coordinates fit.
        Self::integer(
            u32::try_from(geometry.byte_size).expect("admitted integer size fits a native shape"),
            u16::try_from(geometry.byte_alignment)
                .expect("admitted integer alignment fits a native shape"),
        )
    }

    pub fn for_scalar(scalar_type: ScalarType) -> Option<Self> {
        Self::for_closed_scalar(scalar_type.try_into().ok()?)
    }

    pub fn boolean(width: semantic_vocabulary::BooleanWidth) -> Self {
        let bytes = width.bytes();
        Self::integer(u32::from(bytes), bytes.next_power_of_two().min(8))
    }

    pub fn for_closed_scalar(scalar_type: ClosedScalarType) -> Option<Self> {
        match scalar_type {
            ClosedScalarType::Callable(_) => Some(Self::integer(8, 8)),
            ClosedScalarType::UnsizedBoolean => None,
            ClosedScalarType::BooleanBits(width) => Some(Self::boolean(width)),
            ClosedScalarType::IeeeFloat(format) => Some(Self::float(format.byte_size())),
            ClosedScalarType::Integer(integer) => Self::for_closed_integer(integer),
        }
    }

    /// Physical parameter and result of an ordinary Omega call. A fixed integer
    /// fitting a register travels in the smallest supported whole-word carrier;
    /// a multiword fixed integer (`65..=4096` bits) travels as `ceil(N / 64)`
    /// 64-bit limbs (8-byte aligned). Unsized `bool` uses a private internal
    /// truth register without exposing a storage or foreign ABI layout. Memory
    /// layouts and foreign calling policies select their own shapes.
    pub fn for_internal_scalar(scalar: impl Into<ScalarType>) -> Option<Self> {
        let closed = ClosedScalarType::try_from(scalar.into()).ok()?;
        if closed == ClosedScalarType::UnsizedBoolean {
            return Some(Self::integer(1, 1));
        }
        if let ClosedScalarType::Integer(integer) = closed
            && integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed
        {
            if integer.bits() <= 64 {
                let bytes = integer.bits().next_power_of_two().max(8) / 8;
                return Some(Self::integer(u32::from(bytes), bytes));
            }
            let limbs = integer.bits().div_ceil(64);
            return Some(Self::integer(u32::from(limbs) * 8, 8));
        }
        Self::for_closed_scalar(closed)
    }

    pub const fn borrowed_scalar_reference() -> Self {
        Self {
            class: ValueClass::BorrowedScalarReference,
            byte_size: 16,
            alignment: 8,
        }
    }

    pub const fn integer(byte_size: u32, alignment: u16) -> Self {
        Self {
            class: ValueClass::Integer,
            byte_size,
            alignment,
        }
    }

    pub const fn integer_aggregate(byte_size: u32, alignment: u16) -> Self {
        Self {
            class: ValueClass::IntegerAggregate,
            byte_size,
            alignment,
        }
    }

    pub const fn float(byte_size: u16) -> Self {
        Self {
            class: ValueClass::Float,
            byte_size: byte_size as u32,
            alignment: byte_size,
        }
    }

    pub const fn vector128(alignment: u16) -> Self {
        Self {
            class: ValueClass::Vector128,
            byte_size: 16,
            alignment,
        }
    }

    pub const fn borrowed_reference(byte_size: u32, alignment: u16) -> Self {
        Self {
            class: ValueClass::BorrowedReference,
            byte_size,
            alignment,
        }
    }

    pub const fn homogeneous_float_aggregate(member_size: u16, members: u8) -> Self {
        Self {
            class: ValueClass::HomogeneousFloatAggregate { members },
            byte_size: member_size as u32 * members as u32,
            alignment: member_size,
        }
    }

    pub const fn system_v_aggregate(
        byte_size: u32,
        alignment: u16,
        first: SystemVEightbyteClass,
        second: SystemVEightbyteClass,
    ) -> Self {
        Self {
            class: ValueClass::SystemVAggregate { first, second },
            byte_size,
            alignment,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct CallSignature {
    pub parameters: Vec<ValueShape>,
    pub result: Option<ValueShape>,
}

impl CallSignature {
    pub fn of_placements(parameters: &[ValuePlacement], result: Option<&ValuePlacement>) -> Self {
        Self {
            parameters: parameters.iter().map(|placement| placement.shape).collect(),
            result: result.map(|placement| placement.shape),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueLocation {
    Register {
        register: MachineRegister,
        value_byte_offset: u32,
        byte_size: u32,
    },
    Stack {
        stack_byte_offset: u32,
        value_byte_offset: u32,
        byte_size: u32,
        alignment: u16,
    },
    Indirect {
        pointer: IndirectPointerLocation,
        copy_stack_byte_offset: Option<u32>,
        byte_size: u32,
        alignment: u16,
    },
}

impl ValueLocation {
    pub const fn register(
        register: MachineRegister,
        value_byte_offset: u32,
        byte_size: u32,
    ) -> Self {
        Self::Register {
            register,
            value_byte_offset,
            byte_size,
        }
    }

    pub const fn stack(
        stack_byte_offset: u32,
        value_byte_offset: u32,
        byte_size: u32,
        alignment: u16,
    ) -> Self {
        Self::Stack {
            stack_byte_offset,
            value_byte_offset,
            byte_size,
            alignment,
        }
    }

    pub const fn indirect(
        pointer: IndirectPointerLocation,
        copy_stack_byte_offset: Option<u32>,
        byte_size: u32,
        alignment: u16,
    ) -> Self {
        Self::Indirect {
            pointer,
            copy_stack_byte_offset,
            byte_size,
            alignment,
        }
    }

    pub fn direct_register(&self) -> Option<MachineRegister> {
        match self {
            Self::Register { register, .. }
            | Self::Indirect {
                pointer: IndirectPointerLocation::Register(register),
                ..
            } => Some(*register),
            Self::Stack { .. }
            | Self::Indirect {
                pointer: IndirectPointerLocation::Stack { .. },
                ..
            } => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IndirectPointerLocation {
    Register(MachineRegister),
    Stack {
        stack_byte_offset: u32,
        alignment: u16,
    },
}

pub fn byte_size_at_offset_zero(locations: &[ValueLocation]) -> Option<u32> {
    match locations {
        [
            ValueLocation::Register {
                value_byte_offset: 0,
                byte_size,
                ..
            },
        ]
        | [
            ValueLocation::Stack {
                value_byte_offset: 0,
                byte_size,
                ..
            },
        ] => Some(*byte_size),
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValuePlacement {
    pub shape: ValueShape,
    pub locations: Vec<ValueLocation>,
}

impl ValuePlacement {
    pub fn is_complete_scalar_result(&self) -> bool {
        match self.locations.as_slice() {
            [
                ValueLocation::Register {
                    value_byte_offset: 0,
                    byte_size,
                    ..
                },
            ] => *byte_size == self.shape.byte_size,
            [
                ValueLocation::Indirect {
                    pointer: IndirectPointerLocation::Register(_),
                    copy_stack_byte_offset: None,
                    byte_size,
                    alignment,
                },
            ] => *byte_size == self.shape.byte_size && *alignment == self.shape.alignment,
            _ => false,
        }
    }

    pub fn has_same_parameter_transport(&self, boundary: &Self) -> bool {
        if self == boundary {
            return true;
        }
        if self.shape.class != ValueClass::BorrowedReference
            || boundary.shape != ValueShape::integer(8, 8)
        {
            return false;
        }
        match (self.locations.as_slice(), boundary.locations.as_slice()) {
            (
                [
                    ValueLocation::Indirect {
                        pointer: IndirectPointerLocation::Register(internal),
                        copy_stack_byte_offset: None,
                        ..
                    },
                ],
                [
                    ValueLocation::Register {
                        register: external,
                        value_byte_offset: 0,
                        byte_size: 8,
                    },
                ],
            ) => internal == external,
            (
                [
                    ValueLocation::Indirect {
                        pointer:
                            IndirectPointerLocation::Stack {
                                stack_byte_offset: internal,
                                alignment: internal_alignment,
                            },
                        copy_stack_byte_offset: None,
                        ..
                    },
                ],
                [
                    ValueLocation::Stack {
                        stack_byte_offset: external,
                        value_byte_offset: 0,
                        byte_size: 8,
                        alignment: external_alignment,
                    },
                ],
            ) => internal == external && internal_alignment == external_alignment,
            _ => false,
        }
    }

    pub fn single_word_byte_size(&self) -> Option<u32> {
        byte_size_at_offset_zero(&self.locations)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CallingPolicy {
    MicrosoftX64,
    SystemVAMD64,
    Aapcs64,
    LinuxSyscallX86_64,
    LinuxSyscallAarch64,
    /// Apple's arm64 variant of AAPCS64 permits a 16-byte-aligned argument
    /// to start in an odd x register. Stack scalars sit at their natural
    /// alignment with no eight-byte minimum slot, so
    /// `f(x0..x7, b: u32, c: u32)` reads `c` at sp+4.
    DarwinAapcs64,
    Wasm32Core,
    Wasm64Core,
    WasmCanonicalAbi,
    Alpha,
    RiscvLp64d,
    LinuxSyscallRiscv64,
}

impl CallingPolicy {
    /// True for every AAPCS64 calling policy, generic or Apple's.
    pub const fn is_aapcs64(self) -> bool {
        matches!(self, Self::Aapcs64 | Self::DarwinAapcs64)
    }

    pub const fn is_wasm(self) -> bool {
        matches!(
            self,
            Self::Wasm32Core | Self::Wasm64Core | Self::WasmCanonicalAbi
        )
    }

    pub const fn callback_field_scratch(self) -> MachineRegister {
        match self.architecture() {
            Architecture::Alpha => MachineRegister::Alpha(3),
            Architecture::Riscv64 => MachineRegister::RiscvX(5),
            Architecture::X86_64 => MachineRegister::X86R11,
            Architecture::Aarch64 => MachineRegister::Aarch64X(16),
            Architecture::Wasm32 | Architecture::Wasm64 => {
                panic!("WebAssembly targets do not use hardware callback scratch registers")
            }
        }
    }

    pub const fn callback_fragment_scratch(self) -> &'static [MachineRegister] {
        match self.architecture() {
            Architecture::Riscv64 => &[
                MachineRegister::RiscvX(5),
                MachineRegister::RiscvX(6),
                MachineRegister::RiscvX(7),
            ],
            Architecture::Alpha => &[
                MachineRegister::Alpha(3),
                MachineRegister::Alpha(4),
                MachineRegister::Alpha(5),
            ],
            Architecture::X86_64 => &[
                MachineRegister::X86R11,
                MachineRegister::X86R10,
                MachineRegister::X86Rax,
            ],
            Architecture::Aarch64 => &[
                MachineRegister::Aarch64X(16),
                MachineRegister::Aarch64X(15),
                MachineRegister::Aarch64X(17),
            ],
            Architecture::Wasm32 | Architecture::Wasm64 => &[],
        }
    }

    pub const fn architecture(self) -> Architecture {
        match self {
            Self::MicrosoftX64 | Self::SystemVAMD64 | Self::LinuxSyscallX86_64 => {
                Architecture::X86_64
            }
            Self::Aapcs64 | Self::DarwinAapcs64 | Self::LinuxSyscallAarch64 => {
                Architecture::Aarch64
            }
            Self::Wasm32Core | Self::WasmCanonicalAbi => Architecture::Wasm32,
            Self::Wasm64Core => Architecture::Wasm64,
            Self::RiscvLp64d | Self::LinuxSyscallRiscv64 => Architecture::Riscv64,
            Self::Alpha => Architecture::Alpha,
        }
    }

    pub const fn matches_program_entry_convention(
        self,
        convention: target::ProgramEntryCallingConvention,
    ) -> bool {
        match convention {
            target::ProgramEntryCallingConvention::RiscvLp64d => matches!(self, Self::RiscvLp64d),
            target::ProgramEntryCallingConvention::Alpha => matches!(self, Self::Alpha),
            target::ProgramEntryCallingConvention::MicrosoftX64 => {
                matches!(self, Self::MicrosoftX64)
            }
            target::ProgramEntryCallingConvention::Aapcs64 => self.is_aapcs64(),
            target::ProgramEntryCallingConvention::SystemVAMD64 => {
                matches!(self, Self::SystemVAMD64)
            }
            target::ProgramEntryCallingConvention::WasmCore => {
                matches!(self, Self::Wasm32Core | Self::Wasm64Core)
            }
            target::ProgramEntryCallingConvention::WasmCanonicalAbi => {
                matches!(self, Self::WasmCanonicalAbi)
            }
        }
    }

    /// Only the verified direct-only roster can opt a machine into private
    /// transport. Stack commitment, unwind format and red zone remain OS facts.
    pub fn for_machine(target: target::NativeTarget, direct_only: bool) -> Self {
        if direct_only && target == target::NativeTarget::windows_x64() {
            Self::SystemVAMD64
        } else {
            Self::native_for_target(target)
        }
    }

    pub const fn native_for_target(target: target::NativeTarget) -> Self {
        use language_core::native_call::NativeCallingConvention as Native;
        match Native::for_target(target.architecture, target.object_format) {
            Native::RiscvLp64d => Self::RiscvLp64d,
            Native::Alpha => Self::Alpha,
            Native::MicrosoftX64 => Self::MicrosoftX64,
            Native::SystemVAMD64 => Self::SystemVAMD64,
            Native::Aapcs64 => Self::Aapcs64,
            Native::DarwinAapcs64 => Self::DarwinAapcs64,
            Native::WasmCore => match target.architecture {
                Architecture::Wasm64 => Self::Wasm64Core,
                Architecture::Aarch64
                | Architecture::X86_64
                | Architecture::Wasm32
                | Architecture::Alpha
                | Architecture::Riscv64 => Self::Wasm32Core,
            },
            Native::WasmCanonicalAbi => Self::WasmCanonicalAbi,
        }
    }

    pub const fn native_syscall_for_target(target: target::NativeTarget) -> Option<Self> {
        match (target.architecture, target.object_format) {
            (Architecture::X86_64, target::ObjectFormat::Elf) => Some(Self::LinuxSyscallX86_64),
            (Architecture::Aarch64, target::ObjectFormat::Elf) => Some(Self::LinuxSyscallAarch64),
            (Architecture::Riscv64, target::ObjectFormat::Elf) => Some(Self::LinuxSyscallRiscv64),
            _ => None,
        }
    }

    pub fn ordinary_clobbers(self) -> RegisterSet {
        const MICROSOFT_X64: &[MachineRegister] = &[
            MachineRegister::X86Rax,
            MachineRegister::X86Rcx,
            MachineRegister::X86Rdx,
            MachineRegister::X86R8,
            MachineRegister::X86R9,
            MachineRegister::X86R10,
            MachineRegister::X86R11,
            MachineRegister::X86Xmm(0),
            MachineRegister::X86Xmm(1),
            MachineRegister::X86Xmm(2),
            MachineRegister::X86Xmm(3),
            MachineRegister::X86Xmm(4),
            MachineRegister::X86Xmm(5),
        ];
        const SYSTEM_V_AMD64: &[MachineRegister] = &[
            MachineRegister::X86Rax,
            MachineRegister::X86Rcx,
            MachineRegister::X86Rdx,
            MachineRegister::X86Rsi,
            MachineRegister::X86Rdi,
            MachineRegister::X86R8,
            MachineRegister::X86R9,
            MachineRegister::X86R10,
            MachineRegister::X86R11,
            MachineRegister::X86Xmm(0),
            MachineRegister::X86Xmm(1),
            MachineRegister::X86Xmm(2),
            MachineRegister::X86Xmm(3),
            MachineRegister::X86Xmm(4),
            MachineRegister::X86Xmm(5),
            MachineRegister::X86Xmm(6),
            MachineRegister::X86Xmm(7),
            MachineRegister::X86Xmm(8),
            MachineRegister::X86Xmm(9),
            MachineRegister::X86Xmm(10),
            MachineRegister::X86Xmm(11),
            MachineRegister::X86Xmm(12),
            MachineRegister::X86Xmm(13),
            MachineRegister::X86Xmm(14),
            MachineRegister::X86Xmm(15),
        ];
        const AAPCS64: &[MachineRegister] = &[
            MachineRegister::Aarch64X(0),
            MachineRegister::Aarch64X(1),
            MachineRegister::Aarch64X(2),
            MachineRegister::Aarch64X(3),
            MachineRegister::Aarch64X(4),
            MachineRegister::Aarch64X(5),
            MachineRegister::Aarch64X(6),
            MachineRegister::Aarch64X(7),
            MachineRegister::Aarch64X(8),
            MachineRegister::Aarch64X(9),
            MachineRegister::Aarch64X(10),
            MachineRegister::Aarch64X(11),
            MachineRegister::Aarch64X(12),
            MachineRegister::Aarch64X(13),
            MachineRegister::Aarch64X(14),
            MachineRegister::Aarch64X(15),
            MachineRegister::Aarch64X(16),
            MachineRegister::Aarch64X(17),
            MachineRegister::Aarch64V(0),
            MachineRegister::Aarch64V(1),
            MachineRegister::Aarch64V(2),
            MachineRegister::Aarch64V(3),
            MachineRegister::Aarch64V(4),
            MachineRegister::Aarch64V(5),
            MachineRegister::Aarch64V(6),
            MachineRegister::Aarch64V(7),
            MachineRegister::Aarch64V(16),
            MachineRegister::Aarch64V(17),
            MachineRegister::Aarch64V(18),
            MachineRegister::Aarch64V(19),
            MachineRegister::Aarch64V(20),
            MachineRegister::Aarch64V(21),
            MachineRegister::Aarch64V(22),
            MachineRegister::Aarch64V(23),
            MachineRegister::Aarch64V(24),
            MachineRegister::Aarch64V(25),
            MachineRegister::Aarch64V(26),
            MachineRegister::Aarch64V(27),
            MachineRegister::Aarch64V(28),
            MachineRegister::Aarch64V(29),
            MachineRegister::Aarch64V(30),
            MachineRegister::Aarch64V(31),
        ];
        const LINUX_SYSCALL_X86_64: &[MachineRegister] = &[
            MachineRegister::X86Rax,
            MachineRegister::X86Rcx,
            MachineRegister::X86R11,
        ];
        const LINUX_SYSCALL_AARCH64: &[MachineRegister] = &[
            MachineRegister::Aarch64X(0),
            MachineRegister::Aarch64X(1),
            MachineRegister::Aarch64X(2),
            MachineRegister::Aarch64X(3),
            MachineRegister::Aarch64X(4),
            MachineRegister::Aarch64X(5),
            MachineRegister::Aarch64X(8),
        ];
        const RISCV_LP64D: [MachineRegister; 36] = {
            let mut registers = [MachineRegister::RiscvX(0); 36];
            let mut cursor = 0usize;
            let mut register_number = 0u8;
            while register_number < 32 {
                if crate::riscv_caller_saved(register_number) {
                    registers[cursor] = MachineRegister::RiscvX(register_number);
                    cursor += 1;
                }
                register_number += 1;
            }
            let mut float_register = 0u8;
            while float_register < 32 {
                if crate::riscv_float_caller_saved(float_register) {
                    registers[cursor] = MachineRegister::RiscvF(float_register);
                    cursor += 1;
                }
                float_register += 1;
            }
            assert!(cursor == 36);
            registers
        };
        const LINUX_SYSCALL_RISCV64: &[MachineRegister] = &[
            MachineRegister::RiscvX(10),
            MachineRegister::RiscvX(11),
            MachineRegister::RiscvX(12),
            MachineRegister::RiscvX(13),
            MachineRegister::RiscvX(14),
            MachineRegister::RiscvX(15),
            MachineRegister::RiscvX(17),
        ];
        const ALPHA: [MachineRegister; 246] = {
            let mut registers = [MachineRegister::Alpha(0); 246];
            let mut cursor = 0usize;
            let mut register_number = 0u16;
            while register_number <= u8::MAX as u16 {
                let register = register_number as u8;
                if crate::alpha_caller_saved(register) {
                    registers[cursor] = MachineRegister::Alpha(register);
                    cursor += 1;
                }
                register_number += 1;
            }
            assert!(cursor == 246);
            registers
        };
        match self {
            Self::RiscvLp64d => RegisterSet(RISCV_LP64D.to_vec()),
            Self::LinuxSyscallRiscv64 => RegisterSet(LINUX_SYSCALL_RISCV64.to_vec()),
            Self::Alpha => RegisterSet(ALPHA.to_vec()),
            Self::MicrosoftX64 => RegisterSet(MICROSOFT_X64.to_vec()),
            Self::SystemVAMD64 => RegisterSet(SYSTEM_V_AMD64.to_vec()),
            Self::Aapcs64 | Self::DarwinAapcs64 => RegisterSet(AAPCS64.to_vec()),
            Self::LinuxSyscallX86_64 => RegisterSet(LINUX_SYSCALL_X86_64.to_vec()),
            Self::LinuxSyscallAarch64 => RegisterSet(LINUX_SYSCALL_AARCH64.to_vec()),
            Self::Wasm32Core | Self::Wasm64Core | Self::WasmCanonicalAbi => RegisterSet::default(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EntryControl {
    CallReturn,
    SupervisorCall {
        number_register: MachineRegister,
        immediate: u16,
    },
    InterruptReturn,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallPlan {
    pub policy: CallingPolicy,
    pub parameters: Vec<ValuePlacement>, // 1:1 with `CallSignature::parameters`; ZSTs have empty `locations`.
    pub result: Option<ValuePlacement>,
    pub callback_materializations: Vec<CallbackMaterialization>, // Sorted by `binder` after canonicalization.
    pub ordinary_clobbers: RegisterSet,
    pub stack_alignment: u16, // Nonzero power of two (typically 16).
    pub shadow_bytes: u16, // Caller-reserved home space above outgoing stack args (32 on Microsoft x64, 0 elsewhere).
    pub entry_control: EntryControl,
}

impl CallPlan {
    /// A private plan is distinguishable only when it actually uses a
    /// placement outside the target ABI. Borrowed pointers have no copy.
    pub fn uses_direct_only_inputs(&self) -> bool {
        self.uses_extended_aarch64_inputs()
            || (self.policy == CallingPolicy::SystemVAMD64
                && self.parameters.iter().any(|parameter| {
                    parameter.locations.iter().any(|location| {
                        matches!(
                            location.direct_register(),
                            Some(
                                MachineRegister::X86R10
                                    | MachineRegister::X86R11
                                    | MachineRegister::X86Rax
                            )
                        ) || matches!(
                            location,
                            ValueLocation::Indirect {
                                copy_stack_byte_offset: Some(_),
                                ..
                            }
                        )
                    })
                }))
    }

    pub fn uses_extended_aarch64_inputs(&self) -> bool {
        self.policy.is_aapcs64()
            && self
                .parameters
                .iter()
                .flat_map(|parameter| &parameter.locations)
                .any(|location| {
                    matches!(
                        location.direct_register(),
                        Some(MachineRegister::Aarch64X(9..=15))
                    )
                })
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum MachineState {
    GeneralRegisters = 0,
    VectorRegisters = 1,
    Flags = 2,
    InstructionPointer = 3,
    StackPointer = 4,
    SegmentState = 5,
    ControlState = 6,
    DebugState = 7,
    ExtendedState = 8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct MachineStateSet(pub(crate) u16);

impl MachineStateSet {
    pub const fn empty() -> Self {
        Self(0)
    }

    pub fn new(states: impl IntoIterator<Item = MachineState>) -> Self {
        let mut bits = 0;
        for state in states {
            bits |= 1 << state as u8;
        }
        Self(bits)
    }

    pub const fn bits(self) -> u16 {
        self.0
    }

    pub const fn contains_all(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    pub const fn intersection(self, other: Self) -> Self {
        Self(self.0 & other.0)
    }

    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum MachineRegime {
    X86Long64,
    Aarch64A64 { exception_level: u8 },
    Wasm32Linear,
    Wasm64Linear,
    Alpha,
    Riscv64,
}

impl MachineRegime {
    pub const fn architecture(self) -> Architecture {
        match self {
            Self::X86Long64 => Architecture::X86_64,
            Self::Aarch64A64 { .. } => Architecture::Aarch64,
            Self::Wasm32Linear => Architecture::Wasm32,
            Self::Wasm64Linear => Architecture::Wasm64,
            Self::Riscv64 => Architecture::Riscv64,
            Self::Alpha => Architecture::Alpha,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum EntryStack {
    Interrupted,
    Dedicated { class: u16 },
    ProviderSelected,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Preemption {
    NotApplicable,
    Masked,
    Nestable { maximum_depth: u16 },
    ProviderDefined,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StatePlan {
    pub initial_regime: MachineRegime,
    pub interrupted_state: MachineStateSet, // State live in the interrupted context; empty for ordinary calls.
    pub saved_state: MachineStateSet, // Must be a subset of `interrupted_state` and equal to `restored_state`.
    pub restored_state: MachineStateSet, // Must equal `saved_state`.
    pub permitted_transitive_use: MachineStateSet, // Ceiling on all machine state the entry and its callees may touch.
    pub stack: EntryStack,
    pub preemption: Preemption,
}

impl StatePlan {
    /// Whether compiler-synthesized vector instructions (such as 128-bit
    /// aggregate copies or packed vector promotion) may run in a body governed
    /// by this entry state contract without violating its permitted-use or
    /// interrupted-state preservation bounds.
    pub const fn permits_opportunistic_vector_registers(&self) -> bool {
        let vector = MachineStateSet(1 << MachineState::VectorRegisters as u8);
        self.permitted_transitive_use.contains_all(vector)
            && (!self.interrupted_state.contains_all(vector)
                || self.restored_state.contains_all(vector))
    }
}

// :StatePlanTagEncoding
// @Volatile: `encode_state_plan_identity` uses one-based variant tags (`1..=6`
// for `MachineRegime`, `1..=3` for `EntryStack`, `1..=4` for `Preemption`),
// pinned by `state_plan_identity_bytes_are_pinned_for_every_variant`, whereas
// `plan_identity.rs::Fnv1a::state_plan` uses zero-based tags for compact
// call-plan fingerprints. Keep both encodings distinct and stable.
pub fn encode_state_plan_identity(bytes: &mut Vec<u8>, state: &StatePlan) {
    match state.initial_regime {
        MachineRegime::X86Long64 => bytes.push(1),
        MachineRegime::Aarch64A64 { exception_level } => {
            bytes.push(2);
            bytes.push(exception_level);
        }
        MachineRegime::Wasm32Linear => bytes.push(3),
        MachineRegime::Wasm64Linear => bytes.push(4),
        MachineRegime::Alpha => bytes.push(5),
        MachineRegime::Riscv64 => bytes.push(6),
    }
    for set in [
        state.interrupted_state,
        state.saved_state,
        state.restored_state,
        state.permitted_transitive_use,
    ] {
        crate::codec_bytes::push_encoded(bytes, set.bits().to_le_bytes());
    }
    match state.stack {
        EntryStack::Interrupted => bytes.push(1),
        EntryStack::Dedicated { class } => {
            bytes.push(2);
            crate::codec_bytes::push_encoded(bytes, class.to_le_bytes());
        }
        EntryStack::ProviderSelected => bytes.push(3),
    }
    match state.preemption {
        Preemption::NotApplicable => bytes.push(1),
        Preemption::Masked => bytes.push(2),
        Preemption::Nestable { maximum_depth } => {
            bytes.push(3);
            crate::codec_bytes::push_encoded(bytes, maximum_depth.to_le_bytes());
        }
        Preemption::ProviderDefined => bytes.push(4),
    }
}

pub(crate) const fn system_v_eightbyte_class_code(class: SystemVEightbyteClass) -> u8 {
    match class {
        SystemVEightbyteClass::Integer => 0,
        SystemVEightbyteClass::Sse => 1,
    }
}

pub(crate) const fn register_code(register: MachineRegister) -> u16 {
    let (class, index) = register.wire_class_index();
    ((class as u16 - 1) << 8) | index as u16
}

pub const fn gpr_code(register: MachineRegister) -> Option<u8> {
    let code = register_code(register);
    match code {
        0..=15 => Some(code as u8),
        _ => None,
    }
}

/// Whether `register` belongs to a vector/SIMD register bank (`xmm*` on x86-64,
/// `v*`/`d*`/`q*` on AArch64).
pub const fn is_vector_register(register: MachineRegister) -> bool {
    match register {
        MachineRegister::X86Xmm(_) | MachineRegister::Aarch64V(_) | MachineRegister::RiscvF(_) => {
            true
        }
        MachineRegister::X86Rax
        | MachineRegister::X86Rcx
        | MachineRegister::X86Rdx
        | MachineRegister::X86Rbx
        | MachineRegister::X86Rsp
        | MachineRegister::X86Rbp
        | MachineRegister::X86Rsi
        | MachineRegister::X86Rdi
        | MachineRegister::X86R8
        | MachineRegister::X86R9
        | MachineRegister::X86R10
        | MachineRegister::X86R11
        | MachineRegister::X86R12
        | MachineRegister::X86R13
        | MachineRegister::X86R14
        | MachineRegister::X86R15
        | MachineRegister::Aarch64X(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::Alpha(_) => false,
    }
}

/// The architectural machine-state class governed by `register`.
pub const fn machine_state_for_register(register: MachineRegister) -> MachineState {
    if is_vector_register(register) {
        MachineState::VectorRegisters
    } else {
        MachineState::GeneralRegisters
    }
}

/// Volatile GPR scratch candidates for entry-bridge adapters on `architecture`.
/// Excludes platform-reserved registers (notably AArch64 `x18`, reserved on
/// both macOS ARM64 and Windows ARM64 for the platform/TEB pointer).
pub const fn entry_bridge_scratch_candidates(
    architecture: Architecture,
) -> Option<&'static [MachineRegister]> {
    match architecture {
        Architecture::Riscv64 => Some(&[
            MachineRegister::RiscvX(5),
            MachineRegister::RiscvX(6),
            MachineRegister::RiscvX(7),
            MachineRegister::RiscvX(28),
            MachineRegister::RiscvX(29),
            MachineRegister::RiscvX(30),
            MachineRegister::RiscvX(31),
        ]),
        Architecture::Aarch64 => Some(&[
            MachineRegister::Aarch64X(16),
            MachineRegister::Aarch64X(17),
            MachineRegister::Aarch64X(9),
            MachineRegister::Aarch64X(10),
            MachineRegister::Aarch64X(11),
            MachineRegister::Aarch64X(12),
            MachineRegister::Aarch64X(13),
            MachineRegister::Aarch64X(14),
            MachineRegister::Aarch64X(15),
        ]),
        Architecture::X86_64 => Some(&[
            MachineRegister::X86R11,
            MachineRegister::X86R10,
            MachineRegister::X86Rax,
            MachineRegister::X86Rcx,
            MachineRegister::X86Rdx,
            MachineRegister::X86R8,
            MachineRegister::X86R9,
        ]),
        Architecture::Wasm32 | Architecture::Wasm64 | Architecture::Alpha => None,
    }
}

/// Whether adapter memory operations require a distinct secondary scratch
/// register for address materialization (large SP-relative offsets on AArch64).
pub const fn requires_distinct_address_scratch(architecture: Architecture) -> bool {
    match architecture {
        Architecture::Aarch64 | Architecture::Riscv64 => true,
        Architecture::X86_64
        | Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha => false,
    }
}

/// Hardware link register carrying the caller's return address on call entry,
/// if the architecture uses a link register rather than pushing to the stack.
pub const fn link_register(architecture: Architecture) -> Option<MachineRegister> {
    match architecture {
        Architecture::Aarch64 => Some(MachineRegister::Aarch64X(30)),
        Architecture::Riscv64 => Some(MachineRegister::RiscvX(1)),
        Architecture::X86_64
        | Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha => None,
    }
}

/// Register in which an ABI callee must return the caller's hidden indirect
/// result buffer pointer (`sret`). Both System V AMD64 (§3.2.3) and Microsoft
/// x64 return the pointer in `rax`; AAPCS64 passes it in `x8` without returning
/// it in `x0`.
pub const fn indirect_result_return_register(
    architecture: Architecture,
) -> Option<MachineRegister> {
    match architecture {
        Architecture::X86_64 => Some(MachineRegister::X86Rax),
        Architecture::Aarch64
        | Architecture::Riscv64
        | Architecture::Wasm32
        | Architecture::Wasm64
        | Architecture::Alpha => None,
    }
}

/// Canonical physical register view name for adapter planning and encoding.
/// `size` selects `qN` (16-byte) vs `dN` (scalar/64-bit) on AArch64 vector
/// registers. Returns `None` for out-of-range architectural indices.
pub const fn adapter_register_view_name(
    register: MachineRegister,
    size: u8,
) -> Option<&'static str> {
    const INTEGER_X: [&str; 32] = [
        "x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7", "x8", "x9", "x10", "x11", "x12", "x13",
        "x14", "x15", "x16", "x17", "x18", "x19", "x20", "x21", "x22", "x23", "x24", "x25", "x26",
        "x27", "x28", "x29", "x30", "x31",
    ];
    const AARCH64_D: [&str; 32] = [
        "d0", "d1", "d2", "d3", "d4", "d5", "d6", "d7", "d8", "d9", "d10", "d11", "d12", "d13",
        "d14", "d15", "d16", "d17", "d18", "d19", "d20", "d21", "d22", "d23", "d24", "d25", "d26",
        "d27", "d28", "d29", "d30", "d31",
    ];
    const AARCH64_Q: [&str; 32] = [
        "q0", "q1", "q2", "q3", "q4", "q5", "q6", "q7", "q8", "q9", "q10", "q11", "q12", "q13",
        "q14", "q15", "q16", "q17", "q18", "q19", "q20", "q21", "q22", "q23", "q24", "q25", "q26",
        "q27", "q28", "q29", "q30", "q31",
    ];
    const X86_XMM: [&str; 16] = [
        "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8", "xmm9", "xmm10",
        "xmm11", "xmm12", "xmm13", "xmm14", "xmm15",
    ];
    match register {
        MachineRegister::X86Rax => Some("rax"),
        MachineRegister::X86Rcx => Some("rcx"),
        MachineRegister::X86Rdx => Some("rdx"),
        MachineRegister::X86Rbx => Some("rbx"),
        MachineRegister::X86Rsp => Some("rsp"),
        MachineRegister::X86Rbp => Some("rbp"),
        MachineRegister::X86Rsi => Some("rsi"),
        MachineRegister::X86Rdi => Some("rdi"),
        MachineRegister::X86R8 => Some("r8"),
        MachineRegister::X86R9 => Some("r9"),
        MachineRegister::X86R10 => Some("r10"),
        MachineRegister::X86R11 => Some("r11"),
        MachineRegister::X86R12 => Some("r12"),
        MachineRegister::X86R13 => Some("r13"),
        MachineRegister::X86R14 => Some("r14"),
        MachineRegister::X86R15 => Some("r15"),
        MachineRegister::X86Xmm(number) if (number as usize) < X86_XMM.len() => {
            Some(X86_XMM[number as usize])
        }
        MachineRegister::X86Xmm(_) => None,
        MachineRegister::Aarch64X(number @ 0..=30) | MachineRegister::RiscvX(number @ 0..=31) => {
            Some(INTEGER_X[number as usize])
        }
        MachineRegister::RiscvF(number @ 0..=31) => {
            const RISCV_F: [&str; 32] = [
                "f0", "f1", "f2", "f3", "f4", "f5", "f6", "f7", "f8", "f9", "f10", "f11", "f12",
                "f13", "f14", "f15", "f16", "f17", "f18", "f19", "f20", "f21", "f22", "f23", "f24",
                "f25", "f26", "f27", "f28", "f29", "f30", "f31",
            ];
            Some(RISCV_F[number as usize])
        }
        MachineRegister::Aarch64X(_) | MachineRegister::RiscvX(_) | MachineRegister::RiscvF(_) => {
            None
        }
        MachineRegister::Aarch64V(number) if (number as usize) < AARCH64_D.len() => {
            if size == 16 {
                Some(AARCH64_Q[number as usize])
            } else {
                Some(AARCH64_D[number as usize])
            }
        }
        MachineRegister::Aarch64V(_) | MachineRegister::Alpha(_) => None,
    }
}

#[macro_export]
macro_rules! register_or_stack_pair_pattern {
    ($($fields:tt)*) => {
        $crate::ValueLocation::Register { $($fields)* }
            | $crate::ValueLocation::Stack { $($fields)* }
    };
}

#[cfg(test)]
mod integer_shape_tests {
    use super::ValueShape;
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, IeeeFloatFormat, IntegerSign, IntegerType, MachineId,
        ScalarType, ValueId, WidthParameter,
    };

    fn unsigned(bits: u16) -> ClosedIntegerType {
        ClosedIntegerType::new(IntegerSign::Unsigned, bits).expect("test width is valid")
    }

    #[test]
    fn standalone_and_field_integers_differ_only_in_the_alignment_cap() {
        for (bits, size, standalone, field) in
            [(8, 1, 1, 1), (24, 3, 4, 4), (64, 8, 8, 8), (128, 16, 8, 16)]
        {
            let integer = unsigned(bits);
            assert_eq!(
                ValueShape::standalone_integer(integer),
                ValueShape::integer(size, standalone),
                "standalone u{bits}"
            );
            assert_eq!(
                ValueShape::field_integer(integer),
                ValueShape::integer(size, field),
                "field u{bits}"
            );
        }
    }

    #[test]
    fn internal_calls_place_each_single_word_integer_in_a_whole_carrier() {
        for sign in [IntegerSign::Unsigned, IntegerSign::Signed] {
            for bits in 1..=64 {
                let scalar = ScalarType::Integer(IntegerType::new(sign, bits).unwrap());
                let bytes = match bits {
                    1..=8 => 1,
                    9..=16 => 2,
                    17..=32 => 4,
                    _ => 8,
                };
                assert_eq!(
                    ValueShape::for_internal_scalar(scalar),
                    Some(ValueShape::integer(bytes, bytes as u16))
                );
            }
            for (bits, limbs) in [(65, 2), (128, 2), (129, 3), (257, 5), (4096, 64)] {
                assert_eq!(
                    ValueShape::for_internal_scalar(ScalarType::Integer(
                        IntegerType::new(sign, bits).unwrap()
                    )),
                    Some(ValueShape::integer(limbs * 8, 8))
                );
            }
        }
    }

    #[test]
    fn raw_shape_queries_require_closure_and_preserve_the_native_abi_floor() {
        let parameter = WidthParameter {
            owner: MachineId::new(1).unwrap(),
            value: ValueId::new(2).unwrap(),
        };
        for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
            let symbolic = IntegerType::parameterized(sign, parameter);
            assert_eq!(ValueShape::for_integer(symbolic), None);
            assert_eq!(ValueShape::for_scalar(ScalarType::Integer(symbolic)), None);
            for bits in [1, 8, 13, 16, 24, 32, 64, 128] {
                let raw = IntegerType::new(sign, bits).unwrap();
                let closed = ClosedIntegerType::try_from(raw).unwrap();
                let expected = matches!(bits, 8 | 16 | 32 | 64)
                    .then(|| ValueShape::integer(u32::from(bits / 8), bits / 8));
                assert_eq!(ValueShape::for_integer(raw), expected);
                assert_eq!(ValueShape::for_closed_integer(closed), expected);
            }
        }
        for bits in [24, 32, 64, 128] {
            let address = ClosedIntegerType::address(bits).unwrap();
            assert_eq!(
                ValueShape::for_closed_integer(address),
                match bits {
                    32 => Some(ValueShape::integer(4, 4)),
                    64 => Some(ValueShape::integer(8, 8)),
                    _ => None,
                }
            );
        }
        for (scalar, expected) in [
            (
                ClosedScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                ValueShape::integer(1, 1),
            ),
            (
                ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
                ValueShape::float(4),
            ),
            (
                ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
                ValueShape::float(8),
            ),
        ] {
            assert_eq!(ValueShape::for_closed_scalar(scalar), Some(expected));
            assert_eq!(ValueShape::for_scalar(scalar.as_checking()), Some(expected));
        }
    }

    #[test]
    fn const_clobber_tables_are_strictly_sorted_and_match_predicates() {
        use super::{CallingPolicy, MachineRegister};

        let rv = CallingPolicy::RiscvLp64d.ordinary_clobbers();
        assert_eq!(rv.as_slice().len(), 36);
        assert!(rv.as_slice().windows(2).all(|pair| pair[0] < pair[1]));
        for register_number in 0..32u8 {
            assert_eq!(
                rv.contains(MachineRegister::RiscvX(register_number)),
                crate::riscv_caller_saved(register_number)
            );
            assert_eq!(
                rv.contains(MachineRegister::RiscvF(register_number)),
                crate::riscv_float_caller_saved(register_number)
            );
        }

        let rv_sys = CallingPolicy::LinuxSyscallRiscv64.ordinary_clobbers();
        assert_eq!(
            rv_sys.as_slice(),
            &[
                MachineRegister::RiscvX(10),
                MachineRegister::RiscvX(11),
                MachineRegister::RiscvX(12),
                MachineRegister::RiscvX(13),
                MachineRegister::RiscvX(14),
                MachineRegister::RiscvX(15),
                MachineRegister::RiscvX(17),
            ]
        );

        let alpha = CallingPolicy::Alpha.ordinary_clobbers();
        assert_eq!(alpha.as_slice().len(), 246);
        assert!(alpha.as_slice().windows(2).all(|pair| pair[0] < pair[1]));
        for register_number in 0..=u8::MAX {
            assert_eq!(
                alpha.contains(MachineRegister::Alpha(register_number)),
                crate::alpha_caller_saved(register_number)
            );
        }
    }
}
