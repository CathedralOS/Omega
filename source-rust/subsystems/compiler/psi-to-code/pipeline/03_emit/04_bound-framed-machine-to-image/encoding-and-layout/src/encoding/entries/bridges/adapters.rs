// We translate settled `AdapterInstructions` into x86-64 or AArch64 machine
// bytes and return the single call-site relocation offset.
#![deny(clippy::wildcard_enum_match_arm)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AdapterEncodingError;
use AdapterEncodingError as Error;
use calling_conventions::{MachineRegister, adapter_register_view_name, gpr_code};
use post_allocation_machine::adapters::{
    AdapterInstructions, AdapterOperation, Scalar32Operation, X86AdapterTemplate, X86Condition,
    X86DescriptorTable,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, SelectedInstructionKind as Kind,
};
use target::Architecture;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum NativeAdapterArch {
    X86_64,
    Aarch64,
}

impl NativeAdapterArch {
    pub(super) const fn from_architecture(architecture: Architecture) -> Result<Self, Error> {
        match architecture {
            Architecture::X86_64 => Ok(Self::X86_64),
            Architecture::Aarch64 => Ok(Self::Aarch64),
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => Err(AdapterEncodingError),
        }
    }

    fn validated_register_model(self) -> &'static ValidatedPhysicalRegisterModel {
        match self {
            Self::X86_64 => isa_x86_64::validated_x86_64_physical_register_model(),
            Self::Aarch64 => isa_aarch64::validated_aarch64_physical_register_model(),
        }
    }

    // x86-64 `call rel32` (`e8 disp32`) puts its 4-byte displacement at +1;
    // AArch64 `bl imm26` encodes its 26-bit word offset inside the word at +0.
    const fn call_relocation_offset_within_instruction(self) -> usize {
        match self {
            Self::X86_64 => 1,
            Self::Aarch64 => 0,
        }
    }
}

fn template_bytes(template: X86AdapterTemplate) -> &'static [u8] {
    match template {
        X86AdapterTemplate::AlignStack => &[0x48, 0x83, 0xe4, 0xf0],
        X86AdapterTemplate::MaskAndTestIst => &[0x83, 0xe0, 7, 0x85, 0xc0],
        X86AdapterTemplate::ShiftHighGateAddress => &[0x48, 0xc1, 0xe0, 32, 0x48, 0x89, 0xc1],
        X86AdapterTemplate::MergeMiddleGateAddress => &[0x48, 0xc1, 0xe0, 16, 0x48, 0x09, 0xc1],
        X86AdapterTemplate::MergeLowGateAddress => &[0x48, 0x09, 0xc8],
        X86AdapterTemplate::ReadTaskSelector => &[0x0f, 0x00, 0xc8, 0x0f, 0xb7, 0xc0],
        X86AdapterTemplate::TestSelectorAlignment => &[0xa9, 7, 0, 0, 0],
        X86AdapterTemplate::TestSelectorNonzero => &[0x85, 0xc0],
        X86AdapterTemplate::SelectorLimit => &[0x48, 0x89, 0xc1, 0x83, 0xc0, 15],
        X86AdapterTemplate::CompareDescriptorLimit => &[0x39, 0xd0],
        X86AdapterTemplate::AddDescriptorBase => &[0x48, 0x01, 0xca],
        X86AdapterTemplate::HighDescriptorBase => &[0x25, 0, 0, 0, 0xff, 0x48, 0x89, 0xc1],
        X86AdapterTemplate::MergeDescriptorBase => &[0x48, 0x09, 0xc1],
        X86AdapterTemplate::FinishDescriptorBase => {
            &[0x48, 0xc1, 0xe0, 32, 0x48, 0x09, 0xc8, 0x48, 0x89, 0xc2]
        }
        X86AdapterTemplate::LoadIstTop => &[0x48, 0x8b, 0x54, 0xca, 28],
        X86AdapterTemplate::LoadIstRoot => &[0x48, 0x8b, 0x52, 0xc8],
        X86AdapterTemplate::CompareActiveRoot => &[
            0x48,
            0x83,
            0xf8,
            runtime_abi::static_interrupts::root::ACTIVE as u8,
        ],
        X86AdapterTemplate::CompareProvider => &[0x48, 0x39, 0xc8],
    }
}
pub fn encode_instructions(instructions: &AdapterInstructions) -> Result<(Vec<u8>, usize), Error> {
    let architecture = NativeAdapterArch::from_architecture(instructions.architecture)?;
    let model = architecture.validated_register_model();
    let mut bytes = Vec::with_capacity(instructions.operations.len() * 8);
    let mut call_field = None;
    for operation in &instructions.operations {
        if matches!(operation, AdapterOperation::Call) {
            let field = bytes.len() + architecture.call_relocation_offset_within_instruction();
            if call_field.replace(field).is_some() {
                return Err(AdapterEncodingError);
            }
        }
        encode_native_operation(architecture, model, operation, &mut bytes)?;
    }
    Ok((bytes, call_field.ok_or(AdapterEncodingError)?))
}

fn x86_64_view_slot(register: MachineRegister) -> Option<usize> {
    match register {
        MachineRegister::X86Rax => Some(0),
        MachineRegister::X86Rcx => Some(1),
        MachineRegister::X86Rdx => Some(2),
        MachineRegister::X86Rbx => Some(3),
        MachineRegister::X86Rsp => Some(4),
        MachineRegister::X86Rbp => Some(5),
        MachineRegister::X86Rsi => Some(6),
        MachineRegister::X86Rdi => Some(7),
        MachineRegister::X86R8 => Some(8),
        MachineRegister::X86R9 => Some(9),
        MachineRegister::X86R10 => Some(10),
        MachineRegister::X86R11 => Some(11),
        MachineRegister::X86R12 => Some(12),
        MachineRegister::X86R13 => Some(13),
        MachineRegister::X86R14 => Some(14),
        MachineRegister::X86R15 => Some(15),
        MachineRegister::X86Xmm(number) if number < 16 => Some(16 + number as usize),
        MachineRegister::X86Xmm(_)
        | MachineRegister::Aarch64X(_)
        | MachineRegister::Aarch64V(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::RiscvF(_)
        | MachineRegister::Alpha(_) => None,
    }
}

fn aarch64_view_slot(register: MachineRegister, size: u8) -> Option<usize> {
    match register {
        MachineRegister::Aarch64X(number) if number < 31 => Some(number as usize),
        MachineRegister::Aarch64V(number) if number < 32 => {
            Some(if size == 16 { 63 } else { 31 } + number as usize)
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
        | MachineRegister::X86Xmm(_)
        | MachineRegister::Aarch64X(_)
        | MachineRegister::Aarch64V(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::RiscvF(_)
        | MachineRegister::Alpha(_) => None,
    }
}

fn static_x86_64_views() -> &'static [Option<RegisterViewId>; 32] {
    static VIEWS: std::sync::OnceLock<[Option<RegisterViewId>; 32]> = std::sync::OnceLock::new();
    VIEWS.get_or_init(|| {
        let model = isa_x86_64::validated_x86_64_physical_register_model().model();
        let registers = [
            MachineRegister::X86Rax,
            MachineRegister::X86Rcx,
            MachineRegister::X86Rdx,
            MachineRegister::X86Rbx,
            MachineRegister::X86Rsp,
            MachineRegister::X86Rbp,
            MachineRegister::X86Rsi,
            MachineRegister::X86Rdi,
            MachineRegister::X86R8,
            MachineRegister::X86R9,
            MachineRegister::X86R10,
            MachineRegister::X86R11,
            MachineRegister::X86R12,
            MachineRegister::X86R13,
            MachineRegister::X86R14,
            MachineRegister::X86R15,
        ];
        let mut table = [None; 32];
        for (slot, register) in registers.into_iter().enumerate() {
            table[slot] = adapter_register_view_name(register, 8)
                .and_then(|name| model.view_named(name))
                .map(|view| view.id);
        }
        for number in 0_u8..16 {
            table[16 + number as usize] =
                adapter_register_view_name(MachineRegister::X86Xmm(number), 16)
                    .and_then(|name| model.view_named(name))
                    .map(|view| view.id);
        }
        table
    })
}

fn static_aarch64_views() -> &'static [Option<RegisterViewId>; 95] {
    static VIEWS: std::sync::OnceLock<[Option<RegisterViewId>; 95]> = std::sync::OnceLock::new();
    VIEWS.get_or_init(|| {
        let model = isa_aarch64::validated_aarch64_physical_register_model().model();
        let mut table = [None; 95];
        for number in 0_u8..31 {
            table[number as usize] =
                adapter_register_view_name(MachineRegister::Aarch64X(number), 8)
                    .and_then(|name| model.view_named(name))
                    .map(|view| view.id);
        }
        for number in 0_u8..32 {
            table[31 + number as usize] =
                adapter_register_view_name(MachineRegister::Aarch64V(number), 8)
                    .and_then(|name| model.view_named(name))
                    .map(|view| view.id);
            table[63 + number as usize] =
                adapter_register_view_name(MachineRegister::Aarch64V(number), 16)
                    .and_then(|name| model.view_named(name))
                    .map(|view| view.id);
        }
        table
    })
}

// When `model` is one of the global singleton register models (checked by
// pointer identity), we resolve `RegisterViewId` through a precomputed flat
// table instead of scanning register names on every adapter operation.
fn view(
    model: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
    size: u8,
) -> Result<RegisterViewId, Error> {
    if register.architecture() != model.model().architecture {
        return Err(AdapterEncodingError);
    }
    if std::ptr::eq(
        model,
        isa_x86_64::validated_x86_64_physical_register_model(),
    ) {
        let slot = x86_64_view_slot(register).ok_or(AdapterEncodingError)?;
        return static_x86_64_views()[slot].ok_or(AdapterEncodingError);
    }
    if std::ptr::eq(
        model,
        isa_aarch64::validated_aarch64_physical_register_model(),
    ) {
        let slot = aarch64_view_slot(register, size).ok_or(AdapterEncodingError)?;
        return static_aarch64_views()[slot].ok_or(AdapterEncodingError);
    }
    let name = adapter_register_view_name(register, size).ok_or(AdapterEncodingError)?;
    model
        .model()
        .view_named(name)
        .map(|view| view.id)
        .ok_or(AdapterEncodingError)
}

fn sign_extend_form(bits: u16) -> Result<(Kind, MachineAlternativeKey), Error> {
    let (kind, family) = match bits {
        8 => (Kind::SignExtendI8, Family::SignExtendI8),
        16 => (Kind::SignExtendI16, Family::SignExtendI16),
        _ => return Err(AdapterEncodingError),
    };
    Ok((kind, MachineAlternativeKey { family, variant: 0 }))
}

pub(crate) fn encode_operation(
    architecture: Architecture,
    model: &ValidatedPhysicalRegisterModel,
    operation: &AdapterOperation,
    bytes: &mut Vec<u8>,
) -> Result<(), Error> {
    let arch = NativeAdapterArch::from_architecture(architecture)?;
    encode_native_operation(arch, model, operation, bytes)
}

fn encode_native_operation(
    architecture: NativeAdapterArch,
    model: &ValidatedPhysicalRegisterModel,
    operation: &AdapterOperation,
    bytes: &mut Vec<u8>,
) -> Result<(), Error> {
    match architecture {
        NativeAdapterArch::X86_64 => encode_x86_64_operation(model, operation, bytes),
        NativeAdapterArch::Aarch64 => encode_aarch64_operation(model, operation, bytes),
    }
}

fn encode_aarch64_operation(
    model: &ValidatedPhysicalRegisterModel,
    operation: &AdapterOperation,
    bytes: &mut Vec<u8>,
) -> Result<(), Error> {
    use AdapterOperation as Op;
    match *operation {
        Op::Frame {
            bytes: frame,
            interval,
            touches,
            enter,
        } => {
            let frame = isa_aarch64::encode_aapcs64_frame_protocol(
                model,
                u64::from(frame),
                isa_aarch64::Aarch64StackProbe {
                    interval_bytes: interval,
                    touches,
                },
                &[],
            )
            .map_err(|_| AdapterEncodingError)?;
            bytes.extend_from_slice(if enter {
                &frame.prologue
            } else {
                &frame.epilogue
            });
        }
        Op::FrameMemory {
            register,
            offset,
            size,
            load,
            scratch,
        } => bytes.extend_from_slice(
            &isa_aarch64::encode_aarch64_frame_memory(
                model,
                view(model, register, size)?,
                offset,
                size,
                load,
                view(model, scratch, 8)?,
            )
            .map_err(|_| AdapterEncodingError)?,
        ),
        Op::PointerMemory {
            register,
            base,
            offset,
            size,
            load,
        } => bytes.extend_from_slice(
            &isa_aarch64::encode_aarch64_pointer_memory(
                model,
                view(model, register, size)?,
                view(model, base, 8)?,
                offset,
                size,
                load,
            )
            .map_err(|_| AdapterEncodingError)?,
        ),
        Op::FrameAddress { register, offset } => bytes.extend_from_slice(
            &isa_aarch64::encode_aarch64_frame_address(model, view(model, register, 8)?, offset)
                .map_err(|_| AdapterEncodingError)?,
        ),
        Op::AlignedFrameAddress {
            register,
            offset,
            alignment,
            member,
        } => bytes.extend_from_slice(
            &isa_aarch64::encode_aarch64_aligned_frame_address(
                model,
                view(model, register, 8)?,
                offset,
                alignment,
                member,
            )
            .map_err(|_| AdapterEncodingError)?,
        ),
        Op::Constant { register, value } => bytes.extend_from_slice(
            &isa_aarch64::encode_aarch64_integer_constant(model, view(model, register, 8)?, value)
                .map_err(|_| AdapterEncodingError)?,
        ),
        Op::SignExtend { register, bits } => {
            let (kind, key) = sign_extend_form(bits)?;
            let register = view(model, register, 8)?;
            let encoded =
                isa_aarch64::encode_aarch64_selected_form(model, kind, key, &[register, register])
                    .map_err(|_| AdapterEncodingError)?;
            bytes.extend_from_slice(encoded.bytes());
        }
        Op::Call => bytes.extend_from_slice(&isa_aarch64::ORDINARY_DIRECT_CALL_BYTES),
        Op::Return => bytes.extend_from_slice(&isa_aarch64::ORDINARY_RETURN_BYTES),
        Op::SaveFloatingControl {
            offset,
            scratch,
            address_scratch,
        } => {
            let MachineRegister::Aarch64X(rd) = scratch else {
                return Err(AdapterEncodingError);
            };
            if rd >= 31 || scratch == address_scratch {
                return Err(AdapterEncodingError);
            }
            // `mrs x<rd>, fpcr`
            bytes.extend_from_slice(&(0xd53b_4400u32 | u32::from(rd)).to_le_bytes());
            encode_aarch64_operation(
                model,
                &Op::FrameMemory {
                    register: scratch,
                    offset,
                    size: 8,
                    load: false,
                    scratch: address_scratch,
                },
                bytes,
            )?;
        }
        Op::InstallCanonicalFloatingControl { scratch, .. } => {
            let MachineRegister::Aarch64X(rd) = scratch else {
                return Err(AdapterEncodingError);
            };
            if rd >= 31 {
                return Err(AdapterEncodingError);
            }
            // Writing `FPCR` is pipeline-serializing on AArch64 even when the
            // value is unchanged. `SaveFloatingControl` just placed the caller's
            // FPCR in `x<rd>`, so skip `msr fpcr, xzr` when already canonical 0.
            // `cbz x<rd>, +8`
            bytes.extend_from_slice(&(0xb400_0040u32 | u32::from(rd)).to_le_bytes());
            // `msr fpcr, xzr` (canonical FPCR = 0)
            bytes.extend_from_slice(&0xd51b_441fu32.to_le_bytes());
        }
        Op::RestoreFloatingControl {
            offset,
            scratch,
            address_scratch,
        } => {
            let MachineRegister::Aarch64X(rt) = scratch else {
                return Err(AdapterEncodingError);
            };
            if rt >= 31 || scratch == address_scratch {
                return Err(AdapterEncodingError);
            }
            encode_aarch64_operation(
                model,
                &Op::FrameMemory {
                    register: scratch,
                    offset,
                    size: 8,
                    load: true,
                    scratch: address_scratch,
                },
                bytes,
            )?;
            // Callee preserves canonical FPCR = 0, so skip serializing
            // `msr fpcr, x<rt>` when the caller's saved FPCR was already 0.
            // `cbz x<rt>, +8`
            bytes.extend_from_slice(&(0xb400_0040u32 | u32::from(rt)).to_le_bytes());
            // `msr fpcr, x<rt>`
            bytes.extend_from_slice(&(0xd51b_4400u32 | u32::from(rt)).to_le_bytes());
        }
        Op::InterruptReturn
        | Op::ClearDirection
        | Op::X86PushPop { .. }
        | Op::X86AdjustStack { .. }
        | Op::X86RequireEqual { .. }
        | Op::X86IncrementChecked { .. }
        | Op::X86DescriptorStore { .. }
        | Op::X86CompareEax { .. }
        | Op::X86Require(_)
        | Op::X86Stop
        | Op::X86Fixed(_)
        | Op::X86Scalar32(_) => return Err(AdapterEncodingError),
    }
    Ok(())
}

fn encode_x86_64_operation(
    model: &ValidatedPhysicalRegisterModel,
    operation: &AdapterOperation,
    bytes: &mut Vec<u8>,
) -> Result<(), Error> {
    use AdapterOperation as Op;
    match *operation {
        Op::Frame {
            bytes: frame,
            interval,
            touches,
            enter,
        } => {
            let frame = isa_x86_64::encode_system_v_amd64_frame_protocol(
                model,
                u64::from(frame),
                isa_x86_64::X86_64StackProbe {
                    interval_bytes: interval,
                    touches,
                },
                &[],
            )
            .map_err(|_| AdapterEncodingError)?;
            bytes.extend_from_slice(if enter {
                &frame.prologue
            } else {
                &frame.epilogue
            });
        }
        Op::FrameMemory {
            register,
            offset,
            size,
            load,
            scratch: _,
        } => bytes.extend_from_slice(
            &isa_x86_64::encode_x86_64_frame_memory(
                model,
                view(model, register, size)?,
                offset,
                size,
                load,
            )
            .map_err(|_| AdapterEncodingError)?,
        ),
        Op::PointerMemory {
            register,
            base,
            offset,
            size,
            load,
        } => bytes.extend_from_slice(
            &isa_x86_64::encode_x86_64_pointer_memory(
                model,
                view(model, register, size)?,
                view(model, base, 8)?,
                offset,
                size,
                load,
            )
            .map_err(|_| AdapterEncodingError)?,
        ),
        Op::FrameAddress { register, offset } => bytes.extend_from_slice(
            &isa_x86_64::encode_x86_64_frame_address(model, view(model, register, 8)?, offset)
                .map_err(|_| AdapterEncodingError)?,
        ),
        Op::AlignedFrameAddress {
            register,
            offset,
            alignment,
            member,
        } => bytes.extend_from_slice(
            &isa_x86_64::encode_x86_64_aligned_frame_address(
                model,
                view(model, register, 8)?,
                offset,
                alignment,
                member,
            )
            .map_err(|_| AdapterEncodingError)?,
        ),
        Op::Constant { register, value } => bytes.extend_from_slice(
            &isa_x86_64::encode_x86_64_integer_constant(model, view(model, register, 8)?, value)
                .map_err(|_| AdapterEncodingError)?,
        ),
        Op::SignExtend { register, bits } => {
            let (kind, key) = sign_extend_form(bits)?;
            let register = view(model, register, 8)?;
            let encoded =
                isa_x86_64::encode_x86_64_selected_form(model, kind, key, &[register, register])
                    .map_err(|_| AdapterEncodingError)?;
            bytes.extend_from_slice(encoded.bytes());
        }
        Op::Call => bytes.extend_from_slice(&isa_x86_64::ORDINARY_DIRECT_CALL_BYTES),
        Op::Return => bytes.extend_from_slice(&isa_x86_64::ORDINARY_RETURN_BYTES),
        Op::InterruptReturn => bytes.extend_from_slice(&isa_x86_64::INTERRUPT_RETURN_BYTES),
        Op::ClearDirection => bytes.extend_from_slice(&isa_x86_64::CLEAR_DIRECTION_FLAG_BYTES),
        Op::SaveFloatingControl { offset, .. } => {
            let disp = i32::try_from(offset)
                .map_err(|_| AdapterEncodingError)?
                .to_le_bytes();
            // `stmxcsr dword ptr [rsp + offset]` (`0F AE /3`, ModRM=0x9C, SIB=0x24)
            bytes.extend_from_slice(&[0x0f, 0xae, 0x9c, 0x24, disp[0], disp[1], disp[2], disp[3]]);
        }
        Op::InstallCanonicalFloatingControl { offset, .. } => {
            let canonical_offset = offset.checked_add(4).ok_or(AdapterEncodingError)?;
            let disp = i32::try_from(canonical_offset)
                .map_err(|_| AdapterEncodingError)?
                .to_le_bytes();
            // `mov dword ptr [rsp + offset + 4], 0x1f80`
            bytes.extend_from_slice(&[
                0xc7, 0x84, 0x24, disp[0], disp[1], disp[2], disp[3], 0x80, 0x1f, 0x00, 0x00,
            ]);
            // `ldmxcsr dword ptr [rsp + offset + 4]` (`0F AE /2`, ModRM=0x94, SIB=0x24)
            bytes.extend_from_slice(&[0x0f, 0xae, 0x94, 0x24, disp[0], disp[1], disp[2], disp[3]]);
        }
        Op::RestoreFloatingControl { offset, .. } => {
            let disp = i32::try_from(offset)
                .map_err(|_| AdapterEncodingError)?
                .to_le_bytes();
            // `ldmxcsr dword ptr [rsp + offset]` (`0F AE /2`, ModRM=0x94, SIB=0x24)
            bytes.extend_from_slice(&[0x0f, 0xae, 0x94, 0x24, disp[0], disp[1], disp[2], disp[3]]);
        }
        Op::X86PushPop { register, pop } => {
            if register >= 16 {
                return Err(AdapterEncodingError);
            }
            if register >= 8 {
                bytes.push(0x41);
            }
            bytes.push((if pop { 0x58 } else { 0x50 }) + (register & 7));
        }
        Op::X86AdjustStack { amount, subtract } => {
            // `0x83` sign-extends `imm8`; amounts >= 128 would adjust `rsp` in the opposite direction.
            let amount = i8::try_from(amount).map_err(|_| AdapterEncodingError)?;
            bytes.extend_from_slice(&[
                0x48,
                0x83,
                if subtract { 0xec } else { 0xc4 },
                amount as u8,
            ]);
        }
        Op::X86RequireEqual { register, value } => {
            // `0x83 /7` sign-extends `imm8` to 64 bits; reject unsigned values >= 128.
            let value = i8::try_from(value).map_err(|_| AdapterEncodingError)?;
            let code = gpr_code(register).ok_or(AdapterEncodingError)?;
            bytes.extend_from_slice(&[
                0x48 | (code >> 3),
                0x83,
                0xf8 | (code & 7),
                value as u8,
                0x74,
                0x02,
                0x0f,
                0x0b,
            ]);
        }
        Op::X86IncrementChecked { register } => {
            let code = gpr_code(register).ok_or(AdapterEncodingError)?;
            bytes.extend_from_slice(&[
                0x48 | (code >> 3),
                0x83,
                0xc0 | (code & 7),
                1,
                0x73,
                0x02,
                0x0f,
                0x0b,
            ]);
        }
        Op::X86DescriptorStore { offset, table } => {
            // `[rsp + disp32]` interprets `disp32` as signed `i32`; reject offsets > i32::MAX.
            let offset = i32::try_from(offset).map_err(|_| AdapterEncodingError)?;
            let modrm = match table {
                X86DescriptorTable::Global => 0x84,
                X86DescriptorTable::Interrupt => 0x8c,
            };
            bytes.extend_from_slice(&[0x0f, 0x01, modrm, 0x24]);
            bytes.extend_from_slice(&offset.to_le_bytes());
        }
        Op::X86CompareEax { value } => {
            bytes.push(0x3d);
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        Op::X86Require(condition) => {
            let jump = match condition {
                X86Condition::Equal => 0x74,
                X86Condition::NotEqual => 0x75,
                X86Condition::UnsignedLessOrEqual => 0x76,
            };
            bytes.extend_from_slice(&[jump, 4]);
            bytes.extend_from_slice(&isa_x86_64::PRIVILEGED_STOP_BYTES);
        }
        Op::X86Stop => bytes.extend_from_slice(&isa_x86_64::PRIVILEGED_STOP_BYTES),
        Op::X86Fixed(template) => bytes.extend_from_slice(template_bytes(template)),
        Op::X86Scalar32(operation) => encode_scalar32(operation, bytes)?,
    }
    Ok(())
}

fn encode_scalar32(operation: Scalar32Operation, bytes: &mut Vec<u8>) -> Result<(), Error> {
    use Scalar32Operation as S;
    let register = |register: MachineRegister| {
        gpr_code(register)
            .filter(|code| *code < 8)
            .ok_or(AdapterEncodingError)
    };
    match operation {
        S::Move {
            destination,
            source,
        } => {
            bytes.extend_from_slice(&[0x89, 0xc0 | register(source)? << 3 | register(destination)?])
        }
        S::Or {
            destination,
            source,
        } => {
            bytes.extend_from_slice(&[0x09, 0xc0 | register(source)? << 3 | register(destination)?])
        }
        S::And {
            register: reg,
            value,
        } => {
            let register_code = register(reg)?;
            if register_code == 0 {
                bytes.push(0x25);
            } else {
                bytes.extend_from_slice(&[0x81, 0xe0 | register_code]);
            }
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        S::Compare { register: r, value } => {
            bytes.extend_from_slice(&[0x81, 0xf8 | register(r)?]);
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        S::Test { register: r, value } => {
            bytes.extend_from_slice(&[0xf7, 0xc0 | register(r)?]);
            bytes.extend_from_slice(&value.to_le_bytes());
        }
        S::ShiftLeft { register: r, bits } if bits < 32 => {
            bytes.extend_from_slice(&[0xc1, 0xe0 | register(r)?, bits]);
        }
        S::ShiftLeft { .. } => return Err(AdapterEncodingError),
        S::ByteSwap { register: r } => bytes.extend_from_slice(&[0x0f, 0xc8 | register(r)?]),
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use AdapterOperation as Op;
    use MachineRegister as R;

    fn check(architecture: Architecture, operations: Vec<Op>) -> Vec<u8> {
        let mut program = AdapterInstructions {
            architecture,
            operations,
        };
        program.push(Op::Call);
        program.push(Op::Return);
        let effects = program.effects();
        let (bytes, call) = super::encode_instructions(&program).unwrap();
        let decoded = match architecture {
            Architecture::X86_64 => {
                isa_x86_64::decode_x86_64_generated_entry(&bytes, Some(call as u32))
            }
            Architecture::Aarch64 => {
                isa_aarch64::decode_aarch64_generated_entry(&bytes, Some(call as u32))
            }
            Architecture::Riscv64
            | Architecture::Alpha
            | Architecture::Wasm32
            | Architecture::Wasm64 => {
                unreachable!("native-only adapter decoder test")
            }
        }
        .unwrap();
        assert_eq!(effects, decoded.effects, "{:?}", program.operations);
        bytes
    }

    #[test]
    fn physical_adapter_effects_agree_with_independent_target_decoders() {
        for architecture in [Architecture::X86_64, Architecture::Aarch64] {
            let (register, scratch, vector) = match architecture {
                Architecture::X86_64 => (R::X86Rax, R::X86R11, R::X86Xmm(13)),
                Architecture::Aarch64 => (R::Aarch64X(0), R::Aarch64X(17), R::Aarch64V(29)),
                Architecture::Riscv64
                | Architecture::Alpha
                | Architecture::Wasm32
                | Architecture::Wasm64 => {
                    unreachable!("native-only adapter decoder test")
                }
            };
            for frame in [0, 16, 8192] {
                for enter in [false, true] {
                    check(
                        architecture,
                        vec![Op::Frame {
                            bytes: frame,
                            interval: 4096,
                            touches: if frame > 4096 { frame / 4096 } else { 0 },
                            enter,
                        }],
                    );
                }
            }
            for (register, size) in [(register, 1), (register, 2), (register, 8), (vector, 16)] {
                for offset in [0, 16, 65536] {
                    for load in [false, true] {
                        check(
                            architecture,
                            vec![Op::FrameMemory {
                                register,
                                offset,
                                size,
                                load,
                                scratch,
                            }],
                        );
                        check(
                            architecture,
                            vec![Op::PointerMemory {
                                register,
                                base: scratch,
                                offset,
                                size,
                                load,
                            }],
                        );
                    }
                }
            }
            for offset in [0, 16, 4096, 4097, 0x100_0000] {
                check(architecture, vec![Op::FrameAddress { register, offset }]);
            }
            for value in [
                0,
                0xffff,
                u64::MAX,
                0xffff_ffff_1234_ffff,
                0x1234_5678_9012_3456,
            ] {
                check(architecture, vec![Op::Constant { register, value }]);
            }
            for member in [0, 8, 65536] {
                check(
                    architecture,
                    vec![Op::AlignedFrameAddress {
                        register,
                        offset: 16,
                        alignment: 64,
                        member,
                    }],
                );
            }
        }
    }

    #[test]
    fn integer_adapter_checks_require_an_x86_general_purpose_register() {
        for register in [R::X86Xmm(0), R::Aarch64X(0), R::Aarch64V(0)] {
            for operation in [
                Op::X86RequireEqual { register, value: 1 },
                Op::X86IncrementChecked { register },
            ] {
                let program = AdapterInstructions {
                    architecture: Architecture::X86_64,
                    operations: vec![operation, Op::Call, Op::Return],
                };
                assert_eq!(encode_instructions(&program), Err(AdapterEncodingError));
            }
        }
    }

    #[test]
    fn installed_adapter_preserves_the_descriptor_table_and_guard_predicate() {
        for (operation, expected) in [
            (
                Op::X86DescriptorStore {
                    offset: 16,
                    table: X86DescriptorTable::Global,
                },
                &[0x0f, 0x01, 0x84, 0x24, 16, 0, 0, 0][..],
            ),
            (
                Op::X86DescriptorStore {
                    offset: 16,
                    table: X86DescriptorTable::Interrupt,
                },
                &[0x0f, 0x01, 0x8c, 0x24, 16, 0, 0, 0],
            ),
            (Op::X86Require(X86Condition::Equal), &[0x74, 4]),
            (Op::X86Require(X86Condition::NotEqual), &[0x75, 4]),
            (
                Op::X86Require(X86Condition::UnsignedLessOrEqual),
                &[0x76, 4],
            ),
        ] {
            let bytes = check(Architecture::X86_64, vec![operation]);
            assert_eq!(&bytes[..expected.len()], expected);
        }
    }

    #[test]
    fn installed_adapter_templates_declare_every_register_and_cpu_state_use() {
        use X86AdapterTemplate as T;
        for template in [
            T::AlignStack,
            T::MaskAndTestIst,
            T::ShiftHighGateAddress,
            T::MergeMiddleGateAddress,
            T::MergeLowGateAddress,
            T::ReadTaskSelector,
            T::TestSelectorAlignment,
            T::TestSelectorNonzero,
            T::SelectorLimit,
            T::CompareDescriptorLimit,
            T::AddDescriptorBase,
            T::HighDescriptorBase,
            T::MergeDescriptorBase,
            T::FinishDescriptorBase,
            T::LoadIstTop,
            T::LoadIstRoot,
            T::CompareActiveRoot,
            T::CompareProvider,
        ] {
            check(Architecture::X86_64, vec![Op::X86Fixed(template)]);
        }
        for operation in [
            Op::ClearDirection,
            Op::InterruptReturn,
            Op::X86PushPop {
                register: 12,
                pop: false,
            },
            Op::X86PushPop {
                register: 3,
                pop: true,
            },
            Op::X86AdjustStack {
                amount: 16,
                subtract: true,
            },
            Op::X86RequireEqual {
                register: R::X86R11,
                value: 1,
            },
            Op::X86IncrementChecked {
                register: R::X86R10,
            },
            Op::X86CompareEax { value: 4095 },
            Op::X86Stop,
        ] {
            check(Architecture::X86_64, vec![operation]);
        }
    }

    #[test]
    fn adapter_encoder_pins_all_hosted_target_granules_and_rejects_unsupported_architectures() {
        for target in target::NativeTarget::hosted_targets() {
            let granule = target.stack_commit_granule_bytes().unwrap();
            let large_frame = u32::try_from(granule * 2).unwrap();
            check(
                target.architecture,
                vec![
                    Op::Frame {
                        bytes: large_frame,
                        interval: granule,
                        touches: 2,
                        enter: true,
                    },
                    Op::Frame {
                        bytes: large_frame,
                        interval: granule,
                        touches: 2,
                        enter: false,
                    },
                ],
            );
        }
        // AArch64 must refuse x86-64-only operations.
        for op in [
            Op::InterruptReturn,
            Op::ClearDirection,
            Op::X86Stop,
            Op::X86PushPop {
                register: 0,
                pop: false,
            },
        ] {
            let program = AdapterInstructions {
                architecture: Architecture::Aarch64,
                operations: vec![op, Op::Call, Op::Return],
            };
            assert_eq!(encode_instructions(&program), Err(AdapterEncodingError));
        }
        for architecture in [
            Architecture::Riscv64,
            Architecture::Alpha,
            Architecture::Wasm32,
            Architecture::Wasm64,
        ] {
            let program = AdapterInstructions {
                architecture,
                operations: vec![Op::Call, Op::Return],
            };
            assert_eq!(encode_instructions(&program), Err(AdapterEncodingError));
        }
    }

    #[test]
    fn x86_adapter_rejects_out_of_range_signed_immediates_and_displacements() {
        for valid in [
            Op::X86AdjustStack {
                amount: 127,
                subtract: true,
            },
            Op::X86AdjustStack {
                amount: 127,
                subtract: false,
            },
            Op::X86RequireEqual {
                register: R::X86R11,
                value: 127,
            },
            Op::X86DescriptorStore {
                offset: i32::MAX as u32,
                table: X86DescriptorTable::Global,
            },
        ] {
            check(Architecture::X86_64, vec![valid]);
        }

        for invalid in [
            Op::X86AdjustStack {
                amount: 128,
                subtract: true,
            },
            Op::X86AdjustStack {
                amount: 255,
                subtract: false,
            },
            Op::X86RequireEqual {
                register: R::X86R11,
                value: 128,
            },
            Op::X86DescriptorStore {
                offset: (i32::MAX as u32) + 1,
                table: X86DescriptorTable::Interrupt,
            },
        ] {
            let program = AdapterInstructions {
                architecture: Architecture::X86_64,
                operations: vec![invalid, Op::Call, Op::Return],
            };
            assert_eq!(encode_instructions(&program), Err(AdapterEncodingError));
        }
    }
}
