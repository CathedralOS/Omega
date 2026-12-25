// Defines the canonical x86-64 physical register units, sub-register views, calling conventions, and ABI reservations.

use calling_conventions::MachineRegister;
use register_model::{
    PhysicalModelBuilder, PhysicalRegisterModel, PhysicalRegisterModelIdentity,
    PreservationConvention, RegisterClassId, RegisterUnitId, RegisterUnitKind, RegisterViewId,
    RegisterWriteSemantics, ReservationReason, ValidatedPhysicalRegisterModel, complement,
    reservation_overlay, validate_physical_register_model,
};
use target::Architecture;

pub(crate) const GPR64: RegisterClassId = RegisterClassId(0);

const GPR32: RegisterClassId = RegisterClassId(1);

const GPR16: RegisterClassId = RegisterClassId(2);

const GPR8_LOW: RegisterClassId = RegisterClassId(3);

const GPR8_HIGH: RegisterClassId = RegisterClassId(4);

pub(crate) const VECTOR128: RegisterClassId = RegisterClassId(5);

const FLAGS: RegisterClassId = RegisterClassId(6);

const INSTRUCTION_POINTER: RegisterClassId = RegisterClassId(7);
const FLOAT_CONTROL: RegisterClassId = RegisterClassId(8);
pub(crate) const VECTOR512: RegisterClassId = RegisterClassId(10);
pub(crate) const VECTOR256: RegisterClassId = RegisterClassId(9);

pub(crate) const VIEW_RAX: RegisterViewId = RegisterViewId(0);
pub(crate) const VIEW_RBX: RegisterViewId = RegisterViewId(5);
pub(crate) const VIEW_RCX: RegisterViewId = RegisterViewId(10);
pub(crate) const VIEW_RDX: RegisterViewId = RegisterViewId(15);
pub(crate) const VIEW_RSI: RegisterViewId = RegisterViewId(20);
pub(crate) const VIEW_RDI: RegisterViewId = RegisterViewId(24);
pub(crate) const VIEW_RBP: RegisterViewId = RegisterViewId(28);
pub(crate) const VIEW_RSP: RegisterViewId = RegisterViewId(32);
pub(crate) const VIEW_R8: RegisterViewId = RegisterViewId(36);
pub(crate) const VIEW_R9: RegisterViewId = RegisterViewId(40);
pub(crate) const VIEW_R10: RegisterViewId = RegisterViewId(44);
pub(crate) const VIEW_R11: RegisterViewId = RegisterViewId(48);
pub(crate) const VIEW_R12: RegisterViewId = RegisterViewId(52);
pub(crate) const VIEW_R13: RegisterViewId = RegisterViewId(56);
pub(crate) const VIEW_R14: RegisterViewId = RegisterViewId(60);
pub(crate) const VIEW_R15: RegisterViewId = RegisterViewId(64);
pub(crate) const VIEW_XMM0_BASE: u16 = 68;
pub(crate) const VIEW_RFLAGS: RegisterViewId = RegisterViewId(84);
pub(crate) const VIEW_CONDITION_FLAGS: RegisterViewId = RegisterViewId(85);
pub(crate) const VIEW_CONTROL_FLAGS: RegisterViewId = RegisterViewId(86);
pub(crate) const VIEW_RIP: RegisterViewId = RegisterViewId(87);
pub(crate) const VIEW_MXCSR: RegisterViewId = RegisterViewId(88);
pub(crate) const VIEW_YMM0_BASE: u16 = 89;
// Keep the original EVEX bank first so leaf functions use volatile ZMMs
// before they need to share registers with low XMM/YMM values.
const VIEW_ZMM16_BASE: u16 = VIEW_YMM0_BASE + 16;
pub(crate) const VIEW_ZMM0_BASE: u16 = VIEW_ZMM16_BASE + 16;
const VIEW_XMM16_BASE: u16 = VIEW_ZMM0_BASE + 16;
const VIEW_YMM16_BASE: u16 = VIEW_XMM16_BASE + 16;

const GPR_RBX: usize = 1;
const GPR_RSI: usize = 4;
const GPR_RDI: usize = 5;
const GPR_RBP: usize = 6;
const GPR_RSP: usize = 7;
const GPR_R12: usize = 12;
const GPR_R13: usize = 13;
const GPR_R14: usize = 14;
const GPR_R15: usize = 15;

pub(crate) fn canonical_view_id_named(name: &str) -> Option<RegisterViewId> {
    Some(match name {
        "rax" => VIEW_RAX,
        "eax" => RegisterViewId(1),
        "ax" => RegisterViewId(2),
        "al" => RegisterViewId(3),
        "ah" => RegisterViewId(4),
        "rbx" => VIEW_RBX,
        "ebx" => RegisterViewId(6),
        "bx" => RegisterViewId(7),
        "bl" => RegisterViewId(8),
        "bh" => RegisterViewId(9),
        "rcx" => VIEW_RCX,
        "ecx" => RegisterViewId(11),
        "cx" => RegisterViewId(12),
        "cl" => RegisterViewId(13),
        "ch" => RegisterViewId(14),
        "rdx" => VIEW_RDX,
        "edx" => RegisterViewId(16),
        "dx" => RegisterViewId(17),
        "dl" => RegisterViewId(18),
        "dh" => RegisterViewId(19),
        "rsi" => VIEW_RSI,
        "esi" => RegisterViewId(21),
        "si" => RegisterViewId(22),
        "sil" => RegisterViewId(23),
        "rdi" => VIEW_RDI,
        "edi" => RegisterViewId(25),
        "di" => RegisterViewId(26),
        "dil" => RegisterViewId(27),
        "rbp" => VIEW_RBP,
        "ebp" => RegisterViewId(29),
        "bp" => RegisterViewId(30),
        "bpl" => RegisterViewId(31),
        "rsp" => VIEW_RSP,
        "esp" => RegisterViewId(33),
        "sp" => RegisterViewId(34),
        "spl" => RegisterViewId(35),
        "r8" => VIEW_R8,
        "r8d" => RegisterViewId(37),
        "r8w" => RegisterViewId(38),
        "r8b" => RegisterViewId(39),
        "r9" => VIEW_R9,
        "r9d" => RegisterViewId(41),
        "r9w" => RegisterViewId(42),
        "r9b" => RegisterViewId(43),
        "r10" => VIEW_R10,
        "r10d" => RegisterViewId(45),
        "r10w" => RegisterViewId(46),
        "r10b" => RegisterViewId(47),
        "r11" => VIEW_R11,
        "r11d" => RegisterViewId(49),
        "r11w" => RegisterViewId(50),
        "r11b" => RegisterViewId(51),
        "r12" => VIEW_R12,
        "r12d" => RegisterViewId(53),
        "r12w" => RegisterViewId(54),
        "r12b" => RegisterViewId(55),
        "r13" => VIEW_R13,
        "r13d" => RegisterViewId(57),
        "r13w" => RegisterViewId(58),
        "r13b" => RegisterViewId(59),
        "r14" => VIEW_R14,
        "r14d" => RegisterViewId(61),
        "r14w" => RegisterViewId(62),
        "r14b" => RegisterViewId(63),
        "r15" => VIEW_R15,
        "r15d" => RegisterViewId(65),
        "r15w" => RegisterViewId(66),
        "r15b" => RegisterViewId(67),
        "rflags" => VIEW_RFLAGS,
        "condition_flags" => VIEW_CONDITION_FLAGS,
        "control_flags" => VIEW_CONTROL_FLAGS,
        "rip" => VIEW_RIP,
        "mxcsr" => VIEW_MXCSR,
        other => x86_64_physical_register_model_ref().view_named(other)?.id,
    })
}

/// Decode canonical view IDs at the target boundary. Display names are never operands.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum X86VectorBank {
    Xmm,
    Ymm,
    Zmm,
}

impl X86VectorBank {
    /// The short views of the high bank require an EVEX.VL encoding.
    pub fn requires_vl(model: &ValidatedPhysicalRegisterModel, id: RegisterViewId) -> bool {
        (VIEW_XMM16_BASE..VIEW_YMM16_BASE + 16).contains(&id.0)
            && model.identity() == canonical_x86_64_physical_register_model_identity()
    }

    pub fn encoding(
        self,
        model: &ValidatedPhysicalRegisterModel,
        id: RegisterViewId,
    ) -> Option<u8> {
        if model.identity() != canonical_x86_64_physical_register_model_identity() {
            return None;
        }
        let view = model.model().view(id)?;
        let (class, low, high) = match self {
            Self::Xmm => (VECTOR128, VIEW_XMM0_BASE, VIEW_XMM16_BASE),
            Self::Ymm => (VECTOR256, VIEW_YMM0_BASE, VIEW_YMM16_BASE),
            Self::Zmm => (VECTOR512, VIEW_ZMM0_BASE, VIEW_ZMM16_BASE),
        };
        if view.class != class || !view.allocatable {
            return None;
        }
        if (low..low + 16).contains(&id.0) {
            Some((id.0 - low) as u8)
        } else if (high..high + 16).contains(&id.0) {
            Some((id.0 - high) as u8 + 16)
        } else {
            None
        }
    }
}

/// The inverse of x86_64_fixed_register_view, including the stack pointer.
pub fn x86_64_machine_register(
    model: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Option<MachineRegister> {
    if model.identity() != canonical_x86_64_physical_register_model_identity() {
        return None;
    }
    Some(match id {
        VIEW_RAX => MachineRegister::X86Rax,
        VIEW_RCX => MachineRegister::X86Rcx,
        VIEW_RDX => MachineRegister::X86Rdx,
        VIEW_RBX => MachineRegister::X86Rbx,
        VIEW_RSP => MachineRegister::X86Rsp,
        VIEW_RBP => MachineRegister::X86Rbp,
        VIEW_RSI => MachineRegister::X86Rsi,
        VIEW_RDI => MachineRegister::X86Rdi,
        VIEW_R8 => MachineRegister::X86R8,
        VIEW_R9 => MachineRegister::X86R9,
        VIEW_R10 => MachineRegister::X86R10,
        VIEW_R11 => MachineRegister::X86R11,
        VIEW_R12 => MachineRegister::X86R12,
        VIEW_R13 => MachineRegister::X86R13,
        VIEW_R14 => MachineRegister::X86R14,
        VIEW_R15 => MachineRegister::X86R15,
        _ => MachineRegister::X86Xmm(X86VectorBank::Xmm.encoding(model, id)?),
    })
}

pub fn x86_64_fixed_register_view(
    model: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
) -> Option<RegisterViewId> {
    if model.identity() != canonical_x86_64_physical_register_model_identity() {
        return None;
    }
    let id = match register {
        MachineRegister::X86Rax => VIEW_RAX,
        MachineRegister::X86Rcx => VIEW_RCX,
        MachineRegister::X86Rdx => VIEW_RDX,
        MachineRegister::X86Rbx => VIEW_RBX,
        MachineRegister::X86Rsp => VIEW_RSP,
        MachineRegister::X86Rbp => VIEW_RBP,
        MachineRegister::X86Rsi => VIEW_RSI,
        MachineRegister::X86Rdi => VIEW_RDI,
        MachineRegister::X86R8 => VIEW_R8,
        MachineRegister::X86R9 => VIEW_R9,
        MachineRegister::X86R10 => VIEW_R10,
        MachineRegister::X86R11 => VIEW_R11,
        MachineRegister::X86R12 => VIEW_R12,
        MachineRegister::X86R13 => VIEW_R13,
        MachineRegister::X86R14 => VIEW_R14,
        MachineRegister::X86R15 => VIEW_R15,
        MachineRegister::X86Xmm(index @ 0..=15) => {
            RegisterViewId(VIEW_XMM0_BASE + u16::from(index))
        }
        MachineRegister::X86Xmm(index @ 16..=31) => {
            RegisterViewId(VIEW_XMM16_BASE + u16::from(index - 16))
        }
        MachineRegister::X86Xmm(_)
        | MachineRegister::Aarch64X(_)
        | MachineRegister::Aarch64V(_)
        | MachineRegister::Alpha(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::RiscvF(_) => {
            return None;
        }
    };
    debug_assert_eq!(model.model().views[usize::from(id.0)].id, id);
    Some(id)
}

// The validated canonical model holds the only process-wide copy; the raw
// view borrows it so the table is built and validated exactly once.
pub fn x86_64_physical_register_model_ref() -> &'static PhysicalRegisterModel {
    validated_x86_64_physical_register_model().model()
}

/// A deep copy of the canonical model, for tests that change a table to
/// forge invalid input. Readers borrow `x86_64_physical_register_model_ref`
/// or `validated_x86_64_physical_register_model` instead.
pub fn x86_64_physical_register_model() -> PhysicalRegisterModel {
    x86_64_physical_register_model_ref().clone()
}

fn build_x86_64_physical_register_model() -> PhysicalRegisterModel {
    let mut builder = PhysicalModelBuilder::with_classes(&[
        "x86.gpr64",
        "x86.gpr32",
        "x86.gpr16",
        "x86.gpr8-low",
        "x86.gpr8-high",
        "x86.vector128",
        "x86.flags",
        "x86.instruction-pointer",
        "x86.floating-control",
        "x86.vector256",
        "x86.vector512",
    ]);
    const REGISTERS: [(&str, &str, &str, &str, Option<&str>); 16] = [
        ("rax", "eax", "ax", "al", Some("ah")),
        ("rbx", "ebx", "bx", "bl", Some("bh")),
        ("rcx", "ecx", "cx", "cl", Some("ch")),
        ("rdx", "edx", "dx", "dl", Some("dh")),
        ("rsi", "esi", "si", "sil", None),
        ("rdi", "edi", "di", "dil", None),
        ("rbp", "ebp", "bp", "bpl", None),
        ("rsp", "esp", "sp", "spl", None),
        ("r8", "r8d", "r8w", "r8b", None),
        ("r9", "r9d", "r9w", "r9b", None),
        ("r10", "r10d", "r10w", "r10b", None),
        ("r11", "r11d", "r11w", "r11b", None),
        ("r12", "r12d", "r12w", "r12b", None),
        ("r13", "r13d", "r13w", "r13b", None),
        ("r14", "r14d", "r14w", "r14b", None),
        ("r15", "r15d", "r15w", "r15b", None),
    ];
    let mut gpr_units = [[RegisterUnitId(0); 4]; 16];
    for (slot, (full, dword, word, low, high)) in REGISTERS.into_iter().enumerate() {
        let kind = if slot == GPR_RSP {
            RegisterUnitKind::StackPointer
        } else {
            RegisterUnitKind::IntegerLane
        };
        let lanes = [
            builder.unit(format!("{full}.bits0_7").into(), 8, kind),
            builder.unit(format!("{full}.bits8_15").into(), 8, kind),
            builder.unit(format!("{full}.bits16_31").into(), 16, kind),
            builder.unit(format!("{full}.bits32_63").into(), 32, kind),
        ];
        let allocatable = slot != GPR_RSP;
        builder.view(
            full.into(),
            GPR64,
            lanes.to_vec(),
            lanes.to_vec(),
            64,
            RegisterWriteSemantics::ExactView,
            allocatable,
        );
        // Writing a 32-bit GPR zero-extends into bits 32..63 of the parent 64-bit
        // register, whereas 16-bit and 8-bit writes preserve the unwritten upper bytes.
        builder.view(
            dword.into(),
            GPR32,
            lanes[..3].to_vec(),
            lanes.to_vec(),
            32,
            RegisterWriteSemantics::ZeroExtendsParent,
            allocatable,
        );
        builder.view(
            word.into(),
            GPR16,
            lanes[..2].to_vec(),
            lanes[..2].to_vec(),
            16,
            RegisterWriteSemantics::PreservesUnwritten,
            allocatable,
        );
        builder.view(
            low.into(),
            GPR8_LOW,
            lanes[..1].to_vec(),
            lanes[..1].to_vec(),
            8,
            RegisterWriteSemantics::PreservesUnwritten,
            allocatable,
        );
        // High-8-bit views (`ah`/`bh`/`ch`/`dh`) cannot be encoded with a REX
        // prefix, so we keep them non-allocatable.
        if let Some(high) = high {
            builder.view(
                high.into(),
                GPR8_HIGH,
                lanes[1..2].to_vec(),
                lanes[1..2].to_vec(),
                8,
                RegisterWriteSemantics::PreservesUnwritten,
                false,
            );
        }
        gpr_units[slot] = lanes;
    }
    let mut lanes = [[RegisterUnitId(0); 3]; 32];
    for (index, units) in lanes.iter_mut().enumerate() {
        for (unit, (prefix, range, bits)) in units.iter_mut().zip([
            ("xmm", "0_127", 128),
            ("ymm", "128_255", 128),
            ("zmm", "256_511", 256),
        ]) {
            *unit = builder.unit(
                format!("{prefix}{index}.bits{range}").into(),
                bits,
                RegisterUnitKind::VectorLane,
            );
        }
        if index < 16 {
            builder.view(
                format!("xmm{index}").into(),
                VECTOR128,
                units[..1].to_vec(),
                units[..1].to_vec(),
                128,
                RegisterWriteSemantics::ExactView,
                true,
            );
        }
    }
    // Split `rflags` into condition and control units so ALU/spill flag clobbers
    // do not interfere with live privileged control flags (IF, DF, etc.).
    let condition_flags = builder.unit("rflags.condition".into(), 6, RegisterUnitKind::Flags);
    let control_flags = builder.unit("rflags.control".into(), 58, RegisterUnitKind::Flags);
    for (name, units, bits) in [
        ("rflags", vec![condition_flags, control_flags], 64),
        ("condition_flags", vec![condition_flags], 6),
        ("control_flags", vec![control_flags], 58),
    ] {
        builder.view(
            name.into(),
            FLAGS,
            units.clone(),
            units,
            bits,
            RegisterWriteSemantics::InstructionDefined,
            false,
        );
    }
    let rip_unit = builder.unit(
        "rip.storage".into(),
        64,
        RegisterUnitKind::InstructionPointer,
    );
    builder.view(
        "rip".into(),
        INSTRUCTION_POINTER,
        vec![rip_unit],
        vec![rip_unit],
        64,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    let mxcsr_unit = builder.unit(
        "mxcsr.storage".into(),
        32,
        RegisterUnitKind::FloatingControl,
    );
    builder.view(
        "mxcsr".into(),
        FLOAT_CONTROL,
        vec![mxcsr_unit],
        vec![mxcsr_unit],
        32,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    for (index, units) in lanes[..16].iter().enumerate() {
        builder.view(
            format!("ymm{index}").into(),
            VECTOR256,
            units[..2].to_vec(),
            units[..2].to_vec(),
            256,
            RegisterWriteSemantics::ExactView,
            true,
        );
    }
    for index in (16..32).chain(0..16) {
        builder.view(
            format!("zmm{index}").into(),
            VECTOR512,
            lanes[index].to_vec(),
            lanes[index].to_vec(),
            512,
            RegisterWriteSemantics::ExactView,
            true,
        );
    }
    // Every short write to a high register is EVEX and clears all upper lanes.
    for (prefix, class, count, bits) in [("xmm", VECTOR128, 1, 128), ("ymm", VECTOR256, 2, 256)] {
        for (index, units) in lanes.iter().enumerate().skip(16) {
            builder.view(
                format!("{prefix}{index}").into(),
                class,
                units[..count].to_vec(),
                units.to_vec(),
                bits,
                RegisterWriteSemantics::ZeroExtendsParent,
                true,
            );
        }
    }
    let all_units = builder.unit_ids();
    let rsp = gpr_units[GPR_RSP].to_vec();
    let mut fixed = Vec::with_capacity(6);
    fixed.extend_from_slice(&gpr_units[GPR_RSP]);
    fixed.push(rip_unit);
    fixed.push(mxcsr_unit);

    let mut sysv_callee = Vec::with_capacity(24);
    for slot in [GPR_RBX, GPR_RBP, GPR_R12, GPR_R13, GPR_R14, GPR_R15] {
        sysv_callee.extend_from_slice(&gpr_units[slot]);
    }
    let sysv_caller = complement(&all_units, &fixed, &sysv_callee);

    let mut microsoft_callee = Vec::with_capacity(42);
    for slot in [
        GPR_RBX, GPR_RSI, GPR_RDI, GPR_RBP, GPR_R12, GPR_R13, GPR_R14, GPR_R15,
    ] {
        microsoft_callee.extend_from_slice(&gpr_units[slot]);
    }
    microsoft_callee.extend(lanes[6..16].iter().map(|units| units[0]));
    let microsoft_caller = complement(&all_units, &fixed, &microsoft_callee);

    let conventions = vec![
        PreservationConvention {
            name: "system-v-amd64".into(),
            argument_views: vec![VIEW_RDI, VIEW_RSI, VIEW_RDX, VIEW_RCX, VIEW_R8, VIEW_R9],
            result_views: vec![VIEW_RAX],
            caller_saved: sysv_caller,
            callee_saved: sysv_callee,
            fixed: fixed.clone(),
            stack_alignment: 16,
            red_zone_bytes: 128,
        },
        PreservationConvention {
            name: "microsoft-x64".into(),
            argument_views: vec![VIEW_RCX, VIEW_RDX, VIEW_R8, VIEW_R9],
            result_views: vec![VIEW_RAX],
            caller_saved: microsoft_caller,
            callee_saved: microsoft_callee,
            fixed,
            stack_alignment: 16,
            red_zone_bytes: 0,
        },
    ];
    let reservations = vec![
        reservation_overlay(
            "x86.floating-control",
            ReservationReason::Architectural,
            vec![mxcsr_unit],
        ),
        reservation_overlay("x86.stack-pointer", ReservationReason::StackPointer, rsp),
        reservation_overlay(
            "x86.instruction-pointer",
            ReservationReason::Architectural,
            vec![rip_unit],
        ),
        reservation_overlay(
            "x86.frame-pointer",
            ReservationReason::FramePointer,
            gpr_units[GPR_RBP].to_vec(),
        ),
        reservation_overlay(
            "omega.x86.dispatch",
            ReservationReason::Dispatch,
            gpr_units[GPR_R14].to_vec(),
        ),
        reservation_overlay(
            "omega.x86.metering",
            ReservationReason::Metering,
            gpr_units[GPR_R15].to_vec(),
        ),
    ];
    builder.finish(Architecture::X86_64, conventions, reservations)
}

pub fn validated_x86_64_physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    static CANONICAL: std::sync::OnceLock<ValidatedPhysicalRegisterModel> =
        std::sync::OnceLock::new();
    CANONICAL.get_or_init(|| {
        validate_physical_register_model(build_x86_64_physical_register_model()).unwrap_or_else(
            |error| panic!("canonical x86-64 physical register model must validate: {error}"),
        )
    })
}

pub fn canonical_x86_64_physical_register_model_identity() -> PhysicalRegisterModelIdentity {
    validated_x86_64_physical_register_model().identity()
}
