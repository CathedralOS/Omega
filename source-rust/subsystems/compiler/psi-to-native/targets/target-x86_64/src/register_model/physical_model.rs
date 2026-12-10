use calling_conventions::MachineRegister;
use register_model::{
    PhysicalModelBuilder, PhysicalRegisterModel, PhysicalRegisterModelIdentity,
    PreservationConvention, RegisterClassId, RegisterUnitId, RegisterUnitKind, RegisterViewId,
    RegisterWriteSemantics, ReservationReason, ValidatedPhysicalRegisterModel, complement,
    reservation_overlay, sorted_units, units_for, validate_physical_register_model, view_ids,
};
use std::collections::BTreeMap;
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
        MachineRegister::X86Xmm(_)
        | MachineRegister::Aarch64X(_)
        | MachineRegister::Aarch64V(_) => {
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
    ]);
    let registers = [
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
    let mut gpr_units = BTreeMap::<String, Vec<RegisterUnitId>>::new();
    let mut named_views = BTreeMap::<String, RegisterViewId>::new();
    for (full, dword, word, low, high) in registers {
        let kind = if full == "rsp" {
            RegisterUnitKind::StackPointer
        } else {
            RegisterUnitKind::IntegerLane
        };
        let lanes = vec![
            builder.unit(format!("{full}.bits0_7"), 8, kind),
            builder.unit(format!("{full}.bits8_15"), 8, kind),
            builder.unit(format!("{full}.bits16_31"), 16, kind),
            builder.unit(format!("{full}.bits32_63"), 32, kind),
        ];
        let allocatable = full != "rsp";
        let full_view = builder.view(
            full.into(),
            GPR64,
            lanes.clone(),
            lanes.clone(),
            64,
            RegisterWriteSemantics::ExactView,
            allocatable,
        );
        let dword_view = builder.view(
            dword.into(),
            GPR32,
            lanes[..3].to_vec(),
            lanes.clone(),
            32,
            RegisterWriteSemantics::ZeroExtendsParent,
            allocatable,
        );
        let word_view = builder.view(
            word.into(),
            GPR16,
            lanes[..2].to_vec(),
            lanes[..2].to_vec(),
            16,
            RegisterWriteSemantics::PreservesUnwritten,
            allocatable,
        );
        let low_view = builder.view(
            low.into(),
            GPR8_LOW,
            lanes[..1].to_vec(),
            lanes[..1].to_vec(),
            8,
            RegisterWriteSemantics::PreservesUnwritten,
            allocatable,
        );
        named_views.extend([
            (full.into(), full_view),
            (dword.into(), dword_view),
            (word.into(), word_view),
            (low.into(), low_view),
        ]);
        if let Some(high) = high {
            let high_view = builder.view(
                high.into(),
                GPR8_HIGH,
                lanes[1..2].to_vec(),
                lanes[1..2].to_vec(),
                8,
                RegisterWriteSemantics::PreservesUnwritten,
                false,
            );
            named_views.insert(high.into(), high_view);
        }
        gpr_units.insert(full.into(), lanes);
    }
    let mut vector_units = Vec::new();
    let mut vector_high_units = Vec::new();
    for index in 0..16 {
        let name = format!("xmm{index}");
        let low = builder.unit(
            format!("{name}.bits0_127"),
            128,
            RegisterUnitKind::VectorLane,
        );
        let high = builder.unit(
            format!("ymm{index}.bits128_255"),
            128,
            RegisterUnitKind::VectorLane,
        );
        let view = builder.view(
            name.clone(),
            VECTOR128,
            vec![low],
            vec![low],
            128,
            RegisterWriteSemantics::ExactView,
            true,
        );
        named_views.insert(name, view);
        vector_units.push(low);
        vector_high_units.push(high);
    }
    let condition_flags = builder.unit("rflags.condition".into(), 6, RegisterUnitKind::Flags);
    let control_flags = builder.unit("rflags.control".into(), 58, RegisterUnitKind::Flags);
    for (name, units, bits) in [
        ("rflags", vec![condition_flags, control_flags], 64),
        ("condition_flags", vec![condition_flags], 6),
        ("control_flags", vec![control_flags], 58),
    ] {
        let flags_view = builder.view(
            name.into(),
            FLAGS,
            units.clone(),
            units,
            bits,
            RegisterWriteSemantics::InstructionDefined,
            false,
        );
        named_views.insert(name.into(), flags_view);
    }
    let rip_unit = builder.unit(
        "rip.storage".into(),
        64,
        RegisterUnitKind::InstructionPointer,
    );
    let rip_view = builder.view(
        "rip".into(),
        INSTRUCTION_POINTER,
        vec![rip_unit],
        vec![rip_unit],
        64,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    named_views.insert("rip".into(), rip_view);
    let mxcsr_unit = builder.unit(
        "mxcsr.storage".into(),
        32,
        RegisterUnitKind::FloatingControl,
    );
    let mxcsr_view = builder.view(
        "mxcsr".into(),
        FLOAT_CONTROL,
        vec![mxcsr_unit],
        vec![mxcsr_unit],
        32,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    named_views.insert("mxcsr".into(), mxcsr_view);
    for index in 0..16 {
        let name = format!("ymm{index}");
        let low = vector_units[index];
        let high = vector_high_units[index];
        let view = builder.view(
            name.clone(),
            VECTOR256,
            vec![low, high],
            vec![low, high],
            256,
            RegisterWriteSemantics::ExactView,
            true,
        );
        named_views.insert(name, view);
    }

    let all_units = builder.unit_ids();
    let rsp = gpr_units["rsp"].clone();
    let fixed = sorted_units(rsp.iter().copied().chain([rip_unit, mxcsr_unit]));
    let sysv_callee = units_for(&gpr_units, &["rbx", "rbp", "r12", "r13", "r14", "r15"]);
    let sysv_caller = complement(&all_units, &fixed, &sysv_callee);
    let microsoft_callee = sorted_units(
        units_for(
            &gpr_units,
            &["rbx", "rbp", "rdi", "rsi", "r12", "r13", "r14", "r15"],
        )
        .into_iter()
        .chain(vector_units[6..].iter().copied()),
    );
    let microsoft_caller = complement(&all_units, &fixed, &microsoft_callee);
    let conventions = vec![
        PreservationConvention {
            name: "system-v-amd64".into(),
            argument_views: view_ids(&named_views, &["rdi", "rsi", "rdx", "rcx", "r8", "r9"]),
            result_views: view_ids(&named_views, &["rax"]),
            caller_saved: sysv_caller.clone(),
            callee_saved: sysv_callee,
            fixed: fixed.clone(),
            stack_alignment: 16,
            red_zone_bytes: 128,
        },
        PreservationConvention {
            name: "microsoft-x64".into(),
            argument_views: view_ids(&named_views, &["rcx", "rdx", "r8", "r9"]),
            result_views: view_ids(&named_views, &["rax"]),
            caller_saved: microsoft_caller,
            callee_saved: microsoft_callee,
            fixed: fixed.clone(),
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
            gpr_units["rbp"].clone(),
        ),
        reservation_overlay(
            "omega.x86.dispatch",
            ReservationReason::Dispatch,
            gpr_units["r14"].clone(),
        ),
        reservation_overlay(
            "omega.x86.metering",
            ReservationReason::Metering,
            gpr_units["r15"].clone(),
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
