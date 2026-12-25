// Builds and caches the canonical AArch64 `PhysicalRegisterModel` (classes,
// aliasing units, preservation conventions, and reservation overlays) plus O(1)
// view-to-encoding helpers.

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

pub(crate) const VECTOR128: RegisterClassId = RegisterClassId(2);

pub(crate) const FLOAT64: RegisterClassId = RegisterClassId(3);

const FLOAT32: RegisterClassId = RegisterClassId(4);

const FLAGS: RegisterClassId = RegisterClassId(5);

const STACK64: RegisterClassId = RegisterClassId(6);

const STACK32: RegisterClassId = RegisterClassId(7);

const ZERO: RegisterClassId = RegisterClassId(8);

const FLOAT_CONTROL: RegisterClassId = RegisterClassId(9);

const INSTRUCTION_POINTER: RegisterClassId = RegisterClassId(10);

// :Aarch64ViewLayout
// @Volatile: These closed-form view IDs depend on the exact registration order
// in `build_aarch64_physical_register_model`:
// - 0..62: `x0`/`w0`..`x30`/`w30` (stride 2)
// - 62..66: `sp`, `wsp`, `xzr`, `wzr`
// - 66..162: `q0`/`d0`/`s0`..`q31`/`d31`/`s31` (stride 3)
pub(crate) const fn view_x(index: u8) -> RegisterViewId {
    RegisterViewId((index as u16) * 2)
}

pub(crate) const fn view_q(index: u8) -> RegisterViewId {
    RegisterViewId(66 + (index as u16) * 3)
}

pub(crate) const fn view_d(index: u8) -> RegisterViewId {
    RegisterViewId(67 + (index as u16) * 3)
}

/// Decode a view only within its canonical register class. The Q and D views
/// alias storage but have different instruction and preservation rules.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Aarch64RegisterBank {
    X, // 64-bit integer registers `x0`..`x30` (`GPR64`, stride 2).
    Q, // 128-bit vector registers `q0`..`q31` (`VECTOR128`, stride 3).
    D, // 64-bit scalar float views `d0`..`d31` (`FLOAT64`, stride 3).
}

impl Aarch64RegisterBank {
    pub fn encoding(
        self,
        model: &ValidatedPhysicalRegisterModel,
        id: RegisterViewId,
    ) -> Option<u8> {
        if model.identity() != canonical_aarch64_physical_register_model_identity() {
            return None;
        }
        let view = model.model().view(id)?;
        // :Aarch64ViewLayout
        let (class, base, stride, count) = match self {
            Self::X => (GPR64, view_x(0), 2, 31),
            Self::Q => (VECTOR128, view_q(0), 3, 32),
            Self::D => (FLOAT64, view_d(0), 3, 32),
        };
        let offset = id.0.checked_sub(base.0)?;
        let index = u8::try_from(offset / stride).ok()?;
        (view.class == class && offset % stride == 0 && index < count).then_some(index)
    }
}

pub fn aarch64_machine_register(
    model: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Option<MachineRegister> {
    Aarch64RegisterBank::X
        .encoding(model, id)
        .map(MachineRegister::Aarch64X)
        .or_else(|| {
            Aarch64RegisterBank::D
                .encoding(model, id)
                .map(MachineRegister::Aarch64V)
        })
}

pub fn aarch64_fixed_register_view(
    model: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
) -> Option<RegisterViewId> {
    if model.identity() != canonical_aarch64_physical_register_model_identity() {
        return None;
    }
    let id = match register {
        MachineRegister::Aarch64X(index @ 0..=30) => view_x(index),
        MachineRegister::Aarch64V(index @ 0..=31) => view_d(index),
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
        | MachineRegister::Alpha(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::RiscvF(_) => return None,
    };
    debug_assert_eq!(model.model().views[usize::from(id.0)].id, id);
    Some(id)
}

pub fn aarch64_fixed_vector128_register_view(
    model: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
) -> Option<RegisterViewId> {
    if model.identity() != canonical_aarch64_physical_register_model_identity() {
        return None;
    }
    let id = match register {
        MachineRegister::Aarch64V(index @ 0..=31) => view_q(index),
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
        | MachineRegister::Alpha(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::RiscvF(_) => return None,
    };
    debug_assert_eq!(model.model().views[usize::from(id.0)].id, id);
    Some(id)
}

// The validated canonical model holds the only process-wide copy; the raw
// view borrows it so the table is built and validated exactly once.
pub fn aarch64_physical_register_model_ref() -> &'static PhysicalRegisterModel {
    validated_aarch64_physical_register_model().model()
}

/// A deep copy of the canonical model, for tests that change a table to
/// forge invalid input. Readers borrow `aarch64_physical_register_model_ref`
/// or `validated_aarch64_physical_register_model` instead.
pub fn aarch64_physical_register_model() -> PhysicalRegisterModel {
    aarch64_physical_register_model_ref().clone()
}

// :Aarch64ViewLayout
fn build_aarch64_physical_register_model() -> PhysicalRegisterModel {
    let mut builder = PhysicalModelBuilder::with_classes(&[
        "aarch64.gpr64",
        "aarch64.gpr32",
        "aarch64.vector128",
        "aarch64.float64",
        "aarch64.float32",
        "aarch64.flags",
        "aarch64.stack64",
        "aarch64.stack32",
        "aarch64.zero",
        "aarch64.float-control",
        "aarch64.instruction-pointer",
    ]);
    let mut x_units = [RegisterUnitId(0); 31];
    for (index, slot) in x_units.iter_mut().enumerate() {
        let wide_name = format!("x{index}");
        let narrow_name = format!("w{index}");
        let unit = builder.unit(
            format!("{wide_name}.storage").into(),
            64,
            RegisterUnitKind::IntegerLane,
        );
        builder.view(
            wide_name.into(),
            GPR64,
            vec![unit],
            vec![unit],
            64,
            RegisterWriteSemantics::ExactView,
            true,
        );
        builder.view(
            narrow_name.into(),
            GPR32,
            vec![unit],
            vec![unit],
            32,
            RegisterWriteSemantics::ZeroExtendsWithinUnit,
            true,
        );
        *slot = unit;
    }
    let sp_unit = builder.unit("sp.storage".into(), 64, RegisterUnitKind::StackPointer);
    builder.view(
        "sp".into(),
        STACK64,
        vec![sp_unit],
        vec![sp_unit],
        64,
        RegisterWriteSemantics::ExactView,
        false,
    );
    builder.view(
        "wsp".into(),
        STACK32,
        vec![sp_unit],
        vec![sp_unit],
        32,
        RegisterWriteSemantics::ZeroExtendsWithinUnit,
        false,
    );

    let zero_unit = builder.unit("zero.storage".into(), 64, RegisterUnitKind::Zero);
    builder.view(
        "xzr".into(),
        ZERO,
        vec![zero_unit],
        vec![zero_unit],
        64,
        RegisterWriteSemantics::Discards,
        false,
    );
    builder.view(
        "wzr".into(),
        ZERO,
        vec![zero_unit],
        vec![zero_unit],
        32,
        RegisterWriteSemantics::Discards,
        false,
    );

    // Split each 128-bit vector register into low and high 64-bit units because
    // AAPCS64 callee-saves only the low 64 bits (`d8`..`d15`), while writing `dN`
    // zeroes bits 64..127 (so `dN`'s `write_units` covers both halves).
    let mut vector_units = [(RegisterUnitId(0), RegisterUnitId(0)); 32];
    for (index, slot) in vector_units.iter_mut().enumerate() {
        let low = builder.unit(
            format!("v{index}.bits0_63").into(),
            64,
            RegisterUnitKind::VectorLane,
        );
        let high = builder.unit(
            format!("v{index}.bits64_127").into(),
            64,
            RegisterUnitKind::VectorLane,
        );
        builder.view(
            format!("q{index}").into(),
            VECTOR128,
            vec![low, high],
            vec![low, high],
            128,
            RegisterWriteSemantics::ExactView,
            true,
        );
        builder.view(
            format!("d{index}").into(),
            FLOAT64,
            vec![low],
            vec![low, high],
            64,
            RegisterWriteSemantics::InstructionDefined,
            true,
        );
        builder.view(
            format!("s{index}").into(),
            FLOAT32,
            vec![low],
            vec![low],
            32,
            RegisterWriteSemantics::InstructionDefined,
            true,
        );
        *slot = (low, high);
    }
    let nzcv_unit = builder.unit("nzcv.storage".into(), 4, RegisterUnitKind::Flags);
    builder.view(
        "nzcv".into(),
        FLAGS,
        vec![nzcv_unit],
        vec![nzcv_unit],
        4,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    let fpcr_unit = builder.unit("fpcr.storage".into(), 32, RegisterUnitKind::FloatingControl);
    builder.view(
        "fpcr".into(),
        FLOAT_CONTROL,
        vec![fpcr_unit],
        vec![fpcr_unit],
        32,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    let fpsr_unit = builder.unit("fpsr.storage".into(), 32, RegisterUnitKind::FloatingControl);
    builder.view(
        "fpsr".into(),
        FLOAT_CONTROL,
        vec![fpsr_unit],
        vec![fpsr_unit],
        32,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    let pc_unit = builder.unit(
        "pc.storage".into(),
        64,
        RegisterUnitKind::InstructionPointer,
    );
    builder.view(
        "pc".into(),
        INSTRUCTION_POINTER,
        vec![pc_unit],
        vec![pc_unit],
        64,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );

    let all_units = builder.unit_ids();
    let common_fixed = vec![sp_unit, zero_unit, fpcr_unit, fpsr_unit, pc_unit];
    let mut aapcs_callee = Vec::with_capacity(19);
    aapcs_callee.extend_from_slice(&x_units[19..=29]);
    aapcs_callee.extend(vector_units[8..16].iter().map(|(low, _)| *low));
    let aapcs_caller = complement(&all_units, &common_fixed, &aapcs_callee);
    // Darwin and Windows ARM64 both reserve `x18` as the platform/TEB register.
    let x18 = x_units[18];
    let darwin_fixed = vec![x18, sp_unit, zero_unit, fpcr_unit, fpsr_unit, pc_unit];
    let darwin_caller = complement(&all_units, &darwin_fixed, &aapcs_callee);
    let arg_views = vec![
        view_x(0),
        view_x(1),
        view_x(2),
        view_x(3),
        view_x(4),
        view_x(5),
        view_x(6),
        view_x(7),
    ];
    let conventions = vec![
        PreservationConvention {
            name: "aapcs64".into(),
            argument_views: arg_views.clone(),
            result_views: vec![view_x(0)],
            caller_saved: aapcs_caller,
            callee_saved: aapcs_callee.clone(),
            fixed: common_fixed,
            stack_alignment: 16,
            red_zone_bytes: 0,
        },
        PreservationConvention {
            name: "darwin-aapcs64".into(),
            argument_views: arg_views,
            result_views: vec![view_x(0)],
            caller_saved: darwin_caller,
            callee_saved: aapcs_callee,
            fixed: darwin_fixed,
            stack_alignment: 16,
            red_zone_bytes: 0,
        },
    ];
    macro_rules! r {
        ($a:expr => $b:expr => $c:expr) => {
            reservation_overlay($a, $b, $c)
        };
    }
    let reservations = vec![
        r!("aarch64.stack-pointer" => ReservationReason::StackPointer => vec![sp_unit]),
        r!("aarch64.zero-register" => ReservationReason::Architectural => vec![zero_unit]),
        r!("aarch64.instruction-pointer" => ReservationReason::Architectural => vec![pc_unit]),
        r!("aarch64.frame-pointer" => ReservationReason::FramePointer => vec![x_units[29]]),
        r!(crate::AARCH64_PLATFORM_RESERVATION_OVERLAY => ReservationReason::Platform => vec![x18]),
        r!("omega.aarch64.dispatch" => ReservationReason::Dispatch => vec![x_units[27]]),
        r!("omega.aarch64.metering" => ReservationReason::Metering => vec![x_units[28]]),
    ];
    builder.finish(Architecture::Aarch64, conventions, reservations)
}

pub fn validated_aarch64_physical_register_model() -> &'static ValidatedPhysicalRegisterModel {
    static CANONICAL: std::sync::OnceLock<ValidatedPhysicalRegisterModel> =
        std::sync::OnceLock::new();
    CANONICAL.get_or_init(|| {
        validate_physical_register_model(build_aarch64_physical_register_model()).unwrap_or_else(
            |error| panic!("canonical aarch64 physical register model must validate: {error}"),
        )
    })
}

pub fn canonical_aarch64_physical_register_model_identity() -> PhysicalRegisterModelIdentity {
    validated_aarch64_physical_register_model().identity()
}
