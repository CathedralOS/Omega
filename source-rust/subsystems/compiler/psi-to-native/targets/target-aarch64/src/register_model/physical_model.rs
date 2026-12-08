use calling_conventions::MachineRegister;
use register_model::{
    PhysicalModelBuilder, PhysicalRegisterModel, PhysicalRegisterModelIdentity,
    PreservationConvention, RegisterClassId, RegisterUnitId, RegisterUnitKind, RegisterViewId,
    RegisterWriteSemantics, ReservationReason, ValidatedPhysicalRegisterModel, complement,
    reservation_overlay, sorted_units, validate_physical_register_model, view_ids,
};
use std::collections::BTreeMap;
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

pub fn aarch64_fixed_register_view(
    model: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
) -> Option<RegisterViewId> {
    if model.identity() != canonical_aarch64_physical_register_model_identity() {
        return None;
    }
    let name = match register {
        MachineRegister::Aarch64X(index @ 0..=30) => format!("x{index}"),
        MachineRegister::Aarch64V(index @ 0..=31) => format!("d{index}"),
        _ => return None,
    };
    model.model().view_named(&name).map(|view| view.id)
}

pub fn aarch64_fixed_vector128_register_view(
    model: &ValidatedPhysicalRegisterModel,
    register: MachineRegister,
) -> Option<RegisterViewId> {
    if model.identity() != canonical_aarch64_physical_register_model_identity() {
        return None;
    }
    let name = match register {
        MachineRegister::Aarch64V(index @ 0..=31) => format!("q{index}"),
        _ => return None,
    };
    model.model().view_named(&name).map(|view| view.id)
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
    let mut named_units = BTreeMap::<String, RegisterUnitId>::new();
    let mut named_views = BTreeMap::<String, RegisterViewId>::new();
    for index in 0..31 {
        let x = format!("x{index}");
        let w = format!("w{index}");
        let unit = builder.unit(format!("{x}.storage"), 64, RegisterUnitKind::IntegerLane);
        let x_view = builder.view(
            x.clone(),
            GPR64,
            vec![unit],
            vec![unit],
            64,
            RegisterWriteSemantics::ExactView,
            true,
        );
        let w_view = builder.view(
            w.clone(),
            GPR32,
            vec![unit],
            vec![unit],
            32,
            RegisterWriteSemantics::ZeroExtendsWithinUnit,
            true,
        );
        named_units.insert(x.clone(), unit);
        named_views.extend([(x, x_view), (w, w_view)]);
    }
    let sp_unit = builder.unit("sp.storage".into(), 64, RegisterUnitKind::StackPointer);
    let sp_view = builder.view(
        "sp".into(),
        STACK64,
        vec![sp_unit],
        vec![sp_unit],
        64,
        RegisterWriteSemantics::ExactView,
        false,
    );
    let wsp_view = builder.view(
        "wsp".into(),
        STACK32,
        vec![sp_unit],
        vec![sp_unit],
        32,
        RegisterWriteSemantics::ZeroExtendsWithinUnit,
        false,
    );
    named_views.extend([("sp".into(), sp_view), ("wsp".into(), wsp_view)]);

    let zero_unit = builder.unit("zero.storage".into(), 64, RegisterUnitKind::Zero);
    let xzr_view = builder.view(
        "xzr".into(),
        ZERO,
        vec![zero_unit],
        vec![zero_unit],
        64,
        RegisterWriteSemantics::Discards,
        false,
    );
    let wzr_view = builder.view(
        "wzr".into(),
        ZERO,
        vec![zero_unit],
        vec![zero_unit],
        32,
        RegisterWriteSemantics::Discards,
        false,
    );
    named_views.extend([("xzr".into(), xzr_view), ("wzr".into(), wzr_view)]);

    let mut vector_units = Vec::new();
    for index in 0..32 {
        let low = builder.unit(
            format!("v{index}.bits0_63"),
            64,
            RegisterUnitKind::VectorLane,
        );
        let high = builder.unit(
            format!("v{index}.bits64_127"),
            64,
            RegisterUnitKind::VectorLane,
        );
        let q = format!("q{index}");
        let d = format!("d{index}");
        let s = format!("s{index}");
        let q_view = builder.view(
            q.clone(),
            VECTOR128,
            vec![low, high],
            vec![low, high],
            128,
            RegisterWriteSemantics::ExactView,
            true,
        );
        let d_view = builder.view(
            d.clone(),
            FLOAT64,
            vec![low],
            vec![low, high],
            64,
            RegisterWriteSemantics::InstructionDefined,
            true,
        );
        let s_view = builder.view(
            s.clone(),
            FLOAT32,
            vec![low],
            vec![low],
            32,
            RegisterWriteSemantics::InstructionDefined,
            true,
        );
        named_views.extend([(q, q_view), (d, d_view), (s, s_view)]);
        vector_units.push((low, high));
    }
    let nzcv_unit = builder.unit("nzcv.storage".into(), 4, RegisterUnitKind::Flags);
    let nzcv_view = builder.view(
        "nzcv".into(),
        FLAGS,
        vec![nzcv_unit],
        vec![nzcv_unit],
        4,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    named_views.insert("nzcv".into(), nzcv_view);
    let fpcr_unit = builder.unit("fpcr.storage".into(), 32, RegisterUnitKind::FloatingControl);
    let fpcr_view = builder.view(
        "fpcr".into(),
        FLOAT_CONTROL,
        vec![fpcr_unit],
        vec![fpcr_unit],
        32,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    named_views.insert("fpcr".into(), fpcr_view);
    let fpsr_unit = builder.unit("fpsr.storage".into(), 32, RegisterUnitKind::FloatingControl);
    let fpsr_view = builder.view(
        "fpsr".into(),
        FLOAT_CONTROL,
        vec![fpsr_unit],
        vec![fpsr_unit],
        32,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    named_views.insert("fpsr".into(), fpsr_view);
    let pc_unit = builder.unit(
        "pc.storage".into(),
        64,
        RegisterUnitKind::InstructionPointer,
    );
    let pc_view = builder.view(
        "pc".into(),
        INSTRUCTION_POINTER,
        vec![pc_unit],
        vec![pc_unit],
        64,
        RegisterWriteSemantics::InstructionDefined,
        false,
    );
    named_views.insert("pc".into(), pc_view);

    let all_units = builder.unit_ids();
    let common_fixed = sorted_units([sp_unit, zero_unit, fpcr_unit, fpsr_unit, pc_unit]);
    let aapcs_callee = sorted_units(
        (19..=29)
            .map(|index| named_units[&format!("x{index}")])
            .chain(vector_units[8..16].iter().map(|(low, _)| *low)),
    );
    let aapcs_caller = complement(&all_units, &common_fixed, &aapcs_callee);
    let x18 = named_units["x18"];
    let darwin_fixed = sorted_units(common_fixed.iter().copied().chain([x18]));
    let darwin_caller = complement(&all_units, &darwin_fixed, &aapcs_callee);
    let conventions = vec![
        PreservationConvention {
            name: "aapcs64".into(),
            argument_views: view_ids(
                &named_views,
                &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"],
            ),
            result_views: view_ids(&named_views, &["x0"]),
            caller_saved: aapcs_caller.clone(),
            callee_saved: aapcs_callee.clone(),
            fixed: common_fixed.clone(),
            stack_alignment: 16,
            red_zone_bytes: 0,
        },
        PreservationConvention {
            name: "darwin-aapcs64".into(),
            argument_views: view_ids(
                &named_views,
                &["x0", "x1", "x2", "x3", "x4", "x5", "x6", "x7"],
            ),
            result_views: view_ids(&named_views, &["x0"]),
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
        r!("aarch64.frame-pointer" => ReservationReason::FramePointer => vec![named_units["x29"]]),
        r!(crate::AARCH64_PLATFORM_RESERVATION_OVERLAY => ReservationReason::Platform => vec![x18]),
        r!("omega.aarch64.dispatch" => ReservationReason::Dispatch => vec![named_units["x27"]]),
        r!("omega.aarch64.metering" => ReservationReason::Metering => vec![named_units["x28"]]),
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
