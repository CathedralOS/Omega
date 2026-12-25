// Per-form x86-64 semantics, register-unit effects, and byte-size declarations.
//
// Each submodule owns one specialized form family (privileged register access,
// port I/O, fences, atomics, hosted syscalls, saturating/trapping integer math,
// IEEE float arithmetic, and table-dispatch calls). `cached_units` resolves the
// recurring `RegisterUnitId` slices once into a `OnceLock` so catalog building
// and effect queries avoid repeated string lookups against the physical model.

// Scope boundary: this module supplies individual form declarations and helper
// predicates; `machine_effects` assembles them into the full `MachineEffectCatalog`.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MissingRegister;

pub(crate) struct FormEffectUnits {
    pub(crate) rsp_view: register_model::RegisterViewId,
    pub(crate) condition_flags: Box<[register_model::RegisterUnitId]>,
    pub(crate) control_flags: Box<[register_model::RegisterUnitId]>,
    pub(crate) rflags: Box<[register_model::RegisterUnitId]>,
    pub(crate) rip: Box<[register_model::RegisterUnitId]>,
    pub(crate) rsp: Box<[register_model::RegisterUnitId]>,
    pub(crate) mxcsr: Box<[register_model::RegisterUnitId]>,
    pub(crate) rsp_rip: Box<[register_model::RegisterUnitId]>,
    pub(crate) rsp_mxcsr: Box<[register_model::RegisterUnitId]>,
    pub(crate) rflags_rsp: Box<[register_model::RegisterUnitId]>,
    pub(crate) rsp_control_flags: Box<[register_model::RegisterUnitId]>,
    pub(crate) rax_cond_flags: Box<[register_model::RegisterUnitId]>,
    pub(crate) wide_compare_exchange_clobbers: Box<[register_model::RegisterUnitId]>,
    pub(crate) xmm3_cond_flags: Box<[register_model::RegisterUnitId]>,
    pub(crate) xmm3_xmm4_cond_flags: Box<[register_model::RegisterUnitId]>,
    pub(crate) xmm4_xmm5: Box<[register_model::RegisterUnitId]>,
    pub(crate) xmm4_xmm5_cond_flags: Box<[register_model::RegisterUnitId]>,
    pub(crate) xmm3_xmm4_xmm5: Box<[register_model::RegisterUnitId]>,
    pub(crate) hosted_exit_clobbers: Box<[register_model::RegisterUnitId]>,
    pub(crate) hosted_io_clobbers: Box<[register_model::RegisterUnitId]>,
    pub(crate) port_write_clobbers: Box<[register_model::RegisterUnitId]>,
    pub(crate) interrupt_cpu_check_clobbers: Box<[register_model::RegisterUnitId]>,
    pub(crate) interrupt_task_commit_clobbers: Box<[register_model::RegisterUnitId]>,
    pub(crate) interrupt_table_pub_clobbers: Box<[register_model::RegisterUnitId]>,
}

pub(crate) fn cached_units() -> &'static FormEffectUnits {
    static CACHE: std::sync::OnceLock<FormEffectUnits> = std::sync::OnceLock::new();
    CACHE.get_or_init(|| {
        let unit_slice = |names: &[&str]| crate::register_model::units_of(names).into_boxed_slice();
        FormEffectUnits {
            rsp_view: crate::register_model::view_of("rsp").id,
            condition_flags: unit_slice(&["condition_flags"]),
            control_flags: unit_slice(&["control_flags"]),
            rflags: unit_slice(&["rflags"]),
            rip: unit_slice(&["rip"]),
            rsp: unit_slice(&["rsp"]),
            mxcsr: unit_slice(&["mxcsr"]),
            rsp_rip: unit_slice(&["rsp", "rip"]),
            rsp_mxcsr: unit_slice(&["rsp", "mxcsr"]),
            rflags_rsp: unit_slice(&["rflags", "rsp"]),
            rsp_control_flags: unit_slice(&["rsp", "control_flags"]),
            rax_cond_flags: unit_slice(&["rax", "condition_flags"]),
            wide_compare_exchange_clobbers: unit_slice(&["rax", "rdx", "condition_flags"]),
            xmm3_cond_flags: unit_slice(&["xmm3", "condition_flags"]),
            xmm3_xmm4_cond_flags: unit_slice(&["xmm3", "xmm4", "condition_flags"]),
            xmm4_xmm5: unit_slice(&["xmm4", "xmm5"]),
            xmm4_xmm5_cond_flags: unit_slice(&["xmm4", "xmm5", "condition_flags"]),
            xmm3_xmm4_xmm5: unit_slice(&["xmm3", "xmm4", "xmm5"]),
            hosted_exit_clobbers: unit_slice(&["rax", "rdi", "rcx", "r11", "rflags"]),
            hosted_io_clobbers: unit_slice(&["rax", "rdi", "rsi", "rdx", "rcx", "r11", "rflags"]),
            port_write_clobbers: unit_slice(&["rax", "rdx", "r10", "r11"]),
            interrupt_cpu_check_clobbers: unit_slice(&["r9", "r10", "r11", "condition_flags"]),
            interrupt_task_commit_clobbers: unit_slice(&[
                "rax",
                "rdx",
                "r8",
                "r9",
                "r10",
                "r11",
                "condition_flags",
                "control_flags",
            ]),
            interrupt_table_pub_clobbers: unit_slice(&["rax"]),
        }
    })
}

#[path = "memory/atomic.rs"]
pub mod atomic;
#[path = "memory/atomic_fence.rs"]
pub mod atomic_fence;
pub mod crash;
#[path = "arithmetic/float_result_policy.rs"]
pub mod float_result_policy;
#[path = "arithmetic/floating_control.rs"]
pub mod floating_control;
#[path = "hosted/hosted_exit_process.rs"]
pub mod hosted_exit_process;
#[path = "hosted/hosted_write_byte.rs"]
pub mod hosted_write_byte;
#[path = "arithmetic/ieee_float_arithmetic.rs"]
pub mod ieee_float_arithmetic;
pub mod installed_interrupt;
#[path = "memory/memory_fence.rs"]
pub mod memory_fence;
pub mod normalized_foreign_call;
pub mod port_write;
pub mod register_access;
#[path = "arithmetic/saturating_forms.rs"]
pub mod saturating_forms;
pub mod table_call;
#[path = "arithmetic/trapping_forms.rs"]
pub mod trapping_forms;
