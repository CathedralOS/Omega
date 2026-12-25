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

#[derive(Debug, Clone, Copy)]
pub(crate) struct UnitRange {
    start: u16,
    len: u16,
}

impl UnitRange {
    #[inline]
    pub(crate) const fn from_parts(start: u16, len: u16) -> Self {
        Self { start, len }
    }

    #[inline]
    pub(crate) fn slice(
        self,
        units: &[register_model::RegisterUnitId],
    ) -> &[register_model::RegisterUnitId] {
        let start = self.start as usize;
        &units[start..start + self.len as usize]
    }
}

pub(crate) struct FormEffectUnits {
    pub(crate) rsp_view: register_model::RegisterViewId,
    units: std::sync::Arc<[register_model::RegisterUnitId]>,
    pub(crate) condition_flags: UnitRange,
    pub(crate) control_flags: UnitRange,
    pub(crate) rflags: UnitRange,
    pub(crate) rip: UnitRange,
    pub(crate) rsp: UnitRange,
    pub(crate) mxcsr: UnitRange,
    pub(crate) rsp_rip: UnitRange,
    pub(crate) rsp_mxcsr: UnitRange,
    pub(crate) rflags_rsp: UnitRange,
    pub(crate) rsp_control_flags: UnitRange,
    pub(crate) rax_cond_flags: UnitRange,
    pub(crate) wide_compare_exchange_clobbers: UnitRange,
    pub(crate) xmm3_cond_flags: UnitRange,
    pub(crate) xmm3_xmm4_cond_flags: UnitRange,
    pub(crate) xmm4_xmm5: UnitRange,
    pub(crate) xmm4_xmm5_cond_flags: UnitRange,
    pub(crate) xmm3_xmm4_xmm5: UnitRange,
    pub(crate) hosted_exit_clobbers: UnitRange,
    pub(crate) hosted_io_clobbers: UnitRange,
    pub(crate) port_write_clobbers: UnitRange,
    pub(crate) interrupt_cpu_check_clobbers: UnitRange,
    pub(crate) interrupt_task_commit_clobbers: UnitRange,
    pub(crate) interrupt_table_pub_clobbers: UnitRange,
}

impl FormEffectUnits {
    #[inline]
    pub(crate) fn slice(&self, range: UnitRange) -> &[register_model::RegisterUnitId] {
        range.slice(&self.units)
    }
}

pub(crate) fn cached_units() -> &'static FormEffectUnits {
    static UNITS: std::sync::OnceLock<FormEffectUnits> = std::sync::OnceLock::new();
    UNITS.get_or_init(|| {
        let mut pool = Vec::new();
        let mut push_units = |names: &[&str]| {
            let source = crate::register_model::units_of(names);
            let start = u16::try_from(pool.len()).expect("x86-64 unit pool start fits in u16");
            let len = u16::try_from(source.len()).expect("x86-64 unit pool len fits in u16");
            pool.extend_from_slice(&source);
            UnitRange::from_parts(start, len)
        };
        let condition_flags = push_units(&["condition_flags"]);
        let control_flags = push_units(&["control_flags"]);
        let rflags = push_units(&["rflags"]);
        let rip = push_units(&["rip"]);
        let rsp = push_units(&["rsp"]);
        let mxcsr = push_units(&["mxcsr"]);
        let rsp_rip = push_units(&["rsp", "rip"]);
        let rsp_mxcsr = push_units(&["rsp", "mxcsr"]);
        let rflags_rsp = push_units(&["rflags", "rsp"]);
        let rsp_control_flags = push_units(&["rsp", "control_flags"]);
        let rax_cond_flags = push_units(&["rax", "condition_flags"]);
        let wide_compare_exchange_clobbers = push_units(&["rax", "rdx", "condition_flags"]);
        let xmm3_cond_flags = push_units(&["xmm3", "condition_flags"]);
        let xmm3_xmm4_cond_flags = push_units(&["xmm3", "xmm4", "condition_flags"]);
        let xmm4_xmm5 = push_units(&["xmm4", "xmm5"]);
        let xmm4_xmm5_cond_flags = push_units(&["xmm4", "xmm5", "condition_flags"]);
        let xmm3_xmm4_xmm5 = push_units(&["xmm3", "xmm4", "xmm5"]);
        let hosted_exit_clobbers = push_units(&["rax", "rdi", "rcx", "r11", "rflags"]);
        let hosted_io_clobbers = push_units(&["rax", "rdi", "rsi", "rdx", "rcx", "r11", "rflags"]);
        let port_write_clobbers = push_units(&["rax", "rdx", "r10", "r11"]);
        let interrupt_cpu_check_clobbers = push_units(&["r9", "r10", "r11", "condition_flags"]);
        let interrupt_task_commit_clobbers = push_units(&[
            "rax",
            "rdx",
            "r8",
            "r9",
            "r10",
            "r11",
            "condition_flags",
            "control_flags",
        ]);
        let interrupt_table_pub_clobbers = push_units(&["rax"]);
        FormEffectUnits {
            rsp_view: crate::register_model::view_of("rsp").id,
            units: std::sync::Arc::from(pool),
            condition_flags,
            control_flags,
            rflags,
            rip,
            rsp,
            mxcsr,
            rsp_rip,
            rsp_mxcsr,
            rflags_rsp,
            rsp_control_flags,
            rax_cond_flags,
            wide_compare_exchange_clobbers,
            xmm3_cond_flags,
            xmm3_xmm4_cond_flags,
            xmm4_xmm5,
            xmm4_xmm5_cond_flags,
            xmm3_xmm4_xmm5,
            hosted_exit_clobbers,
            hosted_io_clobbers,
            port_write_clobbers,
            interrupt_cpu_check_clobbers,
            interrupt_task_commit_clobbers,
            interrupt_table_pub_clobbers,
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
