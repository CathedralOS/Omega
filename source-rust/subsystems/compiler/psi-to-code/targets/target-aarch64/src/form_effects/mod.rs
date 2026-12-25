//! Target semantics, register effects and size declarations for selected forms.

// We resolve and cache every sorted `RegisterUnitId` slice once in a process-wide
// `OnceLock<FormEffectUnits>` from the canonical AArch64 physical register model.
// Each per-form submodule (`atomic`, `trapping_forms`, `hosted_*`, `register_access`,
// etc.) reads from this cache instead of repeating name lookups or re-sorting unit
// sets on every catalog build. This file also owns the shared A64 12-bit shifted
// immediate encoding (`add_sub_immediate_field`) and canonical page-step counting
// (`address_word_count`) that bound multi-word displacement sequences across forms.

// We only declare static per-form register, memory, trap, and size contracts here.
// Emitting A64 machine words belongs to `isa-aarch64`, and decoding emitted bytes
// back to verify those contracts belongs to `crate::inspection`.

use register_model::{RegisterUnitId, RegisterViewId};
use std::sync::OnceLock;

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
    pub(crate) fn slice(self, units: &[RegisterUnitId]) -> &[RegisterUnitId] {
        let start = self.start as usize;
        &units[start..start + self.len as usize]
    }
}

pub(crate) struct FormEffectUnits {
    pub sp_view: RegisterViewId,
    units: std::sync::Arc<[RegisterUnitId]>,
    // Every range below is sorted and deduplicated by `RegisterUnitId`.
    pub pc_units: UnitRange,
    pub sp_pc_units: UnitRange,
    pub sp_fpcr_units: UnitRange,
    pub fpcr_units: UnitRange,
    pub nzcv_units: UnitRange,
    pub floating_control_clobbers: UnitRange,
    pub float_policy_trapping_clobbers: UnitRange,
    pub float_policy_saturating_clobbers: UnitRange,
    pub ieee_float_clobbers: UnitRange,
    pub reg_access_read_clobbers: UnitRange,
    pub reg_access_write_clobbers: UnitRange,
    pub hosted_exit_linux_clobbers: UnitRange,
    pub hosted_exit_macos_clobbers: UnitRange,
    pub hosted_write_linux_clobbers: UnitRange,
    pub hosted_write_macos_clobbers: UnitRange,
    pub atomic_retry_clobbers: UnitRange,
    pub atomic_retry_compare_clobbers: UnitRange,
    pub atomic_compare_clobbers: UnitRange,
}

impl FormEffectUnits {
    #[inline]
    pub(crate) fn slice(&self, range: UnitRange) -> &[RegisterUnitId] {
        range.slice(&self.units)
    }
}

fn push_sorted_units_for(pool: &mut Vec<RegisterUnitId>, names: &[&str]) -> UnitRange {
    let physical = crate::aarch64_physical_register_model_ref();
    let mut units = Vec::new();
    for &name in names {
        let view = physical
            .view_named(name)
            .unwrap_or_else(|| panic!("canonical AArch64 model declares {name}"));
        units.extend(view.units.iter().copied());
    }
    if !units.is_sorted() {
        units.sort_unstable();
    }
    units.dedup();
    let start = u16::try_from(pool.len()).expect("AArch64 unit pool start fits in u16");
    let len = u16::try_from(units.len()).expect("AArch64 unit pool len fits in u16");
    pool.extend_from_slice(&units);
    UnitRange { start, len }
}

pub(crate) fn cached_units() -> &'static FormEffectUnits {
    static UNITS: OnceLock<FormEffectUnits> = OnceLock::new();
    UNITS.get_or_init(|| {
        let physical = crate::aarch64_physical_register_model_ref();
        let sp_view = physical
            .view_named("sp")
            .expect("canonical AArch64 model declares sp")
            .id;
        let mut pool = Vec::new();
        let pc_units = push_sorted_units_for(&mut pool, &["pc"]);
        let sp_pc_units = push_sorted_units_for(&mut pool, &["sp", "pc"]);
        let sp_fpcr_units = push_sorted_units_for(&mut pool, &["sp", "fpcr"]);
        let fpcr_units = push_sorted_units_for(&mut pool, &["fpcr"]);
        let nzcv_units = push_sorted_units_for(&mut pool, &["nzcv"]);
        let floating_control_clobbers = push_sorted_units_for(&mut pool, &["x9", "x16"]);
        let float_policy_trapping_clobbers = push_sorted_units_for(&mut pool, &["q16", "nzcv"]);
        let float_policy_saturating_clobbers =
            push_sorted_units_for(&mut pool, &["q16", "q17", "nzcv"]);
        let ieee_float_clobbers = push_sorted_units_for(&mut pool, &["q16", "q17", "q18"]);
        let reg_access_read_clobbers = push_sorted_units_for(&mut pool, &["x9", "x15"]);
        let reg_access_write_clobbers =
            push_sorted_units_for(&mut pool, &["x9", "x10", "x11", "x15"]);
        let hosted_exit_linux_clobbers = push_sorted_units_for(&mut pool, &["x0", "x8", "nzcv"]);
        let hosted_exit_macos_clobbers = push_sorted_units_for(&mut pool, &["x0", "x16", "nzcv"]);
        let hosted_write_linux_clobbers =
            push_sorted_units_for(&mut pool, &["x0", "x1", "x2", "x8", "nzcv"]);
        let hosted_write_macos_clobbers =
            push_sorted_units_for(&mut pool, &["x0", "x1", "x2", "x16", "nzcv"]);
        let atomic_retry_clobbers = push_sorted_units_for(&mut pool, &["x16", "x17"]);
        let atomic_retry_compare_clobbers =
            push_sorted_units_for(&mut pool, &["x16", "x17", "nzcv"]);
        let atomic_compare_clobbers = push_sorted_units_for(&mut pool, &["nzcv"]);
        FormEffectUnits {
            sp_view,
            units: std::sync::Arc::from(pool),
            pc_units,
            sp_pc_units,
            sp_fpcr_units,
            fpcr_units,
            nzcv_units,
            floating_control_clobbers,
            float_policy_trapping_clobbers,
            float_policy_saturating_clobbers,
            ieee_float_clobbers,
            reg_access_read_clobbers,
            reg_access_write_clobbers,
            hosted_exit_linux_clobbers,
            hosted_exit_macos_clobbers,
            hosted_write_linux_clobbers,
            hosted_write_macos_clobbers,
            atomic_retry_clobbers,
            atomic_retry_compare_clobbers,
            atomic_compare_clobbers,
        }
    })
}

/// Bits 22..10 of ADD, SUB and CMP immediate, including the shift selector.
/// Prefer the unshifted spelling for zero.
pub const fn add_sub_immediate_field(value: u64) -> Option<u16> {
    if value <= 4095 {
        Some(value as u16)
    } else if value <= 4095 << 12 && value.is_multiple_of(4096) {
        Some(0x1000 | (value >> 12) as u16)
    } else {
        None
    }
}

// Counts the canonical A64 ADD-immediate words needed to add `amount` to a base
// register: as many 4095-page (shifted << 12) steps as needed, plus one final
// unshifted remainder word when `amount` is zero or not 4096-byte aligned.
pub const fn address_word_count(amount: u64) -> u64 {
    let pages = (amount >> 12).div_ceil(4095);
    if amount & 4095 != 0 || amount == 0 {
        pages + 1
    } else {
        pages
    }
}

/// Canonical word count for `destination = base + amount` when
/// `destination != 31 && destination != base`. Below 16 MiB this uses 1-2
/// immediate `add` steps; from 16 MiB through `u32::MAX` it uses `movz` (plus
/// `movk` when the low 16 bits are nonzero) followed by extended-register `add`.
pub const fn non_aliasing_address_word_count(amount: u64) -> u64 {
    if amount <= 0x00ff_ffff {
        address_word_count(amount)
    } else if amount <= u32::MAX as u64 {
        if amount & 0xffff == 0 { 2 } else { 3 }
    } else {
        address_word_count(amount)
    }
}

/// Canonical word count for `destination = base +/- (pages << 12)` when
/// `destination != 31 && destination != base`.
pub const fn non_aliasing_page_step_word_count(pages: u64) -> u64 {
    if pages == 0 {
        0
    } else if pages <= 4095 {
        1
    } else if pages <= (u32::MAX as u64) >> 12 {
        if pages & 0xf == 0 { 2 } else { 3 }
    } else {
        pages.div_ceil(4095)
    }
}

pub const MAX_ADDRESS_BYTES: u16 = (address_word_count(u32::MAX as u64) * 4) as u16;
pub const MAX_FPCR_SEQUENCE_BYTES: u16 =
    ((non_aliasing_page_step_word_count((u32::MAX as u64) >> 12) + 5) * 4) as u16;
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
#[path = "memory/memory_fence.rs"]
pub mod memory_fence;
pub mod register_access;
pub mod table_call;
#[path = "arithmetic/trapping_forms.rs"]
pub mod trapping_forms;

pub const MAX_STORE64_BYTES: u16 =
    ((non_aliasing_page_step_word_count((u32::MAX as u64) >> 12) + 1) * 4) as u16;
