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

pub(crate) struct FormEffectUnits {
    pub sp_view: RegisterViewId,
    // Every slice below is sorted and deduplicated by `RegisterUnitId`.
    pub pc_units: Box<[RegisterUnitId]>,
    pub sp_pc_units: Box<[RegisterUnitId]>,
    pub sp_fpcr_units: Box<[RegisterUnitId]>,
    pub fpcr_units: Box<[RegisterUnitId]>,
    pub nzcv_units: Box<[RegisterUnitId]>,
    pub floating_control_clobbers: Box<[RegisterUnitId]>,
    pub float_policy_trapping_clobbers: Box<[RegisterUnitId]>,
    pub float_policy_saturating_clobbers: Box<[RegisterUnitId]>,
    pub ieee_float_clobbers: Box<[RegisterUnitId]>,
    pub reg_access_read_clobbers: Box<[RegisterUnitId]>,
    pub reg_access_write_clobbers: Box<[RegisterUnitId]>,
    pub hosted_exit_linux_clobbers: Box<[RegisterUnitId]>,
    pub hosted_exit_macos_clobbers: Box<[RegisterUnitId]>,
    pub hosted_write_linux_clobbers: Box<[RegisterUnitId]>,
    pub hosted_write_macos_clobbers: Box<[RegisterUnitId]>,
    pub atomic_retry_clobbers: Box<[RegisterUnitId]>,
    pub atomic_retry_compare_clobbers: Box<[RegisterUnitId]>,
    pub atomic_compare_clobbers: Box<[RegisterUnitId]>,
}

fn sorted_units_for(names: &[&str]) -> Box<[RegisterUnitId]> {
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
    units.into_boxed_slice()
}

pub(crate) fn cached_units() -> &'static FormEffectUnits {
    static CACHE: OnceLock<FormEffectUnits> = OnceLock::new();
    CACHE.get_or_init(|| {
        let physical = crate::aarch64_physical_register_model_ref();
        let sp_view = physical
            .view_named("sp")
            .expect("canonical AArch64 model declares sp")
            .id;
        FormEffectUnits {
            sp_view,
            pc_units: sorted_units_for(&["pc"]),
            sp_pc_units: sorted_units_for(&["sp", "pc"]),
            sp_fpcr_units: sorted_units_for(&["sp", "fpcr"]),
            fpcr_units: sorted_units_for(&["fpcr"]),
            nzcv_units: sorted_units_for(&["nzcv"]),
            floating_control_clobbers: sorted_units_for(&["x9", "x16"]),
            float_policy_trapping_clobbers: sorted_units_for(&["q16", "nzcv"]),
            float_policy_saturating_clobbers: sorted_units_for(&["q16", "q17", "nzcv"]),
            ieee_float_clobbers: sorted_units_for(&["q16", "q17", "q18"]),
            reg_access_read_clobbers: sorted_units_for(&["x9", "x15"]),
            reg_access_write_clobbers: sorted_units_for(&["x9", "x10", "x11", "x15"]),
            hosted_exit_linux_clobbers: sorted_units_for(&["x0", "x8", "nzcv"]),
            hosted_exit_macos_clobbers: sorted_units_for(&["x0", "x16", "nzcv"]),
            hosted_write_linux_clobbers: sorted_units_for(&["x0", "x1", "x2", "x8", "nzcv"]),
            hosted_write_macos_clobbers: sorted_units_for(&["x0", "x1", "x2", "x16", "nzcv"]),
            atomic_retry_clobbers: sorted_units_for(&["x16", "x17"]),
            atomic_retry_compare_clobbers: sorted_units_for(&["x16", "x17", "nzcv"]),
            atomic_compare_clobbers: sorted_units_for(&["nzcv"]),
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
