//! Target semantics, register effects and size declarations for selected forms.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MissingRegister;

pub const fn address_word_count(amount: u64) -> u64 {
    let pages = (amount >> 12).div_ceil(4095);
    if amount & 4095 != 0 || amount == 0 {
        pages + 1
    } else {
        pages
    }
}
pub const MAX_ADDRESS_BYTES: u16 = (address_word_count(u32::MAX as u64) * 4) as u16;
pub const MAX_FPCR_SEQUENCE_BYTES: u16 =
    ((address_word_count(u32::MAX as u64 & !4095) + 5) * 4) as u16;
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
#[path = "hosted/hosted_read_byte.rs"]
pub mod hosted_read_byte;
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

pub const MAX_STORE64_BYTES: u16 = ((address_word_count(u32::MAX as u64 & !4095) + 1) * 4) as u16;
