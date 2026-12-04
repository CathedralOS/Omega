//! Target semantics, register effects and size declarations for selected forms.

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct MissingRegister;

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
