// Declares machine effects, implicit `rax`/flag clobbers, and retry control
// flow for x86-64 atomic memory operations.

use selected_instructions::{AtomicForm, AtomicOperation, AtomicWidth, MachineEncodedEffects};

pub const fn writes_rflags(operation: AtomicOperation) -> bool {
    !matches!(operation, AtomicOperation::Load | AtomicOperation::Store)
}

pub fn effects(form: AtomicForm) -> MachineEncodedEffects {
    let cached = super::cached_units();
    // 128-bit CAS (`lock cmpxchg16b`) clobbers the wide register pair; narrower
    // CAS and bitwise fetch loops (`cmpxchg` retry) clobber `rax` + condition
    // flags; plain atomic loads and stores leave `rflags` untouched.
    let clobbers_rax = matches!(
        form.operation,
        AtomicOperation::CompareExchange | AtomicOperation::CompareExchangeOnce
    ) || form.operation.is_bitwise_fetch();
    let clobbers = if form.width == AtomicWidth::Bits128 {
        cached.slice(cached.wide_compare_exchange_clobbers).to_vec()
    } else if clobbers_rax {
        cached.slice(cached.rax_cond_flags).to_vec()
    } else if writes_rflags(form.operation) {
        cached.slice(cached.condition_flags).to_vec()
    } else {
        Vec::new()
    };
    MachineEncodedEffects::atomic_access_v1(form, form.operation.is_bitwise_fetch(), clobbers)
}
