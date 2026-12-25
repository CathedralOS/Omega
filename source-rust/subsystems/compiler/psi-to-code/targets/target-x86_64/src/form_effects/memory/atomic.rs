// Declares machine effects, implicit `rax`/flag clobbers, and retry control
// flow for x86-64 atomic memory operations.

use selected_instructions::AtomicForm;
use selected_instructions::AtomicOperation;
use selected_instructions::MachineEncodedControlEffect;
use selected_instructions::MachineEncodedEffects;
use selected_instructions::MachineEncodedMemoryEffect;
use selected_instructions::MachineEncodedTrapBehavior;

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
    let mut effects = MachineEncodedEffects {
        memory: MachineEncodedMemoryEffect::AtomicPointerV1 {
            pointer_operand: 0,
            form,
        },
        trap: MachineEncodedTrapBehavior::MayArchitecturalFaultV1,
        implicit_unit_clobbers: if form.width == selected_instructions::AtomicWidth::Bits128 {
            cached.slice(cached.wide_compare_exchange_clobbers).to_vec()
        } else if clobbers_rax {
            cached.slice(cached.rax_cond_flags).to_vec()
        } else if writes_rflags(form.operation) {
            cached.slice(cached.condition_flags).to_vec()
        } else {
            Vec::new()
        },
        ..MachineEncodedEffects::fallthrough_v1(
            (0..form.input_count()).collect(),
            form.output_operands().collect(),
        )
    };
    if form.operation.is_bitwise_fetch() {
        effects.control = MachineEncodedControlEffect::AtomicRetryUntilCommitV1;
    }
    effects
}
