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
            cached.wide_compare_exchange_clobbers.to_vec()
        } else if clobbers_rax {
            cached.rax_cond_flags.to_vec()
        } else if writes_rflags(form.operation) {
            cached.condition_flags.to_vec()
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
