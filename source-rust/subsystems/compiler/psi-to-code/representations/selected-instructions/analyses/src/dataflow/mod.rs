// Selected-instruction dataflow analyses: backward liveness, live ranges,
// pre-allocation machine effects, allocated callee-saved register-write
// witnesses, and tied-register component queries.
//
// Each child module owns one analysis over `SelectedInstructionPlan` (or, for
// `register_writes`, a selected plan paired with assigned register homes).
// `early_clobber_operands_compatible` lives here because both liveness and
// live-range validation enforce the same operand-aliasing rule for early-def
// instructions.

// Scope boundary: this module computes and validates read-only facts over
// selected instructions. It never rewrites instructions or allocates homes;
// callers in stages 06 and 07 consume the sealed plans to drive rewrites and
// register allocation.

#[path = "live_ranges/live_ranges.rs"]
pub mod live_ranges;
#[path = "liveness/liveness.rs"]
pub mod liveness;
#[path = "machine_effects/machine_effects.rs"]
pub mod machine_effects;
pub mod register_writes;
pub(crate) mod tied_registers;

/// An early-written result needs storage distinct from all unrelated inputs.
/// Two read-only positions can read the same register. A tied input also
/// supplies the output home, so it cannot share an unrelated input.
fn early_clobber_operands_compatible<T>(
    operands: &[T],
    tied_input: Option<u16>,
    fields: impl Fn(
        &T,
    ) -> (
        u16,
        selected_instructions::VirtualRegisterId,
        register_model::RegisterOperandAccess,
        register_model::RegisterClassId,
    ),
) -> bool {
    operands.iter().enumerate().all(|(index, operand)| {
        let (position, register, access, class) = fields(operand);
        operands[..index].iter().all(|prior| {
            let (other_position, other_register, other_access, other_class) = fields(prior);
            position != other_position
                && (register != other_register
                    || (access == register_model::RegisterOperandAccess::Use
                        && other_access == access
                        && other_class == class
                        && tied_input != Some(position)
                        && tied_input != Some(other_position)))
        })
    })
}
