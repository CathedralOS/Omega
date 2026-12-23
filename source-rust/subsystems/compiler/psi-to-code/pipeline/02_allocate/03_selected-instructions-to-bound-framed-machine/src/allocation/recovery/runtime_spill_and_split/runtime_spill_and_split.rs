// We coordinate the runtime register-pressure recovery rewrites replayed during
// home assignment:
// - `cold_call_split`: isolates live ranges around conditional calls and pressure peaks.
// - `runtime_rematerialization`: regenerates pure constants, frame addresses,
//   and proven read-only loads directly before their uses instead of spilling.
// - `runtime_spill`: inserts stack-slot spill stores and reloads while
//   preserving live physical units and coalescing compatible spill slots.
// - `runtime_split`: inserts register-to-register copies around fixed-register
//   definitions or uses to free constrained physical views.

// Handwritten x86-64 and AArch64 recovery unit tests live in `tests.rs` and
// cross-case matrices live in `matrix_tests.rs`.

#[cfg(test)]
mod matrix_tests;
#[cfg(test)]
mod tests;

pub(crate) mod cold_call_split;
pub(crate) mod runtime_rematerialization;

#[path = "runtime_spill/runtime_spill.rs"]
pub(crate) mod runtime_spill;

#[path = "runtime_split/runtime_split.rs"]
pub(crate) mod runtime_split;

// Spill and split recovery can put a new instruction between an argument
// move and its fixed register use. Record only the uses recovery redirected.
// Apply after register insertion, when both origins are available.
#[derive(Default)]
struct ForeignInputs(Vec<ForeignInput>);

struct ForeignInput {
    ordinal: u32,
    operand: u16,
    previous: selected_instructions::VirtualRegisterId,
    replacement: selected_instructions::VirtualRegisterId,
}

impl ForeignInputs {
    fn rebind(
        &mut self,
        kind: selected_instructions::SelectedInstructionKind,
        operand: &mut selected_instructions::SelectedOperand,
        replacement: selected_instructions::VirtualRegisterId,
    ) {
        if let selected_instructions::SelectedInstructionKind::NormalizedForeignCall {
            ordinal,
            ..
        } = kind
        {
            self.0.push(ForeignInput {
                ordinal,
                operand: operand.operand,
                previous: operand.virtual_register,
                replacement,
            });
        }
        operand.virtual_register = replacement;
    }

    fn apply(self, function: &mut selected_instructions::SelectedFunction) -> Option<()> {
        use selected_instructions::VirtualRegisterOrigin;
        use selected_instructions::calls::constraints::foreign_argument_registers;
        use selected_instructions::calls::normalized_foreign::ScalarArgumentTransport;

        for update in self.0 {
            let record = function
                .normalized_foreign_calls
                .get(update.ordinal as usize)?;
            let registers = foreign_argument_registers(&record.call);
            let Some(&(native, _)) = registers.get(usize::from(update.operand)) else {
                // A result operand carries no input transport.
                continue;
            };
            let Some((slot, argument)) = record
                .call
                .scalar_arguments
                .iter()
                .enumerate()
                .find(|(_, argument)| argument.parameter_index as usize == native)
            else {
                // A structural argument shares the call operand roster.
                continue;
            };
            let producer = |id| {
                let register = function.virtual_register(id)?;
                let VirtualRegisterOrigin::InstructionResult {
                    instruction,
                    source_value,
                } = register.origin
                else {
                    return None;
                };
                (source_value == argument.source_value()
                    && register.scalar_type == argument.scalar_type())
                .then_some(ScalarArgumentTransport::Register(instruction))
            };
            let previous = producer(update.previous)?;
            let replacement = producer(update.replacement)?;
            if record.transport.scalar_arguments.get(slot)? != &previous {
                return None;
            }
            function.normalized_foreign_calls[update.ordinal as usize]
                .transport
                .scalar_arguments[slot] = replacement;
        }
        Some(())
    }
}
