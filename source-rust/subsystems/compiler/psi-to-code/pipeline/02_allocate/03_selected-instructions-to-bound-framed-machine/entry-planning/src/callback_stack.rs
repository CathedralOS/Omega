// Plan stack demand over the retained physical bodies before encoding.
use function_identity::MachineFunctionIdentity;
pub use machine_code::callback_stack::Error as CallbackStackError;
use machine_code::callback_stack::{self, CallbackStackBody};
use machine_code::physical_stack::{PhysicalStackProgram, StackDemand};
use semantic_vocabulary::MachineId;

pub struct CallbackStackEntry<'a> {
    pub identity: MachineFunctionIdentity,
    pub program: &'a PhysicalStackProgram,
    pub bridge: Option<(u32, u32)>,
}

pub fn derive_callback_stack<'a>(
    root: &'a PhysicalStackProgram,
    cohort_member: Option<MachineId>,
    private: impl Iterator<Item = CallbackStackEntry<'a>>,
) -> Result<StackDemand, CallbackStackError> {
    let roster = private.collect::<Vec<_>>();
    callback_stack::derive(
        describe(root, 0),
        cohort_member,
        &roster,
        |row| row.identity,
        |row| {
            let cost = row
                .bridge
                .map_or(0, |(frame, bias)| u64::from(frame) + u64::from(bias));
            describe(row.program, cost)
        },
    )
}

fn describe(program: &PhysicalStackProgram, entry_cost: u64) -> CallbackStackBody<'_> {
    let entry = program.entry;
    let callback_count: usize = program
        .functions
        .iter()
        .flat_map(|function| &function.foreign_calls)
        .map(|call| call.invoked_callbacks.len())
        .sum();
    let mut callbacks = Vec::with_capacity(callback_count);
    if callback_count > 0 {
        for function in &program.functions {
            for call in &function.foreign_calls {
                callbacks.extend_from_slice(&call.invoked_callbacks);
            }
        }
    }
    CallbackStackBody {
        program,
        entry,
        callbacks,
        entry_cost,
    }
}
