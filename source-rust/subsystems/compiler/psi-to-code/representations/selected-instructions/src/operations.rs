// Target-selected instruction forms, atomic access forms, ABI call contracts,
// and virtual-register operand values.
//
// `instructions` defines `SelectedInstruction` and `SelectedInstructionKind`;
// `atomic` defines indivisible native `AtomicForm` widths, operations, and
// operand counts; `calls` defines ordinary, dynamic, tail, and normalized
// foreign call contracts and frame storage slots; and `values` defines
// `VirtualRegister` declarations and `SelectedOperand` uses.

pub(crate) mod atomic;
pub mod calls;
#[path = "operations/instructions/instructions.rs"]
pub mod instructions;
pub mod values;
