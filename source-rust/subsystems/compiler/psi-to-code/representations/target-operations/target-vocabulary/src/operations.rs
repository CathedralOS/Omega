// Entry point for the target-operation record vocabulary: integer arithmetic
// policies (`arithmetic`), sum-payload dispatch slots (`case_slots`), descriptor
// read guards (`descriptor_input`), leaf operation records (`operation_records`),
// legalized scalar and call operands (`scalar_operands`), durable storage homes
// and ABI parameter locations (`storage`), and target value/expression trees
// (`values`).

// Scope boundary: these submodules define passive value, operand, storage, and
// policy records only. Control-flow graphs, basic-block schedules, and instruction
// selection live outside `target-vocabulary`.

pub mod arithmetic;
pub mod case_slots;
pub(crate) mod descriptor_input;
pub mod operation_records;
pub mod scalar_operands;
pub mod storage;
pub mod values;
