// Support module defining physical operand register-unit footprints and instruction-qualified dependency reads.

use register_model::{
    RegisterClassId, RegisterOperandAccess, RegisterUnitId, RegisterUnitList, RegisterViewId,
    RegisterWriteSemantics,
};
use selected_instructions::{SelectedInstructionId, VirtualRegisterId};

// A fused branch has no selected operands of its own, so we qualify its read
// dependency by `source_instruction` rather than overloading branch operand zero.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct QualifiedPhysicalRead {
    pub source_instruction: SelectedInstructionId,
    pub operand: u16,
    pub virtual_register: VirtualRegisterId,
    pub class: RegisterClassId,
    pub view: RegisterViewId,
    pub units: Vec<RegisterUnitId>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PhysicalOperandFootprint {
    pub operand: u16,
    pub virtual_register: VirtualRegisterId,
    pub class: RegisterClassId,
    pub view: RegisterViewId,
    pub access: RegisterOperandAccess,
    pub storage_units: RegisterUnitList,
    pub read_units: RegisterUnitList,
    pub write_units: RegisterUnitList,
    pub write_semantics: Option<RegisterWriteSemantics>,
}

const _: () = assert!(std::mem::size_of::<PhysicalOperandFootprint>() <= 24);
