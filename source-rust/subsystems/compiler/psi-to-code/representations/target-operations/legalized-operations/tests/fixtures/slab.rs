//! Editable inputs for hand-written tests. Only finished slabs enter the compiler.
use super::{TerminalPsiProvenance, operations};
use operations::{
    LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
    LegalizedScalarParameter, LegalizedScalarTerminator, LegalizedSlab,
    LegalizedStructuralContract, LegalizedValueDefinition,
};
use semantic_vocabulary::{BlockId, MachineId, StructuralTypeId};

#[derive(Clone, Debug)]
pub(crate) struct FunctionFixture {
    pub machine: MachineId,
    pub attachment: Option<StructuralTypeId>,
    pub provenance: TerminalPsiProvenance,
    pub call_plan: calling_conventions::CallPlan,
    pub parameters: Vec<LegalizedScalarParameter>,
    pub structural: Option<LegalizedStructuralContract>,
    pub entry_block: BlockId,
    pub blocks: Vec<BlockFixture>,
}

#[derive(Clone, Debug)]
pub(crate) struct BlockFixture {
    pub id: BlockId,
    pub parameters: Vec<LegalizedValueDefinition>,
    pub structural_parameters: std::sync::Arc<[terminal_psi::StructuralParameterDeclaration]>,
    pub instructions: Vec<LegalizedScalarInstruction>,
    pub terminator: LegalizedScalarTerminator,
}

impl FunctionFixture {
    pub(crate) fn write(self, slab: &mut LegalizedSlab) -> LegalizedScalarFunction {
        let blocks = self
            .blocks
            .into_iter()
            .map(|block| {
                for instruction in block.instructions {
                    slab.push_owned(instruction);
                }
                slab.finish_block();
                LegalizedScalarBlock {
                    id: block.id,
                    parameters: block.parameters,
                    structural_parameters: block.structural_parameters,
                    terminator: block.terminator,
                }
            })
            .collect();
        LegalizedScalarFunction {
            machine: self.machine,
            attachment: self.attachment,
            provenance: self.provenance,
            call_plan: self.call_plan,
            parameters: self.parameters,
            structural: self.structural,
            entry_block: self.entry_block,
            blocks,
        }
    }
}
