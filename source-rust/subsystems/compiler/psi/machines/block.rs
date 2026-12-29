// Support module defining basic blocks and optional assembly-level exit constraints on their terminators.

use crate::{
    ErasedProofFormal, Operation, StructuralParameterDeclaration, Terminator, ValueDeclaration,
};
use semantic_vocabulary::BlockId;

/// A physical requirement on this block's ordinary Psi exit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AssemblyExitConstraint {
    /// No instruction or register setup may implement this edge.
    Adjacent {
        target: BlockId,
        /// Each register holds the scalar argument at the same position on this edge.
        registers: crate::ThinList<crate::AsmRegisterView>,
    },
    /// At return the named register view holds exactly the returned SSA value.
    ScalarReturn(crate::AsmRegisterView),
    /// Non-returning hardware privilege exit (`iretq` / `sysretq`) of an
    /// exact-control hardware-entry `asm machine` with its modeled hardware
    /// arrival frame (`IdtNoErrorCode`, `IdtErrorCode`, or `Syscall`).
    HardwareEntryExit(crate::AssemblyHardwareEntry),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub id: BlockId, // 1-based; checked machines place block `n` at index `n - 1`.
    pub parameters: crate::SlabRange<ValueDeclaration>, // Runtime SSA scalar arguments bound on entry.
    pub erased_scalar_formals: crate::ThinList<ValueDeclaration>, // Proof-only scalar formals; never materialized at runtime.
    pub erased_proof_formals: crate::ThinList<ErasedProofFormal>, // Proof-only witness formals; erased before codegen.
    pub structural_parameters: crate::SlabRange<StructuralParameterDeclaration>,
    pub operations: crate::SlabRange<Operation>,
    pub terminator: Terminator,
    pub assembly_exit: Option<AssemblyExitConstraint>, // Present only for exact-control `asm` blocks constraining how `terminator` lowers.
}

impl Block {
    pub fn plain(id: BlockId, parameters: Vec<ValueDeclaration>, terminator: Terminator) -> Self {
        Self {
            id,
            parameters: parameters.into(),
            erased_scalar_formals: crate::ThinList::new(),
            erased_proof_formals: crate::ThinList::new(),
            structural_parameters: Default::default(),
            operations: Default::default(),
            terminator,
            assembly_exit: None,
        }
    }
}
