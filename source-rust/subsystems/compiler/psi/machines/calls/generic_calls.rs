// Support module defining adjunct open-nominal call-type correspondence rows for source checking.

//! Source-checking correspondence for an open nominal call. These rows are
//! adjunct checking inputs, never members of a published Terminal module.

use crate::{CallSite, TerminalIdentityIndex};
use semantic_vocabulary::{MachineId, ScalarTerm, StructuralTypeId};

#[derive(Debug, Clone)]
pub struct NominalConstArgument {
    pub parameter: u32,
    pub actual: ScalarTerm,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum CallTypePosition {
    Parameter(u32),
    Result,
}

/// Both sides are oriented by machine: actual belongs to the caller,
/// expected belongs to the callee, including when a value returns.
#[derive(Debug, Clone)]
pub struct NominalCallType {
    pub caller: MachineId,
    pub site: CallSite,
    pub callee: MachineId,
    pub position: CallTypePosition,
    pub actual: StructuralTypeId,
    pub expected: StructuralTypeId,
    pub actual_constructor: StructuralTypeId,
    pub expected_constructor: StructuralTypeId,
    pub declaration: TerminalIdentityIndex,
    pub actual_application: TerminalIdentityIndex,
    pub expected_application: TerminalIdentityIndex,
    pub const_arguments: Vec<NominalConstArgument>,
    pub same_family_transport: bool,
}

impl NominalCallType {
    pub const fn key(&self) -> (MachineId, CallSite, CallTypePosition) {
        (self.caller, self.site, self.position)
    }
}
