//! The source call and executable authenticated together by the Psi publisher.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We pair an authenticated source invocation site with the exact
// `TerminalExecutionView` that Stage 07 published for it, gated behind the
// zero-sized `PublicationIssuer` capability in `issuer.rs`. Because external
// crates cannot construct `PublicationIssuer`, receiving a
// `PublishedInvocationProgram` proves the executable view was issued by Stage 07.

// Scope boundary: `CheckedSourceCall` carries only symbol handles and
// machine/operation IDs so additive side-table callers do not retain
// `FrozenTypedTrees` or `ExpressionHandle` across evaluation.

#[path = "issuer/issuer.rs"]
pub mod issuer;

use crate::issuer::PublicationIssuer;
use semantic_vocabulary::{InvocationSite, MachineId};
use symbols::SymbolHandle;

#[derive(Debug, Clone)]
pub struct CheckedSourceCall {
    entry: MachineId,
    requester: SymbolHandle,
    machine: SymbolHandle,
    caller: SymbolHandle,
    emitted: Option<(MachineId, InvocationSite)>,
    template: Option<SymbolHandle>,
}

impl CheckedSourceCall {
    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub const fn is_source_free(&self) -> bool {
        true
    }

    pub const fn requester(&self) -> SymbolHandle {
        self.requester
    }
    pub const fn caller(&self) -> SymbolHandle {
        self.caller
    }
    pub const fn machine(&self) -> SymbolHandle {
        self.machine
    }
    pub const fn machine_template(&self) -> Option<SymbolHandle> {
        self.template
    }
    pub const fn emitted_site(&self) -> Option<(MachineId, InvocationSite)> {
        self.emitted
    }
}

/// The publisher lends the exact execution view its source records describe.
#[derive(Clone, Copy)]
pub struct PublishedInvocationProgram<'a>(terminal_codec::TerminalExecutionView<'a>);

impl<'a> PublishedInvocationProgram<'a> {
    pub fn new(_: PublicationIssuer, program: terminal_codec::TerminalExecutionView<'a>) -> Self {
        Self(program)
    }

    pub const fn view(self) -> terminal_codec::TerminalExecutionView<'a> {
        self.0
    }
}
