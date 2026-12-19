//! The source call and executable authenticated together by the Psi publisher.
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// We pair an authenticated source invocation site with the exact
// `TerminalExecutionView` that Stage 07 published for it, gated behind the
// zero-sized `PublicationIssuer` capability in `issuer.rs`. Because external
// crates cannot construct `PublicationIssuer`, receiving a
// `PublishedSourceFreeInvocation` proves the call metadata and executable view
// were issued together. When an evaluator later reconciles an evaluation
// receipt, `require_site` and `require_source_free_site` compare every
// coordinate of the site and fail closed on any mismatch.

// Scope boundary: `SourceFreeInvocationSite` and `CheckedSourceCall` carry
// only symbol handles and machine/operation IDs so additive side-table callers
// do not retain `FrozenTypedTrees` or `ExpressionHandle` across evaluation.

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

    pub fn require_source_free_site(
        &self,
        current: &SourceFreeInvocationSite,
    ) -> Result<(), String> {
        if self.is_source_free()
            && self.entry == current.entry
            && self.machine == current.machine
            && self.requester == current.requester
            && self.caller == current.caller
            && self.emitted == current.emitted
            && self.template == current.template
        {
            Ok(())
        } else {
            Err("evaluation receipt belongs to another source invocation".into())
        }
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

/// Source-free invocation site metadata for additive side-table callers that
/// authenticate and publish generated invocations without `FrozenTypedTrees` or
/// `ExpressionHandle`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SourceFreeInvocationSite {
    pub entry: MachineId,
    pub machine: SymbolHandle,
    pub requester: SymbolHandle,
    pub caller: SymbolHandle,
    pub emitted: Option<(MachineId, InvocationSite)>, // Present when the invocation maps to a specific emitted machine and call site.
    pub template: Option<SymbolHandle>, // Originating generic machine template when `machine` is a specialization.
}

/// Published source-free invocation pairing authenticated call metadata with
/// its executable Psi program view.
pub struct PublishedSourceFreeInvocation<'a> {
    site: SourceFreeInvocationSite,
    program: PublishedInvocationProgram<'a>,
}

impl<'a> PublishedSourceFreeInvocation<'a> {
    pub const fn site(&self) -> &SourceFreeInvocationSite {
        &self.site
    }

    pub fn into_parts(self) -> (SourceFreeInvocationSite, PublishedInvocationProgram<'a>) {
        (self.site, self.program)
    }

    /// Convert an authenticated source-free invocation into a source-free
    /// [`CheckedSourceCall`] and its executable view for evaluation accounting.
    pub fn into_checked_parts(self) -> (CheckedSourceCall, PublishedInvocationProgram<'a>) {
        let call = CheckedSourceCall {
            entry: self.site.entry,
            requester: self.site.requester,
            machine: self.site.machine,
            caller: self.site.caller,
            emitted: self.site.emitted,
            template: self.site.template,
        };
        (call, self.program)
    }
}

impl SourceFreeInvocationSite {
    pub const fn entry(&self) -> MachineId {
        self.entry
    }

    pub const fn machine(&self) -> SymbolHandle {
        self.machine
    }

    pub const fn requester(&self) -> SymbolHandle {
        self.requester
    }

    pub const fn caller(&self) -> SymbolHandle {
        self.caller
    }

    pub const fn machine_template(&self) -> Option<SymbolHandle> {
        self.template
    }

    pub const fn emitted_site(&self) -> Option<(MachineId, InvocationSite)> {
        self.emitted
    }

    pub fn require_site(&self, current: &Self) -> Result<(), String> {
        if self == current {
            Ok(())
        } else {
            Err("evaluation receipt belongs to another source invocation".into())
        }
    }

    pub fn issue<'a>(
        self,
        _: PublicationIssuer,
        program: PublishedInvocationProgram<'a>,
    ) -> PublishedSourceFreeInvocation<'a> {
        PublishedSourceFreeInvocation {
            site: self,
            program,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::OperationId;

    fn test_symbol(index: u32) -> SymbolHandle {
        SymbolHandle::from_parts(index, 1)
    }

    #[test]
    fn source_free_invocation_site_checks_identity_and_fails_closed_on_mismatch() {
        let entry = MachineId::new(1).expect("nonzero machine id");
        let operation = OperationId::new(4).expect("nonzero operation id");
        let site = SourceFreeInvocationSite {
            entry,
            machine: test_symbol(10),
            requester: test_symbol(20),
            caller: test_symbol(30),
            emitted: Some((entry, InvocationSite::Operation(operation))),
            template: Some(test_symbol(40)),
        };

        assert_eq!(site.entry(), entry);
        assert_eq!(site.machine(), test_symbol(10));
        assert_eq!(site.requester(), test_symbol(20));
        assert_eq!(site.caller(), test_symbol(30));
        assert_eq!(
            site.emitted_site(),
            Some((entry, InvocationSite::Operation(operation)))
        );
        assert_eq!(site.machine_template(), Some(test_symbol(40)));
        assert!(site.require_site(&site).is_ok());

        let mut mismatched = site;
        mismatched.machine = test_symbol(11);
        assert!(site.require_site(&mismatched).is_err());

        let checked = CheckedSourceCall {
            entry: site.entry,
            requester: site.requester,
            machine: site.machine,
            caller: site.caller,
            emitted: site.emitted,
            template: site.template,
        };
        assert!(checked.is_source_free());
        assert!(checked.require_source_free_site(&site).is_ok());
        assert!(checked.require_source_free_site(&mismatched).is_err());
    }
}
