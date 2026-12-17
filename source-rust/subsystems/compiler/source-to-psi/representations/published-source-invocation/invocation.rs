//! The source call and executable authenticated together by the Psi publisher.
#![forbid(unsafe_code)]

#[path = "issuer/issuer.rs"]
pub mod issuer;

use crate::issuer::PublicationIssuer;
use semantic_vocabulary::{InvocationSite, MachineId};
#[cfg(feature = "legacy-typed-trees")]
use std::sync::Arc;
use symbols::SymbolHandle;
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::{ProductSourceIdentity, source_state};

/// Source facts captured for a generated invocation and its accepted lowering.
#[cfg(feature = "legacy-typed-trees")]
pub struct SourceInvocationSite<'a> {
    pub source: &'a Arc<source_state::FrozenTypedTrees>,
    pub entry: MachineId,
    pub request_source: &'a Arc<source_state::TypedTrees>,
    pub machine: symbols::SymbolHandle,
    pub requester: symbols::SymbolHandle,
    pub call: source_state::expression::ExpressionHandle,
}

#[cfg(feature = "legacy-typed-trees")]
#[derive(Debug, Clone)]
struct LegacyCheckedCallOrigin {
    source: ProductSourceIdentity,
    call: source_state::expression::ExpressionHandle,
}

#[derive(Debug, Clone)]
pub struct CheckedSourceCall {
    entry: MachineId,
    #[cfg(feature = "legacy-typed-trees")]
    legacy: Option<LegacyCheckedCallOrigin>,
    #[cfg(feature = "legacy-typed-trees")]
    request: std::sync::Weak<source_state::TypedTrees>,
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
        #[cfg(feature = "legacy-typed-trees")]
        {
            self.legacy.is_none()
        }
        #[cfg(not(feature = "legacy-typed-trees"))]
        {
            true
        }
    }

    #[cfg(feature = "legacy-typed-trees")]
    pub const fn requesting_source(&self) -> &std::sync::Weak<source_state::TypedTrees> {
        &self.request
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

    #[cfg(feature = "legacy-typed-trees")]
    pub fn require_site(&self, current: &SourceInvocationSite<'_>) -> Result<(), String> {
        let Some(legacy) = &self.legacy else {
            return Err("evaluation receipt belongs to another source invocation".into());
        };
        if self.entry == current.entry
            && self.requester == current.requester
            && self.machine == current.machine
            && legacy.call == current.call
            && legacy.source.is_for(current.source)
            && std::ptr::eq(self.request.as_ptr(), Arc::as_ptr(current.request_source))
        {
            Ok(())
        } else {
            Err("evaluation receipt belongs to another source invocation".into())
        }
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

/// Keep the checked call paired with its executable until accounting verifies admission.
#[cfg(feature = "legacy-typed-trees")]
pub struct PublishedSourceInvocation<'a> {
    call: CheckedSourceCall,
    program: PublishedInvocationProgram<'a>,
}

#[cfg(feature = "legacy-typed-trees")]
impl<'a> PublishedSourceInvocation<'a> {
    pub fn into_parts(self) -> (CheckedSourceCall, PublishedInvocationProgram<'a>) {
        (self.call, self.program)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl SourceInvocationSite<'_> {
    pub fn issue<'a>(
        &self,
        _: PublicationIssuer,
        program: PublishedInvocationProgram<'a>,
        caller: SymbolHandle,
        call_site: Option<(MachineId, InvocationSite)>,
        template: Option<SymbolHandle>,
    ) -> PublishedSourceInvocation<'a> {
        let call = CheckedSourceCall {
            entry: self.entry,
            legacy: Some(LegacyCheckedCallOrigin {
                source: ProductSourceIdentity::new(self.source),
                call: self.call,
            }),
            request: Arc::downgrade(self.request_source),
            requester: self.requester,
            machine: self.machine,
            caller,
            emitted: call_site,
            template,
        };
        PublishedSourceInvocation { call, program }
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
    pub emitted: Option<(MachineId, InvocationSite)>,
    pub template: Option<SymbolHandle>,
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
            #[cfg(feature = "legacy-typed-trees")]
            legacy: None,
            #[cfg(feature = "legacy-typed-trees")]
            request: std::sync::Weak::new(),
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
            #[cfg(feature = "legacy-typed-trees")]
            legacy: None,
            #[cfg(feature = "legacy-typed-trees")]
            request: std::sync::Weak::new(),
            requester: site.requester,
            machine: site.machine,
            caller: site.caller,
            emitted: site.emitted,
            template: site.template,
        };
        assert!(checked.is_source_free());
        assert!(checked.require_source_free_site(&site).is_ok());
        assert!(checked.require_source_free_site(&mismatched).is_err());

        #[cfg(feature = "legacy-typed-trees")]
        {
            // A source-free call must fail closed if checked against a legacy TypedTrees site.
            let frozen = Arc::new(source_state::FrozenTypedTrees::default());
            let request_trees = Arc::new(source_state::TypedTrees::default());
            let legacy_site = SourceInvocationSite {
                source: &frozen,
                entry,
                request_source: &request_trees,
                machine: site.machine,
                requester: site.requester,
                call: source_state::expression::ExpressionHandle::default(),
            };
            assert!(checked.require_site(&legacy_site).is_err());
        }
    }
}
