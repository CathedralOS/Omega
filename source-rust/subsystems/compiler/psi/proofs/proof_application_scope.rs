// Arena-backed `ProofApplicationScope` tracking proof declarations, callable headers, call graphs, and recursive components.

use crate::{CheckedMachineDeclaration, TerminalIdentityIndex};
use arena::Arena;
use proof_applications::{ProofApplicationPlan, ProofApplications, ProofCallGraph};

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct ProofDeclarationId(pub u32); // 1-based index into `ProofApplicationScope::declarations`; 0 is the absent sentinel.

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum ProofScopeDeclaration {
    #[default]
    Missing,
    Nominal(TerminalIdentityIndex),
    Callable(CheckedMachineDeclaration),
    Operator(crate::BoundaryOperatorRequirement),
    Unavailable(std::sync::Arc<str>),
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub enum ProofCallableAssociation {
    #[default]
    Missing,
    Callable {
        declaration: ProofDeclarationId,
        callable: crate::TargetMachineCallable,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ProofCallableHeader {
    pub declaration: ProofDeclarationId,
    pub callable: Result<TerminalIdentityIndex, std::sync::Arc<str>>,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub product_eligible: bool,
    pub supplies_checked_body: bool,
    pub type_parameter_count: usize,
    pub compiler_evaluation: Result<
        semantic_vocabulary::compiler_evaluation::CompilerEvaluationDeclaration,
        std::sync::Arc<str>,
    >,
    pub synchronous_invocations:
        Result<Vec<DeclaredSynchronousBoundaryTarget>, std::sync::Arc<str>>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct DeclaredSynchronousBoundaryTarget {
    pub declaration: TerminalIdentityIndex,
    pub package: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub application: Option<TerminalIdentityIndex>,
}

impl Default for ProofCallableHeader {
    fn default() -> Self {
        Self {
            declaration: ProofDeclarationId::default(),
            callable: Err("checked callable header is absent".into()),
            package: None,
            product_eligible: false,
            supplies_checked_body: false,
            type_parameter_count: 0,
            compiler_evaluation: Err("checked compiler-evaluation facts are absent".into()),
            synchronous_invocations: Err("checked synchronous invocation facts are absent".into()),
        }
    }
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofApplicationScope {
    pub declarations: Arena<ProofScopeDeclaration>,
    pub callable_headers: Arena<ProofCallableHeader>,
    pub callables: Arena<ProofCallableAssociation>,
    pub plan: ProofApplicationPlan<ProofDeclarationId>,
    pub calls: ProofCallGraph<ProofDeclarationId>,
    pub recursive_components: Arena<ProofCheckedRecursiveComponent>,
    pub recursive_members: Arena<ProofDeclarationId>,
    pub recursive_calls: Arena<ProofCheckedRecursiveCall>,
    pub pending_evaluation_conditions: Arena<ProofDeclarationId>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofCheckedRecursiveComponent {
    pub members: arena::HandleSpan<ProofDeclarationId>,
    pub calls: arena::HandleSpan<ProofCheckedRecursiveCall>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct ProofCheckedRecursiveCall {
    pub caller: ProofDeclarationId,
    pub call_ordinal: u32,
    pub callee: ProofDeclarationId,
}

impl ProofApplicationScope {
    pub fn callable_declaration(
        &self,
        callable: crate::TargetMachineCallable,
    ) -> Option<ProofDeclarationId> {
        self.callables
            .storage_slice()
            .iter()
            .find_map(|row| match row {
                ProofCallableAssociation::Callable {
                    declaration,
                    callable: emitted,
                } if *emitted == callable => Some(*declaration),
                ProofCallableAssociation::Missing | ProofCallableAssociation::Callable { .. } => {
                    None
                }
            })
    }

    pub fn applications(
        &self,
    ) -> ProofApplications<'_, ProofDeclarationId, ProofCallGraph<ProofDeclarationId>> {
        ProofApplications::new(&self.plan, &self.calls)
    }

    pub fn declaration(&self, identity: ProofDeclarationId) -> Option<&ProofScopeDeclaration> {
        // IDs are 1-based so `ProofDeclarationId(0)` maps to `None` via `checked_sub(1)`.
        let position = usize::try_from(identity.0.checked_sub(1)?).ok()?;
        self.declarations.storage_slice().get(position)
    }
}
