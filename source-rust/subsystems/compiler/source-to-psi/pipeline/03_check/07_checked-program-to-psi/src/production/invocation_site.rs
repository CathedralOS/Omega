//! Authenticate the generated caller and its emitted site before issuing a receipt input.
#[cfg(feature = "legacy-typed-trees")]
use crate::AcceptedTerminalSource;
use crate::ProducedTerminalProgram;
use published_source_invocation::issuer::PUBLICATION;
use published_source_invocation::{
    PublishedInvocationProgram, PublishedSourceFreeInvocation, SourceFreeInvocationSite,
};
#[cfg(feature = "legacy-typed-trees")]
use published_source_invocation::{PublishedSourceInvocation, SourceInvocationSite};
use semantic_vocabulary::{InvocationSite, MachineId};
use symbols::SymbolHandle;
use terminal_psi::TerminalModule;
#[cfg(feature = "legacy-typed-trees")]
use typed_trees::source_state;

/// Whether an emitted invocation calls a concrete machine directly or through a
/// selected trait requirement contract.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvocationCallKindSummary {
    DirectMachine,
    RequirementContract {
        expected_contract_callable_identity: String,
    },
}

/// Source-free summary of the call payload at a generated invocation site.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvocationSiteCallSummary {
    Emitted {
        expected_body_callable_identity: String,
        call_kind: InvocationCallKindSummary,
    },
    Description {
        is_declaration_description: bool,
        target_matches_machine: bool,
    },
}

/// Source-free summary of a generated caller's invocation site, decoupling
/// Stage 07 invocation authentication from direct `FrozenTypedTrees` expression
/// and statement table reads.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InvocationSiteSourceSummary {
    pub entry: MachineId,
    pub call: InvocationSiteCallSummary,
}

/// Source context for authenticating a generated invocation site without
/// walking `FrozenTypedTrees` directly.
pub trait InvocationSiteSourceContext {
    fn summarize_invocation(
        &self,
        caller_symbol: SymbolHandle,
        has_emitted_invocation: bool,
    ) -> Result<InvocationSiteSourceSummary, String>;
}

/// Fail-closed [`InvocationSiteSourceContext`] for source-free publications
/// that carry no invocation-site metadata.
#[derive(Debug, Default, Clone, Copy)]
pub struct SourceFreeInvocationSiteContext;

impl InvocationSiteSourceContext for SourceFreeInvocationSiteContext {
    fn summarize_invocation(
        &self,
        _caller_symbol: SymbolHandle,
        _has_emitted_invocation: bool,
    ) -> Result<InvocationSiteSourceSummary, String> {
        Err("source invocation metadata is unavailable in source-free context".into())
    }
}

/// Pre-checked [`InvocationSiteSourceContext`] backed by a flat
/// [`InvocationSiteSourceSummary`] rather than `FrozenTypedTrees`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StaticInvocationSiteContext {
    pub expected_caller: SymbolHandle,
    pub summary: InvocationSiteSourceSummary,
}

impl InvocationSiteSourceContext for StaticInvocationSiteContext {
    fn summarize_invocation(
        &self,
        caller_symbol: SymbolHandle,
        _has_emitted_invocation: bool,
    ) -> Result<InvocationSiteSourceSummary, String> {
        if caller_symbol == self.expected_caller {
            Ok(self.summary.clone())
        } else {
            Err("source invocation lost its accepted source/code custody".into())
        }
    }
}

/// Side-table [`InvocationSiteSourceContext`] backed by flat, AST-free caller
/// custody facts and [`InvocationSiteSourceSummary`] (zero `TypedTrees` or
/// `SyntaxTrees`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableInvocationSiteContext {
    pub expected_caller: SymbolHandle,
    pub caller_is_single_state: bool,
    pub return_call_matches_site: bool,
    pub call_is_resolved: bool,
    pub summary: InvocationSiteSourceSummary,
}

impl InvocationSiteSourceContext for SideTableInvocationSiteContext {
    fn summarize_invocation(
        &self,
        caller_symbol: SymbolHandle,
        has_emitted_invocation: bool,
    ) -> Result<InvocationSiteSourceSummary, String> {
        if caller_symbol != self.expected_caller {
            return Err("source invocation lost its accepted source/code custody".into());
        }
        if !self.caller_is_single_state {
            return Err("source invocation lost its unique caller entry".into());
        }
        if !self.return_call_matches_site {
            return Err("source invocation receipt names another call".into());
        }
        if !self.call_is_resolved {
            return Err("source invocation lost its resolved call target".into());
        }
        let kind_matches = matches!(
            (&self.summary.call, has_emitted_invocation),
            (InvocationSiteCallSummary::Emitted { .. }, true)
                | (InvocationSiteCallSummary::Description { .. }, false)
        );
        if !kind_matches {
            return Err("source invocation lost its actual emitted call association".into());
        }
        Ok(self.summary.clone())
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl InvocationSiteSourceContext for SourceInvocationSite<'_> {
    fn summarize_invocation(
        &self,
        caller_symbol: SymbolHandle,
        has_emitted_invocation: bool,
    ) -> Result<InvocationSiteSourceSummary, String> {
        summarize_source_invocation_site(self, caller_symbol, has_emitted_invocation)
    }
}

impl ProducedTerminalProgram {
    pub fn invocation_program(&self) -> PublishedInvocationProgram<'_> {
        PublishedInvocationProgram::new(PUBLICATION, self.view())
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl AcceptedTerminalSource {
    pub fn check_invocation<'a>(
        &self,
        site: &SourceInvocationSite<'_>,
        program: &'a ProducedTerminalProgram,
    ) -> Result<PublishedSourceInvocation<'a>, String> {
        if !std::sync::Arc::ptr_eq(site.source, self.source()) {
            return Err("evaluation receipt has another accepted code owner".into());
        }
        if site.request_source.identity.get() != self.source().identity.get() {
            return Err("source invocation belongs to a different requesting program".into());
        }
        let entry = site.entry;
        let caller = *self
            .closure()
            .elaboration()
            .machines
            .get(entry)
            .ok_or("evaluation receipt lost its actual caller")?;
        if !self.correspondence.entries.contains(&caller)
            || !self.is_invocation()
            || self.source_records() != program.source_records()
            || &self.closure().elaboration().module != program.view().module()
        {
            return Err("evaluation receipt has another accepted code owner".into());
        }
        let mut sites = self.source_call_sites(caller, site.call);
        let call_site = sites.next();
        if sites.next().is_some() {
            return Err("evaluation receipt has multiple sites for its actual call".into());
        }
        check_invocation_with_context(
            site,
            program.view().module(),
            program.evidence().is_some(),
            caller,
            call_site,
        )?;
        let template = self
            .source()
            .machine_instantiation(site.machine)?
            .map(|instantiation| instantiation.template());
        Ok(site.issue(
            PUBLICATION,
            program.invocation_program(),
            caller,
            call_site,
            template,
        ))
    }
}

/// Authenticate and issue a [`PublishedSourceFreeInvocation`] without
/// `FrozenTypedTrees` or `ExpressionHandle`, delegating to
/// [`check_invocation_with_context`].
pub fn issue_source_free_invocation<'a>(
    context: &dyn InvocationSiteSourceContext,
    site: SourceFreeInvocationSite,
    program: &'a ProducedTerminalProgram,
) -> Result<PublishedSourceFreeInvocation<'a>, String> {
    check_invocation_with_context(
        context,
        program.view().module(),
        program.evidence().is_some(),
        site.caller,
        site.emitted,
    )?;
    Ok(site.issue(PUBLICATION, program.invocation_program()))
}

/// Authenticate a generated invocation site against a published [`TerminalModule`]
/// via [`InvocationSiteSourceContext`], without reading `FrozenTypedTrees` directly.
pub fn check_invocation_with_context(
    context: &dyn InvocationSiteSourceContext,
    module: &TerminalModule,
    has_evidence: bool,
    caller_symbol: SymbolHandle,
    call_site: Option<(MachineId, InvocationSite)>,
) -> Result<(), String> {
    if module.identities.invocation_scope().is_none() || !has_evidence {
        return Err("source invocation lost its accepted source/code custody".into());
    }
    let summary = context.summarize_invocation(caller_symbol, call_site.is_some())?;
    check_invocation_with_summary(&summary, module, has_evidence, call_site)
}

/// Authenticate a generated invocation site against a published [`TerminalModule`]
/// using only its source-free [`InvocationSiteSourceSummary`].
pub fn check_invocation_with_summary(
    summary: &InvocationSiteSourceSummary,
    module: &TerminalModule,
    has_evidence: bool,
    call_site: Option<(MachineId, InvocationSite)>,
) -> Result<(), String> {
    if module.identities.invocation_scope().is_none() || !has_evidence {
        return Err("source invocation lost its accepted source/code custody".into());
    }
    if let Some(invocation) = invocation(module, summary.entry, call_site)? {
        let InvocationSiteCallSummary::Emitted {
            expected_body_callable_identity,
            call_kind,
        } = &summary.call
        else {
            return Err("source invocation lost its accepted source/code custody".into());
        };
        let body = module
            .machine(invocation.inputs.callee)
            .ok_or("source invocation lost its actual executable body")?;
        if body
            .declaration
            .as_ref()
            .and_then(|declaration| module.identities.text(declaration.callable))
            != Some(expected_body_callable_identity.as_str())
        {
            return Err("source invocation site names another executable declaration".into());
        }
        match call_kind {
            InvocationCallKindSummary::DirectMachine => {
                if invocation.inputs.required_contract.is_some() {
                    return Err("direct source invocation was replaced by a selected call".into());
                }
            }
            InvocationCallKindSummary::RequirementContract {
                expected_contract_callable_identity,
            } => {
                let contract = invocation
                    .inputs
                    .required_contract
                    .and_then(|required| {
                        module.invocation_machine_contract(invocation.inputs.callee, Some(required))
                    })
                    .ok_or("selected source invocation lost its actual public contract")?;
                if contract
                    .declaration
                    .as_ref()
                    .and_then(|declaration| module.identities.text(declaration.callable))
                    != Some(expected_contract_callable_identity.as_str())
                    || contract.selected_application.is_none()
                {
                    return Err(
                        "selected source invocation changed its exact public application".into(),
                    );
                }
            }
        }
    } else {
        let InvocationSiteCallSummary::Description {
            is_declaration_description,
            target_matches_machine,
        } = summary.call
        else {
            return Err("source invocation lost its actual emitted call association".into());
        };
        if !is_declaration_description {
            return Err("source invocation lost its actual emitted call association".into());
        }
        if !target_matches_machine {
            return Err("source description call selects another declaration".into());
        }
    }
    Ok(())
}

#[cfg(feature = "legacy-typed-trees")]
fn call_node<'a>(
    site: &'a SourceInvocationSite<'_>,
) -> Result<&'a source_state::expression::TableCallExpression, String> {
    if !site.source.expression_table.expression_is_valid(site.call) {
        return Err("source invocation call has another source owner".into());
    }
    site.source
        .expression_table
        .call_node(site.call)
        .ok_or_else(|| "source invocation lost its retained call".into())
}

fn invocation<'module>(
    module: &'module TerminalModule,
    entry: MachineId,
    call_site: Option<(MachineId, InvocationSite)>,
) -> Result<Option<terminal_psi::ModuleInvocation<'module>>, String> {
    let Some((caller, site)) = call_site else {
        return Ok(None);
    };
    if caller != entry {
        return Err("source invocation receipt names another canonical caller".into());
    }
    let invocation = module
        .machine(caller)
        .and_then(|machine| {
            machine
                .module_invocations()
                .find(|invocation| invocation.site == site)
        })
        .ok_or("source invocation receipt lost its exact emitted call site")?;
    Ok(Some(invocation))
}

#[cfg(feature = "legacy-typed-trees")]
fn summarize_source_invocation_site(
    site: &SourceInvocationSite<'_>,
    caller_symbol: SymbolHandle,
    has_emitted_invocation: bool,
) -> Result<InvocationSiteSourceSummary, String> {
    let source = site.source;
    let Some(declared) = source.machine_by_symbol(site.machine) else {
        return Err("source invocation lost its accepted source/code custody".into());
    };
    let Some(caller) = source.machine_by_symbol(caller_symbol) else {
        return Err("source invocation lost its accepted source/code custody".into());
    };
    if !source.symbols.symbols().nodes().is_valid(site.requester)
        || source.symbols.get(caller_symbol).generated_from != site.requester
    {
        return Err("source invocation lost its accepted source/code custody".into());
    }
    let Some([state]) = source.machine_states(caller).as_array() else {
        return Err("source invocation lost its unique caller entry".into());
    };
    let Some(source_state::statement::StatementNode::Transition(transition)) = source
        .statement_table
        .statements(state.statement_nodes)
        .last()
    else {
        return Err("source invocation lost its actual return call".into());
    };
    if !source
        .statement_table
        .transition_target_is_valid(transition.target)
        || !matches!(
            source.statement_table.transition_target(transition.target),
            source_state::statement::TransitionTargetNode::Value(value) if *value == site.call
        )
    {
        return Err("source invocation receipt names another call".into());
    }
    let call = call_node(site)?;
    let source_view = source_state::references::StaticArgumentCall::Expression(site.call, call);
    if source_view.applications().any(|application| {
        !source
            .expression_table
            .static_machine_application_is_valid(application)
    }) {
        return Err("source invocation has a stale application in its retained call".into());
    }
    let lexical_owner = source_view.lexical_owner(source);
    let lexical_owner = if lexical_owner.is_valid() {
        lexical_owner
    } else {
        caller_symbol
    };
    let call_summary = if has_emitted_invocation {
        let expected_body_callable_identity = source
            .machine_callable_identity_text(declared)
            .filter(|identity| !identity.is_empty())
            .ok_or("source invocation body has no complete source callable identity")?;
        let call_kind = match source.source_call_declaration(lexical_owner, source_view)? {
            source_state::callable_signature_shapes::CallableDeclaration::Machine(_) => {
                InvocationCallKindSummary::DirectMachine
            }
            source_state::callable_signature_shapes::CallableDeclaration::Signature(required) => {
                let (owner, _) = source
                    .trait_machine_signature(required.symbol)
                    .ok_or("selected source invocation lost its public source declaration")?;
                let expected_contract_callable_identity =
                    source.trait_requirement_callable_identity_text(owner, required);
                InvocationCallKindSummary::RequirementContract {
                    expected_contract_callable_identity,
                }
            }
        };
        InvocationSiteCallSummary::Emitted {
            expected_body_callable_identity,
            call_kind,
        }
    } else {
        let is_declaration_description =
            source_state::reflection::construction::declaration_query_argument_role(
                source,
                source_view,
            ) == source_state::references::StaticArgumentRole::DeclarationDescription;
        let target_matches_machine = call.target_symbol == site.machine
            || source
                .machine_holding_state(call.target_symbol)
                .is_some_and(|machine| machine.symbol == site.machine);
        InvocationSiteCallSummary::Description {
            is_declaration_description,
            target_matches_machine,
        }
    };
    Ok(InvocationSiteSourceSummary {
        entry: site.entry,
        call: call_summary,
    })
}

#[cfg(test)]
mod tests {
    use super::{
        InvocationCallKindSummary, InvocationSiteCallSummary, InvocationSiteSourceSummary,
        SourceFreeInvocationSiteContext, StaticInvocationSiteContext,
        check_invocation_with_context, check_invocation_with_summary,
    };
    use semantic_vocabulary::{
        BlockId, ContractId, EdgeId, InvocationSite, MachineId, OperationId, TargetMachineCallable,
    };
    use terminal_psi::{
        Block, CheckedMachineDeclaration, NominalDeclarationIdentity, Operation, OperationKind,
        OperationResult, TerminalIdentityTableBuilder, TerminalModule, Terminator,
    };

    fn test_handle(index: u32) -> symbols::SymbolHandle {
        symbols::SymbolHandle::from_parts(index, 1)
    }

    #[test]
    fn check_invocation_with_summary_works_without_frozen_typed_trees() {
        let caller_id = MachineId::new(1).unwrap();
        let callee_id = MachineId::new(2).unwrap();
        let block_id = BlockId::new(1).unwrap();
        let op_id = OperationId::new(1).unwrap();
        let caller_contract_id = ContractId::new(1).unwrap();
        let callee_contract_id = ContractId::new(2).unwrap();
        let edge_id = EdgeId::new(1).unwrap();
        let caller_symbol = test_handle(5);

        let mut identities = TerminalIdentityTableBuilder::for_invocation();
        let callee_machine_id = identities.intern("inv::callee");
        let callee_state_id = identities.intern("inv::callee::start");
        let callee_semantic = identities.intern("inv::callee#semantic");
        let callee_callable = identities.intern("inv::callee#callable");
        let unit_result = identities.intern("unit");

        let mut module = TerminalModule {
            identities: identities.build(),
            entry: Some(TargetMachineCallable::Machine(caller_id)),
            ..TerminalModule::declarations()
        };

        let mut caller = crate::empty_test_machine(caller_id, block_id, caller_contract_id);
        let mut caller_block = Block::plain(
            block_id,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new(),
            },
        );
        caller_block.operations.push(Operation::unsuspended(
            op_id,
            OperationResult::Unit,
            OperationKind::Call {
                callee: callee_id,
                arguments: Vec::new(),
                erased_arguments: Vec::new(),
                erased_proof_arguments: Vec::new(),
                requirement_obligations: Vec::new(),
                crash_continuations: Vec::new(),
            },
        ));
        caller.blocks.push(caller_block);
        module.machines.push(caller);

        let mut callee = crate::empty_test_machine(callee_id, block_id, callee_contract_id);
        callee.contract.declaration = Some(CheckedMachineDeclaration {
            crypto_round: None,
            machine: NominalDeclarationIdentity::new(callee_machine_id),
            state: NominalDeclarationIdentity::new(callee_state_id),
            semantic_declaration: callee_semantic,
            parameter_types: Vec::new(),
            callable: callee_callable,
            result_type: unit_result,
            contract: [0u8; 32],
            published_may_suspend: false,
            published_may_block: false,
            specialization: None,
        });
        callee.blocks.push(Block::plain(
            block_id,
            Vec::new(),
            Terminator::ReturnUnit {
                edge: edge_id,
                cleanup_actions: Vec::new(),
            },
        ));
        module.machines.push(callee);

        let call_site = Some((caller_id, InvocationSite::Operation(op_id)));

        // Fail closed with SourceFreeInvocationSiteContext.
        let err = check_invocation_with_context(
            &SourceFreeInvocationSiteContext,
            &module,
            true,
            caller_symbol,
            call_site,
        )
        .unwrap_err();
        assert!(err.contains("source-free"));

        // Succeed with StaticInvocationSiteContext (zero FrozenTypedTrees).
        let summary = InvocationSiteSourceSummary {
            entry: caller_id,
            call: InvocationSiteCallSummary::Emitted {
                expected_body_callable_identity: "inv::callee#callable".into(),
                call_kind: InvocationCallKindSummary::DirectMachine,
            },
        };
        let static_context = StaticInvocationSiteContext {
            expected_caller: caller_symbol,
            summary,
        };
        check_invocation_with_context(&static_context, &module, true, caller_symbol, call_site)
            .expect("static invocation summary must authenticate without FrozenTypedTrees");

        // Reject mismatched callable identity.
        let bad_summary = InvocationSiteSourceSummary {
            entry: caller_id,
            call: InvocationSiteCallSummary::Emitted {
                expected_body_callable_identity: "inv::other#callable".into(),
                call_kind: InvocationCallKindSummary::DirectMachine,
            },
        };
        assert!(check_invocation_with_summary(&bad_summary, &module, true, call_site).is_err());

        // Description-only call succeeds when role & target match.
        let desc_summary = InvocationSiteSourceSummary {
            entry: caller_id,
            call: InvocationSiteCallSummary::Description {
                is_declaration_description: true,
                target_matches_machine: true,
            },
        };
        check_invocation_with_summary(&desc_summary, &module, true, None)
            .expect("description summary must authenticate without FrozenTypedTrees");
    }

    #[test]
    fn side_table_invocation_site_context_validates_and_fails_closed() {
        use super::{InvocationSiteSourceContext, SideTableInvocationSiteContext};

        let caller_symbol = test_handle(5);
        let caller_id = MachineId::new(1).unwrap();
        let summary = InvocationSiteSourceSummary {
            entry: caller_id,
            call: InvocationSiteCallSummary::Emitted {
                expected_body_callable_identity: "inv::callee#callable".into(),
                call_kind: InvocationCallKindSummary::DirectMachine,
            },
        };

        let valid_context = SideTableInvocationSiteContext {
            expected_caller: caller_symbol,
            caller_is_single_state: true,
            return_call_matches_site: true,
            call_is_resolved: true,
            summary: summary.clone(),
        };
        assert_eq!(
            valid_context
                .summarize_invocation(caller_symbol, true)
                .expect("resolved side-table invocation site must pass"),
            summary
        );

        // Negative twin 1: unresolved call expression fails closed.
        let unresolved_context = SideTableInvocationSiteContext {
            call_is_resolved: false,
            ..valid_context.clone()
        };
        let err = unresolved_context
            .summarize_invocation(caller_symbol, true)
            .unwrap_err();
        assert!(err.contains("resolved call target"));

        // Negative twin 2: mismatched caller symbol fails closed.
        let err = valid_context
            .summarize_invocation(test_handle(99), true)
            .unwrap_err();
        assert!(err.contains("custody"));

        // Negative twin 3: emitted summary when no emitted invocation exists fails closed.
        let err = valid_context
            .summarize_invocation(caller_symbol, false)
            .unwrap_err();
        assert!(err.contains("emitted call association"));

        // Negative twin 4: non-unique caller state or mismatched return call fails closed.
        let bad_state = SideTableInvocationSiteContext {
            caller_is_single_state: false,
            ..valid_context.clone()
        };
        assert!(bad_state.summarize_invocation(caller_symbol, true).is_err());
        let bad_call = SideTableInvocationSiteContext {
            return_call_matches_site: false,
            ..valid_context
        };
        assert!(bad_call.summarize_invocation(caller_symbol, true).is_err());
    }
}
