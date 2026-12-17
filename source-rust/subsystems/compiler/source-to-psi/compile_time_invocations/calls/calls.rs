//! Prepare the actual source call, with its complete arguments and selected body,
//! through ordinary typed preparation and the checked program publisher.
#[cfg(feature = "legacy-typed-trees")]
use crate::driver::judge_lowered_source;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use checked_program_to_psi as production;
#[cfg(feature = "legacy-typed-trees")]
use declaration_scope::PackageDeclarationScope;
#[cfg(feature = "legacy-typed-trees")]
use diagnostics::{Diagnostic, DriverRefusalKind};
#[cfg(feature = "legacy-typed-trees")]
use source_completion_accounting::SourceInvocationInputs;
#[cfg(feature = "legacy-typed-trees")]
use std::sync::Arc;
#[cfg(feature = "legacy-typed-trees")]
use symbols::SymbolHandle;

#[cfg(feature = "legacy-typed-trees")]
mod arguments;
mod execution;
#[cfg(feature = "legacy-typed-trees")]
mod round_callers;
#[cfg(feature = "legacy-typed-trees")]
mod schema_input;
pub(crate) mod side_table;
#[cfg(feature = "legacy-typed-trees")]
mod source_selection;
#[cfg(feature = "legacy-typed-trees")]
mod target;
#[cfg(feature = "legacy-typed-trees")]
mod typed_call;
#[cfg(feature = "legacy-typed-trees")]
pub(crate) use round_callers::PlannedCall;
#[cfg(feature = "legacy-typed-trees")]
use round_callers::{PlannedCallee, RoundCallers};
#[cfg(feature = "legacy-typed-trees")]
pub use target::InvocationTarget;

/// The input source is retained as metadata, never as a checked-program witness.
#[cfg(feature = "legacy-typed-trees")]
pub struct PreparedBuildMachineProgram {
    source: Arc<TypedTrees>,
    publication: terminal_codec::TerminalPublication,
    exact_toolchain_sources: Arc<[(source_text::SourceId, [u8; 32])]>,
    authority: Option<Arc<PackageDeclarationScope>>,
    purpose: source_provenance::DependencyScope,
    source_consent: Option<Arc<dyn crate::compile_time_invocations::InvocationSourceConsent>>,
    /// The callers of the current round frozen together
    /// (`share_round_calls`), if any.
    round_callers: Option<Arc<RoundCallers>>,
    /// Reflected layout-policy callers precompiled once across rounds and targets.
    shared_layouts: Option<Arc<round_callers::SharedLayoutPolicies>>,
    /// Demanded declaration closure for scoping Stage 04 on compile-time probes.
    demanded: Option<Arc<crate::source_state::references::DeclarationSelection>>,
    /// Precomputed computation dependency rows of `source` (reused across probes),
    /// along with the machine count of `source` at the time those rows were built.
    source_dependencies: Option<Arc<crate::source_state::references::ComputationDependencyRows>>,
    dependencies_machine_count: usize,
}
#[derive(Clone)]
#[cfg(feature = "legacy-typed-trees")]
pub struct PreparedBuildMachineEntry {
    entry: semantic_vocabulary::MachineId,
    source: Arc<TypedTrees>,
    symbol: SymbolHandle,
    requester: SymbolHandle,
    call: crate::source_state::expression::TableCallExpression,
    call_source: crate::source_state::expression::ExpressionHandle,
    authority: Option<Arc<PackageDeclarationScope>>,
    purpose: source_provenance::DependencyScope,
    source_consent: Option<Arc<dyn crate::compile_time_invocations::InvocationSourceConsent>>,
    accepted: Arc<production::AcceptedTerminalSource>,
    shared_product: Option<Arc<production::ProducedTerminalProgram>>,
    arguments: Arc<[crate::compile_time_invocations::BuildTimeValue]>,
    input_values: Arc<[crate::compile_time_invocations::BuildTimeValue]>,
}
#[cfg(feature = "legacy-typed-trees")]
impl PreparedBuildMachineEntry {
    /// The physical callee in the accepted invocation's source.
    pub const fn symbol(&self) -> SymbolHandle {
        self.symbol
    }

    /// The actual caller and its arguments have already been judged together.
    /// Consumers may inspect that exact source before execution; neither the
    /// source nor a replacement argument list is accepted by the run method.
    pub fn accepted_source(&self) -> &crate::source_state::FrozenTypedTrees {
        self.accepted.source()
    }

    pub fn call(&self) -> &crate::source_state::expression::TableCallExpression {
        &self.call
    }

    pub(crate) fn source_invocation_inputs(&self) -> SourceInvocationInputs<'_> {
        SourceInvocationInputs {
            site: published_source_invocation::SourceInvocationSite {
                entry: self.entry,
                source: self.accepted.source(),
                request_source: &self.source,
                machine: self.symbol,
                requester: self.requester,
                call: self.call_source,
            },
            arguments: &self.arguments,
            inputs: &self.input_values,
        }
    }

    pub(crate) fn accepted(&self) -> &production::AcceptedTerminalSource {
        &self.accepted
    }

    /// A source invocation with a symbolic geometry must keep its recipe until
    /// the deployment supplies the target used for the judgment.
    pub(crate) fn uses_target_layout(module: &terminal_psi::TerminalModule) -> bool {
        !module.layouts.target_layout_applications.is_empty()
            || !module.scalars.scalar_applications.declarations().is_empty()
    }

    pub(crate) fn needs_selected_provider(module: &terminal_psi::TerminalModule) -> bool {
        module.interfaces.boundary_machines.iter().any(|boundary| {
            boundary
                .declaration
                .as_ref()
                .is_some_and(|row| !row.execution.compiler_owned())
        })
    }

    pub(crate) fn produce_invocation(
        &self,
    ) -> Result<Arc<production::ProducedTerminalProgram>, String> {
        if let Some(product) = &self.shared_product {
            return Ok(product.clone());
        }
        self.accepted
            .produce(
                production::TerminalProductionCustody {
                    invocation_sources: self.source_consent.as_deref(),
                },
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .map(Arc::new)
            .map_err(|errors| diagnostics::join_messages(&errors))
    }
}
#[cfg(feature = "legacy-typed-trees")]
pub(crate) fn invocation_error(reason: impl Into<String>) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason).with_refusal_kind(DriverRefusalKind::CompileTimeInvocationFailed),
    ]
}

#[cfg(feature = "legacy-typed-trees")]
impl PreparedBuildMachineProgram {
    #[cfg(test)]
    pub fn prepare(
        typed: &TypedTrees,
        authority: Option<Arc<PackageDeclarationScope>>,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::prepare_for(
            typed,
            authority,
            source_provenance::DependencyScope::Product,
            None,
        )
    }

    /// Retain the caller's actual source purpose and captured-source consent.
    /// A private capture remains unowned; it is not a package-selection grant.
    pub fn prepare_for(
        typed: &TypedTrees,
        authority: Option<Arc<PackageDeclarationScope>>,
        purpose: source_provenance::DependencyScope,
        source_consent: Option<Arc<dyn crate::compile_time_invocations::InvocationSourceConsent>>,
    ) -> Result<Self, Vec<Diagnostic>> {
        Self::over(Arc::new(typed.clone()), authority, purpose, source_consent)
    }

    /// Serve calls from a program the caller already holds whole. Every
    /// value of one evaluation round is judged in the same one.
    pub(crate) fn over(
        source: Arc<TypedTrees>,
        authority: Option<Arc<PackageDeclarationScope>>,
        purpose: source_provenance::DependencyScope,
        source_consent: Option<Arc<dyn crate::compile_time_invocations::InvocationSourceConsent>>,
    ) -> Result<Self, Vec<Diagnostic>> {
        // Retaining source is preparation, not acceptance. Each actual job is
        // checked with its materialized arguments before any execution starts.
        let exact_toolchain_sources: Arc<[(source_text::SourceId, [u8; 32])]> = Arc::from(
            source
                .symbols
                .toolchain_source_identities()
                .map_err(invocation_error)?,
        );
        let dependencies_machine_count = source.machines().len();
        Ok(Self {
            source,
            publication: terminal_codec::TerminalPublication::Invocation,
            exact_toolchain_sources,
            authority,
            purpose,
            source_consent,
            round_callers: None,
            shared_layouts: None,
            demanded: None,
            source_dependencies: None,
            dependencies_machine_count,
        })
    }

    pub(crate) fn with_demanded(
        mut self,
        demanded: Option<Arc<crate::source_state::references::DeclarationSelection>>,
    ) -> Self {
        self.demanded = demanded;
        self
    }

    pub(crate) fn with_source_dependencies(
        mut self,
        source_dependencies: Option<
            Arc<crate::source_state::references::ComputationDependencyRows>,
        >,
    ) -> Self {
        self.dependencies_machine_count = self.source.machines().len();
        self.source_dependencies = source_dependencies;
        self
    }

    /// The same program and custody, publishing each call as a layout
    /// policy invocation. Freezing does not depend on the publication, so
    /// both share the round's frozen callers.
    pub(crate) fn for_layout_policies(&self) -> Self {
        Self {
            source: Arc::clone(&self.source),
            publication: terminal_codec::TerminalPublication::LayoutPolicyInvocation,
            exact_toolchain_sources: self.exact_toolchain_sources.clone(),
            authority: self.authority.clone(),
            purpose: self.purpose,
            source_consent: self.source_consent.clone(),
            round_callers: self.round_callers.clone(),
            shared_layouts: self.shared_layouts.clone(),
            demanded: self.demanded.clone(),
            source_dependencies: self.source_dependencies.clone(),
            dependencies_machine_count: self.dependencies_machine_count,
        }
    }

    fn scope_context(&self) -> round_callers::CallScopeContext<'_> {
        round_callers::CallScopeContext {
            base_machine_count: self.dependencies_machine_count,
            source_dependencies: self.source_dependencies.as_deref(),
            fallback_demanded: self.demanded.as_deref(),
        }
    }

    pub(crate) fn precompile_layout_policies(&mut self, plans: Vec<PlannedCall>) {
        if plans.is_empty() {
            return;
        }
        let scope = self.scope_context();
        let shared = round_callers::SharedLayoutPolicies::build(
            &self.source,
            &scope,
            plans,
            |probe, plan| {
                let declaration = plan.declaration(&self.source)?;
                self.add_caller(
                    probe,
                    plan.requester,
                    declaration,
                    &plan.call,
                    crate::source_state::expression::ExpressionHandle::invalid(),
                    &plan.arguments,
                    plan.selected
                        .as_ref()
                        .map(|(selection, owner)| (selection, *owner)),
                    true,
                )
            },
            |program, entries| {
                artifacts::compile_timings::counters::record_compile_time_judgment();
                let accepted = judge_lowered_source::FrozenSource {
                    program,
                    accounting: Default::default(),
                }
                .judge(
                    self.caller_compilation(entries, &[]),
                    terminal_codec::TerminalPublication::LayoutPolicyInvocation,
                    Default::default(),
                )
                .ok()?
                .accepted;
                let produced = accepted
                    .produce(
                        production::TerminalProductionCustody {
                            invocation_sources: self.source_consent.as_deref(),
                        },
                        &mut artifacts::compile_timings::CompileTimings::default(),
                    )
                    .ok()?;
                Some(round_callers::PolicyProgram {
                    accepted: Arc::new(accepted),
                    produced: Arc::new(produced),
                })
            },
        );
        self.shared_layouts = shared.map(Arc::new);
    }

    pub(crate) fn shared_layouts(&self) -> Option<Arc<round_callers::SharedLayoutPolicies>> {
        self.shared_layouts.clone()
    }

    pub(crate) fn with_shared_layouts(
        mut self,
        shared_layouts: Option<Arc<round_callers::SharedLayoutPolicies>>,
    ) -> Self {
        self.shared_layouts = shared_layouts;
        self
    }

    /// Freezes the callers of `plans` together, so each call this program
    /// later prepares from an equal plan skips its own copy and stage 04
    /// (`calls::round_callers`).
    pub(crate) fn share_round_calls(&mut self, mut plans: Vec<PlannedCall>) {
        if let Some(shared) = &self.shared_layouts {
            plans.retain(|plan| !shared.covers(plan));
        }
        if plans.len() <= 1 {
            return;
        }
        let scope = self.scope_context();
        let mut callers = RoundCallers::freeze(&self.source, &scope, plans, |probe, plan| {
            let declaration = plan.declaration(&self.source)?;
            self.add_caller(
                probe,
                plan.requester,
                declaration,
                &plan.call,
                crate::source_state::expression::ExpressionHandle::invalid(),
                &plan.arguments,
                plan.selected
                    .as_ref()
                    .map(|(selection, owner)| (selection, *owner)),
                false,
            )
        });
        callers.judge_policies(|program, entries, publication| {
            artifacts::compile_timings::counters::record_compile_time_judgment();
            let accepted = judge_lowered_source::FrozenSource {
                program,
                accounting: Default::default(),
            }
            .judge(
                self.caller_compilation(entries, &[]),
                publication,
                Default::default(),
            )
            .ok()?
            .accepted;
            let produced = accepted
                .produce(
                    production::TerminalProductionCustody {
                        invocation_sources: self.source_consent.as_deref(),
                    },
                    &mut artifacts::compile_timings::CompileTimings::default(),
                )
                .ok()?;
            Some(round_callers::PolicyProgram {
                accepted: Arc::new(accepted),
                produced: Arc::new(produced),
            })
        });
        self.round_callers = (!callers.is_empty()).then(|| Arc::new(callers));
    }

    /// How many callers each of this program's frozen copies holds.
    #[cfg(test)]
    pub(crate) fn shared_caller_groups(&self) -> Vec<(Option<String>, usize)> {
        self.round_callers
            .as_ref()
            .map(|callers| callers.group_sizes())
            .unwrap_or_default()
    }

    /// The same custody over `source`: this owner's program with the
    /// caller's generated declarations added. The source files, and so the
    /// toolchain identities, are the ones already read.
    pub(crate) fn extended_to(&self, source: Arc<TypedTrees>) -> Self {
        Self {
            source,
            publication: self.publication,
            exact_toolchain_sources: self.exact_toolchain_sources.clone(),
            authority: self.authority.clone(),
            purpose: self.purpose,
            source_consent: self.source_consent.clone(),
            // The round's callers were frozen from this owner's program, not
            // from `source`.
            round_callers: None,
            shared_layouts: self.shared_layouts.clone(),
            demanded: self.demanded.clone(),
            source_dependencies: self.source_dependencies.clone(),
            dependencies_machine_count: self.dependencies_machine_count,
        }
    }

    /// The program this owner judges every call in.
    pub(crate) fn source(&self) -> &Arc<TypedTrees> {
        &self.source
    }

    pub(crate) fn exact_toolchain_sources(&self) -> &[(source_text::SourceId, [u8; 32])] {
        &self.exact_toolchain_sources
    }

    /// Each requested caller is a checked entry in the combined dependency closure.
    fn caller_compilation<'compilation>(
        &self,
        caller: &'compilation [SymbolHandle],
        supplies: &'compilation [crate::source_state::trait_definition::Supply],
    ) -> lowered_source_publication::Compilation<'compilation> {
        lowered_source_publication::Compilation {
            declaration_metadata: &[],
            entries: caller,
            // Evaluating this call requests its dependency closure, not a
            // full check of the requester's package or standalone source.
            subjects: &[],
            purpose: self.purpose,
            selected: &[],
            bindings: &[],
            calling: None,
            providers: None,
            supplies,
        }
    }

    /// Judge the same frozen invocation with the provider applications its
    /// deployment selected. Keep the original caller and argument custody.
    pub(super) fn bind_invocation_providers(
        &self,
        entry: &mut PreparedBuildMachineEntry,
        targets: &[&str],
        selections: &[provider_choice_inputs::ProviderSelection],
    ) -> Result<(), Vec<Diagnostic>> {
        let prior = &entry.accepted;
        let caller = prior
            .entry()
            .and_then(|root| prior.closure().elaboration().machines.get(root))
            .ok_or_else(|| {
                invocation_error("constant provider selection lost its checked caller")
            })?;
        let mut supplies: Vec<_> = selections
            .iter()
            .flat_map(crate::compile_product::provider_settlement::selected_supplies)
            .collect();
        if supplies.len() > 1 {
            let supply_key = |row: &crate::source_state::trait_definition::Supply| {
                (
                    row.slot.arena_index(),
                    row.slot.generation(),
                    row.provider.arena_index(),
                    row.provider.generation(),
                )
            };
            if !supplies.is_sorted_by_key(supply_key) {
                supplies.sort_unstable_by_key(supply_key);
            }
            supplies.dedup();
        }
        let selected: Vec<_> = selections
            .iter()
            .map(|selection| {
                let provider = &selection.provider_type;
                typed_trees_to_prepared_typed_trees::SelectedDeclaration::Provider(
                    typed_trees_to_prepared_typed_trees::SelectedProvider {
                        declaration: provider.symbol,
                        application: provider.applied.then(|| {
                            provider_choice_inputs::source_application(provider.application)
                        }),
                    },
                )
            })
            .collect();
        let prepared = typed_trees_to_prepared_typed_trees::prepare_typed_trees(
            TypedTrees::clone(prior.prepared().trees()),
            &[],
            &selected,
        )?;
        let compilation = self.caller_compilation(std::slice::from_ref(caller), &supplies);
        let accepted = judge_lowered_source::FrozenSource {
            program: prepared,
            accounting: Default::default(),
        }
        .judge(
            compilation,
            self.publication,
            crate::driver::prepare_typed_source::InvocationProviders {
                targets,
                overrides: selections,
                defaults: &[],
            },
        )
        .map_err(|failure| failure.diagnostics)?
        .accepted;
        let Some(root) = accepted.entry() else {
            return Err(invocation_error(
                "selected provider lost the constant's checked caller",
            ));
        };
        if accepted.closure().elaboration().machines.get(root) != Some(caller) {
            return Err(invocation_error(
                "selected provider changed the constant's checked caller",
            ));
        }
        entry.entry = root;
        entry.accepted = Arc::new(accepted);
        entry.shared_product = None;
        Ok(())
    }

    /// Adds the caller of one call to `probe`, a copy of this owner's
    /// program.
    fn add_caller(
        &self,
        probe: &mut TypedTrees,
        requester: SymbolHandle,
        declaration: crate::source_state::callable_signature_shapes::CallableDeclaration<'_>,
        request: &crate::source_state::expression::TableCallExpression,
        request_expression: crate::source_state::expression::ExpressionHandle,
        arguments: &[crate::compile_time_invocations::BuildTimeValue],
        selected: Option<(
            &crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
        )>,
        shared_schema: bool,
    ) -> Result<typed_call::TypedCall, Vec<Diagnostic>> {
        if !self.source.symbols.symbols().nodes().is_valid(requester)
            || self
                .source
                .symbols
                .symbol_provenance_source_span(requester)
                .is_none()
        {
            return Err(invocation_error(
                "source job requires its actual requesting declaration",
            ));
        }
        typed_call::prepare_into(
            &self.source,
            probe,
            requester,
            declaration,
            request,
            arguments,
            request_expression,
            selected,
            shared_schema,
        )
        .map_err(invocation_error)
    }

    /// Judges one call alone: its own copy of the program, its own caller.
    fn prepare_call(
        &self,
        requester: SymbolHandle,
        declaration: crate::source_state::callable_signature_shapes::CallableDeclaration<'_>,
        request: &crate::source_state::expression::TableCallExpression,
        request_expression: crate::source_state::expression::ExpressionHandle,
        arguments: &[crate::compile_time_invocations::BuildTimeValue],
        selected: Option<(
            &crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
        )>,
        supplies: &[crate::source_state::trait_definition::Supply],
    ) -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> {
        self.prepare_call_with_providers(
            requester,
            declaration,
            request,
            request_expression,
            arguments,
            selected,
            supplies,
            Default::default(),
        )
    }

    fn tight_scope_for_call(
        &self,
        probe: &TypedTrees,
        caller: SymbolHandle,
        declaration: crate::source_state::callable_signature_shapes::CallableDeclaration<'_>,
        selected: Option<(
            &crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
        )>,
        supplies: &[crate::source_state::trait_definition::Supply],
    ) -> Option<crate::source_state::references::DeclarationSelection> {
        let dependencies = self.source_dependencies.as_deref()?;
        let extra_machines = (self.dependencies_machine_count..probe.machines().len())
            .filter_map(|index| probe.machines().get(index));
        let mut roots = Vec::with_capacity(3 + supplies.len().saturating_mul(3));
        roots.push(caller);
        match declaration {
            crate::source_state::callable_signature_shapes::CallableDeclaration::Machine(
                symbol,
            ) => {
                if symbol.is_valid() {
                    roots.push(symbol);
                }
            }
            crate::source_state::callable_signature_shapes::CallableDeclaration::Signature(
                signature,
            ) => {
                if signature.symbol.is_valid() {
                    roots.push(signature.symbol);
                }
            }
        }
        if let Some((selection, _)) = selected
            && selection.symbol.is_valid()
        {
            roots.push(selection.symbol);
        }
        let mut headers = Vec::new();
        let mut supplied_methods = Vec::new();
        for supply in supplies {
            roots.push(supply.slot);
            if !self.source.symbols.symbols().nodes().is_valid(supply.slot) {
                continue;
            }
            if let Some(provider) = self.source.conformance_by_symbol(supply.provider) {
                if !headers.contains(&provider.symbol) {
                    headers.push(provider.symbol);
                    roots.extend(
                        crate::source_state::references::conformance_header_dependencies(
                            &self.source,
                            provider,
                        ),
                    );
                }
            } else {
                roots.push(supply.provider);
            }
            for requirement in supply.requirements(&self.source) {
                roots.push(requirement);
                if let Ok(machine) = supply.realization(&self.source, requirement) {
                    roots.push(machine.symbol);
                    if !machine.type_parameters.is_empty() || !machine.conformance_bounds.is_empty()
                    {
                        supplied_methods.push((requirement, machine.symbol));
                    }
                }
            }
        }
        let mut scoped = dependencies
            .closure_with_extra_machines(probe, extra_machines, roots, &supplied_methods)
            .ok()?;
        for header in headers {
            scoped.include(header);
        }
        Some(scoped)
    }

    #[allow(clippy::too_many_arguments)]
    fn prepare_call_with_providers(
        &self,
        requester: SymbolHandle,
        declaration: crate::source_state::callable_signature_shapes::CallableDeclaration<'_>,
        request: &crate::source_state::expression::TableCallExpression,
        request_expression: crate::source_state::expression::ExpressionHandle,
        arguments: &[crate::compile_time_invocations::BuildTimeValue],
        selected: Option<(
            &crate::source_state::expression::StaticMachineArgument,
            SymbolHandle,
        )>,
        supplies: &[crate::source_state::trait_definition::Supply],
        providers: crate::driver::prepare_typed_source::InvocationProviders<'_>,
    ) -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> {
        let mut probe = TypedTrees::clone(&self.source);
        let typed = self.add_caller(
            &mut probe,
            requester,
            declaration,
            request,
            request_expression,
            arguments,
            selected,
            false,
        )?;
        let tight_demanded =
            self.tight_scope_for_call(&probe, typed.caller, declaration, selected, supplies);
        let accepted = judge_lowered_source::SettledSource::materialized_call_in_scope(
            probe,
            tight_demanded.as_ref().or(self.demanded.as_deref()),
            &[typed.caller],
        )
        .judge(
            self.caller_compilation(&[typed.caller], supplies),
            self.publication,
            providers,
        )
        .map_err(|failure| failure.diagnostics)?
        .accepted;
        self.accepted_entry(
            requester,
            declaration,
            Arc::from(arguments),
            typed,
            Arc::new(accepted),
            None,
        )
    }

    fn judge_shared_layout(&self, plan: &PlannedCall) -> Option<PreparedBuildMachineEntry> {
        if self.publication != terminal_codec::TerminalPublication::LayoutPolicyInvocation
            || plan.arguments.len() != 2
        {
            return None;
        }
        let (caller, layout) = self.shared_layouts.as_deref()?.lookup(plan)?;
        let declaration = plan.declaration(&self.source).ok()?;
        let schema = arguments::canonical_input_value(
            layout.accepted.source(),
            caller.schema_type,
            &plan.arguments[0],
        )
        .ok()?;
        let typed = typed_call::TypedCall {
            caller: caller.caller,
            schema_type: Some(caller.schema_type),
            call: caller.call,
            input_values: vec![schema, plan.arguments[1].clone()],
        };
        self.accepted_entry(
            plan.requester,
            declaration,
            Arc::clone(&plan.arguments),
            typed,
            layout.accepted,
            Some(layout.produced),
        )
        .ok()
    }

    /// Selects the checked caller the round prepared for `plan`. `None` when the round froze no caller for it or the
    /// shared judgment failed: the caller then judges the call alone, so a
    /// refusal is always the one the call gets alone.
    pub(crate) fn judge_shared(&self, plan: &PlannedCall) -> Option<PreparedBuildMachineEntry> {
        if let Some(entry) = self.judge_shared_layout(plan) {
            return Some(entry);
        }
        let (frozen, typed) = self
            .round_callers
            .as_deref()?
            .take(plan, self.publication)?;
        self.judge_frozen_caller(plan, frozen, typed)
    }

    fn judge_frozen_caller(
        &self,
        plan: &PlannedCall,
        program: round_callers::CallerProgram,
        typed: typed_call::TypedCall,
    ) -> Option<PreparedBuildMachineEntry> {
        let declaration = plan.declaration(&self.source).ok()?;
        let (accepted, shared_product) = match program {
            round_callers::CallerProgram::Checked(layout) => {
                (layout.accepted, Some(layout.produced))
            }
            round_callers::CallerProgram::Frozen(program) => {
                artifacts::compile_timings::counters::record_compile_time_judgment();
                (
                    Arc::new(
                        judge_lowered_source::FrozenSource {
                            program,
                            accounting: Default::default(),
                        }
                        .judge(
                            self.caller_compilation(&[typed.caller], &[]),
                            self.publication,
                            Default::default(),
                        )
                        .ok()?
                        .accepted,
                    ),
                    None,
                )
            }
        };
        self.accepted_entry(
            plan.requester,
            declaration,
            Arc::clone(&plan.arguments),
            typed,
            accepted,
            shared_product,
        )
        .ok()
    }

    /// Judges the call `plan` names: through the round's frozen caller when
    /// that is accepted, and alone otherwise.
    pub(crate) fn prepare_planned(
        &self,
        plan: &PlannedCall,
    ) -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> {
        self.planned_judgment(plan)()
    }

    pub(super) fn prepare_planned_with_providers(
        &self,
        plan: &PlannedCall,
        targets: &[&str],
        overrides: &[provider_choice_inputs::ProviderSelection],
        defaults: &[provider_choice_inputs::ProviderSelection],
    ) -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> {
        self.prepare_call_with_providers(
            plan.requester,
            plan.declaration(&self.source)?,
            &plan.call,
            crate::source_state::expression::ExpressionHandle::invalid(),
            &plan.arguments,
            plan.selected
                .as_ref()
                .map(|(selection, owner)| (selection, *owner)),
            &[],
            crate::driver::prepare_typed_source::InvocationProviders {
                targets,
                overrides,
                defaults,
            },
        )
    }

    /// Reserve the frozen caller in demand order. The returned job can judge
    /// it on any budget worker without changing which occurrence an equal
    /// plan receives or which diagnostic an isolated refusal reports.
    pub(super) fn planned_judgment<'a>(
        &'a self,
        plan: &'a PlannedCall,
    ) -> impl FnOnce() -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> + Send + 'a {
        let shared = self
            .round_callers
            .as_ref()
            .and_then(|callers| callers.take(plan, self.publication));
        move || {
            if let Some(entry) = self.judge_shared_layout(plan) {
                return Ok(entry);
            }
            if let Some((frozen, typed)) = shared
                && let Some(entry) = self.judge_frozen_caller(plan, frozen, typed)
            {
                return Ok(entry);
            }
            self.prepare_call(
                plan.requester,
                plan.declaration(&self.source)?,
                &plan.call,
                crate::source_state::expression::ExpressionHandle::invalid(),
                &plan.arguments,
                plan.selected
                    .as_ref()
                    .map(|(selection, owner)| (selection, *owner)),
                &[],
            )
        }
    }

    /// Checks that the judgment of `typed`'s caller accepted that caller and
    /// the declaration it was asked to call, and keeps the job.
    fn accepted_entry(
        &self,
        requester: SymbolHandle,
        declaration: crate::source_state::callable_signature_shapes::CallableDeclaration<'_>,
        arguments: Arc<[crate::compile_time_invocations::BuildTimeValue]>,
        typed: typed_call::TypedCall,
        accepted: Arc<production::AcceptedTerminalSource>,
        shared_product: Option<Arc<production::ProducedTerminalProgram>>,
    ) -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> {
        let typed_call::TypedCall {
            caller,
            schema_type,
            call,
            input_values,
        } = typed;
        let entry = accepted
            .machine_of(caller)
            .ok_or_else(|| invocation_error("source invocation has no accepted entry"))?;
        if accepted.closure().elaboration().machines.get(entry) != Some(&caller) {
            return Err(invocation_error(
                "source invocation accepted another caller",
            ));
        }
        if schema_type.is_some() {
            let module = &accepted.closure().elaboration().module;
            let machine = module
                .machine(entry)
                .ok_or_else(|| invocation_error("missing reflected schema caller"))?;
            let schema = input_values
                .first()
                .ok_or_else(|| invocation_error("missing reflected schema value"))?;
            schema_input::admit(module, machine, schema).map_err(invocation_error)?;
        }
        let actual_call = accepted
            .source()
            .expression_table
            .call_node(call)
            .cloned()
            .ok_or_else(|| invocation_error("source invocation lost its accepted call"))?;
        let physical = match declaration {
            crate::source_state::callable_signature_shapes::CallableDeclaration::Machine(
                required,
            ) => {
                let physical = accepted
                    .source()
                    .machine_by_symbol(actual_call.target_symbol)
                    .or_else(|| {
                        accepted
                            .source()
                            .machine_holding_state(actual_call.target_symbol)
                    })
                    .ok_or_else(|| {
                        invocation_error("source invocation has no accepted concrete body")
                    })?;
                if physical.symbol != required
                    && accepted
                        .source()
                        .machine_instantiation_path(physical.symbol, required)
                        .is_none()
                {
                    return Err(invocation_error(
                        "source invocation changed its required concrete declaration",
                    ));
                }
                physical.symbol
            }
            crate::source_state::callable_signature_shapes::CallableDeclaration::Signature(
                required,
            ) => {
                let original = self
                    .source
                    .closed_requirement_application(required.symbol)
                    .map_or(required.symbol, |application| application.template);
                let actual_required = actual_call
                    .static_requirement_dispatch
                    .as_ref()
                    .map(|dispatch| dispatch.requirement)
                    .or_else(|| {
                        accepted
                            .source()
                            .closed_requirement_application(actual_call.target_symbol)
                            .map(|application| application.template)
                    })
                    .unwrap_or(actual_call.target_symbol);
                if actual_required != original {
                    return Err(invocation_error(
                        "selected source invocation changed its public requirement",
                    ));
                }
                let mut sites = accepted.source_call_sites(caller, call);
                let (canonical_caller, site) = sites.next().ok_or_else(|| {
                    invocation_error("selected source invocation has no exact emitted call site")
                })?;
                if sites.next().is_some() {
                    return Err(invocation_error(
                        "selected source invocation has multiple emitted call sites",
                    ));
                }
                let module = &accepted.closure().elaboration().module;
                let invocation = module
                    .machine(canonical_caller)
                    .and_then(|machine| {
                        machine
                            .module_invocations()
                            .find(|invocation| invocation.site == site)
                    })
                    .ok_or_else(|| {
                        invocation_error("selected source invocation lost its canonical operation")
                    })?;
                let required_contract = invocation.inputs.required_contract.ok_or_else(|| {
                    invocation_error("selected source invocation lost its public contract")
                })?;
                let contract = module
                    .invocation_machine_contract(invocation.inputs.callee, Some(required_contract))
                    .ok_or_else(|| {
                        invocation_error(
                            "selected source invocation has no exact public contract and body",
                        )
                    })?;
                let applied = accepted
                    .source()
                    .source_call_requirement_signature(
                        caller,
                        crate::source_state::references::StaticArgumentCall::Expression(
                            call,
                            &actual_call,
                        ),
                    )
                    .map_err(invocation_error)?;
                let (owner, _) = accepted
                    .source()
                    .trait_machine_signature(applied.symbol)
                    .ok_or_else(|| {
                        invocation_error(
                            "selected source invocation lost its public declaring trait",
                        )
                    })?;
                let identity = accepted
                    .source()
                    .trait_requirement_callable_identity_text(owner, applied);
                if contract
                    .declaration
                    .as_ref()
                    .and_then(|declaration| module.identities.text(declaration.callable))
                    != Some(identity.as_str())
                    || contract.selected_application.is_none()
                {
                    return Err(invocation_error(
                        "selected source invocation changed its applied public signature",
                    ));
                }
                *accepted
                    .closure()
                    .elaboration()
                    .machines
                    .get(invocation.inputs.callee)
                    .ok_or_else(|| {
                        invocation_error("selected source invocation lost its actual body source")
                    })?
            }
        };
        Ok(PreparedBuildMachineEntry {
            entry,
            source: Arc::clone(&self.source),
            symbol: physical,
            requester,
            call: actual_call,
            call_source: call,
            authority: self.authority.clone(),
            purpose: self.purpose,
            source_consent: self.source_consent.clone(),
            accepted,
            shared_product,
            arguments,
            input_values: Arc::from(input_values),
        })
    }

    /// Keep the actual authored call and its complete arguments in the job.
    /// The expression is selected from this retained source owner; its author
    /// must be the actual requesting declaration, not the called declaration.
    #[cfg(test)]
    pub(crate) fn entry_call(
        &self,
        requester: SymbolHandle,
        expression: crate::source_state::expression::ExpressionHandle,
        arguments: &[crate::compile_time_invocations::BuildTimeValue],
    ) -> Result<PreparedBuildMachineEntry, String> {
        if !self.source.symbols.symbols().nodes().is_valid(requester) {
            return Err("source job requires its actual requesting declaration".into());
        }
        if !self.source.expression_table.expression_is_valid(expression) {
            return Err("source job call does not belong to its retained source".into());
        }
        let span = self
            .source
            .expression_table
            .try_source_span(expression)
            .ok_or("source job call lost its authored source location")?;
        if self.source.symbols.source_file(span).is_none()
            || !self
                .source
                .symbols
                .source_reference_may_select_symbol(span, requester)
        {
            return Err("source job call is outside its requesting source".into());
        }
        let call = self
            .source
            .expression_table
            .call_node(expression)
            .ok_or("source job requires a retained call expression")?;
        if call.authored_machine_application.is_valid()
            && !self
                .source
                .expression_table
                .static_machine_application_is_valid(call.authored_machine_application)
        {
            return Err("source job call has no retained static application".into());
        }
        if crate::source_state::references::StaticArgumentCall::Expression(expression, call)
            .lexical_owner(&self.source)
            != requester
        {
            return Err("source job call has another requesting declaration".into());
        }
        let declaration = self.source.source_call_declaration(
            requester,
            crate::source_state::references::StaticArgumentCall::Expression(expression, call),
        )?;
        if self
            .source
            .expression_table
            .expression_handles(call.arguments)
            .len()
            != declaration
                .shape(&self.source)
                .map_err(str::to_owned)?
                .parameters
                .len()
        {
            return Err("source job call lost its complete argument list".into());
        }
        self.prepare_call(
            requester,
            declaration,
            call,
            expression,
            arguments,
            None,
            &[],
        )
        .map_err(|errors| diagnostics::join_messages(&errors))
    }

    pub fn entry(
        &self,
        requester: SymbolHandle,
        symbol: SymbolHandle,
        arguments: &[crate::compile_time_invocations::BuildTimeValue],
    ) -> Result<PreparedBuildMachineEntry, String> {
        self.prepare_entry(requester, symbol, arguments)
            .map_err(|errors| diagnostics::join_messages(&errors))
    }

    pub(crate) fn prepare_entry(
        &self,
        requester: SymbolHandle,
        symbol: SymbolHandle,
        arguments: &[crate::compile_time_invocations::BuildTimeValue],
    ) -> Result<PreparedBuildMachineEntry, Vec<Diagnostic>> {
        self.prepare_planned(&self.plan_entry(requester, symbol, arguments)?)
    }

    /// The plan of a direct call of `symbol`'s one entry state.
    pub(crate) fn plan_entry(
        &self,
        requester: SymbolHandle,
        symbol: SymbolHandle,
        arguments: &[crate::compile_time_invocations::BuildTimeValue],
    ) -> Result<PlannedCall, Vec<Diagnostic>> {
        if !self.source.symbols.symbols().nodes().is_valid(requester)
            || self
                .source
                .symbols
                .symbol_provenance_source_span(requester)
                .is_none()
        {
            return Err(invocation_error(
                "source job requires its actual requesting declaration",
            ));
        }
        let machine = self.source.machine_by_symbol(symbol).ok_or_else(|| {
            invocation_error("no product route yet: source Build entry is unavailable")
        })?;
        let call = typed_call::direct_call(&self.source, machine).map_err(invocation_error)?;
        Ok(PlannedCall {
            requester,
            callee: PlannedCallee::Machine(machine.symbol),
            call,
            arguments: Arc::from(arguments),
            selected: None,
            target: None,
        })
    }

    /// Plan an ordinary call through an exact named implementation. The
    /// operand describes a requested choice; the entry `prepare_planned`
    /// returns for this plan has still passed the same actual-argument and
    /// independent refinement judgments. Domain consumers must separately
    /// authenticate their owning source coordinate against that entry before
    /// adopting its result as a policy.
    pub(crate) fn plan_selected(
        &self,
        requester: SymbolHandle,
        selection_owner: SymbolHandle,
        selection: &crate::source_state::expression::StaticMachineArgument,
        requirement: SymbolHandle,
        arguments: impl Into<Arc<[crate::compile_time_invocations::BuildTimeValue]>>,
    ) -> Result<PlannedCall, String> {
        use crate::source_state::type_identity::{
            DeclaredStaticOperandIdentityRequest, IndexIdentityArgument,
        };
        if !self
            .source
            .symbols
            .symbols()
            .nodes()
            .is_valid(selection_owner)
            || self
                .source
                .symbols
                .symbol_provenance_source_span(selection_owner)
                .is_none()
        {
            return Err("selected source invocation lost its actual supplying declaration".into());
        }
        if !self
            .source
            .symbols
            .symbols()
            .nodes()
            .is_valid(selection.symbol)
            || self.source.symbols.get(selection.symbol).kind != symbols::SymbolKind::Conformance
        {
            return Err(
                "selected source invocation has no retained implementation declaration".into(),
            );
        }
        fn validate_selection_operands(
            source: &TypedTrees,
            operand: &crate::source_state::expression::StaticMachineArgument,
        ) -> Result<(), &'static str> {
            if operand.symbol.is_valid()
                && !source.symbols.symbols().nodes().is_valid(operand.symbol)
            {
                return Err("selected source invocation has a stale operand declaration");
            }
            if operand.type_reference.is_valid()
                && !source
                    .type_reference_table
                    .contains_type_reference(operand.type_reference)
            {
                return Err("selected source invocation has a stale operand reference");
            }
            if let Some(application) = &operand.application {
                for arg in &application.arguments {
                    validate_selection_operands(source, arg)?;
                }
            }
            Ok(())
        }
        validate_selection_operands(&self.source, selection)?;
        self.source
            .static_operand_region_supplier(selection, selection_owner)?;
        let identity = |operand: &crate::source_state::expression::StaticMachineArgument, form| {
            self.source
                .declared_static_operand_identity(DeclaredStaticOperandIdentityRequest {
                    operand: IndexIdentityArgument::StaticArgument(operand),
                    lexical_owner: selection_owner,
                    binders: &[],
                    lifetime_binders: &[],
                    exact_toolchain_sources: &self.exact_toolchain_sources,
                })
                .ok_or_else(|| {
                    format!(
                        "selected source invocation has no complete operand identity: {form} \
                         operand `{}` supplied by `{}`",
                        self.source.symbols.display_path(operand.symbol, "::"),
                        self.source.symbols.display_path(selection_owner, "::"),
                    )
                })
        };
        let retained = identity(selection, "retained")?;
        if selection.type_reference.is_valid() {
            let mut explicit = selection.clone();
            explicit.type_reference = Default::default();
            if identity(&explicit, "explicit")? != retained {
                return Err("selected source invocation changed its complete operand tuple".into());
            }
        }
        // This is the requested public declaration only. The probe closes its
        // exact application and authenticates the supplying row before reading
        // the actual parameter and result types.
        let (_, signature) = self
            .source
            .trait_machine_signature(requirement)
            .ok_or("selected source invocation needs a public requirement declaration")?;
        // Region arguments belong to the selected implementation's original
        // supplier. Its checked, complete operand is copied into the typed
        // caller, where the public requirement and captured member are joined.
        if selection
            .application
            .as_ref()
            .is_some_and(|application| application.member.is_valid())
            || selection.const_literal.is_some()
            || selection.evidence_projection.is_some()
        {
            return Err(
                "selected source invocation needs its prepared complete application".into(),
            );
        }
        Ok(PlannedCall {
            requester,
            callee: PlannedCallee::Requirement(requirement),
            call: typed_call::declaration_call(signature.symbol, signature.name.clone()),
            arguments: arguments.into(),
            selected: Some((selection.clone(), selection_owner)),
            target: None,
        })
    }
}
