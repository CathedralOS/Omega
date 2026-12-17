//! Run the access policy a demanded domain selects and record what its plan
//! says (`wiki/spec/language/domains.md`, "Domain-owned read and write
//! authority"; `wiki/spec/resources/access.md`, "Plans and admitted supply").
//!
//! `domain Ticket::Stamped access StampAccess;` leaves who may write
//! `ticket as +Stamped` to `StampAccess::plan`. Psi 05 cannot answer that
//! from the declaration, so before it runs, this owner calls the selected
//! `plan` once per demanded domain through the checked selected-call entry
//! (`PreparedBuildMachineProgram::plan_selected`), with the domain
//! subject's semantic schema as its argument. Only a result it can state in
//! full becomes `CheckedDomainAccessPlan` on the domain's policy:
//!
//! - the returned schema must be the argument the policy received;
//! - every route must be a description the program's own checked
//!   `reflect::callable(..)` queries produce, matched on declaration,
//!   callable application and source revision together, so a route names
//!   exactly one declaration of this program;
//! - reader and writer rules stay attached for the canonical operation
//!   checks against the actual function and borrowed storage;
//! - inaccessible fields permit no operation on their storage; other field
//!   observations and required reach still need a backing judgment.
//!
//! A plan this pass cannot judge is recorded as
//! `AccessPlanJudgment::Unjudged` with the reason: every use that needs the
//! plan stays refused, exactly as for a plan nobody ran.
//!
//! `Issuance::Only { routes: [] }` stays a deny-all list and
//! `Issuance::Unrestricted` stays unrestricted. Domains the Build prelude
//! declares (the Build seal) are supplied by the Build itself, not by
//! source issuance, and are left as they are. A domain whose policy
//! application already carries a deferred refusal stays refused where it is
//! demanded.

#[cfg(feature = "legacy-typed-trees")]
mod demanded;
#[cfg(feature = "legacy-typed-trees")]
mod reflection;
#[cfg(feature = "legacy-typed-trees")]
use reflection::{
    Description, authenticated_route, callable_descriptions_for_sites, collect_callable_sites_from,
    core_reflection_data, subject_schema, symbol_dependency_scope, type_schema_identity,
};

#[cfg(feature = "legacy-typed-trees")]
mod legacy_returned_plan;
mod returned_plan;
pub(crate) mod side_table;
#[cfg(all(test, feature = "legacy-typed-trees"))]
#[cfg(feature = "legacy-typed-trees")]
mod tests;

#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::TypedTrees;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::domain::{
    AccessPlanJudgment, CheckedDomainAccessPlan, CheckedIssuance, DomainIssuance,
};
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::expression::ExpressionHandle;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::references::ComputationDependencyRows;
#[cfg(feature = "legacy-typed-trees")]
use diagnostics::{Diagnostic, DriverRefusalKind};
#[cfg(feature = "legacy-typed-trees")]
use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
#[cfg(feature = "legacy-typed-trees")]
use symbols::SymbolHandle;

#[cfg(feature = "legacy-typed-trees")]
use super::demanded_values::{DemandedValues, JudgedCall, RoundDemand, RoundProgram};
#[cfg(feature = "legacy-typed-trees")]
use crate::compile_time_invocations::{
    InvocationTarget, PlannedCall, PreparedBuildMachineProgram, SourceCompletionAccounting,
};

/// One policy-governed domain whose plan has not been evaluated.
#[cfg(feature = "legacy-typed-trees")]
struct Demand {
    /// Built and consumed in the same immutable round.
    call: Option<Result<DomainCall, String>>,
    handle: arena::Handle<crate::source_state::domain::DomainDefinition>,
    /// The domain. Whoever may issue it, and how a governed value is read or
    /// written, waits on the plan.
    domain: [SymbolHandle; 1],
    /// The policy implementation whose `plan` runs, plus any constants
    /// referenced by its static arguments.
    roots: Vec<SymbolHandle>,
}

#[cfg(feature = "legacy-typed-trees")]
fn policy_roots(
    program: &TypedTrees,
    selection: &crate::source_state::expression::StaticMachineArgument,
) -> Vec<SymbolHandle> {
    let Some(application) = &selection.application else {
        return if selection.symbol.is_valid() {
            vec![selection.symbol]
        } else {
            Vec::new()
        };
    };
    let mut roots = Vec::with_capacity(1 + application.arguments.len());
    let mut push = |symbol: SymbolHandle| {
        if symbol.is_valid() && !roots.contains(&symbol) {
            roots.push(symbol);
        }
    };
    push(selection.symbol);
    let mut pending: Vec<&_> = application.arguments.iter().collect();
    while let Some(argument) = pending.pop() {
        if argument.symbol.is_valid()
            && program.symbols.symbols().nodes().is_valid(argument.symbol)
            && matches!(
                program.symbols.get(argument.symbol).kind,
                symbols::SymbolKind::Const | symbols::SymbolKind::Conformance
            )
        {
            push(argument.symbol);
        }
        if let Some(application) = &argument.application {
            pending.extend(application.arguments.iter());
        }
    }
    roots
}

#[derive(Default)]
#[cfg(feature = "legacy-typed-trees")]
struct CallableSiteInventory {
    targets_loaded: bool,
    callable_targets: Vec<SymbolHandle>,
    callable_sites: Vec<ExpressionHandle>,
    next_expression_index: usize,
    descriptions: Vec<Description>,
    described: Option<usize>,
}

#[cfg(feature = "legacy-typed-trees")]
impl CallableSiteInventory {
    fn descriptions(
        &mut self,
        typed: &TypedTrees,
        round: usize,
    ) -> Result<&[Description], Vec<Diagnostic>> {
        if self.described != Some(round) {
            if !self.targets_loaded {
                self.callable_targets = super::reflect_callable_targets(typed);
                self.targets_loaded = true;
            }
            let (more_sites, next_idx) = collect_callable_sites_from(
                typed,
                &self.callable_targets,
                self.next_expression_index,
            );
            self.callable_sites.extend(more_sites);
            self.next_expression_index = next_idx;
            self.descriptions = callable_descriptions_for_sites(typed, &self.callable_sites)
                .map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
                    ]
                })?;
            self.described = Some(round);
        }
        Ok(&self.descriptions)
    }
}

#[cfg(feature = "legacy-typed-trees")]
enum DomainEvaluationFailure {
    Unjudged(String),
    Fatal(Vec<Diagnostic>),
}

#[cfg(feature = "legacy-typed-trees")]
impl From<String> for DomainEvaluationFailure {
    fn from(reason: String) -> Self {
        Self::Unjudged(reason)
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl From<&str> for DomainEvaluationFailure {
    fn from(reason: &str) -> Self {
        Self::Unjudged(reason.to_owned())
    }
}

/// The access plans of the policy-governed domains a request demands.
#[cfg(feature = "legacy-typed-trees")]
pub(super) struct AccessPlans {
    demands: Vec<Demand>,
    /// Lazy `reflect::callable` site index and descriptions, built only when
    /// an evaluated domain plan actually names establishment routes.
    site_inventory: CallableSiteInventory,
}

#[cfg(feature = "legacy-typed-trees")]
impl AccessPlans {
    pub(super) fn demanded(
        program: &TypedTrees,
        request: lowered_source_publication::Compilation<'_>,
        scopes: &[super::FixedLayoutTargetScope],
        explicit_providers: &[provider_choice_inputs::ProviderSelection],
        extra_roots: &[SymbolHandle],
        dependencies: &ComputationDependencyRows,
    ) -> Result<Self, String> {
        let handles = demanded::demanded_policy_domains(
            program,
            request,
            scopes,
            explicit_providers,
            extra_roots,
            dependencies,
        )?;
        let demands: Vec<Demand> = handles
            .into_iter()
            .map(|handle| {
                let domain = program.domain_definitions.get(handle);
                Demand {
                    call: None,
                    handle,
                    domain: [domain.symbol],
                    roots: domain
                        .access_policy
                        .as_ref()
                        .map_or_else(Vec::new, |policy| policy_roots(program, &policy.selection)),
                }
            })
            .collect();
        Ok(Self {
            demands,
            site_inventory: CallableSiteInventory::default(),
        })
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl DemandedValues for AccessPlans {
    fn len(&self) -> usize {
        self.demands.len()
    }

    fn holders(&self, value: usize) -> &[SymbolHandle] {
        &self.demands[value].domain
    }

    fn roots(&self, value: usize) -> &[SymbolHandle] {
        &self.demands[value].roots
    }

    /// A policy names its own domain whenever it reflects an issuer, as
    /// `|reflect|::callable(stamp)` does for a `stamp` that writes `as +D`.
    /// Reflecting `stamp` does not run it. The plan runs while its domain's
    /// plan is still unevaluated (`DomainDefinition::issuance` answers
    /// `Planned`), so an `as +D` the plan itself executed would be refused
    /// at that use, as it was when every plan ran before any other value.
    fn waits_for_itself(&self) -> bool {
        false
    }

    fn description(&self, program: &TypedTrees, value: usize) -> String {
        format!(
            "the access plan of domain `{}`",
            program.symbols.name(self.demands[value].domain[0])
        )
    }

    fn source_span(&self, program: &TypedTrees, value: usize) -> Option<source_text::SourceSpan> {
        program
            .symbols
            .symbol_source_span(self.demands[value].domain[0])
    }

    /// Each domain calls its policy's `plan` once, in the round's program.
    fn plan_round(
        &mut self,
        values: &mut [RoundDemand],
        round: &RoundProgram,
        _program: &TypedTrees,
    ) {
        if values.is_empty() {
            return;
        }
        let schema_type = core_reflection_data(round.source(), ReflectionDeclaration::TypeSchema);
        let schema_identity =
            schema_type.and_then(|symbol| type_schema_identity(round.source(), symbol));
        for ready in values {
            let demand = &mut self.demands[ready.value];
            let call = domain_call_with_schema(
                round.source(),
                round.calls(),
                demand.domain[0],
                schema_type,
                schema_identity.as_deref(),
            );
            ready.call = call.as_ref().ok().map(|call| call.plan.clone());
            demand.call = Some(call);
        }
    }

    /// Evaluates the plan in the round's program and records the checked
    /// result on the domain. A plan this pass cannot judge stays refused at
    /// each use that needs it (an `as +D`, a read or write inside a governed
    /// value), as an unevaluated plan is; the reason is kept on the policy.
    /// The domain's values still pass whole, and the rest of the program
    /// goes on.
    fn evaluate(
        &mut self,
        value: usize,
        round: &RoundProgram,
        judged: Option<JudgedCall<'_>>,
        program: &mut TypedTrees,
        accounting: &mut SourceCompletionAccounting,
    ) -> Result<(), Vec<Diagnostic>> {
        let demand = &mut self.demands[value];
        let call = demand
            .call
            .take()
            .expect("every ready domain planned its call");
        let judgment = match evaluate_domain(
            round.source(),
            round.number(),
            round.calls(),
            judged,
            &mut self.site_inventory,
            demand.domain[0],
            call,
            accounting,
        ) {
            Ok(plan) => AccessPlanJudgment::Checked(plan),
            Err(DomainEvaluationFailure::Unjudged(reason)) => AccessPlanJudgment::Unjudged(reason),
            Err(DomainEvaluationFailure::Fatal(diagnostics)) => return Err(diagnostics),
        };
        let mut domain = program.domain_definitions.get_mut(demand.handle);
        let policy = domain.access_policy.as_mut().ok_or_else(|| {
            vec![
                Diagnostic::error("evaluated access plan lost its policy")
                    .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
            ]
        })?;
        policy.plan = judgment;
        Ok(())
    }
}

/// The call that plans one domain's access, with what its result is
/// checked against.
#[cfg(feature = "legacy-typed-trees")]
struct DomainCall {
    plan: PlannedCall,
    implementation: SymbolHandle,
    expected_selection: String,
    schema_graph: schema_reflection::SemanticSchemaGraph,
    schema: crate::compile_time_invocations::BuildTimeValue,
    revision: Vec<u8>,
}

/// Names the `plan` call of `domain`'s selected policy, with the domain
/// subject's schema as its argument.
#[cfg(all(test, feature = "legacy-typed-trees"))]
#[cfg(feature = "legacy-typed-trees")]
fn domain_call(
    typed: &TypedTrees,
    prepared: &PreparedBuildMachineProgram,
    domain: SymbolHandle,
) -> Result<DomainCall, String> {
    let schema_type = core_reflection_data(typed, ReflectionDeclaration::TypeSchema);
    let schema_identity = schema_type.and_then(|symbol| type_schema_identity(typed, symbol));
    domain_call_with_schema(
        typed,
        prepared,
        domain,
        schema_type,
        schema_identity.as_deref(),
    )
}

#[cfg(feature = "legacy-typed-trees")]
fn domain_call_with_schema(
    typed: &TypedTrees,
    prepared: &PreparedBuildMachineProgram,
    domain: SymbolHandle,
    schema_type: Option<SymbolHandle>,
    schema_identity: Option<&str>,
) -> Result<DomainCall, String> {
    let definition = typed
        .domain_definition(domain)
        .ok_or("the domain has no declaration")?;
    let DomainIssuance::Planned(policy) = definition.issuance() else {
        return Err("the domain has no unevaluated policy".into());
    };
    let _schema_type =
        schema_type.ok_or("the core `TypeSchema` declaration is not in the program")?;
    let conformance = typed
        .conformance_by_symbol(policy.implementation())
        .ok_or("the selected policy is not a named implementation")?;
    // The `access` clause names an implementation of the toolchain's
    // `AccessPolicy`, whose one requirement is `plan`.
    if typed.core_vocabulary(conformance.trait_symbol) != Some(CoreVocabulary::AccessPolicy) {
        return Err("the selected policy does not implement the core `AccessPolicy`".into());
    }
    let [row] = conformance.rows.as_slice() else {
        return Err("the selected policy has no single `plan` requirement".into());
    };
    if typed.core_vocabulary(row.requirement) != Some(CoreVocabulary::AccessPolicyPlan) {
        return Err("the selected policy does not implement the core `AccessPolicy::plan`".into());
    }
    let (schema_graph, schema, revision) = subject_schema(typed, definition, schema_identity)?;
    let expected_selection = policy_identity(typed, domain, &policy.selection)?;
    let plan = prepared.plan_selected(
        domain,
        domain,
        &policy.selection,
        row.requirement,
        std::slice::from_ref(&schema),
    )?;
    Ok(DomainCall {
        plan,
        implementation: policy.implementation(),
        expected_selection,
        schema_graph,
        schema,
        revision,
    })
}

#[cfg(feature = "legacy-typed-trees")]
fn evaluate_domain(
    typed: &TypedTrees,
    round_number: usize,
    prepared: &PreparedBuildMachineProgram,
    judged: Option<JudgedCall<'_>>,
    site_inventory: &mut CallableSiteInventory,
    domain: SymbolHandle,
    call: Result<DomainCall, String>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<CheckedDomainAccessPlan, DomainEvaluationFailure> {
    let DomainCall {
        plan,
        implementation,
        expected_selection,
        schema_graph,
        schema,
        revision,
    } = call?;
    let entry = prepared
        .demand_entry(&plan, judged)
        .map_err(|errors| DomainEvaluationFailure::Unjudged(diagnostics::join_messages(&errors)))?;
    let accepted = entry.accepted_source();
    let (selected, member, _) = accepted
        .named_conformance_call_member(entry.call())?
        .ok_or("the plan call lost its selected policy member")?;
    let plan_machine = member.realization_machine;
    if selected.symbol != implementation || typed.machine_by_symbol(plan_machine).is_none() {
        return Err("the plan call lost its policy's source declaration".into());
    }
    let receiver = accepted
        .declaration_operand_from_expression(entry.call().receiver)
        .map_err(str::to_owned)?;
    if policy_identity(accepted, domain, &receiver)? != expected_selection {
        return Err("the plan call changed its domain's complete selected application".into());
    }
    let first_receipt = accounting.receipts().len();
    entry.invoke_recorded(
        InvocationTarget {
            name: None,
            layout_target: None,
            carrier_layout: None,
            address_model: None,
        },
        accounting,
    )?;
    let [crate::compile_time_invocations::PureEvaluationRecord::Invocation(receipt)] =
        &accounting.receipts()[first_receipt..]
    else {
        return Err("the plan evaluation lost its own invocation receipt".into());
    };
    if receipt.requester() != domain || receipt.emitted_site().is_none() {
        return Err("the plan result belongs to another selected invocation".into());
    }
    let normalized = legacy_returned_plan::normalize_for_schema(
        &entry,
        receipt,
        schema_graph,
        &schema,
        &revision,
    )?;
    let issuance = match &normalized.issuance {
        None => CheckedIssuance::Unrestricted,
        Some(routes) if routes.is_empty() => CheckedIssuance::Only(Vec::new()),
        Some(routes) => {
            let domain_scope = symbol_dependency_scope(accepted, domain);
            let descriptions = site_inventory
                .descriptions(typed, round_number)
                .map_err(DomainEvaluationFailure::Fatal)?;
            let mut checked = Vec::with_capacity(routes.len());
            for route in routes {
                let route = authenticated_route(descriptions, domain_scope, route)?;
                if !checked.contains(&route) {
                    checked.push(route);
                }
            }
            CheckedIssuance::Only(checked)
        }
    };
    Ok(CheckedDomainAccessPlan {
        plan_machine,
        normalized,
        issuance,
    })
}

#[cfg(feature = "legacy-typed-trees")]
fn policy_identity(
    typed: &TypedTrees,
    author: SymbolHandle,
    selected: &crate::source_state::expression::StaticMachineArgument,
) -> Result<String, String> {
    let supplier = typed
        .static_operand_region_supplier(selected, author)
        .map_err(str::to_owned)?;
    crate::source_state::type_identity::portable_applied_index_identity(
        typed,
        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(selected),
        supplier,
        &[],
    )
    .and_then(|identity| typed.type_identity_text(identity))
    .ok_or_else(|| "the access policy lost its complete selected application identity".into())
}
