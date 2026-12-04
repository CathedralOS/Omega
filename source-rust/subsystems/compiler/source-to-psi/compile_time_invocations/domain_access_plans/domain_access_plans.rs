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

mod reflection;
use reflection::{
    Description, authenticated_route, callable_descriptions, core_reflection_data, subject_schema,
    symbol_dependency_scope,
};

mod returned_plan;
#[cfg(test)]
mod tests;

use crate::source_state::TypedTrees;
use crate::source_state::domain::{
    AccessPlanJudgment, CheckedDomainAccessPlan, CheckedIssuance, DomainIssuance,
};
use crate::source_state::references::DeclarationSelection;
use diagnostics::{Diagnostic, DriverRefusalKind};
use language_core::core_vocabulary::{CoreVocabulary, ReflectionDeclaration};
use symbols::SymbolHandle;

use super::demanded_values::{DemandedValues, JudgedCall, RoundDemand, RoundProgram};
use crate::compile_time_invocations::{
    InvocationTarget, PlannedCall, PreparedBuildMachineProgram, SourceCompletionAccounting,
};

/// One policy-governed domain whose plan has not been evaluated.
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

fn policy_roots(
    program: &TypedTrees,
    selection: &crate::source_state::expression::StaticMachineArgument,
) -> Vec<SymbolHandle> {
    let mut roots = Vec::new();
    let mut push = |symbol: SymbolHandle| {
        if symbol.is_valid() && !roots.contains(&symbol) {
            roots.push(symbol);
        }
    };
    push(selection.symbol);
    let mut pending = Vec::new();
    if let Some(application) = &selection.application {
        pending.extend(application.arguments.iter());
    }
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

/// The access plans of the policy-governed domains a request demands.
pub(super) struct AccessPlans {
    demands: Vec<Demand>,
    /// The callable descriptions of one round's program, and that round.
    /// Every plan of the round authenticates its routes against them.
    descriptions: Vec<Description>,
    described: Option<usize>,
}

impl AccessPlans {
    pub(super) fn demanded(program: &TypedTrees, demanded: &DeclarationSelection) -> Self {
        let demands = program
            .domain_definitions
            .iter()
            .filter(|(_, domain)| {
                domain
                    .access_policy
                    .as_ref()
                    .is_some_and(|policy| policy.plan == AccessPlanJudgment::Unevaluated)
                    && !program.symbols.is_build_prelude_symbol(domain.symbol)
                    && program.deferred_refusal(domain.symbol).is_none()
                    && demanded.contains(domain.symbol)
            })
            .map(|(handle, domain)| Demand {
                call: None,
                handle,
                domain: [domain.symbol],
                roots: domain
                    .access_policy
                    .as_ref()
                    .map_or_else(Vec::new, |policy| policy_roots(program, &policy.selection)),
            })
            .collect();
        Self {
            demands,
            descriptions: Vec::new(),
            described: None,
        }
    }
}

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
        for ready in values {
            let demand = &mut self.demands[ready.value];
            let call = domain_call(round.source(), round.calls(), demand.domain[0]);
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
        if self.described != Some(round.number()) {
            self.descriptions = callable_descriptions(round.source()).map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::DomainAccessPlanInvalid),
                ]
            })?;
            self.described = Some(round.number());
        }
        let demand = &mut self.demands[value];
        let call = demand
            .call
            .take()
            .expect("every ready domain planned its call");
        let judgment = match evaluate_domain(
            round.source(),
            round.calls(),
            judged,
            &self.descriptions,
            demand.domain[0],
            call,
            accounting,
        ) {
            Ok(plan) => AccessPlanJudgment::Checked(plan),
            Err(reason) => AccessPlanJudgment::Unjudged(reason),
        };
        let policy = program
            .domain_definitions
            .get_mut(demand.handle)
            .access_policy
            .as_mut()
            .ok_or_else(|| {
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
fn domain_call(
    typed: &TypedTrees,
    prepared: &PreparedBuildMachineProgram,
    domain: SymbolHandle,
) -> Result<DomainCall, String> {
    let definition = typed
        .domain_definition(domain)
        .ok_or("the domain has no declaration")?;
    let DomainIssuance::Planned(policy) = definition.issuance() else {
        return Err("the domain has no unevaluated policy".into());
    };
    let schema_type = core_reflection_data(typed, ReflectionDeclaration::TypeSchema)
        .ok_or("the core `TypeSchema` declaration is not in the program")?;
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
    let (schema_graph, schema, revision) = subject_schema(typed, definition, schema_type)?;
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

fn evaluate_domain(
    typed: &TypedTrees,
    prepared: &PreparedBuildMachineProgram,
    judged: Option<JudgedCall<'_>>,
    descriptions: &[Description],
    domain: SymbolHandle,
    call: Result<DomainCall, String>,
    accounting: &mut SourceCompletionAccounting,
) -> Result<CheckedDomainAccessPlan, String> {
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
        .map_err(|errors| diagnostics::join_messages(&errors))?;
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
    let normalized =
        returned_plan::normalize_for_schema(&entry, receipt, schema_graph, &schema, &revision)?;
    let domain_scope = symbol_dependency_scope(accepted, domain);
    let issuance = match &normalized.issuance {
        None => CheckedIssuance::Unrestricted,
        Some(routes) => {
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
