//! Run the layout policy selected by an actual storage occurrence. The policy
//! receives its complete schema and target; only a checked result becomes
//! geometry for that application and target.

#[cfg(feature = "legacy-typed-trees")]
use checked_program_to_psi as production;
#[cfg(feature = "legacy-typed-trees")]
use std::sync::Arc;

#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::layout_storage::LayoutStorageArguments;
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::references::{
    ComputationDependencyRows, DeclarationSelection, collect_layout_type_occurrences_in,
    collect_type_symbol_dependencies,
};
#[cfg(feature = "legacy-typed-trees")]
use crate::source_state::{
    FixedStoragePlan, PlanLaidGeometry, PlanLaidLayout, PlanLaidRealizations,
    PlanLaidRetiredIdentity, PlanLaidSchemaArgument, PlanLaidSchemaCase, PlanLaidTargetLayout,
    TypedTrees,
};
#[cfg(feature = "legacy-typed-trees")]
use diagnostics::{Diagnostic, DriverRefusalKind};
#[cfg(feature = "legacy-typed-trees")]
use symbols::SymbolHandle;

#[cfg(feature = "legacy-typed-trees")]
use super::demanded_values::{DemandedValues, JudgedCall, RoundDemand, RoundProgram};
#[cfg(feature = "legacy-typed-trees")]
use super::{FixedLayoutTargetScope, PlannedCall, PreparedBuildMachineProgram};
#[cfg(feature = "legacy-typed-trees")]
use crate::compile_time_invocations::{
    BuildTimeValue, InvocationTarget, SourceCompletionAccounting,
};

#[cfg(feature = "legacy-typed-trees")]
mod legacy_placements;
#[cfg(feature = "legacy-typed-trees")]
mod legacy_reflection;
mod placements;
#[cfg(feature = "legacy-typed-trees")]
mod recasts;
mod reflection;
mod schema;
pub(crate) mod side_table;
#[cfg(feature = "legacy-typed-trees")]
mod tagged;
#[cfg(all(test, feature = "legacy-typed-trees"))]
#[cfg(feature = "legacy-typed-trees")]
mod tests;
mod validation;

/// One private slot observed while running this exact source layout policy.
#[derive(Debug, Clone, PartialEq)]
#[cfg(feature = "legacy-typed-trees")]
struct PrivateLayoutPlacementReceipt {
    operation_expression: crate::source_state::expression::ExpressionHandle,
    selected_slot: crate::source_state::expression::StaticMachineArgument,
    placement: BuildTimeValue,
}

/// A source invocation's ordinary return value and any sealed layout calls it executed.
#[derive(Debug, Clone, PartialEq)]
#[cfg(feature = "legacy-typed-trees")]
struct EvaluatedLayout {
    value: BuildTimeValue,
    private_layout_placements: Vec<PrivateLayoutPlacementReceipt>,
}

#[cfg(feature = "legacy-typed-trees")]
impl super::PreparedBuildMachineEntry {
    fn invoke_layout_policy(
        &self,
        produced: Arc<production::ProducedTerminalProgram>,
        target: InvocationTarget<'_>,
        accounting: &mut SourceCompletionAccounting,
    ) -> Result<EvaluatedLayout, String> {
        let sites = legacy_placements::executed_sites(self.accepted(), produced.view().module())?;
        let calls = sites.iter().map(|site| site.call).collect::<Vec<_>>();
        self.invoke_with_observations(
            Arc::clone(&produced),
            target,
            accounting,
            &calls,
            |value, events| {
                let private_layout_placements = legacy_placements::decode(
                    &terminal_interpreter::TerminalProgram::borrow(produced.view())
                        .map_err(|error| error.to_string())?,
                    &sites,
                    events,
                )?;
                Ok(EvaluatedLayout {
                    value,
                    private_layout_placements,
                })
            },
        )
    }
}

/// One storage application whose policy plans its layout for one target.
#[cfg(feature = "legacy-typed-trees")]
struct Demand {
    planned: Option<LayoutCall>,
    /// The deployment, as its position in the request's scopes.
    scope: usize,
    /// The first demanded declaration that writes the application. The
    /// policy runs as its request.
    requester: SymbolHandle,
    storage: LayoutStorageArguments,
    /// Every declaration that writes the application, sorted. Each stores
    /// through the plan once it is installed.
    holders: Vec<SymbolHandle>,
    /// The declarations the application names: the sealed storage type, the
    /// stored type and the policy with its arguments.
    roots: Vec<SymbolHandle>,
}

/// The layout applications the request's deployments demand, one per
/// application and target.
#[cfg(feature = "legacy-typed-trees")]
pub(super) struct Layouts<'scope> {
    scopes: &'scope [FixedLayoutTargetScope],
    demands: Vec<Demand>,
}

#[cfg(feature = "legacy-typed-trees")]
fn storage_is_closed(typed: &TypedTrees, storage: LayoutStorageArguments) -> bool {
    typed
        .closed_data_definition(storage.semantic_type)
        .is_some_and(|data| data.type_parameters.is_empty())
        && crate::source_state::domain::index_argument_is_closed(typed, storage.policy)
}

#[cfg(feature = "legacy-typed-trees")]
fn has_access_policy_domain(
    typed: &TypedTrees,
    reference: crate::source_state::types::TypeReferenceHandle,
) -> bool {
    use crate::source_state::types::{TypeConstraintNode, TypeReferenceNode};

    let mut current = reference;
    loop {
        match typed.type_reference_table.type_reference(current) {
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                for constraint in typed.type_reference_table.constraints(*constraints) {
                    if let TypeConstraintNode::Domain(domain) = constraint
                        && typed
                            .domain_definition(domain.symbol)
                            .and_then(|definition| definition.access_policy.as_ref())
                            .is_some()
                    {
                        return true;
                    }
                }
                current = *base_type;
            }
            _ => return false,
        }
    }
}

/// When a `LayoutStorage<T, Policy<...>>` has a closed semantic type `T` and an
/// open const-parameterized `FixedLayout` implementation `Policy` whose `plan`
/// machine and trait arguments never reference any of `Policy`'s const
/// parameters, every valid const instantiation yields the exact same layout
/// plan. Synthesize a closed representative operand (`0` for each unconstrained
/// integer const parameter) so `Policy::plan` can be evaluated once for the
/// generic storage application.
#[cfg(feature = "legacy-typed-trees")]
fn invariant_const_policy_operand(
    typed: &TypedTrees,
    storage: LayoutStorageArguments,
) -> Option<crate::source_state::expression::StaticMachineArgument> {
    use crate::source_state::data::TypeParameterKind;
    use crate::source_state::expression::{StaticMachineArgument, StaticSymbolApplication};
    use crate::source_state::references::collect_selected_program_references;
    use crate::source_state::types::TypeReferenceNode;
    use numeric_literals::{IntegerLiteral, LandedIntegerType};

    typed
        .closed_data_definition(storage.semantic_type)
        .filter(|data| data.type_parameters.is_empty())?;
    let policy_ref = typed
        .type_reference_table
        .unconstrained_type_reference(storage.policy);
    let TypeReferenceNode::Generic {
        base_symbol,
        base_name,
        lifetime_arguments,
        arguments,
    } = typed.type_reference_table.type_reference(policy_ref)
    else {
        return None;
    };
    if !lifetime_arguments.is_empty() || !base_symbol.is_valid() {
        return None;
    }
    let conformance = typed.conformance_by_symbol(*base_symbol)?;
    if !conformance.lifetime_parameters.is_empty() {
        return None;
    }
    let params = typed.conformance_type_parameters(conformance);
    if params.is_empty()
        || params.len()
            != typed
                .type_reference_table
                .type_reference_handles(*arguments)
                .len()
    {
        return None;
    }
    let requirement_symbol = storage.plan_requirement(typed, *base_symbol).ok()?;
    let mut plan_rows = conformance
        .rows
        .iter()
        .filter(|row| row.requirement == requirement_symbol);
    let plan_row = plan_rows.next()?;
    if plan_rows.next().is_some() {
        return None;
    }
    let plan_machine = plan_row.realization_machine;
    typed.machine_by_symbol(plan_machine)?;
    // Fail fast on non-const or non-primitive-integer parameters before
    // collecting full program references and trait argument dependencies.
    for param in params {
        let TypeParameterKind::Const { type_reference } = param.kind else {
            return None;
        };
        let TypeReferenceNode::Named { name, .. } =
            typed.type_reference_table.type_reference(type_reference)
        else {
            return None;
        };
        let _landed_type = LandedIntegerType::from_name(name.as_str())?;
    }
    for arg in typed
        .type_reference_table
        .type_reference_handles(conformance.arguments)
    {
        let arg_deps = collect_type_symbol_dependencies(typed, *arg);
        if params.iter().any(|param| arg_deps.contains(&param.symbol)) {
            return None;
        }
    }
    let refs = collect_selected_program_references(
        typed,
        &DeclarationSelection::from_symbols([plan_machine]),
    );
    if params
        .iter()
        .any(|param| refs.symbols.contains(&param.symbol))
    {
        return None;
    }
    let representative_args: Box<[StaticMachineArgument]> = (0..params.len())
        .map(|_| StaticMachineArgument {
            const_literal: Some(IntegerLiteral::zero()),
            ..StaticMachineArgument::default()
        })
        .collect();
    Some(StaticMachineArgument {
        symbol: *base_symbol,
        path: Box::from([base_name.clone()]),
        application: Some(Box::new(StaticSymbolApplication {
            member: arena::Handle::invalid(),
            lifetime_arguments: Box::new([]),
            arguments: representative_args,
        })),
        ..StaticMachineArgument::default()
    })
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn storage_can_be_planned(typed: &TypedTrees, storage: LayoutStorageArguments) -> bool {
    storage_is_closed(typed, storage) || invariant_const_policy_operand(typed, storage).is_some()
}

#[cfg(feature = "legacy-typed-trees")]
pub(super) fn has_missing_closed_storage(
    typed: &TypedTrees,
    scopes: &[FixedLayoutTargetScope],
) -> bool {
    if scopes.is_empty() {
        return false;
    }
    let layout_candidates = super::LayoutStorageCandidates::of(typed);
    let has_existing_plans = !typed.plan_laid_layouts.is_empty();
    !layout_candidates.is_empty()
        && typed
            .type_reference_table
            .type_reference_rows()
            .any(|(reference, node)| {
                if !layout_candidates.may_match(typed, reference, node) {
                    return false;
                }
                let Some(storage) = typed.layout_storage_arguments(reference) else {
                    return false;
                };
                storage_is_closed(typed, storage)
                    && (!has_existing_plans || {
                        let plan = typed.plan_laid_layout_for_type(storage.application);
                        scopes.iter().any(|scope| {
                            plan.and_then(|plan| {
                                plan.geometry_for_target(typed, Some(&scope.target))
                            })
                            .is_none()
                        })
                    })
            })
}

#[cfg(feature = "legacy-typed-trees")]
impl<'scope> Layouts<'scope> {
    /// `dependencies` must be built from `typed` as it is now; one inventory
    /// serves each scope's declaration closure.
    pub(super) fn demanded(
        typed: &mut TypedTrees,
        scopes: &'scope [FixedLayoutTargetScope],
        checked: &DeclarationSelection,
        dependencies: &ComputationDependencyRows,
    ) -> Result<Self, Vec<Diagnostic>> {
        if !typed.plan_laid_layouts.is_empty() || !typed.plan_laid_target_layouts.is_empty() {
            return Err(vec![
                Diagnostic::error(
                    "layout policy input contains plans without their producing invocation",
                )
                .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
            ]);
        }
        let layouts = Self::inventory(typed, scopes, checked, dependencies)?;
        if layouts.demands.is_empty() {
            super::frontier::refresh_evaluated_requests(typed)?;
        }
        Ok(layouts)
    }

    pub(super) fn inventory(
        typed: &TypedTrees,
        scopes: &'scope [FixedLayoutTargetScope],
        checked: &DeclarationSelection,
        dependencies: &ComputationDependencyRows,
    ) -> Result<Self, Vec<Diagnostic>> {
        // A containing schema may consume another application's layout. The
        // profile must therefore name the same immutable facts across every
        // scope, before any policy runs or nested geometry is consulted.
        let validate_scope_facts = |scope: &FixedLayoutTargetScope| -> Result<(), Vec<Diagnostic>> {
            if let Some(facts) = &scope.facts {
                facts.validate().map_err(|reason| {
                    vec![
                        Diagnostic::error(reason)
                            .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                    ]
                })?;
                if facts.profile != scope.target {
                    return Err(vec![
                        Diagnostic::error("layout scope and immutable target facts disagree")
                            .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                    ]);
                }
            }
            Ok(())
        };
        if scopes.len() == 2 {
            if scopes[0].target == scopes[1].target && scopes[0].facts != scopes[1].facts {
                return Err(vec![
                    Diagnostic::error("layout scopes disagree on one target's immutable facts")
                        .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                ]);
            }
            validate_scope_facts(&scopes[0])?;
            validate_scope_facts(&scopes[1])?;
        } else if scopes.len() > 2 {
            if scopes
                .windows(2)
                .all(|pair| pair[0].target <= pair[1].target)
            {
                for pair in scopes.windows(2) {
                    if pair[0].target == pair[1].target && pair[0].facts != pair[1].facts {
                        return Err(vec![
                            Diagnostic::error(
                                "layout scopes disagree on one target's immutable facts",
                            )
                            .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                        ]);
                    }
                }
                for scope in scopes {
                    validate_scope_facts(scope)?;
                }
            } else {
                let mut targets = scopes.iter().collect::<Vec<_>>();
                targets.sort_unstable_by(|left, right| left.target.cmp(&right.target));
                for pair in targets.windows(2) {
                    if pair[0].target == pair[1].target && pair[0].facts != pair[1].facts {
                        return Err(vec![
                            Diagnostic::error(
                                "layout scopes disagree on one target's immutable facts",
                            )
                            .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                        ]);
                    }
                }
                for scope in targets {
                    validate_scope_facts(scope)?;
                }
            }
        } else if let Some(scope) = scopes.first() {
            validate_scope_facts(scope)?;
        }
        let mut demanded = Self {
            scopes,
            demands: Vec::new(),
        };
        // Available target facts do not request geometry. With no computation
        // roots, retain the declarations' deferred requests without preparing
        // a whole-program occurrence inventory or running any layout policy.
        if scopes.iter().all(|scope| {
            !scope.checks_subject
                && scope.entry_declarations.is_empty()
                && scope.provider_declarations.is_empty()
        }) {
            return Ok(demanded);
        }
        // Open library templates remain requests of their declarations.
        // Their concrete applications are judged when actually demanded.
        let closed_storage = |typed: &TypedTrees, reference| {
            typed
                .layout_storage_arguments(reference)
                .filter(|storage| storage_is_closed(typed, *storage))
        };
        // Whether an occurrence names a closed storage application does not
        // depend on the deployment. Fast-check the flat tables before running
        // a whole-program lexical-owner walk: a program with no LayoutStorage
        // type reference and no recast expression demands no layout.
        let layout_candidates = super::LayoutStorageCandidates::of(typed);
        let has_any_storage_or_recast = (!layout_candidates.is_empty()
            && typed
                .type_reference_table
                .type_reference_rows()
                .any(|(handle, node)| {
                    layout_candidates.may_match(typed, handle, node)
                        && closed_storage(typed, handle).is_some()
                }))
            || typed.expression_table.iter_expressions().any(|(_, node)| {
                matches!(
                    node,
                    typed_trees::source_state::expression::ExpressionNode::Cast(cast)
                        if cast.form.is_recast()
                )
            });
        if !has_any_storage_or_recast {
            return Ok(demanded);
        }
        let selections = scopes
            .iter()
            .map(|scope| scope.demanded_declarations(typed, dependencies))
            .collect::<Result<Vec<_>, _>>()
            .map_err(|reason| {
                vec![
                    Diagnostic::error(reason)
                        .with_refusal_kind(DriverRefusalKind::FixedLayoutScopeInvalid),
                ]
            })?;
        // Only declarations in `checked` or any deployment `selection` can
        // contribute a layout request or recast below; restrict the walk to
        // those active declarations (plus any declaration whose owning
        // `refusal_declaration` is active) instead of scanning all of `core`.
        let active_selection = if checked.explicit_symbols().is_none()
            || selections
                .iter()
                .any(|selection| selection.explicit_symbols().is_none())
        {
            DeclarationSelection::all()
        } else {
            let capacity = checked.explicit_symbols().map_or(0, <[SymbolHandle]>::len)
                + selections
                    .iter()
                    .filter_map(|selection| selection.explicit_symbols().map(<[SymbolHandle]>::len))
                    .sum::<usize>();
            let mut symbols = Vec::with_capacity(capacity);
            if let Some(explicit) = checked.explicit_symbols() {
                symbols.extend_from_slice(explicit);
            }
            for selection in &selections {
                if let Some(explicit) = selection.explicit_symbols() {
                    symbols.extend_from_slice(explicit);
                }
            }
            let base = DeclarationSelection::from_symbols(symbols.iter().copied());
            let base_len = symbols.len();
            for symbol in crate::source_state::references::collect_program_declarations(typed) {
                if !base.contains(symbol) && base.contains(typed.refusal_declaration(symbol)) {
                    symbols.push(symbol);
                }
            }
            if symbols.len() == base_len {
                base
            } else {
                DeclarationSelection::from_symbols(symbols)
            }
        };
        let (occurrences, recasts) = collect_layout_type_occurrences_in(typed, &active_selection);
        let written_storage = occurrences
            .into_iter()
            .filter_map(|occurrence| {
                closed_storage(typed, occurrence.reference).map(|storage| {
                    let owner = typed.refusal_declaration(occurrence.lexical_owner);
                    let identity = typed.normalized_type_identity(storage.application);
                    (occurrence, owner, identity, storage)
                })
            })
            .collect::<Vec<_>>();
        if written_storage.is_empty() && recasts.is_empty() {
            return Ok(demanded);
        }
        // A checked consumer outside all deployment closures still needs the
        // actual storage it views. An unrelated type named by its declaration
        // stays deferred. Deployed consumers keep their own target scopes.
        // A recast over an open const-invariant policy also demands its plan
        // because the template itself checks view geometry.
        let mut checked_storage = Vec::new();
        let mut reached_invariant_recasts = Vec::new();
        let mut nested_holders = Vec::new();
        let mut recast_scratch = recasts::RecastStorageScratch::default();
        for occurrence in recasts {
            let owner = typed.refusal_declaration(occurrence.lexical_owner);
            let in_selection = selections.iter().any(|scope| scope.contains(owner));
            if checked.contains(owner) && !in_selection {
                recasts::for_each_storage(
                    typed,
                    occurrence.reference,
                    &mut recast_scratch,
                    |storage, containing_data| {
                        let identity = typed.normalized_type_identity(storage.application);
                        checked_storage.push((occurrence, owner, identity, storage));
                        if let Some(containing) = containing_data {
                            nested_holders.push((identity, typed.refusal_declaration(containing)));
                        }
                    },
                );
            } else if in_selection {
                recasts::for_each_storage(
                    typed,
                    occurrence.reference,
                    &mut recast_scratch,
                    |storage, containing_data| {
                        if !storage_is_closed(typed, storage) {
                            let identity = typed.normalized_type_identity(storage.application);
                            reached_invariant_recasts.push((occurrence, owner, identity, storage));
                            if let Some(containing) = containing_data {
                                nested_holders
                                    .push((identity, typed.refusal_declaration(containing)));
                            }
                        }
                    },
                );
            }
        }
        // Any demanded `LayoutStorage<T, L>` — whether reached by a deployment
        // closure or named by a checked placed access view outside deployment
        // closures — also needs every nested `LayoutStorage` field plan inside
        // `T` to finish before `T`'s containing schema is evaluated.
        let mut expanded_reached_storage = Vec::new();
        for &(occurrence, owner, _identity, storage) in &written_storage {
            if selections.iter().any(|scope| scope.contains(owner)) {
                recasts::for_each_storage(
                    typed,
                    storage.application,
                    &mut recast_scratch,
                    |nested, containing_data| {
                        let nested_identity = typed.normalized_type_identity(nested.application);
                        expanded_reached_storage.push((occurrence, owner, nested_identity, nested));
                        if let Some(containing) = containing_data {
                            nested_holders
                                .push((nested_identity, typed.refusal_declaration(containing)));
                        }
                    },
                );
            } else if has_access_policy_domain(typed, occurrence.reference)
                && checked.contains(owner)
            {
                recasts::for_each_storage(
                    typed,
                    occurrence.reference,
                    &mut recast_scratch,
                    |nested, containing_data| {
                        let nested_identity = typed.normalized_type_identity(nested.application);
                        checked_storage.push((occurrence, owner, nested_identity, nested));
                        if let Some(containing) = containing_data {
                            nested_holders
                                .push((nested_identity, typed.refusal_declaration(containing)));
                        }
                    },
                );
            }
        }
        let mut requests = Vec::new();
        for (scope_index, (scope, selection)) in scopes.iter().zip(&selections).enumerate() {
            let reached = expanded_reached_storage
                .iter()
                .chain(&reached_invariant_recasts)
                .filter(|(_, owner, _, _)| selection.contains(*owner));
            let subject = checked_storage.iter().filter(|_| scope.checks_subject);
            for &(occurrence, _, identity, storage) in reached.chain(subject) {
                requests.push((scope_index, identity, occurrence.lexical_owner, storage));
            }
        }
        requests.sort_by_key(|(scope, identity, _, _)| (*scope, *identity));
        requests.dedup_by_key(|(scope, identity, _, _)| (*scope, *identity));
        if requests.is_empty() {
            return Ok(demanded);
        }
        // Every declaration that writes a requested application holds its
        // plan, whichever deployment selects it.
        let key = |symbol: SymbolHandle| (symbol.arena_index(), symbol.generation());
        let mut written = Vec::with_capacity(
            written_storage.len()
                + expanded_reached_storage.len()
                + reached_invariant_recasts.len()
                + checked_storage.len()
                + nested_holders.len(),
        );
        for &(_, owner, identity, _) in written_storage
            .iter()
            .chain(&expanded_reached_storage)
            .chain(&reached_invariant_recasts)
            .chain(&checked_storage)
        {
            written.push((identity, owner));
        }
        written.extend(nested_holders);
        written.sort_unstable_by_key(|(identity, holder)| (*identity, key(*holder)));
        written.dedup();
        demanded.demands = requests
            .into_iter()
            .map(|(scope, identity, requester, storage)| {
                let start = written.partition_point(|(written_id, _)| *written_id < identity);
                let holders = written[start..]
                    .iter()
                    .take_while(|(written_id, _)| *written_id == identity)
                    .map(|(_, holder)| *holder)
                    .collect();
                Demand {
                    planned: None,
                    scope,
                    requester,
                    storage,
                    holders,
                    roots: collect_type_symbol_dependencies(typed, storage.application),
                }
            })
            .collect();
        Ok(demanded)
    }

    pub(super) fn retain_missing_targets(&mut self, typed: &TypedTrees) {
        self.demands.retain(|demand| {
            let target = &self.scopes[demand.scope].target;
            typed
                .plan_laid_layout_for_type(demand.storage.application)
                .and_then(|plan| plan.geometry_for_target(typed, Some(target)))
                .is_none()
        });
    }

    fn data_name(&self, typed: &TypedTrees, value: usize) -> Option<String> {
        typed
            .closed_data_definition(self.demands[value].storage.semantic_type)
            .map(|data| data.name.to_string())
    }

    /// Build target- and schema-independent layout-policy plans across all
    /// demanded rounds and targets for policies that do not depend on unsettled
    /// non-layout constants. Each invocation still supplies and checks its own
    /// concrete Schema and LayoutTarget values when executed.
    pub(super) fn precompile_plans(
        &self,
        typed: &TypedTrees,
        program: &PreparedBuildMachineProgram,
        non_layout_holders: &[SymbolHandle],
        dependencies: &ComputationDependencyRows,
    ) -> Vec<PlannedCall> {
        if self.demands.is_empty() {
            return Vec::new();
        }
        let Some(facts) = self.scopes.iter().find_map(|scope| scope.facts.as_ref()) else {
            return Vec::new();
        };
        let nodes = typed.symbols.symbols().nodes();
        let mut holder_slots: Vec<(bool, u32)> = Vec::new();
        let mut has_holders = false;
        for &holder in non_layout_holders {
            if !nodes.is_valid(holder) {
                continue;
            }
            let idx = holder.arena_index() as usize;
            if idx >= holder_slots.len() {
                holder_slots.resize(idx + 1, (false, 0));
            }
            holder_slots[idx] = (true, holder.generation());
            has_holders = true;
        }

        let mut plans = Vec::with_capacity(self.demands.len());
        let mut arguments: Option<Arc<[BuildTimeValue]>> = None;
        let mut seen_stamps: Vec<(u32, u32)> = Vec::new();
        let mut stamp: u32 = 0;
        let mut pending: Vec<SymbolHandle> = Vec::new();
        for demand in &self.demands {
            if has_holders {
                pending.clear();
                pending.extend(collect_type_symbol_dependencies(
                    typed,
                    demand.storage.policy,
                ));
                if stamp == u32::MAX {
                    seen_stamps.fill((0, 0));
                    stamp = 1;
                } else {
                    stamp += 1;
                }
                let mut depends_on_non_layout = false;
                while let Some(symbol) = pending.pop() {
                    if !nodes.is_valid(symbol) {
                        continue;
                    }
                    let symbol = typed.refusal_declaration(symbol);
                    let idx = symbol.arena_index() as usize;
                    let generation = symbol.generation();
                    if idx < holder_slots.len() && holder_slots[idx] == (true, generation) {
                        depends_on_non_layout = true;
                        break;
                    }
                    if idx >= seen_stamps.len() {
                        seen_stamps.resize(idx + 1, (0, 0));
                    }
                    let mark = (stamp, generation);
                    if seen_stamps[idx] != mark {
                        seen_stamps[idx] = mark;
                        if let Some((edges, _)) = dependencies.dependencies_of(typed, symbol) {
                            pending.extend(edges.iter().copied());
                        }
                    }
                }
                if depends_on_non_layout {
                    continue;
                }
            }
            let Ok(policy) = typed.static_operand_from_type_reference(demand.storage.policy) else {
                continue;
            };
            let Ok(requirement_symbol) = demand.storage.plan_requirement(typed, demand.requester)
            else {
                continue;
            };
            let shared_arguments = match &arguments {
                Some(args) => Arc::clone(args),
                None => {
                    let Ok(dummy_schema) = schema::argument(&reflection::LayoutSchema::default())
                    else {
                        return plans;
                    };
                    let built: Arc<[BuildTimeValue]> =
                        Arc::new([dummy_schema, BuildTimeValue::LayoutTarget(facts.clone())]);
                    let cloned = Arc::clone(&built);
                    arguments = Some(built);
                    cloned
                }
            };
            if let Ok(plan) = program.plan_selected(
                demand.requester,
                demand.requester,
                &policy,
                requirement_symbol,
                shared_arguments,
            ) {
                plans.push(plan);
            }
        }
        plans
    }
}

#[cfg(feature = "legacy-typed-trees")]
impl DemandedValues for Layouts<'_> {
    fn len(&self) -> usize {
        self.demands.len()
    }

    fn holders(&self, value: usize) -> &[SymbolHandle] {
        &self.demands[value].holders
    }

    fn roots(&self, value: usize) -> &[SymbolHandle] {
        &self.demands[value].roots
    }

    fn description(&self, typed: &TypedTrees, value: usize) -> String {
        format!(
            "the layout of `{}` on `{}`",
            self.data_name(typed, value).unwrap_or_default(),
            self.scopes[self.demands[value].scope].target,
        )
    }

    fn source_span(&self, typed: &TypedTrees, value: usize) -> Option<source_text::SourceSpan> {
        typed
            .symbols
            .symbol_source_span(self.demands[value].requester)
    }

    /// The holders carry a layout-policy row until the plan is installed.
    fn serves_recorded_requests(&self) -> bool {
        true
    }

    fn call_program<'round>(
        &self,
        round: &'round RoundProgram,
    ) -> &'round PreparedBuildMachineProgram {
        round.layout_policies()
    }

    /// Each demand calls its policy once for its own target. A plan an
    /// earlier round installed needs no call.
    fn plan_round(&mut self, values: &mut [RoundDemand], round: &RoundProgram, typed: &TypedTrees) {
        for ready in values {
            let demand = &mut self.demands[ready.value];
            let scope = &self.scopes[demand.scope];
            if let Some(plan) = typed.plan_laid_layout_for_type(demand.storage.application)
                && plan
                    .geometry_for_target(typed, Some(&scope.target))
                    .is_some()
            {
                continue;
            }
            let Some(facts) = scope.facts.as_ref() else {
                continue;
            };
            demand.planned = layout_call(
                typed,
                round.layout_policies(),
                demand.requester,
                demand.storage,
                facts,
            )
            .ok();
            ready.call = demand.planned.as_ref().map(|call| call.plan.clone());
        }
    }

    fn evaluate(
        &mut self,
        value: usize,
        round: &RoundProgram,
        judged: Option<JudgedCall<'_>>,
        typed: &mut TypedTrees,
        accounting: &mut SourceCompletionAccounting,
    ) -> Result<(), Vec<Diagnostic>> {
        let planned = self.demands[value].planned.take();
        let demand = &self.demands[value];
        let scope = &self.scopes[demand.scope];
        if let Some(plan) = typed.plan_laid_layout_for_type(demand.storage.application)
            && plan
                .geometry_for_target(typed, Some(&scope.target))
                .is_some()
        {
            return Ok(());
        }
        let data_name = self.data_name(typed, value).ok_or_else(|| {
            vec![
                Diagnostic::error("demanded layout lost its semantic type")
                    .with_refusal_kind(DriverRefusalKind::FixedLayoutEvaluationFailed),
            ]
        })?;
        // The policy is judged in the round's program. Installing an earlier
        // result of the same round cannot change it.
        evaluate_application(
            typed,
            self.call_program(round),
            planned,
            judged,
            demand.requester,
            demand.storage,
            scope,
            accounting,
        )
        .map_err(|reason| {
            let mut diagnostic = Diagnostic::error(format!(
                "layout policy for `{data_name}` on `{}`: {reason}",
                scope.target,
            ))
            .with_refusal_kind(DriverRefusalKind::FixedLayoutEvaluationFailed);
            if let Some(span) = typed.symbols.symbol_source_span(demand.requester) {
                diagnostic = diagnostic.with_source_span(span);
            }
            vec![diagnostic]
        })
    }
}

/// The policy call that plans one storage application's layout on one
/// target, with the schema it is given.
#[cfg(feature = "legacy-typed-trees")]
struct LayoutCall {
    plan: PlannedCall,
    policy: crate::source_state::expression::StaticMachineArgument,
    schema: reflection::LayoutSchema,
}

/// Names the call of `storage`'s policy for `scope`'s target. The call
/// carries that target's facts, so it is frozen only with calls for the
/// same target.
#[cfg(feature = "legacy-typed-trees")]
fn layout_call(
    typed: &TypedTrees,
    program: &PreparedBuildMachineProgram,
    requester: SymbolHandle,
    storage: LayoutStorageArguments,
    facts: &layout_plans::LayoutTargetFacts,
) -> Result<LayoutCall, String> {
    let policy = if storage_is_closed(typed, storage) {
        typed.static_operand_from_type_reference(storage.policy)?
    } else {
        invariant_const_policy_operand(typed, storage)
            .ok_or("layout policy application is not closed or const-invariant")?
    };
    let requirement_symbol = storage
        .plan_requirement(typed, requester)
        .map_err(|issue| issue.message())?;
    let data = typed
        .closed_data_definition(storage.semantic_type)
        .ok_or("layout application lost its closed semantic type")?;
    let schema = legacy_reflection::layout_schema(typed, data, facts)?;
    let argument = schema::argument(&schema)?;
    // The public call entrance checks the selected plan and its body using
    // this exact policy application.
    let plan = program
        .plan_selected(
            requester,
            requester,
            &policy,
            requirement_symbol,
            [argument, BuildTimeValue::LayoutTarget(facts.clone())],
        )?
        .for_target(facts);
    Ok(LayoutCall {
        plan,
        policy,
        schema,
    })
}

#[cfg(feature = "legacy-typed-trees")]
fn evaluate_application(
    typed: &mut TypedTrees,
    program: &PreparedBuildMachineProgram,
    planned: Option<LayoutCall>,
    judged: Option<JudgedCall<'_>>,
    requester: SymbolHandle,
    storage: LayoutStorageArguments,
    scope: &FixedLayoutTargetScope,
    accounting: &mut SourceCompletionAccounting,
) -> Result<(), String> {
    let facts = scope
        .facts
        .as_ref()
        .ok_or("target has no complete layout facts")?;
    let LayoutCall {
        plan,
        policy,
        schema,
    } = match planned {
        Some(call) => call,
        None => layout_call(typed, program, requester, storage, facts)?,
    };
    let data = typed
        .closed_data_definition(storage.semantic_type)
        .ok_or("layout application lost its closed semantic type")?;
    let entry = program
        .demand_entry(&plan, judged)
        .map_err(|errors| diagnostics::join_messages(&errors))?;
    // The accepted call can use a captured body. Store the policy declaration
    // that the captured body implements in the published layout.
    let accepted = entry.accepted_source();
    let (selected, member, _) = accepted
        .named_conformance_call_member(entry.call())?
        .ok_or("layout invocation lost its selected policy member")?;
    let declared_machine = member.realization_machine;
    if selected.symbol != policy.symbol
        || typed.machine_by_symbol(declared_machine).is_none()
        || accepted
            .machine_instantiation_path(entry.symbol(), declared_machine)
            .is_none()
    {
        return Err("layout policy result lost its original source declaration".into());
    }
    let result = entry.invoke_layout_policy(
        entry.produce_invocation()?,
        InvocationTarget {
            name: Some(&scope.target),
            layout_target: Some(facts),
            carrier_layout: None,
            address_model: None,
        },
        accounting,
    )?;
    let returned = validation::returned_plan(&result.value)?;
    let validated_layout = if schema.cases.is_empty() {
        {
            let data_members = typed.data_members(data);
            let schema_fingerprint =
                crate::source_state::identity::normalized_schema_report_fingerprint(typed, data);
            validation::record_plan(
                schema_fingerprint,
                |source| {
                    let declared = data_members
                        .get(source.declaration_position as usize)
                        .and_then(|member| member.as_field())
                        .filter(|field| field.symbol == source.schema_field)
                        .or_else(|| {
                            data_members
                                .iter()
                                .filter_map(|member| member.as_field())
                                .find(|field| field.symbol == source.schema_field)
                        })
                        .ok_or_else(|| {
                            "layout field no longer belongs to its semantic schema".to_owned()
                        })?;
                    let width = match typed.primitive_type_reference(declared.type_reference) {
                        Some(crate::source_state::types::PrimitiveType::Bool) => Some(1),
                        Some(crate::source_state::types::PrimitiveType::Integer(carrier)) => {
                            Some(carrier.width())
                        }
                        Some(crate::source_state::types::PrimitiveType::F32) => Some(32),
                        Some(crate::source_state::types::PrimitiveType::F64) => Some(64),
                        _ => None,
                    };
                    Ok((declared.name.as_str(), width))
                },
                &schema.fields,
                returned,
                facts.little_endian,
            )?
        }
    } else {
        FixedStoragePlan::Tagged(tagged::placement(&schema, &returned)?)
    };
    let reflection::LayoutSchema {
        fields,
        cases,
        retired,
    } = schema;
    let data_symbol = data.symbol;
    let data_name = data.name.to_string();
    let geometry = PlanLaidGeometry {
        validated_layout,
        private_callback_demands: legacy_placements::close(
            typed,
            accepted,
            &result.private_layout_placements,
            requester,
            &policy,
            storage.semantic_type,
            program.exact_toolchain_sources(),
        )?,
    };
    legacy_placements::validate(typed, &geometry, &fields, facts)?;
    let mut case_rows = Vec::with_capacity(cases.len());
    for case in cases {
        case_rows.push(PlanLaidSchemaCase {
            symbol: case.symbol,
            key: case.key,
            identity: case.identity,
            ordinal: case.ordinal,
            fields: typed.plan_laid_schema_fields.insert_many(case.fields),
            retired: typed.plan_laid_retired_identities.insert_many(
                case.retired
                    .into_iter()
                    .map(|identity| PlanLaidRetiredIdentity { identity }),
            ),
        });
    }
    let field_symbols = fields
        .iter()
        .map(|field| field.schema_field)
        .collect::<Vec<_>>();
    let schema_argument = PlanLaidSchemaArgument {
        abi_version: match &geometry.validated_layout {
            FixedStoragePlan::Record(_) => 4,
            FixedStoragePlan::Tagged(_) => 5,
            FixedStoragePlan::Overlay { .. } => 6,
        },
        fields: typed.plan_laid_schema_fields.insert_many(fields),
        cases: typed.plan_laid_schema_cases.insert_many(case_rows),
        retired_identities: typed.plan_laid_retired_identities.insert_many(
            retired
                .into_iter()
                .map(|identity| PlanLaidRetiredIdentity { identity }),
        ),
    };
    let target_layout = PlanLaidTargetLayout {
        schema_argument: Some(schema_argument),
        target_facts: facts.clone(),
        target: crate::source_state::name::Identifier::generated(&scope.target),
        machine: declared_machine,
        geometry,
    };
    // A later target extends this same application, retaining each target's
    // schema and geometry separately. No target overwrites another's plan.
    let application_identity = typed.normalized_type_identity(storage.application);
    if let Some(index) = typed
        .plan_laid_layouts
        .iter()
        .position(|plan| typed.normalized_type_identity(plan.application) == application_identity)
    {
        let mut alternatives = match typed.plan_laid_layouts[index].realizations {
            PlanLaidRealizations::TargetInputs(span) => {
                typed.plan_laid_target_layouts.span_or_empty(span).to_vec()
            }
            PlanLaidRealizations::Invariant(_) => {
                return Err(
                    "target-specific evaluation cannot overwrite an invariant layout".into(),
                );
            }
        };
        if alternatives
            .iter()
            .any(|row| row.target.as_str() == scope.target)
        {
            return Err("layout target has more than one producing invocation".into());
        }
        alternatives.push(target_layout);
        let span = typed.plan_laid_target_layouts.insert_many(alternatives);
        let plan = &mut typed.plan_laid_layouts[index];
        plan.target_inputs.push(facts.clone());
        plan.realizations = PlanLaidRealizations::TargetInputs(span);
    } else {
        let span = typed.plan_laid_target_layouts.insert_many([target_layout]);
        typed.plan_laid_layouts.push(PlanLaidLayout {
            application: storage.application,
            semantic_type: storage.semantic_type,
            target_inputs: vec![facts.clone()],
            data_name,
            data_symbol,
            schema_symbol: data_symbol,
            schema_field_symbols: field_symbols.clone(),
            field_symbols,
            policy_symbol: policy.symbol,
            policy_plan_machine_symbol: declared_machine,
            schema_argument: None,
            realizations: PlanLaidRealizations::TargetInputs(span),
        });
    }
    Ok(())
}
