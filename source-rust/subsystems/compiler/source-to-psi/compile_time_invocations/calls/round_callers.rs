//! Calls in a round see the same declarations. Freeze one source per deployment.
//! Reflected layouts share a checked policy and its published code. Each
//! generated caller keeps its own input values, requester, and execution account.
//! If the group fails to lower or check, judging each call alone preserves the
//! source diagnostic for the first failed request.

use std::sync::atomic::{AtomicUsize, Ordering};

use diagnostics::Diagnostic;
use symbols::SymbolHandle;

use super::typed_call::TypedCall;
use crate::compile_time_invocations::BuildTimeValue;
use crate::driver::judge_lowered_source::SettledSource;
use crate::source_state::TypedTrees;
use crate::source_state::callable_signature_shapes::CallableDeclaration;
use crate::source_state::expression::{StaticMachineArgument, TableCallExpression};
use crate::source_state::references::{ComputationDependencyRows, DeclarationSelection};
use prepared_source::PreparedTypedTrees;

pub(super) struct CallScopeContext<'a> {
    pub base_machine_count: usize,
    pub source_dependencies: Option<&'a ComputationDependencyRows>,
    pub fallback_demanded: Option<&'a DeclarationSelection>,
}

pub(super) fn tight_scope_for_probe(
    probe: &TypedTrees,
    context: &CallScopeContext<'_>,
    caller_roots: &[SymbolHandle],
    plans: &[PlannedCall],
) -> Option<DeclarationSelection> {
    tight_scope_for_plans(probe, context, caller_roots, plans.iter())
}

fn tight_scope_for_plans<'a>(
    probe: &TypedTrees,
    context: &CallScopeContext<'_>,
    caller_roots: &[SymbolHandle],
    plans: impl ExactSizeIterator<Item = &'a PlannedCall>,
) -> Option<DeclarationSelection> {
    let Some(dependencies) = context.source_dependencies else {
        return context.fallback_demanded.cloned();
    };
    let extra_machines = (context.base_machine_count..probe.machines().len())
        .filter_map(|index| probe.machines().get(index));
    let mut roots = Vec::with_capacity(caller_roots.len() + plans.len() * 2);
    roots.extend_from_slice(caller_roots);
    for plan in plans {
        match plan.callee {
            PlannedCallee::Machine(symbol) | PlannedCallee::Requirement(symbol) => {
                if symbol.is_valid() {
                    roots.push(symbol);
                }
            }
        }
        if let Some((selection, _)) = &plan.selected
            && selection.symbol.is_valid()
        {
            roots.push(selection.symbol);
        }
    }
    dependencies
        .closure_with_extra_machines(probe, extra_machines, roots, &[])
        .ok()
        .or_else(|| context.fallback_demanded.cloned())
}

/// The declaration a planned call reaches.
#[derive(Debug, Clone, PartialEq)]
pub(super) enum PlannedCallee {
    /// A machine called directly.
    Machine(SymbolHandle),
    /// The public requirement of a trait, called through a selected
    /// implementation.
    Requirement(SymbolHandle),
}

/// Everything the generated caller of one call is built from. Two calls with
/// equal plans get equal callers, so a plan made before the round finds the
/// caller frozen for it when the value is evaluated.
#[derive(Debug, Clone, PartialEq)]
pub(crate) struct PlannedCall {
    pub(super) requester: SymbolHandle,
    pub(super) callee: PlannedCallee,
    pub(super) call: TableCallExpression,
    pub(super) arguments: std::sync::Arc<[BuildTimeValue]>,
    pub(super) selected: Option<(StaticMachineArgument, SymbolHandle)>,
    /// The deployment whose layout facts the call carries. Calls for
    /// different deployments are never frozen together.
    pub(super) target: Option<layout_plans::LayoutTargetFacts>,
}

impl PlannedCall {
    fn policy_publication(
        &self,
        source: &TypedTrees,
    ) -> Option<terminal_codec::TerminalPublication> {
        use language_core::core_vocabulary::CoreVocabulary;
        use terminal_codec::TerminalPublication;
        let PlannedCallee::Requirement(symbol) = self.callee else {
            return None;
        };
        self.selected.as_ref()?;
        let template = source
            .closed_requirement_application(symbol)
            .map_or(symbol, |application| application.template);
        match source.core_vocabulary(template)? {
            CoreVocabulary::AccessPolicyPlan => Some(TerminalPublication::Invocation),
            CoreVocabulary::FixedLayoutPlan => Some(TerminalPublication::LayoutPolicyInvocation),
            _ => None,
        }
    }

    /// This call made for `target`'s deployment.
    pub(crate) fn for_target(mut self, target: &layout_plans::LayoutTargetFacts) -> Self {
        self.target = Some(target.clone());
        self
    }

    pub(super) fn declaration<'source>(
        &self,
        source: &'source TypedTrees,
    ) -> Result<CallableDeclaration<'source>, Vec<Diagnostic>> {
        match self.callee {
            PlannedCallee::Machine(machine) => Ok(CallableDeclaration::Machine(machine)),
            PlannedCallee::Requirement(requirement) => source
                .trait_machine_signature(requirement)
                .map(|(_, signature)| CallableDeclaration::Signature(signature))
                .ok_or_else(|| {
                    super::invocation_error(
                        "selected source invocation needs a public requirement declaration",
                    )
                }),
        }
    }
}

pub(crate) struct SharedLayoutPolicies {
    layout: PolicyProgram,
    callers: Vec<SharedLayoutCaller>,
}

pub(super) struct SharedLayoutCaller {
    requester: SymbolHandle,
    callee: PlannedCallee,
    selected: Option<(StaticMachineArgument, SymbolHandle)>,
    pub(super) caller: SymbolHandle,
    pub(super) call: crate::source_state::expression::ExpressionHandle,
    pub(super) schema_type: crate::source_state::types::TypeReferenceHandle,
}

impl SharedLayoutPolicies {
    /// Freeze, lower, check, and publish all reflected layout-policy callers
    /// across all rounds and targets in one compilation. Each invocation still
    /// supplies and validates its own concrete Schema and LayoutTarget values.
    pub(super) fn build(
        source: &TypedTrees,
        scope: &CallScopeContext<'_>,
        plans: Vec<PlannedCall>,
        mut add: impl FnMut(&mut TypedTrees, &PlannedCall) -> Result<TypedCall, Vec<Diagnostic>>,
        mut judge: impl FnMut(PreparedTypedTrees, &[SymbolHandle]) -> Option<PolicyProgram>,
    ) -> Option<Self> {
        let mut unique: Vec<PlannedCall> = Vec::with_capacity(plans.len());
        for plan in plans {
            if !unique.iter().any(|existing| {
                existing.requester == plan.requester
                    && existing.callee == plan.callee
                    && existing.selected == plan.selected
            }) {
                unique.push(plan);
            }
        }
        if unique.is_empty() {
            return None;
        }
        let mut probe = source.clone();
        let mut valid_plans = Vec::with_capacity(unique.len());
        let mut typed = Vec::with_capacity(unique.len());
        let mut had_refusal = false;
        for plan in unique {
            match add(&mut probe, &plan) {
                Ok(caller) if caller.schema_type.is_some() => {
                    valid_plans.push(plan);
                    typed.push(caller);
                }
                _ => {
                    had_refusal = true;
                }
            }
        }
        if valid_plans.is_empty() {
            return None;
        }
        if had_refusal {
            probe = source.clone();
            typed.clear();
            for plan in &valid_plans {
                let Ok(caller) = add(&mut probe, plan) else {
                    return None;
                };
                caller.schema_type?;
                typed.push(caller);
            }
        }
        let entries: Vec<_> = typed.iter().map(|caller| caller.caller).collect();
        let scoped = tight_scope_for_probe(&probe, scope, &entries, &valid_plans);
        let frozen = SettledSource::materialized_call_in_scope(probe, scoped.as_ref(), &entries)
            .freeze()
            .ok()?;
        let layout = judge(frozen.program, &entries)?;
        let callers = valid_plans
            .into_iter()
            .zip(typed)
            .map(|(plan, caller)| SharedLayoutCaller {
                requester: plan.requester,
                callee: plan.callee,
                selected: plan.selected,
                caller: caller.caller,
                call: caller.call,
                schema_type: caller.schema_type.expect("checked schema_type above"),
            })
            .collect();
        Some(Self { layout, callers })
    }

    pub(super) fn covers(&self, plan: &PlannedCall) -> bool {
        self.callers.iter().any(|caller| {
            caller.requester == plan.requester
                && caller.callee == plan.callee
                && caller.selected == plan.selected
        })
    }

    pub(super) fn lookup(
        &self,
        plan: &PlannedCall,
    ) -> Option<(&SharedLayoutCaller, PolicyProgram)> {
        let caller = self.callers.iter().find(|caller| {
            caller.requester == plan.requester
                && caller.callee == plan.callee
                && caller.selected == plan.selected
        })?;
        Some((caller, self.layout.clone()))
    }
}

/// The callers of one round frozen together, one copy per deployment.
pub(super) struct RoundCallers {
    groups: Vec<CallerGroup>,
}

#[derive(Clone)]
pub(super) struct PolicyProgram {
    pub accepted: std::sync::Arc<checked_program_to_psi::AcceptedTerminalSource>,
    pub produced: std::sync::Arc<checked_program_to_psi::ProducedTerminalProgram>,
}

pub(super) enum CallerProgram {
    Frozen(PreparedTypedTrees),
    Checked(PolicyProgram),
}

struct CallerGroup {
    checked: Option<PolicyProgram>,
    publication: Option<terminal_codec::TerminalPublication>,
    target: Option<layout_plans::LayoutTargetFacts>,
    frozen: PreparedTypedTrees,
    callers: Vec<SharedCaller>,
}

struct SharedCaller {
    plan: PlannedCall,
    typed: TypedCall,
    /// Number of remaining matching demands this materialized caller can serve.
    remaining: AtomicUsize,
}

impl RoundCallers {
    /// Adds each distinct plan's caller to one copy of `source` per deployment
    /// and freezes each copy. `add` builds one caller into a copy.
    ///
    /// A copy holding fewer than two distinct callers saves nothing, so its
    /// calls stay alone.
    pub(super) fn freeze(
        source: &TypedTrees,
        scope: &CallScopeContext<'_>,
        plans: Vec<PlannedCall>,
        mut add: impl FnMut(&mut TypedTrees, &PlannedCall) -> Result<TypedCall, Vec<Diagnostic>>,
    ) -> Self {
        if plans.len() <= 1 {
            return Self { groups: Vec::new() };
        }
        let mut partitions = Vec::<(
            Option<layout_plans::LayoutTargetFacts>,
            Option<terminal_codec::TerminalPublication>,
            Vec<(PlannedCall, usize)>,
            usize,
        )>::new();
        for plan in plans {
            let publication = plan.policy_publication(source);
            match partitions
                .iter_mut()
                .find(|(target, mode, _, _)| *target == plan.target && *mode == publication)
            {
                Some((_, _, members, total_count)) => {
                    *total_count += 1;
                    if let Some((_, count)) =
                        members.iter_mut().find(|(existing, _)| *existing == plan)
                    {
                        *count += 1;
                    } else {
                        members.push((plan, 1));
                    }
                }
                None => partitions.push((plan.target.clone(), publication, vec![(plan, 1)], 1)),
            }
        }
        let mut groups = Vec::with_capacity(partitions.len());
        for (target, publication, members, total_count) in partitions {
            if total_count <= 1 {
                continue;
            }
            let mut probe = source.clone();
            let mut valid_members = Vec::with_capacity(members.len());
            let mut typed = Vec::with_capacity(members.len());
            let mut valid_count = 0usize;
            let mut had_refusal = false;
            for (plan, count) in members {
                match add(&mut probe, &plan) {
                    Ok(caller) => {
                        valid_count += count;
                        valid_members.push((plan, count));
                        typed.push(caller);
                    }
                    Err(_) => {
                        had_refusal = true;
                    }
                }
            }
            if valid_count <= 1 {
                continue;
            }
            if had_refusal {
                probe = source.clone();
                typed.clear();
                let mut clean_ok = true;
                for (plan, _) in &valid_members {
                    match add(&mut probe, plan) {
                        Ok(caller) => typed.push(caller),
                        Err(_) => {
                            clean_ok = false;
                            break;
                        }
                    }
                }
                if !clean_ok {
                    continue;
                }
            }
            // A copy that does not freeze leaves every call to be judged
            // alone, where each one reports its own preparation refusal.
            let caller_roots: Vec<_> = typed.iter().map(|caller| caller.caller).collect();
            let scoped = tight_scope_for_plans(
                &probe,
                scope,
                &caller_roots,
                valid_members.iter().map(|(plan, _)| plan),
            );
            if let Ok(frozen) =
                SettledSource::materialized_call_in_scope(probe, scoped.as_ref(), &caller_roots)
                    .freeze()
            {
                groups.push(CallerGroup {
                    checked: None,
                    publication,
                    target,
                    frozen: frozen.program,
                    callers: valid_members
                        .into_iter()
                        .zip(typed)
                        .map(|((plan, count), typed)| SharedCaller {
                            plan,
                            typed,
                            remaining: AtomicUsize::new(count),
                        })
                        .collect(),
                });
            }
        }
        Self { groups }
    }

    /// The entries in a policy group share code and retain separate admission
    /// and execution receipts. A failed group leaves its callers available alone.
    pub(super) fn judge_policies(
        &mut self,
        mut judge: impl FnMut(
            PreparedTypedTrees,
            &[SymbolHandle],
            terminal_codec::TerminalPublication,
        ) -> Option<PolicyProgram>,
    ) {
        for group in &mut self.groups {
            let Some(publication) = group.publication else {
                continue;
            };
            let total_demands: usize = group
                .callers
                .iter()
                .map(|caller| caller.remaining.load(Ordering::Relaxed))
                .sum();
            if total_demands > 1 {
                let entries: Vec<_> = group
                    .callers
                    .iter()
                    .map(|caller| caller.typed.caller)
                    .collect();
                group.checked = judge(group.frozen.clone(), &entries, publication);
            }
        }
    }

    pub(super) fn is_empty(&self) -> bool {
        self.groups.is_empty()
    }

    /// Takes the frozen caller planned for `plan`, if the round froze one
    /// that no other value has taken.
    pub(super) fn take(
        &self,
        plan: &PlannedCall,
        publication: terminal_codec::TerminalPublication,
    ) -> Option<(CallerProgram, TypedCall)> {
        let (group, caller) = self
            .groups
            .iter()
            .filter(|group| group.target == plan.target)
            .find_map(|group| {
                group
                    .callers
                    .iter()
                    .find(|caller| {
                        caller.plan == *plan
                            && caller
                                .remaining
                                .try_update(Ordering::Relaxed, Ordering::Relaxed, |left| {
                                    left.checked_sub(1)
                                })
                                .is_ok()
                    })
                    .map(|caller| (group, caller))
            })?;
        let program = match &group.checked {
            Some(checked) if group.publication == Some(publication) => {
                CallerProgram::Checked(checked.clone())
            }
            _ => CallerProgram::Frozen(group.frozen.clone()),
        };
        Some((program, caller.typed.clone()))
    }

    /// How many callers each frozen copy holds, in the order the copies were
    /// made. Tests read this to see what the round shared.
    #[cfg(test)]
    pub(super) fn group_sizes(&self) -> Vec<(Option<String>, usize)> {
        self.groups
            .iter()
            .map(|group| {
                (
                    group.target.as_ref().map(|facts| facts.profile.clone()),
                    group.callers.len(),
                )
            })
            .collect()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::expression::ExpressionHandle;
    use crate::test_support::{fixture_repository, schema_customer_source};

    fn test_plan(requester: SymbolHandle, callee: SymbolHandle, arg: i64) -> PlannedCall {
        PlannedCall {
            requester,
            callee: PlannedCallee::Machine(callee),
            call: TableCallExpression::default(),
            arguments: std::sync::Arc::from([BuildTimeValue::Int(arg)]),
            selected: None,
            target: None,
        }
    }

    #[test]
    fn round_callers_deduplicates_bypasses_singleton_and_replays_once_on_refusal() {
        let source = r#"
public machine first(x: u64) -> u64 reaches none { x }
public machine second(x: u64) -> u64 reaches none { x }
public machine broken(x: u64) -> u64 reaches none { x }
public machine unrelated(x: u64) -> u64 reaches none { x }
"#;
        let typed = schema_customer_source::source_with_core(
            &fixture_repository::root().join("source/library"),
            source,
            semantic_vocabulary::PackageKeyIdentity::from_digest([0xA1; 32]).unwrap(),
            &[],
        )
        .unwrap();
        let first = typed.realized_machine_named("first").unwrap().symbol;
        let second = typed.realized_machine_named("second").unwrap().symbol;
        let broken = typed.realized_machine_named("broken").unwrap().symbol;
        let unrelated = typed.realized_machine_named("unrelated").unwrap().symbol;
        let deps = ComputationDependencyRows::of(&typed);
        let scope = CallScopeContext {
            base_machine_count: typed.machines().len(),
            source_dependencies: Some(&deps),
            fallback_demanded: None,
        };

        let p1 = test_plan(first, first, 1);
        let p2 = test_plan(second, second, 2);
        let p_bad = test_plan(broken, broken, 3);

        // A single unique call appearing once bypasses freeze.
        let single_only = RoundCallers::freeze(&typed, &scope, vec![p1.clone()], |_, plan| {
            Ok(TypedCall {
                caller: plan.requester,
                schema_type: None,
                call: ExpressionHandle::invalid(),
                input_values: Vec::new(),
            })
        });
        assert!(single_only.is_empty());

        // Duplicate identical plans (`count == 2`) collapse to 1 frozen caller
        // serving both demands instead of falling back to unshared preparation.
        let mut dup_add_invocations = 0usize;
        let dup_shared =
            RoundCallers::freeze(&typed, &scope, vec![p1.clone(), p1.clone()], |_, plan| {
                dup_add_invocations += 1;
                Ok(TypedCall {
                    caller: plan.requester,
                    schema_type: None,
                    call: ExpressionHandle::invalid(),
                    input_values: Vec::new(),
                })
            });
        assert_eq!(dup_add_invocations, 1);
        assert_eq!(dup_shared.group_sizes(), vec![(None, 1)]);
        assert!(
            dup_shared
                .take(&p1, terminal_codec::TerminalPublication::Invocation)
                .is_some()
        );
        assert!(
            dup_shared
                .take(&p1, terminal_codec::TerminalPublication::Invocation)
                .is_some()
        );
        assert!(
            dup_shared
                .take(&p1, terminal_codec::TerminalPublication::Invocation)
                .is_none()
        );

        // Refused member triggers at most 1 clean replay over valid unique plans,
        // never O(K^2) retries, and `take` preserves duplicate demand counts.
        let mut add_invocations = 0usize;
        let frozen = RoundCallers::freeze(
            &typed,
            &scope,
            vec![p1.clone(), p_bad.clone(), p1.clone(), p2.clone()],
            |_, plan| {
                add_invocations += 1;
                if plan.requester == broken {
                    Err(Vec::new())
                } else {
                    Ok(TypedCall {
                        caller: plan.requester,
                        schema_type: None,
                        call: ExpressionHandle::invalid(),
                        input_values: Vec::new(),
                    })
                }
            },
        );
        assert_eq!(add_invocations, 5);
        assert_eq!(frozen.group_sizes(), vec![(None, 2)]);
        assert!(
            frozen
                .take(&p_bad, terminal_codec::TerminalPublication::Invocation)
                .is_none()
        );
        assert!(
            frozen
                .take(&p1, terminal_codec::TerminalPublication::Invocation)
                .is_some()
        );
        assert!(
            frozen
                .take(&p1, terminal_codec::TerminalPublication::Invocation)
                .is_some()
        );
        assert!(
            frozen
                .take(&p1, terminal_codec::TerminalPublication::Invocation)
                .is_none()
        );
        assert!(
            frozen
                .take(&p2, terminal_codec::TerminalPublication::Invocation)
                .is_some()
        );
        assert!(
            frozen
                .take(&p2, terminal_codec::TerminalPublication::Invocation)
                .is_none()
        );

        let tight = tight_scope_for_probe(&typed, &scope, &[first], &[p1, p2])
            .expect("tight scope from dependencies");
        assert!(tight.contains(first));
        assert!(tight.contains(second));
        assert!(!tight.contains(unrelated));
    }
}
