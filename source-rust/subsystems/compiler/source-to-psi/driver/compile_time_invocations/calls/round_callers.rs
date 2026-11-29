//! Calls in a round see the same declarations. Freeze one source per deployment.
//! Reflected layouts share a checked policy and its published code. Each
//! generated caller keeps its own input values, requester, and execution account.
//! If the group fails to lower or check, judging each call alone preserves the
//! source diagnostic for the first failed request.

use std::sync::atomic::{AtomicBool, Ordering};

use diagnostics::Diagnostic;
use symbols::SymbolHandle;

use super::typed_call::TypedCall;
use crate::compile_time_invocations::BuildTimeValue;
use crate::driver::judge_lowered_source::SettledSource;
use crate::source_state::TypedTrees;
use crate::source_state::callable_signature_shapes::CallableDeclaration;
use crate::source_state::expression::{StaticMachineArgument, TableCallExpression};
use prepared_typed_trees_to_lowered_program::PreparedTypedTrees;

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
    pub(super) fn is_access_policy(&self, source: &TypedTrees) -> bool {
        let PlannedCallee::Requirement(symbol) = self.callee else {
            return false;
        };
        let template = source
            .closed_requirement_application(symbol)
            .map_or(symbol, |a| a.template);
        self.selected.is_some()
            && source.core_vocabulary(template)
                == Some(language_core::core_vocabulary::CoreVocabulary::AccessPolicyPlan)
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
        plans: Vec<PlannedCall>,
        mut add: impl FnMut(&mut TypedTrees, &PlannedCall) -> Result<TypedCall, Vec<Diagnostic>>,
        mut judge: impl FnMut(PreparedTypedTrees, &[SymbolHandle]) -> Option<PolicyProgram>,
    ) -> Option<Self> {
        let mut unique: Vec<PlannedCall> = Vec::new();
        for plan in plans {
            if !unique.iter().any(|existing| {
                existing.requester == plan.requester
                    && existing.callee == plan.callee
                    && existing.selected == plan.selected
            }) {
                unique.push(plan);
            }
        }
        while !unique.is_empty() {
            let mut probe = source.clone();
            let mut typed = Vec::with_capacity(unique.len());
            let refused = unique.iter().position(|plan| match add(&mut probe, plan) {
                Ok(caller) if caller.schema_input && caller.schema_type.is_some() => {
                    typed.push(caller);
                    false
                }
                _ => true,
            });
            if let Some(position) = refused {
                unique.remove(position);
                continue;
            }
            let frozen = SettledSource::materialized_call(probe).freeze().ok()?;
            let entries: Vec<_> = typed.iter().map(|caller| caller.caller).collect();
            let layout = judge(frozen.program, &entries)?;
            let callers = unique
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
            return Some(Self { layout, callers });
        }
        None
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
    checked: Option<(terminal_codec::TerminalPublication, PolicyProgram)>,
    access_plans: bool,
    target: Option<layout_plans::LayoutTargetFacts>,
    frozen: PreparedTypedTrees,
    callers: Vec<SharedCaller>,
}

struct SharedCaller {
    plan: PlannedCall,
    typed: TypedCall,
    /// Set when a value takes this caller. A caller is judged for at most
    /// one value, so two values with equal plans still get a caller each.
    taken: AtomicBool,
}

impl RoundCallers {
    /// Adds each plan's caller to one copy of `source` per deployment and
    /// freezes each copy. `add` builds one caller into a copy.
    ///
    /// A copy holding fewer than two callers saves nothing, so its calls
    /// stay alone. When a caller cannot be added, its partial caller would
    /// stay in the copy, so the copy is rebuilt without that plan.
    pub(super) fn freeze(
        source: &TypedTrees,
        plans: Vec<PlannedCall>,
        mut add: impl FnMut(&mut TypedTrees, &PlannedCall) -> Result<TypedCall, Vec<Diagnostic>>,
    ) -> Self {
        let mut partitions = Vec::<(
            Option<layout_plans::LayoutTargetFacts>,
            bool,
            Vec<PlannedCall>,
        )>::new();
        for plan in plans {
            let access_plan = plan.is_access_policy(source);
            match partitions
                .iter_mut()
                .find(|(target, access, _)| *target == plan.target && *access == access_plan)
            {
                Some((_, _, members)) => members.push(plan),
                None => partitions.push((plan.target.clone(), access_plan, vec![plan])),
            }
        }
        let mut groups = Vec::with_capacity(partitions.len());
        for (target, access_plans, mut members) in partitions {
            while members.len() > 1 {
                let mut probe = source.clone();
                let mut typed = Vec::with_capacity(members.len());
                let refused = members.iter().position(|plan| match add(&mut probe, plan) {
                    Ok(caller) => {
                        typed.push(caller);
                        false
                    }
                    Err(_) => true,
                });
                if let Some(position) = refused {
                    members.remove(position);
                    continue;
                }
                // A copy that does not freeze leaves every call to be judged
                // alone, where each one reports its own preparation refusal.
                if let Ok(frozen) = SettledSource::materialized_call(probe).freeze() {
                    groups.push(CallerGroup {
                        checked: None,
                        access_plans,
                        target,
                        frozen: frozen.program,
                        callers: members
                            .into_iter()
                            .zip(typed)
                            .map(|(plan, typed)| SharedCaller {
                                plan,
                                typed,
                                taken: AtomicBool::new(false),
                            })
                            .collect(),
                    });
                }
                break;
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
            let publication = if group.access_plans {
                terminal_codec::TerminalPublication::Invocation
            } else {
                terminal_codec::TerminalPublication::LayoutPolicyInvocation
            };
            let entries: Vec<_> = group
                .callers
                .iter()
                .filter(|caller| group.access_plans || caller.typed.schema_input)
                .map(|caller| caller.typed.caller)
                .collect();
            if entries.len() > 1 {
                group.checked = judge(group.frozen.clone(), &entries, publication)
                    .map(|program| (publication, program));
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
                                .taken
                                .compare_exchange(false, true, Ordering::Relaxed, Ordering::Relaxed)
                                .is_ok()
                    })
                    .map(|caller| (group, caller))
            })?;
        let program = match &group.checked {
            Some((mode, checked))
                if publication == *mode && (group.access_plans || caller.typed.schema_input) =>
            {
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
