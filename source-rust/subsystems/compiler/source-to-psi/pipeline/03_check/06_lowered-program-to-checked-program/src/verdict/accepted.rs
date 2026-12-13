//! Accepted-closure publication helpers, advisory diagnostics, and proof-callable acceptance.

#[cfg(any(test, feature = "test-support"))]
use checked_program::{CheckedPublicationModule, PublicationError, RoutePublication};
use diagnostics::Diagnostic;
use semantic_vocabulary::MachineId;
use terminal_check_tables::Checked;
use terminal_check_tables::program::{Branch, Elaboration, SourceOrigin};

#[cfg(any(test, feature = "test-support"))]
use super::AcceptedClosure;
use crate::{Discharge, ImpossibleArm, describe, refusal};

#[cfg(any(test, feature = "test-support"))]
use checked_program::issuer::CHECKER;

#[cfg(any(test, feature = "test-support"))]
impl AcceptedClosure {
    /// The advisory diagnostics of this accepted closure, in machine order.
    /// An advisory is information about a program the route accepted: it is
    /// no part of the verdict, and nothing is proved or pruned because of
    /// it (`wiki/spec/language/state_contracts.md`, "Unreachable branches":
    /// "This is an advisory diagnostic, not an inherent language error").
    ///
    /// An expression without a normal result causes one warning at the first
    /// following statement and one note at that expression. Calls and actual
    /// uninhabited values use the same continuation rule (state_contracts.md,
    /// "Published no-return").
    pub fn advisories(&self) -> Vec<Diagnostic> {
        AcceptedProgram {
            elaboration: &self.elaboration,
            discharge: &self.discharge,
        }
        .advisories()
    }
}

/// One accepted program with the discharge that accepted it. The root closure
/// handed to publication keeps its program in a `CheckedProgram`, so its
/// advisories are read through this view like any other closure's.
pub(crate) struct AcceptedProgram<'a> {
    pub(crate) elaboration: &'a Elaboration,
    pub(crate) discharge: &'a Discharge,
}

impl<'program> AcceptedProgram<'program> {
    pub(crate) fn advisories(&self) -> Vec<Diagnostic> {
        let impossible_arms = self.impossible_arms();
        let located = |diagnostic: Diagnostic, origin: SourceOrigin| match origin {
            SourceOrigin::Authored(span) => diagnostic.with_source_span(span),
            SourceOrigin::Unpositioned(_) => diagnostic,
        };
        let mut advisories = Vec::new();
        for (machine, unreachable) in self.elaboration.unreachable_statements() {
            let owner = describe::owner(self.elaboration.names.get(machine), unreachable.call);
            advisories.push(located(
                Diagnostic::warning(format!(
                    "unreachable statement in {owner}: the preceding expression never completes normally"
                )),
                unreachable.statement,
            ));
            advisories.push(located(
                Diagnostic::note("this expression cannot complete normally"),
                unreachable.call,
            ));
        }
        // Each authored arm no arrival can take is one warning at its
        // condition, naming the arm and the premises the condition
        // contradicts (state_contracts.md, "Unreachable branches": "The
        // diagnostic identifies the branch condition and the conflicting
        // premises").
        for (machine, branches, impossible) in impossible_arms {
            if impossible.is_empty() {
                continue;
            }
            let names = self.elaboration.names.get(machine);
            for (branch, impossible) in impossible_authored_arms(branches, impossible) {
                let arm = match (names, branch.arm) {
                    (Some(names), SourceOrigin::Authored(span)) => {
                        names.arm(span).map(str::to_owned)
                    }
                    _ => None,
                }
                .unwrap_or_else(|| String::from("an arm"));
                let owner = describe::owner(names, branch.condition);
                let premises: Vec<String> = impossible
                    .premises
                    .iter()
                    .map(|premise| describe::premise(self.elaboration, machine, *premise))
                    .collect();
                let reason = if premises.is_empty() {
                    String::from("its condition can never hold")
                } else {
                    format!(
                        "its condition contradicts the facts in force here: {}",
                        premises.join(", ")
                    )
                };
                advisories.push(located(
                    Diagnostic::warning(format!(
                        "unreachable branch: {arm} in {owner} can never run; {reason}"
                    )),
                    branch.condition,
                ));
            }
        }
        // A `_` arm after arms naming every declared case of the subject is
        // an authored branch no arrival takes: lowering left it out, and it
        // is one warning at the arm (state_contracts.md, "Unreachable
        // branches").
        for (machine, arm) in self.elaboration.dead_wildcards() {
            let owner = describe::owner(self.elaboration.names.get(machine), arm);
            advisories.push(located(
                Diagnostic::warning(format!(
                    "unreachable branch: the `_` arm in {owner} can never run; an earlier arm names every declared case"
                )),
                arm,
            ));
        }
        for (_, names) in self.elaboration.names.iter() {
            for (arm, earlier) in &names.shadowed_patterns {
                advisories.push(Diagnostic::warning(
                    "unreachable branch: an earlier unconditional pattern already matches this arm"
                ).with_source_span(*arm));
                advisories.push(
                    Diagnostic::note("this earlier pattern already matches these values")
                        .with_source_span(*earlier),
                );
            }
        }
        advisories
    }

    /// The impossible arms of each authored machine with branches, in machine
    /// order. Each machine runs its own refutation searches over its own
    /// deferred inputs, and a large program has about a thousand of them, so
    /// the searches run on the invocation's workers. Outside a budget they
    /// stay on this thread: Rayon's global pool has small stacks.
    fn impossible_arms(&self) -> Vec<(MachineId, &'program [Branch], &'program [ImpossibleArm])> {
        let (elaboration, discharge): (&'program Elaboration, &'program Discharge) =
            (self.elaboration, self.discharge);
        let search = |(machine, branches): (MachineId, &'program [Branch])| {
            let discharge = discharge.machines.get(machine)?;
            let tables = elaboration.tables.machines.get(machine)?;
            let lowered = elaboration.module.machine(machine)?;
            // Advisory searches count toward no verdict, so their activity
            // is not reported.
            let mut activity = crate::ProofSearchActivity::default();
            let impossible =
                discharge
                    .branch_warnings
                    .materialize(lowered, tables, branches, &mut activity);
            Some((machine, branches, impossible))
        };
        let machines: Vec<_> = self.elaboration.authored_branches().collect();
        if worker_budget::current_workers() == 1 || machines.len() < 2 {
            return machines.into_iter().filter_map(search).collect();
        }
        use worker_budget::prelude::*;
        // Indexed collection keeps machine order; one machine per job keeps
        // the few expensive machines stealable.
        let searched: Vec<_> = machines
            .into_par_iter()
            .with_max_len(1)
            .map(search)
            .collect();
        searched.into_iter().flatten().collect()
    }
}

/// A separate invocation entry and a loop head can lower the same source arm
/// twice. Warn once for that arm only if neither occurrence can execute.
fn impossible_authored_arms<'a>(
    branches: &'a [Branch],
    impossible: &'a [ImpossibleArm],
) -> impl Iterator<Item = (&'a Branch, &'a ImpossibleArm)> {
    if impossible.is_empty() || branches.is_empty() {
        return Vec::new().into_iter();
    }
    let mut by_block: Vec<&'a ImpossibleArm> = impossible.iter().collect();
    if by_block.len() > 1 && !by_block.is_sorted_by_key(|arm| arm.block) {
        by_block.sort_unstable_by_key(|arm| arm.block);
    }
    let refutation = |block| {
        by_block
            .binary_search_by_key(&block, |arm| arm.block)
            .ok()
            .map(|position| by_block[position])
    };
    let span_key =
        |span: source_text::SourceSpan| (span.source_id.0, span.span.start, span.span.end);

    let mut reachable_spans = Vec::new();
    let mut candidates: Vec<(usize, &'a ImpossibleArm)> = Vec::new();
    for (branch_index, branch) in branches.iter().enumerate() {
        if let Some(arm) = refutation(branch.block) {
            candidates.push((branch_index, arm));
        } else if let Some(span) = branch.arm.span() {
            reachable_spans.push(span_key(span));
        }
    }
    if candidates.is_empty() {
        return Vec::new().into_iter();
    }
    if reachable_spans.len() > 1 {
        if !reachable_spans.is_sorted() {
            reachable_spans.sort_unstable();
        }
        reachable_spans.dedup();
    }

    let mut keep = vec![false; candidates.len()];
    let mut spanned_candidates = Vec::new();
    for (candidate_index, &(branch_index, _)) in candidates.iter().enumerate() {
        match branches[branch_index].arm.span() {
            None => keep[candidate_index] = true,
            Some(span) => {
                let key = span_key(span);
                if reachable_spans.binary_search(&key).is_err() {
                    spanned_candidates.push((key, candidate_index));
                }
            }
        }
    }
    if spanned_candidates.len() > 1 {
        spanned_candidates.sort_unstable_by(|left, right| {
            left.0.cmp(&right.0).then_with(|| left.1.cmp(&right.1))
        });
        spanned_candidates.dedup_by(|right, left| left.0 == right.0);
    }
    for (_, candidate_index) in spanned_candidates {
        keep[candidate_index] = true;
    }

    let selected: Vec<(&'a Branch, &'a ImpossibleArm)> = candidates
        .into_iter()
        .enumerate()
        .filter_map(|(candidate_index, (branch_index, arm))| {
            keep[candidate_index].then_some((&branches[branch_index], arm))
        })
        .collect();
    selected.into_iter()
}

#[cfg(test)]
#[test]
fn a_source_arm_with_two_entries_requires_two_refutations_and_warns_once() {
    use semantic_vocabulary::BlockId;
    use source_text::{SourceId, SourceSpan, Span};

    let source = SourceOrigin::Authored(SourceSpan::new(SourceId(1), Span::new(4, 8)));
    let second_source = SourceOrigin::Authored(SourceSpan::new(SourceId(1), Span::new(12, 20)));
    let blocks = [BlockId::new(2).unwrap(), BlockId::new(7).unwrap()];
    let branches = blocks.map(|block| Branch {
        block,
        decided_in: BlockId::new(1).unwrap(),
        arm: source,
        condition: source,
    });
    let impossible = blocks.map(|block| ImpossibleArm {
        block,
        premises: Vec::new(),
    });
    assert_eq!(
        impossible_authored_arms(&branches, &impossible[..1]).count(),
        0
    );
    assert_eq!(
        impossible_authored_arms(&branches, &impossible[1..]).count(),
        0
    );
    let warned: Vec<_> = impossible_authored_arms(&branches, &impossible).collect();
    assert_eq!(warned.len(), 1);
    assert_eq!(warned[0].0.block, blocks[0]);

    // Preserves authored branch order across distinct spans and unspanned arms.
    let mixed_branches = [
        Branch {
            block: BlockId::new(10).unwrap(),
            decided_in: BlockId::new(1).unwrap(),
            arm: second_source,
            condition: second_source,
        },
        Branch {
            block: BlockId::new(11).unwrap(),
            decided_in: BlockId::new(1).unwrap(),
            arm: source,
            condition: source,
        },
        Branch {
            block: BlockId::new(12).unwrap(),
            decided_in: BlockId::new(1).unwrap(),
            arm: second_source,
            condition: second_source,
        },
    ];
    let mixed_impossible = [
        ImpossibleArm {
            block: BlockId::new(12).unwrap(),
            premises: Vec::new(),
        },
        ImpossibleArm {
            block: BlockId::new(10).unwrap(),
            premises: Vec::new(),
        },
        ImpossibleArm {
            block: BlockId::new(11).unwrap(),
            premises: Vec::new(),
        },
    ];
    let mixed_blocks: Vec<_> = impossible_authored_arms(&mixed_branches, &mixed_impossible)
        .map(|(branch, _)| branch.block)
        .collect();
    assert_eq!(
        mixed_blocks,
        vec![BlockId::new(10).unwrap(), BlockId::new(11).unwrap()]
    );
}

#[cfg(any(test, feature = "test-support"))]
impl AcceptedClosure {
    pub fn prepare_publication(&self) -> Result<CheckedPublicationModule, PublicationError> {
        checked_program::prepare_accepted_publication(
            CHECKER,
            &self.elaboration,
            &self.seals,
            self.optimization.as_ref(),
        )
    }

    pub fn publish(&self) -> Result<RoutePublication, PublicationError> {
        self.prepare_publication()?.publish()
    }

    pub fn publish_invocation(
        &self,
    ) -> Result<RoutePublication<terminal_codec::InvocationTerminalCode>, PublicationError> {
        self.prepare_publication()?.publish_invocation()
    }
}

/// Reading a callable states its declaration but does not accept its
/// body. Publish that status only for the same discharged machine and
/// declaration this closure owns. This neither establishes its input
/// premises nor admits a later invocation under them.
pub(super) fn accept_proof_callables(
    elaboration: &mut Elaboration,
    discharge: &Discharge,
) -> Checked<()> {
    use terminal_check_tables::{Construct, RefusalReason};
    use terminal_psi::{ProofCallableAssociation, ProofScopeDeclaration, TargetMachineCallable};

    let bodies_source = &elaboration.module.machines;
    let sources_machines = &elaboration.sources;
    let scope = &mut elaboration.module.scalars.scalar_applications.proof_scope;
    let invalid = |machine, detail: &str| {
        refusal(
            RefusalReason::ForeignIdentity,
            machine,
            Construct::Machine,
            detail,
        )
    };
    let first = bodies_source
        .first()
        .map(|body| body.id)
        .unwrap_or_else(|| MachineId::new(1).expect("1 is nonzero"));
    let mut bodies = scope
        .callables
        .iter()
        .filter_map(|(_, association)| match association {
            ProofCallableAssociation::Callable {
                declaration,
                callable: TargetMachineCallable::Machine(machine),
            } => Some((*declaration, *machine)),
            _ => None,
        })
        .collect::<Vec<_>>();
    bodies.sort_unstable_by_key(|(declaration, _)| *declaration);
    if bodies.windows(2).any(|rows| rows[0].0 == rows[1].0) {
        return Err(invalid(
            first,
            "proof callable has competing accepted body associations",
        ));
    }
    let mut headers = scope
        .callable_headers
        .iter()
        .map(|(handle, header)| (header.declaration, handle))
        .collect::<Vec<_>>();
    headers.sort_unstable_by_key(|(declaration, _)| *declaration);
    if headers.windows(2).any(|rows| rows[0].0 == rows[1].0) {
        return Err(invalid(
            first,
            "proof callable has competing declaration headers",
        ));
    }
    for (declaration, _) in &bodies {
        if headers
            .binary_search_by_key(declaration, |(declaration, _)| *declaration)
            .is_err()
        {
            return Err(invalid(
                first,
                "accepted proof body has no exact declaration header",
            ));
        }
    }
    let mut non_tail_ranked_decls = Vec::new();
    for (declaration, handle) in headers {
        let header = scope.callable_headers.get_mut(handle);
        let Ok(position) =
            bodies.binary_search_by_key(&declaration, |(declaration, _)| *declaration)
        else {
            if header.supplies_checked_body {
                return Err(invalid(
                    first,
                    "proof callable claims an accepted body without this closure's machine association",
                ));
            }
            continue;
        };
        let machine = bodies[position].1;
        let body = usize::try_from(machine.get() - 1)
            .ok()
            .and_then(|position| bodies_source.get(position))
            .filter(|body| body.id == machine)
            .ok_or_else(|| invalid(first, "proof callable lost its accepted source declaration"))?;
        let accepted = body
            .declaration
            .as_ref()
            .ok_or_else(|| invalid(first, "proof callable lost its accepted source declaration"))?;
        if discharge.machines.get(machine).is_none() {
            return Err(invalid(
                first,
                "proof callable has no discharged body in this closure",
            ));
        }
        let position = header
            .declaration
            .0
            .checked_sub(1)
            .and_then(|position| usize::try_from(position).ok())
            .ok_or_else(|| invalid(first, "proof callable has no declaration coordinate"))?;
        if !matches!(scope.declarations.storage_slice().get(position), Some(ProofScopeDeclaration::Callable(saved)) if saved == accepted)
            || header.callable.as_ref().ok() != Some(&accepted.callable)
        {
            return Err(invalid(
                first,
                "proof callable differs from this closure's accepted declaration",
            ));
        }
        let has_checked_non_tail_rank = body.contract.termination
            == semantic_vocabulary::Termination::Terminates
            && sources_machines.get(machine).is_some_and(|source| {
                source.predicate_establishments.iter().any(|(_, kind)| {
                    matches!(
                        kind,
                        terminal_check_tables::program::EstablishedCondition::RankDecrease
                    )
                })
            });
        header.supplies_checked_body = true;
        if let Ok(facts) = &mut header.compiler_evaluation {
            // The accepted ranking covers every reachable local cycle and
            // has discharged every rank comparison. Checked non-tail ranked
            // compile-time machines also discharge strict descent at each call.
            facts.local_terminates |= body.ranked_scc.is_some() || has_checked_non_tail_rank;
        }
        if has_checked_non_tail_rank {
            non_tail_ranked_decls.push(declaration);
        }
    }
    if !non_tail_ranked_decls.is_empty() {
        non_tail_ranked_decls.sort_unstable();
        non_tail_ranked_decls.dedup();
        let mut already_recorded = Vec::new();
        for (_, component) in scope.recursive_components.iter() {
            for &member in scope.recursive_members.span_or_empty(component.members) {
                already_recorded.push(member.0);
            }
        }
        already_recorded.sort_unstable();
        already_recorded.dedup();
        let fresh: Vec<_> = non_tail_ranked_decls
            .into_iter()
            .filter(|decl| already_recorded.binary_search(&decl.0).is_err())
            .collect();
        if !fresh.is_empty() {
            let mut recorded_calls = Vec::new();
            for &caller in &fresh {
                let Some(machine_row) = scope
                    .calls
                    .machines()
                    .iter()
                    .find_map(|(_, row)| (row.machine == caller).then_some(row))
                else {
                    continue;
                };
                let edges = scope.calls.calls.span_or_empty(machine_row.calls);
                for (ordinal, edge) in edges.iter().enumerate() {
                    let Some(callee) = scope.plan.machines.iter().find_map(|(_, row)| {
                        (row.machine == edge.callee
                            || scope
                                .plan
                                .symbols
                                .span_or_empty(row.states)
                                .contains(&edge.callee))
                        .then_some(row.machine)
                    }) else {
                        continue;
                    };
                    if fresh.binary_search(&callee).is_ok()
                        && let Ok(call_ordinal) = u32::try_from(ordinal)
                    {
                        recorded_calls.push(terminal_psi::ProofCheckedRecursiveCall {
                            caller,
                            call_ordinal,
                            callee,
                        });
                    }
                }
            }
            if !recorded_calls.is_empty() {
                let members = scope.recursive_members.insert_many(fresh);
                let calls = scope.recursive_calls.insert_many(recorded_calls);
                scope
                    .recursive_components
                    .insert(terminal_psi::ProofCheckedRecursiveComponent { members, calls });
            }
        }
    }
    Ok(())
}
