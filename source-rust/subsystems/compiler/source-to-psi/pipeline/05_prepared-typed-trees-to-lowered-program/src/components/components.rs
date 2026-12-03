/*
Call components: which machines lie on a call cycle, and whether the cycle is
one this crate lowers. A component is a strongly connected set of machines in
the call graph of the bodies read: one machine that calls itself, or several
that reach each other.

`wiki/spec/language/termination.md`, "Calls and productive loops": "Runtime
recursive call cycles are tail-position only and lower to constant-stack
iteration." and "A productive terminal-transfer cycle without a termination
promise may run forever and owes no rank". So a component is lowered as a
loop (`lower`: one head block per member, a jump for each call between
members) when every call between its members stands in terminal position,
where the call's result completes the caller. Source nesting plays no part:
`wiki/spec/terminal-psi/control_flow.md`, "Source nesting does not bound the
component or justify any edge." The lowered graph checks its invocation's
published guarantees at every normal return. A jump within the component
supplies no callee guarantee. An ordinary invocation that needs no owned
storage or result proof can enter one of these loops through its checked
callee. The receiver retains the loop so every later iteration stays local.

Everything else about a cycle that the loops lane has not yet served is
refused here by name, as `Unsupported`, before anything is lowered
(`wiki/drafts/designs/loops_recursion_termination_lane.md`, "Slices").
*/

use arena::IdTable;
use language_core::ReferenceAccess;
use semantic_vocabulary::MachineId;
use terminal_check_tables::{Checked, Construct};
use terminal_psi::CrashRouteGuard;

use crate::body::{
    Body, Borrowed, CallTarget, CrashCeiling, Expression, ExpressionKind, Regions, Signature,
    Statement, Target, Termination, ValueType,
};
use crate::{Unserved, refuse};

mod constant_inputs;
pub(crate) use constant_inputs::ForwardedConsts;
mod frame_types;
pub(crate) use frame_types::{FoldedFrameTypes, FrameTypeMap};
mod graph;
pub(crate) use graph::Components;
mod rankings;

/// All call occurrences in body order, grouped by caller without one allocation
/// per machine. Graph discovery and cycle admission borrow the same occurrences.
struct CallGraph<'body> {
    sites: Vec<CallSite<'body>>,
    offsets: Vec<usize>,
    /// Exact Build input occurrences currently require one emitted site.
    has_designated: Vec<bool>,
}

enum BodyWalk<'body, 'out> {
    Calls {
        sites: &'out mut Vec<CallSite<'body>>,
        has_designated: bool,
    },
    Direct {
        signature: &'out Signature,
        candidates: &'out [bool],
        observes_scalar_field: bool,
        borrows_from_inputs: bool,
    },
}

impl CallGraph<'_> {
    fn calls(&self, machine: usize) -> &[CallSite<'_>] {
        &self.sites[self.offsets[machine]..self.offsets[machine + 1]]
    }
}

/// One call in a body: its callee, and whether its result completes the
/// caller.
struct CallSite<'body> {
    callee: MachineId,
    terminal: bool,
    required_contract: Option<semantic_vocabulary::ContractId>,
    arguments: &'body [Expression],
    proof_arguments: &'body [crate::body::ProofSupply],
}

/// Refuses `machine`, which guarantees termination, because it reaches the
/// unranked cycle through `cycle` (possibly itself). `wiki/spec/language/termination.md`:
/// "A cyclic terminating body must supply its `terminates by` witness" and
/// "An unranked cyclic body must declare `terminates?`". When `describe`
/// names the machines, the refusal says which machine promised and which
/// cycle it reaches, and points at the promising machine's declaration, so
/// the author can tell where the witness or the opt-out belongs.
fn unranked_cycle(
    machine: MachineId,
    cycle: MachineId,
    describe: &dyn Fn(MachineId) -> Option<(String, crate::SourceOrigin)>,
) -> terminal_check_tables::Refusal {
    const RULE: &str = "recursive machine-call cycle has no ordinary termination proof";
    let Some((caller, at)) = describe(machine) else {
        return crate::reject(
            machine,
            crate::SourceOrigin::of(source_text::SourceSpan::default()),
            RULE,
        );
    };
    let place = if cycle == machine {
        format!("machine `{caller}` lies on the cycle and guarantees termination")
    } else {
        let member = describe(cycle).map_or_else(|| String::from("<unnamed>"), |(name, _)| name);
        format!(
            "machine `{caller}` guarantees termination and reaches the cycle through `{member}`"
        )
    };
    crate::reject(
        machine,
        at,
        format!(
            "{RULE}: {place}; give each machine on the cycle a `terminates by` witness, \
             or declare `terminates?` on the cycle and on every machine that reaches it"
        ),
    )
}

pub(crate) fn index(machine: MachineId) -> usize {
    usize::try_from(machine.get() - 1).unwrap_or(usize::MAX)
}

/// The call components of the bodies read, before any cycle is judged, so a
/// test can settle outcomes (`outcome::outcomes`) over a cycle that lowering
/// would refuse. Compilation settles over the admitted `components` table.
#[cfg(test)]
pub(crate) fn discover(bodies: &IdTable<MachineId, Body>) -> Checked<Components> {
    Ok(call_graph(bodies)?.1)
}

fn call_graph(bodies: &IdTable<MachineId, Body>) -> Checked<(CallGraph<'_>, Components)> {
    let count = bodies.len();
    let mut calls = CallGraph {
        sites: Vec::with_capacity(count),
        offsets: Vec::with_capacity(count + 1),
        has_designated: Vec::with_capacity(count),
    };
    calls.offsets.push(0);
    for (machine, body) in bodies.iter() {
        let start = calls.sites.len();
        let mut walk = BodyWalk::Calls {
            sites: &mut calls.sites,
            has_designated: false,
        };
        statements(&body.statements, &mut walk);
        calls.has_designated.push(matches!(
            walk,
            BodyWalk::Calls {
                has_designated: true,
                ..
            }
        ));
        if calls.sites[start..]
            .iter()
            .any(|site| index(site.callee) >= count)
        {
            return Err(refuse(
                machine,
                Construct::Machine,
                Unserved::Call("callee outside the module"),
            ));
        }
        calls.offsets.push(calls.sites.len());
    }
    let machines: Vec<_> = bodies.keys().collect();
    let table = Components::discover(&calls, &machines);
    Ok((calls, table))
}

pub(crate) fn components<'a>(
    bodies: &IdTable<MachineId, Body>,
    signatures: &mut IdTable<MachineId, Signature>,
    theorems: &[terminal_psi::TheoremParameter],
    const_scopes: impl Iterator<Item = (MachineId, &'a [crate::read::ConstBinding])>,
    allow_nontail_ranked: bool,
    runtime_entry: Option<MachineId>,
    describe: &dyn Fn(MachineId) -> Option<(String, crate::SourceOrigin)>,
) -> Checked<Components> {
    let (calls, mut table) = call_graph(bodies)?;
    rankings::carry(&calls, &table, signatures)?;
    let ranked = bodies
        .keys()
        .map(|machine| {
            terminal_check_tables::row(signatures, machine, machine, Construct::Machine)
                .map(|signature| signature.ranking.is_some())
        })
        .collect::<Checked<Vec<_>>>()?;
    table.rank(&calls, &ranked);
    // When compiling a runtime product with an explicit entry, machines not
    // reachable from that entry (e.g. compile-time-only helpers) may still use
    // ranked non-tail recursion; runtime-reachable recursion remains tail-only.
    let mut runtime_reachable = vec![!allow_nontail_ranked; bodies.len()];
    if !allow_nontail_ranked
        && let Some(entry_id) = runtime_entry
        && index(entry_id) < bodies.len()
    {
        runtime_reachable.fill(false);
        let mut stack = vec![index(entry_id)];
        runtime_reachable[index(entry_id)] = true;
        while let Some(current) = stack.pop() {
            for site in calls.calls(current) {
                let callee = index(site.callee);
                if !std::mem::replace(&mut runtime_reachable[callee], true) {
                    stack.push(callee);
                }
            }
        }
    }
    let mut non_tail_ranked = Vec::new();
    for (machine, body) in bodies.iter() {
        let this = index(machine);
        let signature =
            terminal_check_tables::row(signatures, machine, machine, Construct::Machine)?;
        let members = table.members(machine)?;
        let unserved = |what| Err(refuse(machine, Construct::Machine, what));
        // A promise depends on every reachable cyclic member retaining its
        // own measure. The graph propagates missing witnesses once; lowering
        // and the control judgment still prove their actual edge comparisons.
        if signature.termination == Termination::Promised && table.reaches_unranked_cycle(this) {
            let cycle = table.unranked_cycle_member(&calls, this).unwrap_or(machine);
            return Err(unranked_cycle(machine, cycle, describe));
        }
        if !members.is_empty() {
            let has_non_tail = calls
                .calls(this)
                .iter()
                .any(|site| !site.terminal && table.same_component(this, index(site.callee)));
            if has_non_tail {
                if runtime_reachable[this] {
                    return unserved(Unserved::Call("recursion outside a terminal position"));
                }
                if signature.termination != Termination::Promised
                    || table.reaches_unranked_cycle(this)
                {
                    return unserved(Unserved::Call(
                        "unranked recursion outside a terminal position",
                    ));
                }
                non_tail_ranked.extend_from_slice(members);
                continue;
            }
            // A frame-reusing jump cannot yet retain the public call's exact
            // invocation association. Keep that contract instead of erasing it.
            if calls.calls(this).iter().any(|site| {
                site.required_contract.is_some() && table.same_component(this, index(site.callee))
            }) {
                return unserved(Unserved::Call("selected public contract on a call cycle"));
            }
            // Every member's body is lowered beneath every member's heads, and
            // a jump to a head carries no proof argument. So a theorem formal
            // named in any member's body must mean the same implication in
            // every member, and a call around the cycle must hand each formal
            // on unchanged: the jump then keeps the proof the caller received.
            // The jump still proves the callee's substituted `requires` at the
            // head and its descent, like any other call around the cycle.
            if let Some(reason) = cyclic_theorems(&calls, &table, this, members, theorems) {
                return unserved(Unserved::Call(reason));
            }
            let rigid = |value_type: &ValueType| matches!(value_type, ValueType::Rigid(_));
            if signature.parameters.iter().any(rigid)
                || signature.result.as_ref().is_some_and(rigid)
                || body.slots.iter().any(rigid)
            {
                return unserved(Unserved::Machine(
                    "value of a type parameter on a call cycle",
                ));
            }
            if let CrashCeiling::Authored(routes) = &signature.crashes
                && routes.iter().any(|bucket| {
                    bucket
                        .alternatives
                        .iter()
                        .any(|guard| !matches!(guard, CrashRouteGuard::Truth))
                })
            {
                return unserved(Unserved::Contract("guarded crash route on a call cycle"));
            }
        }
    }
    for member in non_tail_ranked {
        table.mark_non_tail_ranked(member);
    }
    let mut forwarding = Vec::new();
    for (machine, body) in bodies.iter() {
        if table.is_non_tail_ranked(machine) {
            continue;
        }
        if needs_separate_entry(machine, body, bodies, signatures, &calls, &table)? {
            table.separate_entry(machine);
        }
        if let Some(receiver) =
            forwarding_receiver(machine, body, bodies, signatures, &calls, &table)?
        {
            table.separate_entry(receiver);
            forwarding.push(machine);
        }
    }
    // Every receiver keeps its local loop. An ordinary forwarding invocation
    // cannot enter another forwarding frame, even when several inputs qualify.
    for machine in forwarding {
        table.forward_entry(machine);
    }
    table.forwarded_consts = ForwardedConsts::discover(&calls, &table, signatures, const_scopes)?;
    share_loop_entries(bodies, signatures, &calls, &mut table)?;
    share_sub_loop_entries(bodies, signatures, &calls, &mut table)?;
    share_rank_preserving_entries(signatures, &calls, &mut table);
    Ok(table)
}

/// One receiver keeps the complete loop. An ordinary entry can reach it through
/// a bounded chain when every internal successor already reaches the receiver.
/// Each retained call must also preserve its own entry's rank under that entry's
/// contract. Lowering checks the actual value before choosing the shorter body.
fn share_rank_preserving_entries(
    signatures: &IdTable<MachineId, Signature>,
    calls: &CallGraph<'_>,
    components: &mut Components,
) {
    let mut forwarding = Vec::new();
    let mut remaining = Vec::new();
    let mut ready = Vec::new();
    for (members, cyclic) in components.callee_first() {
        if !cyclic
            || members.len() < 2
            || !members.iter().all(|&id| {
                components.can_forward(id)
                    && !calls.has_designated[index(id)]
                    && signatures.get(id).is_some_and(|signature| {
                        matches!(
                            signature.result,
                            Some(ValueType::Record(_, _, Regions::NONE))
                        ) && signature.borrowed.is_empty()
                            && signature.erased.is_empty()
                            && signature.ensures.is_empty()
                            && !signature.has_structural_guarantees()
                            && rank_formal(signature).is_some()
                    })
            })
        {
            continue;
        }
        let mut entries = members.iter().copied().filter(|&member| {
            components
                .callers(index(member))
                .any(|caller| !components.same_component(caller, index(member)))
        });
        let Some(receiver) = entries.next() else {
            continue;
        };
        if entries.next().is_some() {
            continue;
        }
        remaining.clear();
        remaining.extend(members.iter().map(|&member| {
            calls
                .calls(index(member))
                .iter()
                .filter(|site| components.same_component(index(member), index(site.callee)))
                .count()
        }));
        ready.push(receiver);
        while let Some(callee) = ready.pop() {
            for &(caller, _) in components.call_sites(index(callee)) {
                if caller == index(receiver) || !components.same_component(caller, index(receiver))
                {
                    continue;
                }
                let id = MachineId::new(caller as u64 + 1).expect("dense caller identity");
                let position = members
                    .binary_search(&id)
                    .expect("caller in this component");
                remaining[position] -= 1;
                if remaining[position] == 0 {
                    ready.push(id);
                    forwarding.push(id);
                }
            }
        }
    }
    for member in forwarding {
        components.try_rank_preserving_entry(member);
    }
}

fn rank_formal(signature: &Signature) -> Option<usize> {
    let ranking = signature.ranking.as_ref()?;
    let [measure] = ranking.measures.as_slice() else {
        return None;
    };
    let ExpressionKind::Slot(position) = measure.kind else {
        return None;
    };
    (ranking.range.is_none()
        && ranking.fixed_bounds.is_empty()
        && matches!(
            signature.parameters.get(position),
            Some(ValueType::Scalar(
                semantic_vocabulary::ScalarType::Integer(_),
                _
            ))
        ))
    .then_some(position)
}

/// A condition known only at the receiver cannot justify another entry's rank.
/// Identity of the immutable integer passed to each internal call establishes
/// preservation even for inputs the receiver never supplies.
pub(crate) fn preserves_entry_rank(
    lowered: &crate::lower::Lowered,
    members: &[MachineId],
    signatures: &IdTable<MachineId, Signature>,
) -> bool {
    use semantic_vocabulary::TargetMachineCallable;
    use terminal_check_tables::edges::{Actual, Callee};
    let Some(signature) = signatures.get(lowered.machine.id) else {
        return false;
    };
    let Some(formal) = rank_formal(signature)
        .and_then(|position| signature.formal_values().get(position).copied().flatten())
    else {
        return false;
    };
    lowered
        .tables
        .invocations
        .iter()
        .all(|(_, call)| match call.callee {
            Callee::Declared(TargetMachineCallable::Machine(callee))
                if members.binary_search(&callee).is_ok() =>
            {
                signatures
                    .get(callee)
                    .and_then(rank_formal)
                    .and_then(|position| call.actuals.get(position))
                    == Some(&Actual::Value(formal))
            }
            Callee::Declared(_) => true,
            Callee::Selected { .. } => false,
        })
}

/// An ordinary invocation can execute its first body and pass its result
/// straight back from a receiver that owns the loop. Acyclic forwarding chains
/// terminate at retained loop owners, so no traversal of a cycle can accumulate
/// calling frames. Internal-only members forward first so external entries stay
/// as the retained loop owners when possible.
fn share_loop_entries(
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    calls: &CallGraph<'_>,
    components: &mut Components,
) -> Checked<()> {
    let mut pending = Vec::new();
    let mut visited = Vec::new();
    let mut loop_receivers = Vec::new();
    for external_entries in [false, true] {
        for (machine, body) in bodies.iter() {
            let caller = index(machine);
            if components.members(machine)?.len() < 2
                || !components.can_forward(machine)
                || calls.has_designated[caller]
            {
                continue;
            }
            let has_external_caller = components
                .callers(caller)
                .any(|source| !components.same_component(source, caller));
            if has_external_caller != external_entries {
                continue;
            }
            let signature =
                terminal_check_tables::row(signatures, machine, machine, Construct::Machine)?;
            // Input loans may stay in this outer invocation. Owned local and
            // returned region-free records carry no loans into or out of this
            // forwarding frame and are never lent to internal callees (checked
            // by `call_borrows_inputs`).
            if !can_exit_loop_frame(body, signature) {
                continue;
            }
            let mut receivers = Vec::new();
            let inputs = unchanged_inputs(body, signature);
            for site in calls.calls(caller) {
                if !components.same_component(caller, index(site.callee)) {
                    continue;
                }
                if !call_borrows_inputs(site, &inputs, signature)
                    || closes_forwarding_cycle(
                        machine,
                        site.callee,
                        calls,
                        components,
                        &mut pending,
                        &mut visited,
                    )
                {
                    receivers.clear();
                    break;
                }
                receivers.push(site.callee);
            }
            if !receivers.is_empty() {
                components.forward_entry(machine);
                loop_receivers.extend(receivers);
            }
        }
    }
    for receiver in loop_receivers {
        components.retain_loop_entry(receiver);
    }
    Ok(())
}

/// Inner sub-cycles inside a larger component cannot forward away their own
/// loop, but they do not need a full copy of the enclosing component either.
/// Retain only the minimal sub-loop whose exiting calls stay acyclic in the
/// intra-component call graph and obey the same frame-exit rules as forwarding.
fn share_sub_loop_entries(
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    calls: &CallGraph<'_>,
    components: &mut Components,
) -> Checked<()> {
    let mut scc_members = Vec::new();
    for component in 0..components.component_count() {
        let (members, cyclic) = components.component_members(component);
        if !cyclic || members.len() < 2 {
            continue;
        }
        let full_anchors = members
            .iter()
            .filter(|&&member| components.shrunk_members(member).is_none())
            .count();
        if full_anchors < 2 {
            continue;
        }
        scc_members.clear();
        scc_members.extend_from_slice(members);
        let count = scc_members.len();
        let mut exit_eligible = vec![false; count];
        let mut internal_edges: Vec<Vec<(usize, bool)>> = vec![Vec::new(); count];
        for (local, &id) in scc_members.iter().enumerate() {
            let caller = index(id);
            let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
            let signature = terminal_check_tables::row(signatures, id, id, Construct::Machine)?;
            let eligible = !calls.has_designated[caller] && can_exit_loop_frame(body, signature);
            exit_eligible[local] = eligible;
            let inputs = eligible.then(|| unchanged_inputs(body, signature));
            for site in calls.calls(caller) {
                if !components.same_component(caller, index(site.callee)) {
                    continue;
                }
                let callee_local = scc_members
                    .binary_search(&site.callee)
                    .expect("same-component callee must be in member list");
                let cuttable = inputs
                    .as_deref()
                    .is_some_and(|inputs| call_borrows_inputs(site, inputs, signature));
                if let Some((_, edge_cuttable)) = internal_edges[local]
                    .iter_mut()
                    .find(|(target, _)| *target == callee_local)
                {
                    *edge_cuttable &= cuttable;
                } else {
                    internal_edges[local].push((callee_local, cuttable));
                }
            }
        }
        // Reverse edges of the effective intra-component ordinary-call graph:
        // full-component anchors have no intra-component ordinary calls.
        let mut eff_rev: Vec<Vec<usize>> = vec![Vec::new(); count];
        for (local, &id) in scc_members.iter().enumerate() {
            let Some(sub) = components.shrunk_members(id) else {
                continue;
            };
            if sub.is_empty() {
                for &(callee_local, _) in &internal_edges[local] {
                    eff_rev[callee_local].push(local);
                }
            } else {
                for &member in sub {
                    let member_local = scc_members
                        .binary_search(&member)
                        .expect("sub-loop member must be in component");
                    for &(callee_local, _) in &internal_edges[member_local] {
                        if sub.binary_search(&scc_members[callee_local]).is_err()
                            && !eff_rev[callee_local].contains(&local)
                        {
                            eff_rev[callee_local].push(local);
                        }
                    }
                }
            }
        }
        let mut reaches = vec![false; count];
        let mut in_sub = vec![false; count];
        let mut tainted = vec![false; count];
        let mut worklist = Vec::with_capacity(count);
        let mut sub_members = Vec::with_capacity(count);
        let mut exiting_targets = Vec::with_capacity(count);
        for external_entries in [false, true] {
            for m_idx in 0..count {
                let machine = scc_members[m_idx];
                if !components.retains_full_loop(machine) || !exit_eligible[m_idx] {
                    continue;
                }
                let has_external_caller = components
                    .callers(index(machine))
                    .any(|source| !components.same_component(source, index(machine)));
                if has_external_caller != external_entries {
                    continue;
                }
                reaches.fill(false);
                reaches[m_idx] = true;
                worklist.clear();
                worklist.push(m_idx);
                while let Some(node) = worklist.pop() {
                    for &pred in &eff_rev[node] {
                        if !std::mem::replace(&mut reaches[pred], true) {
                            worklist.push(pred);
                        }
                    }
                }
                in_sub.fill(false);
                tainted.fill(false);
                in_sub[m_idx] = true;
                worklist.clear();
                worklist.push(m_idx);
                let mut sub_count = 1usize;
                while let Some(node) = worklist.pop() {
                    let node_tainted = tainted[node];
                    for &(callee, cuttable) in &internal_edges[node] {
                        // A non-cuttable edge can lend local storage to its
                        // target; keep that target and everything reachable
                        // from it inside the sub-loop so local loans never
                        // cross an exiting ordinary call.
                        let edge_tainted = node_tainted || !cuttable;
                        if edge_tainted || reaches[callee] {
                            let added = !std::mem::replace(&mut in_sub[callee], true);
                            if added {
                                sub_count += 1;
                            }
                            let newly_tainted =
                                edge_tainted && !std::mem::replace(&mut tainted[callee], true);
                            if added || newly_tainted {
                                worklist.push(callee);
                            }
                        }
                    }
                }
                if sub_count == count {
                    continue;
                }
                sub_members.clear();
                exiting_targets.clear();
                for (local, &id) in scc_members.iter().enumerate() {
                    if in_sub[local] {
                        sub_members.push(id);
                        for &(callee, _) in &internal_edges[local] {
                            if !in_sub[callee] && !exiting_targets.contains(&callee) {
                                exiting_targets.push(callee);
                            }
                        }
                    }
                }
                let self_loop = internal_edges[m_idx]
                    .iter()
                    .any(|&(callee, _)| callee == m_idx);
                if sub_members.len() == 1 && !self_loop {
                    components.force_forward_entry(machine);
                } else {
                    components.retain_sub_loop(machine, &sub_members);
                }
                for &target in &exiting_targets {
                    eff_rev[target].push(m_idx);
                }
            }
        }
    }
    Ok(())
}

fn can_exit_loop_frame(body: &Body, signature: &Signature) -> bool {
    can_forward_loop_entry(body, signature)
        && matches!(
            signature.result,
            None | Some(ValueType::Scalar(..) | ValueType::Record(_, _, Regions::NONE))
        )
}

fn call_borrows_inputs(site: &CallSite<'_>, inputs: &[bool], signature: &Signature) -> bool {
    site.arguments.iter().all(|argument| match &argument.kind {
        ExpressionKind::Borrow { place, .. } => static_field_slot(place).is_some_and(|slot| {
            inputs.get(slot) == Some(&true) && signature.borrowed(slot).is_some()
        }),
        _ => matches!(
            argument.result,
            Some(ValueType::Scalar(..) | ValueType::Record(_, _, Regions::NONE))
        ),
    })
}

/// A receiver with a full loop executes subsequent transfers as block jumps.
/// Following only the entries lowered as calls therefore enumerates every way
/// the proposed forwarding call could re-enter its own frame.
fn closes_forwarding_cycle(
    caller: MachineId,
    callee: MachineId,
    calls: &CallGraph<'_>,
    components: &Components,
    pending: &mut Vec<MachineId>,
    visited: &mut Vec<MachineId>,
) -> bool {
    pending.clear();
    visited.clear();
    pending.push(callee);
    while let Some(next) = pending.pop() {
        if next == caller {
            return true;
        }
        if !components.forwards(next) || visited.contains(&next) {
            continue;
        }
        visited.push(next);
        pending.extend(calls.calls(index(next)).iter().filter_map(|site| {
            components
                .same_component(index(caller), index(site.callee))
                .then_some(site.callee)
        }));
    }
    false
}

fn can_forward_loop_entry(body: &Body, signature: &Signature) -> bool {
    body.slots
        .iter()
        .skip(signature.parameters.len())
        .all(|value| {
            matches!(
                value,
                ValueType::Scalar(..) | ValueType::Record(_, _, Regions::NONE)
            )
        })
        && signature
            .parameters
            .iter()
            .enumerate()
            .all(|(slot, value)| {
                matches!(
                    value,
                    ValueType::Scalar(..) | ValueType::Record(_, _, Regions::NONE)
                ) || signature.borrowed(slot).is_some()
            })
        && signature.erased.is_empty()
        && signature.ensures.is_empty()
        && signature.membership_requires.is_empty()
        && !signature.has_structural_guarantees()
        && signature.ranking.is_none()
        && signature.termination == Termination::Silent
}

fn can_forward_result(body: &Body, signature: &Signature) -> bool {
    has_no_owned_structural_slots(body, signature)
        && signature.erased.is_empty()
        && signature.ensures.is_empty()
        && signature.membership_requires.is_empty()
        && !signature.has_structural_guarantees()
        && signature.ranking.is_none()
        && signature.termination == Termination::Silent
}

/// Keep the first reborrow under the invocation that supplies its exact
/// shared parent. The other copies of these bodies still use the cyclic heads.
fn forwarding_receiver(
    machine: MachineId,
    body: &Body,
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    calls: &CallGraph<'_>,
    components: &Components,
) -> Checked<Option<MachineId>> {
    let caller = index(machine);
    if components.members(machine)?.is_empty() || calls.has_designated[caller] {
        return Ok(None);
    }
    let signature = terminal_check_tables::row(signatures, machine, machine, Construct::Machine)?;
    // This entry leaves no owned structural storage in an outer frame while
    // the receiver runs its component. Its normal exit owes no extra result
    // or guarantee, and the canonical heads keep their ranking evidence.
    if signature.result.is_some()
        || !can_forward_result(body, signature)
        || !signature
            .borrowed
            .iter()
            .any(|formal| formal.access == ReferenceAccess::Shared)
    {
        return Ok(None);
    }
    let internal = calls
        .calls(caller)
        .iter()
        .filter(|site| components.same_component(caller, index(site.callee)));
    let Some(first) = internal.clone().next() else {
        return Ok(None);
    };
    let receiver = first.callee;
    let receiving = terminal_check_tables::row(signatures, receiver, machine, Construct::Machine)?;
    if receiver == machine || receiving.result.is_some() || calls.has_designated[index(receiver)] {
        return Ok(None);
    }
    let caller_inputs = unchanged_inputs(body, signature);
    if !internal.clone().all(|site| {
        site.callee == receiver
            && site.arguments.iter().all(|argument| match &argument.kind {
                ExpressionKind::Borrow { place, .. } => static_field_slot(place)
                    .is_some_and(|slot| caller_inputs.get(slot) == Some(&true)),
                _ => true,
            })
    }) {
        return Ok(None);
    }
    // Component admission above already proved that these edges are terminal
    // and that they have no separately selected invocation contract.
    let receiver_body = terminal_check_tables::row(bodies, receiver, machine, Construct::Machine)?;
    let receiver_inputs = unchanged_inputs(receiver_body, receiving);
    let observations = calls.calls(index(receiver));
    for formal in &receiving.borrowed {
        let position = formal.position;
        if formal.access != ReferenceAccess::Shared || receiver_inputs.get(position) != Some(&true)
        {
            continue;
        }
        let Some(slot) = shared_argument_slot(first, position) else {
            continue;
        };
        let Some(input) = signature
            .borrowed(slot)
            .filter(|input| input.access == ReferenceAccess::Shared)
        else {
            continue;
        };
        if !internal
            .clone()
            .all(|site| shared_argument_slot(site, position) == Some(slot))
            || !cyclic_local_arrival(machine, input, bodies, signatures, calls, components)?
        {
            continue;
        }
        let reborrows = observations.iter().any(|site| {
            !site.terminal
                && site.required_contract.is_none()
                && (0..site.arguments.len())
                    .any(|argument| shared_argument_slot(site, argument) == Some(position))
        });
        if reborrows
            && observations
                .iter()
                .filter(|site| components.same_component(index(receiver), index(site.callee)))
                .all(|site| {
                    site.arguments.iter().all(|argument| {
                        independent_successor_argument(argument, &receiver_inputs, position)
                    })
                })
        {
            return Ok(Some(receiver));
        }
    }
    Ok(None)
}

fn shared_argument_slot(site: &CallSite<'_>, position: usize) -> Option<usize> {
    let ExpressionKind::Borrow {
        access: ReferenceAccess::Shared,
        place,
        ..
    } = &site.arguments.get(position)?.kind
    else {
        return None;
    };
    match place.kind {
        ExpressionKind::Slot(slot) => Some(slot),
        _ => None,
    }
}

fn unchanged_inputs(body: &Body, signature: &Signature) -> Vec<bool> {
    let mut unchanged = vec![true; signature.parameters.len()];
    for statement in &body.statements {
        let slot = match statement {
            Statement::Observe { slot, .. }
            | Statement::Bind { slot, .. }
            | Statement::Declare { slot, .. }
            | Statement::CaptureReference { slot, .. } => *slot,
            _ => continue,
        };
        if let Some(input) = unchanged.get_mut(slot) {
            *input = false;
        }
    }
    unchanged
}

/// After the first use, a cyclic successor can carry unrelated input storage
/// or by-value data with no carried lifetime. A copied scalar can observe the
/// shared input without carrying its loan into the successor.
fn independent_successor_argument(argument: &Expression, inputs: &[bool], observed: usize) -> bool {
    let other_input = |slot| slot != observed && inputs.get(slot) == Some(&true);
    match &argument.kind {
        ExpressionKind::Borrow { place, .. } => static_field_slot(place).is_some_and(other_input),
        _ => match argument.result {
            Some(ValueType::Scalar(..) | ValueType::Record(_, _, Regions::NONE)) => true,
            _ => matches!(argument.kind, ExpressionKind::Slot(slot) if other_input(slot)),
        },
    }
}

/// Keep an incoming permission's first use apart from a cyclic arrival that
/// borrows owned local storage. The checker verifies both bodies with their
/// own parent occurrences.
fn needs_separate_entry(
    machine: MachineId,
    body: &Body,
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    calls: &CallGraph<'_>,
    components: &Components,
) -> Checked<bool> {
    if components.members(machine)?.is_empty() || calls.has_designated[index(machine)] {
        return Ok(false);
    }
    let signature = terminal_check_tables::row(signatures, machine, machine, Construct::Machine)?;
    if signature.borrowed.is_empty() {
        return Ok(false);
    }
    let mut candidates = vec![false; signature.parameters.len()];
    for borrowed in &signature.borrowed {
        if borrowed.access == ReferenceAccess::Shared
            && let Some(candidate) = candidates.get_mut(borrowed.position)
        {
            *candidate =
                cyclic_local_arrival(machine, borrowed, bodies, signatures, calls, components)?;
        }
    }
    if !candidates.contains(&true) {
        return Ok(false);
    }
    let mut direct_allowed = true;
    for statement in &body.statements {
        // Only an unchanged formal has the invocation's original permission.
        let slot = match statement {
            Statement::CaptureReference { slot, .. } | Statement::Observe { slot, .. } => {
                direct_allowed = false;
                *slot
            }
            Statement::Bind { slot, .. } | Statement::Declare { slot, .. } => *slot,
            _ => continue,
        };
        if let Some(candidate) = candidates.get_mut(slot) {
            *candidate = false;
            direct_allowed = false;
        }
    }
    if !candidates.contains(&true) {
        return Ok(false);
    }
    let reborrowed = calls.calls(index(machine)).iter().any(|site| {
        !site.terminal
            && site.required_contract.is_none()
            && site.arguments.iter().any(|argument| {
                matches!(&argument.kind,
                    ExpressionKind::Borrow { access: ReferenceAccess::Shared, place, .. }
                    if matches!(place.kind, ExpressionKind::Slot(slot)
                        if candidates.get(slot) == Some(&true)))
            })
    });
    Ok(reborrowed || direct_allowed && direct_scalar_observation(body, signature, &candidates))
}

fn cyclic_local_arrival(
    machine: MachineId,
    borrowed: &Borrowed,
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    calls: &CallGraph<'_>,
    components: &Components,
) -> Checked<bool> {
    for &(caller_index, occurrence) in components.call_sites(index(machine)) {
        if !components.same_component(caller_index, index(machine)) {
            continue;
        }
        let site = &calls.sites[occurrence];
        if !site.terminal || site.required_contract.is_some() {
            continue;
        }
        let Some(Expression {
            kind: ExpressionKind::Borrow { access, place, .. },
            ..
        }) = site.arguments.get(borrowed.position)
        else {
            continue;
        };
        if *access != borrowed.access {
            continue;
        }
        let ExpressionKind::Slot(slot) = place.kind else {
            continue;
        };
        let caller = MachineId::new(caller_index as u64 + 1)
            .expect("a retained caller index has a machine identity");
        let caller_signature =
            terminal_check_tables::row(signatures, caller, machine, Construct::Machine)?;
        let caller_body = terminal_check_tables::row(bodies, caller, machine, Construct::Machine)?;
        if owned_local(caller_body, caller_signature, slot) {
            return Ok(true);
        }
    }
    Ok(false)
}

/// In a direct projection body, only an unchanged input can lend storage.
/// Scalar locals carry no storage into a cyclic successor.
fn direct_scalar_observation(body: &Body, signature: &Signature, candidates: &[bool]) -> bool {
    if !has_no_owned_structural_slots(body, signature) {
        return false;
    }
    let mut walk = BodyWalk::Direct {
        signature,
        candidates,
        observes_scalar_field: false,
        borrows_from_inputs: true,
    };
    statements(&body.statements, &mut walk);
    matches!(
        walk,
        BodyWalk::Direct {
            observes_scalar_field: true,
            borrows_from_inputs: true,
            ..
        }
    )
}

fn has_no_owned_structural_slots(body: &Body, signature: &Signature) -> bool {
    body.slots
        .iter()
        .skip(signature.parameters.len())
        .all(|value| matches!(value, ValueType::Scalar(..)))
        && signature
            .parameters
            .iter()
            .enumerate()
            .all(|(slot, value)| {
                matches!(value, ValueType::Scalar(..)) || signature.borrowed(slot).is_some()
            })
}

/// A static inline field path has one exact root. Crossing a descriptor,
/// indexing, captured aliases and computed places need another supported slice.
fn static_field_slot(mut value: &Expression) -> Option<usize> {
    loop {
        match &value.kind {
            ExpressionKind::Slot(slot) => return Some(*slot),
            ExpressionKind::Field { base, .. } => value = base,
            _ => return None,
        }
    }
}

/// Declare and by-value Bind establish local storage. A reference capture
/// instead aliases another place and supplies no owned-local evidence.
fn owned_local(body: &Body, signature: &Signature, slot: usize) -> bool {
    slot >= signature.parameters.len()
        && matches!(body.slots.get(slot), Some(ValueType::Record(..)))
        && !body.statements.iter().any(|statement| {
            matches!(statement, Statement::CaptureReference { slot: captured, .. }
                if *captured == slot)
        })
        && body.statements.iter().any(|statement| {
            matches!(statement,
                Statement::Declare { slot: established, .. }
                | Statement::Bind { slot: established, .. }
                if *established == slot)
        })
}

fn statements<'body>(statements: &'body [Statement], sites: &mut BodyWalk<'body, '_>) {
    for statement in statements {
        match statement {
            Statement::Observe { value, .. }
            | Statement::Bind { value, .. }
            | Statement::Decompose { subject: value }
            | Statement::ProveCase { subject: value, .. }
            | Statement::Evaluate {
                expression: value, ..
            } => expression(value, false, sites),
            Statement::RegisterAccess { inputs, .. } => {
                for input in inputs {
                    expression(input, false, sites);
                }
            }
            Statement::GlobalDescriptorTable { operand, .. } => {
                expression(operand, false, sites);
            }
            Statement::Store {
                destination, value, ..
            } => {
                expression(destination, false, sites);
                expression(value, false, sites);
            }
            // Declarations, erased terms and reference captures call nothing.
            Statement::AssemblyRegister { .. }
            | Statement::AssemblyAdjacent { .. }
            | Statement::Declare { .. }
            | Statement::Witness { .. }
            | Statement::CaptureReference { .. } => {}
            Statement::AssemblyGraph { blocks, .. } => {
                for block in blocks {
                    self::statements(&block.statements, sites);
                }
            }
            Statement::Dispatch {
                subject,
                arms,
                default,
                ..
            } => {
                expression(subject, false, sites);
                for (selector, arm, _) in arms {
                    if let Some(condition) = selector.condition.as_deref() {
                        expression(condition, false, sites);
                    }
                    target(arm, sites);
                }
                if let Some((arm, _)) = default {
                    target(arm, sites);
                }
            }
            Statement::Arm {
                guard, target: arm, ..
            } => {
                if let Some(guard) = guard.condition() {
                    expression(guard, false, sites);
                }
                target(arm, sites);
            }
        }
    }
}

/// Why the cycle through `this` cannot keep its theorem formals, if it cannot.
/// The component's members must declare the same implications in the same
/// order, and every call between members must pass formal `k` as its `k`th
/// proof argument. Any other supply, such as a named citation, would need the
/// head to receive a new proof, which a jump cannot carry.
fn cyclic_theorems(
    calls: &CallGraph<'_>,
    table: &Components,
    this: usize,
    members: &[MachineId],
    theorems: &[terminal_psi::TheoremParameter],
) -> Option<&'static str> {
    let declared = |machine: MachineId| {
        theorems
            .iter()
            .filter(move |row| row.machine == machine)
            .map(|row| (row.proof_position, &row.contract))
    };
    let first = *members.first()?;
    if members
        .iter()
        .any(|member| !declared(*member).eq(declared(first)))
    {
        return Some("members of a call cycle declare different theorem parameters");
    }
    let count = declared(first).count();
    let forwards = |site: &CallSite<'_>| {
        site.proof_arguments.len() == count
            && site
                .proof_arguments
                .iter()
                .enumerate()
                .all(|(position, supply)| {
                    supply.instantiation.is_empty()
                        && supply.source == terminal_psi::TheoremSource::Formal(position as u32)
                })
    };
    calls
        .calls(this)
        .iter()
        .any(|site| table.same_component(this, index(site.callee)) && !forwards(site))
        .then_some("a call around a cycle must forward each theorem formal unchanged")
}

/// An arm's target is the one terminal position: a call there forwards its
/// result as the machine's (`wiki/spec/language/machines.md`: "A machine
/// call in a terminal `transition` arm forwards its normal result as the
/// current invocation's result, with no continuation in that invocation.").
fn target<'body>(target: &'body Target, sites: &mut BodyWalk<'body, '_>) {
    match target {
        Target::Unit | Target::Crash(_) => {}
        Target::Value(value) | Target::AssemblyReturn(_, value) => expression(value, true, sites),
    }
}

fn call<'body>(
    callee: &'body CallTarget,
    arguments: &'body [Expression],
    required_contract: Option<semantic_vocabulary::ContractId>,
    proof_arguments: &'body [crate::body::ProofSupply],
    terminal: bool,
    walk: &mut BodyWalk<'body, '_>,
) {
    if let Some(operand) = callee.operand() {
        expression(operand, false, walk);
    }
    for argument in arguments {
        expression(argument, false, walk);
    }
    // These components lower statically named tail transfers to local jumps.
    // A value call stays an invocation with its retained contract; selecting
    // code is not an edge, and no eligible-body list substitutes for it.
    if let BodyWalk::Calls { sites, .. } = walk
        && let CallTarget::Machine(callee) = callee
    {
        sites.push(CallSite {
            callee: *callee,
            terminal,
            required_contract,
            arguments,
            proof_arguments,
        });
    }
}

fn expression<'body>(value: &'body Expression, terminal: bool, sites: &mut BodyWalk<'body, '_>) {
    match &value.kind {
        ExpressionKind::TheoremApplication { .. } | ExpressionKind::Applied { .. } => {}
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                expression(operand, false, sites);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs {
                expression(input, false, sites);
            }
        }
        ExpressionKind::DescriptorControl(operation) => {
            for (input, _) in operation.inputs() {
                expression(input, false, sites);
            }
        }
        ExpressionKind::SavedSubject(_)
        | ExpressionKind::Integer(_)
        | ExpressionKind::WideInteger(_)
        | ExpressionKind::Float(_)
        | ExpressionKind::ErasedApplication(_)
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. }
        | ExpressionKind::Zero
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::NativeBorrow { operand, .. }
        | ExpressionKind::Referent(operand)
        | ExpressionKind::Establish { operand, .. }
        | ExpressionKind::RequireValueIndices { operand, .. }
        | ExpressionKind::CollectionView { base: operand, .. }
        | ExpressionKind::CollectionFixedArray { base: operand, .. }
        | ExpressionKind::StorageLocation { place: operand, .. }
        | ExpressionKind::CollectionMeasure { base: operand, .. }
        | ExpressionKind::ByteSequencePredicate { base: operand, .. }
        | ExpressionKind::Payload { base: operand, .. }
        | ExpressionKind::IsCase {
            subject: operand, ..
        } => expression(operand, false, sites),
        ExpressionKind::Field { base, .. } => {
            if let BodyWalk::Direct {
                candidates,
                observes_scalar_field,
                ..
            } = sites
                && !*observes_scalar_field
                && matches!(value.result, Some(ValueType::Scalar(..)))
            {
                *observes_scalar_field = static_field_slot(value)
                    .is_some_and(|slot| candidates.get(slot) == Some(&true));
            }
            expression(base, false, sites);
        }
        ExpressionKind::Borrow { place, .. }
        | ExpressionKind::EstablishAccessReference { place, .. } => {
            if let BodyWalk::Direct {
                signature,
                borrows_from_inputs,
                ..
            } = sites
                && *borrows_from_inputs
            {
                *borrows_from_inputs =
                    static_field_slot(place).is_some_and(|slot| signature.borrowed(slot).is_some());
            }
            expression(place, false, sites);
        }
        ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements {
                expression(element, false, sites);
            }
        }
        ExpressionKind::CollectionSubslice {
            base, start, end, ..
        } => {
            for operand in std::iter::once(base.as_ref())
                .chain(start.as_deref())
                .chain(end.as_deref())
            {
                expression(operand, false, sites);
            }
        }
        ExpressionKind::Index { base, index, .. }
        | ExpressionKind::ByteElement { base, index, .. } => {
            expression(base, false, sites);
            expression(index, false, sites);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, operand) in fields {
                expression(operand, false, sites);
            }
        }
        ExpressionKind::Block {
            statements: inner,
            value,
            ..
        } => {
            statements(inner, sites);
            if let Some(value) = value {
                expression(value, terminal, sites);
            }
        }
        ExpressionKind::Match {
            subjects,
            arms,
            default,
            ..
        } => {
            for subject in subjects {
                expression(&subject.value, false, sites);
            }
            for (selector, arm) in arms {
                if let Some(pattern) = selector.test() {
                    expression(pattern, false, sites);
                }
                expression(arm, terminal, sites);
            }
            if let Some(arm) = default {
                expression(arm, terminal, sites);
            }
        }
        ExpressionKind::TestMembership {
            subject, predicate, ..
        } => {
            expression(subject, false, sites);
            expression(predicate, terminal, sites);
        }
        ExpressionKind::Strict { left, right, .. }
        | ExpressionKind::ShortCircuit { left, right, .. } => {
            expression(left, false, sites);
            expression(right, false, sites);
        }
        ExpressionKind::Call {
            callee,
            required_contract,
            arguments,
            proof_arguments,
            designated,
            ..
        } => {
            if let BodyWalk::Calls { has_designated, .. } = sites
                && designated.is_some()
            {
                // The source publication owner rejects duplicate emitted
                // Build input sites. Do not peel this body until it serves them.
                *has_designated = true;
            }
            call(
                callee,
                arguments,
                *required_contract,
                proof_arguments,
                terminal,
                sites,
            );
        }
    }
}
