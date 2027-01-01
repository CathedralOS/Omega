// We discover strongly connected call components across all read machine bodies
// and decide how each cycle lowers to constant-stack iteration. We first build a
// flat CSR `CallGraph` (`sites` + `offsets`) and find SCCs via `graph::Components`,
// then carry and check `terminates by` rankings, reject unranked cycles reachable
// from terminating machines, and reject non-tail recursion on runtime-reachable
// machines (compile-time helpers may use ranked non-tail recursion when
// `allow_nontail_ranked` or a `runtime_entry` isolates them).
//
// For admitted tail-recursive cycles, we then shrink duplicated loop bodies
// where frame-exit rules permit: splitting entries that receive cyclic local
// borrows (`needs_separate_entry`), forwarding eligible single-pass entries to
// loop-owning receivers (`share_loop_entries`, `share_rank_preserving_entries`),
// and trimming inner sub-loops (`share_sub_loop_entries`) using flat intrusive
// reverse-edge lists so local borrows never cross an exiting call.

// Cycle shapes outside the served loops slice — non-tail runtime recursion,
// explicit public contracts on cyclic calls, mismatched theorem parameters,
// rigid type parameters on a cycle, and guarded crash routes on a cycle — are
// refused here by name before lowering begins.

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
pub(crate) use chi_internal::frame_types;
pub(crate) use constant_inputs::ForwardedConsts;
pub(crate) use frame_types::FoldedFrameTypes;
mod graph;
pub(crate) use graph::Components;
mod rankings;

/// Flat list of all call sites grouped by caller machine, shared between
/// component discovery and cycle checks.
struct CallGraph<'body> {
    sites: Vec<CallSite<'body>>, // Contiguous call-site array sliced by `offsets[m]..offsets[m + 1]`.
    offsets: Vec<usize>, // Length `bodies.len() + 1`; prefix offsets into `sites` per 0-based machine index.
    has_designated: Vec<bool>, // True when a machine contains a designated Build input call site (disallows body peeling).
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

/// One call site in a body: its target machine and whether it is in tail position.
struct CallSite<'body> {
    callee: MachineId, // Statically named target machine (indirect calls do not form loop edges).
    source: crate::SourceOrigin, // Call-site span used for non-tail recursion refusal diagnostics.
    terminal: bool,    // True when the call's result directly completes the caller (tail position).
    required_contract: Option<semantic_vocabulary::ContractId>, // Explicit public contract binding; disallowed on intra-component edges.
    arguments: &'body [Expression], // Actual value arguments checked for input-borrow forwarding.
    proof_arguments: &'body [crate::body::ProofSupply], // Theorem arguments that must forward formals unchanged around a cycle.
}

/// Refuses a terminating `machine` that reaches an unranked cycle through
/// `cycle` (`wiki/spec/language/termination.md`). Points at the promising
/// machine so the author knows where to add `terminates by` or `terminates?`.
fn unranked_cycle(
    machine: MachineId,
    cycle: MachineId,
    describe: &impl Fn(MachineId) -> Option<(String, crate::SourceOrigin)>,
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

fn call_graph(bodies: &IdTable<MachineId, Body>) -> Checked<(CallGraph<'_>, Components)> {
    let count = bodies.len();
    let workers = worker_budget::current_workers();
    let body_slice = bodies.as_slice();
    let calls = if workers > 1 && count >= 64 {
        use worker_budget::prelude::*;
        let first_raw = bodies.first_raw();
        let chunk_len = count.div_ceil(workers);
        let chunk_results: Vec<Checked<(Vec<CallSite<'_>>, Vec<usize>, Vec<bool>)>> = body_slice
            .par_chunks(chunk_len)
            .enumerate()
            .map(|(chunk_index, chunk)| {
                let base = chunk_index * chunk_len;
                let mut chunk_sites = Vec::with_capacity(chunk.len());
                let mut chunk_counts = Vec::with_capacity(chunk.len());
                let mut chunk_designated = Vec::with_capacity(chunk.len());
                for (offset, body) in chunk.iter().enumerate() {
                    let machine = MachineId::new(first_raw + (base + offset) as u64)
                        .expect("dense body machine identity");
                    let start = chunk_sites.len();
                    let mut walk = BodyWalk::Calls {
                        sites: &mut chunk_sites,
                        has_designated: false,
                    };
                    let (prefix, forwarded) = body.split_forwarded_match();
                    statements(prefix, &mut walk);
                    if let Some(value) = forwarded {
                        expression(value, true, &mut walk);
                    }
                    chunk_designated.push(matches!(
                        walk,
                        BodyWalk::Calls {
                            has_designated: true,
                            ..
                        }
                    ));
                    if chunk_sites[start..]
                        .iter()
                        .any(|site| index(site.callee) >= count)
                    {
                        return Err(crate::publication::identity(
                            machine,
                            "callee outside the module",
                        ));
                    }
                    chunk_counts.push(chunk_sites.len() - start);
                }
                Ok((chunk_sites, chunk_counts, chunk_designated))
            })
            .collect();
        let chunks = chunk_results.into_iter().collect::<Checked<Vec<_>>>()?;
        let total_sites: usize = chunks.iter().map(|(sites, _, _)| sites.len()).sum();
        let mut sites = Vec::with_capacity(total_sites);
        let mut offsets = Vec::with_capacity(count + 1);
        let mut has_designated = Vec::with_capacity(count);
        offsets.push(0);
        for (mut chunk_sites, chunk_counts, chunk_designated) in chunks {
            sites.append(&mut chunk_sites);
            for site_count in chunk_counts {
                offsets.push(offsets.last().copied().unwrap_or(0) + site_count);
            }
            has_designated.extend(chunk_designated);
        }
        CallGraph {
            sites,
            offsets,
            has_designated,
        }
    } else {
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
            let (prefix, forwarded) = body.split_forwarded_match();
            statements(prefix, &mut walk);
            if let Some(value) = forwarded {
                expression(value, true, &mut walk);
            }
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
                return Err(crate::publication::identity(
                    machine,
                    "callee outside the module",
                ));
            }
            calls.offsets.push(calls.sites.len());
        }
        calls
    };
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
    sync_retry_eligible: &impl Fn(MachineId) -> bool,
    describe: &impl Fn(MachineId) -> Option<(String, crate::SourceOrigin)>,
) -> Checked<Components> {
    let (calls, mut table) = call_graph(bodies)?;
    rankings::carry(&calls, &table, signatures)?;
    let ranked = bodies
        .keys()
        .map(|machine| {
            terminal_check_tables::row(signatures, machine, machine, Construct::Machine).map(
                |signature| {
                    signature.ranking.is_some()
                        || (signature.termination == Termination::Promised
                            && sync_retry_eligible(machine))
                },
            )
        })
        .collect::<Checked<Vec<_>>>()?;
    table.rank(&calls, &ranked);
    // When a runtime product names an entry machine, unreachable helpers (such
    // as compile-time functions) may still use ranked non-tail recursion;
    // runtime-reachable recursion stays tail-only.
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
    for (machine, _body) in bodies.iter() {
        let this = index(machine);
        let signature =
            terminal_check_tables::row(signatures, machine, machine, Construct::Machine)?;
        let members = table.members(machine)?;
        let unserved = |what| Err(refuse(machine, Construct::Machine, what));
        // A terminating machine can only reach cycles where every member has a
        // ranking measure (or is an authentic core synchronization retry cycle
        // verified by Stage 06); lowering and checking still verify each edge.
        if signature.termination == Termination::Promised && table.reaches_unranked_cycle(this) {
            let cycle = table.unranked_cycle_member(&calls, this).unwrap_or(machine);
            return Err(unranked_cycle(machine, cycle, describe));
        }
        if !members.is_empty() {
            if let Some(site) = calls
                .calls(this)
                .iter()
                .find(|site| !site.terminal && table.same_component(this, index(site.callee)))
            {
                let non_tail = |form| {
                    let mut refusal = refuse(machine, Construct::Machine, Unserved::Call(form));
                    refusal.source_span = site.source.span();
                    if let (Some((caller, _)), Some((callee, _))) =
                        (describe(machine), describe(site.callee))
                    {
                        refusal.detail = format!("{}: `{caller}` calls `{callee}`", refusal.detail)
                            .into_boxed_str();
                    }
                    Err(refusal)
                };
                if runtime_reachable[this] {
                    return non_tail("recursion outside a terminal position");
                }
                if signature.termination != Termination::Promised
                    || signature.ranking.is_none()
                    || table.reaches_unranked_cycle(this)
                {
                    return non_tail("unranked recursion outside a terminal position");
                }
                non_tail_ranked.extend_from_slice(members);
                continue;
            }
            // A loop jump cannot preserve an explicit public contract binding
            // on the call, so refuse rather than drop it.
            if calls.calls(this).iter().any(|site| {
                site.required_contract.is_some() && table.same_component(this, index(site.callee))
            }) {
                return unserved(Unserved::Call("selected public contract on a call cycle"));
            }
            // Loop jumps carry no proof arguments, so every cycle member must
            // declare the same theorem parameters and pass each formal through
            // unchanged. Jumps still prove substituted `requires` and descent.
            if let Some(reason) = cyclic_theorems(&calls, &table, this, members, theorems) {
                return unserved(Unserved::Call(reason));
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
    let workers = worker_budget::current_workers();
    let body_slice = bodies.as_slice();
    if workers > 1 && body_slice.len() >= 64 {
        use worker_budget::prelude::*;
        let first_raw = bodies.first_raw();
        let chunk_len = body_slice.len().div_ceil(workers);
        let chunk_results: Vec<Checked<Vec<(MachineId, bool, Option<MachineId>)>>> = body_slice
            .par_chunks(chunk_len)
            .enumerate()
            .map(|(chunk_index, chunk)| {
                let base = chunk_index * chunk_len;
                let mut entries = Vec::new();
                for (offset, body) in chunk.iter().enumerate() {
                    let machine = MachineId::new(first_raw + (base + offset) as u64)
                        .expect("dense body machine identity");
                    if table.is_non_tail_ranked(machine) {
                        continue;
                    }
                    let separate =
                        needs_separate_entry(machine, body, bodies, signatures, &calls, &table)?;
                    let receiver =
                        forwarding_receiver(machine, body, bodies, signatures, &calls, &table)?;
                    if separate || receiver.is_some() {
                        entries.push((machine, separate, receiver));
                    }
                }
                Ok(entries)
            })
            .collect();
        for chunk in chunk_results {
            for (machine, separate, receiver) in chunk? {
                if separate {
                    table.separate_entry(machine);
                }
                if let Some(receiver) = receiver {
                    table.separate_entry(receiver);
                    forwarding.push(machine);
                }
            }
        }
    } else {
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
    }
    // Receivers keep their local loops; a forwarding entry cannot chain into
    // another forwarding frame.
    for machine in forwarding {
        table.forward_entry(machine);
    }
    table.forwarded_consts = ForwardedConsts::discover(&calls, &table, signatures, const_scopes)?;
    share_loop_entries(bodies, signatures, &calls, &mut table)?;
    share_sub_loop_entries(bodies, signatures, &calls, &mut table)?;
    share_rank_preserving_entries(signatures, &calls, &mut table);
    Ok(table)
}

/// Lets cycle entries forward to one loop-owning receiver through a bounded
/// chain when every internal call reaches that receiver and keeps the entry's
/// rank unchanged. Lowering verifies the rank value before using the shorter body.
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
    let [measure] = ranking.measures.as_ref() else {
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

/// Checks that every internal call passes the entry's integer rank parameter
/// unchanged, proving rank preservation without relying on receiver-only facts.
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

/// Lets eligible cycle members execute once and call a loop-owning receiver
/// instead of duplicating the whole cycle. Forwards internal-only members first
/// so external entries stay loop owners, keeping forwarding chains acyclic.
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
            // Input borrows may stay in this outer frame; local and returned
            // region-free records carry no borrows and are not lent to callees
            // (checked by `call_borrows_inputs`).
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

/// Shrinks inner sub-cycles inside a larger component so they keep only the
/// minimal sub-loop whose exiting calls stay acyclic and obey frame-exit rules.
fn share_sub_loop_entries(
    bodies: &IdTable<MachineId, Body>,
    signatures: &IdTable<MachineId, Signature>,
    calls: &CallGraph<'_>,
    components: &mut Components,
) -> Checked<()> {
    let mut scc_members = Vec::new();
    let mut exit_eligible = Vec::new();
    let mut internal_edge_offsets = Vec::new();
    let mut internal_edge_values: Vec<(usize, bool)> = Vec::new();
    // Flat 1-based intrusive singly-linked reverse edge lists (`0` = empty).
    let mut eff_rev_head: Vec<usize> = Vec::new();
    let mut eff_rev_nodes: Vec<(usize, usize)> = Vec::new();
    let mut reaches = Vec::new();
    let mut in_sub = Vec::new();
    let mut tainted = Vec::new();
    let mut worklist = Vec::new();
    let mut sub_members = Vec::new();
    let mut exiting_targets = Vec::new();
    // Positions before the current caller's row belong to earlier callers.
    let mut edge_by_target: Vec<Option<usize>> = Vec::new();
    let mut exits_to = Vec::new();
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
        exit_eligible.clear();
        exit_eligible.resize(count, false);
        internal_edge_offsets.clear();
        internal_edge_offsets.reserve(count + 1);
        internal_edge_offsets.push(0);
        internal_edge_values.clear();
        edge_by_target.clear();
        edge_by_target.resize(count, None);
        exits_to.clear();
        exits_to.resize(count, false);
        for (local, &id) in scc_members.iter().enumerate() {
            let caller = index(id);
            let body = terminal_check_tables::row(bodies, id, id, Construct::Machine)?;
            let signature = terminal_check_tables::row(signatures, id, id, Construct::Machine)?;
            let eligible = !calls.has_designated[caller] && can_exit_loop_frame(body, signature);
            exit_eligible[local] = eligible;
            let inputs = eligible.then(|| unchanged_inputs(body, signature));
            let row_start = internal_edge_values.len();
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
                if let Some(position) =
                    edge_by_target[callee_local].filter(|&position| position >= row_start)
                {
                    internal_edge_values[position].1 &= cuttable;
                } else {
                    edge_by_target[callee_local] = Some(internal_edge_values.len());
                    internal_edge_values.push((callee_local, cuttable));
                }
            }
            internal_edge_offsets.push(internal_edge_values.len());
        }
        // Reverse edges of intra-component ordinary calls; full-component
        // anchors have none.
        eff_rev_head.clear();
        eff_rev_head.resize(count, 0);
        eff_rev_nodes.clear();
        for (local, &id) in scc_members.iter().enumerate() {
            let Some(sub) = components.shrunk_members(id) else {
                continue;
            };
            if sub.is_empty() {
                for &(callee_local, _) in &internal_edge_values
                    [internal_edge_offsets[local]..internal_edge_offsets[local + 1]]
                {
                    let head = eff_rev_head[callee_local];
                    eff_rev_nodes.push((local, head));
                    eff_rev_head[callee_local] = eff_rev_nodes.len();
                }
            } else {
                for &member in sub {
                    let member_local = scc_members
                        .binary_search(&member)
                        .expect("sub-loop member must be in component");
                    for &(callee_local, _) in &internal_edge_values[internal_edge_offsets
                        [member_local]
                        ..internal_edge_offsets[member_local + 1]]
                    {
                        if sub.binary_search(&scc_members[callee_local]).is_err() {
                            let head = eff_rev_head[callee_local];
                            // Because `local` increases strictly, any duplicate for this
                            // `local` is already at the head of `callee_local`'s list.
                            if head == 0 || eff_rev_nodes[head - 1].0 != local {
                                eff_rev_nodes.push((local, head));
                                eff_rev_head[callee_local] = eff_rev_nodes.len();
                            }
                        }
                    }
                }
            }
        }
        reaches.clear();
        reaches.resize(count, false);
        in_sub.clear();
        in_sub.resize(count, false);
        tainted.clear();
        tainted.resize(count, false);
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
                    let mut rev_handle = eff_rev_head[node];
                    while let Some(rev_index) = rev_handle.checked_sub(1) {
                        let (pred, next_handle) = eff_rev_nodes[rev_index];
                        rev_handle = next_handle;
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
                    for &(callee, cuttable) in &internal_edge_values
                        [internal_edge_offsets[node]..internal_edge_offsets[node + 1]]
                    {
                        // Keep targets of non-cuttable edges (and anything they
                        // reach) inside the sub-loop so local borrows never
                        // cross an exiting call.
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
                        for &(callee, _) in &internal_edge_values
                            [internal_edge_offsets[local]..internal_edge_offsets[local + 1]]
                        {
                            if !in_sub[callee] && !std::mem::replace(&mut exits_to[callee], true) {
                                exiting_targets.push(callee);
                            }
                        }
                    }
                }
                let self_loop = internal_edge_values
                    [internal_edge_offsets[m_idx]..internal_edge_offsets[m_idx + 1]]
                    .iter()
                    .any(|&(callee, _)| callee == m_idx);
                if sub_members.len() == 1 && !self_loop {
                    components.force_forward_entry(machine);
                } else {
                    components.retain_sub_loop(machine, &sub_members);
                }
                for &target in &exiting_targets {
                    exits_to[target] = false;
                    let head = eff_rev_head[target];
                    eff_rev_nodes.push((m_idx, head));
                    eff_rev_head[target] = eff_rev_nodes.len();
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

/// Checks whether forwarding `caller` to `callee` could re-enter `caller` by
/// following only forwarding edges (full-loop receivers never call back).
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

/// Finds a single cycle receiver that can own the loop so `machine` can pass
/// its shared borrow once before entering the cycle.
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
    // This entry leaves no owned storage in an outer frame, returns Unit with
    // no extra guarantees, and leaves ranking checks on the loop heads.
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
            && site.arguments.iter().all(|argument| {
                if let ExpressionKind::Borrow { place, .. } = &argument.kind {
                    static_field_slot(place)
                        .is_some_and(|slot| caller_inputs.get(slot) == Some(&true))
                } else {
                    true
                }
            })
    }) {
        return Ok(None);
    }
    // Component checks above already confirmed these calls are tail calls with
    // no separate public contract.
    let receiver_body = terminal_check_tables::row(bodies, receiver, machine, Construct::Machine)?;
    let receiver_inputs = unchanged_inputs(receiver_body, receiving);
    let observations = calls.calls(index(receiver));
    for formal in receiving.borrowed.iter() {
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
    for statement in body.statements.iter() {
        let slot = match statement {
            Statement::Observe { slot, .. }
            | Statement::Bind { slot, .. }
            | Statement::Declare { slot, .. }
            | Statement::CaptureReference { slot, .. } => *slot,
            Statement::AssemblyRegister { .. }
            | Statement::RegisterAccess { .. }
            | Statement::GlobalDescriptorTable { .. }
            | Statement::FxState { .. }
            | Statement::PrivilegeExit { .. }
            | Statement::AssemblyGraph { .. }
            | Statement::Witness { .. }
            | Statement::Decompose { .. }
            | Statement::ProveCase { .. }
            | Statement::Store { .. }
            | Statement::Evaluate { .. }
            | Statement::Dispatch { .. }
            | Statement::Arm { .. } => continue,
        };
        if let Some(input) = unchanged.get_mut(slot) {
            *input = false;
        }
    }
    unchanged
}

/// Checks that a cyclic call argument does not carry `observed`'s borrow into
/// later iterations (unrelated inputs and region-free values are allowed).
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

/// Splits a machine's entry body from its loop head when a cyclic call passes
/// a borrow of local storage, so the checker sees distinct borrow parents.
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
    for borrowed in signature.borrowed.iter() {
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
    for statement in body.statements.iter() {
        // Only an unchanged parameter still holds the caller's original borrow.
        let slot = match statement {
            Statement::CaptureReference { slot, .. } | Statement::Observe { slot, .. } => {
                direct_allowed = false;
                *slot
            }
            Statement::Bind { slot, .. } | Statement::Declare { slot, .. } => *slot,
            Statement::AssemblyRegister { .. }
            | Statement::RegisterAccess { .. }
            | Statement::GlobalDescriptorTable { .. }
            | Statement::FxState { .. }
            | Statement::PrivilegeExit { .. }
            | Statement::AssemblyGraph { .. }
            | Statement::Witness { .. }
            | Statement::Decompose { .. }
            | Statement::ProveCase { .. }
            | Statement::Store { .. }
            | Statement::Evaluate { .. }
            | Statement::Dispatch { .. }
            | Statement::Arm { .. } => continue,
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

/// Checks whether the body only reads scalar fields of candidate inputs and
/// borrows only from input parameters.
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

/// Returns the root slot of a plain field projection chain, or `None` for
/// dereferences, indexing, or computed places.
fn static_field_slot(mut value: &Expression) -> Option<usize> {
    loop {
        match &value.kind {
            ExpressionKind::Slot(slot) => return Some(*slot),
            ExpressionKind::Field { base, .. } => value = base,
            _ => return None,
        }
    }
}

/// True if `slot` is a local record created by `Declare` or `Bind`, not a
/// `CaptureReference` alias.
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
                for input in inputs.iter() {
                    expression(input, false, sites);
                }
            }
            Statement::GlobalDescriptorTable { operand, .. }
            | Statement::FxState { operand, .. } => {
                expression(operand, false, sites);
            }
            Statement::PrivilegeExit {
                operands,
                frame,
                restored_registers,
                ..
            } => {
                for operand in operands.iter() {
                    expression(operand, false, sites);
                }
                if let Some((frame_expr, _)) = frame {
                    expression(frame_expr, false, sites);
                }
                if let Some((regs_expr, _)) = restored_registers {
                    expression(regs_expr, false, sites);
                }
            }
            Statement::Store {
                destination, value, ..
            } => {
                expression(destination, false, sites);
                expression(value, false, sites);
            }
            // Declarations, erased terms, and reference captures make no calls.
            Statement::AssemblyRegister { .. }
            | Statement::Declare { .. }
            | Statement::Witness { .. }
            | Statement::CaptureReference { .. } => {}
            Statement::AssemblyGraph { blocks, .. } => {
                for block in blocks.iter() {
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
                for (selector, arm, _) in arms.iter() {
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

/// Returns a refusal reason if cycle members declare mismatched theorem
/// parameters or any cyclic call fails to pass each theorem formal unchanged.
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

/// Walks a transition arm target, where a call is in tail position and forwards
/// its result directly (`wiki/spec/language/machines.md`).
fn target<'body>(target: &'body Target, sites: &mut BodyWalk<'body, '_>) {
    match target {
        Target::Unit | Target::Crash(_) => {}
        Target::Value(value) | Target::AssemblyReturn(_, value) => expression(value, true, sites),
    }
}

fn call<'body>(
    callee: &'body CallTarget,
    source: crate::SourceOrigin,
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
    // Only statically named machine calls form loop edges; indirect calls keep
    // their invocation contract.
    if let BodyWalk::Calls { sites, .. } = walk
        && let CallTarget::Machine(callee) = callee
    {
        sites.push(CallSite {
            callee: *callee,
            source,
            terminal,
            required_contract,
            arguments,
            proof_arguments,
        });
    }
}

fn expression<'body>(value: &'body Expression, terminal: bool, sites: &mut BodyWalk<'body, '_>) {
    match &value.kind {
        ExpressionKind::TheoremApplication { .. } => {}
        ExpressionKind::Atomic(operation) => {
            for operand in operation.inputs() {
                expression(operand, false, sites);
            }
        }
        ExpressionKind::RegisterAccess { inputs, .. } => {
            for input in inputs.iter() {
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
        | ExpressionKind::ScalarApplication { .. }
        | ExpressionKind::ByteLiteral(_)
        | ExpressionKind::MachineValue { .. }
        | ExpressionKind::NativeCodeLayout { .. }
        | ExpressionKind::MachineAddress { .. }
        | ExpressionKind::Zero
        | ExpressionKind::CpuSupports(_)
        | ExpressionKind::Boolean(_)
        | ExpressionKind::Slot(_) => {}
        ExpressionKind::NativeBorrow {
            operand,
            element_count,
            ..
        } => {
            expression(operand, false, sites);
            if let Some(count) = element_count {
                expression(count, false, sites);
            }
        }
        ExpressionKind::OwnedTemporary { value: operand, .. }
        | ExpressionKind::Not(operand)
        | ExpressionKind::BitwiseNot(operand)
        | ExpressionKind::IntegerBitOp { operand, .. }
        | ExpressionKind::Cast(operand)
        | ExpressionKind::Requalify(operand)
        | ExpressionKind::ScalarClassify(operand)
        | ExpressionKind::ScalarDeclassify { value: operand, .. }
        | ExpressionKind::ReclassifyStorage(operand)
        | ExpressionKind::EstablishActivationClaim {
            committed: operand, ..
        }
        | ExpressionKind::ReleaseActivationClaim { claim: operand }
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
        ExpressionKind::ScalarSelect {
            condition,
            when_true,
            when_false,
        } => {
            expression(condition, false, sites);
            expression(when_true, false, sites);
            expression(when_false, false, sites);
        }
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
            if let ExpressionKind::Borrow {
                window: Some(crate::body::BorrowWindow::Runtime { start, end }),
                ..
            } = &value.kind
            {
                expression(start, false, sites);
                expression(end, false, sites);
            }
        }
        ExpressionKind::CpuHint {
            operands: elements, ..
        }
        | ExpressionKind::PackedInteger {
            operands: elements, ..
        }
        | ExpressionKind::Array { elements } => {
            for element in elements.iter() {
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
        | ExpressionKind::ByteElement { base, index, .. }
        | ExpressionKind::ByteWordLoad { base, index, .. } => {
            expression(base, false, sites);
            expression(index, false, sites);
        }
        ExpressionKind::ByteWordStore {
            base, index, value, ..
        } => {
            expression(base, false, sites);
            expression(index, false, sites);
            expression(value, false, sites);
        }
        ExpressionKind::Record { fields, .. } | ExpressionKind::Case { fields, .. } => {
            for (_, operand) in fields.iter() {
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
            for subject in subjects.iter() {
                expression(&subject.value, false, sites);
            }
            for (selector, arm) in arms.iter() {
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
                // Source publication rejects duplicate designated Build input
                // sites, so do not peel bodies that contain one.
                *has_designated = true;
            }
            call(
                callee,
                value.source,
                arguments,
                *required_contract,
                proof_arguments,
                terminal,
                sites,
            );
        }
    }
}

#[cfg(test)]
mod parallel_call_graph_tests {
    use super::*;

    fn call_body(callee: MachineId) -> Body {
        let source = crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let call = Expression {
            call_context: None,
            kind: ExpressionKind::Call {
                callee: CallTarget::Machine(callee),
                required_contract: None,
                static_reach_binding: None,
                static_reach_arguments: std::sync::Arc::from([]),
                forwarded_binders: std::sync::Arc::from([]),
                proof_arguments: std::sync::Arc::from([]),
                arguments: std::sync::Arc::from([]),
                designated: None,
            },
            result: None,
            source,
        };
        Body {
            assembly_target_requirement: Default::default(),
            assembly_verbatim: false,
            slots: std::sync::Arc::from([]),
            statements: std::sync::Arc::from([Statement::Evaluate {
                expression: call,
                discards_result: false,
            }]),
            has_selected_call: false,
        }
    }

    #[test]
    fn parallel_call_graph_matches_serial_and_preserves_lowest_machine_refusal() {
        let machine_count = 96usize;
        let mut bodies: IdTable<MachineId, Body> = IdTable::default();
        for ordinal in 0..machine_count {
            let target = if ordinal % 8 < 7 {
                ordinal + 1
            } else {
                ordinal - 7
            };
            bodies.push(call_body(MachineId::new(target as u64 + 1).unwrap()));
        }
        let run = |workers| -> Checked<_> {
            worker_budget::ExecutionBudget::with_workers(workers)
                .unwrap()
                .run(|| {
                    let (graph, components) = call_graph(&bodies)?;
                    let edges: Vec<_> = graph
                        .sites
                        .iter()
                        .map(|site| (site.callee, site.terminal))
                        .collect();
                    let members: Vec<_> = bodies
                        .keys()
                        .map(|machine| components.members(machine).unwrap().to_vec())
                        .collect();
                    Ok((edges, graph.offsets, graph.has_designated, members))
                })
        };
        let serial = run(1).unwrap();
        for workers in [4, 8] {
            assert_eq!(run(workers).unwrap(), serial);
        }

        // Two invalid callees in different chunks must refuse the lowest machine ID.
        let outside = MachineId::new(machine_count as u64 + 5).unwrap();
        *bodies.get_mut(MachineId::new(7).unwrap()).unwrap() = call_body(outside);
        *bodies.get_mut(MachineId::new(80).unwrap()).unwrap() = call_body(outside);
        let serial_err = worker_budget::ExecutionBudget::with_workers(1)
            .unwrap()
            .run(|| call_graph(&bodies).map(|_| ()))
            .unwrap_err();
        let parallel_err = worker_budget::ExecutionBudget::with_workers(8)
            .unwrap()
            .run(|| call_graph(&bodies).map(|_| ()))
            .unwrap_err();
        assert_eq!(
            serial_err,
            crate::publication::identity(MachineId::new(7).unwrap(), "callee outside the module")
        );
        assert_eq!(parallel_err, serial_err);
    }
}
