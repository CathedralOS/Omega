// Orders extracted `aegraph` actions so each live result writes directly into
// its first output register when safe, deferring cyclic or threatened writes.
use super::{AeGraph, Architecture, DpExtraction, EClassId, ENode, VirtualRegisterId};

// Bound both predecessor storage and the depth of recursive placement.
// The alternative search shares its state budget across both passes.
const SLOTS: usize = u128::BITS as usize;
const NO_SLOT: u8 = u8::MAX;
const NO_POS: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct Action {
    dependencies: u128, // Bitmask of non-external producer slots that must execute first.
    // Rooted external operands may be consumed before their first copy.
    rooted_inputs: u128, // External slots that also have an output copy action.
    // Unrooted inputs stay live until their last scheduled consumer.
    raw_inputs: u128, // External slots read directly with no output copy of their own.
    threatened: u128, // External slots whose original last use was <= this action's destination.
    destination: u32, // Original region position of this class's primary output, or `NO_POS`.
    input_last_use: u32, // Original last-use position for external inputs, or `NO_POS`.
    literal: Option<u64>, // Proved 1-cycle constant value usable to rematerialize after a clobber.
}

impl Default for Action {
    fn default() -> Self {
        Self {
            dependencies: 0,
            rooted_inputs: 0,
            raw_inputs: 0,
            threatened: 0,
            destination: NO_POS,
            input_last_use: NO_POS,
            literal: None,
        }
    }
}

impl Action {
    #[inline]
    const fn destination(self) -> Option<u32> {
        if self.destination == NO_POS {
            None
        } else {
            Some(self.destination)
        }
    }

    #[inline]
    const fn input_last_use(self) -> Option<u32> {
        if self.input_last_use == NO_POS {
            None
        } else {
            Some(self.input_last_use)
        }
    }
}

pub(super) struct Placement {
    pub(super) order: Vec<EClassId>, // Final emission order (unrooted inputs first, then scheduled actions).
    pub(super) inputs: Vec<Option<VirtualRegisterId>>, // Chosen external home register per canonical class.
    pub(super) deferred: Vec<bool>, // True for classes that must save into a temporary before writing outputs.
    replacements: Vec<Option<Replacement>>, // Per-class rematerialized literal or alternate e-node chosen during search.
}

#[derive(Clone, Copy)]
enum Replacement {
    Constant(u64),
    Equivalent(super::egraph::ENodeId),
}

impl Replacement {
    fn node(self, graph: &AeGraph) -> ENode {
        match self {
            Self::Constant(value) => ENode::Const(value),
            Self::Equivalent(id) => graph.node(id),
        }
    }
}

impl Placement {
    pub(super) fn replacement(&self, graph: &AeGraph, class: EClassId) -> Option<ENode> {
        self.replacements[graph.find_const(class).0 as usize].map(|choice| choice.node(graph))
    }
}

#[derive(Clone, Copy)]
struct Plan {
    pending: u128,
    deferred: u128,
    literals: u128,
    order: [u8; SLOTS],
}

impl Plan {
    fn issue(mut self, index: usize) -> Self {
        self.order[SLOTS - self.pending.count_ones() as usize] = index as u8;
        self.pending &= !(1 << index);
        self
    }

    // In the distinct low-register model an x86 scalar copy is three
    // bytes, a vector copy four and a small literal five. All are one
    // word on Arm. Break ties by avoiding temporaries and then
    // unnecessary rematerializations.
    fn cost(&self, architecture: Architecture, vectors: u128) -> (u32, u32, u32) {
        let copies = self.deferred.count_ones();
        let literals = self.literals.count_ones();
        let bytes = match architecture {
            Architecture::X86_64 => {
                3 * copies + (self.deferred & vectors).count_ones() + 2 * literals
            }
            Architecture::Aarch64 => 4 * copies,
            // No native byte prices. Minimize the number of saves.
            Architecture::Alpha
            | Architecture::Riscv64
            | Architecture::Wasm32
            | Architecture::Wasm64 => copies,
        };
        (bytes, copies, literals)
    }
}

fn indices(mut mask: u128) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}

struct Search<'actions> {
    architecture: Architecture,
    actions: &'actions [Action],
    rematerializable: u128,
    vectors: u128,
    remaining: usize,
    best: Option<Plan>,
}

impl Search<'_> {
    /// When all actions are independent, the earliest mutually blocked
    /// writer and its partners form a clique. Keep the earliest and defer
    /// a partner. This is sufficient if there are no cheaper literals or
    /// shared inputs to preserve, and gives a first plan otherwise.
    fn cycle_partner(&self, ready: u128, plan: Plan) -> Option<usize> {
        let blocks = |reader: usize, writer: usize| {
            let reads = (1 << reader) | self.actions[reader].raw_inputs;
            reads & self.actions[writer].threatened & !(plan.deferred | plan.literals) != 0
        };
        let mut earliest = None;
        for writer in indices(ready) {
            let Some(position) = self.actions[writer].destination() else {
                continue;
            };
            if earliest.is_some_and(|(prior, _)| prior < position) {
                continue;
            }
            if let Some(partner) = indices(ready & !(1 << writer))
                .filter(|&other| blocks(writer, other) && blocks(other, writer))
                .max_by_key(|&other| self.actions[other].destination())
            {
                earliest = Some((position, partner));
            }
        }
        earliest.map(|(_, partner)| partner)
    }

    fn visit(&mut self, mut plan: Plan) {
        if self.remaining == 0
            || self.best.is_some_and(|best| {
                best.cost(self.architecture, self.vectors)
                    <= plan.cost(self.architecture, self.vectors)
            })
        {
            return;
        }
        self.remaining -= 1;
        while plan.pending != 0 {
            let mut raw = 0;
            let mut shared = 0;
            let mut ready = 0;
            for index in indices(plan.pending) {
                let action = self.actions[index];
                shared |= raw & action.raw_inputs;
                raw |= action.raw_inputs;
                // After a clobber, remaining users of a proved constant
                // must wait for its literal. Earlier users read the input.
                let dependencies = action.dependencies | (action.rooted_inputs & plan.literals);
                if dependencies & plan.pending == 0 {
                    ready |= 1 << index;
                }
            }
            // A writer reads before it writes. Its own last use is safe.
            let live = (plan.pending | raw) & !(plan.deferred | plan.literals);
            let hazards = |index: usize| {
                let action = self.actions[index];
                action.threatened & live & !(1 << index) & (!action.raw_inputs | shared)
            };
            if let Some(index) = indices(ready).find(|&index| hazards(index) == 0) {
                plan = plan.issue(index);
                continue;
            }

            // Any ready computation can run in a temporary. The first
            // branch always reaches a complete order before the budget.
            let Some(first) = self
                .cycle_partner(ready, plan)
                .or_else(|| indices(ready).next())
            else {
                return;
            };
            let defer = |index: usize| {
                let mut next = plan.issue(index);
                next.deferred |= 1 << index;
                next
            };
            self.visit(defer(first));
            if ready == plan.pending
                && shared == 0
                && self.rematerializable & live == 0
                && (self.architecture != Architecture::X86_64
                    || self.vectors & ready == 0
                    || self.vectors & ready == ready)
            {
                return;
            }
            for index in indices(ready) {
                let blocked = hazards(index);
                // Preserve each unrooted input once, even when several
                // users need it. A rooted input has its own action that
                // can be deferred separately or replaced by a literal.
                if blocked & plan.pending & !self.rematerializable == 0 {
                    let mut next = plan.issue(index);
                    next.deferred |= blocked & raw;
                    next.literals |= blocked & plan.pending;
                    self.visit(next);
                }
                if index != first {
                    self.visit(defer(index));
                }
            }
            return;
        }
        self.best = Some(plan);
    }
}

fn live_actions(actions: &[Action]) -> u128 {
    let mut live = 0u128;
    for (index, action) in actions.iter().enumerate() {
        if action.destination != NO_POS {
            live |= 1 << index;
        }
    }
    let mut work = live;
    while work != 0 {
        let index = work.trailing_zeros() as usize;
        let found = actions[index].dependencies & !live;
        work = (work & (work - 1)) | found;
        live |= found;
    }
    live
}

/// The caller makes all external inputs available before issuing any action.
/// Unrooted inputs appear first and emit a copy only when preserved.
/// Use two 64-bit words per predecessor set. Larger regions keep the fallback.
pub(super) fn schedule_with_policy(
    policy: super::dp_extract::SearchPolicy,
    graph: &AeGraph,
    dp: &DpExtraction,
    order: &[EClassId],
    outputs: &[(VirtualRegisterId, usize)],
    roots: &[EClassId],
    architecture: Architecture,
    price: impl Fn(ENode) -> Option<u32>,
    input: impl Fn(EClassId, VirtualRegisterId) -> Option<(usize, Option<u64>)>,
) -> Option<Placement> {
    if order.len() > SLOTS || outputs.len() != roots.len() {
        return None;
    }
    let mut slots = vec![NO_SLOT; graph.class_count()];
    let mut actions = vec![Action::default(); order.len()];
    let mut inputs = vec![None; graph.class_count()];
    let mut vectors = 0;
    for (index, &class) in order.iter().enumerate() {
        let slot = &mut slots[graph.find_const(class).0 as usize];
        if *slot != NO_SLOT {
            return None;
        }
        *slot = index as u8;
        let node = graph.node(dp.class_cost(graph, class)?.best_node);
        if matches!(
            node.reg_class(),
            super::RegFileClass::Vec128
                | super::RegFileClass::Vec256
                | super::RegFileClass::Vec512
                | super::RegFileClass::Float32
                | super::RegFileClass::Float64
        ) {
            vectors |= 1 << index;
        }
        if let ENode::External(source)
        | ENode::ExternalVec(source)
        | ENode::ExternalBank(source, _) = node
        {
            let (mut last_use, literal) = input(class, source)?;
            let mut home = source;
            if matches!(node, ENode::External(_)) {
                actions[index].literal = literal;
                // Equivalent scalar homes can die at different original
                // instructions. The later cutoff dominates all earlier
                // ones. Require the same proved value and a use in this
                // region before selecting another home.
                if let Some(value) = literal {
                    for &alternative in graph.class_nodes(class) {
                        if let ENode::External(candidate) = graph.node(alternative)
                            && candidate != source
                            && let Some((cutoff, Some(known))) = input(class, candidate)
                            && known == value
                            && cutoff > last_use
                        {
                            home = candidate;
                            last_use = cutoff;
                        }
                    }
                }
            }
            let last_use_u32 = u32::try_from(last_use)
                .ok()
                .filter(|&value| value != NO_POS)?;
            actions[index].input_last_use = last_use_u32;
            inputs[graph.find_const(class).0 as usize] = Some(home);
        }
    }
    let slot_of = |class| {
        let slot = slots[graph.find_const(class).0 as usize];
        (slot != NO_SLOT).then_some(usize::from(slot))
    };
    for (&root, &(_, position)) in roots.iter().zip(outputs) {
        let pos_u32 = u32::try_from(position)
            .ok()
            .filter(|&value| value != NO_POS)?;
        let destination = &mut actions[slot_of(root)?].destination;
        if *destination == NO_POS {
            *destination = pos_u32;
        }
    }

    // Original nodes, alternatives and their newly priced producers
    // obey the same dependencies and read-before-write constraints.
    let operands = |action: Action, node: ENode, actions: &[Action], slots: &[u8]| {
        let mut updated = Action {
            dependencies: 0,
            rooted_inputs: 0,
            raw_inputs: 0,
            ..action
        };
        let (children, count) = node.children();
        for &child in &children[..count] {
            let raw_slot = slots[graph.find_const(child).0 as usize];
            if raw_slot == NO_SLOT {
                return None;
            }
            let dependency = usize::from(raw_slot);
            if actions[dependency].input_last_use == NO_POS {
                updated.dependencies |= 1 << dependency;
            } else if actions[dependency].destination != NO_POS {
                updated.rooted_inputs |= 1 << dependency;
            } else {
                updated.raw_inputs |= 1 << dependency;
            }
        }
        Some(updated)
    };
    let mut result = Vec::with_capacity(order.len());
    let mut pending = 0u128;
    let mut rematerializable = 0;
    for (index, &class) in order.iter().enumerate() {
        let action = actions[index];
        if action.input_last_use != NO_POS && action.destination == NO_POS {
            result.push(class);
            continue;
        }
        pending |= 1 << index;
        if action.literal.is_some() {
            rematerializable |= 1 << index;
        }
        actions[index] = operands(
            action,
            graph.node(dp.class_cost(graph, class)?.best_node),
            &actions,
            &slots,
        )?;
        if let Some(destination) = action.destination() {
            let mut threatened = 0;
            for (reader, other) in actions.iter().enumerate() {
                if other
                    .input_last_use()
                    .is_some_and(|last| last <= destination)
                {
                    threatened |= 1 << reader;
                }
            }
            actions[index].threatened = threatened;
        }
    }

    // Spend one shared budget across the original and any cheaper ways
    // to materialize a computed result. A partial order never wins.
    let mut remaining = if policy.extended { 2048 } else { 256 };
    let mut place = |actions: &[Action], pending: u128| {
        let mut search = Search {
            architecture,
            actions,
            rematerializable,
            vectors,
            remaining,
            best: None,
        };
        search.visit(Plan {
            pending,
            deferred: 0,
            literals: 0,
            order: [0; SLOTS],
        });
        remaining = search.remaining;
        search.best
    };
    let mut best = place(&actions, pending)?;
    let mut replacements = vec![None::<Replacement>; graph.class_count()];
    let mut order = std::borrow::Cow::Borrowed(order);
    // A legal alternative can avoid a save by reusing a result or by
    // reading an input early. Keep all live roots and shared dependencies.
    let mut changed = false;
    // Once a repair introduces a producer, another consumer may share it.
    // Revisit earlier consumers even when the last copy has disappeared.
    // Both passes spend the same search budget and require strict savings.
    for revisit in [false, true] {
        if revisit && policy.revisit {
            super::graph_event(format_args!(
                "revisit {}",
                if changed { "attempt" } else { "no_repair" }
            ));
        }
        if revisit && (!policy.revisit || !changed) {
            break;
        }
        for index in indices(pending) {
            if !revisit && best.deferred == 0 && best.literals == 0 {
                break;
            }
            if pending & (1 << index) == 0 || actions[index].input_last_use != NO_POS {
                continue;
            }
            let class = graph.find_const(order[index]);
            let original = match replacements[class.0 as usize] {
                Some(Replacement::Equivalent(chosen)) => chosen,
                _ => dp.class_cost(graph, class)?.best_node,
            };
            for &alternative in graph.class_nodes(class) {
                let node = graph.node(alternative);
                if alternative == original
                    || matches!(
                        node,
                        ENode::External(_) | ENode::ExternalVec(_) | ENode::ExternalBank(..)
                    )
                    || node.reg_class() != graph.node(original).reg_class()
                {
                    continue;
                }
                let Some(candidate_bytes) = price(node) else {
                    continue;
                };
                // A different encoding can free a threatened input earlier
                // by first computing an intermediate absent from this cover.
                // Only use original inputs whose lifetimes are already known.
                let (children, count) = node.children();
                let children = &children[..count];
                let initial_len = order.len();
                if children
                    .iter()
                    .any(|&child| slots[graph.find_const(child).0 as usize] == NO_SLOT)
                {
                    for producer in dp.schedule_roots(graph, children) {
                        let slot = graph.find_const(producer).0 as usize;
                        if slots[slot] != NO_SLOT {
                            continue;
                        }
                        let Some(cost) = dp.class_cost(graph, producer) else {
                            break;
                        };
                        let selected = graph.node(cost.best_node);
                        if order.len() == SLOTS
                            || matches!(
                                selected,
                                ENode::External(_)
                                    | ENode::ExternalVec(_)
                                    | ENode::ExternalBank(..)
                            )
                            || price(selected).is_none()
                        {
                            break;
                        }
                        let Some(action) = operands(Action::default(), selected, &actions, &slots)
                        else {
                            break;
                        };
                        slots[slot] = order.len() as u8;
                        order.to_mut().push(producer);
                        actions.push(action);
                    }
                }
                // A rejected alternative must leave all unused slots available
                // for later candidates, even if only some producers fit.
                let discard_producers = |order: &mut std::borrow::Cow<'_, [EClassId]>,
                                         actions: &mut Vec<Action>,
                                         slots: &mut [u8]| {
                    if actions.len() > initial_len {
                        for producer in order.to_mut().drain(initial_len..) {
                            slots[graph.find_const(producer).0 as usize] = NO_SLOT;
                        }
                        actions.truncate(initial_len);
                    }
                };
                let operation = actions[index];
                let Some(candidate) = operands(operation, node, &actions, &slots) else {
                    discard_producers(&mut order, &mut actions, &mut slots);
                    continue;
                };
                actions[index] = candidate;
                let required = live_actions(&actions);
                let removed = (pending & !required) | (1 << index);
                // Only changed computations and placement premiums differ.
                // Missing encoder prices leave the previous schedule intact.
                let charge = |set: u128, base: u32| {
                    indices(set).try_fold(base, |sum, slot| {
                        let prior_class = graph.find_const(order[slot]);
                        let previous = match replacements[prior_class.0 as usize] {
                            Some(choice) => choice.node(graph),
                            None => graph.node(dp.class_cost(graph, prior_class)?.best_node),
                        };
                        sum.checked_add(price(previous)?)
                    })
                };
                if let Some(old_bytes) = charge(removed, best.cost(architecture, vectors).0)
                    && let Some(new_bytes) = charge(required & !pending, candidate_bytes)
                    && new_bytes < old_bytes
                    && let Some(next) = place(&actions, required)
                    && next.cost(architecture, vectors).0 < old_bytes - new_bytes
                {
                    if revisit {
                        super::graph_event(format_args!("revisit improved"));
                    }
                    changed = true;
                    best = next;
                    pending = required;
                    replacements[class.0 as usize] = Some(Replacement::Equivalent(alternative));
                } else {
                    actions[index] = operation;
                    discard_producers(&mut order, &mut actions, &mut slots);
                }
            }
        }
    }
    let mut deferred = vec![false; graph.class_count()];
    for index in indices(best.deferred) {
        deferred[graph.find_const(order[index]).0 as usize] = true;
    }
    for index in indices(best.literals) {
        replacements[graph.find_const(order[index]).0 as usize] =
            Some(Replacement::Constant(actions[index].literal?));
    }
    for &index in &best.order[SLOTS - pending.count_ones() as usize..] {
        result.push(order[index as usize]);
    }
    Some(Placement {
        order: result,
        inputs,
        deferred,
        replacements,
    })
}

#[cfg(test)]
mod tests {
    use super::super::{Architecture, TargetCostModel};
    use super::*;

    fn schedule(
        graph: &AeGraph,
        dp: &DpExtraction,
        order: &[EClassId],
        outputs: &[(VirtualRegisterId, usize)],
        roots: &[EClassId],
        architecture: Architecture,
        price: impl Fn(ENode) -> Option<u32>,
        input: impl Fn(EClassId, VirtualRegisterId) -> Option<(usize, Option<u64>)>,
    ) -> Option<Placement> {
        schedule_with_policy(
            super::super::dp_extract::SearchPolicy::BASELINE,
            graph,
            dp,
            order,
            outputs,
            roots,
            architecture,
            price,
            input,
        )
    }

    fn placed(
        graph: &AeGraph,
        roots: &[EClassId],
        last_use: &[Option<usize>],
    ) -> Option<Vec<EClassId>> {
        let outputs = (0..roots.len())
            .map(|position| {
                (
                    VirtualRegisterId((position + last_use.len()) as u32),
                    position,
                )
            })
            .collect::<Vec<_>>();
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let dp = DpExtraction::solve_roots(graph, &model, roots);
        let order = dp.schedule_roots(graph, roots);
        schedule(
            graph,
            &dp,
            &order,
            &outputs,
            roots,
            model.arch,
            |_| None,
            |_, source| Some((last_use[source.0 as usize]?, None)),
        )
        .filter(|plan| !plan.deferred.contains(&true))
        .map(|plan| plan.order)
    }

    #[test]
    fn an_input_copy_can_precede_an_independent_constant() {
        let mut graph = AeGraph::with_capacity(2);
        let constant = graph.add(ENode::Const(1));
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let roots = [constant, input, input];
        assert_eq!(
            placed(&graph, &roots, &[Some(0)]),
            Some(vec![input, constant])
        );
        assert_eq!(
            placed(&graph, &roots, &[Some(1)]),
            Some(vec![constant, input])
        );
        assert_eq!(placed(&graph, &roots, &[None]), None);
    }

    #[test]
    fn consumers_can_read_before_or_after_a_rooted_input_copy() {
        let mut graph = AeGraph::with_capacity(4);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let other = graph.add(ENode::External(VirtualRegisterId(1)));
        let sum = graph.add(ENode::Add(input, other));
        let difference = graph.add(ENode::Sub(sum, sum));
        assert_eq!(
            placed(&graph, &[input, difference], &[Some(0), Some(1)]),
            Some(vec![other, input, sum, difference])
        );
        assert_eq!(
            placed(&graph, &[input, difference], &[Some(0), Some(0)]),
            Some(vec![other, sum, input, difference])
        );
    }

    #[test]
    fn mutually_overlapping_output_copies_require_preservation() {
        let mut graph = AeGraph::with_capacity(2);
        let first = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let second = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let roots = [first, second];
        assert_eq!(placed(&graph, &roots, &[Some(0), Some(0)]), None);
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let dp = DpExtraction::solve_roots(&graph, &model, &roots);
        let outputs = [(VirtualRegisterId(2), 0), (VirtualRegisterId(3), 1)];
        let plan = schedule(
            &graph,
            &dp,
            &roots,
            &outputs,
            &roots,
            model.arch,
            |_| None,
            |_, _| Some((0, None)),
        )
        .unwrap();
        assert_eq!(
            plan.deferred.iter().filter(|&&deferred| deferred).count(),
            1
        );
        assert_eq!(
            placed(&graph, &roots, &[Some(2), Some(0)]),
            Some(vec![second, first])
        );
    }

    #[test]
    fn save_the_copy_that_breaks_both_overwrite_cycles() {
        // Output 1 conflicts with both neighbours. Saving output 2
        // first would leave outputs 0 and 1 waiting on each other.
        let mut graph = AeGraph::with_capacity(3);
        let roots = [0, 1, 2].map(|index| graph.add(ENode::External(VirtualRegisterId(index))));
        let outputs = [0, 1, 2].map(|index| (VirtualRegisterId(3 + index), index as usize));
        for architecture in [Architecture::X86_64, Architecture::Aarch64] {
            let model = TargetCostModel::for_architecture(architecture);
            let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
            let plan = schedule(
                &graph,
                &extraction,
                &roots,
                &outputs,
                &roots,
                architecture,
                |_| None,
                |_, source| Some(([0, 0, 1][source.0 as usize], None)),
            )
            .unwrap();
            assert_eq!(plan.order, [roots[1], roots[0], roots[2]]);
            assert_eq!(plan.deferred, [false, true, false]);
        }
    }

    #[test]
    fn independent_copies_minimize_saves_over_every_four_output_cutoff() {
        // Exhaust all issue orders. Writing directly would clobber a
        // future read exactly when its cutoff reaches this destination.
        fn fewest_saves(order: &mut [usize], cutoffs: &[usize; 4]) -> usize {
            if order.is_empty() {
                return 0;
            }
            let mut best = order.len();
            for candidate in 0..order.len() {
                order.swap(0, candidate);
                let save = order[1..].iter().any(|&later| cutoffs[later] <= order[0]);
                best = best.min(usize::from(save) + fewest_saves(&mut order[1..], cutoffs));
                order.swap(0, candidate);
            }
            best
        }
        let mut graph = AeGraph::with_capacity(4);
        let roots = [0, 1, 2, 3].map(|index| graph.add(ENode::External(VirtualRegisterId(index))));
        let outputs = [0, 1, 2, 3].map(|index| (VirtualRegisterId(4 + index), index as usize));
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
        // Shuffle the input schedule so the class order cannot stand in
        // for the original destination positions.
        let order = [roots[2], roots[0], roots[3], roots[1]];
        for pattern in 0..5usize.pow(4) {
            let cutoffs = [0, 1, 2, 3].map(|digit| pattern / 5usize.pow(digit) % 5);
            let plan = schedule(
                &graph,
                &extraction,
                &order,
                &outputs,
                &roots,
                model.arch,
                |_| None,
                |_, source| Some((cutoffs[source.0 as usize], None)),
            )
            .unwrap();
            let saves = plan.deferred.iter().filter(|&&saved| saved).count();
            assert_eq!(
                saves,
                fewest_saves(&mut [0, 1, 2, 3], &cutoffs),
                "{cutoffs:?}"
            );
            for (index, &writer) in plan.order.iter().enumerate() {
                let destination = writer.0 as usize;
                if !plan.deferred[destination] {
                    for &later in &plan.order[index + 1..] {
                        assert!(cutoffs[later.0 as usize] > destination, "{cutoffs:?}");
                    }
                }
            }
        }
    }

    #[test]
    fn read_before_rematerializing_a_live_input() {
        let mut graph = AeGraph::with_capacity(3);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let other = graph.add(ENode::External(VirtualRegisterId(1)));
        let sum = graph.add(ENode::Add(input, other));
        let roots = [input, sum];
        let outputs = [(VirtualRegisterId(2), 0), (VirtualRegisterId(3), 1)];
        for architecture in [Architecture::X86_64, Architecture::Aarch64] {
            let model = TargetCostModel::for_architecture(architecture);
            let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
            let order = extraction.schedule_roots(&graph, &roots);
            let plan = schedule(
                &graph,
                &extraction,
                &order,
                &outputs,
                &roots,
                architecture,
                |_| None,
                |_, source| Some((0, (source.0 == 0).then_some(1))),
            )
            .unwrap();
            assert_eq!(plan.order, [other, sum, input]);
            assert_eq!(plan.replacement(&graph, input), Some(ENode::Const(1)));
            assert!(!plan.deferred.contains(&true));
        }
    }

    #[test]
    fn preserve_a_shared_input_once_instead_of_deferring_both_users() {
        let mut graph = AeGraph::with_capacity(5);
        let shared = graph.add(ENode::External(VirtualRegisterId(0)));
        let other = graph.add(ENode::External(VirtualRegisterId(1)));
        let constant = graph.add(ENode::Const(42));
        let first = graph.add(ENode::Sub(constant, shared));
        let second = graph.add(ENode::Add(shared, other));
        let roots = [first, second, constant];
        let outputs =
            [0, 1, 2].map(|position| (VirtualRegisterId(2 + position), position as usize));
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
        let order = extraction.schedule_roots(&graph, &roots);
        let plan = schedule(
            &graph,
            &extraction,
            &order,
            &outputs,
            &roots,
            model.arch,
            |_| None,
            |_, source| Some((source.0 as usize, None)),
        )
        .unwrap();
        assert!(plan.deferred[shared.0 as usize]);
        assert_eq!(plan.deferred.iter().filter(|&&saved| saved).count(), 1);
    }

    #[test]
    fn avoid_an_unnecessary_literal_when_one_preservation_is_mandatory() {
        let mut graph = AeGraph::with_capacity(3);
        let [first, second, third] =
            [0, 1, 2].map(|index| graph.add(ENode::External(VirtualRegisterId(index))));
        let roots = [first, first, second, third];
        let outputs =
            [0, 1, 2, 3].map(|position| (VirtualRegisterId(3 + position), position as usize));
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
        let order = [first, second, third];
        let plan = schedule(
            &graph,
            &extraction,
            &order,
            &outputs,
            &roots,
            model.arch,
            |_| None,
            |_, source| Some(([1, 2, 0][source.0 as usize], (source.0 == 0).then_some(0))),
        )
        .unwrap();
        assert!(!plan.replacements.iter().any(Option::is_some));
        assert!(plan.deferred[third.0 as usize]);
        assert_eq!(plan.deferred.iter().filter(|&&saved| saved).count(), 1);
    }

    #[test]
    fn prefer_the_cheaper_scalar_save_in_a_mixed_x86_cycle() {
        let mut graph = AeGraph::with_capacity(2);
        let scalar = graph.add(ENode::External(VirtualRegisterId(0)));
        let vector = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let roots = [scalar, vector];
        let outputs = [(VirtualRegisterId(2), 0), (VirtualRegisterId(3), 1)];
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
        let plan = schedule(
            &graph,
            &extraction,
            &roots,
            &outputs,
            &roots,
            model.arch,
            |_| None,
            |_, _| Some((0, None)),
        )
        .unwrap();
        assert_eq!(plan.deferred, [true, false]);
    }

    #[test]
    fn vector_copy_prices_match_the_selected_encodings() {
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let rows = EmitRows::resolve(
                &environment,
                &environment.selected_keys(),
                target.architecture,
            )
            .unwrap();
            let copy = rows
                .build_vec_copy(
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    SelectedInstructionId(0),
                    SelectedInstructionProvenance::default(),
                )
                .unwrap();
            assert_eq!(
                byte_cost::encoded_bytes(target.architecture, &copy),
                Some(4)
            );
        }
    }

    #[test]
    fn an_equivalent_input_with_a_later_last_use_can_avoid_the_literal() {
        let mut graph = AeGraph::with_capacity(3);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        graph.add_equivalent(input, ENode::External(VirtualRegisterId(2)));
        let other = graph.add(ENode::External(VirtualRegisterId(1)));
        let roots = [input, other];
        let outputs = [(VirtualRegisterId(3), 0), (VirtualRegisterId(4), 1)];
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
        let ENode::External(early) =
            graph.node(extraction.class_cost(&graph, input).unwrap().best_node)
        else {
            panic!()
        };
        let late = VirtualRegisterId(2 - early.0);
        for available in [true, false] {
            let plan = schedule(
                &graph,
                &extraction,
                &roots,
                &outputs,
                &roots,
                model.arch,
                |_| None,
                |_, source| {
                    if source == early {
                        Some((0, Some(7)))
                    } else if source == late {
                        available.then_some((2, Some(7)))
                    } else {
                        Some((0, None))
                    }
                },
            )
            .unwrap();
            assert_eq!(
                plan.inputs[input.0 as usize],
                Some(if available { late } else { early })
            );
            assert_eq!(
                plan.replacement(&graph, input),
                (!available).then_some(ENode::Const(7))
            );
            assert_eq!(plan.order, [other, input]);
            assert!(!plan.deferred.contains(&true));
        }
    }

    #[test]
    fn users_after_the_clobber_wait_for_the_live_literal() {
        let mut graph = AeGraph::with_capacity(4);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let other = graph.add(ENode::External(VirtualRegisterId(1)));
        let sum = graph.add(ENode::Add(input, other));
        let difference = graph.add(ENode::Sub(sum, input));
        let roots = [input, sum, difference];
        let order = [other, sum, difference, input];
        let outputs =
            [0, 1, 2].map(|position| (VirtualRegisterId(2 + position), position as usize));
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let extraction = DpExtraction::solve_roots(&graph, &model, &roots);
        let plan = schedule(
            &graph,
            &extraction,
            &order,
            &outputs,
            &roots,
            model.arch,
            |_| None,
            |_, source| Some((0, (source.0 == 0).then_some(7))),
        )
        .unwrap();
        assert_eq!(plan.order, [other, sum, input, difference]);
        assert!(!plan.deferred.contains(&true));
        assert_eq!(plan.replacement(&graph, input), Some(ENode::Const(7)));
    }

    #[test]
    fn an_unrooted_input_is_saved_once_and_both_operands_use_the_temporary() {
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;

        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let register_class = environment
                .constraint(keys.materialize_i64)
                .unwrap()
                .operands[0]
                .class;
            let copy = |source, destination| {
                rows.build_copy(
                    VirtualRegisterId(source),
                    VirtualRegisterId(destination),
                    SelectedInstructionId(destination - 2),
                    SelectedInstructionProvenance::default(),
                )
            };
            let row = |node, destination| {
                rows.build_instruction(
                    node,
                    VirtualRegisterId(destination),
                    SelectedInstructionId(destination - 2),
                    SelectedInstructionProvenance::default(),
                    |child| Some(VirtualRegisterId(child.0)),
                )
                .unwrap()
            };
            let constant = ENode::Const(u32::MAX.into());
            let region = [
                copy(0, 2),
                copy(2, 3),
                row(constant, 4),
                row(ENode::Sub(EClassId(4), EClassId(3)), 5),
                row(ENode::Add(EClassId(3), EClassId(1)), 6),
                row(constant, 7),
            ];
            let mut temporary = Vec::new();
            let (output, _) = RegionScratch::new(8)
                .optimize_pure_region(
                    &region,
                    RegionContext {
                        known_flags: None,
                        virtual_register_capacity: 8,
                        total_uses: &[1, 1, 1, 2, 1, 1, 1, 1],
                        known_consts: &[None; 8],
                        entry_ranges: &[None; 8],
                        entry_range_lanes: None,
                        is_vec128: &[false; 8],
                        banks: &[Some(crate::aegraph::RegFileClass::Gpr); 8],
                        features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                            target::Aarch64FeatureSet::BASELINE_AARCH64,
                        ),
                        emit_rows: &rows,
                        model: &TargetCostModel::for_architecture(target.architecture),
                        gpr64_class: register_class,
                    },
                    (&mut 6, &mut 8),
                    &mut temporary,
                    #[cfg(feature = "dag-bytes")]
                    None,
                )
                .unwrap();
            assert_eq!(output.len(), 4);
            assert_eq!(temporary.len(), 1);
            assert_eq!(output[0].kind, SelectedInstructionKind::CopyI64);
            assert_eq!(output[0].operands[0].virtual_register, VirtualRegisterId(0));
            assert_eq!(output[0].operands[1].virtual_register, VirtualRegisterId(8));
            for destination in [5, 6] {
                let user = output
                    .iter()
                    .find(|row| {
                        row.operands.last().unwrap().virtual_register
                            == VirtualRegisterId(destination)
                    })
                    .unwrap();
                assert!(
                    user.operands[..2]
                        .iter()
                        .any(|operand| operand.virtual_register == VirtualRegisterId(8))
                );
            }
        }
    }

    #[test]
    fn the_full_predecessor_mask_is_usable_and_larger_schedules_fall_back() {
        let mut graph = AeGraph::with_capacity(129);
        let roots = (0..129)
            .map(|value| graph.add(ENode::Const(value)))
            .collect::<Vec<_>>();
        assert_eq!(placed(&graph, &roots[..128], &[]).unwrap(), roots[..128]);
        assert_eq!(placed(&graph, &roots, &[]), None);
    }

    #[cfg(feature = "dag-bytes")]
    #[test]
    fn select_reads_the_input_before_its_equivalent_literal_is_written() {
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use selected_instructions::SelectI64Condition;
        use target::NativeTarget;

        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let register_class = environment
                .constraint(keys.materialize_i64)
                .unwrap()
                .operands[0]
                .class;
            let copy = |source, destination| {
                rows.build_copy(
                    VirtualRegisterId(source),
                    VirtualRegisterId(destination),
                    SelectedInstructionId(destination - 2),
                    SelectedInstructionProvenance::default(),
                )
            };
            let region = [
                copy(1, 2),
                copy(0, 3),
                rows.build_instruction(
                    ENode::Select {
                        transform: None,
                        cond: SelectI64Condition::Equal,
                        true_val: EClassId(3),
                        false_val: EClassId(2),
                    },
                    VirtualRegisterId(4),
                    SelectedInstructionId(2),
                    SelectedInstructionProvenance::default(),
                    |child| Some(VirtualRegisterId(child.0)),
                )
                .unwrap(),
            ];
            for from_range in [false, true] {
                let mut capture = byte_capture::Capture::default();
                let (output, _) = RegionScratch::new(5)
                    .optimize_pure_region(
                        &region,
                        RegionContext {
                            known_flags: None,
                            virtual_register_capacity: 5,
                            total_uses: &[1, 1, 1, 2, 1],
                            known_consts: &[(!from_range).then_some(65536), None, None, None, None],
                            entry_ranges: &[
                                if from_range {
                                    operation_evidence::value_ranges::ValueRange::new(65536, 65536)
                                } else {
                                    None
                                },
                                None,
                                None,
                                None,
                                None,
                            ],
                            entry_range_lanes: None,
                            is_vec128: &[false; 5],
                            banks: &[Some(crate::aegraph::RegFileClass::Gpr); 5],
                            features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                                target::Aarch64FeatureSet::BASELINE_AARCH64,
                            ),
                            emit_rows: &rows,
                            model: &TargetCostModel::for_architecture(target.architecture),
                            gpr64_class: register_class,
                        },
                        (&mut 3, &mut 5),
                        &mut Vec::new(),
                        Some(&mut capture),
                    )
                    .unwrap();
                assert_eq!(output.len(), 2);
                assert!(matches!(
                    output[0].kind,
                    SelectedInstructionKind::SelectI64 { .. }
                ));
                assert_eq!(output[0].operands[0].virtual_register, VirtualRegisterId(0));
                assert_eq!(output[0].operands[1].virtual_register, VirtualRegisterId(1));
                assert_eq!(output[0].operands[2].virtual_register, VirtualRegisterId(4));
                assert_eq!(
                    output[1].kind,
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::unsigned(65536)
                    }
                );
                assert_eq!(output[1].operands[0].virtual_register, VirtualRegisterId(3));
                let trace = capture.row(target.architecture, &region, Some(&output));
                let expected = if target.architecture == Architecture::X86_64 {
                    "rewrite 13 12 1,0,0/"
                } else {
                    "rewrite 12 8 1,0,0/"
                };
                assert!(trace.starts_with(expected), "{trace}");
                assert!(
                    trace.contains("Const(65536)") && trace.contains(";input~0@0|Select"),
                    "{trace}"
                );
            }
        }
    }

    #[test]
    fn a_proved_extension_or_shift_beats_the_cost_of_protecting_the_raw_input() {
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let register_class = environment
                .constraint(keys.materialize_i64)
                .unwrap()
                .operands[0]
                .class;
            let copy = |source, destination| {
                rows.build_copy(
                    VirtualRegisterId(source),
                    VirtualRegisterId(destination),
                    SelectedInstructionId(destination - 2),
                    SelectedInstructionProvenance::default(),
                )
            };
            for (operation, expected) in [
                (ENode::Zext(EClassId(2), 8), 0),
                (ENode::ShrUImm(EClassId(2), 16), 2),
            ] {
                let region = [
                    copy(1, 2),
                    copy(0, 3),
                    rows.build_instruction(
                        operation,
                        VirtualRegisterId(4),
                        SelectedInstructionId(2),
                        SelectedInstructionProvenance::default(),
                        |child| Some(VirtualRegisterId(child.0)),
                    )
                    .unwrap(),
                ];
                let optimize = |known| {
                    RegionScratch::new(5).optimize_pure_region(
                        &region,
                        RegionContext {
                            known_flags: None,
                            virtual_register_capacity: 5,
                            total_uses: &[1; 5],
                            known_consts: &[None, known, None, None, None],
                            entry_ranges: &[None; 5],
                            entry_range_lanes: None,
                            is_vec128: &[false; 5],
                            banks: &[Some(crate::aegraph::RegFileClass::Gpr); 5],
                            features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                                target::Aarch64FeatureSet::BASELINE_AARCH64,
                            ),
                            emit_rows: &rows,
                            model: &TargetCostModel::for_architecture(target.architecture),
                            gpr64_class: register_class,
                        },
                        (&mut 3, &mut 5),
                        &mut Vec::new(),
                        #[cfg(feature = "dag-bytes")]
                        None,
                    )
                };
                assert!(optimize(None).is_none());
                let (output, _) = optimize(Some(132096)).unwrap();
                assert_eq!(output.len(), 2);
                let literal = output
                    .iter()
                    .find(|row| {
                        row.operands.last().unwrap().virtual_register == VirtualRegisterId(4)
                    })
                    .unwrap();
                assert_eq!(
                    literal.kind,
                    SelectedInstructionKind::MaterializeI64 {
                        value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                            IntegerValue::Unsigned(expected)
                        )
                        .expect("selected immediate fits 64 bits")
                    }
                );
                assert_eq!(
                    byte_cost::sequence_bytes(target.architecture, &output),
                    Some(8)
                );
            }
        }
    }

    #[test]
    fn reuse_the_live_sum_instead_of_reading_an_overwritten_source_twice() {
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;

        for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let register_class = environment
                .constraint(keys.materialize_i64)
                .unwrap()
                .operands[0]
                .class;
            let row = |node, destination| {
                rows.build_instruction(
                    node,
                    VirtualRegisterId(destination),
                    SelectedInstructionId(destination - 2),
                    SelectedInstructionProvenance::default(),
                    |child| Some(VirtualRegisterId(child.0)),
                )
                .unwrap()
            };
            for (offset, known) in [(19, None), (8, Some(8))] {
                let constant = if known.is_some() {
                    rows.build_copy(
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                        SelectedInstructionId(0),
                        SelectedInstructionProvenance::default(),
                    )
                } else {
                    row(ENode::Const(offset as u64), 2)
                };
                let region = [
                    constant,
                    row(ENode::Const(1), 3),
                    row(ENode::Add(EClassId(0), EClassId(3)), 4),
                    row(ENode::Add(EClassId(4), EClassId(2)), 5),
                    row(ENode::Const(255), 6),
                ];
                let mut scratch_registers = Vec::new();
                let (output, _) = RegionScratch::new(7)
                    .optimize_pure_region(
                        &region,
                        RegionContext {
                            known_flags: None,
                            virtual_register_capacity: 7,
                            total_uses: &[1, 1, 1, 1, 2, 1, 1],
                            known_consts: &[None, known, None, None, None, None, None],
                            entry_ranges: &[None; 7],
                            entry_range_lanes: None,
                            is_vec128: &[false; 7],
                            banks: &[Some(crate::aegraph::RegFileClass::Gpr); 7],
                            features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                                target::Aarch64FeatureSet::BASELINE_AARCH64,
                            ),
                            emit_rows: &rows,
                            model: &TargetCostModel::for_architecture(target.architecture),
                            gpr64_class: register_class,
                        },
                        (&mut 5, &mut 7),
                        &mut scratch_registers,
                        #[cfg(feature = "dag-bytes")]
                        None,
                    )
                    .unwrap();
                assert!(
                    scratch_registers.is_empty(),
                    "{:?} {offset}",
                    target.architecture
                );
                let bytes = if target.architecture == Architecture::X86_64 {
                    13
                } else {
                    12
                };
                assert_eq!(
                    byte_cost::sequence_bytes(target.architecture, &output),
                    Some(bytes)
                );
                for (destination, source, immediate) in [(4, 0, 1), (5, 4, offset)] {
                    let result = output
                        .iter()
                        .find(|row| {
                            row.operands.last().unwrap().virtual_register
                                == VirtualRegisterId(destination)
                        })
                        .unwrap();
                    assert_eq!(
                        result.kind,
                        SelectedInstructionKind::WrappingAddI64Immediate { offset: immediate }
                    );
                    assert_eq!(
                        result.operands[0].virtual_register,
                        VirtualRegisterId(source)
                    );
                }
            }
        }
    }

    #[test]
    fn a_repair_can_share_its_new_producer_with_an_earlier_consumer() {
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let model = TargetCostModel::for_architecture(target.architecture);
        let mut graph = AeGraph::with_capacity(16);
        let cutoffs = [0, 1, 2, 5, 0, 0];
        let inputs = (0..6)
            .map(|index| graph.add(ENode::External(VirtualRegisterId(index))))
            .collect::<Vec<_>>();
        let index = inputs[4];
        let shared = graph.add(ENode::MulImm(index, 4));
        graph.add_equivalent(shared, ENode::ShlImm(index, 2));
        let mut scaled = |offset: i32| {
            let base = graph.add(ENode::Const(offset as u64));
            let result = graph.add(ENode::AddShiftedLeft {
                base,
                index,
                shift: 2,
            });
            graph.add_equivalent(result, ENode::Add(shared, base));
            graph.add_equivalent(result, ENode::AddImm(shared, offset));
            result
        };
        let first = scaled(8192);
        let second = scaled(14854);
        let other = graph.add(ENode::MulImm(inputs[5], 27752));
        let sum = graph.add(ENode::Add(second, other));
        let literal = graph.add(ENode::Const(1 << 61));
        let roots = [
            inputs[0], inputs[1], inputs[2], first, sum, inputs[3], literal,
        ];
        let outputs = std::array::from_fn::<_, 7, _>(|position| {
            (VirtualRegisterId(10 + position as u32), position)
        });
        let price = |node| byte_cost::node_bytes(&graph, &rows, node);
        let extraction =
            DpExtraction::solve_legal_roots(&graph, &model, &roots, |_| true, price).unwrap();
        let order = extraction.schedule_roots(&graph, &roots);
        assert!(!order.contains(&shared));
        let single_pass = schedule_with_policy(
            super::super::dp_extract::SearchPolicy {
                revisit: false,
                ..model.search
            },
            &graph,
            &extraction,
            &order,
            &outputs,
            &roots,
            model.arch,
            price,
            |_, source| Some((cutoffs[source.0 as usize], None)),
        )
        .unwrap();
        assert_ne!(
            single_pass.replacement(&graph, second),
            Some(ENode::AddImm(shared, 14854))
        );
        let plan = schedule(
            &graph,
            &extraction,
            &order,
            &outputs,
            &roots,
            model.arch,
            price,
            |_, source| Some((cutoffs[source.0 as usize], None)),
        )
        .unwrap();
        assert!(!plan.deferred.contains(&true));
        assert_eq!(
            plan.order.iter().filter(|&&class| class == shared).count(),
            1
        );
        assert_eq!(
            plan.replacement(&graph, first),
            Some(ENode::AddImm(shared, 8192))
        );
        assert_eq!(
            plan.replacement(&graph, second),
            Some(ENode::AddImm(shared, 14854))
        );
    }
    #[test]
    fn a_private_shift_can_end_a_raw_read_before_the_first_output() {
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let rows = EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let model = TargetCostModel::for_architecture(target.architecture);
        // Both graphs choose a four-byte scaled address with a seven-byte
        // negative constant base (11 bytes) over an eight-byte shift plus
        // four-byte immediate add (12 bytes). The raw index dies at the first
        // output, so the 12-byte shift+add avoids a three-byte save.
        for (shift, offset, cutoffs, expected) in [
            (2, -1, &[0, 1, 0][..], 31),
            (3, -1, &[0, 1, 2, 4, 5, 0][..], 27),
        ] {
            let mut graph = AeGraph::with_capacity(12);
            let inputs = (0..cutoffs.len())
                .map(|index| graph.add(ENode::External(VirtualRegisterId(index as u32))))
                .collect::<Vec<_>>();
            let index = *inputs.last().unwrap();
            let shifted = graph.add(ENode::ShlImm(index, shift));
            let base = graph.add(ENode::Const(offset as i64 as u64));
            let scaled = ENode::AddShiftedLeft { base, index, shift };
            let result = graph.add(scaled);
            let immediate = ENode::AddImm(shifted, offset);
            graph.add_equivalent(result, immediate);
            graph.add_equivalent(result, ENode::Add(shifted, base));
            let roots = if shift == 2 {
                [
                    inputs[0],
                    inputs[1],
                    graph.add(ENode::Const(0)),
                    result,
                    inputs[0],
                    graph.add(ENode::Const(102)),
                ]
            } else {
                [
                    inputs[0], inputs[1], inputs[2], result, inputs[3], inputs[4],
                ]
            };
            let outputs = [0, 1, 2, 3, 4, 5]
                .map(|position| (VirtualRegisterId(10 + position), position as usize));
            let price = |node| byte_cost::node_bytes(&graph, &rows, node);
            let extraction =
                DpExtraction::solve_legal_roots(&graph, &model, &roots, |_| true, price).unwrap();
            let order = extraction.schedule_roots(&graph, &roots);
            assert_eq!(
                graph.node(extraction.class_cost(&graph, result).unwrap().best_node),
                scaled
            );
            assert!(!order.contains(&shifted));
            for priced in [false, true] {
                let plan = schedule(
                    &graph,
                    &extraction,
                    &order,
                    &outputs,
                    &roots,
                    model.arch,
                    |node| {
                        if !priced && matches!(node, ENode::ShlImm(..)) {
                            None
                        } else {
                            price(node)
                        }
                    },
                    |_, source| Some((cutoffs[source.0 as usize], None)),
                )
                .unwrap();
                if !priced {
                    assert!(!plan.order.contains(&shifted));
                    assert!(plan.order.contains(&base));
                    assert!(plan.deferred.contains(&true));
                    continue;
                }
                assert_eq!(plan.replacement(&graph, result), Some(immediate));
                assert!(!plan.order.contains(&base));
                assert!(!plan.deferred.contains(&true));
                assert!(
                    plan.order
                        .iter()
                        .position(|&class| class == shifted)
                        .unwrap()
                        < plan
                            .order
                            .iter()
                            .position(|&class| class == inputs[0])
                            .unwrap()
                );
                let mut bytes = 0;
                for &class in &plan.order {
                    let original =
                        graph.node(extraction.class_cost(&graph, class).unwrap().best_node);
                    let node = plan.replacement(&graph, class).unwrap_or(original);
                    if matches!(node, ENode::External(_)) {
                        bytes += 3 * roots.iter().filter(|&&root| root == class).count() as u32;
                    } else {
                        bytes += price(node).unwrap();
                    }
                }
                assert_eq!(bytes, expected);
            }
        }
    }

    #[test]
    fn a_replaced_add_can_discard_a_private_producer_but_not_a_live_output() {
        let mut graph = AeGraph::with_capacity(4);
        let first = graph.add(ENode::External(VirtualRegisterId(0)));
        let high = graph.add(ENode::External(VirtualRegisterId(1)));
        let low = graph.add(ENode::Const(16384));
        let sum = graph.add(ENode::Add(low, high));
        graph.add_equivalent(high, ENode::Const(4294967296));
        graph.add_equivalent(sum, ENode::Const(4294983680));
        let model = TargetCostModel::for_architecture(Architecture::Aarch64);
        let target = target::NativeTarget::linux_arm64();
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let rows = super::super::EmitRows::resolve(
            &environment,
            &environment.selected_keys(),
            target.architecture,
        )
        .unwrap();
        let prices = |node| super::super::byte_cost::node_bytes(&graph, &rows, node);
        for shared in [false, true] {
            let roots = [first, sum, low];
            let roots = &roots[..if shared { 3 } else { 2 }];
            let outputs = [0, 1, 2].map(|index| (VirtualRegisterId(2 + index), index as usize));
            // Exercise placement even when byte pricing can fold the sum earlier.
            let latency = DpExtraction::solve_roots(&graph, &model, roots);
            assert!(matches!(
                graph.node(latency.class_cost(&graph, sum).unwrap().best_node),
                ENode::Add(..)
            ));
            let priced =
                DpExtraction::solve_legal_roots(&graph, &model, roots, |_| true, prices).unwrap();
            for extraction in [&latency, &priced] {
                let order = extraction.schedule_roots(&graph, roots);
                let plan = schedule(
                    &graph,
                    extraction,
                    &order,
                    &outputs[..roots.len()],
                    roots,
                    model.arch,
                    prices,
                    |_, _| Some((0, None)),
                )
                .unwrap();
                assert_eq!(plan.order.contains(&low), shared);
                let selected = graph.node(extraction.class_cost(&graph, sum).unwrap().best_node);
                let result = plan.replacement(&graph, sum).unwrap_or(selected);
                if shared {
                    assert!(matches!(result, ENode::Add(..)));
                } else {
                    assert_eq!(result, ENode::Const(4294983680));
                }
            }
        }
    }

    #[test]
    fn checked_arithmetic_operand_restoration_counts_direct_copies() {
        let mut facts = selected_instructions::SelectedPayloads::default();
        use super::super::*;
        use register_environment::baseline_target_register_environment;
        use target::NativeTarget;

        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
            let register_class = environment
                .constraint(keys.materialize_i64)
                .unwrap()
                .operands[0]
                .class;
            let copy = |source, destination, id| {
                rows.build_copy(
                    VirtualRegisterId(source),
                    VirtualRegisterId(destination),
                    SelectedInstructionId(id),
                    SelectedInstructionProvenance::default(),
                )
            };
            let mut add = rows
                .build_instruction(
                    ENode::Add(EClassId(2), EClassId(3)),
                    VirtualRegisterId(4),
                    SelectedInstructionId(2),
                    SelectedInstructionProvenance::default(),
                    |child| Some(VirtualRegisterId(child.0)),
                )
                .unwrap();
            add.kind = SelectedInstructionKind::ExactAddI64 {
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: facts
                    .exact_facts
                    .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
            };
            let region = [copy(0, 2, 0), copy(1, 3, 1), add];
            let mut temporary = Vec::new();
            // Both operands of `ExactAddI64` simplify to external vregs (`v0`, `v1`),
            // so `checked_operand_for_class` restores `v2` and `v3` via direct copies.
            // Previously `total_new_insts` undercounted those two copies (`1` vs `3`),
            // panicking `debug_assert_eq!(emitted.len(), total_new_insts)` in debug
            // builds and mis-scoring the tie-breaker in release builds.
            let proposal = RegionScratch::new(5).optimize_pure_region(
                &region,
                RegionContext {
                    known_flags: None,
                    virtual_register_capacity: 5,
                    total_uses: &[1, 1, 1, 1, 1],
                    known_consts: &[None; 5],
                    entry_ranges: &[None; 5],
                    entry_range_lanes: None,
                    is_vec128: &[false; 5],
                    banks: &[Some(crate::aegraph::RegFileClass::Gpr); 5],
                    features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                        target::Aarch64FeatureSet::BASELINE_AARCH64,
                    ),
                    emit_rows: &rows,
                    model: &TargetCostModel::for_architecture(target.architecture),
                    gpr64_class: register_class,
                },
                (&mut 3, &mut 5),
                &mut temporary,
                #[cfg(feature = "dag-bytes")]
                None,
            );
            assert!(
                proposal.is_none(),
                "3-instruction checked add with two restored operands must not beat itself"
            );
        }
    }
}
