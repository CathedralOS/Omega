// Opt-in structural profiler (`dag-profile` feature) that logs static region,
// schedule, fanout, and exclusion metrics for `aegraph` visits.
use super::*;
use std::ops::Range;

#[derive(Default)]
pub(super) struct Block {
    regions: Vec<Range<usize>>, // Instruction index ranges of pure regions seen in the current block.
    recorded: usize, // Number of regions recorded via `record`; must match `regions.len()` to replay.
    split_work: u64, // Sum of scheduled node latencies across the separate regions.
    split_copies: usize, // Sum of copy-needing roots across the separate regions.
    replay: bool, // True during the diagnostic joined-region replay, which stops before emission.
    pub(super) emitted: usize, // Total instructions emitted for this block.
}

fn name(instruction: &SelectedInstruction) -> String {
    let mut name = format!("{:?}", instruction.kind);
    name.truncate(name.find([' ', '(', '{']).unwrap_or(name.len()));
    name
}

impl Block {
    pub(super) fn start(&mut self, range: Range<usize>) {
        self.regions.push(range);
    }

    // Return true for the diagnostic replay, which must stop before emission.
    pub(super) fn record(
        &mut self,
        graph: &AeGraph,
        model: &TargetCostModel,
        roots: &[EClassId],
        plan: &DpExtraction,
        schedule: &[EClassId],
    ) -> bool {
        let mut work = 0u64;
        let mut chosen_count = 0usize;
        let mut latency = 0u64;
        let mut depths = vec![0u64; graph.class_count()];
        let mut materialized = vec![false; graph.class_count()];
        let mut uses = vec![0usize; graph.class_count()];
        for &class in schedule {
            let node = graph.node(plan.class_cost(graph, class).unwrap().best_node);
            let own = u64::from(model.node_latency(node));
            work += own;
            let (children, count) = node.children();
            let mut depth = 0;
            for (position, &child) in children[..count].iter().enumerate() {
                let child = graph.find_const(child);
                let index = child.0 as usize;
                if !children[..position]
                    .iter()
                    .any(|&other| graph.find_const(other) == child)
                {
                    uses[index] += 1;
                }
                depth = depth.max(depths[index]);
            }
            let index = class.0 as usize;
            depths[index] = depth + own;
            latency = latency.max(depths[index]);
            materialized[index] = !matches!(node, ENode::External(_) | ENode::ExternalVec(_));
            chosen_count += usize::from(materialized[index]);
        }
        let reused = uses
            .iter()
            .zip(&materialized)
            .filter(|&(count, internal)| *internal && *count > 1)
            .count();
        // First internal output can reuse its destination. Each additional
        // output and each external result needs at least one copy.
        let copies = roots
            .iter()
            .filter(|&&root| !std::mem::take(&mut materialized[graph.find_const(root).0 as usize]))
            .count();
        if self.replay {
            eprintln!(
                "DAG joined {} {} {work} {copies}",
                self.split_work, self.split_copies
            );
            return true;
        }
        self.recorded += 1;
        self.split_work += work;
        self.split_copies += copies;
        let order = graph.topological_order();
        let alternatives = order
            .iter()
            .filter(|&&class| graph.class_nodes(class).len() > 1)
            .count();
        let optimum = dag_oracle::optimum(graph, model, roots).map_or(-1, i64::from);
        let peak = schedule_peak_live_regs(graph, plan, schedule, roots);
        // Compare against the tree winner on the same saturated graph. A
        // shared value in the schedule does not itself mean the second pass
        // changed anything. Ignore alternatives outside the reachable plan.
        if alternatives != 0 {
            let tree = DpExtraction::solve(graph, model);
            if schedule.iter().any(|&class| {
                tree.class_cost(graph, class).map(|cost| cost.best_node)
                    != plan.class_cost(graph, class).map(|cost| cost.best_node)
            }) {
                let tree_schedule = tree.schedule_roots(graph, roots);
                let mut tree_work = 0u64;
                let mut tree_count = 0usize;
                for &class in &tree_schedule {
                    let node = graph.node(tree.class_cost(graph, class).unwrap().best_node);
                    tree_work += u64::from(model.node_latency(node));
                    tree_count +=
                        usize::from(!matches!(node, ENode::External(_) | ENode::ExternalVec(_)));
                }
                let tree_peak = schedule_peak_live_regs(graph, &tree, &tree_schedule, roots);
                eprintln!(
                    "DAG choice {tree_work} {work} {tree_count} {chosen_count} {tree_peak} {peak}"
                );
            }
        }
        eprintln!(
            "DAG graph {} {} {} {alternatives} {reused} {peak} {latency} {work} {optimum}",
            self.regions.last().unwrap().len(),
            order.len(),
            roots.len()
        );
        false
    }

    pub(super) fn report(
        &mut self,
        instructions: &[SelectedInstruction],
        protected: &[SelectedInstructionId],
        edge_arguments: &[bool],
        definitions: &[u32],
    ) -> Option<Vec<SelectedInstruction>> {
        let mut region_ids = vec![None; instructions.len()];
        let mut producers = Vec::new();
        let mut replayable = self.regions.len() >= 2 && self.regions.len() == self.recorded;
        for (index, range) in self.regions.iter().enumerate() {
            for position in range.clone() {
                let instruction = &instructions[position];
                region_ids[position] = Some(index);
                producers.push((
                    instruction.operands.last().unwrap().virtual_register.0,
                    position,
                ));
                // Never conflate implicit flags or distinct versions of a register.
                replayable &=
                    !matches!(instruction.kind, SelectedInstructionKind::SelectI64 { .. })
                        && instruction
                            .vreg_uses()
                            .all(|source| definitions[source.0 as usize] == 1);
            }
        }
        producers.sort_unstable();
        let mut consumers = vec![[0usize; 3]; instructions.len()];
        for (position, instruction) in instructions.iter().enumerate() {
            if region_ids[position].is_none() {
                let reason = if instruction.kind.call_target().is_some() {
                    "call"
                } else if protected.binary_search(&instruction.id).is_ok() {
                    "protected"
                } else if instruction
                    .vreg_defs()
                    .any(|value| edge_arguments[value.0 as usize])
                {
                    "edge"
                } else if !instruction.implicit_defs.is_empty()
                    || !instruction.implicit_uses.is_empty()
                {
                    "implicit"
                } else if instruction
                    .operands
                    .iter()
                    .any(|operand| operand.fixed_view.is_some() || operand.tied_to.is_some())
                {
                    "constrained"
                } else {
                    "other"
                };
                eprintln!("DAG excluded {reason} {}", name(instruction));
            }
            for (operand_index, operand) in instruction.operands.iter().enumerate() {
                if !operand.access.reads()
                    || instruction.operands[..operand_index].iter().any(|earlier| {
                        earlier.access.reads()
                            && earlier.virtual_register == operand.virtual_register
                    })
                {
                    continue;
                }
                let Ok(index) = producers
                    .binary_search_by_key(&operand.virtual_register.0, |&(register, _)| register)
                else {
                    continue;
                };
                let producer = producers[index].1;
                if producer >= position {
                    continue;
                }
                let category = if region_ids[position].is_none() {
                    2
                } else if region_ids[producer] == region_ids[position] {
                    0
                } else {
                    1
                };
                consumers[producer][category] += 1;
                let boundary = if category == 1 {
                    let first = self.regions[region_ids[producer].unwrap()].end;
                    if region_ids[first].is_some() {
                        "flags".to_owned()
                    } else {
                        name(&instructions[first])
                    }
                } else {
                    "-".to_owned()
                };
                eprintln!(
                    "DAG edge {category} {} {} {boundary}",
                    name(&instructions[producer]),
                    name(instruction)
                );
            }
        }
        for &(_, position) in &producers {
            let [local, separated, excluded] = consumers[position];
            if local + separated + excluded >= 2 {
                eprintln!(
                    "DAG fanout {} {local} {separated} {excluded}",
                    name(&instructions[position])
                );
            }
        }
        eprintln!(
            "DAG block {} {} {} {}",
            instructions.len(),
            producers.len(),
            self.regions.len(),
            self.emitted
        );
        if !replayable || producers.len() > 128 {
            return None;
        }
        self.replay = true;
        Some(
            self.regions
                .iter()
                .flat_map(|range| instructions[range.clone()].iter().cloned())
                .collect(),
        )
    }
}
