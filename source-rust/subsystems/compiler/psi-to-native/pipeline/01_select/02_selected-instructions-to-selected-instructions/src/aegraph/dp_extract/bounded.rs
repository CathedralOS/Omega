//! Exact extraction of shared, priced graphs. All masks name canonical
//! classes. This runs after the ordinary tree DP has checked legal covers.
use super::{AeGraph, DpExtraction, EClassId, ENode, ENodeId};

const LIMIT: usize = u64::BITS as usize;
const ABSENT: usize = LIMIT;
const IMPOSSIBLE: u64 = u64::MAX;

#[derive(Clone)]
pub(super) struct Plan {
    pub(super) selected: [Option<ENodeId>; LIMIT],
    pub(super) width: u8,
    pub(super) bytes: u64,
}

#[derive(Clone, Copy)]
struct Choice {
    node: Option<ENodeId>,
    bytes: u32,
    needs: u64,
}

#[derive(Clone, Copy, Default)]
struct Domain {
    start: usize,
    count: usize,
}

fn members(mut mask: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let class = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(class)
    })
}

pub(super) fn extract(
    graph: &AeGraph,
    roots: &[EClassId],
    order: &[EClassId],
    tree: &DpExtraction,
    reachable: &[bool],
    can_emit: &impl Fn(ENode) -> bool,
    prices: &[u32],
) -> Result<Plan, &'static str> {
    if graph.class_count() > LIMIT {
        return Err("class_limit");
    }
    let mut closure = [0u64; LIMIT];
    let mut domains = [Domain::default(); LIMIT + 1];
    let mut choices = Vec::with_capacity(3 * order.len());
    let mut required = 0u64;
    for &class in order {
        let index = class.0 as usize;
        if !reachable[index] {
            continue;
        }
        let start = choices.len();
        let mut common = u64::MAX;
        for &node in graph.class_nodes(class) {
            let tile = graph.node(node);
            if !can_emit(tile) {
                continue;
            }
            let (children, arity) = tile.children();
            let mut needs = 0;
            let mut implied = 0;
            let mut realizable = true;
            for &operand in &children[..arity] {
                let child = graph.find_const(operand).0 as usize;
                if tree.costs[child].is_none() {
                    realizable = false;
                    break;
                }
                if closure[child] == 0 {
                    return Err("order");
                }
                needs |= 1 << child;
                implied |= closure[child];
            }
            if !realizable {
                continue;
            }
            if choices.len() - start >= 15 {
                return Err("domain_limit");
            }
            let bytes = prices[node.0 as usize];
            if bytes == 0 && needs == 0 {
                required |= 1 << index;
            }
            common &= implied;
            choices.push(Choice {
                node: Some(node),
                bytes,
                needs,
            });
        }
        if choices.len() == start {
            return Err("no_cover");
        }
        closure[index] = common | (1 << index);
        domains[index] = Domain {
            start,
            count: choices.len() - start,
        };
        choices.push(Choice {
            node: None,
            bytes: 0,
            needs: 0,
        });
    }
    for &root in roots {
        required |= closure[graph.find_const(root).0 as usize];
    }

    // Remove an alternative only when a substitute costs no more and
    // requires a subset of its optional operands. Keep the original tree
    // winner on equivalent states to avoid unnecessary tie changes.
    let mut pending = required;
    let mut active = 0;
    let mut links = [0u64; LIMIT];
    let mut plan = Plan {
        selected: [None; LIMIT],
        width: 0,
        bytes: 0,
    };
    while pending != 0 {
        let class = pending.trailing_zeros() as usize;
        let bit = 1u64 << class;
        pending &= !bit;
        active |= bit;
        let domain = &mut domains[class];
        let options = &mut choices[domain.start..domain.start + domain.count];
        let preferred = tree.costs[class].unwrap().best_node;
        for option in options.iter_mut() {
            option.needs &= !required;
        }
        let mut keep = 0u64;
        let mut dependencies = 0;
        for (index, option) in options.iter().enumerate() {
            let rank = |choice: &Choice, position| {
                (
                    choice.bytes,
                    choice.needs.count_ones(),
                    choice.node != Some(preferred),
                    position,
                )
            };
            if options.iter().enumerate().any(|(position, other)| {
                other.needs & !option.needs == 0 && rank(other, position) < rank(option, index)
            }) {
                continue;
            }
            keep |= 1 << index;
            dependencies |= option.needs;
        }
        domain.count = 0;
        for index in members(keep) {
            options[domain.count] = options[index];
            domain.count += 1;
        }
        if required & bit == 0 {
            // Optional states append absence after all real alternatives.
            choices[domain.start + domain.count] = Choice {
                node: None,
                bytes: 0,
                needs: 0,
            };
            domain.count += 1;
        }
        links[class] |= dependencies;
        for child in members(dependencies) {
            links[child] |= bit;
        }
        pending |= dependencies & !active;
    }

    // Isolated required choices are already sorted down to one survivor.
    for class in members(active) {
        if links[class] == 0 {
            let chosen = choices[domains[class].start];
            plan.bytes += u64::from(chosen.bytes);
            plan.selected[class] = chosen.node;
            active &= !(1 << class);
        }
    }
    if active == 0 {
        return Ok(plan);
    }
    let mut direct = plan.clone();
    match eliminate(active, links, &domains, &choices, 0, &mut direct) {
        Ok(()) => return Ok(direct),
        Err("width") => {}
        Err(reason) => return Err(reason),
    }

    // One bounded retry. An optional leaf with a single encoding is
    // either absent (forbid all uses) or present (charge it once).
    // Both branches must fit the same two-neighbor table bound.
    let pivot = members(active)
        .filter(|&class| {
            let domain = domains[class];
            domain.count == 2
                && choices[domain.start].needs == 0
                && choices[domain.start + 1].node.is_none()
        })
        .max_by_key(|&class| links[class].count_ones())
        .ok_or("width")?;
    let bit = 1 << pivot;
    active &= !bit;
    for neighbor in members(links[pivot]) {
        links[neighbor] &= !bit;
    }
    plan.width = 3; // Conditioned solve, not a general width-three table.
    let mut absent = plan.clone();
    let chosen = choices[domains[pivot].start];
    plan.selected[pivot] = chosen.node;
    plan.bytes += u64::from(chosen.bytes);
    eliminate(active, links, &domains, &choices, 0, &mut plan)?;
    match eliminate(active, links, &domains, &choices, bit, &mut absent) {
        Ok(()) if absent.bytes <= plan.bytes => Ok(absent),
        Ok(()) | Err("infeasible") => Ok(plan),
        Err(reason) => Err(reason),
    }
}

// Each eliminated vertex contributes one conditional minimum and one
// backpointer per boundary assignment. Leaves produce unary messages.
// Only a component with a cycle can reach the two-neighbor case.
struct Step {
    class: usize,
    boundary: [usize; 2],
    stride: usize,
    offset: usize,
}
impl Step {
    fn row(&self, assignment: &[usize]) -> usize {
        self.offset + assignment[self.boundary[0]] * self.stride + assignment[self.boundary[1]]
    }
}

fn eliminate(
    mut active: u64,
    mut links: [u64; LIMIT],
    domains: &[Domain],
    choices: &[Choice],
    forbidden: u64,
    plan: &mut Plan,
) -> Result<(), &'static str> {
    let mut steps: Vec<Step> = Vec::with_capacity(active.count_ones() as usize);
    let mut entries: Vec<(u64, usize)> = Vec::new();
    let mut incoming = [0u64; LIMIT];
    let mut assignment = [0; LIMIT + 1];
    let state = |class: usize, position: usize| choices[domains[class].start + position];
    while active != 0 {
        let class = members(active)
            .min_by_key(|&index| links[index].count_ones())
            .unwrap();
        let neighbors = links[class];
        let width = neighbors.count_ones() as u8;
        if width > 2 {
            return Err("width");
        }
        plan.width = plan.width.max(width);
        let bit = 1u64 << class;
        active &= !bit;
        let mut adjacent = members(neighbors);
        let left = adjacent.next().unwrap_or(ABSENT);
        let right = adjacent.next().unwrap_or(ABSENT);
        let stride = domains[right].count.max(1);
        let step = Step {
            class,
            boundary: [left, right],
            stride,
            offset: entries.len(),
        };
        let bucket = incoming[class];
        for neighbor in members(neighbors) {
            // Remove consumed messages from both endpoints, then add
            // the fill edge and the new message to the remaining graph.
            incoming[neighbor] = (incoming[neighbor] & !bucket) | (1 << steps.len());
            links[neighbor] = (links[neighbor] & !bit) | (neighbors & !(1 << neighbor));
        }
        for row in 0..domains[left].count.max(1) * stride {
            assignment[left] = row / stride;
            assignment[right] = row % stride;
            let mut needed = false;
            let mut absent = forbidden;
            for neighbor in members(neighbors) {
                let selected = state(neighbor, assignment[neighbor]);
                needed |= selected.needs & bit != 0;
                if selected.node.is_none() {
                    absent |= 1 << neighbor;
                }
            }
            let mut best = (IMPOSSIBLE, 0);
            for position in 0..domains[class].count {
                let selected = state(class, position);
                if (needed && selected.node.is_none()) || selected.needs & absent != 0 {
                    continue;
                }
                assignment[class] = position;
                let mut cost = u64::from(selected.bytes);
                for previous in members(bucket) {
                    cost = cost.saturating_add(entries[steps[previous].row(&assignment)].0);
                }
                best = best.min((cost, position));
            }
            if width == 0 {
                if best.0 == IMPOSSIBLE {
                    return Err("infeasible");
                }
                plan.bytes += best.0;
            }
            entries.push(best);
        }
        steps.push(step);
    }
    for step in steps.iter().rev() {
        let position = entries[step.row(&assignment)].1;
        assignment[step.class] = position;
        plan.selected[step.class] = state(step.class, position).node;
    }
    Ok(())
}
