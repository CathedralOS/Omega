// Bounded-treewidth (width <= 2 plus one optional-leaf pivot) exact byte-cost
// extractor over shared canonical e-classes, run after tree DP verifies covers.
use super::{AeGraph, DpExtraction, EClassId, ENode, ENodeId};

const LIMIT: usize = u128::BITS as usize;
const ABSENT: usize = LIMIT;
const IMPOSSIBLE: u64 = u64::MAX;

// Bounds apply to one extraction including both conditioned branches and
// the initial attempt. These count logical rows and work, not host bytes,
// elapsed time or available memory. LIMIT also bounds the quadratic scans
// for the next minimum-degree class and the depth of backtracking.
const MAX_TILES: usize = 1024;
const MAX_ROWS: usize = 4096;
const MAX_WORK: usize = 65_536;

struct Budget {
    rows: usize, // Remaining DP table rows across direct elimination and conditioned retry.
    work: usize, // Remaining logical table-lookup work units across all attempts.
}

impl Budget {
    fn charge(&mut self, work: usize) -> Result<(), &'static str> {
        self.work = self.work.checked_sub(work).ok_or("work_limit")?;
        Ok(())
    }

    fn table(&mut self, rows: usize, states: usize, messages: usize) -> Result<(), &'static str> {
        self.rows = self.rows.checked_sub(rows).ok_or("row_limit")?;
        // Charge every state and every possible incoming lookup, even if
        // infeasibility lets the inner loop skip one. Each factor is bounded
        // by 8 * MAX_ROWS, MAX_TILES + 1 and LIMIT + 1 respectively.
        self.charge(rows * states * (messages + 1))
    }
}

#[derive(Clone)]
pub(super) struct Plan {
    pub(super) selected: [Option<ENodeId>; LIMIT], // Winning node per canonical class (`None` if absent).
    pub(super) width: u8, // Peak elimination width observed (3 marks a pivoted retry).
    pub(super) bytes: u64, // Total certified additive encoded bytes.
}

#[derive(Clone, Copy)]
struct Choice {
    node: Option<ENodeId>, // `None` represents omitting an optional class.
    bytes: u32,            // Additive encoded byte cost of this node.
    needs: u128,           // Bitmask of optional canonical child classes required by this node.
}

#[derive(Clone, Copy, Default)]
struct Domain {
    start: usize, // Start offset into the flat `choices` slice.
    count: usize, // Number of surviving choices (including trailing absence for optional classes).
}

fn members(mut mask: u128) -> impl Iterator<Item = usize> {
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
    extended: bool,
) -> Result<Plan, &'static str> {
    if graph.class_count() > LIMIT {
        return Err("class_limit");
    }
    let multiplier = if extended { 8 } else { 1 };
    let mut budget = Budget {
        rows: MAX_ROWS * multiplier,
        work: MAX_WORK * multiplier,
    };
    let mut tiles_left = MAX_TILES;
    let mut closure = [0u128; LIMIT];
    let mut domains = [Domain::default(); LIMIT + 1];
    let mut choices = Vec::with_capacity(3 * order.len());
    let mut required = 0u128;
    for &class in order {
        let index = class.0 as usize;
        if !reachable[index] {
            continue;
        }
        let start = choices.len();
        let mut common = u128::MAX;
        let nodes = graph.class_nodes(class);
        tiles_left = tiles_left.checked_sub(nodes.len()).ok_or("tile_limit")?;
        for &node in nodes {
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
    let mut links = [0u128; LIMIT];
    let mut plan = Plan {
        selected: [None; LIMIT],
        width: 0,
        bytes: 0,
    };
    let mut survivors = Vec::new();
    while pending != 0 {
        let class = pending.trailing_zeros() as usize;
        let bit = 1u128 << class;
        pending &= !bit;
        active |= bit;
        let domain = &mut domains[class];
        let options = &mut choices[domain.start..domain.start + domain.count];
        let preferred = tree.costs[class].unwrap().best_node;
        for option in options.iter_mut() {
            option.needs &= !required;
        }
        budget.charge(options.len() * options.len())?;
        survivors.clear();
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
            survivors.push(index);
            dependencies |= option.needs;
        }
        domain.count = 0;
        for &index in &survivors {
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
    match eliminate(
        active,
        links,
        &domains,
        &choices,
        0,
        &mut direct,
        &mut budget,
    ) {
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
    eliminate(active, links, &domains, &choices, 0, &mut plan, &mut budget)?;
    match eliminate(
        active,
        links,
        &domains,
        &choices,
        bit,
        &mut absent,
        &mut budget,
    ) {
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
    mut active: u128,
    mut links: [u128; LIMIT],
    domains: &[Domain],
    choices: &[Choice],
    forbidden: u128,
    plan: &mut Plan,
    budget: &mut Budget,
) -> Result<(), &'static str> {
    let mut steps: Vec<Step> = Vec::with_capacity(active.count_ones() as usize);
    let mut entries: Vec<(u64, usize)> = Vec::new();
    let mut incoming = [0u128; LIMIT];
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
        let bit = 1u128 << class;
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
        let rows = domains[left].count.max(1) * stride;
        budget.table(rows, domains[class].count, bucket.count_ones() as usize)?;
        entries.reserve(rows);
        for row in 0..rows {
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

#[cfg(test)]
mod tests {
    use super::Budget;

    #[test]
    fn charges_whole_tables_and_incoming_lookups_across_attempts() {
        let mut budget = Budget { rows: 11, work: 56 };
        assert_eq!(budget.table(9, 2, 2), Ok(()));
        assert_eq!(budget.table(3, 1, 0), Err("row_limit"));
        assert_eq!(budget.table(1, 2, 0), Ok(()));
        assert_eq!(budget.table(1, 1, 0), Err("work_limit"));
    }
}
