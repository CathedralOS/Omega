// Offline treewidth-2 min-sum variable elimination over validated, acyclic byte graphs;
// see `../noltis/README.md` for the reduction and certificate boundary.
use super::{Graph, verify};

const IMPOSSIBLE: u64 = u64::MAX; // Prohibitive factor cost for an unsatisfied child dependency.
const NO_CHOICE: u8 = u8::MAX; // Domain sentinel representing an omitted (undemanded) class.
const MAX_CLASSES: usize = 64; // Bitmask ceiling (u64) on classes handled by elimination.
const MAX_TILES_PER_CLASS: usize = 15; // Leaves room for `NO_CHOICE` within 16 states (256 rows/table).

#[derive(Clone, Copy)]
struct State {
    choice: u8, // Original tile index in `graph.classes[class]`, or `NO_CHOICE` if omitted.
    price: u64, // Encoded byte cost of this tile (0 for `NO_CHOICE`).
    needs: u64, // Bitmask of non-mandatory child classes demanded by this tile.
}

#[derive(Clone, Copy)]
struct Boundary {
    classes: [u8; 2], // Up to 2 remaining neighbor class IDs in the factor's scope.
    len: u8,          // Active prefix length in 0..=2.
}

impl Boundary {
    #[inline]
    fn contains(&self, class: u8) -> bool {
        (self.len >= 1 && self.classes[0] == class) || (self.len == 2 && self.classes[1] == class)
    }
}

struct DomainTable {
    offsets: [u32; MAX_CLASSES + 1], // CSR offsets into `states`, one contiguous slice per class.
    states: Vec<State>, // Surviving (optionally pruned) tile states plus optional `NO_CHOICE`.
}

impl DomainTable {
    #[inline]
    fn class_states(&self, class: usize) -> &[State] {
        let start = self.offsets[class] as usize;
        let end = self.offsets[class + 1] as usize;
        &self.states[start..end]
    }

    #[inline]
    fn class_len(&self, class: usize) -> usize {
        (self.offsets[class + 1] - self.offsets[class]) as usize
    }
}

fn bit(class: usize) -> u64 {
    1u64 << class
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

// An operand can be unavoidable even if it occurs at different depths
// under different alternatives. A free leaf can always be provided.
fn mandatory(graph: &Graph) -> Option<u64> {
    let class_count = graph.classes.len();
    if class_count > MAX_CLASSES {
        return None;
    }
    let mut closure = [0u64; MAX_CLASSES];
    let mut pending = (0..class_count).fold(0u64, |mask, class| mask | bit(class));
    let mut required = 0u64;
    while pending != 0 {
        let previous = pending;
        'classes: for class in members(previous) {
            let mut common = u64::MAX;
            for tile in &graph.classes[class] {
                let mut dependencies = 0u64;
                for &child in &tile.children {
                    if child >= class_count {
                        return None;
                    }
                    if closure[child] == 0 {
                        continue 'classes;
                    }
                    dependencies |= closure[child];
                }
                common &= dependencies;
                if tile.bytes? == 0 && tile.children.is_empty() {
                    required |= bit(class);
                }
            }
            closure[class] = common | bit(class);
            pending &= !bit(class);
        }
        if pending == previous {
            return None;
        }
    }
    for &root in &graph.roots {
        if root >= class_count {
            return None;
        }
        required |= closure[root];
    }
    Some(required)
}

fn domains(graph: &Graph, required: u64, prune: bool) -> DomainTable {
    let total_tiles: usize = graph.classes.iter().map(Vec::len).sum();
    let mut offsets = [0u32; MAX_CLASSES + 1];
    let mut states = Vec::with_capacity(total_tiles + graph.classes.len());
    let mut raw = [State {
        choice: NO_CHOICE,
        price: 0,
        needs: 0,
    }; MAX_TILES_PER_CLASS];
    for (class, tiles) in graph.classes.iter().enumerate() {
        let tile_count = tiles.len();
        for (index, tile) in tiles.iter().enumerate() {
            raw[index] = State {
                choice: index as u8,
                price: u64::from(tile.bytes.unwrap()),
                needs: tile
                    .children
                    .iter()
                    .fold(0u64, |mask, &child| mask | bit(child))
                    & !required,
            };
        }
        let slice = &raw[..tile_count];
        if prune {
            // A substitute must need a subset. Break equal-price, identical
            // requirements by original position so one witness survives.
            for state in slice {
                let dominated = slice.iter().any(|other| {
                    other.needs & !state.needs == 0
                        && (other.price, other.needs.count_ones(), other.choice)
                            < (state.price, state.needs.count_ones(), state.choice)
                });
                if !dominated {
                    states.push(*state);
                }
            }
        } else {
            states.extend_from_slice(slice);
        }
        if required & bit(class) == 0 {
            states.push(State {
                choice: NO_CHOICE,
                price: 0,
                needs: 0,
            });
        }
        offsets[class + 1] = states.len() as u32;
    }
    DomainTable { offsets, states }
}

#[derive(Clone, Copy)]
struct Table {
    boundary: Boundary, // Variables indexing this factor table (len 1 or 2).
    costs_start: u32,   // Starting index into the flat `table_costs` arena.
}

#[inline]
fn row(boundary: Boundary, domains: &DomainTable, assignment: &[u8; MAX_CLASSES]) -> usize {
    match boundary.len {
        0 => 0,
        1 => assignment[boundary.classes[0] as usize] as usize,
        _ => {
            let first_class = boundary.classes[0] as usize;
            let second_class = boundary.classes[1] as usize;
            (assignment[first_class] as usize) * domains.class_len(second_class)
                + (assignment[second_class] as usize)
        }
    }
}

#[derive(Clone, Copy)]
struct Step {
    class: u8,          // Class eliminated at this step (reconstructed in reverse order).
    boundary: Boundary, // Conditioning neighbor classes at elimination time.
    choices_start: u32, // Starting index into `step_choices` for this step's argmin table.
}

pub(super) struct Certificate {
    pub(super) bytes: u64, // Verified optimal byte cost matching `byte_oracle::verify`.
    pub(super) width: usize, // Maximum elimination degree encountered (0, 1, or 2).
    pub(super) peak: usize, // Largest factor table row count allocated during elimination.
}

pub(super) fn certificate(graph: &Graph, prune: bool) -> Option<Certificate> {
    // At most 64 classes, 16 states including absence, 256 rows per table.
    let class_count = graph.classes.len();
    if class_count > MAX_CLASSES
        || graph
            .classes
            .iter()
            .any(|tiles| tiles.is_empty() || tiles.len() > MAX_TILES_PER_CLASS)
    {
        return None;
    }
    let required = mandatory(graph)?;
    let domains = domains(graph, required, prune);
    let mut pending = required;
    let mut active = 0u64;
    let mut tables = Vec::new();
    let mut table_costs = Vec::new();
    while let Some(parent) = members(pending).next() {
        active |= bit(parent);
        let parent_states = domains.class_states(parent);
        let optional = parent_states
            .iter()
            .fold(0u64, |mask, state| mask | state.needs);
        pending = (pending | optional) & !active;
        for child in members(optional) {
            let child_states = domains.class_states(child);
            let costs_start = table_costs.len() as u32;
            table_costs.reserve(parent_states.len() * child_states.len());
            let child_bit = bit(child);
            for source in parent_states {
                let needs_child = source.needs & child_bit != 0;
                for target in child_states {
                    table_costs.push(if needs_child && target.choice == NO_CHOICE {
                        IMPOSSIBLE
                    } else {
                        0
                    });
                }
            }
            tables.push(Table {
                boundary: Boundary {
                    classes: [parent as u8, child as u8],
                    len: 2,
                },
                costs_start,
            });
        }
    }

    let mut assignment = [0u8; MAX_CLASSES];
    let mut neighbors = [0u64; MAX_CLASSES];
    let mut bucket: Vec<Table> = Vec::new();
    let mut next_tables: Vec<Table> = Vec::new();
    let mut steps = Vec::with_capacity(active.count_ones() as usize);
    let mut step_choices = Vec::new();
    let mut bytes = 0u64;
    let mut width = 0usize;
    let mut peak = 0usize;
    while active != 0 {
        neighbors[..class_count].fill(0);
        for table in &tables {
            if table.boundary.len == 2 {
                let left = table.boundary.classes[0] as usize;
                let right = table.boundary.classes[1] as usize;
                neighbors[left] |= bit(right);
                neighbors[right] |= bit(left);
            }
        }
        let class = members(active).min_by_key(|&class| neighbors[class].count_ones())?;
        let neighbor_mask = neighbors[class];
        let degree = neighbor_mask.count_ones() as usize;
        if degree > 2 {
            return None;
        }
        let mut boundary = Boundary {
            classes: [0, 0],
            len: degree as u8,
        };
        let mut remaining_mask = neighbor_mask;
        for slot in boundary.classes.iter_mut().take(degree) {
            let member = remaining_mask.trailing_zeros() as u8;
            *slot = member;
            remaining_mask &= remaining_mask - 1;
        }
        active &= !bit(class);
        bucket.clear();
        next_tables.clear();
        let class_u8 = class as u8;
        for &table in &tables {
            if table.boundary.contains(class_u8) {
                bucket.push(table);
            } else {
                next_tables.push(table);
            }
        }
        std::mem::swap(&mut tables, &mut next_tables);
        let rows = match boundary.len {
            0 => 1,
            1 => domains.class_len(boundary.classes[0] as usize),
            _ => {
                domains.class_len(boundary.classes[0] as usize)
                    * domains.class_len(boundary.classes[1] as usize)
            }
        };
        width = width.max(degree);
        peak = peak.max(rows);
        let costs_start = table_costs.len() as u32;
        if boundary.len > 0 {
            table_costs.reserve(rows);
        }
        let choices_start = step_choices.len() as u32;
        step_choices.reserve(rows);
        let class_states = domains.class_states(class);
        let mut zero_boundary_cost = 0u64;
        for row_index in 0..rows {
            match boundary.len {
                0 => {}
                1 => {
                    assignment[boundary.classes[0] as usize] = row_index as u8;
                }
                _ => {
                    let first_class = boundary.classes[0] as usize;
                    let second_class = boundary.classes[1] as usize;
                    let second_class_length = domains.class_len(second_class);
                    assignment[first_class] = (row_index / second_class_length) as u8;
                    assignment[second_class] = (row_index % second_class_length) as u8;
                }
            }
            let mut best_cost = u64::MAX;
            let mut best_choice = 0u8;
            let mut has_best = false;
            for (position, state) in class_states.iter().enumerate() {
                assignment[class] = position as u8;
                let mut total = state.price;
                for table in &bucket {
                    let offset =
                        table.costs_start as usize + row(table.boundary, &domains, &assignment);
                    total = total.saturating_add(table_costs[offset]);
                }
                if !has_best || total < best_cost {
                    best_cost = total;
                    best_choice = position as u8;
                    has_best = true;
                }
            }
            if !has_best {
                return None;
            }
            if boundary.len == 0 {
                zero_boundary_cost = best_cost;
            } else {
                table_costs.push(best_cost);
            }
            step_choices.push(best_choice);
        }
        if boundary.len == 0 {
            bytes = bytes.checked_add(zero_boundary_cost)?;
        } else {
            tables.push(Table {
                boundary,
                costs_start,
            });
        }
        steps.push(Step {
            class: class_u8,
            boundary,
            choices_start,
        });
    }
    for step in steps.iter().rev() {
        let offset = step.choices_start as usize + row(step.boundary, &domains, &assignment);
        assignment[step.class as usize] = step_choices[offset];
    }
    let mut plan = vec![None; class_count];
    let mut demanded = [0u8; MAX_CLASSES];
    let mut demanded_len = 0usize;
    let mut queued = 0u64;
    for &root in &graph.roots {
        let root_bit = bit(root);
        if queued & root_bit == 0 {
            queued |= root_bit;
            demanded[demanded_len] = root as u8;
            demanded_len += 1;
        }
    }
    while demanded_len > 0 {
        demanded_len -= 1;
        let class = demanded[demanded_len] as usize;
        let choice_u8 = domains.class_states(class)[assignment[class] as usize].choice;
        if choice_u8 == NO_CHOICE {
            return None;
        }
        let choice = choice_u8 as usize;
        plan[class] = Some(choice);
        for &child in &graph.classes[class][choice].children {
            let child_bit = bit(child);
            if queued & child_bit == 0 {
                queued |= child_bit;
                demanded[demanded_len] = child as u8;
                demanded_len += 1;
            }
        }
    }
    assert_eq!(verify(graph, &plan), Ok(bytes));
    Some(Certificate { bytes, width, peak })
}

#[test]
fn shared_constants_reduce_from_width_three_to_two() {
    // Arm64 dungeon_crawler_models. The three OR classes share both high
    // halves and reach 256 through three distinct low-byte computations.
    let mut graph = super::graph(
        include_str!("../../../../tests/fixtures/byte_oracle/positive/shared_constants/graph.txt")
            .trim(),
    );
    assert!(certificate(&graph, false).is_none());
    let answer = certificate(&graph, true).unwrap();
    assert_eq!((answer.width, answer.bytes), (2, 28));
    assert_eq!(super::solve(&graph, 100_000).unwrap().bytes, answer.bytes);
    // Synthetic prices only. The same topology no longer reduces when
    // constructing the low bytes from 256 can beat each direct constant.
    for class in [4, 7, 8] {
        graph.classes[class][0].bytes = Some(8);
    }
    assert!(certificate(&graph, true).is_none());
    assert_eq!(super::solve(&graph, 100_000).unwrap().bytes, 28);
}

#[test]
fn each_producer_is_paid_once_across_roots_and_repeated_operands() {
    let graph = super::graph("0,1,0 Direct~1@7;Use~1@1,2,2|Direct~1@7;Use~1@1,2|Shared~1@8");
    let answer = certificate(&graph, true).unwrap();
    assert_eq!((answer.width, answer.bytes), (1, 10));
    assert_eq!(super::solve(&graph, 1000).unwrap().bytes, answer.bytes);
}

#[test]
fn a_common_operand_can_be_required_at_different_depths() {
    let graph = super::graph("0 Direct~1@5,2;Use~1@2,1|Via~1@1,2|Base~1@4");
    assert_eq!(mandatory(&graph), Some(bit(0) | bit(2)));
    assert_eq!(certificate(&graph, true).unwrap().bytes, 7);
}

#[test]
fn incomparable_choices_can_still_leave_a_width_three_core() {
    let graph = super::graph(
        "0,1,2 A~1@1,3;B~1@1,4;C~1@1,5|A~1@1,3;B~1@1,4;C~1@1,5|A~1@1,3;B~1@1,4;C~1@1,5|A~1@4|B~1@4|C~1@4",
    );
    assert_eq!(super::solve(&graph, 1000).unwrap().bytes, 7);
    assert!(certificate(&graph, true).is_none());
}

#[test]
fn reject_unknown_prices_and_cycles_before_pruning() {
    for key in ["0 Known~1@1;Unknown~1@?", "0 Direct~1@1;Loop~1@2,0"] {
        assert!(certificate(&super::graph(key), true).is_none());
    }
}

#[test]
fn overlapping_producer_sets_match_enumeration() {
    // Every combination of three optional producers per demand, with
    // a direct alternative. Include ties, shared work and unused classes.
    for masks in 0u64..512 {
        let mut graph = super::graph(
            "0,1,2 Direct~1@5;Use~1@1|Direct~1@7;Use~1@2|Direct~1@9;Use~1@3|Left~1@2|Center~1@3|Right~1@4",
        );
        for (class, choices) in graph.classes.iter_mut().take(3).enumerate() {
            choices[1].children = members((masks >> (class * 3)) & 7)
                .map(|child| child + 3)
                .collect();
        }
        let exact = super::solve(&graph, 1000).unwrap();
        // With just one missing edge the two degree-two endpoints
        // eliminate to a four-clique. All nine edges also exceed width two.
        if masks.count_ones() >= 8 {
            assert!(certificate(&graph, true).is_none());
        } else {
            let result = certificate(&graph, true).unwrap();
            assert_eq!(result.bytes, exact.bytes, "{masks}");
        }
    }
}
