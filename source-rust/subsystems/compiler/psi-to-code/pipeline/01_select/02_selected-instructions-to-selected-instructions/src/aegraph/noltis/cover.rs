//! Offline certificates for additive, pre-placement extraction. Input is
//! an acyclic, priced demand graph. See the reduction proof in ../README.md.
use super::super::EmitRows;
use super::super::byte_oracle::{Graph, verify};
use std::collections::VecDeque;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(in super::super) enum Kind {
    Fixed,
    Independent,
    Unary,
    Bipartite,
    Interacting,
    Forest,
}

struct Cover {
    offset: i64,
    weight: Vec<i64>,
    edges: Vec<(usize, usize)>,
    kind: Kind,
    required: Vec<bool>,
}

fn price(graph: &Graph, class: usize, available: &[bool]) -> Option<(i64, usize)> {
    graph.classes[class]
        .iter()
        .enumerate()
        .filter(|(_, tile)| tile.children.iter().all(|&child| available[child]))
        .map(|(index, tile)| (i64::from(tile.bytes.unwrap()), index))
        .min()
}

// Every root and every child needed by all alternatives of a required
// class must be present. Free inputs can always be made available.
fn mandatory(graph: &Graph) -> Option<Vec<bool>> {
    let mut required = vec![false; graph.classes.len()];
    let mut pending = graph.roots.clone();
    for (class, choices) in graph.classes.iter().enumerate() {
        if choices.is_empty() || choices.iter().any(|tile| tile.bytes.is_none()) {
            return None;
        }
        required[class] = choices
            .iter()
            .any(|tile| tile.bytes == Some(0) && tile.children.is_empty());
    }
    while let Some(root) = pending.pop() {
        if std::mem::replace(&mut required[root], true) {
            continue;
        }
        let tiles = &graph.classes[root];
        for &child in &tiles[0].children {
            if tiles.iter().all(|tile| tile.children.contains(&child)) {
                pending.push(child);
            }
        }
    }
    Some(required)
}

impl Cover {
    fn reduce(graph: &Graph) -> Option<Self> {
        let required = mandatory(graph)?;
        let mut kind = if graph.classes.iter().any(|tiles| tiles.len() > 1) {
            Kind::Independent
        } else {
            Kind::Fixed
        };
        let mut weight = vec![0; required.len()];
        let mut edges = Vec::new();
        let mut offset = 0;
        let mut available = required.clone();
        for (root, tiles) in graph.classes.iter().enumerate() {
            let mut optional = Vec::new();
            for &child in tiles.iter().flat_map(|tile| &tile.children) {
                if !required[child] && !optional.contains(&child) {
                    optional.push(child);
                    if optional.len() > 2 {
                        return None;
                    }
                }
            }
            if !required[root] {
                // Optional producers must be independently materializable.
                if !optional.is_empty() {
                    return None;
                }
                weight[root] += price(graph, root, &available)?.0;
                continue;
            }
            let neither = price(graph, root, &available);
            match optional.as_slice() {
                [] => offset += neither?.0,
                &[vertex] => {
                    let absent = neither?.0;
                    available[vertex] = true;
                    weight[vertex] += price(graph, root, &available)?.0 - absent;
                    available[vertex] = false;
                    offset += absent;
                    if kind != Kind::Bipartite {
                        kind = Kind::Unary;
                    }
                }
                &[left, right] if neither.is_none() => {
                    available[left] = true;
                    let left_only = price(graph, root, &available)?.0;
                    available[right] = true;
                    let both = price(graph, root, &available)?.0;
                    available[left] = false;
                    let right_only = price(graph, root, &available)?.0;
                    available[right] = false;
                    offset += left_only + right_only - both;
                    weight[left] += both - right_only;
                    weight[right] += both - left_only;
                    edges.push((left, right));
                    kind = Kind::Bipartite;
                }
                _ => return None,
            }
        }
        Some(Self {
            offset,
            weight,
            edges,
            kind,
            required,
        })
    }

    // Reconstruct only demanded tiles. Every selected positive-cost
    // producer must earn its price in the actual, reachable schedule.
    fn verify_plan(&self, graph: &Graph, selected: &[bool]) -> u64 {
        assert!(
            self.edges
                .iter()
                .all(|&(left, right)| selected[left] || selected[right])
        );
        let mut available = self.required.clone();
        let mut bound = self.offset;
        for (vertex, &chosen) in selected.iter().enumerate() {
            if chosen {
                available[vertex] = true;
                bound += self.weight[vertex];
            }
        }
        let mut plan = vec![None; available.len()];
        let mut pending = graph.roots.clone();
        while let Some(root) = pending.pop() {
            if plan[root].is_none() {
                let (_, index) = price(graph, root, &available).unwrap();
                plan[root] = Some(index);
                pending.extend_from_slice(&graph.classes[root][index].children);
            }
        }
        let bytes = verify(graph, &plan).unwrap();
        assert_eq!(i64::try_from(bytes).unwrap(), bound);
        bytes
    }

    fn orient(&mut self) -> Option<Vec<bool>> {
        let mut side = vec![None; self.weight.len()];
        let mut adjacent = vec![Vec::new(); side.len()];
        for &(left, right) in &self.edges {
            adjacent[left].push(right);
            adjacent[right].push(left);
        }
        for root in 0..side.len() {
            if side[root].is_some() || adjacent[root].is_empty() {
                continue;
            }
            side[root] = Some(true);
            let mut pending = vec![root];
            while let Some(vertex) = pending.pop() {
                for &other in &adjacent[vertex] {
                    if side[other] == side[vertex] {
                        return None;
                    }
                    if side[other].is_none() {
                        side[other] = Some(!side[vertex].unwrap());
                        pending.push(other);
                    }
                }
            }
        }
        for (left, right) in &mut self.edges {
            if side[*left] == Some(false) {
                std::mem::swap(left, right);
            }
        }
        Some(side.into_iter().map(Option::unwrap_or_default).collect())
    }

    fn cut(&self, left_side: &[bool]) -> Vec<bool> {
        let mut selected: Vec<_> = self.weight.iter().map(|&weight| weight < 0).collect();
        if self.edges.is_empty() {
            return selected;
        }
        let source = selected.len();
        let sink = source + 1;
        let size = sink + 1;
        let mut capacity = vec![vec![0i64; size]; size];
        let infinite = 1 + self
            .weight
            .iter()
            .copied()
            .filter(|&value| value > 0)
            .sum::<i64>();
        for (vertex, &weight) in self.weight.iter().enumerate() {
            if left_side[vertex] {
                capacity[source][vertex] = weight.max(0);
            } else {
                capacity[vertex][sink] = weight.max(0);
            }
        }
        for &(left, right) in &self.edges {
            capacity[left][right] = infinite;
        }
        // Edmonds–Karp. The final failed BFS identifies the source side.
        let mut residual = capacity.clone();
        loop {
            let mut parent = vec![None; size];
            parent[source] = Some(source);
            let mut queue = VecDeque::from([source]);
            while let Some(vertex) = queue.pop_front() {
                for (other, &remaining) in residual[vertex].iter().enumerate() {
                    if remaining > 0 && parent[other].is_none() {
                        parent[other] = Some(vertex);
                        queue.push_back(other);
                    }
                }
            }
            if parent[sink].is_none() {
                for (vertex, chosen) in selected.iter_mut().enumerate() {
                    *chosen |= left_side[vertex] != parent[vertex].is_some();
                }
                break;
            }
            let mut amount = infinite;
            let mut vertex = sink;
            while vertex != source {
                let previous = parent[vertex].unwrap();
                amount = amount.min(residual[previous][vertex]);
                vertex = previous;
            }
            vertex = sink;
            while vertex != source {
                let previous = parent[vertex].unwrap();
                residual[previous][vertex] -= amount;
                residual[vertex][previous] += amount;
                vertex = previous;
            }
        }
        // Reverse capacities on constraint arcs are a dual packing.
        // Verify its feasibility and equality to the nonnegative cover.
        let mut loads = vec![0; source];
        let mut packed = 0;
        for left in 0..source {
            for right in 0..source {
                if capacity[left][right] == infinite {
                    let flow = residual[right][left];
                    assert!(flow >= 0);
                    loads[left] += flow;
                    loads[right] += flow;
                    packed += flow;
                }
            }
        }
        let mut paid = 0;
        for (vertex, &load) in loads.iter().enumerate() {
            let weight = self.weight[vertex].max(0);
            assert!(load <= weight);
            if selected[vertex] {
                paid += weight;
            }
        }
        assert_eq!(packed, paid);
        selected
    }

    // Unit weights only. A leaf can be matched to its sole neighbor in
    // some maximum matching by exchanging at most one matched edge.
    fn matching(&self, left_side: &[bool]) -> (Vec<bool>, bool) {
        let size = self.weight.len();
        let mut adjacent = vec![Vec::new(); size];
        for &(left, right) in &self.edges {
            assert_eq!((self.weight[left], self.weight[right]), (4, 4));
            adjacent[left].push(right);
            adjacent[right].push(left);
        }
        for neighbors in &mut adjacent {
            neighbors.sort_unstable();
            neighbors.dedup();
        }
        let mut mate = vec![None; size];
        loop {
            let leaf = (0..size).find_map(|vertex| {
                if mate[vertex].is_some() {
                    return None;
                }
                let mut free = adjacent[vertex]
                    .iter()
                    .copied()
                    .filter(|&other| mate[other].is_none());
                let neighbor = free.next()?;
                free.next().is_none().then_some((vertex, neighbor))
            });
            let Some((vertex, neighbor)) = leaf else {
                break;
            };
            mate[vertex] = Some(neighbor);
            mate[neighbor] = Some(vertex);
        }
        let core = self
            .edges
            .iter()
            .any(|&(left, right)| mate[left].is_none() && mate[right].is_none());
        // Augment from unmatched left vertices. On failure, the same
        // alternating forest recovers the minimum cover on the full graph.
        loop {
            let mut reached = vec![false; size];
            let mut via = vec![None; size];
            let mut queue = VecDeque::new();
            for vertex in 0..size {
                if left_side[vertex] && mate[vertex].is_none() {
                    reached[vertex] = true;
                    queue.push_back(vertex);
                }
            }
            let mut end = None;
            'search: while let Some(left) = queue.pop_front() {
                for &right in &adjacent[left] {
                    if reached[right] || mate[left] == Some(right) {
                        continue;
                    }
                    reached[right] = true;
                    via[right] = Some(left);
                    if let Some(next) = mate[right] {
                        reached[next] = true;
                        queue.push_back(next);
                    } else {
                        end = Some(right);
                        break 'search;
                    }
                }
            }
            if end.is_none() {
                let selected: Vec<_> = (0..size)
                    .map(|vertex| left_side[vertex] != reached[vertex])
                    .collect();
                for (vertex, &other) in mate.iter().enumerate() {
                    if let Some(neighbor) = other {
                        assert_eq!(mate[neighbor], Some(vertex));
                        assert!(adjacent[vertex].contains(&neighbor));
                    }
                }
                assert_eq!(
                    selected.iter().filter(|&&chosen| chosen).count() * 2,
                    mate.iter().flatten().count()
                );
                return (selected, core);
            }
            while let Some(right) = end {
                let left = via[right].unwrap();
                end = mate[left].replace(right);
                mate[right] = Some(left);
            }
        }
    }
}

// If each optional class can be demanded by only one parent, the
// alternative subtrees of a selected instruction are disjoint once
// required classes are charged separately. Count repeated operands once.
fn forest(graph: &Graph) -> Option<u64> {
    let required = mandatory(graph)?;
    let mut owner = vec![None; required.len()];
    let mut incoming = vec![0usize; required.len()];
    for (parent, choices) in graph.classes.iter().enumerate() {
        for &child in choices.iter().flat_map(|choice| &choice.children) {
            incoming[child] += 1;
            if !required[child]
                && owner[child]
                    .replace(parent)
                    .is_some_and(|prior| prior != parent)
            {
                return None;
            }
        }
    }
    let mut order: Vec<_> = (0..incoming.len())
        .filter(|&class| incoming[class] == 0)
        .collect();
    let mut cursor = 0;
    while cursor < order.len() {
        for &child in graph.classes[order[cursor]]
            .iter()
            .flat_map(|tile| &tile.children)
        {
            incoming[child] -= 1;
            if incoming[child] == 0 {
                order.push(child);
            }
        }
        cursor += 1;
    }
    if order.len() != required.len() {
        return None;
    }
    let mut costs = vec![0u64; order.len()];
    let mut best = vec![0; order.len()];
    let mut minimum = 0;
    for &class in order.iter().rev() {
        let (bytes, index) = graph.classes[class]
            .iter()
            .enumerate()
            .map(|(index, tile)| {
                let mut cost = u64::from(tile.bytes.unwrap());
                for (position, &child) in tile.children.iter().enumerate() {
                    if !required[child] && !tile.children[..position].contains(&child) {
                        cost += costs[child];
                    }
                }
                (cost, index)
            })
            .min()?;
        best[class] = index;
        costs[class] = bytes;
        if required[class] {
            minimum += bytes;
        }
    }
    let mut plan = vec![None; best.len()];
    let mut pending = graph.roots.clone();
    while let Some(class) = pending.pop() {
        if plan[class].replace(best[class]).is_none() {
            pending.extend_from_slice(&graph.classes[class][best[class]].children);
        }
    }
    assert_eq!(verify(graph, &plan), Ok(minimum));
    Some(minimum)
}

// The replay validates all reachable alternatives before classification.
// Limit the dense test flow network and report exclusions explicitly.
pub(in super::super) fn certificate(graph: &Graph) -> Option<(Kind, u64)> {
    let Some(mut cover) = Cover::reduce(graph) else {
        return forest(graph).map(|bytes| (Kind::Forest, bytes));
    };
    if !cover.edges.is_empty() && graph.classes.len() > 256 {
        return None;
    }
    let side = cover.orient()?;
    // Two residual edges can compete only if they share an endpoint.
    let mut seen = vec![false; side.len()];
    for &(left, right) in &cover.edges {
        if cover.weight[left] > 0 && cover.weight[right] > 0 {
            if seen[left] || seen[right] {
                cover.kind = Kind::Interacting;
            }
            seen[left] = true;
            seen[right] = true;
        }
    }
    let selected = cover.cut(&side);
    Some((cover.kind, cover.verify_plan(graph, &selected)))
}

use super::{Case, production_plan};
use register_environment::baseline_target_register_environment;
use target::{Architecture, NativeTarget};

// A second oracle specific to this generated family. Try all three
// encodings per sum, including the register form when both operands are
// available. Only single-choice classes can feed the outputs.
fn enumerate(graph: &Graph) -> (u64, usize) {
    let mut minimum = u64::MAX;
    let mut seen = vec![usize::MAX; graph.classes.len()];
    let combinations = graph
        .roots
        .iter()
        .map(|&root| graph.classes[root].len())
        .product();
    for ordinal in 0..combinations {
        let mut rest = ordinal;
        let mut bytes = 0;
        for &root in &graph.roots {
            let choices = &graph.classes[root];
            let tile = &choices[rest % choices.len()];
            rest /= choices.len();
            bytes += u64::from(tile.bytes.unwrap());
            for &child in &tile.children {
                if seen[child] != ordinal {
                    seen[child] = ordinal;
                    let [producer] = graph.classes[child].as_slice() else {
                        panic!("nested choice")
                    };
                    assert!(
                        producer
                            .children
                            .iter()
                            .all(|&input| graph.classes[input][0].bytes == Some(0))
                    );
                    bytes += u64::from(producer.bytes.unwrap());
                }
            }
        }
        minimum = minimum.min(bytes);
    }
    (minimum, combinations)
}

#[test]
fn dense_cover_preserves_the_heuristic_beyond_the_retry_bound() {
    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let (graph, roots, _) = Case {
        sums: u16::MAX,
        forced: 0,
        literals: [5, 11, 17, 23],
    }
    .build(&rows);
    let mut route = Err("unreported");
    let candidate = super::recorded_plan(&graph, &roots, &rows, Some(&mut route));
    assert_eq!(route, Err("width"));
    assert_eq!(candidate, production_plan(&graph, &roots, &rows));
    assert_eq!(candidate, super::recorded_plan(&graph, &roots, &rows, None));
}

#[test]
fn expanded_corpus() {
    for (target, literals) in [
        (NativeTarget::linux_arm64(), [5, 11, 17]),
        (NativeTarget::linux_x64(), [5, 11, 17]),
        (NativeTarget::linux_x64(), [5, 511, 515]),
    ] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let mut stages = [0usize; 3];
        let mut counts = [0usize; 4];
        let mut totals = [0u64; 4];
        let mut shared_misses = 0;
        let mut enumerated = 0;
        let mut worst = 0;
        let mut certified = [0usize; 4];
        let mut fallbacks = 0;
        let mut fallback_excess = 0;
        for sums in 1..512u16 {
            if (0..3)
                .any(|index| sums & (7 << (3 * index)) == 0 || sums & (0b001001001 << index) == 0)
            {
                continue;
            }
            for forced in 0..64 {
                let case = Case {
                    sums,
                    forced,
                    literals,
                };
                let (graph, roots, problem) = case.build(&rows);
                let plan = super::recorded_plan(&graph, &roots, &rows, None);
                let demand = &problem.graph;
                let omega = verify(demand, &plan).unwrap();
                let forward = verify(demand, &problem.noltis(false).0).unwrap();
                let reverse = verify(demand, &problem.noltis(true).0).unwrap();
                let (minimum, combinations) = enumerate(demand);
                enumerated += combinations;
                let mut route = Err("unreported");
                let candidate = super::recorded_plan(&graph, &roots, &rows, Some(&mut route));
                assert_eq!(
                    candidate,
                    production_plan(&graph, &roots, &rows),
                    "{case:?}"
                );
                let candidate_bytes = verify(demand, &candidate).unwrap();
                match route {
                    Ok(None) => panic!("missing choice in {case:?}"),
                    Ok(Some(width)) => {
                        certified[width as usize] += 1;
                        assert_eq!(candidate_bytes, minimum, "{case:?}");
                    }
                    Err(reason) => {
                        assert_eq!(reason, "width", "{case:?}");
                        assert_eq!(candidate, plan);
                        fallbacks += 1;
                        fallback_excess += candidate_bytes - minimum;
                        if std::env::var_os("OMEGA_COVER_MISSES").is_some() {
                            println!(
                                "FALLBACK {:?} {case:?} {reason} {minimum} {candidate_bytes}",
                                rows.arch
                            );
                        }
                    }
                }
                let mut cover = Cover::reduce(demand).unwrap();
                let left = cover.orient().unwrap();
                let cut = cover.cut(&left);
                assert_eq!(
                    cover.verify_plan(demand, &cut),
                    minimum,
                    "{target:?} {case:?}"
                );
                if rows.arch == Architecture::Aarch64 {
                    let (chosen, core) = cover.matching(&left);
                    assert_eq!(cover.verify_plan(demand, &chosen), minimum, "{case:?}");
                    stages[usize::from(!cover.edges.is_empty()) + usize::from(core)] += 1;
                }
                for (total, cost) in totals.iter_mut().zip([minimum, omega, forward, reverse]) {
                    assert!(cost >= minimum);
                    *total += cost;
                }
                counts[2 * usize::from(omega > minimum) + usize::from(forward > minimum)] += 1;
                shared_misses += usize::from(omega.min(forward).min(reverse) > minimum);
                worst = worst.max(omega - minimum);
                if omega > minimum && std::env::var_os("OMEGA_COVER_MISSES").is_some() {
                    println!(
                        "COVER {:?} {literals:?} {sums} {forced} {minimum} {omega} {forward} {reverse}",
                        rows.arch
                    );
                }
            }
        }
        println!(
            "HEURISTIC summary {:?} {literals:?} stages={stages:?} paired={counts:?} totals={totals:?} all_miss={shared_misses} worst={worst}",
            rows.arch
        );
        assert_eq!(counts.iter().sum::<usize>(), 16_960);
        println!(
            "PRODUCTION {:?} {literals:?} assignments={enumerated} certified={certified:?} fallback={fallbacks} excess={fallback_excess}",
            rows.arch
        );
        assert_eq!(certified.iter().sum::<usize>(), 16_960);
        assert_eq!(certified[3], 10);
        assert_eq!(enumerated, 15_360_192);
        let (expected, miss_limit, excess_limit) = if rows.arch == Architecture::Aarch64 {
            assert_eq!(stages, [5505, 11019, 436]);
            (838_368, 4690, 22_368)
        } else if literals[1] == 11 {
            (1_052_494, 1044, 1800)
        } else {
            (1_080_491, 675, 1352)
        };
        assert_eq!(totals[0], expected);
        assert!(counts[2] + counts[3] <= miss_limit && totals[1] - totals[0] <= excess_limit);
    }
}

#[test]
fn connected_core_needs_a_mixed_cover() {
    // K(2,3) and K(3,2) linked at the two smaller sides.
    let edges = (0..5)
        .flat_map(|left| {
            (5..10)
                .filter(move |&right| (left < 2) == (right < 8) || (left, right) == (0, 8))
                .map(move |right| (left, right))
        })
        .collect();
    let mut cover = Cover {
        offset: 0,
        weight: vec![4; 10],
        edges,
        kind: Kind::Bipartite,
        required: vec![false; 10],
    };
    let side = cover.orient().unwrap();
    let (chosen, core) = cover.matching(&side);
    assert!(core);
    for selection in [chosen, cover.cut(&side)] {
        assert_eq!(selection.iter().filter(|&&picked| picked).count(), 4);
        assert!(
            cover
                .edges
                .iter()
                .all(|&(left, right)| selection[left] || selection[right])
        );
    }
    cover.edges.push((0, 1));
    assert!(cover.orient().is_none());
}
