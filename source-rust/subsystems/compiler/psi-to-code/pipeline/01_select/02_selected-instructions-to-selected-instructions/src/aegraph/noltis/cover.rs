// Offline minimum-cut, bipartite-matching, and forest optimality certificates
// for additive pre-placement demand graphs in `noltis` tests.
use super::super::EmitRows;
use super::super::byte_oracle::{Graph, verify};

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
    offset: i64,      // Constant byte baseline paid regardless of optional-vertex choices.
    weight: Vec<i64>, // Incremental byte delta for selecting each optional vertex (may be negative).
    edges: Vec<(usize, usize)>, // Coverage constraints: at least one endpoint must be selected.
    kind: Kind,       // Structural complexity class discovered during reduction.
    required: Vec<bool>, // Classes mandatory for every legal plan (roots and universal children).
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
}

const NONE_U32: u32 = u32::MAX;

struct UndirectedCsr {
    offsets: Vec<u32>,   // Row start offsets per vertex, length `vertex_count + 1`.
    neighbors: Vec<u32>, // Flat adjacency list sliced by `offsets[v]..offsets[v + 1]`.
}

impl UndirectedCsr {
    fn from_edges(vertex_count: usize, edges: &[(usize, usize)], dedup: bool) -> Self {
        let mut counts = vec![0u32; vertex_count];
        for &(left, right) in edges {
            counts[left] += 1;
            counts[right] += 1;
        }
        let mut offsets = Vec::with_capacity(vertex_count + 1);
        let mut total = 0u32;
        for &deg in &counts {
            offsets.push(total);
            total += deg;
        }
        offsets.push(total);
        let mut cursor = offsets[..vertex_count].to_vec();
        let mut neighbors = vec![0u32; total as usize];
        for &(left, right) in edges {
            neighbors[cursor[left] as usize] = right as u32;
            cursor[left] += 1;
            neighbors[cursor[right] as usize] = left as u32;
            cursor[right] += 1;
        }
        if !dedup {
            return Self { offsets, neighbors };
        }
        let mut write = 0usize;
        let mut new_offsets = Vec::with_capacity(vertex_count + 1);
        for vertex in 0..vertex_count {
            let start = offsets[vertex] as usize;
            let end = offsets[vertex + 1] as usize;
            neighbors[start..end].sort_unstable();
            new_offsets.push(write as u32);
            let mut prev = NONE_U32;
            for neighbor_index in start..end {
                let neighbor = neighbors[neighbor_index];
                if neighbor != prev {
                    neighbors[write] = neighbor;
                    write += 1;
                    prev = neighbor;
                }
            }
        }
        new_offsets.push(write as u32);
        neighbors.truncate(write);
        Self {
            offsets: new_offsets,
            neighbors,
        }
    }

    fn row(&self, vertex: usize) -> &[u32] {
        let start = self.offsets[vertex] as usize;
        let end = self.offsets[vertex + 1] as usize;
        &self.neighbors[start..end]
    }
}

impl Cover {
    fn orient(&mut self) -> Option<Vec<bool>> {
        let vertex_count = self.weight.len();
        let mut side = vec![None; vertex_count];
        let adj = UndirectedCsr::from_edges(vertex_count, &self.edges, false);
        let mut pending: Vec<u32> = Vec::new();
        for root in 0..vertex_count {
            if side[root].is_some() || adj.row(root).is_empty() {
                continue;
            }
            side[root] = Some(true);
            pending.push(root as u32);
            while let Some(vertex_u32) = pending.pop() {
                let vertex = vertex_u32 as usize;
                let vertex_side = side[vertex];
                for &other_u32 in adj.row(vertex) {
                    let other = other_u32 as usize;
                    if side[other] == vertex_side {
                        return None;
                    }
                    if side[other].is_none() {
                        side[other] = Some(!vertex_side.unwrap());
                        pending.push(other_u32);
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
        let mut capacity = vec![0i64; size * size];
        let infinite = 1 + self
            .weight
            .iter()
            .copied()
            .filter(|&value| value > 0)
            .sum::<i64>();
        for (vertex, &weight) in self.weight.iter().enumerate() {
            if left_side[vertex] {
                capacity[source * size + vertex] = weight.max(0);
            } else {
                capacity[vertex * size + sink] = weight.max(0);
            }
        }
        for &(left, right) in &self.edges {
            capacity[left * size + right] = infinite;
        }
        // Edmonds–Karp over flat residual matrix with reusable BFS scratch.
        let mut residual = capacity.clone();
        let mut parent = vec![NONE_U32; size];
        let mut queue: Vec<u32> = Vec::with_capacity(size);
        loop {
            parent.fill(NONE_U32);
            parent[source] = source as u32;
            queue.clear();
            queue.push(source as u32);
            let mut head = 0usize;
            while head < queue.len() {
                let vertex = queue[head] as usize;
                head += 1;
                let row = &residual[vertex * size..(vertex + 1) * size];
                for (other, &remaining) in row.iter().enumerate() {
                    if remaining > 0 && parent[other] == NONE_U32 {
                        parent[other] = vertex as u32;
                        queue.push(other as u32);
                    }
                }
            }
            if parent[sink] == NONE_U32 {
                for (vertex, chosen) in selected.iter_mut().enumerate() {
                    *chosen |= left_side[vertex] != (parent[vertex] != NONE_U32);
                }
                break;
            }
            let mut amount = infinite;
            let mut vertex = sink;
            while vertex != source {
                let previous = parent[vertex] as usize;
                amount = amount.min(residual[previous * size + vertex]);
                vertex = previous;
            }
            vertex = sink;
            while vertex != source {
                let previous = parent[vertex] as usize;
                residual[previous * size + vertex] -= amount;
                residual[vertex * size + previous] += amount;
                vertex = previous;
            }
        }
        // Reverse capacities on constraint arcs are a dual packing.
        // Verify its feasibility and equality to the nonnegative cover.
        let mut loads = vec![0; source];
        let mut packed = 0;
        for left in 0..source {
            let left_row = left * size;
            for right in 0..source {
                if capacity[left_row + right] == infinite {
                    let flow = residual[right * size + left];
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
        for &(left, right) in &self.edges {
            assert_eq!((self.weight[left], self.weight[right]), (4, 4));
        }
        let adj = UndirectedCsr::from_edges(size, &self.edges, true);
        let mut mate = vec![NONE_U32; size];
        loop {
            let leaf = (0..size).find_map(|vertex| {
                if mate[vertex] != NONE_U32 {
                    return None;
                }
                let mut free = adj
                    .row(vertex)
                    .iter()
                    .copied()
                    .filter(|&other| mate[other as usize] == NONE_U32);
                let neighbor = free.next()?;
                free.next().is_none().then_some((vertex, neighbor as usize))
            });
            let Some((vertex, neighbor)) = leaf else {
                break;
            };
            mate[vertex] = neighbor as u32;
            mate[neighbor] = vertex as u32;
        }
        let core = self
            .edges
            .iter()
            .any(|&(left, right)| mate[left] == NONE_U32 && mate[right] == NONE_U32);
        // Augment from unmatched left vertices. On failure, the same
        // alternating forest recovers the minimum cover on the full graph.
        let mut reached = vec![false; size];
        let mut via = vec![NONE_U32; size];
        let mut queue: Vec<u32> = Vec::with_capacity(size);
        loop {
            reached.fill(false);
            via.fill(NONE_U32);
            queue.clear();
            for vertex in 0..size {
                if left_side[vertex] && mate[vertex] == NONE_U32 {
                    reached[vertex] = true;
                    queue.push(vertex as u32);
                }
            }
            let mut end = NONE_U32;
            let mut head = 0usize;
            'search: while head < queue.len() {
                let left_u32 = queue[head];
                let left = left_u32 as usize;
                head += 1;
                for &right_u32 in adj.row(left) {
                    let right = right_u32 as usize;
                    if reached[right] || mate[left] == right_u32 {
                        continue;
                    }
                    reached[right] = true;
                    via[right] = left_u32;
                    let next = mate[right];
                    if next != NONE_U32 {
                        reached[next as usize] = true;
                        queue.push(next);
                    } else {
                        end = right_u32;
                        break 'search;
                    }
                }
            }
            if end == NONE_U32 {
                let selected: Vec<_> = (0..size)
                    .map(|vertex| left_side[vertex] != reached[vertex])
                    .collect();
                for (vertex, &other_u32) in mate.iter().enumerate() {
                    if other_u32 != NONE_U32 {
                        let neighbor = other_u32 as usize;
                        assert_eq!(mate[neighbor], vertex as u32);
                        assert!(adj.row(vertex).contains(&other_u32));
                    }
                }
                assert_eq!(
                    selected.iter().filter(|&&chosen| chosen).count() * 2,
                    mate.iter().filter(|&&other| other != NONE_U32).count()
                );
                return (selected, core);
            }
            while end != NONE_U32 {
                let right = end as usize;
                let left_u32 = via[right];
                let left = left_u32 as usize;
                let prev = mate[left];
                mate[left] = end;
                mate[right] = left_u32;
                end = prev;
            }
        }
    }
}

// If each optional class can be demanded by only one parent, the
// alternative subtrees of a selected instruction are disjoint once
// required classes are charged separately. Count repeated operands once.
fn forest(graph: &Graph) -> Option<u64> {
    let required = mandatory(graph)?;
    let class_count = required.len();
    let mut owner = vec![NONE_U32; class_count];
    let mut incoming = vec![0u32; class_count];
    for (parent, choices) in graph.classes.iter().enumerate() {
        let parent_u32 = parent as u32;
        for &child in choices.iter().flat_map(|choice| &choice.children) {
            incoming[child] += 1;
            if !required[child] {
                let prior = owner[child];
                owner[child] = parent_u32;
                if prior != NONE_U32 && prior != parent_u32 {
                    return None;
                }
            }
        }
    }
    let mut order: Vec<u32> = (0..class_count)
        .filter(|&class| incoming[class] == 0)
        .map(|class| class as u32)
        .collect();
    let mut cursor = 0;
    while cursor < order.len() {
        for &child in graph.classes[order[cursor] as usize]
            .iter()
            .flat_map(|tile| &tile.children)
        {
            incoming[child] -= 1;
            if incoming[child] == 0 {
                order.push(child as u32);
            }
        }
        cursor += 1;
    }
    if order.len() != class_count {
        return None;
    }
    let mut costs = vec![0u64; class_count];
    let mut best = vec![0u32; class_count];
    let mut minimum = 0;
    for &class_u32 in order.iter().rev() {
        let class = class_u32 as usize;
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
        best[class] = index as u32;
        costs[class] = bytes;
        if required[class] {
            minimum += bytes;
        }
    }
    let mut plan = vec![None; class_count];
    let mut pending: Vec<u32> = graph.roots.iter().map(|&root| root as u32).collect();
    while let Some(class_u32) = pending.pop() {
        let class = class_u32 as usize;
        let chosen = best[class] as usize;
        if plan[class].replace(chosen).is_none() {
            pending.extend(
                graph.classes[class][chosen]
                    .children
                    .iter()
                    .map(|&child| child as u32),
            );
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
            (1_049_724, 4259, 15_272)
        } else {
            (1_079_022, 1864, 6014)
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

#[test]
fn connected_core_50_vertices_csr_matching_and_cut() {
    // 5 disjoint copies of the K(2,3)+K(3,2) core gadget -> 50 vertices, 65 edges.
    let mut edges = Vec::new();
    for copy in 0..5 {
        let base = copy * 10;
        for left in 0..5 {
            for right in 5..10 {
                if (left < 2) == (right < 8) || (left, right) == (0, 8) {
                    edges.push((base + left, base + right));
                }
            }
        }
    }
    assert_eq!(edges.len(), 65);
    let mut cover = Cover {
        offset: 0,
        weight: vec![4; 50],
        edges,
        kind: Kind::Bipartite,
        required: vec![false; 50],
    };
    let side = cover.orient().unwrap();
    let (chosen, core) = cover.matching(&side);
    assert!(core);
    for selection in [chosen, cover.cut(&side)] {
        assert_eq!(selection.iter().filter(|&&picked| picked).count(), 20);
        assert!(
            cover
                .edges
                .iter()
                .all(|&(left, right)| selection[left] || selection[right])
        );
    }
}
