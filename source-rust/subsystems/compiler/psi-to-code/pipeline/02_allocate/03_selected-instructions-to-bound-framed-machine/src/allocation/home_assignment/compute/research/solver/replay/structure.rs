//! Replay the allocator's ordered equality links. This implementation is independent
//! of maximum cardinality search. Every result carries a directly checkable witness.
use std::collections::VecDeque;

const INLINE_VERTEX_ID_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

pub(super) struct VertexIdLookup {
    ids: Vec<usize>,
    buckets: Vec<u32>,
}

impl VertexIdLookup {
    pub fn from_ids(ids: &[usize]) -> Self {
        let mut lookup = Self {
            ids: ids.to_vec(),
            buckets: Vec::new(),
        };
        if lookup.ids.len() > INLINE_VERTEX_ID_LIMIT {
            lookup.rebuild_buckets((lookup.ids.len() * 2).next_power_of_two());
        }
        lookup
    }

    pub fn new() -> Self {
        Self {
            ids: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn id_hash(id: usize) -> usize {
        id.wrapping_mul(0x9E37_79B9_7F4A_7C15usize) >> 16
    }

    fn rebuild_buckets(&mut self, table_size: usize) {
        self.buckets.clear();
        self.buckets.resize(table_size, EMPTY_SLOT);
        let mask = table_size - 1;
        for (position, &id) in self.ids.iter().enumerate() {
            let entry_slot = u32::try_from(position).expect("vertex id lookup exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "vertex id lookup exceeded u32 limit"
            );
            let mut probe = Self::id_hash(id) & mask;
            while self.buckets[probe] != EMPTY_SLOT {
                probe = (probe + 1) & mask;
            }
            self.buckets[probe] = entry_slot;
        }
    }

    pub fn get(&self, id: usize) -> Option<usize> {
        if self.buckets.is_empty() {
            return self.ids.iter().position(|&entry| entry == id);
        }
        let mask = self.buckets.len() - 1;
        let mut probe = Self::id_hash(id) & mask;
        loop {
            let entry_slot = self.buckets[probe];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let position = entry_slot as usize;
            if self.ids[position] == id {
                return Some(position);
            }
            probe = (probe + 1) & mask;
        }
    }

    pub fn get_or_insert(&mut self, id: usize) -> usize {
        if let Some(position) = self.get(id) {
            return position;
        }
        let position = self.ids.len();
        self.ids.push(id);
        if self.buckets.is_empty() {
            if self.ids.len() > INLINE_VERTEX_ID_LIMIT {
                self.rebuild_buckets((self.ids.len() * 2).next_power_of_two());
            }
        } else if self.ids.len() * 2 >= self.buckets.len() {
            self.rebuild_buckets(self.buckets.len() * 2);
        } else {
            let entry_slot = u32::try_from(position).expect("vertex id lookup exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "vertex id lookup exceeded u32 limit"
            );
            let mask = self.buckets.len() - 1;
            let mut probe = Self::id_hash(id) & mask;
            while self.buckets[probe] != EMPTY_SLOT {
                probe = (probe + 1) & mask;
            }
            self.buckets[probe] = entry_slot;
        }
        position
    }

    pub fn into_ids(self) -> Vec<usize> {
        self.ids
    }
}

pub(super) struct Graph {
    pub ids: Vec<usize>,
    id_lookup: VertexIdLookup,
    links: Vec<Vec<bool>>,
    pub edges: usize,
}

pub(super) enum Certificate {
    Order(Vec<usize>),
    Hole(Vec<usize>),
}

impl Graph {
    pub fn new(ids: Vec<usize>, edges: &[(usize, usize)]) -> Self {
        let id_lookup = VertexIdLookup::from_ids(&ids);
        let mut links = vec![vec![false; ids.len()]; ids.len()];
        let mut count = 0;
        for &(left, right) in edges {
            assert_ne!(
                left, right,
                "mandatory equality conflicts with interference"
            );
            if !links[left][right] {
                links[left][right] = true;
                links[right][left] = true;
                count += 1;
            }
        }
        Self {
            ids,
            id_lookup,
            links,
            edges: count,
        }
    }

    pub fn index_of(&self, id: usize) -> usize {
        self.id_lookup.get(id).unwrap()
    }

    fn collect_neighbors(&self, vertex: usize, live: &[bool], out: &mut Vec<usize>) {
        out.clear();
        for (other, (&is_live, &linked)) in live.iter().zip(&self.links[vertex]).enumerate() {
            if is_live && linked {
                out.push(other);
            }
        }
    }

    // Every induced cycle through a pivot has two nonadjacent neighbors there.
    // Removing all other neighbors leaves the rest of that cycle as a path.
    // A shortest path in the remaining graph is induced.
    fn shortest_hole(&self, live: &[bool]) -> Vec<usize> {
        let mut best = Vec::new();
        let mut neighbors = Vec::new();
        let mut previous = vec![usize::MAX; live.len()];
        let mut queue = VecDeque::new();
        for pivot in 0..live.len() {
            if !live[pivot] {
                continue;
            }
            self.collect_neighbors(pivot, live, &mut neighbors);
            for (offset, &start) in neighbors.iter().enumerate() {
                previous.fill(usize::MAX);
                previous[start] = start;
                queue.clear();
                queue.push_back(start);
                while let Some(vertex) = queue.pop_front() {
                    for (next, (&is_live, &linked)) in
                        live.iter().zip(&self.links[vertex]).enumerate()
                    {
                        if !is_live || !linked || next == pivot || previous[next] != usize::MAX {
                            continue;
                        }
                        previous[next] = vertex;
                        if !self.links[pivot][next] {
                            queue.push_back(next);
                        }
                    }
                }
                for &end in &neighbors[..offset] {
                    if self.links[start][end] || previous[end] == usize::MAX {
                        continue;
                    }
                    let mut cycle = vec![pivot, end];
                    let mut vertex = end;
                    while vertex != start {
                        vertex = previous[vertex];
                        cycle.push(vertex);
                    }
                    if best.is_empty() || cycle.len() < best.len() {
                        best = cycle;
                    }
                    if best.len() == 4 {
                        return best;
                    }
                }
            }
        }
        assert!(
            !best.is_empty(),
            "no induced cycle for nonchordal remainder"
        );
        best
    }

    // Precondition: this graph is chordal. Find an induced path of at least
    // four edges before identifying its endpoints. Its interior between the
    // first and last neighbors avoids both closed neighborhoods. A shortest
    // such interior path is induced if those neighbors are nonadjacent.
    pub fn loses_chordality(&self, first: usize, second: usize) -> bool {
        let left = self.index_of(first);
        let right = self.index_of(second);
        assert!(!self.links[left][right]);
        let mut seen = vec![false; self.ids.len()];
        let mut pending = Vec::new();
        for start in 0..self.ids.len() {
            if !self.links[left][start] || self.links[right][start] {
                continue;
            }
            seen.fill(false);
            pending.clear();
            pending.push(start);
            while let Some(vertex) = pending.pop() {
                for (next, &linked) in self.links[vertex].iter().enumerate() {
                    if !linked
                        || next == left
                        || next == right
                        || self.links[left][next]
                        || std::mem::replace(&mut seen[next], true)
                    {
                        continue;
                    }
                    if !self.links[right][next] {
                        pending.push(next);
                    } else if !self.links[start][next] {
                        return true;
                    }
                }
            }
        }
        false
    }

    // A hole created by identifying two non-neighbors in a chordal graph
    // must use both of them. Otherwise the same hole existed beforehand.
    pub fn lift(&self, cycle: &[usize], first: usize, second: usize) -> Vec<usize> {
        let mut path = cycle.to_vec();
        let pivot = path.iter().position(|&id| id == first).unwrap();
        path.rotate_left(pivot);
        if !self.links[self.index_of(first)][self.index_of(path[1])] {
            path[1..].reverse();
        }
        path.push(second);
        for (offset, &left) in path.iter().enumerate() {
            let left_index = self.index_of(left);
            for (other, &right) in path[..offset].iter().enumerate() {
                assert_ne!(left, right);
                assert_eq!(
                    self.links[left_index][self.index_of(right)],
                    offset == other + 1
                );
            }
        }
        path
    }

    pub fn classify(&self) -> Certificate {
        let count = self.ids.len();
        let mut live = vec![true; count];
        let mut order = Vec::with_capacity(count);
        let mut peers = Vec::new();
        while order.len() < count {
            let mut found = None;
            for vertex in 0..count {
                if !live[vertex] {
                    continue;
                }
                self.collect_neighbors(vertex, &live, &mut peers);
                let is_simplicial = peers.iter().enumerate().all(|(offset, &left)| {
                    peers[..offset].iter().all(|&right| self.links[left][right])
                });
                if is_simplicial {
                    found = Some(vertex);
                    break;
                }
            }
            let Some(vertex) = found else {
                return Certificate::Hole(self.shortest_hole(&live));
            };
            order.push(vertex);
            live[vertex] = false;
        }
        Certificate::Order(order)
    }

    pub fn check(&self, certificate: &Certificate) -> bool {
        let proof = match certificate {
            Certificate::Order(order) => order,
            Certificate::Hole(cycle) => cycle,
        };
        let mut rank = vec![usize::MAX; self.ids.len()];
        for (index, &vertex) in proof.iter().enumerate() {
            if vertex >= rank.len() || rank[vertex] != usize::MAX {
                return false;
            }
            rank[vertex] = index;
        }
        match certificate {
            Certificate::Hole(cycle) => {
                cycle.len() >= 4
                    && cycle.iter().enumerate().all(|(offset, &left)| {
                        cycle[..offset].iter().enumerate().all(|(other, &right)| {
                            let distance = offset - other;
                            self.links[left][right]
                                == (distance == 1 || distance + 1 == cycle.len())
                        })
                    })
            }
            Certificate::Order(order) => {
                order.len() == self.ids.len()
                    && order.iter().all(|&vertex| {
                        let mut later = order[rank[vertex] + 1..]
                            .iter()
                            .copied()
                            .filter(|&other| self.links[vertex][other]);
                        let Some(parent) = later.next() else {
                            return true;
                        };
                        later.all(|other| self.links[parent][other])
                    })
            }
        }
    }
}

#[test]
fn path_identification_and_forged_chords() {
    let path = Graph::new((0..5).collect(), &[(0, 1), (1, 2), (2, 3), (3, 4)]);
    assert!(matches!(path.classify(), Certificate::Order(_)));
    let square = Graph::new((0..4).collect(), &[(0, 1), (1, 2), (2, 3), (3, 0)]);
    let hole = square.classify();
    assert!(matches!(hole, Certificate::Hole(_)) && square.check(&hole));
    assert!(!square.check(&Certificate::Order(vec![0, 1, 2, 3])));
    assert!(!square.check(&Certificate::Hole(vec![0, 1, 0, 3])));
    let diamond = Graph::new((0..4).collect(), &[(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)]);
    assert!(!diamond.check(&hole));
    assert!(diamond.check(&diamond.classify()));
}

#[test]
fn predict_every_nonedge_of_small_chordal_graphs() {
    // By relabeling we can fix the merged endpoints to 0 and 1.
    let pairs: Vec<_> = (2..6)
        .flat_map(|right| (0..right).map(move |left| (left, right)))
        .collect();
    for mask in 0..1usize << pairs.len() {
        let edges: Vec<_> = pairs
            .iter()
            .enumerate()
            .filter_map(|(bit, &pair)| (mask & (1 << bit) != 0).then_some(pair))
            .collect();
        let before = Graph::new((0..6).collect(), &edges);
        if matches!(before.classify(), Certificate::Order(_)) {
            let remap = |vertex: usize| vertex.saturating_sub(1);
            let projected: Vec<_> = edges
                .iter()
                .map(|&(left, right)| (remap(left), remap(right)))
                .collect();
            let after = Graph::new((0..5).collect(), &projected);
            let proof = after.classify();
            assert!(after.check(&proof));
            assert_eq!(
                before.loses_chordality(0, 1),
                matches!(proof, Certificate::Hole(_))
            );
        }
    }
}
