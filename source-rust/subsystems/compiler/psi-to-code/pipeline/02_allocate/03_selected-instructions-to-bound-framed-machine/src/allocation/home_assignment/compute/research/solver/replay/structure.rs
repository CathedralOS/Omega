// Independent bitset-matrix chordality classifier and certificate checker for
// replaying ordered equality merges, producing either a perfect elimination
// ordering or a shortest induced hole witness.

use std::collections::VecDeque;

const INLINE_VERTEX_ID_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

pub(super) struct VertexIdLookup {
    ids: Vec<usize>, // Insertion-ordered external vertex IDs; scanned linearly up to `INLINE_VERTEX_ID_LIMIT`.
    buckets: Vec<u32>, // Power-of-two open-addressed table mapping hashed ID -> index in `ids` (`EMPTY_SLOT` = empty).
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

const UNVISITED: u32 = u32::MAX;

pub(super) struct Graph {
    pub ids: Vec<usize>,
    id_lookup: VertexIdLookup,
    row_words: usize, // Number of `u64` words per adjacency row (`ids.len().div_ceil(64)`).
    link_words: Vec<u64>, // Symmetric flat bitset adjacency matrix of size `ids.len() * row_words`.
    pub edges: usize,
}

pub(super) enum Certificate {
    Order(Vec<usize>),
    Hole(Vec<usize>),
}

impl Graph {
    pub fn new(ids: Vec<usize>, edges: &[(usize, usize)]) -> Self {
        let count = ids.len();
        assert!(
            u32::try_from(count).is_ok_and(|vertex_count| vertex_count != UNVISITED),
            "replay graph vertex count exceeded u32 limit"
        );
        let id_lookup = VertexIdLookup::from_ids(&ids);
        let row_words = count.div_ceil(64);
        let mut link_words = vec![0u64; count * row_words];
        let mut edge_count = 0;
        for &(left, right) in edges {
            assert_ne!(
                left, right,
                "mandatory equality conflicts with interference"
            );
            let left_word = left * row_words + (right >> 6);
            let right_bit = 1u64 << (right & 63);
            if (link_words[left_word] & right_bit) == 0 {
                link_words[left_word] |= right_bit;
                link_words[right * row_words + (left >> 6)] |= 1u64 << (left & 63);
                edge_count += 1;
            }
        }
        Self {
            ids,
            id_lookup,
            row_words,
            link_words,
            edges: edge_count,
        }
    }

    pub fn index_of(&self, id: usize) -> usize {
        self.id_lookup.get(id).unwrap()
    }

    #[inline]
    fn row(&self, vertex: usize) -> &[u64] {
        let start = vertex * self.row_words;
        &self.link_words[start..start + self.row_words]
    }

    #[inline]
    fn is_linked(&self, left: usize, right: usize) -> bool {
        (self.link_words[left * self.row_words + (right >> 6)] & (1u64 << (right & 63))) != 0
    }

    fn collect_neighbors(&self, vertex: usize, live: &[u64], out: &mut Vec<u32>) {
        out.clear();
        let row = self.row(vertex);
        for (word_index, (&row_word, &live_word)) in row.iter().zip(live).enumerate() {
            let mut bits = row_word & live_word;
            let base = word_index << 6;
            while bits != 0 {
                let bit = bits.trailing_zeros() as usize;
                bits &= bits - 1;
                out.push((base + bit) as u32);
            }
        }
    }

    // Every induced cycle through a pivot has two nonadjacent neighbors there.
    // Removing all other neighbors leaves the rest of that cycle as a path.
    // A shortest path in the remaining graph is induced.
    fn shortest_hole(&self, live: &[u64]) -> Vec<usize> {
        let count = self.ids.len();
        let mut best = Vec::new();
        let mut neighbors = Vec::new();
        let mut previous = vec![UNVISITED; count];
        let mut queue = VecDeque::new();
        for (pivot_word_index, &live_word) in live.iter().enumerate() {
            let mut pivot_bits = live_word;
            let pivot_base = pivot_word_index << 6;
            while pivot_bits != 0 {
                let pivot_bit = pivot_bits.trailing_zeros() as usize;
                pivot_bits &= pivot_bits - 1;
                let pivot = pivot_base + pivot_bit;
                let pivot_row = self.row(pivot);
                self.collect_neighbors(pivot, live, &mut neighbors);
                for (offset, &start_u32) in neighbors.iter().enumerate() {
                    let start = start_u32 as usize;
                    previous.fill(UNVISITED);
                    previous[start] = start_u32;
                    queue.clear();
                    queue.push_back(start_u32);
                    while let Some(vertex_u32) = queue.pop_front() {
                        let vertex_row = self.row(vertex_u32 as usize);
                        for (word_index, (&adj_word, &live_word)) in
                            vertex_row.iter().zip(live).enumerate()
                        {
                            let mut bits = adj_word & live_word;
                            if word_index == pivot_word_index {
                                bits &= !(1u64 << pivot_bit);
                            }
                            let base = word_index << 6;
                            let pivot_adj_word = pivot_row[word_index];
                            while bits != 0 {
                                let bit = bits.trailing_zeros() as usize;
                                let bit_mask = 1u64 << bit;
                                bits &= bits - 1;
                                let next = base + bit;
                                if previous[next] != UNVISITED {
                                    continue;
                                }
                                previous[next] = vertex_u32;
                                if (pivot_adj_word & bit_mask) == 0 {
                                    queue.push_back(next as u32);
                                }
                            }
                        }
                    }
                    for &end_u32 in &neighbors[..offset] {
                        let end = end_u32 as usize;
                        if self.is_linked(start, end) || previous[end] == UNVISITED {
                            continue;
                        }
                        let mut cycle = vec![pivot, end];
                        let mut vertex = end;
                        while vertex != start {
                            vertex = previous[vertex] as usize;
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
        assert!(!self.is_linked(left, right));
        let left_word = left >> 6;
        let left_bit = 1u64 << (left & 63);
        let right_word = right >> 6;
        let right_bit = 1u64 << (right & 63);
        let left_row = self.row(left);
        let right_row = self.row(right);
        let mut seen = vec![0u64; self.row_words];
        let mut pending = Vec::new();
        for word_index in 0..self.row_words {
            let mut start_bits = left_row[word_index] & !right_row[word_index];
            let base = word_index << 6;
            while start_bits != 0 {
                let start_bit = start_bits.trailing_zeros() as usize;
                start_bits &= start_bits - 1;
                let start = base + start_bit;
                let start_row = self.row(start);
                seen.fill(0);
                pending.clear();
                pending.push(start as u32);
                while let Some(vertex_u32) = pending.pop() {
                    let vertex_row = self.row(vertex_u32 as usize);
                    for word_index in 0..self.row_words {
                        let mut bits =
                            vertex_row[word_index] & !left_row[word_index] & !seen[word_index];
                        if word_index == left_word {
                            bits &= !left_bit;
                        }
                        if word_index == right_word {
                            bits &= !right_bit;
                        }
                        let w_base = word_index << 6;
                        let r_word = right_row[word_index];
                        let s_word = start_row[word_index];
                        while bits != 0 {
                            let bit = bits.trailing_zeros() as usize;
                            let bit_mask = 1u64 << bit;
                            bits &= bits - 1;
                            seen[word_index] |= bit_mask;
                            if (r_word & bit_mask) == 0 {
                                pending.push((w_base + bit) as u32);
                            } else if (s_word & bit_mask) == 0 {
                                return true;
                            }
                        }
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
        if !self.is_linked(self.index_of(first), self.index_of(path[1])) {
            path[1..].reverse();
        }
        path.push(second);
        for (offset, &left) in path.iter().enumerate() {
            let left_index = self.index_of(left);
            for (other, &right) in path[..offset].iter().enumerate() {
                assert_ne!(left, right);
                assert_eq!(
                    self.is_linked(left_index, self.index_of(right)),
                    offset == other + 1
                );
            }
        }
        path
    }

    pub fn classify(&self) -> Certificate {
        let count = self.ids.len();
        let mut live = vec![u64::MAX; self.row_words];
        let remainder = count & 63;
        if remainder != 0 {
            live[self.row_words - 1] = (1u64 << remainder) - 1;
        }
        let mut live_neighbors = vec![0u64; self.row_words];
        let mut order = Vec::with_capacity(count);
        while order.len() < count {
            let mut found = None;
            'search: for (word_index, &live_word) in live.iter().enumerate() {
                let mut bits = live_word;
                let base = word_index << 6;
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let vertex = base + bit;
                    let row = self.row(vertex);
                    for word_index in 0..self.row_words {
                        live_neighbors[word_index] = row[word_index] & live[word_index];
                    }
                    let mut is_simplicial = true;
                    'clique: for (nbr_word_index, &nbr_word) in live_neighbors.iter().enumerate() {
                        let mut nbr_bits = nbr_word;
                        let nbr_base = nbr_word_index << 6;
                        while nbr_bits != 0 {
                            let nbr_bit = nbr_bits.trailing_zeros() as usize;
                            nbr_bits &= nbr_bits - 1;
                            let neighbor = nbr_base + nbr_bit;
                            let neighbor_row = self.row(neighbor);
                            for (word_index, &req_word) in live_neighbors.iter().enumerate() {
                                let self_bit = if word_index == nbr_word_index {
                                    1u64 << nbr_bit
                                } else {
                                    0
                                };
                                if ((neighbor_row[word_index] | self_bit) & req_word) != req_word {
                                    is_simplicial = false;
                                    break 'clique;
                                }
                            }
                        }
                    }
                    if is_simplicial {
                        found = Some(vertex);
                        break 'search;
                    }
                }
            }
            let Some(vertex) = found else {
                return Certificate::Hole(self.shortest_hole(&live));
            };
            order.push(vertex);
            live[vertex >> 6] &= !(1u64 << (vertex & 63));
        }
        Certificate::Order(order)
    }

    pub fn check(&self, certificate: &Certificate) -> bool {
        let proof = match certificate {
            Certificate::Order(order) => order,
            Certificate::Hole(cycle) => cycle,
        };
        let mut rank = vec![UNVISITED; self.ids.len()];
        for (index, &vertex) in proof.iter().enumerate() {
            if vertex >= rank.len() || rank[vertex] != UNVISITED {
                return false;
            }
            rank[vertex] = index as u32;
        }
        match certificate {
            Certificate::Hole(cycle) => {
                cycle.len() >= 4
                    && cycle.iter().enumerate().all(|(offset, &left)| {
                        cycle[..offset].iter().enumerate().all(|(other, &right)| {
                            let distance = offset - other;
                            self.is_linked(left, right)
                                == (distance == 1 || distance + 1 == cycle.len())
                        })
                    })
            }
            Certificate::Order(order) => {
                order.len() == self.ids.len()
                    && order.iter().all(|&vertex| {
                        let mut later = order[rank[vertex] as usize + 1..]
                            .iter()
                            .copied()
                            .filter(|&other| self.is_linked(vertex, other));
                        let Some(parent) = later.next() else {
                            return true;
                        };
                        later.all(|other| self.is_linked(parent, other))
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
fn multi_word_bitset_chordal_and_hole_80_vertices() {
    let mut path_edges: Vec<(usize, usize)> = (0..79).map(|vertex| (vertex, vertex + 1)).collect();
    let path = Graph::new((0..80).collect(), &path_edges);
    let order = path.classify();
    assert!(matches!(order, Certificate::Order(_)) && path.check(&order));
    // Identifying endpoints of a 6-edge path crossing the 64-vertex word boundary creates a hole.
    assert!(path.loses_chordality(60, 66));
    // Identifying vertices at distance 2 creates a triangle (still chordal).
    assert!(!path.loses_chordality(62, 64));
    // Closing a chordless 5-cycle across the 64-vertex word boundary (62-63-64-65-66-62).
    path_edges.push((62, 66));
    let non_chordal = Graph::new((0..80).collect(), &path_edges);
    let hole = non_chordal.classify();
    match &hole {
        Certificate::Hole(cycle) => assert_eq!(cycle.len(), 5),
        Certificate::Order(_) => panic!("expected 5-cycle hole across word boundary"),
    }
    assert!(non_chordal.check(&hole));
    assert!(!path.check(&hole));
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
