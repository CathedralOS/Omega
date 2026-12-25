// Builds a flat union-find and CSR member table over tied operand pairs and
// block-edge transfers so registers forced to share a physical home are
// queried as a single equivalence component.

use selected_instructions::{FunctionLiveRanges, VirtualRegisterId};

pub(crate) struct SameHomeComponents {
    registers: Vec<VirtualRegisterId>, // Sorted unique registers participating in at least one tie or edge transfer.
    root_by_id: Vec<u32>, // Indexed by VirtualRegisterId; stores root index into `registers`, or `u32::MAX` for uninvolved singletons.
    member_offsets: Vec<u32>, // CSR prefix sums indexed by root position in `registers` (`len == registers.len() + 1`).
    member_targets: Vec<VirtualRegisterId>, // Flat member lists partitioned by `member_offsets`.
}

impl SameHomeComponents {
    pub(crate) fn from_ranges(ranges: &FunctionLiveRanges) -> Self {
        let relation_count = ranges.tied_pairs.len() + ranges.edge_transfers.len();
        if relation_count == 0 {
            return Self {
                registers: Vec::new(),
                root_by_id: Vec::new(),
                member_offsets: Vec::new(),
                member_targets: Vec::new(),
            };
        }
        let relations = || {
            ranges
                .tied_pairs
                .iter()
                .map(|tie| (tie.use_virtual_register, tie.def_virtual_register))
                .chain(
                    ranges
                        .edge_transfers
                        .iter()
                        .map(|edge| (edge.argument, edge.parameter)),
                )
        };
        let mut registers = Vec::with_capacity(relation_count * 2);
        for (left, right) in relations() {
            registers.push(left);
            registers.push(right);
        }
        if !registers.is_sorted() {
            registers.sort_unstable();
        }
        registers.dedup();
        let register_count = registers.len();
        let max_id = registers.last().map_or(0, |reg| reg.0 as usize + 1);
        let mut root_by_id = vec![u32::MAX; max_id];
        for (position, &reg) in registers.iter().enumerate() {
            root_by_id[reg.0 as usize] = position as u32;
        }
        let mut roots: Vec<u32> = (0..register_count as u32).collect();
        for (left, right) in relations() {
            let left = root_by_id[left.0 as usize];
            let right = root_by_id[right.0 as usize];
            let left = find_root(&mut roots, left);
            let right = find_root(&mut roots, right);
            roots[right as usize] = left;
        }
        let mut member_offsets = vec![0u32; register_count + 1];
        for position in 0..register_count {
            let root_index = find_root(&mut roots, position as u32);
            roots[position] = root_index;
            root_by_id[registers[position].0 as usize] = root_index;
            member_offsets[root_index as usize + 1] += 1;
        }
        for member_index in 0..register_count {
            member_offsets[member_index + 1] += member_offsets[member_index];
        }
        let mut member_targets = vec![VirtualRegisterId(0); register_count];
        for (position, &reg) in registers.iter().enumerate() {
            let root_index = roots[position] as usize;
            let write_pos = member_offsets[root_index] as usize;
            member_targets[write_pos] = reg;
            member_offsets[root_index] += 1;
        }
        // The scatter loop advanced each root's offset to the end of its
        // bucket; shift right by one so `member_offsets[r]..member_offsets[r+1]`
        // again spans root `r`'s members.
        member_offsets.copy_within(0..register_count, 1);
        member_offsets[0] = 0;
        Self {
            registers,
            root_by_id,
            member_offsets,
            member_targets,
        }
    }

    #[inline]
    fn row(&self, register: VirtualRegisterId) -> Option<usize> {
        self.root_by_id
            .get(register.0 as usize)
            .filter(|&&row_index| row_index != u32::MAX)
            .map(|&row_index| row_index as usize)
    }

    #[inline]
    pub(crate) fn leader(&self, register: VirtualRegisterId) -> VirtualRegisterId {
        self.row(register)
            .map_or(register, |row_index| self.registers[row_index])
    }

    #[inline]
    pub(crate) fn has_multiple_members(&self, register: VirtualRegisterId) -> bool {
        let Some(row_index) = self.row(register) else {
            return false;
        };
        self.member_offsets[row_index + 1] - self.member_offsets[row_index] > 1
    }

    #[inline]
    pub(crate) fn members_slice(&self, register: VirtualRegisterId) -> ComponentMembers<'_> {
        let Some(row_index) = self.row(register) else {
            return ComponentMembers::Single([register]);
        };
        let start = self.member_offsets[row_index] as usize;
        let end = self.member_offsets[row_index + 1] as usize;
        ComponentMembers::Slice(&self.member_targets[start..end])
    }

    pub(crate) fn members(&self, register: VirtualRegisterId) -> Vec<VirtualRegisterId> {
        self.members_slice(register).to_vec()
    }

    #[inline]
    pub(crate) fn visit_members(
        &self,
        register: VirtualRegisterId,
        mut visit: impl FnMut(VirtualRegisterId),
    ) {
        for &member in &*self.members_slice(register) {
            visit(member);
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum ComponentMembers<'a> {
    Single([VirtualRegisterId; 1]),
    Slice(&'a [VirtualRegisterId]),
}

impl std::ops::Deref for ComponentMembers<'_> {
    type Target = [VirtualRegisterId];

    #[inline]
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Single(single) => single,
            Self::Slice(slice) => slice,
        }
    }
}

fn find_root(parents: &mut [u32], mut position: u32) -> u32 {
    while parents[position as usize] != position {
        let parent = parents[position as usize];
        parents[position as usize] = parents[parent as usize];
        position = parents[position as usize];
    }
    position
}
