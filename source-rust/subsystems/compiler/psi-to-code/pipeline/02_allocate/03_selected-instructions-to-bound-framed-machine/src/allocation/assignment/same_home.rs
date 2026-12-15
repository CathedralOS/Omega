use selected_instructions::{FunctionLiveRanges, VirtualRegisterId};

pub(crate) struct SameHomeComponents {
    registers: Vec<VirtualRegisterId>,
    root_by_id: Vec<u32>,
    member_offsets: Vec<u32>,
    member_targets: Vec<VirtualRegisterId>,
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
        registers.sort_unstable();
        registers.dedup();
        let register_count = registers.len();
        let max_id = registers.last().map_or(0, |reg| reg.0 as usize + 1);
        let mut root_by_id = vec![u32::MAX; max_id];
        for (position, &reg) in registers.iter().enumerate() {
            root_by_id[reg.0 as usize] = position as u32;
        }
        let mut roots: Vec<_> = (0..register_count).collect();
        for (left, right) in relations() {
            let left = root_by_id[left.0 as usize] as usize;
            let right = root_by_id[right.0 as usize] as usize;
            let left = find_root(&mut roots, left);
            let right = find_root(&mut roots, right);
            roots[right] = left;
        }
        let mut member_offsets = vec![0u32; register_count + 1];
        for position in 0..register_count {
            let root_index = find_root(&mut roots, position);
            roots[position] = root_index;
            root_by_id[registers[position].0 as usize] = root_index as u32;
            member_offsets[root_index + 1] += 1;
        }
        for member_index in 0..register_count {
            member_offsets[member_index + 1] += member_offsets[member_index];
        }
        let mut member_targets = vec![VirtualRegisterId(0); register_count];
        for (position, &reg) in registers.iter().enumerate() {
            let root_index = roots[position];
            let write_pos = member_offsets[root_index] as usize;
            member_targets[write_pos] = reg;
            member_offsets[root_index] += 1;
        }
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
            .filter(|&&r| r != u32::MAX)
            .map(|&r| r as usize)
    }

    #[inline]
    pub(crate) fn leader(&self, register: VirtualRegisterId) -> VirtualRegisterId {
        self.row(register).map_or(register, |r| self.registers[r])
    }

    #[inline]
    pub(crate) fn has_multiple_members(&self, register: VirtualRegisterId) -> bool {
        let Some(r) = self.row(register) else {
            return false;
        };
        self.member_offsets[r + 1] - self.member_offsets[r] > 1
    }

    pub(crate) fn members(&self, register: VirtualRegisterId) -> Vec<VirtualRegisterId> {
        let Some(r) = self.row(register) else {
            return vec![register];
        };
        let start = self.member_offsets[r] as usize;
        let end = self.member_offsets[r + 1] as usize;
        self.member_targets[start..end].to_vec()
    }

    #[inline]
    pub(crate) fn visit_members(
        &self,
        register: VirtualRegisterId,
        mut f: impl FnMut(VirtualRegisterId),
    ) {
        let Some(r) = self.row(register) else {
            f(register);
            return;
        };
        let start = self.member_offsets[r] as usize;
        let end = self.member_offsets[r + 1] as usize;
        for &member in &self.member_targets[start..end] {
            f(member);
        }
    }
}

fn find_root(parents: &mut [usize], mut position: usize) -> usize {
    while parents[position] != position {
        let parent = parents[position];
        parents[position] = parents[parent];
        position = parents[position];
    }
    position
}
