use selected_instructions::{FunctionLiveRanges, VirtualRegisterId};

pub(crate) struct SameHomeComponents {
    registers: Vec<VirtualRegisterId>,
    root_by_id: Vec<u32>,
    member_offsets: Vec<u32>,
    member_targets: Vec<VirtualRegisterId>,
}

impl SameHomeComponents {
    pub(crate) fn from_ranges(ranges: &FunctionLiveRanges) -> Self {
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
        let mut registers: Vec<_> = relations()
            .flat_map(|(left, right)| [left, right])
            .collect();
        registers.sort_unstable();
        registers.dedup();
        let mut roots: Vec<_> = (0..registers.len()).collect();
        for (left, right) in relations() {
            let left = registers.partition_point(|register| *register < left);
            let right = registers.partition_point(|register| *register < right);
            let left = root(&roots, left);
            let right = root(&roots, right);
            roots[right] = left;
        }
        let max_id = registers.last().map_or(0, |reg| reg.0 as usize + 1);
        let mut root_by_id = vec![u32::MAX; max_id];
        let mut counts = vec![0u32; registers.len()];
        for position in 0..roots.len() {
            let r = root(&roots, position);
            roots[position] = r;
            root_by_id[registers[position].0 as usize] = r as u32;
            counts[r] += 1;
        }
        let mut member_offsets = vec![0u32; registers.len() + 1];
        for i in 0..registers.len() {
            member_offsets[i + 1] = member_offsets[i] + counts[i];
        }
        let mut cursors = member_offsets.clone();
        let mut member_targets = vec![VirtualRegisterId(0); registers.len()];
        for (position, &reg) in registers.iter().enumerate() {
            let r = roots[position];
            let cursor = &mut cursors[r];
            member_targets[*cursor as usize] = reg;
            *cursor += 1;
        }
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

fn root(parents: &[usize], mut position: usize) -> usize {
    while parents[position] != position {
        position = parents[position];
    }
    position
}
