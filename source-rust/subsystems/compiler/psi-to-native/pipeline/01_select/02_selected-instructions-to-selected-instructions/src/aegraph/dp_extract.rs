/*
  Bottom-up Sethi-Ullman register-pressure-aware DP extractor over `AeGraph`.

  For each canonical e-class in topological order, we compute the optimal
  `(cycle_cost, regs_needed, total_cost)` across all equivalent e-nodes:

  - Sethi-Ullman (Ershov) register-need recurrence:
      - Leaf (`External` / `Const`): `regs = 1`
      - Unary `op(a)`:               `regs = r_a`
      - Binary `op(a, b)`:
          - `a == b`:                `regs = r_a` (shared subexpression)
          - `r_a != r_b`:            `regs = max(r_a, r_b)`
          - `r_a == r_b`:            `regs = r_a + 1`
      - k-ary (e.g. `Madd(a, b, c)`): sort distinct child register needs
        descending `r_0 >= r_1 >= ... >= r_{k-1}`, then
        `regs = max_i (r_i + i)`.

  - Register-pressure-aware objective:
      `total_cost = cycle_cost + max(0, regs_needed - target_reg_budget) * spill_penalty_per_reg`

  - Schedule reconstruction:
      Children of each selected e-node are scheduled in descending order of
      `regs_needed` (classic Sethi-Ullman ordering) to minimize peak live
      register pressure before physical register allocation.
*/

use target::Architecture;

use super::egraph::{AeGraph, EClassId, ENode, ENodeId};

/// Hardware cost model for bottom-up Sethi-Ullman DP extraction.
#[derive(Debug, Clone, Copy)]
pub(crate) struct TargetCostModel {
    pub(crate) arch: Architecture,
    /// Available general-purpose register budget before spills occur
    /// (defaults: `24` on AArch64, `12` on x86-64).
    pub(crate) target_reg_budget: u16,
    /// Penalty in cycles per register exceeding `target_reg_budget`.
    pub(crate) spill_penalty_per_reg: u32,
}

impl TargetCostModel {
    pub(crate) const fn for_architecture(arch: Architecture) -> Self {
        let target_reg_budget = match arch {
            Architecture::Aarch64 => 24,
            Architecture::X86_64 => 12,
            Architecture::Wasm32 | Architecture::Wasm64 => 16,
        };
        Self {
            arch,
            target_reg_budget,
            spill_penalty_per_reg: 5,
        }
    }

    /// Cycle latency of executing a single `ENode` on the target ISA.
    #[inline]
    pub(crate) fn node_latency(&self, node: ENode) -> u32 {
        match node {
            ENode::External(_) => 0,
            ENode::Const(c) => self.const_materialize_cost(c),
            ENode::Add(_, _)
            | ENode::Sub(_, _)
            | ENode::AddImm(_, _)
            | ENode::SubImm(_, _)
            | ENode::AddShiftedLeft { .. }
            | ENode::ShiftedAlu { .. }
            | ENode::ShlImm(_, _)
            | ENode::ShrUImm(_, _)
            | ENode::ShrSImm(_, _)
            | ENode::And(_, _)
            | ENode::Or(_, _)
            | ENode::Xor(_, _)
            | ENode::Not(_)
            | ENode::AndMask(_, _)
            | ENode::Zext(_, _)
            | ENode::Sext(_, _) => 1,
            ENode::Mul(_, _) => 3,
            ENode::Madd { .. } => 3,
        }
    }

    #[inline]
    fn const_materialize_cost(&self, c: u64) -> u32 {
        match self.arch {
            Architecture::Aarch64 => {
                if c == 0 {
                    return 1;
                }
                let mut chunks = 0u32;
                let mut inv_chunks = 0u32;
                let inv = !c;
                for shift in [0u32, 16, 32, 48] {
                    if ((c >> shift) & 0xffff) != 0 {
                        chunks += 1;
                    }
                    if ((inv >> shift) & 0xffff) != 0 {
                        inv_chunks += 1;
                    }
                }
                chunks.min(inv_chunks).max(1)
            }
            Architecture::X86_64 => {
                if c <= u64::from(u32::MAX) || (c as i64 >= i64::from(i32::MIN) && (c as i64) <= i64::from(i32::MAX)) {
                    1
                } else {
                    2
                }
            }
            Architecture::Wasm32 | Architecture::Wasm64 => 1,
        }
    }
}

/// Optimal DP solution for a single canonical e-class.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ClassCost {
    pub(crate) cycle_cost: u32,
    pub(crate) regs_needed: u16,
    pub(crate) total_cost: u32,
    pub(crate) best_node: ENodeId,
}

/// Completed DP table over all canonical e-classes of an [`AeGraph`].
#[derive(Debug)]
pub(crate) struct DpExtraction {
    /// Indexed by `EClassId.0`. `Some` for every canonical e-class.
    costs: Vec<Option<ClassCost>>,
}

impl DpExtraction {
    /// Runs bottom-up Sethi-Ullman register-pressure-aware DP over `eg`.
    pub(crate) fn solve(eg: &AeGraph, model: &TargetCostModel) -> Self {
        let mut costs: Vec<Option<ClassCost>> = vec![None; eg.class_count()];
        let order = eg.topological_order();

        for class in order {
            let mut best: Option<(u32, u32, u16, u8, ClassCost)> = None;
            for &nid in eg.class_nodes(class) {
                let node = eg.node(nid);
                let (raw_children, arity) = node.children();

                // Deduplicate canonical child classes for cycle sum and Ershov number.
                let mut uniq_children = [EClassId(0); 3];
                let mut uniq_len = 0usize;
                let mut all_ready = true;
                for &child in &raw_children[..arity] {
                    let cc = eg.find_const(child);
                    if costs[cc.0 as usize].is_none() {
                        all_ready = false;
                        break;
                    }
                    if !uniq_children[..uniq_len].contains(&cc) {
                        uniq_children[uniq_len] = cc;
                        uniq_len += 1;
                    }
                }
                if !all_ready {
                    continue;
                }

                let mut cycle_cost = model.node_latency(node);
                let mut child_regs = [0u16; 3];
                for i in 0..uniq_len {
                    let cc = costs[uniq_children[i].0 as usize].expect("checked ready");
                    cycle_cost = cycle_cost.saturating_add(cc.cycle_cost);
                    child_regs[i] = cc.regs_needed;
                }

                let regs_needed = sethi_ullman_regs(&mut child_regs[..uniq_len]);
                let excess = regs_needed.saturating_sub(model.target_reg_budget);
                let spill_penalty = u32::from(excess).saturating_mul(model.spill_penalty_per_reg);
                let total_cost = cycle_cost.saturating_add(spill_penalty);
                let tie_rank = node_tie_rank(node);

                let candidate = ClassCost {
                    cycle_cost,
                    regs_needed,
                    total_cost,
                    best_node: nid,
                };
                let key = (total_cost, cycle_cost, regs_needed, tie_rank);
                if best.is_none_or(|(bt, bc, br, bk, _)| key < (bt, bc, br, bk)) {
                    best = Some((total_cost, cycle_cost, regs_needed, tie_rank, candidate));
                }
            }
            if let Some((_, _, _, _, chosen)) = best {
                costs[class.0 as usize] = Some(chosen);
            }
        }

        Self { costs }
    }

    #[inline]
    pub(crate) fn class_cost(&self, eg: &AeGraph, class: EClassId) -> Option<ClassCost> {
        let root = eg.find_const(class);
        self.costs.get(root.0 as usize).copied().flatten()
    }

    /// Reconstructs an optimal bottom-up evaluation schedule for `roots`,
    /// ordering children of each node by descending `regs_needed` (classic
    /// Sethi-Ullman ordering) and sharing DAG nodes across roots.
    pub(crate) fn schedule_roots(&self, eg: &AeGraph, roots: &[EClassId]) -> Vec<EClassId> {
        let mut emitted = vec![false; eg.class_count()];
        let mut schedule = Vec::with_capacity(eg.class_count());
        for &root in roots {
            let canon = eg.find_const(root);
            self.emit_recursive(eg, canon, &mut emitted, &mut schedule);
        }
        schedule
    }

    fn emit_recursive(
        &self,
        eg: &AeGraph,
        class: EClassId,
        emitted: &mut [bool],
        schedule: &mut Vec<EClassId>,
    ) {
        let root = eg.find_const(class);
        if emitted[root.0 as usize] {
            return;
        }
        let Some(cost) = self.costs[root.0 as usize] else {
            return;
        };
        let node = eg.node(cost.best_node);
        let (raw_children, arity) = node.children();

        // Sort children by descending `regs_needed` (Sethi-Ullman order) so
        // the heavier subexpression executes first with minimal live siblings.
        let mut ordered = [(EClassId(0), 0u16); 3];
        let mut count = 0usize;
        for &child in &raw_children[..arity] {
            let cc = eg.find_const(child);
            if !ordered[..count].iter().any(|&(id, _)| id == cc) {
                let r = self.costs[cc.0 as usize].map_or(1, |c| c.regs_needed);
                ordered[count] = (cc, r);
                count += 1;
            }
        }
        // Insertion sort for <= 3 elements (descending by `regs_needed`).
        for i in 1..count {
            let mut j = i;
            while j > 0 && ordered[j].1 > ordered[j - 1].1 {
                ordered.swap(j, j - 1);
                j -= 1;
            }
        }
        for &(child, _) in &ordered[..count] {
            self.emit_recursive(eg, child, emitted, schedule);
        }
        emitted[root.0 as usize] = true;
        schedule.push(root);
    }
}

/// Computes the exact generalized Sethi-Ullman (Ershov) register count for a
/// node whose distinct children require `child_regs` registers.
#[inline]
pub(crate) fn sethi_ullman_regs(child_regs: &mut [u16]) -> u16 {
    match child_regs.len() {
        0 => 1,
        1 => child_regs[0].max(1),
        2 => {
            let (a, b) = (child_regs[0].max(1), child_regs[1].max(1));
            if a == b {
                a.saturating_add(1)
            } else {
                a.max(b)
            }
        }
        _ => {
            // Sort descending and compute `max_i (r_i + i)`.
            for i in 1..child_regs.len() {
                let mut j = i;
                while j > 0 && child_regs[j] > child_regs[j - 1] {
                    child_regs.swap(j, j - 1);
                    j -= 1;
                }
            }
            let mut peak = 1u16;
            for (idx, &r) in child_regs.iter().enumerate() {
                peak = peak.max(r.max(1).saturating_add(idx as u16));
            }
            peak
        }
    }
}

/// Deterministic tie-breaker when two e-nodes have identical `(total_cost, cycle_cost, regs_needed)`.
/// Prefers already-live `External` values, then `Const`, then fused ISA ops.
#[inline]
const fn node_tie_rank(node: ENode) -> u8 {
    match node {
        ENode::External(_) => 0,
        ENode::Const(_) => 1,
        ENode::AddShiftedLeft { .. } | ENode::ShiftedAlu { .. } | ENode::Madd { .. } => 2,
        ENode::AddImm(_, _)
        | ENode::SubImm(_, _)
        | ENode::ShlImm(_, _)
        | ENode::ShrUImm(_, _)
        | ENode::ShrSImm(_, _)
        | ENode::AndMask(_, _) => 3,
        ENode::Add(..)
        | ENode::Sub(..)
        | ENode::Mul(..)
        | ENode::And(..)
        | ENode::Or(..)
        | ENode::Xor(..)
        | ENode::Not(_)
        | ENode::Zext(..)
        | ENode::Sext(..) => 4,
    }
}

/// Measures the exact peak live register count of a scheduled list of e-classes
/// (counting each non-`External` result from its definition until its last use,
/// plus any live `External` leaves still needed). Useful for testing and
/// verifying Sethi-Ullman scheduling wins.
#[cfg(test)]
pub(crate) fn measure_peak_live_regs(
    eg: &AeGraph,
    dp: &DpExtraction,
    schedule: &[EClassId],
    roots: &[EClassId],
) -> usize {
    let n = eg.class_count();
    let mut remaining_uses = vec![0usize; n];
    for &c in schedule {
        if let Some(cost) = dp.class_cost(eg, c) {
            let (children, arity) = eg.node(cost.best_node).children();
            let mut seen = [EClassId(0); 3];
            let mut seen_len = 0usize;
            for &ch in &children[..arity] {
                let cc = eg.find_const(ch);
                if !seen[..seen_len].contains(&cc) {
                    seen[seen_len] = cc;
                    seen_len += 1;
                    remaining_uses[cc.0 as usize] += 1;
                }
            }
        }
    }
    for &r in roots {
        let rc = eg.find_const(r);
        remaining_uses[rc.0 as usize] += 1;
    }

    let mut live = vec![false; n];
    let mut cur_live = 0usize;
    let mut peak = 0usize;

    for &c in schedule {
        let root = eg.find_const(c);
        let Some(cost) = dp.class_cost(eg, root) else {
            continue;
        };
        let node = eg.node(cost.best_node);
        // Decrement uses of operands first: any operand dying at this
        // instruction frees its register for `root` to reuse (standard
        // Sethi-Ullman / 3-address register reuse).
        let (children, arity) = node.children();
        let mut seen = [EClassId(0); 3];
        let mut seen_len = 0usize;
        for &ch in &children[..arity] {
            let cc = eg.find_const(ch);
            if !seen[..seen_len].contains(&cc) {
                seen[seen_len] = cc;
                seen_len += 1;
                if remaining_uses[cc.0 as usize] > 0 {
                    remaining_uses[cc.0 as usize] -= 1;
                    if remaining_uses[cc.0 as usize] == 0 && live[cc.0 as usize] {
                        live[cc.0 as usize] = false;
                        cur_live -= 1;
                    }
                }
            }
        }
        // Result becomes live when produced (if it has uses).
        if !live[root.0 as usize] && remaining_uses[root.0 as usize] > 0 {
            live[root.0 as usize] = true;
            cur_live += 1;
            peak = peak.max(cur_live);
        }
    }
    peak
}
