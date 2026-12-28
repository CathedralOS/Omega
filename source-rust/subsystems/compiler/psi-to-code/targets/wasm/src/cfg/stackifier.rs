// Implements deterministic Stackifier and `$dispatch` fallback CFG structuring plus Wasm control-flow emission.

use crate::wasm::codec::{BlockType, Instruction, ValType};
use crate::wasm::id_table::FlatIdMap;

const NO_INDEX: u32 = u32::MAX; // Sentinel for unset RPO positions, labels, and SCC entries.

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CfgBlockId(pub usize);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CfgLabelId(pub usize);

#[derive(Debug, Clone)]
pub struct CfgEdge {
    pub target: CfgBlockId,
    /// Scratch locals holding evaluated edge argument values (parallel-assigned to
    /// `target.param_locals`).
    pub arg_locals: Vec<u32>,
}

#[derive(Debug, Clone)]
pub enum CfgTerminator<Op> {
    Goto(CfgEdge),
    Branch {
        cond_ops: Vec<Op>,
        then_edge: CfgEdge,
        else_edge: CfgEdge,
    },
    Switch {
        scrutinee_ops: Vec<Op>,
        cases: Vec<(i64, CfgEdge)>,
        default_edge: CfgEdge,
    },
    Terminal(Vec<Op>),
}

#[derive(Debug, Clone)]
pub struct CfgBlock<Op> {
    pub id: CfgBlockId,
    pub param_locals: Vec<(u32, ValType)>, // Target locals populated by incoming edge parallel copies; length must match every incoming `CfgEdge::arg_locals`.
    pub ops: Vec<Op>,
    pub terminator: CfgTerminator<Op>,
}

/// Contiguous half-open slice range `[start .. start + len]` into a flat pool on [`StructuredFunctionCfg`].
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct SliceRange {
    pub start: u32,
    pub len: u32,
}

impl SliceRange {
    pub const EMPTY: Self = Self { start: 0, len: 0 };

    #[inline]
    pub const fn is_empty(self) -> bool {
        self.len == 0
    }

    #[inline]
    fn slice<T>(self, pool: &[T]) -> &[T] {
        let start = self.start as usize;
        &pool[start..start + self.len as usize]
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SwitchCase {
    pub key: i64,
    pub dst_locals: SliceRange,
    pub src_locals: SliceRange,
    pub target: CfgLabelId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DispatchEdge {
    pub target: CfgBlockId,
    pub arg_locals: SliceRange,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DispatchTerminator {
    Goto(DispatchEdge),
    Branch {
        cond_ops: SliceRange,
        then_edge: DispatchEdge,
        else_edge: DispatchEdge,
    },
    Switch {
        scrutinee_ops: SliceRange,
        cases: SliceRange,
        default_edge: DispatchEdge,
    },
    Terminal(SliceRange),
}

/// Structured WebAssembly control node backed by flat pools on [`StructuredFunctionCfg`].
#[derive(Debug, Clone, Copy)]
pub enum StructuredNode {
    Seq(SliceRange),
    Block {
        label: CfgLabelId,
        body: SliceRange,
    },
    Loop {
        label: CfgLabelId,
        body: SliceRange,
    },
    BasicBlockOps(SliceRange),
    EdgeCopyAndBranch {
        dst_locals: SliceRange,
        src_locals: SliceRange,
        target: CfgLabelId,
    },
    BranchCond {
        cond_ops: SliceRange,
        then_dst: SliceRange,
        then_src: SliceRange,
        then_target: CfgLabelId,
        else_dst: SliceRange,
        else_src: SliceRange,
        else_target: CfgLabelId,
    },
    SwitchTable {
        scrutinee_ops: SliceRange,
        cases: SliceRange,
        default_dst: SliceRange,
        default_src: SliceRange,
        default_target: CfgLabelId,
    },
    DispatchLoop {
        dispatch_local: u32,
        blocks: SliceRange,
    },
}

#[derive(Debug, Clone, Copy)]
pub struct DispatchArm {
    pub state_id: u32,
    pub ops: SliceRange,
    pub terminator: DispatchTerminator,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructuringStrategy {
    Stackifier,
    IrreducibleDispatch,
}

pub struct StructuredFunctionCfg<Op> {
    pub strategy: StructuringStrategy,
    pub root: StructuredNode,
    pub(crate) nodes: Vec<StructuredNode>,
    pub(crate) ops: Vec<Op>,
    pub(crate) dst_locals: Vec<(u32, ValType)>,
    pub(crate) src_locals: Vec<u32>,
    pub(crate) switch_cases: Vec<SwitchCase>,
    pub(crate) dispatch_arms: Vec<DispatchArm>,
    pub(crate) dispatch_cases: Vec<(i64, DispatchEdge)>,
    // Empty when `strategy == Stackifier`; populated only for `IrreducibleDispatch`.
    /// Mapping from `CfgBlockId` -> dispatch state index when `IrreducibleDispatch` is used.
    pub(crate) block_state_ids: FlatIdMap<CfgBlockId, u32>,
    /// Param locals range per block id for copy resolution inside `DispatchLoop`.
    pub(crate) block_params: FlatIdMap<CfgBlockId, SliceRange>,
}

fn push_range<T>(pool: &mut Vec<T>, items: impl IntoIterator<Item = T>) -> SliceRange {
    let start = u32::try_from(pool.len()).expect("structured CFG pool overflow");
    pool.extend(items);
    let len = u32::try_from(pool.len() - start as usize).expect("structured CFG slice overflow");
    SliceRange { start, len }
}

impl<Op> StructuredFunctionCfg<Op> {
    pub fn empty_stackifier() -> Self {
        Self {
            strategy: StructuringStrategy::Stackifier,
            root: StructuredNode::Seq(SliceRange::EMPTY),
            nodes: Vec::new(),
            ops: Vec::new(),
            dst_locals: Vec::new(),
            src_locals: Vec::new(),
            switch_cases: Vec::new(),
            dispatch_arms: Vec::new(),
            dispatch_cases: Vec::new(),
            block_state_ids: FlatIdMap::new(),
            block_params: FlatIdMap::new(),
        }
    }

    pub fn push_nodes(&mut self, items: impl IntoIterator<Item = StructuredNode>) -> SliceRange {
        push_range(&mut self.nodes, items)
    }

    pub fn push_ops(&mut self, items: impl IntoIterator<Item = Op>) -> SliceRange {
        push_range(&mut self.ops, items)
    }

    pub fn push_dst_locals(
        &mut self,
        items: impl IntoIterator<Item = (u32, ValType)>,
    ) -> SliceRange {
        push_range(&mut self.dst_locals, items)
    }

    pub fn push_src_locals(&mut self, items: impl IntoIterator<Item = u32>) -> SliceRange {
        push_range(&mut self.src_locals, items)
    }

    pub fn push_switch_cases(&mut self, items: impl IntoIterator<Item = SwitchCase>) -> SliceRange {
        push_range(&mut self.switch_cases, items)
    }
}

/// Structures a CFG rooted at `entry_id` using Stackifier if reducible or `$dispatch` fallback
/// if a loop has multiple entry points, including a loop nested inside a single SCC.
pub fn structure_cfg<Op: Clone>(
    blocks: &[CfgBlock<Op>],
    entry_id: CfgBlockId,
    alloc_local: &mut impl FnMut(ValType) -> u32,
) -> StructuredFunctionCfg<Op> {
    let by_id: FlatIdMap<CfgBlockId, usize> = blocks
        .iter()
        .enumerate()
        .map(|(block_index, block)| (block.id, block_index))
        .collect();

    // 1. Collect reachable blocks from entry_id.
    let reachable = compute_reachable(blocks, &by_id, entry_id);
    // 2-4. Discover nested single-entry loops via recursive Tarjan SCCs and emit
    //      a loop-contiguous RPO order where every natural loop at every nesting
    //      depth occupies a strictly contiguous interval `[header ..= end]`.
    //      Any multi-entry SCC (top-level or nested inside an outer loop) returns
    //      `None` and falls back to `$dispatch`.
    let mut dispatch =
        || build_dispatch_fallback(blocks, &by_id, entry_id, &reachable, alloc_local);
    let Some(order) = compute_loop_contiguous_rpo(blocks, &by_id, entry_id, &reachable) else {
        return dispatch();
    };
    if order.is_empty() {
        return StructuredFunctionCfg::empty_stackifier();
    }

    let n_order = order.len();
    let mut rpo_pos_by_idx: Vec<u32> = vec![NO_INDEX; blocks.len()];
    for (rpo_index, &bid) in order.iter().enumerate() {
        rpo_pos_by_idx[by_id[&bid]] = u32::try_from(rpo_index).expect("block RPO index fits u32");
    }

    // 5. Identify loop headers (`backedges`: u -> v where pos[v] <= pos[u]).
    //    Check each natural loop and compute its span `[pos[v] ..= loop_end[v]]`.
    //    Build reverse predecessors lazily at most once per function and reuse stamp/stack scratch.
    let mut loop_headers: Vec<u32> = vec![NO_INDEX; n_order];
    let mut reverse_preds: Option<RpoPredecessors> = None;
    let mut in_loop_stamp: Vec<u32> = Vec::new();
    let mut stamp_counter: u32 = 0;
    let mut loop_work_stack: Vec<usize> = Vec::new();
    let mut multiple_entries = false;
    for (u_pos, &u_id) in order.iter().enumerate() {
        let u_blk = &blocks[by_id[&u_id]];
        for_each_terminator_succ(&u_blk.terminator, |succ| {
            if let Some(&succ_idx) = by_id.get(&succ)
                && rpo_pos_by_idx[succ_idx] != NO_INDEX
            {
                let v_pos = rpo_pos_by_idx[succ_idx] as usize;
                if v_pos <= u_pos {
                    let extent = if v_pos == u_pos {
                        Some(v_pos)
                    } else {
                        let preds = reverse_preds.get_or_insert_with(|| {
                            build_rpo_predecessors(blocks, &by_id, &rpo_pos_by_idx, &order)
                        });
                        if in_loop_stamp.is_empty() {
                            in_loop_stamp.resize(n_order, 0);
                        }
                        stamp_counter = stamp_counter.wrapping_add(1);
                        if stamp_counter == 0 {
                            in_loop_stamp.fill(0);
                            stamp_counter = 1;
                        }
                        natural_loop_max_pos(
                            preds,
                            &mut in_loop_stamp,
                            stamp_counter,
                            &mut loop_work_stack,
                            v_pos,
                            u_pos,
                        )
                    };
                    let Some(max_member) = extent else {
                        multiple_entries = true;
                        return;
                    };
                    let max_u32 = u32::try_from(max_member).expect("loop extent fits u32");
                    let current = loop_headers[v_pos];
                    loop_headers[v_pos] = if current == NO_INDEX {
                        max_u32
                    } else {
                        current.max(max_u32)
                    };
                }
            }
        });
        if multiple_entries {
            return dispatch();
        }
    }

    // 6. Compute ForwardBlock intervals `[open_pos ..= close_after_pos]` (`close_after_pos = target_pos - 1`)
    //    for every non-fallthrough forward branch `u -> k` where `u_pos < k_pos`.
    //    Even fallthroughs are handled uniformly cleanly with ForwardBlocks when needed,
    //    or omitted if `u_pos + 1 == k_pos` and nothing wraps in between; placing a ForwardBlock
    //    for every forward target whose predecessor isn't an unobstructed immediate fallthrough
    //    keeps stackification dead simple and exact.
    let mut fwd_open: Vec<u32> = vec![NO_INDEX; n_order];
    for (u_pos, &u_id) in order.iter().enumerate() {
        let u_blk = &blocks[by_id[&u_id]];
        let u_pos_u32 = u32::try_from(u_pos).expect("block RPO position fits u32");
        for_each_terminator_succ(&u_blk.terminator, |succ| {
            if let Some(&succ_idx) = by_id.get(&succ)
                && rpo_pos_by_idx[succ_idx] != NO_INDEX
            {
                let k_pos = rpo_pos_by_idx[succ_idx] as usize;
                if k_pos > u_pos {
                    // Needs a block closing right before k_pos (`[open ..= k_pos - 1]`).
                    // Immediate fallthrough on `Goto`, or on one arm of a non-degenerate
                    // `Branch`, needs no enclosing `ForwardBlock`.
                    let is_direct_fallthrough = k_pos == u_pos + 1
                        && match &u_blk.terminator {
                            CfgTerminator::Goto(_) => true,
                            CfgTerminator::Branch {
                                then_edge,
                                else_edge,
                                ..
                            } => then_edge.target != else_edge.target,
                            CfgTerminator::Switch { .. } | CfgTerminator::Terminal(_) => false,
                        };
                    if !is_direct_fallthrough {
                        let current = fwd_open[k_pos];
                        fwd_open[k_pos] = if current == NO_INDEX {
                            u_pos_u32
                        } else {
                            current.min(u_pos_u32)
                        };
                    }
                }
            }
        });
    }

    // 7. Resolve interval crossings via single-pass monotone left-jump DSU in O(N * alpha(N))
    //    so `[open, close]` intervals strictly nest:
    //    - Loop interval: `[L_start ..= L_end]`
    //    - ForwardBlock interval: `[open ..= k_pos - 1]` (targets block `k_pos`)
    //    Invariant: no two spans cross; if `[a, b]` crosses `[c, d]` (`a < c <= b < d`),
    //    widen `c = a`. Because widening only depends on intervals with strictly smaller
    //    right endpoints (`b < d`), sweeping `close_pos = 0..n_order` once settles every
    //    forward span in topological order.
    let loops: Vec<(usize, usize)> = loop_headers
        .iter()
        .enumerate()
        .filter_map(|(l_start, &l_end)| (l_end != NO_INDEX).then_some((l_start, l_end as usize)))
        .collect();
    let mut fwd_spans: Vec<(usize, usize)> = fwd_open
        .iter()
        .enumerate()
        .filter_map(|(k_pos, &open)| (open != NO_INDEX).then_some((k_pos, open as usize)))
        .collect();
    drop(fwd_open);
    if !fwd_spans.is_empty() && (!loops.is_empty() || fwd_spans.len() > 1) {
        resolve_forward_span_crossings(n_order, &loops, &mut fwd_spans);
    }
    // A forward block `[open, close]` entering a loop span (`open < l_start <= close < l_end`)
    // or two crossing loops cannot nest without moving a loop header; fall back to `$dispatch`.
    let has_loop_crossing = loops.iter().any(|&(l_start, l_end)| {
        fwd_spans.iter().any(|&(k_pos, open_pos)| {
            let close_pos = k_pos - 1;
            open_pos < l_start && l_start <= close_pos && close_pos < l_end
        }) || loops
            .iter()
            .any(|&(o_start, o_end)| l_start < o_start && o_start <= l_end && l_end < o_end)
    });
    if has_loop_crossing {
        return dispatch();
    }

    // 8. Build nested `StructuredNode` tree from open/close interval brackets.
    #[derive(Clone, Copy)]
    enum ScopeKind {
        Forward {
            target_pos: usize,
            label: CfgLabelId,
        },
        Loop {
            end_pos: usize,
            label: CfgLabelId,
        },
    }

    let mut next_label = 0u32;
    let mut fwd_labels: Vec<u32> = vec![NO_INDEX; n_order];
    let mut loop_labels: Vec<u32> = vec![NO_INDEX; n_order];

    for &(k_pos, _) in &fwd_spans {
        fwd_labels[k_pos] = next_label;
        next_label += 1;
    }
    for &(l_start, _) in &loops {
        loop_labels[l_start] = next_label;
        next_label += 1;
    }

    // Group opens at each `pos`:
    // Notice ForwardBlock(k) that opens at `l_start` MUST open BEFORE Loop(l_start) iff `k - 1 > l_end`,
    // i.e., sorted by DESCENDING close_pos, with ForwardBlock winning ties (`close == end`).
    // Wait: what if `ForwardBlock(k)` closes BEFORE `l_start` (`k == l_start`)? Then `close == l_start - 1 < l_start`,
    // which already closed at `l_start - 1` before `l_start`!
    // What if `ForwardBlock(k)` closes inside `[l_start ..= l_end]`? Wait: can `ForwardBlock(k)` close strictly
    // inside `Loop` `[l_start, l_end]` AND open at `l_start`?
    // If `open == l_start` and `close < l_end`, we want `Loop` OUTSIDE `ForwardBlock` (`Loop` close = `l_end` > `ForwardBlock` close),
    // which DESCENDING close_pos handles automatically!
    let mut scope_opens: Vec<(usize, usize, bool, ScopeKind)> =
        Vec::with_capacity(fwd_spans.len() + loops.len());
    for &(k_pos, open_pos) in &fwd_spans {
        let lbl = fwd_labels[k_pos];
        debug_assert_ne!(lbl, NO_INDEX, "forward label allocated");
        scope_opens.push((
            open_pos,
            k_pos - 1,
            false,
            ScopeKind::Forward {
                target_pos: k_pos,
                label: CfgLabelId(lbl as usize),
            },
        ));
    }
    for &(l_start, l_end) in &loops {
        let lbl = loop_labels[l_start];
        debug_assert_ne!(lbl, NO_INDEX, "loop label allocated");
        scope_opens.push((
            l_start,
            l_end,
            true,
            ScopeKind::Loop {
                end_pos: l_end,
                label: CfgLabelId(lbl as usize),
            },
        ));
    }
    // Sort by ascending open_pos, then descending close_pos (outer first);
    // on close_pos tie, Forward wraps Loop (`is_loop = false` first).
    let scope_open_cmp = |left: &(usize, usize, bool, ScopeKind),
                          right: &(usize, usize, bool, ScopeKind)| {
        left.0
            .cmp(&right.0)
            .then(right.1.cmp(&left.1))
            .then(left.2.cmp(&right.2))
    };
    if scope_opens.len() > 1
        && !scope_opens
            .is_sorted_by(|left, right| scope_open_cmp(left, right) != std::cmp::Ordering::Greater)
    {
        scope_opens.sort_unstable_by(scope_open_cmp);
    }

    let mut cfg = StructuredFunctionCfg::empty_stackifier();
    // Intern each reachable block's `param_locals` once so every edge targeting
    // that block reuses the same `SliceRange` without cloning.
    let mut block_param_ranges = vec![SliceRange::EMPTY; blocks.len()];
    for &bid in &order {
        let idx = by_id[&bid];
        if !blocks[idx].param_locals.is_empty() {
            block_param_ranges[idx] = cfg.push_dst_locals(blocks[idx].param_locals.iter().copied());
        }
    }

    let mut pending_nodes: Vec<StructuredNode> = Vec::new();
    let mut stack: Vec<(ScopeKind, usize)> = vec![(
        ScopeKind::Forward {
            target_pos: n_order,
            label: CfgLabelId(usize::MAX),
        },
        0,
    )];

    let mut open_cursor = 0usize;
    for (order_position, &bid) in order.iter().enumerate() {
        while open_cursor < scope_opens.len() && scope_opens[open_cursor].0 == order_position {
            stack.push((scope_opens[open_cursor].3, pending_nodes.len()));
            open_cursor += 1;
        }

        let blk = &blocks[by_id[&bid]];
        if !blk.ops.is_empty() {
            let ops = cfg.push_ops(blk.ops.iter().cloned());
            pending_nodes.push(StructuredNode::BasicBlockOps(ops));
        }

        let mut resolve_edge = |edge: &CfgEdge| -> (SliceRange, SliceRange, Option<CfgLabelId>) {
            let target_idx = by_id[&edge.target];
            let destination = block_param_ranges[target_idx];
            let source = if edge.arg_locals.is_empty() {
                SliceRange::EMPTY
            } else {
                cfg.push_src_locals(edge.arg_locals.iter().copied())
            };
            let raw_target_pos = rpo_pos_by_idx[target_idx];
            assert_ne!(
                raw_target_pos, NO_INDEX,
                "reachable edge target must have RPO pos"
            );
            let target_pos = raw_target_pos as usize;
            if target_pos <= order_position {
                // Backedge -> branch to Loop header label
                let lbl = loop_labels[target_pos];
                assert_ne!(lbl, NO_INDEX, "backedge target has loop label");
                (destination, source, Some(CfgLabelId(lbl as usize)))
            } else if target_pos == order_position + 1
                && match &blk.terminator {
                    CfgTerminator::Goto(_) => true,
                    CfgTerminator::Branch {
                        then_edge,
                        else_edge,
                        ..
                    } => then_edge.target != else_edge.target,
                    CfgTerminator::Switch { .. } | CfgTerminator::Terminal(_) => false,
                }
            {
                // Immediate fallthrough -> just copy params, no `br` needed!
                (destination, source, None)
            } else {
                // Forward branch -> branch to ForwardBlock label closing right before target_pos
                let lbl = fwd_labels[target_pos];
                assert_ne!(lbl, NO_INDEX, "forward edge target has block label");
                (destination, source, Some(CfgLabelId(lbl as usize)))
            }
        };

        match &blk.terminator {
            CfgTerminator::Goto(edge) => {
                let (destination, source, maybe_lbl) = resolve_edge(edge);
                if let Some(lbl) = maybe_lbl {
                    pending_nodes.push(StructuredNode::EdgeCopyAndBranch {
                        dst_locals: destination,
                        src_locals: source,
                        target: lbl,
                    });
                } else if !destination.is_empty() {
                    // Fallthrough copy without branch
                    pending_nodes.push(StructuredNode::EdgeCopyAndBranch {
                        dst_locals: destination,
                        src_locals: source,
                        target: CfgLabelId(usize::MAX), // Sentinel: fallthrough copy only
                    });
                }
            }
            CfgTerminator::Branch {
                cond_ops,
                then_edge,
                else_edge,
            } => {
                let (tdst, tsrc, tlbl) = resolve_edge(then_edge);
                let (edst, esrc, elbl) = resolve_edge(else_edge);
                let cond_ops = cfg.push_ops(cond_ops.iter().cloned());
                pending_nodes.push(StructuredNode::BranchCond {
                    cond_ops,
                    then_dst: tdst,
                    then_src: tsrc,
                    then_target: tlbl.unwrap_or(CfgLabelId(usize::MAX)),
                    else_dst: edst,
                    else_src: esrc,
                    else_target: elbl.unwrap_or(CfgLabelId(usize::MAX)),
                });
            }
            CfgTerminator::Switch {
                scrutinee_ops,
                cases,
                default_edge,
            } => {
                let mut resolved_cases = Vec::with_capacity(cases.len());
                for (case_value, edge) in cases {
                    let (destination, source, lbl) = resolve_edge(edge);
                    resolved_cases.push(SwitchCase {
                        key: *case_value,
                        dst_locals: destination,
                        src_locals: source,
                        target: lbl.expect("switch edge has label"),
                    });
                }
                let (ddst, dsrc, dlbl) = resolve_edge(default_edge);
                let cases = cfg.push_switch_cases(resolved_cases);
                let scrutinee_ops = cfg.push_ops(scrutinee_ops.iter().cloned());
                pending_nodes.push(StructuredNode::SwitchTable {
                    scrutinee_ops,
                    cases,
                    default_dst: ddst,
                    default_src: dsrc,
                    default_target: dlbl.expect("switch default has label"),
                });
            }
            CfgTerminator::Terminal(ops) => {
                if !ops.is_empty() {
                    let ops = cfg.push_ops(ops.iter().cloned());
                    pending_nodes.push(StructuredNode::BasicBlockOps(ops));
                }
            }
        }

        // Close any containers ending after `pos`.
        loop {
            let should_close = match stack.last().unwrap().0 {
                ScopeKind::Forward { target_pos, .. } => {
                    target_pos == order_position + 1 && target_pos < order.len()
                }
                ScopeKind::Loop { end_pos, .. } => end_pos == order_position,
            };
            if !should_close {
                break;
            }
            let (kind, start_index) = stack.pop().unwrap();
            let body = cfg.push_nodes(pending_nodes.drain(start_index..));
            let node = match kind {
                ScopeKind::Forward { label, .. } => StructuredNode::Block { label, body },
                ScopeKind::Loop { label, .. } => StructuredNode::Loop { label, body },
            };
            pending_nodes.push(node);
        }
    }

    assert_eq!(stack.len(), 1, "unclosed Stackifier control frames remain");
    let root_nodes = cfg.push_nodes(pending_nodes.drain(..));
    cfg.root = StructuredNode::Seq(root_nodes);
    cfg
}

fn build_dispatch_fallback<Op: Clone>(
    blocks: &[CfgBlock<Op>],
    by_id: &FlatIdMap<CfgBlockId, usize>,
    entry_id: CfgBlockId,
    reachable: &[bool],
    alloc_local: &mut impl FnMut(ValType) -> u32,
) -> StructuredFunctionCfg<Op> {
    let dispatch_local = alloc_local(ValType::I32);
    let mut ordered_ids: Vec<CfgBlockId> = Vec::with_capacity(blocks.len());
    if let Some(&entry_idx) = by_id.get(&entry_id)
        && reachable[entry_idx]
    {
        ordered_ids.push(entry_id);
    }
    for (block_index, block) in blocks.iter().enumerate() {
        if block.id != entry_id && reachable[block_index] {
            ordered_ids.push(block.id);
        }
    }
    let mut cfg = StructuredFunctionCfg::empty_stackifier();
    cfg.strategy = StructuringStrategy::IrreducibleDispatch;
    for (state_index, &id) in ordered_ids.iter().enumerate() {
        cfg.block_state_ids.insert(id, state_index as u32);
    }

    let push_edge = |cfg: &mut StructuredFunctionCfg<Op>, edge: &CfgEdge| -> DispatchEdge {
        let arg_locals = if edge.arg_locals.is_empty() {
            SliceRange::EMPTY
        } else {
            cfg.push_src_locals(edge.arg_locals.iter().copied())
        };
        DispatchEdge {
            target: edge.target,
            arg_locals,
        }
    };

    cfg.dispatch_arms.reserve(ordered_ids.len());
    for (state_index, &id) in ordered_ids.iter().enumerate() {
        let blk = &blocks[by_id[&id]];
        if !blk.param_locals.is_empty() {
            let parameters = cfg.push_dst_locals(blk.param_locals.iter().copied());
            cfg.block_params.insert(id, parameters);
        }
        let ops = if blk.ops.is_empty() {
            SliceRange::EMPTY
        } else {
            cfg.push_ops(blk.ops.iter().cloned())
        };
        let terminator = match &blk.terminator {
            CfgTerminator::Goto(edge) => DispatchTerminator::Goto(push_edge(&mut cfg, edge)),
            CfgTerminator::Branch {
                cond_ops,
                then_edge,
                else_edge,
            } => {
                let cond_ops = cfg.push_ops(cond_ops.iter().cloned());
                let then_edge = push_edge(&mut cfg, then_edge);
                let else_edge = push_edge(&mut cfg, else_edge);
                DispatchTerminator::Branch {
                    cond_ops,
                    then_edge,
                    else_edge,
                }
            }
            CfgTerminator::Switch {
                scrutinee_ops,
                cases,
                default_edge,
            } => {
                let scrutinee_ops = cfg.push_ops(scrutinee_ops.iter().cloned());
                let cases_start = u32::try_from(cfg.dispatch_cases.len())
                    .expect("structured CFG dispatch switch overflow");
                for (key, edge) in cases {
                    let dispatch_edge = push_edge(&mut cfg, edge);
                    cfg.dispatch_cases.push((*key, dispatch_edge));
                }
                let cases_len = u32::try_from(cfg.dispatch_cases.len() - cases_start as usize)
                    .expect("structured CFG dispatch switch slice overflow");
                let default_edge = push_edge(&mut cfg, default_edge);
                DispatchTerminator::Switch {
                    scrutinee_ops,
                    cases: SliceRange {
                        start: cases_start,
                        len: cases_len,
                    },
                    default_edge,
                }
            }
            CfgTerminator::Terminal(ops) => {
                let ops = cfg.push_ops(ops.iter().cloned());
                DispatchTerminator::Terminal(ops)
            }
        };
        cfg.dispatch_arms.push(DispatchArm {
            state_id: state_index as u32,
            ops,
            terminator,
        });
    }

    let blocks_range = SliceRange {
        start: 0,
        len: u32::try_from(cfg.dispatch_arms.len()).expect("dispatch arm count overflow"),
    };
    cfg.root = StructuredNode::DispatchLoop {
        dispatch_local,
        blocks: blocks_range,
    };
    cfg
}

#[inline]
fn for_each_terminator_succ<Op>(term: &CfgTerminator<Op>, mut visit: impl FnMut(CfgBlockId)) {
    match term {
        CfgTerminator::Goto(edge) => visit(edge.target),
        CfgTerminator::Branch {
            then_edge,
            else_edge,
            ..
        } => {
            visit(then_edge.target);
            visit(else_edge.target);
        }
        CfgTerminator::Switch {
            cases,
            default_edge,
            ..
        } => {
            for (_, edge) in cases {
                visit(edge.target);
            }
            visit(default_edge.target);
        }
        CfgTerminator::Terminal(_) => {}
    }
}

fn compute_reachable<Op>(
    blocks: &[CfgBlock<Op>],
    by_id: &FlatIdMap<CfgBlockId, usize>,
    entry_id: CfgBlockId,
) -> Vec<bool> {
    let mut visited = vec![false; blocks.len()];
    let Some(&entry_idx) = by_id.get(&entry_id) else {
        return visited;
    };
    visited[entry_idx] = true;
    let mut work = vec![entry_idx];
    while let Some(block_index) = work.pop() {
        for_each_terminator_succ(&blocks[block_index].terminator, |succ| {
            if let Some(&s_idx) = by_id.get(&succ)
                && !visited[s_idx]
            {
                visited[s_idx] = true;
                work.push(s_idx);
            }
        });
    }
    visited
}

/// Computes a loop-contiguous RPO order via recursive Tarjan SCC decomposition.
///
/// For each nontrivial SCC `S`, verifies it has a single entry header from
/// outside `S` (returning `None` if irreducible), records `S` as a loop node,
/// and recurses on `S \ {header}` to discover arbitrarily nested inner loops.
/// Finally emits RPO by collapsing each child loop into a single supernode
/// inside its parent scope so every natural loop occupies a contiguous RPO
/// interval.
fn compute_loop_contiguous_rpo<Op>(
    blocks: &[CfgBlock<Op>],
    by_id: &FlatIdMap<CfgBlockId, usize>,
    entry_id: CfgBlockId,
    reachable: &[bool],
) -> Option<Vec<CfgBlockId>> {
    let block_count = blocks.len();
    let &entry_idx = by_id.get(&entry_id)?;
    if !reachable[entry_idx] {
        return Some(Vec::new());
    }

    // Build reverse predecessor adjacency once over all reachable blocks for O(V + E) entry checks.
    let mut pred_counts = vec![0usize; block_count];
    let mut raw_edges: Vec<(usize, usize)> = Vec::new();
    for (source_index, blk) in blocks.iter().enumerate() {
        if !reachable[source_index] {
            continue;
        }
        for_each_terminator_succ(&blk.terminator, |succ| {
            if let Some(&target_index) = by_id.get(&succ)
                && reachable[target_index]
            {
                pred_counts[target_index] += 1;
                raw_edges.push((source_index, target_index));
            }
        });
    }
    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut total_preds = 0usize;
    pred_offsets.push(0);
    for &count in &pred_counts {
        total_preds += count;
        pred_offsets.push(total_preds);
    }
    let mut all_preds = vec![0usize; total_preds];
    pred_counts.copy_from_slice(&pred_offsets[..block_count]);
    for (source_index, target_index) in raw_edges {
        let cursor = pred_counts[target_index];
        all_preds[cursor] = source_index;
        pred_counts[target_index] = cursor + 1;
    }

    let mut active_stamp = vec![0u32; block_count];
    let mut scc_member_stamp = vec![0u32; block_count];
    let mut indices = vec![NO_INDEX; block_count];
    let mut lowlink = vec![NO_INDEX; block_count];
    let mut on_stack = vec![false; block_count];
    let mut tarjan_stack: Vec<u32> = Vec::with_capacity(block_count);
    let mut innermost_loop: Vec<u32> = vec![NO_INDEX; block_count];
    let mut header_loop: Vec<u32> = vec![NO_INDEX; block_count];

    #[derive(Clone, Copy)]
    struct LoopRecord {
        header: usize,
        parent: u32,
        members_start: usize,
        members_end: usize,
    }

    struct DiscoveryContext<'a, Op> {
        entry_idx: usize,
        blocks: &'a [CfgBlock<Op>],
        by_id: &'a FlatIdMap<CfgBlockId, usize>,
        pred_offsets: &'a [usize],
        all_preds: &'a [usize],
        active_stamp: &'a mut [u32],
        scc_member_stamp: &'a mut [u32],
        stamp: u32,
        indices: &'a mut [u32],
        lowlink: &'a mut [u32],
        on_stack: &'a mut [bool],
        loops: Vec<LoopRecord>,
        loop_members: Vec<usize>,
        innermost_loop: &'a mut [u32],
        header_loop: &'a mut [u32],
    }

    fn strongconnect<Op>(
        vertex_index: usize,
        region_stamp: u32,
        context: &mut DiscoveryContext<'_, Op>,
        tarjan_stack: &mut Vec<u32>,
        next_dfs_index: &mut u32,
        scc_offsets: &mut Vec<usize>,
        scc_nodes: &mut Vec<usize>,
    ) {
        let dfs_index = *next_dfs_index;
        *next_dfs_index += 1;
        context.indices[vertex_index] = dfs_index;
        context.lowlink[vertex_index] = dfs_index;
        tarjan_stack.push(u32::try_from(vertex_index).expect("block index fits u32"));
        context.on_stack[vertex_index] = true;

        for_each_terminator_succ(&context.blocks[vertex_index].terminator, |succ_id| {
            let Some(&target_index) = context.by_id.get(&succ_id) else {
                return;
            };
            if context.active_stamp[target_index] != region_stamp {
                return;
            }
            if context.indices[target_index] == NO_INDEX {
                strongconnect(
                    target_index,
                    region_stamp,
                    context,
                    tarjan_stack,
                    next_dfs_index,
                    scc_offsets,
                    scc_nodes,
                );
                if context.lowlink[target_index] < context.lowlink[vertex_index] {
                    context.lowlink[vertex_index] = context.lowlink[target_index];
                }
            } else if context.on_stack[target_index]
                && context.indices[target_index] < context.lowlink[vertex_index]
            {
                context.lowlink[vertex_index] = context.indices[target_index];
            }
        });

        if context.lowlink[vertex_index] == context.indices[vertex_index] {
            let start = scc_nodes.len();
            loop {
                let popped_index = tarjan_stack.pop().unwrap() as usize;
                context.on_stack[popped_index] = false;
                scc_nodes.push(popped_index);
                if popped_index == vertex_index {
                    break;
                }
            }
            if scc_nodes.len() - start > 1 {
                scc_offsets.push(scc_nodes.len());
            } else {
                scc_nodes.truncate(start);
            }
        }
    }

    fn discover_loops<Op>(
        region: &[usize],
        parent_loop: u32,
        context: &mut DiscoveryContext<'_, Op>,
        tarjan_stack: &mut Vec<u32>,
    ) -> bool {
        if region.len() < 2 {
            return true;
        }
        context.stamp += 1;
        let region_stamp = context.stamp;
        for &vertex_index in region {
            context.active_stamp[vertex_index] = region_stamp;
            context.indices[vertex_index] = NO_INDEX;
            context.on_stack[vertex_index] = false;
        }
        tarjan_stack.clear();
        let mut next_dfs_index = 0u32;
        let mut scc_offsets: Vec<usize> = vec![0];
        let mut scc_nodes: Vec<usize> = Vec::new();

        for &vertex_index in region {
            if context.indices[vertex_index] == NO_INDEX {
                strongconnect(
                    vertex_index,
                    region_stamp,
                    context,
                    tarjan_stack,
                    &mut next_dfs_index,
                    &mut scc_offsets,
                    &mut scc_nodes,
                );
            }
        }

        for scc_window in scc_offsets.windows(2) {
            let scc = &scc_nodes[scc_window[0]..scc_window[1]];
            context.stamp += 1;
            let scc_stamp = context.stamp;
            for &vertex_index in scc {
                context.scc_member_stamp[vertex_index] = scc_stamp;
            }
            let mut header: Option<usize> = None;
            for &vertex_index in scc {
                let pred_range =
                    context.pred_offsets[vertex_index]..context.pred_offsets[vertex_index + 1];
                let is_entry = vertex_index == context.entry_idx
                    || context.all_preds[pred_range]
                        .iter()
                        .any(|&pred_index| context.scc_member_stamp[pred_index] != scc_stamp);
                if is_entry {
                    if let Some(previous_header) = header {
                        if previous_header != vertex_index {
                            return false;
                        }
                    } else {
                        header = Some(vertex_index);
                    }
                }
            }
            let Some(header_index) = header else {
                return false;
            };
            let loop_index = u32::try_from(context.loops.len()).expect("loop id fits u32");
            for &vertex_index in scc {
                context.innermost_loop[vertex_index] = loop_index;
            }
            // A node can only be the header of one loop because `header_index` is excluded below.
            context.header_loop[header_index] = loop_index;
            let members_start = context.loop_members.len();
            context.loop_members.extend_from_slice(scc);
            let members_end = context.loop_members.len();
            context.loops.push(LoopRecord {
                header: header_index,
                parent: parent_loop,
                members_start,
                members_end,
            });

            let inner_region: Vec<usize> = scc
                .iter()
                .copied()
                .filter(|&vertex_index| vertex_index != header_index)
                .collect();
            if !discover_loops(&inner_region, loop_index, context, tarjan_stack) {
                return false;
            }
        }
        true
    }

    let reachable_nodes: Vec<usize> = (0..block_count).filter(|&idx| reachable[idx]).collect();
    let (loops, loop_members) = {
        let mut discovery = DiscoveryContext {
            entry_idx,
            blocks,
            by_id,
            pred_offsets: &pred_offsets,
            all_preds: &all_preds,
            active_stamp: &mut active_stamp,
            scc_member_stamp: &mut scc_member_stamp,
            stamp: 0,
            indices: &mut indices,
            lowlink: &mut lowlink,
            on_stack: &mut on_stack,
            loops: Vec::new(),
            loop_members: Vec::new(),
            innermost_loop: &mut innermost_loop,
            header_loop: &mut header_loop,
        };
        if !discover_loops(
            &reachable_nodes,
            NO_INDEX,
            &mut discovery,
            &mut tarjan_stack,
        ) {
            return None;
        }
        (discovery.loops, discovery.loop_members)
    };

    struct EmitContext<'a, Op> {
        blocks: &'a [CfgBlock<Op>],
        by_id: &'a FlatIdMap<CfgBlockId, usize>,
        reachable: &'a [bool],
        loops: &'a [LoopRecord],
        loop_members: &'a [usize],
        innermost_loop: &'a [u32],
        header_loop: &'a [u32],
        visited_unit: &'a mut [bool],
    }

    fn unit_in_scope<Op>(
        vertex_index: usize,
        scope_loop: u32,
        context: &EmitContext<'_, Op>,
    ) -> Option<usize> {
        let mut current_loop = context.innermost_loop[vertex_index];
        if current_loop == scope_loop {
            return Some(vertex_index);
        }
        while current_loop != NO_INDEX {
            let record = context.loops[current_loop as usize];
            if record.parent == scope_loop {
                return Some(record.header);
            }
            current_loop = record.parent;
        }
        None
    }

    fn dfs_unit<Op>(
        unit_index: usize,
        scope_loop: u32,
        context: &mut EmitContext<'_, Op>,
        unit_postorder: &mut Vec<usize>,
    ) {
        if context.visited_unit[unit_index] {
            return;
        }
        context.visited_unit[unit_index] = true;
        let child_loop = context.header_loop[unit_index];
        let is_child_loop =
            child_loop != NO_INDEX && context.loops[child_loop as usize].parent == scope_loop;
        if is_child_loop {
            let record = context.loops[child_loop as usize];
            for member_offset in record.members_start..record.members_end {
                let member_index = context.loop_members[member_offset];
                for_each_terminator_succ(&context.blocks[member_index].terminator, |succ_id| {
                    let Some(&target_index) = context.by_id.get(&succ_id) else {
                        return;
                    };
                    if !context.reachable[target_index] {
                        return;
                    }
                    if let Some(target_unit) = unit_in_scope(target_index, scope_loop, context)
                        && target_unit != unit_index
                    {
                        dfs_unit(target_unit, scope_loop, context, unit_postorder);
                    }
                });
            }
        } else {
            for_each_terminator_succ(&context.blocks[unit_index].terminator, |succ_id| {
                let Some(&target_index) = context.by_id.get(&succ_id) else {
                    return;
                };
                if !context.reachable[target_index] {
                    return;
                }
                if let Some(target_unit) = unit_in_scope(target_index, scope_loop, context)
                    && target_unit != unit_index
                {
                    dfs_unit(target_unit, scope_loop, context, unit_postorder);
                }
            });
        }
        unit_postorder.push(unit_index);
    }

    fn emit_scope_rpo<Op>(
        scope_loop: u32,
        scope_entry: usize,
        context: &mut EmitContext<'_, Op>,
        order: &mut Vec<CfgBlockId>,
    ) {
        let Some(root_unit) = unit_in_scope(scope_entry, scope_loop, context) else {
            return;
        };
        let mut unit_postorder: Vec<usize> = Vec::new();
        dfs_unit(root_unit, scope_loop, context, &mut unit_postorder);
        // Reset visited flags for this scope's units before recursing into child loops
        // (child loop headers are also the entry unit of their own inner scope).
        for &unit_index in &unit_postorder {
            context.visited_unit[unit_index] = false;
        }
        for &unit_index in unit_postorder.iter().rev() {
            let child_loop = context.header_loop[unit_index];
            if child_loop != NO_INDEX && context.loops[child_loop as usize].parent == scope_loop {
                let child_header = context.loops[child_loop as usize].header;
                emit_scope_rpo(child_loop, child_header, context, order);
            } else {
                order.push(context.blocks[unit_index].id);
            }
        }
    }

    let mut visited_unit = vec![false; block_count];
    let mut order = Vec::with_capacity(reachable_nodes.len());
    let mut emit_context = EmitContext {
        blocks,
        by_id,
        reachable,
        loops: &loops,
        loop_members: &loop_members,
        innermost_loop: &innermost_loop,
        header_loop: &header_loop,
        visited_unit: &mut visited_unit,
    };
    emit_scope_rpo(NO_INDEX, entry_idx, &mut emit_context, &mut order);
    Some(order)
}

struct RpoPredecessors {
    offsets: Vec<usize>,
    preds: Vec<usize>,
}

impl RpoPredecessors {
    #[inline]
    fn preds_of(&self, rpo_pos: usize) -> &[usize] {
        &self.preds[self.offsets[rpo_pos]..self.offsets[rpo_pos + 1]]
    }
}

fn build_rpo_predecessors<Op>(
    blocks: &[CfgBlock<Op>],
    by_id: &FlatIdMap<CfgBlockId, usize>,
    rpo_position_by_index: &[u32],
    order: &[CfgBlockId],
) -> RpoPredecessors {
    let n_order = order.len();
    let mut pred_counts = vec![0usize; n_order];
    let mut raw_edges: Vec<(usize, usize)> = Vec::new();
    for (u_pos, &u_id) in order.iter().enumerate() {
        for_each_terminator_succ(&blocks[by_id[&u_id]].terminator, |succ| {
            if let Some(&s_idx) = by_id.get(&succ)
                && rpo_position_by_index[s_idx] != NO_INDEX
            {
                let v_pos = rpo_position_by_index[s_idx] as usize;
                pred_counts[v_pos] += 1;
                raw_edges.push((u_pos, v_pos));
            }
        });
    }
    let mut offsets = Vec::with_capacity(n_order + 1);
    let mut total_preds = 0usize;
    offsets.push(0);
    for &count in &pred_counts {
        total_preds += count;
        offsets.push(total_preds);
    }
    let mut preds = vec![0usize; total_preds];
    pred_counts.copy_from_slice(&offsets[..n_order]);
    for (u_pos, v_pos) in raw_edges {
        let cursor = pred_counts[v_pos];
        preds[cursor] = u_pos;
        pred_counts[v_pos] = cursor + 1;
    }
    RpoPredecessors { offsets, preds }
}

fn natural_loop_max_pos(
    predecessors: &RpoPredecessors,
    in_loop_stamp: &mut [u32],
    stamp: u32,
    work_stack: &mut Vec<usize>,
    header_pos: usize,
    tail_pos: usize,
) -> Option<usize> {
    in_loop_stamp[header_pos] = stamp;
    in_loop_stamp[tail_pos] = stamp;
    work_stack.clear();
    work_stack.push(tail_pos);
    let mut max_pos = tail_pos;
    while let Some(cur_pos) = work_stack.pop() {
        for &pred_pos in predecessors.preds_of(cur_pos) {
            // We never expand the header. Reaching an earlier predecessor
            // proves that control can enter the body without passing it.
            if pred_pos < header_pos {
                return None;
            }
            if in_loop_stamp[pred_pos] != stamp {
                in_loop_stamp[pred_pos] = stamp;
                if pred_pos > max_pos {
                    max_pos = pred_pos;
                }
                work_stack.push(pred_pos);
            }
        }
    }
    Some(max_pos)
}

/// Snapshot the source values before writing any block parameter. The Wasm
/// operand stack holds the exact types, even for disjoint cycles of different
/// widths on one edge. Reverse stores consume just these values.
pub fn emit_parallel_edge_copies(
    destination_locals: &[(u32, ValType)],
    source_locals: &[u32],
    output_instructions: &mut Vec<Instruction>,
) {
    assert_eq!(destination_locals.len(), source_locals.len());
    let moves =
        destination_locals
            .iter()
            .zip(source_locals)
            .filter_map(|(&(destination, _), &source)| {
                (destination != source).then_some((destination, source))
            });
    output_instructions.extend(
        moves
            .clone()
            .map(|(_, source)| Instruction::LocalGet(source)),
    );
    output_instructions.extend(
        moves
            .rev()
            .map(|(destination, _)| Instruction::LocalSet(destination)),
    );
}

/// Lowers a `StructuredFunctionCfg` directly into Wasm `Instruction`s using a stack of active
/// control labels (guaranteeing exact `br` depths) and an operation emitter callback.
pub fn emit_structured_cfg<Op>(
    control_flow_graph: &StructuredFunctionCfg<Op>,
    alloc_temp: &mut impl FnMut(ValType) -> u32,
    emit_ops: &mut impl FnMut(&[Op], &mut Vec<Instruction>),
    output_instructions: &mut Vec<Instruction>,
) {
    let mut label_stack: Vec<CfgLabelId> = Vec::new();
    emit_node(
        control_flow_graph,
        control_flow_graph.root,
        &mut label_stack,
        alloc_temp,
        emit_ops,
        output_instructions,
    );
}

fn br_depth(label_stack: &[CfgLabelId], target: CfgLabelId) -> u32 {
    label_stack
        .iter()
        .rev()
        .position(|&lbl| lbl == target)
        .expect("branch target label must be in active control stack") as u32
}

/// Match the comparison chain's i32 bits, preserving first-match behavior
/// by falling back on duplicate keys. Bound the allocation before filling holes.
struct DenseSwitch {
    base: i32,
    labels: Vec<u32>,
}

impl DenseSwitch {
    fn plan(keys: impl ExactSizeIterator<Item = i64> + Clone) -> Option<Self> {
        let count = keys.len();
        if count < 3 {
            return None;
        }
        let keys = keys.map(|key| key as i32);
        let base = keys.clone().min()?;
        let span = keys.clone().max()?.abs_diff(base) as usize;
        if span >= count.saturating_mul(2) {
            return None;
        }
        let mut labels = vec![NO_INDEX; span + 1];
        for (index, key) in keys.enumerate() {
            let slot = &mut labels[key.abs_diff(base) as usize];
            if *slot != NO_INDEX {
                return None;
            }
            *slot = index as u32;
        }
        Some(Self { base, labels })
    }

    fn emit(
        mut self,
        default: u32,
        mut depth: impl FnMut(usize) -> u32,
        output_instructions: &mut Vec<Instruction>,
    ) {
        for label in &mut self.labels {
            *label = if *label == NO_INDEX {
                default
            } else {
                depth(*label as usize)
            };
        }
        // Wrapping subtraction maps keys below base to unsigned out-of-range indices.
        if self.base != 0 {
            output_instructions.push(Instruction::I32Const(self.base));
            output_instructions.push(Instruction::I32Sub);
        }
        output_instructions.push(Instruction::BrTable {
            labels: self.labels,
            default,
        });
    }
}

// Edge-specific actions need landing blocks. Evaluate the scrutinee in its
// original control context, then branch out to exactly one action.
fn emit_switch_arms(
    table: Option<DenseSwitch>,
    keys: impl ExactSizeIterator<Item = i64>,
    scratch: u32,
    output_instructions: &mut Vec<Instruction>,
    mut arm: impl FnMut(usize, u32, &mut Vec<Instruction>),
) {
    output_instructions.push(Instruction::LocalSet(scratch));
    if let Some(table) = table {
        let count = keys.len();
        for _ in 0..=count {
            output_instructions.push(Instruction::Block(BlockType::Empty));
        }
        output_instructions.push(Instruction::LocalGet(scratch));
        table.emit(count as u32, |index| index as u32, output_instructions);
        for index in 0..count {
            output_instructions.push(Instruction::End);
            arm(index, (count - index) as u32, output_instructions);
        }
        output_instructions.push(Instruction::End);
    } else {
        for (index, key) in keys.enumerate() {
            output_instructions.push(Instruction::LocalGet(scratch));
            output_instructions.push(Instruction::I32Const(key as i32));
            output_instructions.push(Instruction::I32Eq);
            output_instructions.push(Instruction::If(BlockType::Empty));
            arm(index, 1, output_instructions);
            output_instructions.push(Instruction::End);
        }
    }
}

fn emit_node<Op>(
    cfg: &StructuredFunctionCfg<Op>,
    node: StructuredNode,
    label_stack: &mut Vec<CfgLabelId>,
    alloc_temp: &mut impl FnMut(ValType) -> u32,
    emit_ops: &mut impl FnMut(&[Op], &mut Vec<Instruction>),
    output_instructions: &mut Vec<Instruction>,
) {
    match node {
        StructuredNode::Seq(items) => {
            for &item in items.slice(&cfg.nodes) {
                emit_node(
                    cfg,
                    item,
                    label_stack,
                    alloc_temp,
                    emit_ops,
                    output_instructions,
                );
            }
        }
        StructuredNode::Block { label, body } => {
            output_instructions.push(Instruction::Block(BlockType::Empty));
            label_stack.push(label);
            for &item in body.slice(&cfg.nodes) {
                emit_node(
                    cfg,
                    item,
                    label_stack,
                    alloc_temp,
                    emit_ops,
                    output_instructions,
                );
            }
            label_stack.pop();
            output_instructions.push(Instruction::End);
        }
        StructuredNode::Loop { label, body } => {
            output_instructions.push(Instruction::Loop(BlockType::Empty));
            label_stack.push(label);
            for &item in body.slice(&cfg.nodes) {
                emit_node(
                    cfg,
                    item,
                    label_stack,
                    alloc_temp,
                    emit_ops,
                    output_instructions,
                );
            }
            label_stack.pop();
            output_instructions.push(Instruction::End);
        }
        StructuredNode::BasicBlockOps(ops) => {
            emit_ops(ops.slice(&cfg.ops), output_instructions);
        }
        StructuredNode::EdgeCopyAndBranch {
            dst_locals,
            src_locals,
            target,
        } => {
            emit_parallel_edge_copies(
                dst_locals.slice(&cfg.dst_locals),
                src_locals.slice(&cfg.src_locals),
                output_instructions,
            );
            if target.0 != usize::MAX {
                output_instructions.push(Instruction::Br(br_depth(label_stack, target)));
            }
        }
        StructuredNode::BranchCond {
            cond_ops,
            then_dst,
            then_src,
            then_target,
            else_dst,
            else_src,
            else_target,
        } => {
            let then_dst_slice = then_dst.slice(&cfg.dst_locals);
            let then_src_slice = then_src.slice(&cfg.src_locals);
            let else_dst_slice = else_dst.slice(&cfg.dst_locals);
            let else_src_slice = else_src.slice(&cfg.src_locals);
            let then_has_copies = then_dst_slice
                .iter()
                .zip(then_src_slice)
                .any(|(&(destination, _), &source)| destination != source);
            let else_has_copies = else_dst_slice
                .iter()
                .zip(else_src_slice)
                .any(|(&(destination, _), &source)| destination != source);
            let then_falls_through = then_target.0 == usize::MAX;
            let else_falls_through = else_target.0 == usize::MAX;

            emit_ops(cond_ops.slice(&cfg.ops), output_instructions);
            if then_falls_through {
                output_instructions.push(Instruction::I32Eqz);
                if !else_has_copies {
                    output_instructions.push(Instruction::BrIf(br_depth(label_stack, else_target)));
                } else {
                    output_instructions.push(Instruction::If(BlockType::Empty));
                    label_stack.push(CfgLabelId(usize::MAX - 1));
                    emit_parallel_edge_copies(else_dst_slice, else_src_slice, output_instructions);
                    output_instructions.push(Instruction::Br(br_depth(label_stack, else_target)));
                    label_stack.pop();
                    output_instructions.push(Instruction::End);
                }
                emit_parallel_edge_copies(then_dst_slice, then_src_slice, output_instructions);
            } else if else_falls_through {
                if !then_has_copies {
                    output_instructions.push(Instruction::BrIf(br_depth(label_stack, then_target)));
                } else {
                    output_instructions.push(Instruction::If(BlockType::Empty));
                    label_stack.push(CfgLabelId(usize::MAX - 1));
                    emit_parallel_edge_copies(then_dst_slice, then_src_slice, output_instructions);
                    output_instructions.push(Instruction::Br(br_depth(label_stack, then_target)));
                    label_stack.pop();
                    output_instructions.push(Instruction::End);
                }
                emit_parallel_edge_copies(else_dst_slice, else_src_slice, output_instructions);
            } else if !then_has_copies {
                output_instructions.push(Instruction::BrIf(br_depth(label_stack, then_target)));
                emit_parallel_edge_copies(else_dst_slice, else_src_slice, output_instructions);
                output_instructions.push(Instruction::Br(br_depth(label_stack, else_target)));
            } else if !else_has_copies {
                output_instructions.push(Instruction::I32Eqz);
                output_instructions.push(Instruction::BrIf(br_depth(label_stack, else_target)));
                emit_parallel_edge_copies(then_dst_slice, then_src_slice, output_instructions);
                output_instructions.push(Instruction::Br(br_depth(label_stack, then_target)));
            } else {
                output_instructions.push(Instruction::If(BlockType::Empty));
                // Push a dummy label so `br_depth` accounts for the enclosing `if` frame's +1 depth.
                label_stack.push(CfgLabelId(usize::MAX - 1));
                emit_parallel_edge_copies(then_dst_slice, then_src_slice, output_instructions);
                output_instructions.push(Instruction::Br(br_depth(label_stack, then_target)));
                output_instructions.push(Instruction::Else);
                emit_parallel_edge_copies(else_dst_slice, else_src_slice, output_instructions);
                output_instructions.push(Instruction::Br(br_depth(label_stack, else_target)));
                label_stack.pop();
                output_instructions.push(Instruction::End);
            }
        }
        StructuredNode::SwitchTable {
            scrutinee_ops,
            cases,
            default_dst,
            default_src,
            default_target,
        } => {
            emit_ops(scrutinee_ops.slice(&cfg.ops), output_instructions);
            let cases = cases.slice(&cfg.switch_cases);
            let keys = cases.iter().map(|case| case.key);
            let table = DenseSwitch::plan(keys.clone());
            if default_dst.is_empty()
                && default_src.is_empty()
                && cases
                    .iter()
                    .all(|case| case.dst_locals.is_empty() && case.src_locals.is_empty())
                && let Some(table) = table
            {
                table.emit(
                    br_depth(label_stack, default_target),
                    |index| br_depth(label_stack, cases[index].target),
                    output_instructions,
                );
                return;
            }
            emit_switch_arms(
                table,
                keys,
                alloc_temp(ValType::I32),
                output_instructions,
                |index, remaining, output_instructions| {
                    let case = cases[index];
                    emit_parallel_edge_copies(
                        case.dst_locals.slice(&cfg.dst_locals),
                        case.src_locals.slice(&cfg.src_locals),
                        output_instructions,
                    );
                    output_instructions.push(Instruction::Br(
                        br_depth(label_stack, case.target) + remaining,
                    ));
                },
            );
            emit_parallel_edge_copies(
                default_dst.slice(&cfg.dst_locals),
                default_src.slice(&cfg.src_locals),
                output_instructions,
            );
            output_instructions.push(Instruction::Br(br_depth(label_stack, default_target)));
        }
        StructuredNode::DispatchLoop {
            dispatch_local,
            blocks,
        } => {
            let blocks = blocks.slice(&cfg.dispatch_arms);
            if blocks.is_empty() {
                return;
            }
            // Start at state 0 (entry block).
            output_instructions.push(Instruction::I32Const(0));
            output_instructions.push(Instruction::LocalSet(dispatch_local));

            // loop $disp
            output_instructions.push(Instruction::Loop(BlockType::Empty));
            let arm_count = blocks.len();
            // Open (n) nested blocks: the default already selects the final state.
            for _ in 0..arm_count {
                output_instructions.push(Instruction::Block(BlockType::Empty));
            }
            output_instructions.push(Instruction::LocalGet(dispatch_local));
            output_instructions.push(Instruction::BrTable {
                labels: (0..(arm_count - 1) as u32).collect(),
                default: (arm_count - 1) as u32,
            });
            for (arm_index, &arm) in blocks.iter().enumerate() {
                output_instructions.push(Instruction::End); // Close block #i
                emit_ops(arm.ops.slice(&cfg.ops), output_instructions);
                // Inside loop, depth to $disp is `(n - 1 - i)` + any `if` nesting!
                let base_loop_depth = (arm_count - 1 - arm_index) as u32;
                match arm.terminator {
                    DispatchTerminator::Goto(edge) => {
                        emit_dispatch_edge_jump(
                            cfg,
                            edge,
                            base_loop_depth,
                            dispatch_local,
                            output_instructions,
                        );
                    }
                    DispatchTerminator::Branch {
                        cond_ops,
                        then_edge,
                        else_edge,
                    } => {
                        emit_ops(cond_ops.slice(&cfg.ops), output_instructions);
                        output_instructions.push(Instruction::If(BlockType::Empty));
                        emit_dispatch_edge_jump(
                            cfg,
                            then_edge,
                            base_loop_depth + 1,
                            dispatch_local,
                            output_instructions,
                        );
                        output_instructions.push(Instruction::Else);
                        emit_dispatch_edge_jump(
                            cfg,
                            else_edge,
                            base_loop_depth + 1,
                            dispatch_local,
                            output_instructions,
                        );
                        output_instructions.push(Instruction::End);
                    }
                    DispatchTerminator::Switch {
                        scrutinee_ops,
                        cases,
                        default_edge,
                    } => {
                        let scrut = alloc_temp(ValType::I32);
                        emit_ops(scrutinee_ops.slice(&cfg.ops), output_instructions);
                        let cases = cases.slice(&cfg.dispatch_cases);
                        let keys = cases.iter().map(|case| case.0);
                        emit_switch_arms(
                            DenseSwitch::plan(keys.clone()),
                            keys,
                            scrut,
                            output_instructions,
                            |index, remaining, output_instructions| {
                                emit_dispatch_edge_jump(
                                    cfg,
                                    cases[index].1,
                                    base_loop_depth + remaining,
                                    dispatch_local,
                                    output_instructions,
                                );
                            },
                        );
                        emit_dispatch_edge_jump(
                            cfg,
                            default_edge,
                            base_loop_depth,
                            dispatch_local,
                            output_instructions,
                        );
                    }
                    DispatchTerminator::Terminal(ops) => {
                        emit_ops(ops.slice(&cfg.ops), output_instructions);
                    }
                }
            }
            output_instructions.push(Instruction::End); // Close loop $disp
        }
    }
}

fn emit_dispatch_edge_jump<Op>(
    cfg: &StructuredFunctionCfg<Op>,
    edge: DispatchEdge,
    loop_depth: u32,
    dispatch_local: u32,
    output_instructions: &mut Vec<Instruction>,
) {
    let destination = cfg
        .block_params
        .get(&edge.target)
        .copied()
        .unwrap_or(SliceRange::EMPTY)
        .slice(&cfg.dst_locals);
    emit_parallel_edge_copies(
        destination,
        edge.arg_locals.slice(&cfg.src_locals),
        output_instructions,
    );
    let next_state = cfg.block_state_ids[&edge.target];
    output_instructions.push(Instruction::I32Const(next_state as i32));
    output_instructions.push(Instruction::LocalSet(dispatch_local));
    output_instructions.push(Instruction::Br(loop_depth));
}

fn find_leftmost_position(parent: &mut [u32], mut node: u32) -> u32 {
    let mut root = node;
    while parent[root as usize] != root {
        root = parent[root as usize];
    }
    while parent[node as usize] != root {
        let next = parent[node as usize];
        parent[node as usize] = root;
        node = next;
    }
    root
}

fn merge_half_open_into_leftmost(parent: &mut [u32], start_pos: u32, close_pos: u32) {
    if start_pos >= close_pos {
        return;
    }
    let target = find_leftmost_position(parent, start_pos);
    let mut current = find_leftmost_position(parent, close_pos);
    while current > target {
        parent[current as usize] = target;
        current = find_leftmost_position(parent, current - 1);
    }
}

/// Resolves all loop/forward and forward/forward interval crossings in a single
/// left-to-right sweep by right endpoint (`O(N * alpha(N))`).
///
/// Mirrors `resolve_forward_span_crossings_dsu` in `cfg_stackifier.omg`.
fn resolve_forward_span_crossings(
    n_order: usize,
    loops: &[(usize, usize)],
    fwd_spans: &mut [(usize, usize)],
) {
    if n_order == 0 || fwd_spans.is_empty() {
        return;
    }
    let mut loop_min_start = vec![NO_INDEX; n_order];
    for &(l_start, l_end) in loops {
        let l_start_u32 = u32::try_from(l_start).expect("loop start fits u32");
        if l_end < n_order && l_start_u32 < loop_min_start[l_end] {
            loop_min_start[l_end] = l_start_u32;
        }
    }
    let mut parent: Vec<u32> = (0..u32::try_from(n_order).expect("RPO count fits u32")).collect();
    let mut span_cursor = 0usize;
    for (close_pos, &min_loop_start) in loop_min_start.iter().enumerate() {
        let mut merge_start = min_loop_start;
        if span_cursor < fwd_spans.len() && fwd_spans[span_cursor].0 == close_pos + 1 {
            let open_pos = u32::try_from(fwd_spans[span_cursor].1).expect("open pos fits u32");
            let settled_open = find_leftmost_position(&mut parent, open_pos);
            fwd_spans[span_cursor].1 = settled_open as usize;
            if settled_open < merge_start {
                merge_start = settled_open;
            }
            span_cursor += 1;
        }
        let close_pos_u32 = close_pos as u32;
        if merge_start < close_pos_u32 {
            merge_half_open_into_leftmost(&mut parent, merge_start, close_pos_u32);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn goto_edge(target: usize) -> CfgEdge {
        CfgEdge {
            target: CfgBlockId(target),
            arg_locals: Vec::new(),
        }
    }

    #[test]
    fn structure_cfg_uses_stackifier_for_reducible_loop_and_diamond() {
        // 0 -> 1 (loop header) -> {2 (body -> 1), 3 (exit)}
        let blocks: Vec<CfgBlock<Instruction>> = vec![
            CfgBlock {
                id: CfgBlockId(0),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Goto(goto_edge(1)),
            },
            CfgBlock {
                id: CfgBlockId(1),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(1)],
                    then_edge: goto_edge(2),
                    else_edge: goto_edge(3),
                },
            },
            CfgBlock {
                id: CfgBlockId(2),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Goto(goto_edge(1)),
            },
            CfgBlock {
                id: CfgBlockId(3),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Terminal(vec![Instruction::Return]),
            },
        ];

        let mut next_local = 0u32;
        let structured = structure_cfg(&blocks, CfgBlockId(0), &mut |_| {
            let local = next_local;
            next_local += 1;
            local
        });
        assert_eq!(structured.strategy, StructuringStrategy::Stackifier);
        let mut emitted = Vec::new();
        emit_structured_cfg(
            &structured,
            &mut |_| {
                let local = next_local;
                next_local += 1;
                local
            },
            &mut |ops, out| out.extend(ops.iter().cloned()),
            &mut emitted,
        );
        assert!(emitted.contains(&Instruction::Loop(BlockType::Empty)));
        assert!(emitted.contains(&Instruction::Return));
    }

    #[test]
    fn structure_cfg_detects_irreducible_multi_entry_scc() {
        // 0 -> {1, 2}; 1 -> {2, 3}; 2 -> {1, 3}; 3 -> return (SCC {1, 2} has two external entries).
        let blocks: Vec<CfgBlock<Instruction>> = vec![
            CfgBlock {
                id: CfgBlockId(0),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(1)],
                    then_edge: goto_edge(1),
                    else_edge: goto_edge(2),
                },
            },
            CfgBlock {
                id: CfgBlockId(1),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(0)],
                    then_edge: goto_edge(2),
                    else_edge: goto_edge(3),
                },
            },
            CfgBlock {
                id: CfgBlockId(2),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(0)],
                    then_edge: goto_edge(1),
                    else_edge: goto_edge(3),
                },
            },
            CfgBlock {
                id: CfgBlockId(3),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Terminal(vec![Instruction::Return]),
            },
        ];

        let mut next_local = 0u32;
        let structured = structure_cfg(&blocks, CfgBlockId(0), &mut |_| {
            let local = next_local;
            next_local += 1;
            local
        });
        assert_eq!(
            structured.strategy,
            StructuringStrategy::IrreducibleDispatch
        );
    }

    #[test]
    fn parallel_edge_copies_snapshot_cycles_fanout_and_elide_identity() {
        let destination = [
            (0, ValType::I32),
            (1, ValType::I32),
            (2, ValType::I32),
            (3, ValType::I32),
        ];
        let mut out = Vec::new();
        emit_parallel_edge_copies(&destination, &[1, 0, 2, 0], &mut out);
        assert_eq!(
            out,
            [
                Instruction::LocalGet(1),
                Instruction::LocalGet(0),
                Instruction::LocalGet(0),
                Instruction::LocalSet(3),
                Instruction::LocalSet(1),
                Instruction::LocalSet(0),
            ]
        );
    }

    #[test]
    fn forward_span_crossings_dsu_matches_naive_fixpoint() {
        fn naive_resolve(
            loops: &[(usize, usize)],
            fwd_spans: &[(usize, usize)],
        ) -> Vec<(usize, usize)> {
            let mut settled = fwd_spans.to_vec();
            let mut updated = vec![0usize; settled.len()];
            loop {
                let mut changed = false;
                for (span_index, &(k_pos, open_pos)) in settled.iter().enumerate() {
                    let close_pos = k_pos - 1;
                    let mut new_open = open_pos;
                    for &(l_start, l_end) in loops {
                        if l_start < new_open && new_open <= l_end && l_end < close_pos {
                            new_open = l_start;
                        }
                    }
                    for &(k2, o2) in &settled {
                        let c2 = k2 - 1;
                        if o2 < new_open && new_open <= c2 && c2 < close_pos {
                            new_open = o2;
                        }
                    }
                    updated[span_index] = new_open;
                    if new_open != open_pos {
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
                for (span_index, (_, open_pos)) in settled.iter_mut().enumerate() {
                    *open_pos = updated[span_index];
                }
            }
            settled
        }

        // Case 1: touching endpoints, nested loops sharing `l_end`, 1-block span, and crossing chains.
        let n_order = 10;
        let loops = vec![(1, 4), (2, 4), (5, 7)];
        let initial_spans = vec![(2, 0), (5, 3), (6, 4), (7, 6), (9, 6)];
        let expected = naive_resolve(&loops, &initial_spans);
        let mut actual = initial_spans;
        resolve_forward_span_crossings(n_order, &loops, &mut actual);
        assert_eq!(actual, expected);

        // Case 2: 64-step transitive crossing chain across alternating forward spans and loops.
        let chain_n = 70;
        let mut chain_loops = Vec::new();
        let mut chain_spans = Vec::new();
        for pos in 1usize..65 {
            if pos % 5 == 0 {
                chain_loops.push((pos - 2, pos));
            }
            chain_spans.push((pos + 1, pos.saturating_sub(1)));
        }
        let chain_expected = naive_resolve(&chain_loops, &chain_spans);
        let mut chain_actual = chain_spans;
        resolve_forward_span_crossings(chain_n, &chain_loops, &mut chain_actual);
        assert_eq!(chain_actual, chain_expected);
    }

    #[test]
    fn structure_cfg_keeps_nested_sibling_loops_in_stackifier_without_dispatch() {
        // Outer loop `0 -> 1` containing two sequential inner loops (`2 <-> 3` and `4 <-> 5`)
        // that share an outer-loop continuation `6 -> 1` and exit `7`.
        let blocks: Vec<CfgBlock<Instruction>> = vec![
            CfgBlock {
                id: CfgBlockId(0),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Goto(goto_edge(1)),
            },
            CfgBlock {
                id: CfgBlockId(1),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(1)],
                    then_edge: goto_edge(2),
                    else_edge: goto_edge(7),
                },
            },
            CfgBlock {
                id: CfgBlockId(2),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(1)],
                    then_edge: goto_edge(3),
                    else_edge: goto_edge(6),
                },
            },
            CfgBlock {
                id: CfgBlockId(3),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(1)],
                    then_edge: goto_edge(4),
                    else_edge: goto_edge(2),
                },
            },
            CfgBlock {
                id: CfgBlockId(4),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(1)],
                    then_edge: goto_edge(5),
                    else_edge: goto_edge(6),
                },
            },
            CfgBlock {
                id: CfgBlockId(5),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Branch {
                    cond_ops: vec![Instruction::I32Const(1)],
                    then_edge: goto_edge(4),
                    else_edge: goto_edge(6),
                },
            },
            CfgBlock {
                id: CfgBlockId(6),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Goto(goto_edge(1)),
            },
            CfgBlock {
                id: CfgBlockId(7),
                param_locals: Vec::new(),
                ops: Vec::new(),
                terminator: CfgTerminator::Terminal(vec![Instruction::Return]),
            },
        ];

        let mut next_local = 0u32;
        let structured = structure_cfg(&blocks, CfgBlockId(0), &mut |_| {
            let local = next_local;
            next_local += 1;
            local
        });
        assert_eq!(structured.strategy, StructuringStrategy::Stackifier);

        let mut emitted = Vec::new();
        emit_structured_cfg(
            &structured,
            &mut |_| {
                let local = next_local;
                next_local += 1;
                local
            },
            &mut |ops, out| out.extend_from_slice(ops),
            &mut emitted,
        );
        assert!(
            !emitted
                .iter()
                .any(|instruction| matches!(instruction, Instruction::BrTable { .. })),
            "reducible nested sibling loops should not fall back to br_table dispatch"
        );
        assert!(
            emitted
                .iter()
                .any(|instruction| matches!(instruction, Instruction::BrIf(_))),
            "copy-free conditional branches should emit br_if"
        );
    }
}
