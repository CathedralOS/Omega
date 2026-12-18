//! Deterministic CFG structuring for WebAssembly (`Stackifier` + `$dispatch` fallback).
//!
//! Converts an arbitrary `AbstractFunction` basic-block CFG into a strictly nested
//! WebAssembly structured control tree (`block` / `loop` / `if` / `br` / `br_if` /
//! `br_table`), assigning Wasm locals for `BlockParameter`s with parallel assignment
//! through the operand stack. Irreducible SCCs fall back cleanly to a `$dispatch` state variable +
//! `loop { block ... br_table }` dispatcher without code duplication.

use crate::wasm::codec::{BlockType, Instruction, ValType};
use crate::wasm::id_table::FlatIdMap;

const NO_INDEX: u32 = u32::MAX;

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
    pub param_locals: Vec<(u32, ValType)>,
    pub ops: Vec<Op>,
    pub terminator: CfgTerminator<Op>,
}

/// Structured WebAssembly control tree emitted from a `CfgBlock` graph.
#[derive(Debug, Clone)]
pub enum StructuredNode<Op> {
    Seq(Vec<StructuredNode<Op>>),
    Block {
        label: CfgLabelId,
        body: Vec<StructuredNode<Op>>,
    },
    Loop {
        label: CfgLabelId,
        body: Vec<StructuredNode<Op>>,
    },
    BasicBlockOps(Vec<Op>),
    EdgeCopyAndBranch {
        dst_locals: Vec<(u32, ValType)>,
        src_locals: Vec<u32>,
        target: CfgLabelId,
    },
    BranchCond {
        cond_ops: Vec<Op>,
        then_dst: Vec<(u32, ValType)>,
        then_src: Vec<u32>,
        then_target: CfgLabelId,
        else_dst: Vec<(u32, ValType)>,
        else_src: Vec<u32>,
        else_target: CfgLabelId,
    },
    SwitchTable {
        scrutinee_ops: Vec<Op>,
        cases: Vec<(i64, Vec<(u32, ValType)>, Vec<u32>, CfgLabelId)>,
        default_dst: Vec<(u32, ValType)>,
        default_src: Vec<u32>,
        default_target: CfgLabelId,
    },
    DispatchLoop {
        dispatch_local: u32,
        blocks: Vec<DispatchArm<Op>>,
    },
}

#[derive(Debug, Clone)]
pub struct DispatchArm<Op> {
    pub state_id: u32,
    pub ops: Vec<Op>,
    pub terminator: CfgTerminator<Op>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StructuringStrategy {
    Stackifier,
    IrreducibleDispatch,
}

pub struct StructuredFunctionCfg<Op> {
    pub strategy: StructuringStrategy,
    pub root: StructuredNode<Op>,
    /// Mapping from `CfgBlockId` -> dispatch state index when `IrreducibleDispatch` is used.
    pub(crate) block_state_ids: FlatIdMap<CfgBlockId, u32>,
    /// Param locals per block id for copy resolution inside `DispatchLoop`.
    pub(crate) block_params: FlatIdMap<CfgBlockId, Vec<(u32, ValType)>>,
}

/// Structures a CFG rooted at `entry_id` using Stackifier if reducible or `$dispatch` fallback
/// if a loop has multiple entry points, including a loop nested inside a single SCC.
pub fn structure_cfg<Op: Clone>(
    blocks: &[CfgBlock<Op>],
    entry_id: CfgBlockId,
    alloc_local: &mut impl FnMut(ValType) -> u32,
) -> StructuredFunctionCfg<Op> {
    let by_id: FlatIdMap<CfgBlockId, usize> =
        blocks.iter().enumerate().map(|(i, b)| (b.id, i)).collect();

    // 1. Collect reachable blocks from entry_id.
    let reachable = compute_reachable(blocks, &by_id, entry_id);
    // 2. Compute Tarjan SCCs on reachable subgraph directly into `scc_of` + `scc_sizes`.
    let sccs = compute_tarjan_sccs(blocks, &by_id, &reachable);
    // 3. A multi-entry SCC can use dispatch immediately. Inner loops
    //    still need their own entry check during backedge discovery.
    let mut dispatch =
        || build_dispatch_fallback(blocks, &by_id, entry_id, &reachable, alloc_local);
    if check_any_scc_irreducible(blocks, &by_id, &reachable, &sccs) {
        return dispatch();
    }

    // 4. Compute natural-loop-contiguous RPO order.
    let order = compute_loop_aware_rpo(blocks, &by_id, entry_id, &reachable, &sccs.scc_of);
    if order.is_empty() {
        return StructuredFunctionCfg {
            strategy: StructuringStrategy::Stackifier,
            root: StructuredNode::Seq(Vec::new()),
            block_state_ids: FlatIdMap::new(),
            block_params: FlatIdMap::new(),
        };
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
                    let cur = loop_headers[v_pos];
                    loop_headers[v_pos] = if cur == NO_INDEX {
                        max_u32
                    } else {
                        cur.max(max_u32)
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
                    // Check if strictly immediate unobstructed unconditional fallthrough:
                    let is_direct_goto_fallthrough =
                        matches!(u_blk.terminator, CfgTerminator::Goto(_)) && k_pos == u_pos + 1;
                    if !is_direct_goto_fallthrough {
                        let cur = fwd_open[k_pos];
                        fwd_open[k_pos] = if cur == NO_INDEX {
                            u_pos_u32
                        } else {
                            cur.min(u_pos_u32)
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
    let scope_open_cmp = |a: &(usize, usize, bool, ScopeKind),
                          b: &(usize, usize, bool, ScopeKind)| {
        a.0.cmp(&b.0).then(b.1.cmp(&a.1)).then(a.2.cmp(&b.2))
    };
    if scope_opens.len() > 1
        && !scope_opens.is_sorted_by(|a, b| scope_open_cmp(a, b) != std::cmp::Ordering::Greater)
    {
        scope_opens.sort_unstable_by(scope_open_cmp);
    }

    struct OpenContainer<Op> {
        kind: ScopeKind,
        nodes: Vec<StructuredNode<Op>>,
    }

    let mut stack: Vec<OpenContainer<Op>> = vec![OpenContainer {
        kind: ScopeKind::Forward {
            target_pos: n_order,
            label: CfgLabelId(usize::MAX),
        },
        nodes: Vec::new(),
    }];

    let mut open_cursor = 0usize;
    for (pos, &bid) in order.iter().enumerate() {
        while open_cursor < scope_opens.len() && scope_opens[open_cursor].0 == pos {
            stack.push(OpenContainer {
                kind: scope_opens[open_cursor].3,
                nodes: Vec::new(),
            });
            open_cursor += 1;
        }

        let blk = &blocks[by_id[&bid]];
        let body_mut = &mut stack.last_mut().unwrap().nodes;
        if !blk.ops.is_empty() {
            body_mut.push(StructuredNode::BasicBlockOps(blk.ops.clone()));
        }

        let resolve_edge = |edge: &CfgEdge| -> (Vec<(u32, ValType)>, Vec<u32>, Option<CfgLabelId>) {
            let target_idx = by_id[&edge.target];
            let dst = blocks[target_idx].param_locals.clone();
            let raw_target_pos = rpo_pos_by_idx[target_idx];
            assert_ne!(
                raw_target_pos, NO_INDEX,
                "reachable edge target must have RPO pos"
            );
            let target_pos = raw_target_pos as usize;
            if target_pos <= pos {
                // Backedge -> branch to Loop header label
                let lbl = loop_labels[target_pos];
                assert_ne!(lbl, NO_INDEX, "backedge target has loop label");
                (dst, edge.arg_locals.clone(), Some(CfgLabelId(lbl as usize)))
            } else if target_pos == pos + 1 && matches!(blk.terminator, CfgTerminator::Goto(_)) {
                // Immediate fallthrough -> just copy params, no `br` needed!
                (dst, edge.arg_locals.clone(), None)
            } else {
                // Forward branch -> branch to ForwardBlock label closing right before target_pos
                let lbl = fwd_labels[target_pos];
                assert_ne!(lbl, NO_INDEX, "forward edge target has block label");
                (dst, edge.arg_locals.clone(), Some(CfgLabelId(lbl as usize)))
            }
        };

        match &blk.terminator {
            CfgTerminator::Goto(edge) => {
                let (dst, src, maybe_lbl) = resolve_edge(edge);
                if let Some(lbl) = maybe_lbl {
                    body_mut.push(StructuredNode::EdgeCopyAndBranch {
                        dst_locals: dst,
                        src_locals: src,
                        target: lbl,
                    });
                } else if !dst.is_empty() {
                    // Fallthrough copy without branch
                    body_mut.push(StructuredNode::EdgeCopyAndBranch {
                        dst_locals: dst,
                        src_locals: src,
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
                body_mut.push(StructuredNode::BranchCond {
                    cond_ops: cond_ops.clone(),
                    then_dst: tdst,
                    then_src: tsrc,
                    then_target: tlbl.expect("branch edge always has label"),
                    else_dst: edst,
                    else_src: esrc,
                    else_target: elbl.expect("branch edge always has label"),
                });
            }
            CfgTerminator::Switch {
                scrutinee_ops,
                cases,
                default_edge,
            } => {
                let mut resolved_cases = Vec::with_capacity(cases.len());
                for (val, edge) in cases {
                    let (dst, src, lbl) = resolve_edge(edge);
                    resolved_cases.push((*val, dst, src, lbl.expect("switch edge has label")));
                }
                let (ddst, dsrc, dlbl) = resolve_edge(default_edge);
                body_mut.push(StructuredNode::SwitchTable {
                    scrutinee_ops: scrutinee_ops.clone(),
                    cases: resolved_cases,
                    default_dst: ddst,
                    default_src: dsrc,
                    default_target: dlbl.expect("switch default has label"),
                });
            }
            CfgTerminator::Terminal(ops) => {
                if !ops.is_empty() {
                    body_mut.push(StructuredNode::BasicBlockOps(ops.clone()));
                }
            }
        }

        // Close any containers ending after `pos`.
        loop {
            let should_close = match stack.last().unwrap().kind {
                ScopeKind::Forward { target_pos, .. } => {
                    target_pos == pos + 1 && target_pos < order.len()
                }
                ScopeKind::Loop { end_pos, .. } => end_pos == pos,
            };
            if !should_close {
                break;
            }
            let closed = stack.pop().unwrap();
            let node = match closed.kind {
                ScopeKind::Forward { label, .. } => StructuredNode::Block {
                    label,
                    body: closed.nodes,
                },
                ScopeKind::Loop { label, .. } => StructuredNode::Loop {
                    label,
                    body: closed.nodes,
                },
            };
            stack.last_mut().unwrap().nodes.push(node);
        }
    }

    assert_eq!(stack.len(), 1, "unclosed Stackifier control frames remain");
    let root_nodes = stack.pop().unwrap().nodes;

    StructuredFunctionCfg {
        strategy: StructuringStrategy::Stackifier,
        root: StructuredNode::Seq(root_nodes),
        block_state_ids: FlatIdMap::new(),
        block_params: FlatIdMap::new(),
    }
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
    for (idx, b) in blocks.iter().enumerate() {
        if b.id != entry_id && reachable[idx] {
            ordered_ids.push(b.id);
        }
    }
    let mut state_ids = FlatIdMap::new();
    for (idx, &id) in ordered_ids.iter().enumerate() {
        state_ids.insert(id, idx as u32);
    }

    let mut arms = Vec::with_capacity(ordered_ids.len());
    let mut block_params = FlatIdMap::new();
    for (idx, &id) in ordered_ids.iter().enumerate() {
        let blk = &blocks[by_id[&id]];
        if !blk.param_locals.is_empty() {
            block_params.insert(id, blk.param_locals.clone());
        }
        arms.push(DispatchArm {
            state_id: idx as u32,
            ops: blk.ops.clone(),
            terminator: blk.terminator.clone(),
        });
    }

    StructuredFunctionCfg {
        strategy: StructuringStrategy::IrreducibleDispatch,
        root: StructuredNode::DispatchLoop {
            dispatch_local,
            blocks: arms,
        },
        block_state_ids: state_ids,
        block_params,
    }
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
    while let Some(idx) = work.pop() {
        for_each_terminator_succ(&blocks[idx].terminator, |succ| {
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

struct TarjanSccs {
    scc_of: Vec<u32>,
    scc_sizes: Vec<u32>,
    has_nontrivial_scc: bool,
}

fn compute_tarjan_sccs<Op>(
    blocks: &[CfgBlock<Op>],
    by_id: &FlatIdMap<CfgBlockId, usize>,
    reachable: &[bool],
) -> TarjanSccs {
    struct Tarjan {
        index: u32,
        indices: Vec<u32>,
        lowlink: Vec<u32>,
        on_stack: Vec<bool>,
        stack: Vec<u32>,
        scc_of: Vec<u32>,
        scc_sizes: Vec<u32>,
        has_nontrivial_scc: bool,
    }

    fn strongconnect<Op>(
        v_idx: usize,
        blocks: &[CfgBlock<Op>],
        by_id: &FlatIdMap<CfgBlockId, usize>,
        reachable: &[bool],
        st: &mut Tarjan,
    ) {
        let dfs_idx = st.index;
        st.indices[v_idx] = dfs_idx;
        st.lowlink[v_idx] = dfs_idx;
        st.index += 1;
        st.stack
            .push(u32::try_from(v_idx).expect("block index fits u32"));
        st.on_stack[v_idx] = true;

        for_each_terminator_succ(&blocks[v_idx].terminator, |w| {
            let Some(&w_idx) = by_id.get(&w) else {
                return;
            };
            if !reachable[w_idx] {
                return;
            }
            if st.indices[w_idx] == NO_INDEX {
                strongconnect(w_idx, blocks, by_id, reachable, st);
                if st.lowlink[w_idx] < st.lowlink[v_idx] {
                    st.lowlink[v_idx] = st.lowlink[w_idx];
                }
            } else if st.on_stack[w_idx] && st.indices[w_idx] < st.lowlink[v_idx] {
                st.lowlink[v_idx] = st.indices[w_idx];
            }
        });

        if st.lowlink[v_idx] == st.indices[v_idx] {
            let scc_id = u32::try_from(st.scc_sizes.len()).expect("SCC id fits u32");
            let mut scc_size = 0u32;
            loop {
                let w_idx = st.stack.pop().unwrap() as usize;
                st.on_stack[w_idx] = false;
                st.scc_of[w_idx] = scc_id;
                scc_size += 1;
                if w_idx == v_idx {
                    break;
                }
            }
            if scc_size > 1 {
                st.has_nontrivial_scc = true;
            }
            st.scc_sizes.push(scc_size);
        }
    }

    let n = blocks.len();
    let mut st = Tarjan {
        index: 0,
        indices: vec![NO_INDEX; n],
        lowlink: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        scc_of: vec![0; n],
        scc_sizes: Vec::new(),
        has_nontrivial_scc: false,
    };
    for block_index in 0..n {
        if reachable[block_index] && st.indices[block_index] == NO_INDEX {
            strongconnect(block_index, blocks, by_id, reachable, &mut st);
        }
    }
    TarjanSccs {
        scc_of: st.scc_of,
        scc_sizes: st.scc_sizes,
        has_nontrivial_scc: st.has_nontrivial_scc,
    }
}

fn check_any_scc_irreducible<Op>(
    blocks: &[CfgBlock<Op>],
    by_id: &FlatIdMap<CfgBlockId, usize>,
    reachable: &[bool],
    sccs: &TarjanSccs,
) -> bool {
    if !sccs.has_nontrivial_scc {
        return false;
    }
    let mut first_entry_of_scc: Vec<u32> = vec![NO_INDEX; sccs.scc_sizes.len()];
    let mut irreducible = false;
    for (u_idx, blk) in blocks.iter().enumerate() {
        if !reachable[u_idx] {
            continue;
        }
        let u_scc = sccs.scc_of[u_idx];
        for_each_terminator_succ(&blk.terminator, |succ| {
            if irreducible {
                return;
            }
            if let Some(&s_idx) = by_id.get(&succ) {
                let target_scc = sccs.scc_of[s_idx];
                if target_scc != u_scc && sccs.scc_sizes[target_scc as usize] > 1 {
                    let s_idx_u32 = u32::try_from(s_idx).expect("block index fits u32");
                    let prev_entry = first_entry_of_scc[target_scc as usize];
                    if prev_entry == NO_INDEX {
                        first_entry_of_scc[target_scc as usize] = s_idx_u32;
                    } else if prev_entry != s_idx_u32 {
                        irreducible = true;
                    }
                }
            }
        });
        if irreducible {
            return true;
        }
    }
    false
}

fn compute_loop_aware_rpo<Op>(
    blocks: &[CfgBlock<Op>],
    by_id: &FlatIdMap<CfgBlockId, usize>,
    entry_id: CfgBlockId,
    reachable: &[bool],
    scc_of: &[u32],
) -> Vec<CfgBlockId> {
    let n = blocks.len();
    let mut visited = vec![false; n];
    let mut postorder = Vec::with_capacity(n);

    fn dfs<Op>(
        u_idx: usize,
        blocks: &[CfgBlock<Op>],
        by_id: &FlatIdMap<CfgBlockId, usize>,
        reachable: &[bool],
        scc_of: &[u32],
        visited: &mut [bool],
        postorder: &mut Vec<CfgBlockId>,
    ) {
        if visited[u_idx] {
            return;
        }
        visited[u_idx] = true;
        let u_scc = scc_of[u_idx];
        // In postorder DFS, children visited LAST end up EARLIEST in reverse postorder (RPO).
        // Visit *exiting* successors FIRST (so they end up LATER in RPO), and *same-SCC*
        // successors SECOND (so loop body comes BEFORE loop exits in RPO).
        for_each_terminator_succ(&blocks[u_idx].terminator, |succ| {
            if let Some(&s_idx) = by_id.get(&succ)
                && reachable[s_idx]
                && scc_of[s_idx] != u_scc
            {
                dfs(s_idx, blocks, by_id, reachable, scc_of, visited, postorder);
            }
        });
        for_each_terminator_succ(&blocks[u_idx].terminator, |succ| {
            if let Some(&s_idx) = by_id.get(&succ)
                && reachable[s_idx]
                && scc_of[s_idx] == u_scc
            {
                dfs(s_idx, blocks, by_id, reachable, scc_of, visited, postorder);
            }
        });
        postorder.push(blocks[u_idx].id);
    }

    if let Some(&entry_idx) = by_id.get(&entry_id) {
        dfs(
            entry_idx,
            blocks,
            by_id,
            reachable,
            scc_of,
            &mut visited,
            &mut postorder,
        );
    }
    postorder.reverse();
    postorder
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
    rpo_pos_by_idx: &[u32],
    order: &[CfgBlockId],
) -> RpoPredecessors {
    let n_order = order.len();
    let mut pred_counts = vec![0usize; n_order];
    let mut raw_edges: Vec<(usize, usize)> = Vec::new();
    for (u_pos, &u_id) in order.iter().enumerate() {
        for_each_terminator_succ(&blocks[by_id[&u_id]].terminator, |succ| {
            if let Some(&s_idx) = by_id.get(&succ)
                && rpo_pos_by_idx[s_idx] != NO_INDEX
            {
                let v_pos = rpo_pos_by_idx[s_idx] as usize;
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
    preds: &RpoPredecessors,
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
        for &pred_pos in preds.preds_of(cur_pos) {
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
    dst_locals: &[(u32, ValType)],
    src_locals: &[u32],
    out: &mut Vec<Instruction>,
) {
    assert_eq!(dst_locals.len(), src_locals.len());
    let moves = dst_locals
        .iter()
        .zip(src_locals)
        .filter_map(|(&(dst, _), &src)| (dst != src).then_some((dst, src)));
    out.extend(moves.clone().map(|(_, src)| Instruction::LocalGet(src)));
    out.extend(moves.rev().map(|(dst, _)| Instruction::LocalSet(dst)));
}

/// Lowers a `StructuredFunctionCfg` directly into Wasm `Instruction`s using a stack of active
/// control labels (guaranteeing exact `br` depths) and an operation emitter callback.
pub fn emit_structured_cfg<Op>(
    cfg: &StructuredFunctionCfg<Op>,
    alloc_temp: &mut impl FnMut(ValType) -> u32,
    emit_ops: &mut impl FnMut(&[Op], &mut Vec<Instruction>),
    out: &mut Vec<Instruction>,
) {
    let mut label_stack: Vec<CfgLabelId> = Vec::new();
    emit_node(
        &cfg.root,
        &cfg.block_state_ids,
        &cfg.block_params,
        &mut label_stack,
        alloc_temp,
        emit_ops,
        out,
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
        out: &mut Vec<Instruction>,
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
            out.push(Instruction::I32Const(self.base));
            out.push(Instruction::I32Sub);
        }
        out.push(Instruction::BrTable {
            labels: self.labels,
            default,
        });
    }

    // Edge-specific actions need landing blocks. Evaluate the scrutinee in
    // its original control context, then branch out to exactly one action.
    fn emit_arms(
        self,
        count: usize,
        scratch: u32,
        out: &mut Vec<Instruction>,
        mut arm: impl FnMut(usize, u32, &mut Vec<Instruction>),
    ) {
        out.push(Instruction::LocalSet(scratch));
        for _ in 0..=count {
            out.push(Instruction::Block(BlockType::Empty));
        }
        out.push(Instruction::LocalGet(scratch));
        self.emit(count as u32, |index| index as u32, out);
        for index in 0..count {
            out.push(Instruction::End);
            arm(index, (count - index) as u32, out);
        }
        out.push(Instruction::End);
    }
}

fn emit_node<Op>(
    node: &StructuredNode<Op>,
    state_ids: &FlatIdMap<CfgBlockId, u32>,
    block_params: &FlatIdMap<CfgBlockId, Vec<(u32, ValType)>>,
    label_stack: &mut Vec<CfgLabelId>,
    alloc_temp: &mut impl FnMut(ValType) -> u32,
    emit_ops: &mut impl FnMut(&[Op], &mut Vec<Instruction>),
    out: &mut Vec<Instruction>,
) {
    match node {
        StructuredNode::Seq(items) => {
            for item in items {
                emit_node(
                    item,
                    state_ids,
                    block_params,
                    label_stack,
                    alloc_temp,
                    emit_ops,
                    out,
                );
            }
        }
        StructuredNode::Block { label, body } => {
            out.push(Instruction::Block(BlockType::Empty));
            label_stack.push(*label);
            for item in body {
                emit_node(
                    item,
                    state_ids,
                    block_params,
                    label_stack,
                    alloc_temp,
                    emit_ops,
                    out,
                );
            }
            label_stack.pop();
            out.push(Instruction::End);
        }
        StructuredNode::Loop { label, body } => {
            out.push(Instruction::Loop(BlockType::Empty));
            label_stack.push(*label);
            for item in body {
                emit_node(
                    item,
                    state_ids,
                    block_params,
                    label_stack,
                    alloc_temp,
                    emit_ops,
                    out,
                );
            }
            label_stack.pop();
            out.push(Instruction::End);
        }
        StructuredNode::BasicBlockOps(ops) => {
            emit_ops(ops, out);
        }
        StructuredNode::EdgeCopyAndBranch {
            dst_locals,
            src_locals,
            target,
        } => {
            emit_parallel_edge_copies(dst_locals, src_locals, out);
            if target.0 != usize::MAX {
                out.push(Instruction::Br(br_depth(label_stack, *target)));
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
            emit_ops(cond_ops, out);
            out.push(Instruction::If(BlockType::Empty));
            label_stack.push(CfgLabelId(usize::MAX - 1));
            emit_parallel_edge_copies(then_dst, then_src, out);
            out.push(Instruction::Br(br_depth(label_stack, *then_target)));
            out.push(Instruction::Else);
            emit_parallel_edge_copies(else_dst, else_src, out);
            out.push(Instruction::Br(br_depth(label_stack, *else_target)));
            label_stack.pop();
            out.push(Instruction::End);
        }
        StructuredNode::SwitchTable {
            scrutinee_ops,
            cases,
            default_dst,
            default_src,
            default_target,
        } => {
            emit_ops(scrutinee_ops, out);
            if let Some(table) = DenseSwitch::plan(cases.iter().map(|case| case.0)) {
                if default_dst.is_empty()
                    && default_src.is_empty()
                    && cases.iter().all(|(_, destinations, sources, _)| {
                        destinations.is_empty() && sources.is_empty()
                    })
                {
                    table.emit(
                        br_depth(label_stack, *default_target),
                        |index| br_depth(label_stack, cases[index].3),
                        out,
                    );
                    return;
                }
                table.emit_arms(
                    cases.len(),
                    alloc_temp(ValType::I32),
                    out,
                    |index, remaining, out| {
                        let (_, destinations, sources, target) = &cases[index];
                        emit_parallel_edge_copies(destinations, sources, out);
                        out.push(Instruction::Br(br_depth(label_stack, *target) + remaining));
                    },
                );
            } else {
                let scrut_local = alloc_temp(ValType::I32);
                out.push(Instruction::LocalSet(scrut_local));
                for (val, dst, src, target) in cases {
                    out.push(Instruction::LocalGet(scrut_local));
                    out.push(Instruction::I32Const(*val as i32));
                    out.push(Instruction::I32Eq);
                    out.push(Instruction::If(BlockType::Empty));
                    label_stack.push(CfgLabelId(usize::MAX - 1));
                    emit_parallel_edge_copies(dst, src, out);
                    out.push(Instruction::Br(br_depth(label_stack, *target)));
                    label_stack.pop();
                    out.push(Instruction::End);
                }
            }
            emit_parallel_edge_copies(default_dst, default_src, out);
            out.push(Instruction::Br(br_depth(label_stack, *default_target)));
        }
        StructuredNode::DispatchLoop {
            dispatch_local,
            blocks,
        } => {
            if blocks.is_empty() {
                return;
            }
            // Start at state 0 (entry block).
            out.push(Instruction::I32Const(0));
            out.push(Instruction::LocalSet(*dispatch_local));

            // loop $disp
            out.push(Instruction::Loop(BlockType::Empty));
            let n = blocks.len();
            // Open (n) nested blocks: inner-most switches `br_table [0, 1, ..., n-1] default=n-1`
            for _ in 0..n {
                out.push(Instruction::Block(BlockType::Empty));
            }
            out.push(Instruction::LocalGet(*dispatch_local));
            out.push(Instruction::BrTable {
                labels: (0..(n - 1) as u32).collect(),
                default: (n - 1) as u32,
            });
            for (i, arm) in blocks.iter().enumerate() {
                out.push(Instruction::End); // Close block #i
                emit_ops(&arm.ops, out);
                // Inside loop, depth to $disp is `(n - 1 - i)` + any `if` nesting!
                let base_loop_depth = (n - 1 - i) as u32;
                match &arm.terminator {
                    CfgTerminator::Goto(e) => {
                        emit_dispatch_edge_jump(
                            e,
                            base_loop_depth,
                            state_ids,
                            block_params,
                            *dispatch_local,
                            out,
                        );
                    }
                    CfgTerminator::Branch {
                        cond_ops,
                        then_edge,
                        else_edge,
                    } => {
                        emit_ops(cond_ops, out);
                        out.push(Instruction::If(BlockType::Empty));
                        emit_dispatch_edge_jump(
                            then_edge,
                            base_loop_depth + 1,
                            state_ids,
                            block_params,
                            *dispatch_local,
                            out,
                        );
                        out.push(Instruction::Else);
                        emit_dispatch_edge_jump(
                            else_edge,
                            base_loop_depth + 1,
                            state_ids,
                            block_params,
                            *dispatch_local,
                            out,
                        );
                        out.push(Instruction::End);
                    }
                    CfgTerminator::Switch {
                        scrutinee_ops,
                        cases,
                        default_edge,
                    } => {
                        let scrut = alloc_temp(ValType::I32);
                        emit_ops(scrutinee_ops, out);
                        if let Some(table) = DenseSwitch::plan(cases.iter().map(|case| case.0)) {
                            table.emit_arms(cases.len(), scrut, out, |index, remaining, out| {
                                emit_dispatch_edge_jump(
                                    &cases[index].1,
                                    base_loop_depth + remaining,
                                    state_ids,
                                    block_params,
                                    *dispatch_local,
                                    out,
                                );
                            });
                        } else {
                            out.push(Instruction::LocalSet(scrut));
                            for (val, edge) in cases {
                                out.push(Instruction::LocalGet(scrut));
                                out.push(Instruction::I32Const(*val as i32));
                                out.push(Instruction::I32Eq);
                                out.push(Instruction::If(BlockType::Empty));
                                emit_dispatch_edge_jump(
                                    edge,
                                    base_loop_depth + 1,
                                    state_ids,
                                    block_params,
                                    *dispatch_local,
                                    out,
                                );
                                out.push(Instruction::End);
                            }
                        }
                        emit_dispatch_edge_jump(
                            default_edge,
                            base_loop_depth,
                            state_ids,
                            block_params,
                            *dispatch_local,
                            out,
                        );
                    }
                    CfgTerminator::Terminal(ops) => {
                        emit_ops(ops, out);
                    }
                }
            }
            out.push(Instruction::End); // Close loop $disp
        }
    }
}

fn emit_dispatch_edge_jump(
    edge: &CfgEdge,
    loop_depth: u32,
    state_ids: &FlatIdMap<CfgBlockId, u32>,
    block_params: &FlatIdMap<CfgBlockId, Vec<(u32, ValType)>>,
    dispatch_local: u32,
    out: &mut Vec<Instruction>,
) {
    let dst = block_params
        .get(&edge.target)
        .map(Vec::as_slice)
        .unwrap_or(&[]);
    emit_parallel_edge_copies(dst, &edge.arg_locals, out);
    let next_state = state_ids[&edge.target];
    out.push(Instruction::I32Const(next_state as i32));
    out.push(Instruction::LocalSet(dispatch_local));
    out.push(Instruction::Br(loop_depth));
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
        let dst = [
            (0, ValType::I32),
            (1, ValType::I32),
            (2, ValType::I32),
            (3, ValType::I32),
        ];
        let mut out = Vec::new();
        emit_parallel_edge_copies(&dst, &[1, 0, 2, 0], &mut out);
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
}
