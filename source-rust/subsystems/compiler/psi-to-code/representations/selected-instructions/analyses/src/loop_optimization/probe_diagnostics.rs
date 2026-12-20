// Detection of runtime CPU feature probes that survive optimization inside loops.
//
// Mechanism:
// A `RegisterOperation::CpuFeatureProbe(feature)` costs a runtime check each time it
// executes. Target-policy folding removes probes whose feature is `Guaranteed` or
// `Disabled`, and loop versioning places its probe in a preheader. Any probe that is
// still present in a block belonging to a natural loop after optimization re-tests the
// CPU on every iteration, so we report it with its function, innermost loop header,
// feature and instruction id.
//
// We find loops structurally: depth-first order from the function entry, immediate
// dominators by the iterative Cooper-Harvey-Kennedy intersection, then every edge
// `tail -> header` where `header` dominates `tail` is a back edge. The loop body is the
// header plus every block that reaches `tail` without passing through the header.
// Back edges sharing a header form one loop. A probe in nested loops belongs to the
// innermost (smallest) loop. Unreachable blocks never belong to a loop.
//
// Scope boundary: this analysis only reports. It does not mutate the plan, consult
// policies, or change code generation or admission. Probes outside loops (function
// entry or preheader dispatch) and probes already folded away produce nothing. Output
// order follows function order, then block order, then instruction order.

use selected_instructions::{
    RegisterOperation, SelectedBlockId, SelectedFunction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionPlan, terminator_successors,
};
use semantic_vocabulary::MachineId;
use target::CpuFeature;

/// One runtime feature probe that still executes on every iteration of a loop.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LoopFeatureProbeDiagnostic {
    pub function: MachineId,
    pub loop_header: SelectedBlockId,
    pub block: SelectedBlockId,
    pub feature: CpuFeature,
    pub instruction: SelectedInstructionId,
}

/// Report every surviving runtime feature probe inside a reachable natural loop of `plan`.
pub fn diagnose_loop_feature_probes(
    plan: &SelectedInstructionPlan,
) -> Vec<LoopFeatureProbeDiagnostic> {
    plan.functions
        .iter()
        .flat_map(diagnose_function_loop_feature_probes)
        .collect()
}

/// Report every surviving runtime feature probe inside a reachable natural loop of `function`.
pub fn diagnose_function_loop_feature_probes(
    function: &SelectedFunction,
) -> Vec<LoopFeatureProbeDiagnostic> {
    let block_count = function.blocks.len();
    let Some(entry) = block_position(function, function.entry_block) else {
        return Vec::new();
    };
    let successors: Vec<Vec<usize>> = function
        .blocks
        .iter()
        .map(|block| {
            terminator_successors(&block.terminator)
                .into_iter()
                .filter_map(|successor| block_position(function, successor.block))
                .collect()
        })
        .collect();
    let mut predecessors = vec![Vec::new(); block_count];
    for (source, targets) in successors.iter().enumerate() {
        for &target in targets {
            predecessors[target].push(source);
        }
    }

    let reverse_postorder = reverse_postorder(&successors, entry);
    let mut order_of = vec![usize::MAX; block_count];
    for (order, &block) in reverse_postorder.iter().enumerate() {
        order_of[block] = order;
    }
    let immediate_dominator =
        immediate_dominators(&predecessors, &reverse_postorder, &order_of, entry);

    // Merge back edges per header, then take the loop body by walking predecessors.
    let mut loops: Vec<(usize, Vec<bool>, usize)> = Vec::new();
    for &tail in &reverse_postorder {
        for &header in &successors[tail] {
            if order_of[header] == usize::MAX
                || !dominates(&immediate_dominator, &order_of, header, tail, entry)
            {
                continue;
            }
            let slot = match loops.iter().position(|(existing, ..)| *existing == header) {
                Some(slot) => slot,
                None => {
                    let mut body = vec![false; block_count];
                    body[header] = true;
                    loops.push((header, body, 1));
                    loops.len() - 1
                }
            };
            let (_, body, size) = &mut loops[slot];
            let mut pending = vec![tail];
            while let Some(block) = pending.pop() {
                if body[block] {
                    continue;
                }
                body[block] = true;
                *size += 1;
                for &predecessor in &predecessors[block] {
                    if order_of[predecessor] != usize::MAX && !body[predecessor] {
                        pending.push(predecessor);
                    }
                }
            }
        }
    }

    // Assign each block its innermost loop: largest loops first, smaller ones overwrite.
    loops.sort_by(|left, right| right.2.cmp(&left.2).then(right.0.cmp(&left.0)));
    let mut innermost_header = vec![None; block_count];
    for (header, body, _) in &loops {
        for (block, member) in body.iter().enumerate() {
            if *member {
                innermost_header[block] = Some(*header);
            }
        }
    }

    let mut diagnostics = Vec::new();
    for (position, block) in function.blocks.iter().enumerate() {
        let Some(header) = innermost_header[position] else {
            continue;
        };
        for instruction in &block.instructions {
            if let SelectedInstructionKind::RegisterAccess {
                operation: RegisterOperation::CpuFeatureProbe(feature),
            } = instruction.kind
            {
                diagnostics.push(LoopFeatureProbeDiagnostic {
                    function: function.machine,
                    loop_header: function.blocks[header].id,
                    block: block.id,
                    feature,
                    instruction: instruction.id,
                });
            }
        }
    }
    diagnostics
}

fn block_position(function: &SelectedFunction, id: SelectedBlockId) -> Option<usize> {
    function
        .block_index(id)
        .or_else(|| function.blocks.iter().position(|block| block.id == id))
}

fn reverse_postorder(successors: &[Vec<usize>], entry: usize) -> Vec<usize> {
    let mut visited = vec![false; successors.len()];
    let mut postorder = Vec::with_capacity(successors.len());
    let mut stack = vec![(entry, 0usize)];
    visited[entry] = true;
    while let Some((block, next)) = stack.last_mut() {
        let block = *block;
        if let Some(&target) = successors[block].get(*next) {
            *next += 1;
            if !visited[target] {
                visited[target] = true;
                stack.push((target, 0));
            }
        } else {
            postorder.push(block);
            stack.pop();
        }
    }
    postorder.reverse();
    postorder
}

fn immediate_dominators(
    predecessors: &[Vec<usize>],
    reverse_postorder: &[usize],
    order_of: &[usize],
    entry: usize,
) -> Vec<usize> {
    let mut immediate = vec![usize::MAX; predecessors.len()];
    immediate[entry] = entry;
    let mut changed = true;
    while changed {
        changed = false;
        for &block in reverse_postorder.iter().skip(1) {
            let mut candidate = usize::MAX;
            for &predecessor in &predecessors[block] {
                if immediate[predecessor] == usize::MAX {
                    continue;
                }
                candidate = if candidate == usize::MAX {
                    predecessor
                } else {
                    intersect(&immediate, order_of, predecessor, candidate)
                };
            }
            if candidate != immediate[block] {
                immediate[block] = candidate;
                changed = true;
            }
        }
    }
    immediate
}

fn intersect(immediate: &[usize], order_of: &[usize], mut left: usize, mut right: usize) -> usize {
    while left != right {
        while order_of[left] > order_of[right] {
            left = immediate[left];
        }
        while order_of[right] > order_of[left] {
            right = immediate[right];
        }
    }
    left
}

fn dominates(
    immediate: &[usize],
    order_of: &[usize],
    dominator: usize,
    block: usize,
    entry: usize,
) -> bool {
    if order_of[block] == usize::MAX {
        return false;
    }
    let mut current = block;
    loop {
        if current == dominator {
            return true;
        }
        if current == entry {
            return false;
        }
        current = immediate[current];
    }
}
