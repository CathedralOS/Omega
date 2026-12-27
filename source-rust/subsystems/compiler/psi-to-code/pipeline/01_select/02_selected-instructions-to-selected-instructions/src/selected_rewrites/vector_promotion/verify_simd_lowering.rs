// Strict post-promotion check. Intent comes from the requester, never from
// the presence of packed instructions (which may have disappeared entirely).
use crate::selected_rewrites::successors::terminator_successors;
use selected_instructions::VectorWidthBits;
use selected_instructions::{MemoryEffect, SelectedFunction, SelectedInstructionPlan};
use semantic_vocabulary::MachineId;
use target::{Aarch64FeatureSet, Architecture, NativeTarget, X86FeatureSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SimdProof {
    X86(X86FeatureSet),
    Neon {
        features: Aarch64FeatureSet,
        allow_composition: bool,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SimdLoweringRequest {
    pub machine: MachineId,
    /// Logical operation width, independent of the host's maximum ISA width.
    pub required_bits: u16,
    pub proof: SimdProof,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SimdFailureKind {
    ScalarLoopFallback,
    MissingVectorInstruction,
    NarrowerThanProvedWidth,
    InvalidProof,
    InvalidControlFlow,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SimdLoweringViolation {
    pub request: SimdLoweringRequest,
    pub target: NativeTarget,
    pub kind: SimdFailureKind,
    pub widest_bits: u16,
}

pub fn verify_plan(
    plan: &SelectedInstructionPlan,
    requests: &[SimdLoweringRequest],
) -> Result<(), SimdLoweringViolation> {
    for &request in requests {
        let function = plan
            .function(request.machine)
            .ok_or(SimdLoweringViolation {
                request,
                target: plan.target,
                kind: SimdFailureKind::MissingVectorInstruction,
                widest_bits: 0,
            })?;
        verify_simd_lowering(function, plan.target, request)?;
    }
    Ok(())
}

/// Check a designated unit using the caller's established feature proof.
/// Instruction legality remains the responsibility of selection.
pub fn verify_simd_lowering(
    function: &SelectedFunction,
    target: NativeTarget,
    request: SimdLoweringRequest,
) -> Result<(), SimdLoweringViolation> {
    let violation = |kind, widest_bits| SimdLoweringViolation {
        request,
        target,
        kind,
        widest_bits,
    };
    let (architecture, compose, maximum_bits, has_avx512dq) = match request.proof {
        SimdProof::X86(features) => {
            use target::X86TargetFeature::{Avx, Avx512dq, Avx512f, Sse2};
            let available = features.with_implied();
            let maximum = if available.contains(Avx512f) {
                512
            } else if available.contains(Avx) {
                256
            } else if available.contains(Sse2) {
                128
            } else {
                0
            };
            (
                Architecture::X86_64,
                false,
                maximum,
                available.contains(Avx512dq),
            )
        }
        SimdProof::Neon {
            features,
            allow_composition,
        } => {
            let maximum = if features.satisfies(Aarch64FeatureSet::BASELINE_AARCH64) {
                128
            } else {
                0
            };
            (Architecture::Aarch64, allow_composition, maximum, false)
        }
    };
    if request.machine != function.machine
        || architecture != target.architecture
        || !matches!(request.required_bits, 64 | 128 | 256 | 512)
    {
        return Err(violation(SimdFailureKind::InvalidProof, 0));
    }
    let invalid = || violation(SimdFailureKind::InvalidControlFlow, 0);
    let mut pending = vec![
        function
            .block_index(function.entry_block)
            .ok_or_else(invalid)?,
    ];
    let mut blocks = vec![BlockFacts::default(); function.blocks.len()];
    let mut widest = 0;
    let mut neon_parts = 0usize;
    while let Some(index) = pending.pop() {
        let facts = &mut blocks[index];
        if facts.reachable {
            continue;
        }
        facts.reachable = true;
        let block = &function.blocks[index];
        // Mutually exclusive branches cannot compose one vector.
        let mut parts = 0;
        for instruction in &block.instructions {
            let metadata = instruction.kind.vector_metadata();
            let bits = match metadata.map(|vector| vector.width_bits) {
                None => 0,
                Some(VectorWidthBits::Bits64) => 64,
                Some(VectorWidthBits::Bits128) => 128,
                Some(VectorWidthBits::Bits256) => 256,
                Some(VectorWidthBits::Bits512) => 512,
            };
            facts.packed |= bits != 0;
            facts.memory |= matches!(
                instruction.kind.memory_effect(),
                MemoryEffect::Read | MemoryEffect::Write
            );
            if bits > maximum_bits
                || (maximum_bits < 512 && metadata.is_some_and(|vector| vector.requires_avx512))
                || (instruction.kind.requires_avx512dq() && !has_avx512dq)
            {
                return Err(violation(SimdFailureKind::InvalidProof, bits));
            }
            widest = widest.max(bits);
            parts += usize::from(bits == 128);
        }
        neon_parts = neon_parts.max(parts);
        for edge in terminator_successors(&block.terminator) {
            let next = function.block_index(edge.block).ok_or_else(invalid)?;
            pending.push(next);
            facts.successors.push(next);
        }
    }
    let failure = if scalar_memory_cycle(&blocks) {
        SimdFailureKind::ScalarLoopFallback
    } else if widest == 0 {
        SimdFailureKind::MissingVectorInstruction
    } else if widest < request.required_bits
        && !(compose
            && request.required_bits > 128
            && neon_parts >= usize::from(request.required_bits / 128))
    {
        SimdFailureKind::NarrowerThanProvedWidth
    } else {
        return Ok(());
    };
    Err(violation(failure, widest))
}

#[derive(Clone, Default)]
struct BlockFacts {
    reachable: bool,
    packed: bool,
    memory: bool,
    successors: Vec<usize>,
}

// Kosaraju on the reachable graph with packed blocks removed. A vectorized
// outer loop must not mask a scalar inner cycle. Use explicit stacks even
// for deeply nested generated control flow.
fn scalar_memory_cycle(blocks: &[BlockFacts]) -> bool {
    let mut seen: Vec<_> = blocks
        .iter()
        .map(|block| !block.reachable || block.packed)
        .collect();
    let mut predecessors = vec![Vec::new(); blocks.len()];
    let mut order = Vec::new();
    let mut stack = Vec::new();
    for root in 0..blocks.len() {
        if seen[root] {
            continue;
        }
        stack.push((root, false));
        while let Some((index, finished)) = stack.pop() {
            if finished {
                order.push(index);
            } else if !seen[index] {
                seen[index] = true;
                stack.push((index, true));
                for &next in &blocks[index].successors {
                    if !blocks[next].packed {
                        predecessors[next].push(index);
                        stack.push((next, false));
                    }
                }
            }
        }
    }
    seen.fill(false);
    let mut component = Vec::new();
    for root in order.into_iter().rev() {
        if seen[root] {
            continue;
        }
        let mut cyclic = predecessors[root].contains(&root);
        let mut memory = false;
        component.push(root);
        while let Some(index) = component.pop() {
            if !seen[index] {
                seen[index] = true;
                cyclic |= index != root;
                memory |= blocks[index].memory;
                component.extend(&predecessors[index]);
            }
        }
        if cyclic && memory {
            return true;
        }
    }
    false
}
