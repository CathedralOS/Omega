// Estimates post-branch-patching execution cost (instruction, load, store, and
// critical-path counts weighted by PGO block frequencies), serializing the
// latency model at unknown or barrier instructions.

use super::{FunctionFragment, aarch64::decode::MemAccess, x86::decode::decode_x86_64_for_model};
use crate::pgo_layout::{FunctionBranchWeights, PgoProfile};
use optimization_core::emission::Cost;
use selected_instruction_analyses::simd_cost::MicroarchModel;

#[cfg(test)]
pub(crate) fn estimate(fragment: &FunctionFragment, profile: &PgoProfile) -> Cost {
    estimate_with_model(fragment, profile, &MicroarchModel::X86_64_ZEN4)
}

pub(crate) fn estimate_with_model(
    fragment: &FunctionFragment,
    profile: &PgoProfile,
    model: &MicroarchModel,
) -> Cost {
    let mut result = Cost::default();
    let weights = FunctionBranchWeights::analyze(fragment, profile).frequencies(fragment, profile);
    for (block, weight) in fragment.blocks.iter().zip(weights) {
        let mut ready = [0u64; 128];
        let mut end = 0;
        for row in &block.instructions {
            if row.bytes.is_empty() {
                continue;
            }
            result.instructions += weight;
            let decoded = decode_x86_64_for_model(&row.bytes, model);
            match decoded.mem {
                MemAccess::Load(_) => result.loads += weight,
                MemAccess::Store(_) => result.stores += weight,
                MemAccess::ReadModifyWrite(_) => {
                    result.loads += weight;
                    result.stores += weight;
                }
                MemAccess::None => {}
            }
            if decoded.is_barrier {
                end += 1;
                ready.fill(end);
                continue;
            }
            let mut reads = decoded.reads;
            let mut start = 0;
            while reads != 0 {
                start = start.max(ready[reads.trailing_zeros() as usize]);
                reads &= reads - 1;
            }
            let done = start + u64::from(decoded.latency.max(1));
            end = end.max(done);
            let mut writes = decoded.writes;
            while writes != 0 {
                ready[writes.trailing_zeros() as usize] = done;
                writes &= writes - 1;
            }
        }
        result.critical += end * weight;
    }
    result
}
