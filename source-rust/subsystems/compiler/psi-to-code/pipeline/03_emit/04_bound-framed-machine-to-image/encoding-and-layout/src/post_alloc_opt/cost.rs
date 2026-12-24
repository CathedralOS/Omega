// Estimates post-branch-patching execution cost (instruction, load, store, and
// critical-path counts weighted by PGO block frequencies), serializing the
// latency model at unknown or barrier instructions.

use super::{FunctionFragment, aarch64::decode::MemAccess, decode_x86_64};
use crate::pgo_layout::{FunctionBranchWeights, PgoProfile};
use optimization_core::emission::Cost;

pub(crate) fn estimate(f: &FunctionFragment, profile: &PgoProfile) -> Cost {
    let mut result = Cost::default();
    let weights = FunctionBranchWeights::analyze(f, profile).frequencies(f, profile);
    for (b, weight) in f.blocks.iter().zip(weights) {
        let mut ready = [0u64; 128];
        let mut end = 0;
        for row in &b.instructions {
            if row.bytes.is_empty() {
                continue;
            }
            result.instructions += weight;
            let d = decode_x86_64(&row.bytes);
            match d.mem {
                MemAccess::Load(_) => result.loads += weight,
                MemAccess::Store(_) => result.stores += weight,
                MemAccess::None => {}
            }
            if d.is_barrier {
                end += 1;
                ready.fill(end);
                continue;
            }
            let mut reads = d.reads;
            let mut start = 0;
            while reads != 0 {
                start = start.max(ready[reads.trailing_zeros() as usize]);
                reads &= reads - 1;
            }
            let done = start + u64::from(d.latency.max(1));
            end = end.max(done);
            let mut writes = d.writes;
            while writes != 0 {
                ready[writes.trailing_zeros() as usize] = done;
                writes &= writes - 1;
            }
        }
        result.critical += end * weight;
    }
    result
}
