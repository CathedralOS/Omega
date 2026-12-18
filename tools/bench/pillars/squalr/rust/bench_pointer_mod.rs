/*
 * Support bridge compiled inside `squalr_engine_scanning` so the external
 * `squalr_bench_rust` binary can time the crate-internal binary and linear
 * pointer-scan kernels without widening their public API.
 */

use crate::pointer_scans::search_kernels::pointer_scan_scalar_binary_search_kernel::ScalarBinaryPointerScanKernel;
use crate::pointer_scans::search_kernels::pointer_scan_scalar_linear_search_kernel::ScalarLinearPointerScanKernel;
use crate::pointer_scans::search_kernels::pointer_scan_search_kernel::{
    PointerScanRegionMatch, PointerScanSearchKernel,
};
use crate::pointer_scans::search_kernels::pointer_scan_search_kernel_context::PointerScanSearchKernelContext;
use crate::pointer_scans::structures::pointer_scan_target_ranges::PointerScanTargetRangeSet;
use squalr_engine_api::structures::pointer_scans::pointer_scan_pointer_size::PointerScanPointerSize;

// @Volatile: FNV mixing constants and formula must match `mix_hit` in
// `tools/bench/pillars/squalr/omega/main.omg` for 1:1 checksum verification.
pub fn scan_with_kernel(
    targets: &[u64],
    offset_radius: u64,
    base_address: u64,
    slices: &[&[u8]],
    passes: usize,
    use_binary: bool,
) -> (u64, u64, u64) {
    const FNV_OFFSET: u64 = 14695981039346656037;
    const FNV_PRIME: u64 = 1099511628211;
    let range_set = PointerScanTargetRangeSet::from_target_addresses(targets, offset_radius);
    let ctx = PointerScanSearchKernelContext::new(&range_set, PointerScanPointerSize::Pointer64);
    let mut matches: u64 = 0;
    let mut ck: u64 = FNV_OFFSET;
    let t0 = std::time::Instant::now();
    for _ in 0..passes {
        for mem in slices {
            let mut visit = |m: PointerScanRegionMatch| {
                matches = matches.wrapping_add(1);
                ck = ck
                    .wrapping_mul(FNV_PRIME)
                    .wrapping_add(m.get_pointer_address() ^ m.get_pointer_value());
            };
            if use_binary {
                ScalarBinaryPointerScanKernel.scan_region_with_visitor(
                    &ctx,
                    base_address,
                    mem,
                    &mut visit,
                );
            } else {
                ScalarLinearPointerScanKernel.scan_region_with_visitor(
                    &ctx,
                    base_address,
                    mem,
                    &mut visit,
                );
            }
        }
    }
    (t0.elapsed().as_nanos() as u64, matches, ck)
}
