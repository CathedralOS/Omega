/*
 * Rust 1:1 comparator binary for the Squalr pillar benchmark suite.
 * We synthesize the same deterministic 64 KiB / 256 KiB buffers and planted
 * hits as the Omega benchmark, time the six `squalr_engine_scanning` kernels
 * (unmasked/masked Boyer-Moore, scalar/32-byte-vector u32 element scan, and
 * binary/linear 64-bit pointer scan via `bench_pointer::scan_with_kernel`),
 * and print one TSV row per workload:
 * `<name>\t<total_bytes>\t<elapsed_ns>\t<matches>\t<checksum>`.
 */

/*
 * @Volatile: `BASE_ADDR`, background fill formulas, planted hit layouts, pass
 * counts, and `mix_hit` must stay in lockstep with
 * `tools/bench/pillars/squalr/omega/main.omg` so match counts and checksums
 * validate parity between the Rust and Omega implementations.
 */

use squalr_engine_api::registries::symbols::symbol_registry::SymbolRegistry;
use squalr_engine_api::structures::data_types::data_type_ref::DataTypeRef;
use squalr_engine_api::structures::data_values::data_value::DataValue;
use squalr_engine_api::structures::memory::memory_alignment::MemoryAlignment;
use squalr_engine_api::structures::memory::normalized_region::NormalizedRegion;
use squalr_engine_api::structures::scanning::comparisons::scan_compare_type::ScanCompareType;
use squalr_engine_api::structures::scanning::comparisons::scan_compare_type_immediate::ScanCompareTypeImmediate;
use squalr_engine_api::structures::scanning::constraints::scan_constraint::ScanConstraint;
use squalr_engine_api::structures::scanning::constraints::scan_constraint_finalized::ScanConstraintFinalized;
use squalr_engine_api::structures::scanning::filters::snapshot_region_filter::SnapshotRegionFilter;
use squalr_engine_api::structures::scanning::plans::element_scan::snapshot_filter_element_scan_plan::SnapshotFilterElementScanPlan;
use squalr_engine_api::structures::snapshots::snapshot_region::SnapshotRegion;
use squalr_engine_api::structures::data_types::floating_point_tolerance::FloatingPointTolerance;
use squalr_engine_scanning::bench_pointer;
use squalr_engine_scanning::scanners::scalar::scanner_scalar_byte_array_booyer_moore::ScannerScalarByteArrayBooyerMoore;
use squalr_engine_scanning::scanners::scalar::scanner_scalar_byte_array_booyer_moore_masked::ScannerScalarByteArrayBooyerMooreMasked;
use squalr_engine_scanning::scanners::scalar::scanner_scalar_iterative::ScannerScalarIterative;
use squalr_engine_scanning::scanners::snapshot_scanner::Scanner;
use squalr_engine_scanning::scanners::vector::scanner_vector_aligned::ScannerVectorAligned;
use std::time::Instant;

const BASE_ADDR: u64 = 268_435_456;
const FNV_OFFSET: u64 = 14_695_981_039_346_656_037;
const FNV_PRIME: u64 = 1_099_511_628_211;

fn mix_hit(ck: u64, a: u64, b: u64) -> u64 {
    ck.wrapping_mul(FNV_PRIME).wrapping_add(a ^ b)
}

fn bench_byte_array(
    symbol_registry: &SymbolRegistry,
    has_mask: bool,
    passes: usize,
) -> (u64, u64, u64, u64) {
    let mut buf = vec![0u8; 65_536];
    for i in 0..65_536usize {
        buf[i] = ((i * 31 + 17) & 127) as u8;
    }
    for k in 0..16usize {
        let off = k * 4096 + 128;
        buf[off] = 222;
        buf[off + 1] = 173;
        buf[off + 2] = if has_mask {
            ((k * 13 + 5) & 255) as u8
        } else {
            190
        };
        buf[off + 3] = 239;
        buf[off + 4] = 19;
        buf[off + 5] = if has_mask {
            ((k * 7 + 3) & 255) as u8
        } else {
            55
        };
        buf[off + 6] = 202;
        buf[off + 7] = 254;
    }
    let pattern: Vec<u8> = if has_mask {
        vec![222, 173, 0, 239, 19, 0, 202, 254]
    } else {
        vec![222, 173, 190, 239, 19, 55, 202, 254]
    };
    let mask: Vec<u8> = vec![255, 255, 0, 255, 255, 0, 255, 255];

    let mut region = SnapshotRegion::new(NormalizedRegion::new(BASE_ADDR, 65_536), vec![]);
    region.current_values = buf;
    let filter = SnapshotRegionFilter::new(BASE_ADDR, 65_536);

    let data_value = DataValue::new(DataTypeRef::new("u8"), pattern);
    let constraint = if has_mask {
        ScanConstraint::new_masked(
            ScanCompareType::Immediate(ScanCompareTypeImmediate::Equal),
            data_value,
            FloatingPointTolerance::default(),
            mask,
        )
    } else {
        ScanConstraint::new(
            ScanCompareType::Immediate(ScanCompareTypeImmediate::Equal),
            data_value,
            FloatingPointTolerance::default(),
        )
    };
    let finalized = ScanConstraintFinalized::new(symbol_registry, constraint);
    let plan = SnapshotFilterElementScanPlan::new(
        &finalized,
        MemoryAlignment::Alignment1,
        FloatingPointTolerance::default(),
    );

    let scanner_unmasked = ScannerScalarByteArrayBooyerMoore {};
    let scanner_masked = ScannerScalarByteArrayBooyerMooreMasked {};

    let mut matches: u64 = 0;
    let mut ck: u64 = FNV_OFFSET;
    let t0 = Instant::now();
    for _ in 0..passes {
        let hits = if has_mask {
            scanner_masked.scan_region(&region, &filter, &plan)
        } else {
            scanner_unmasked.scan_region(&region, &filter, &plan)
        };
        for r in hits {
            matches = matches.wrapping_add(1);
            ck = mix_hit(ck, r.get_base_address(), r.get_region_size());
        }
    }
    let dt = t0.elapsed().as_nanos() as u64;
    ((passes as u64) * 65_536, dt, matches, ck)
}

fn bench_element_u32(
    symbol_registry: &SymbolRegistry,
    use_vector: bool,
    passes: usize,
) -> (u64, u64, u64, u64) {
    let mut vals = vec![0u32; 65_536];
    for i in 0..65_536usize {
        vals[i] = ((i as u64 * 2_654_435_761) & 2_147_483_647) as u32;
    }
    for k in 0..256usize {
        vals[k * 256 + 13] = 3_405_691_582u32;
    }
    let mut buf = Vec::with_capacity(65_536 * 4);
    for v in vals {
        buf.extend_from_slice(&v.to_le_bytes());
    }

    let mut region = SnapshotRegion::new(NormalizedRegion::new(BASE_ADDR, 262_144), vec![]);
    region.current_values = buf;
    let filter = SnapshotRegionFilter::new(BASE_ADDR, 262_144);

    let data_value = DataValue::new(
        DataTypeRef::new("u32"),
        3_405_691_582u32.to_le_bytes().to_vec(),
    );
    let constraint = ScanConstraint::new(
        ScanCompareType::Immediate(ScanCompareTypeImmediate::Equal),
        data_value,
        FloatingPointTolerance::default(),
    );
    let finalized = ScanConstraintFinalized::new(symbol_registry, constraint);
    let plan = SnapshotFilterElementScanPlan::new(
        &finalized,
        MemoryAlignment::Alignment4,
        FloatingPointTolerance::default(),
    );

    let scanner_scalar = ScannerScalarIterative {};
    let scanner_vector = ScannerVectorAligned::<32> {};

    let mut matches: u64 = 0;
    let mut ck: u64 = FNV_OFFSET;
    let t0 = Instant::now();
    for _ in 0..passes {
        let hits = if use_vector {
            scanner_vector.scan_region(&region, &filter, &plan)
        } else {
            scanner_scalar.scan_region(&region, &filter, &plan)
        };
        for r in hits {
            matches = matches.wrapping_add(1);
            ck = mix_hit(ck, r.get_base_address(), r.get_region_size());
        }
    }
    let dt = t0.elapsed().as_nanos() as u64;
    ((passes as u64) * 262_144, dt, matches, ck)
}

fn write_u64_le(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}

fn bench_pointer_binary() -> (u64, u64, u64, u64) {
    let targets: Vec<u64> = (0..128u64).map(|i| 536_870_912 + i * 65_536).collect();
    let mut mem = vec![0u8; 65_536];
    for i in 0..8192u64 {
        write_u64_le(&mut mem, (i * 8) as usize, 4096 + i * 8);
    }
    for k in 0..16u64 {
        let idx = k * 512 + 7;
        let r_idx = (k * 7) % 128;
        let target = 536_870_912 + r_idx * 65_536;
        let val = target - ((k * 64) % 4096);
        write_u64_le(&mut mem, (idx * 8) as usize, val);
    }
    let slices: [&[u8]; 1] = [&mem];
    let (dt, matches, ck) =
        bench_pointer::scan_with_kernel(&targets, 4096, BASE_ADDR, &slices, 2048, true);
    (2048 * 65_536, dt, matches, ck)
}

fn bench_pointer_linear() -> (u64, u64, u64, u64) {
    let targets: [u64; 4] = [536_870_912, 536_936_448, 537_001_984, 537_067_520];
    let mut mem_hit = vec![0u8; 65_536];
    let mut mem_miss = vec![0u8; 65_536];
    for i in 0..8192u64 {
        write_u64_le(&mut mem_hit, (i * 8) as usize, 4096 + i * 8);
        write_u64_le(&mut mem_miss, (i * 8) as usize, 4096 + i * 8);
    }
    write_u64_le(&mut mem_hit, 4096 * 8, 536_936_448 - 128);
    let slices: [&[u8]; 2] = [&mem_hit, &mem_miss];
    let (dt, matches, ck) =
        bench_pointer::scan_with_kernel(&targets, 4096, BASE_ADDR, &slices, 1024, false);
    (2048 * 65_536, dt, matches, ck)
}

fn main() {
    let symbol_registry = SymbolRegistry::new();
    let (b1, t1, m1, c1) = bench_byte_array(&symbol_registry, false, 1600);
    println!("byte_array_boyer_moore\t{}\t{}\t{}\t{}", b1, t1, m1, c1);
    let (b2, t2, m2, c2) = bench_byte_array(&symbol_registry, true, 480);
    println!("byte_array_masked\t{}\t{}\t{}\t{}", b2, t2, m2, c2);
    let (b3, t3, m3, c3) = bench_element_u32(&symbol_registry, false, 400);
    println!("element_scan_u32_scalar\t{}\t{}\t{}\t{}", b3, t3, m3, c3);
    let (b4, t4, m4, c4) = bench_element_u32(&symbol_registry, true, 400);
    println!("element_scan_u32_vector\t{}\t{}\t{}\t{}", b4, t4, m4, c4);
    let (b5, t5, m5, c5) = bench_pointer_binary();
    println!("pointer_scan_binary\t{}\t{}\t{}\t{}", b5, t5, m5, c5);
    let (b6, t6, m6, c6) = bench_pointer_linear();
    println!("pointer_scan_linear\t{}\t{}\t{}\t{}", b6, t6, m6, c6);
}
