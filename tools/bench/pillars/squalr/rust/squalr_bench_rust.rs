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

fn mix_hit(checksum: u64, base_address: u64, region_size: u64) -> u64 {
    checksum
        .wrapping_mul(FNV_PRIME)
        .wrapping_add(base_address ^ region_size)
}

fn bench_byte_array(
    symbol_registry: &SymbolRegistry,
    has_mask: bool,
    passes: usize,
) -> (u64, u64, u64, u64) {
    let mut scan_bytes = vec![0u8; 65_536];
    for byte_index in 0..65_536usize {
        scan_bytes[byte_index] = ((byte_index * 31 + 17) & 127) as u8;
    }
    for hit_index in 0..16usize {
        let byte_offset = hit_index * 4096 + 128;
        scan_bytes[byte_offset] = 222;
        scan_bytes[byte_offset + 1] = 173;
        scan_bytes[byte_offset + 2] = if has_mask {
            ((hit_index * 13 + 5) & 255) as u8
        } else {
            190
        };
        scan_bytes[byte_offset + 3] = 239;
        scan_bytes[byte_offset + 4] = 19;
        scan_bytes[byte_offset + 5] = if has_mask {
            ((hit_index * 7 + 3) & 255) as u8
        } else {
            55
        };
        scan_bytes[byte_offset + 6] = 202;
        scan_bytes[byte_offset + 7] = 254;
    }
    let pattern: Vec<u8> = if has_mask {
        vec![222, 173, 0, 239, 19, 0, 202, 254]
    } else {
        vec![222, 173, 190, 239, 19, 55, 202, 254]
    };
    let mask: Vec<u8> = vec![255, 255, 0, 255, 255, 0, 255, 255];

    let mut region = SnapshotRegion::new(NormalizedRegion::new(BASE_ADDR, 65_536), vec![]);
    region.current_values = scan_bytes;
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
    let mut checksum: u64 = FNV_OFFSET;
    let scan_started = Instant::now();
    for _ in 0..passes {
        let hits = if has_mask {
            scanner_masked.scan_region(&region, &filter, &plan)
        } else {
            scanner_unmasked.scan_region(&region, &filter, &plan)
        };
        for matching_region in hits {
            matches = matches.wrapping_add(1);
            checksum = mix_hit(
                checksum,
                matching_region.get_base_address(),
                matching_region.get_region_size(),
            );
        }
    }
    let elapsed_ns = scan_started.elapsed().as_nanos() as u64;
    ((passes as u64) * 65_536, elapsed_ns, matches, checksum)
}

fn bench_element_u32(
    symbol_registry: &SymbolRegistry,
    use_vector: bool,
    passes: usize,
) -> (u64, u64, u64, u64) {
    let mut elements = vec![0u32; 65_536];
    for element_index in 0..65_536usize {
        elements[element_index] = ((element_index as u64 * 2_654_435_761) & 2_147_483_647) as u32;
    }
    for hit_index in 0..256usize {
        elements[hit_index * 256 + 13] = 3_405_691_582u32;
    }
    let mut scan_bytes = Vec::with_capacity(65_536 * 4);
    for element in elements {
        scan_bytes.extend_from_slice(&element.to_le_bytes());
    }

    let mut region = SnapshotRegion::new(NormalizedRegion::new(BASE_ADDR, 262_144), vec![]);
    region.current_values = scan_bytes;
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
    let mut checksum: u64 = FNV_OFFSET;
    let scan_started = Instant::now();
    for _ in 0..passes {
        let hits = if use_vector {
            scanner_vector.scan_region(&region, &filter, &plan)
        } else {
            scanner_scalar.scan_region(&region, &filter, &plan)
        };
        for matching_region in hits {
            matches = matches.wrapping_add(1);
            checksum = mix_hit(
                checksum,
                matching_region.get_base_address(),
                matching_region.get_region_size(),
            );
        }
    }
    let elapsed_ns = scan_started.elapsed().as_nanos() as u64;
    ((passes as u64) * 262_144, elapsed_ns, matches, checksum)
}

fn write_u64_le(scan_bytes: &mut [u8], byte_offset: usize, pointer_value: u64) {
    scan_bytes[byte_offset..byte_offset + 8].copy_from_slice(&pointer_value.to_le_bytes());
}

fn bench_pointer_binary() -> (u64, u64, u64, u64) {
    let targets: Vec<u64> = (0..128u64)
        .map(|target_index| 536_870_912 + target_index * 65_536)
        .collect();
    let mut pointer_bytes = vec![0u8; 65_536];
    for pointer_index in 0..8192u64 {
        write_u64_le(
            &mut pointer_bytes,
            (pointer_index * 8) as usize,
            4096 + pointer_index * 8,
        );
    }
    for hit_index in 0..16u64 {
        let pointer_index = hit_index * 512 + 7;
        let target_index = (hit_index * 7) % 128;
        let target = 536_870_912 + target_index * 65_536;
        let pointer_value = target - ((hit_index * 64) % 4096);
        write_u64_le(
            &mut pointer_bytes,
            (pointer_index * 8) as usize,
            pointer_value,
        );
    }
    let slices: [&[u8]; 1] = [&pointer_bytes];
    let (elapsed_ns, matches, checksum) =
        bench_pointer::scan_with_kernel(&targets, 4096, BASE_ADDR, &slices, 2048, true);
    (2048 * 65_536, elapsed_ns, matches, checksum)
}

fn bench_pointer_linear() -> (u64, u64, u64, u64) {
    let targets: [u64; 4] = [536_870_912, 536_936_448, 537_001_984, 537_067_520];
    let mut bytes_with_hit = vec![0u8; 65_536];
    let mut bytes_without_hit = vec![0u8; 65_536];
    for pointer_index in 0..8192u64 {
        write_u64_le(
            &mut bytes_with_hit,
            (pointer_index * 8) as usize,
            4096 + pointer_index * 8,
        );
        write_u64_le(
            &mut bytes_without_hit,
            (pointer_index * 8) as usize,
            4096 + pointer_index * 8,
        );
    }
    write_u64_le(&mut bytes_with_hit, 4096 * 8, 536_936_448 - 128);
    let slices: [&[u8]; 2] = [&bytes_with_hit, &bytes_without_hit];
    let (elapsed_ns, matches, checksum) =
        bench_pointer::scan_with_kernel(&targets, 4096, BASE_ADDR, &slices, 1024, false);
    (2048 * 65_536, elapsed_ns, matches, checksum)
}

fn main() {
    let symbol_registry = SymbolRegistry::new();
    let (total_bytes, elapsed_ns, match_count, checksum) =
        bench_byte_array(&symbol_registry, false, 1600);
    println!(
        "byte_array_boyer_moore\t{}\t{}\t{}\t{}",
        total_bytes, elapsed_ns, match_count, checksum
    );
    let (total_bytes, elapsed_ns, match_count, checksum) =
        bench_byte_array(&symbol_registry, true, 480);
    println!(
        "byte_array_masked\t{}\t{}\t{}\t{}",
        total_bytes, elapsed_ns, match_count, checksum
    );
    let (total_bytes, elapsed_ns, match_count, checksum) =
        bench_element_u32(&symbol_registry, false, 400);
    println!(
        "element_scan_u32_scalar\t{}\t{}\t{}\t{}",
        total_bytes, elapsed_ns, match_count, checksum
    );
    let (total_bytes, elapsed_ns, match_count, checksum) =
        bench_element_u32(&symbol_registry, true, 400);
    println!(
        "element_scan_u32_vector\t{}\t{}\t{}\t{}",
        total_bytes, elapsed_ns, match_count, checksum
    );
    let (total_bytes, elapsed_ns, match_count, checksum) = bench_pointer_binary();
    println!(
        "pointer_scan_binary\t{}\t{}\t{}\t{}",
        total_bytes, elapsed_ns, match_count, checksum
    );
    let (total_bytes, elapsed_ns, match_count, checksum) = bench_pointer_linear();
    println!(
        "pointer_scan_linear\t{}\t{}\t{}\t{}",
        total_bytes, elapsed_ns, match_count, checksum
    );
}
