// Empirical host CPU latency and throughput calibrator for `dp_extract`,
// normalizing 100%-safe dependent and 8-way independent loops against 1-cycle
// 64-bit integer `add` to emit ready-to-paste `IsaCostTable` constants.

use std::fmt::Write as _;
use std::hint::black_box;
use std::time::Instant;

use target::Architecture;

use super::dp_extract::{IsaCostTable, OpCost};

/// Configuration for [`calibrate_host_cost_table`].
#[derive(Debug, Clone, Copy)]
pub(crate) struct CalibrationConfig {
    /// Outer loop iterations per trial (each iteration executes a fixed unrolled
    /// batch of 16 or 32 operations).
    pub(crate) iterations: usize,
    /// Number of timed repetition trials per kernel (minimum `ns/op` is kept).
    pub(crate) trials: usize,
    /// Number of untimed warmup trials before measurement.
    pub(crate) warmup_trials: usize,
}

impl CalibrationConfig {
    /// Fast configuration for unit tests (~10–30 ms total).
    pub(crate) const FAST_TEST: Self = Self {
        iterations: 2_000,
        trials: 3,
        warmup_trials: 1,
    };

    /// Full release-mode calibration configuration for hardware table tuning.
    pub(crate) const FULL_CALIBRATION: Self = Self {
        iterations: 150_000,
        trials: 15,
        warmup_trials: 3,
    };
}

/// Empirical latency and reciprocal-throughput measurement for one operation class.
#[derive(Debug, Clone, Copy)]
pub(crate) struct OpMeasurement {
    pub(crate) name: &'static str,
    pub(crate) min_ns_per_op: f64, // Minimum across timed trials to filter OS scheduling jitter.
    pub(crate) avg_ns_per_op: f64, // Mean across timed trials.
    pub(crate) latency_cycles: f64, // Normalized against 1-cycle dependent 64-bit `add`.
    pub(crate) cycles_per_issue: f64, // From 8-way independent stream loop, clamped >= 0.25.
    pub(crate) quantized: OpCost,  // Rounded into `IsaCostTable`'s Q4 fixed-point representation.
}

/// Full empirical calibration report for the current host CPU.
#[derive(Debug, Clone)]
pub(crate) struct HostCalibrationReport {
    pub(crate) host_arch: Architecture,
    pub(crate) estimated_ghz: f64,
    pub(crate) alu: OpMeasurement,
    pub(crate) shift_bitwise: OpMeasurement,
    pub(crate) mul: OpMeasurement,
    pub(crate) madd: OpMeasurement,
    pub(crate) select: OpMeasurement,
    pub(crate) simd_int_alu: OpMeasurement,
    pub(crate) simd_int_mul: OpMeasurement,
    pub(crate) simd_int_mla: OpMeasurement,
    pub(crate) simd_fp_alu: OpMeasurement,
    pub(crate) simd_fp_fma: OpMeasurement,
    pub(crate) spill_roundtrip_cycles: f64,
    pub(crate) calibrated_table: IsaCostTable,
    pub(crate) baseline_table: IsaCostTable,
}

impl HostCalibrationReport {
    /// Returns all measured operation classes in display order.
    pub(crate) fn measurements(&self) -> [OpMeasurement; 10] {
        [
            self.alu,
            self.shift_bitwise,
            self.mul,
            self.madd,
            self.select,
            self.simd_int_alu,
            self.simd_int_mul,
            self.simd_int_mla,
            self.simd_fp_alu,
            self.simd_fp_fma,
        ]
    }

    /// Formats a side-by-side comparison of empirical host measurements against
    /// the host deployment table.
    pub(crate) fn format_comparison(&self) -> String {
        let mut output_text = String::new();
        let _ = writeln!(
            output_text,
            "Host arch: {:?} | Est. clock (1-cyc add): {:.2} GHz | Stack spill round-trip: {:.2} cyc",
            self.host_arch, self.estimated_ghz, self.spill_roundtrip_cycles
        );
        let _ = writeln!(
            output_text,
            "{:<16} {:>9} {:>9} {:>9} {:>9} {:>10} {:>10}",
            "Op", "Min ns", "Avg ns", "Lat cyc", "Tput cyc", "Calibrated", "Baseline"
        );
        let pairs = [
            (self.alu, self.baseline_table.alu),
            (self.shift_bitwise, self.baseline_table.shift_bitwise),
            (self.mul, self.baseline_table.mul),
            (self.madd, self.baseline_table.madd),
            (self.select, self.baseline_table.select),
            (self.simd_int_alu, self.baseline_table.simd.int_alu),
            (self.simd_int_mul, self.baseline_table.simd.mul_i16),
            (self.simd_int_mla, self.baseline_table.simd.mla_i16),
            (self.simd_fp_alu, self.baseline_table.simd.f32_alu),
            (self.simd_fp_fma, self.baseline_table.simd.fp_fma),
        ];
        for (measurement, base) in pairs {
            let _ = writeln!(
                output_text,
                "{:<16} {:>9.3} {:>9.3} {:>9.2} {:>9.2} {:>4}/{:<4}q4 {:>4}/{:<4}q4",
                measurement.name,
                measurement.min_ns_per_op,
                measurement.avg_ns_per_op,
                measurement.latency_cycles,
                measurement.cycles_per_issue,
                measurement.quantized.latency,
                measurement.quantized.cycles_per_issue_quarter_cycles,
                base.latency,
                base.cycles_per_issue_quarter_cycles,
            );
        }
        output_text
    }

    /// Emits a ready-to-paste Rust `IsaCostTable` `const` definition calibrated
    /// from the measured host CPU.
    pub(crate) fn format_rust_const(&self, const_name: &str) -> String {
        let table = &self.calibrated_table;
        let mut output_text = String::new();
        let _ = writeln!(
            output_text,
            "// Auto-calibrated on {:?} (~{:.2} GHz, spill round-trip {:.2} cyc):",
            self.host_arch, self.estimated_ghz, self.spill_roundtrip_cycles
        );
        let target = target::NativeTarget::host();
        let _ = writeln!(output_text, "pub(crate) const {const_name}: Self = {{");
        let _ = writeln!(
            output_text,
            "    let mut table = Self::for_target(NativeTarget {{"
        );
        let _ = writeln!(
            output_text,
            "        architecture: Architecture::{:?},",
            target.architecture
        );
        let _ = writeln!(
            output_text,
            "        object_format: target::ObjectFormat::{:?},",
            target.object_format
        );
        let _ = writeln!(
            output_text,
            "        pointer_size: {}, pointer_alignment: {},",
            target.pointer_size, target.pointer_alignment
        );
        let _ = writeln!(output_text, "    }});");
        let _ = writeln!(
            output_text,
            "    table.simd.registers = {:?};",
            table.simd.registers
        );
        for (field, cost) in [
            ("alu", table.alu),
            ("shift_bitwise", table.shift_bitwise),
            ("mul", table.mul),
            ("madd", table.madd),
            ("msub", table.msub),
            ("select", table.select),
            ("simd.int_alu", table.simd.int_alu),
            ("simd.mul_i16", table.simd.mul_i16),
            ("simd.mla_i16", table.simd.mla_i16),
            ("simd.f32_alu", table.simd.f32_alu),
            ("simd.fp_fma", table.simd.fp_fma),
        ] {
            let _ = writeln!(
                output_text,
                "    table.{field} = OpCost::new({}, {});",
                cost.latency, cost.cycles_per_issue_quarter_cycles
            );
        }
        let _ = writeln!(output_text, "    table\n}};");
        output_text
    }
}

/// Detects the current host CPU architecture.
pub(crate) const fn host_architecture() -> Architecture {
    #[cfg(target_arch = "aarch64")]
    {
        Architecture::Aarch64
    }
    #[cfg(target_arch = "x86_64")]
    {
        Architecture::X86_64
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    {
        Architecture::Wasm64
    }
}

/// Runs the empirical hardware cost calibrator on the current host CPU and
/// returns a full [`HostCalibrationReport`].
pub(crate) fn calibrate_host_cost_table(config: CalibrationConfig) -> HostCalibrationReport {
    let host_arch = host_architecture();
    let baseline = IsaCostTable::for_microarch(target::MicroarchProfile::default_for_target(
        target::NativeTarget::host(),
    ));

    // 1. Measure 1-cycle dependent 64-bit integer `add` baseline.
    let (alu_min_ns, alu_avg_ns) = run_trials(config, 16, bench_alu_dep);
    let cycle_ns = alu_min_ns.max(1e-6);
    let estimated_ghz = 1.0 / cycle_ns;

    let (alu_tput_ns, _) = run_trials(config, 32, bench_alu_tput);
    let alu = make_measurement("alu", alu_min_ns, alu_avg_ns, alu_tput_ns, cycle_ns, 0.0);

    let (shift_min_ns, shift_avg_ns) = run_trials(config, 16, bench_shift_dep);
    let (shift_tput_ns, _) = run_trials(config, 32, bench_shift_tput);
    let shift_bitwise = make_measurement(
        "shift_bitwise",
        shift_min_ns,
        shift_avg_ns,
        shift_tput_ns,
        cycle_ns,
        0.0,
    );

    let (mul_min_ns, mul_avg_ns) = run_trials(config, 16, bench_mul_dep);
    let (mul_tput_ns, _) = run_trials(config, 32, bench_mul_tput);
    let mul = make_measurement("mul", mul_min_ns, mul_avg_ns, mul_tput_ns, cycle_ns, 0.0);

    let (madd_min_ns, madd_avg_ns) = run_trials(config, 16, bench_madd_dep);
    let (madd_tput_ns, _) = run_trials(config, 32, bench_madd_tput);
    let madd = make_measurement(
        "madd",
        madd_min_ns,
        madd_avg_ns,
        madd_tput_ns,
        cycle_ns,
        0.0,
    );

    // Each select step executes `cmp` (1 cyc) + `csel`/`cmov` + `add` (1 cyc) in series.
    let (sel_min_ns, sel_avg_ns) = run_trials(config, 16, bench_select_dep);
    let (sel_tput_ns, _) = run_trials(config, 32, bench_select_tput);
    let select = make_measurement("select", sel_min_ns, sel_avg_ns, sel_tput_ns, cycle_ns, 2.0);

    let (v_alu_min_ns, v_alu_avg_ns) = run_trials(config, 16, bench_simd_i16x8_add_dep);
    let (v_alu_tput_ns, _) = run_trials(config, 32, bench_simd_i16x8_add_tput);
    let simd_int_alu = make_measurement(
        "simd_int_alu",
        v_alu_min_ns,
        v_alu_avg_ns,
        v_alu_tput_ns,
        cycle_ns,
        0.0,
    );

    let (v_mul_min_ns, v_mul_avg_ns) = run_trials(config, 16, bench_simd_i16x8_mul_dep);
    let (v_mul_tput_ns, _) = run_trials(config, 32, bench_simd_i16x8_mul_tput);
    let simd_int_mul = make_measurement(
        "simd_int_mul",
        v_mul_min_ns,
        v_mul_avg_ns,
        v_mul_tput_ns,
        cycle_ns,
        0.0,
    );

    let (v_mla_min_ns, v_mla_avg_ns) = run_trials(config, 16, bench_simd_i16x8_mla_dep);
    let (v_mla_tput_ns, _) = run_trials(config, 32, bench_simd_i16x8_mla_tput);
    let simd_int_mla = make_measurement(
        "simd_int_mla",
        v_mla_min_ns,
        v_mla_avg_ns,
        v_mla_tput_ns,
        cycle_ns,
        0.0,
    );

    let (vf_alu_min_ns, vf_alu_avg_ns) = run_trials(config, 16, bench_simd_f32x4_add_dep);
    let (vf_alu_tput_ns, _) = run_trials(config, 32, bench_simd_f32x4_add_tput);
    let simd_fp_alu = make_measurement(
        "simd_fp_alu",
        vf_alu_min_ns,
        vf_alu_avg_ns,
        vf_alu_tput_ns,
        cycle_ns,
        0.0,
    );

    let (vf_fma_min_ns, vf_fma_avg_ns) = run_trials(config, 16, bench_simd_f32x4_fma_dep);
    let (vf_fma_tput_ns, _) = run_trials(config, 32, bench_simd_f32x4_fma_tput);
    let simd_fp_fma = make_measurement(
        "simd_fp_fma",
        vf_fma_min_ns,
        vf_fma_avg_ns,
        vf_fma_tput_ns,
        cycle_ns,
        0.0,
    );

    // Stack spill + reload round-trip (subtracting 1 cyc for the dependent add).
    let (spill_min_ns, _) = run_trials(config, 16, bench_spill_roundtrip);
    let spill_roundtrip_cycles = (spill_min_ns / cycle_ns - 1.0).max(1.0);
    let gpr_spill = spill_roundtrip_cycles.round().clamp(3.0, 16.0) as u32;
    let vec_spill = gpr_spill.saturating_add(1);

    // The integer benchmark uses eight halfwords. It cannot calibrate
    // four-word multiplies or saturating narrow instructions.
    let mut simd = baseline.simd;
    simd.registers.gpr_spill_cycles = gpr_spill;
    simd.registers.vector_spill_cycles = vec_spill;
    simd.int_alu = simd_int_alu.quantized;
    simd.mul_i16 = simd_int_mul.quantized;
    simd.mla_i16 = simd_int_mla.quantized;
    simd.f32_alu = simd_fp_alu.quantized;
    simd.fp_fma = simd_fp_fma.quantized;
    let calibrated_table = IsaCostTable {
        simd,
        alu: alu.quantized,
        shift_bitwise: shift_bitwise.quantized,
        shifted_alu: baseline.shifted_alu,
        lea_3op: baseline.lea_3op,
        mul: mul.quantized,
        madd: madd.quantized,
        msub: madd.quantized,
        select: select.quantized,
    };

    HostCalibrationReport {
        host_arch,
        estimated_ghz,
        alu,
        shift_bitwise,
        mul,
        madd,
        select,
        simd_int_alu,
        simd_int_mul,
        simd_int_mla,
        simd_fp_alu,
        simd_fp_fma,
        spill_roundtrip_cycles,
        calibrated_table,
        baseline_table: baseline,
    }
}

fn make_measurement(
    name: &'static str,
    min_ns_per_op: f64,
    avg_ns_per_op: f64,
    tput_min_ns_per_op: f64,
    cycle_ns: f64,
    subtract_cycles: f64,
) -> OpMeasurement {
    let latency_cycles = ((min_ns_per_op / cycle_ns) - subtract_cycles).max(1.0);
    let cycles_per_issue = (tput_min_ns_per_op / cycle_ns).max(0.25);
    let quantized = OpCost::new(
        latency_cycles.round().clamp(1.0, 32.0) as u32,
        (cycles_per_issue * 4.0).round().clamp(1.0, 32.0) as u16,
    );
    OpMeasurement {
        name,
        min_ns_per_op,
        avg_ns_per_op,
        latency_cycles,
        cycles_per_issue,
        quantized,
    }
}

fn run_trials(
    config: CalibrationConfig,
    ops_per_iter: usize,
    kernel: fn(usize) -> u64,
) -> (f64, f64) {
    let iters = config.iterations.max(1);
    let total_ops = (iters * ops_per_iter) as f64;

    for _ in 0..config.warmup_trials {
        black_box(kernel(iters));
    }

    let trials = config.trials.max(1);
    let mut min_ns = f64::INFINITY;
    let mut sum_ns = 0.0f64;
    for _ in 0..trials {
        let start = Instant::now();
        black_box(kernel(iters));
        let elapsed_ns = start.elapsed().as_nanos() as f64;
        let ns_per_op = elapsed_ns / total_ops;
        if ns_per_op < min_ns {
            min_ns = ns_per_op;
        }
        sum_ns += ns_per_op;
    }
    (min_ns, sum_ns / trials as f64)
}

#[inline(never)]
fn bench_alu_dep(iters: usize) -> u64 {
    let mut left = black_box(0x1234_5678_9abc_def1u64);
    let mut right = black_box(0x0fed_cba9_8765_4321u64);
    for _ in 0..iters {
        // 16 strictly dependent Fibonacci-pair adds (1 cycle/op critical path).
        for _ in 0..8 {
            left = left.wrapping_add(right);
            right = right.wrapping_add(left);
        }
    }
    left ^ right
}

#[inline(never)]
fn bench_alu_tput(iters: usize) -> u64 {
    let step = black_box(0x9e37_79b9_7f4a_7c15u64);
    let mut lanes = [
        black_box(1u64),
        black_box(2u64),
        black_box(3u64),
        black_box(4u64),
        black_box(5u64),
        black_box(6u64),
        black_box(7u64),
        black_box(8u64),
    ];
    for _ in 0..iters {
        for _ in 0..4 {
            for slot in &mut lanes {
                *slot = slot.wrapping_add(step);
            }
        }
    }
    lanes
        .iter()
        .fold(0u64, |accumulator, &value| accumulator ^ value)
}

#[inline(never)]
fn bench_shift_dep(iters: usize) -> u64 {
    let mut value = black_box(0x1234_5678_9abc_def1u64);
    let rotation = black_box(7u32);
    for _ in 0..iters {
        for _ in 0..16 {
            value = value.rotate_right(rotation);
        }
    }
    value
}

#[inline(never)]
fn bench_shift_tput(iters: usize) -> u64 {
    let rotation = black_box(7u32);
    let mut lanes = [
        black_box(0x11u64),
        black_box(0x22u64),
        black_box(0x33u64),
        black_box(0x44u64),
        black_box(0x55u64),
        black_box(0x66u64),
        black_box(0x77u64),
        black_box(0x88u64),
    ];
    for _ in 0..iters {
        for _ in 0..4 {
            for slot in &mut lanes {
                *slot = slot.rotate_right(rotation);
            }
        }
    }
    lanes
        .iter()
        .fold(0u64, |accumulator, &value| accumulator ^ value)
}

#[inline(never)]
fn bench_mul_dep(iters: usize) -> u64 {
    let mut left = black_box(0x9e37_79b9_7f4a_7c15u64);
    let mut right = black_box(0xbf58_476d_1ce4_e5b9u64);
    for _ in 0..iters {
        for _ in 0..8 {
            left = left.wrapping_mul(right);
            right = right.wrapping_mul(left);
        }
    }
    left ^ right
}

#[inline(never)]
fn bench_mul_tput(iters: usize) -> u64 {
    let mut lane0 = black_box(3u64);
    let mut lane1 = black_box(5u64);
    let mut lane2 = black_box(7u64);
    let mut lane3 = black_box(9u64);
    let mut lane4 = black_box(11u64);
    let mut lane5 = black_box(13u64);
    let mut lane6 = black_box(15u64);
    let mut lane7 = black_box(17u64);
    let mut multiplier = black_box(0x9e37_79b9_7f4a_7c15u64);
    for _ in 0..iters {
        // Vary `multiplier` per unroll step so LLVM cannot fold `multiplier^4`.
        for _ in 0..4 {
            multiplier = multiplier.wrapping_add(2);
            lane0 = lane0.wrapping_mul(multiplier);
            lane1 = lane1.wrapping_mul(multiplier);
            lane2 = lane2.wrapping_mul(multiplier);
            lane3 = lane3.wrapping_mul(multiplier);
            lane4 = lane4.wrapping_mul(multiplier);
            lane5 = lane5.wrapping_mul(multiplier);
            lane6 = lane6.wrapping_mul(multiplier);
            lane7 = lane7.wrapping_mul(multiplier);
        }
    }
    lane0 ^ lane1 ^ lane2 ^ lane3 ^ lane4 ^ lane5 ^ lane6 ^ lane7
}

#[inline(never)]
fn bench_madd_dep(iters: usize) -> u64 {
    let mut left = black_box(0x9e37_79b9_7f4a_7c15u64);
    let mut right = black_box(0xbf58_476d_1ce4_e5b9u64);
    let addend_left = black_box(1u64);
    let addend_right = black_box(3u64);
    for _ in 0..iters {
        for _ in 0..8 {
            left = left.wrapping_mul(right).wrapping_add(addend_left);
            right = right.wrapping_mul(left).wrapping_add(addend_right);
        }
    }
    left ^ right
}

#[inline(never)]
fn bench_madd_tput(iters: usize) -> u64 {
    let mut multiplier = black_box(0x9e37_79b9_7f4a_7c15u64);
    let addend = black_box(0x1234_5678u64);
    let mut lane0 = black_box(3u64);
    let mut lane1 = black_box(5u64);
    let mut lane2 = black_box(7u64);
    let mut lane3 = black_box(9u64);
    let mut lane4 = black_box(11u64);
    let mut lane5 = black_box(13u64);
    let mut lane6 = black_box(15u64);
    let mut lane7 = black_box(17u64);
    for _ in 0..iters {
        for _ in 0..4 {
            multiplier = multiplier.wrapping_add(2);
            lane0 = lane0.wrapping_mul(multiplier).wrapping_add(addend);
            lane1 = lane1.wrapping_mul(multiplier).wrapping_add(addend);
            lane2 = lane2.wrapping_mul(multiplier).wrapping_add(addend);
            lane3 = lane3.wrapping_mul(multiplier).wrapping_add(addend);
            lane4 = lane4.wrapping_mul(multiplier).wrapping_add(addend);
            lane5 = lane5.wrapping_mul(multiplier).wrapping_add(addend);
            lane6 = lane6.wrapping_mul(multiplier).wrapping_add(addend);
            lane7 = lane7.wrapping_mul(multiplier).wrapping_add(addend);
        }
    }
    lane0 ^ lane1 ^ lane2 ^ lane3 ^ lane4 ^ lane5 ^ lane6 ^ lane7
}

#[inline(never)]
fn bench_select_dep(iters: usize) -> u64 {
    let mut value = black_box(0x1234_5678_9abc_def1u64);
    let thresh = black_box(0x8000_0000_0000_0000u64);
    let true_step = black_box(0x9e37_79b9_7f4a_7c15u64);
    let false_step = black_box(0xbf58_476d_1ce4_e5b9u64);
    for _ in 0..iters {
        for _ in 0..16 {
            let when_true = value.wrapping_add(true_step);
            let when_false = value.wrapping_add(false_step);
            value = if value < thresh {
                when_true
            } else {
                when_false
            };
        }
    }
    value
}

#[inline(never)]
fn bench_select_tput(iters: usize) -> u64 {
    let thresh = black_box(0x8000_0000_0000_0000u64);
    let true_step = black_box(0x9e37_79b9u64);
    let false_step = black_box(0xbf58_476du64);
    let mut lanes = [
        black_box(1u64),
        black_box(2u64),
        black_box(3u64),
        black_box(4u64),
        black_box(5u64),
        black_box(6u64),
        black_box(7u64),
        black_box(8u64),
    ];
    for _ in 0..iters {
        for _ in 0..4 {
            for slot in &mut lanes {
                let when_true = slot.wrapping_add(true_step);
                let when_false = slot.wrapping_add(false_step);
                *slot = if *slot < thresh {
                    when_true
                } else {
                    when_false
                };
            }
        }
    }
    lanes
        .iter()
        .fold(0u64, |accumulator, &value| accumulator ^ value)
}

#[inline(always)]
fn v8_add(left: [i16; 8], right: [i16; 8]) -> [i16; 8] {
    [
        left[0].wrapping_add(right[0]),
        left[1].wrapping_add(right[1]),
        left[2].wrapping_add(right[2]),
        left[3].wrapping_add(right[3]),
        left[4].wrapping_add(right[4]),
        left[5].wrapping_add(right[5]),
        left[6].wrapping_add(right[6]),
        left[7].wrapping_add(right[7]),
    ]
}

#[inline(always)]
fn v8_mul(left: [i16; 8], right: [i16; 8]) -> [i16; 8] {
    [
        left[0].wrapping_mul(right[0]),
        left[1].wrapping_mul(right[1]),
        left[2].wrapping_mul(right[2]),
        left[3].wrapping_mul(right[3]),
        left[4].wrapping_mul(right[4]),
        left[5].wrapping_mul(right[5]),
        left[6].wrapping_mul(right[6]),
        left[7].wrapping_mul(right[7]),
    ]
}

#[inline(always)]
fn v8_mla(left: [i16; 8], right: [i16; 8], addend: [i16; 8]) -> [i16; 8] {
    [
        left[0].wrapping_mul(right[0]).wrapping_add(addend[0]),
        left[1].wrapping_mul(right[1]).wrapping_add(addend[1]),
        left[2].wrapping_mul(right[2]).wrapping_add(addend[2]),
        left[3].wrapping_mul(right[3]).wrapping_add(addend[3]),
        left[4].wrapping_mul(right[4]).wrapping_add(addend[4]),
        left[5].wrapping_mul(right[5]).wrapping_add(addend[5]),
        left[6].wrapping_mul(right[6]).wrapping_add(addend[6]),
        left[7].wrapping_mul(right[7]).wrapping_add(addend[7]),
    ]
}

#[inline(never)]
fn bench_simd_i16x8_add_dep(iters: usize) -> u64 {
    let mut left = black_box([1i16, 2, 3, 4, 5, 6, 7, 8]);
    let mut right = black_box([9i16, 10, 11, 12, 13, 14, 15, 16]);
    for _ in 0..iters {
        for _ in 0..8 {
            left = v8_add(left, right);
            right = v8_add(right, left);
        }
    }
    (left[0] as u64) ^ (right[7] as u64)
}

#[inline(never)]
fn bench_simd_i16x8_add_tput(iters: usize) -> u64 {
    let mut addend = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let inc = black_box([1i16; 8]);
    let mut v0 = black_box([1i16; 8]);
    let mut v1 = black_box([2i16; 8]);
    let mut v2 = black_box([3i16; 8]);
    let mut v3 = black_box([4i16; 8]);
    let mut v4 = black_box([5i16; 8]);
    let mut v5 = black_box([6i16; 8]);
    let mut v6 = black_box([7i16; 8]);
    let mut v7 = black_box([8i16; 8]);
    for _ in 0..iters {
        for _ in 0..4 {
            addend = v8_add(addend, inc);
            v0 = v8_add(v0, addend);
            v1 = v8_add(v1, addend);
            v2 = v8_add(v2, addend);
            v3 = v8_add(v3, addend);
            v4 = v8_add(v4, addend);
            v5 = v8_add(v5, addend);
            v6 = v8_add(v6, addend);
            v7 = v8_add(v7, addend);
        }
    }
    (v0[0] ^ v1[0] ^ v2[0] ^ v3[0] ^ v4[0] ^ v5[0] ^ v6[0] ^ v7[0]) as u64
}

#[inline(never)]
fn bench_simd_i16x8_mul_dep(iters: usize) -> u64 {
    let mut left = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let mut right = black_box([19i16, 21, 23, 25, 27, 29, 31, 33]);
    for _ in 0..iters {
        for _ in 0..8 {
            left = v8_mul(left, right);
            right = v8_mul(right, left);
        }
    }
    (left[0] as u64) ^ (right[7] as u64)
}

#[inline(never)]
fn bench_simd_i16x8_mul_tput(iters: usize) -> u64 {
    let mut factor = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let inc = black_box([2i16; 8]);
    let mut v0 = black_box([3i16; 8]);
    let mut v1 = black_box([5i16; 8]);
    let mut v2 = black_box([7i16; 8]);
    let mut v3 = black_box([9i16; 8]);
    let mut v4 = black_box([11i16; 8]);
    let mut v5 = black_box([13i16; 8]);
    let mut v6 = black_box([15i16; 8]);
    let mut v7 = black_box([17i16; 8]);
    for _ in 0..iters {
        for _ in 0..4 {
            factor = v8_add(factor, inc);
            v0 = v8_mul(v0, factor);
            v1 = v8_mul(v1, factor);
            v2 = v8_mul(v2, factor);
            v3 = v8_mul(v3, factor);
            v4 = v8_mul(v4, factor);
            v5 = v8_mul(v5, factor);
            v6 = v8_mul(v6, factor);
            v7 = v8_mul(v7, factor);
        }
    }
    (v0[0] ^ v1[0] ^ v2[0] ^ v3[0] ^ v4[0] ^ v5[0] ^ v6[0] ^ v7[0]) as u64
}

#[inline(never)]
fn bench_simd_i16x8_mla_dep(iters: usize) -> u64 {
    let mut left = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let mut right = black_box([19i16, 21, 23, 25, 27, 29, 31, 33]);
    let addend = black_box([1i16, 3, 5, 7, 9, 11, 13, 15]);
    for _ in 0..iters {
        for _ in 0..8 {
            left = v8_mla(left, right, addend);
            right = v8_mla(right, left, addend);
        }
    }
    (left[0] as u64) ^ (right[7] as u64)
}

#[inline(never)]
fn bench_simd_i16x8_mla_tput(iters: usize) -> u64 {
    let mut multiplier = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let inc = black_box([2i16; 8]);
    let addend = black_box([1i16, 2, 3, 4, 5, 6, 7, 8]);
    let mut v0 = black_box([3i16; 8]);
    let mut v1 = black_box([5i16; 8]);
    let mut v2 = black_box([7i16; 8]);
    let mut v3 = black_box([9i16; 8]);
    let mut v4 = black_box([11i16; 8]);
    let mut v5 = black_box([13i16; 8]);
    let mut v6 = black_box([15i16; 8]);
    let mut v7 = black_box([17i16; 8]);
    for _ in 0..iters {
        for _ in 0..4 {
            multiplier = v8_add(multiplier, inc);
            v0 = v8_mla(v0, multiplier, addend);
            v1 = v8_mla(v1, multiplier, addend);
            v2 = v8_mla(v2, multiplier, addend);
            v3 = v8_mla(v3, multiplier, addend);
            v4 = v8_mla(v4, multiplier, addend);
            v5 = v8_mla(v5, multiplier, addend);
            v6 = v8_mla(v6, multiplier, addend);
            v7 = v8_mla(v7, multiplier, addend);
        }
    }
    (v0[0] ^ v1[0] ^ v2[0] ^ v3[0] ^ v4[0] ^ v5[0] ^ v6[0] ^ v7[0]) as u64
}

#[inline(never)]
fn bench_simd_f32x4_add_dep(iters: usize) -> u64 {
    // Period-6 bounded recurrence: `(a, b) -> (a + b, b - (a + b))` stays finite.
    let mut left = black_box([1.0f32, 2.0, 3.0, 4.0]);
    let mut right = black_box([0.5f32, 1.5, 2.5, 3.5]);
    for _ in 0..iters {
        for _ in 0..8 {
            for lane_index in 0..4 {
                left[lane_index] += right[lane_index];
            }
            for lane_index in 0..4 {
                right[lane_index] -= left[lane_index];
            }
        }
    }
    u64::from(left[0].to_bits()) ^ u64::from(right[3].to_bits())
}

#[inline(never)]
fn bench_simd_f32x4_add_tput(iters: usize) -> u64 {
    let addend = black_box([0.25f32, 0.5, 0.75, 1.0]);
    let mut lanes = [black_box([1.0f32; 4]); 8];
    for _ in 0..iters {
        for _ in 0..4 {
            for vector in &mut lanes {
                for lane_index in 0..4 {
                    vector[lane_index] += addend[lane_index];
                }
            }
        }
    }
    lanes.iter().fold(0u64, |accumulator, vector| {
        accumulator ^ u64::from(vector[0].to_bits())
    })
}

#[inline(never)]
fn bench_simd_f32x4_fma_dep(iters: usize) -> u64 {
    let mut left = black_box([1.0f32, 2.0, 3.0, 4.0]);
    let mut right = black_box([0.5f32, 1.5, 2.5, 3.5]);
    let multiplier = black_box([0.5f32; 4]);
    for _ in 0..iters {
        for _ in 0..8 {
            for lane_index in 0..4 {
                left[lane_index] =
                    left[lane_index].mul_add(multiplier[lane_index], right[lane_index]);
            }
            for lane_index in 0..4 {
                right[lane_index] =
                    right[lane_index].mul_add(multiplier[lane_index], -left[lane_index]);
            }
        }
    }
    u64::from(left[0].to_bits()) ^ u64::from(right[3].to_bits())
}

#[inline(never)]
fn bench_simd_f32x4_fma_tput(iters: usize) -> u64 {
    let multiplier = black_box([0.5f32; 4]);
    let addend = black_box([0.25f32, 0.5, 0.75, 1.0]);
    let mut lanes = [black_box([1.0f32; 4]); 8];
    for _ in 0..iters {
        for _ in 0..4 {
            for vector in &mut lanes {
                for lane_index in 0..4 {
                    vector[lane_index] =
                        vector[lane_index].mul_add(multiplier[lane_index], addend[lane_index]);
                }
            }
        }
    }
    lanes.iter().fold(0u64, |accumulator, vector| {
        accumulator ^ u64::from(vector[0].to_bits())
    })
}

#[inline(never)]
fn bench_spill_roundtrip(iters: usize) -> u64 {
    let mut slot = black_box(0x1234_5678_9abc_def1u64);
    let step = black_box(1u64);
    for _ in 0..iters {
        for _ in 0..16 {
            let slot_reference = black_box(&mut slot);
            *slot_reference = slot_reference.wrapping_add(step);
        }
    }
    slot
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cost_calibrator_produces_valid_non_zero_table() {
        let report = calibrate_host_cost_table(CalibrationConfig::FAST_TEST);
        assert!(
            report.estimated_ghz > 0.0 && report.estimated_ghz.is_finite(),
            "estimated_ghz must be positive and finite, got {}",
            report.estimated_ghz
        );
        assert!(
            report.spill_roundtrip_cycles >= 1.0 && report.spill_roundtrip_cycles.is_finite(),
            "spill_roundtrip_cycles must be >= 1.0, got {}",
            report.spill_roundtrip_cycles
        );
        for measurement in report.measurements() {
            assert!(
                measurement.min_ns_per_op > 0.0 && measurement.min_ns_per_op.is_finite(),
                "{} min_ns_per_op invalid: {}",
                measurement.name,
                measurement.min_ns_per_op
            );
            assert!(
                measurement.quantized.latency >= 1
                    && measurement.quantized.cycles_per_issue_quarter_cycles >= 1,
                "{} quantized cost must be non-zero: {:?}",
                measurement.name,
                measurement.quantized
            );
        }
        let rust_const = report.format_rust_const("CALIBRATED_HOST");
        assert!(rust_const.contains("pub(crate) const CALIBRATED_HOST: Self = {"));
        assert!(rust_const.contains("simd.mla_i16 = OpCost::new("));
        let comparison = report.format_comparison();
        assert!(comparison.contains("simd_int_mla"));
    }

    /// Run in release mode to measure real host CPU latencies and emit a
    /// ready-to-paste `IsaCostTable`:
    /// `mbx test --locked --release -p selected-instructions-to-selected-instructions calibrate_and_print_host_cost_table -- --ignored --nocapture < /dev/null`
    #[test]
    #[ignore]
    fn calibrate_and_print_host_cost_table() {
        let report = calibrate_host_cost_table(CalibrationConfig::FULL_CALIBRATION);
        println!("\n{}", report.format_comparison());
        println!("{}", report.format_rust_const("CALIBRATED_HOST"));
    }
}
