/*
  Auto-calibrated empirical hardware cost-table harness for `dp_extract.rs`.

  Measures the host CPU's actual instruction latencies and reciprocal
  throughputs in 100% safe Rust (`#![forbid(unsafe_code)]`) using calibrated
  dependent-chain and 8-way independent-stream repetition loops:

  - Every measurement is normalized against a dependent 64-bit integer `add`
    chain (which has 1.00-cycle latency on every modern out-of-order CPU:
    Apple M1–M4, Arm Neoverse, AMD Zen, Intel Core). That yields frequency-
    independent cycle counts without platform-specific CSR traps or `unsafe`.
  - Multiple repetition trials take the minimum `ns/op` to eliminate OS
    scheduling jitter.
  - Produces a `HostCalibrationReport` comparing empirical host measurements
    against `IsaCostTable::for_architecture(host_arch)` and formatting a
    ready-to-paste `IsaCostTable` Rust `const` for any new host CPU.
*/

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
    #[allow(dead_code)]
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
    pub(crate) min_ns_per_op: f64,
    pub(crate) avg_ns_per_op: f64,
    pub(crate) latency_cycles: f64,
    pub(crate) recip_throughput_cycles: f64,
    pub(crate) quantized: OpCost,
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
    /// `IsaCostTable::for_architecture(self.host_arch)`.
    pub(crate) fn format_comparison(&self) -> String {
        let mut out = String::new();
        let _ = writeln!(
            out,
            "Host arch: {:?} | Est. clock (1-cyc add): {:.2} GHz | Stack spill round-trip: {:.2} cyc",
            self.host_arch, self.estimated_ghz, self.spill_roundtrip_cycles
        );
        let _ = writeln!(
            out,
            "{:<16} {:>9} {:>9} {:>9} {:>9} {:>10} {:>10}",
            "Op", "Min ns", "Avg ns", "Lat cyc", "Tput cyc", "Calibrated", "Baseline"
        );
        let pairs = [
            (self.alu, self.baseline_table.alu),
            (self.shift_bitwise, self.baseline_table.shift_bitwise),
            (self.mul, self.baseline_table.mul),
            (self.madd, self.baseline_table.madd),
            (self.select, self.baseline_table.select),
            (self.simd_int_alu, self.baseline_table.vec_int_alu),
            (self.simd_int_mul, self.baseline_table.vec_int_mul),
            (self.simd_int_mla, self.baseline_table.vec_int_fma),
            (self.simd_fp_alu, self.baseline_table.vec_fp_alu),
            (self.simd_fp_fma, self.baseline_table.vec_fp_fma),
        ];
        for (m, base) in pairs {
            let _ = writeln!(
                out,
                "{:<16} {:>9.3} {:>9.3} {:>9.2} {:>9.2} {:>4}/{:<4}q4 {:>4}/{:<4}q4",
                m.name,
                m.min_ns_per_op,
                m.avg_ns_per_op,
                m.latency_cycles,
                m.recip_throughput_cycles,
                m.quantized.latency,
                m.quantized.recip_throughput_q4,
                base.latency,
                base.recip_throughput_q4,
            );
        }
        out
    }

    /// Emits a ready-to-paste Rust `IsaCostTable` `const` definition calibrated
    /// from the measured host CPU.
    pub(crate) fn format_rust_const(&self, const_name: &str) -> String {
        let t = &self.calibrated_table;
        let mut out = String::new();
        let _ = writeln!(
            out,
            "// Auto-calibrated on {:?} (~{:.2} GHz, spill round-trip {:.2} cyc):",
            self.host_arch, self.estimated_ghz, self.spill_roundtrip_cycles
        );
        let _ = writeln!(out, "pub(crate) const {const_name}: Self = Self {{");
        let _ = writeln!(out, "    gpr_reg_budget: {},", t.gpr_reg_budget);
        let _ = writeln!(out, "    vec_reg_budget: {},", t.vec_reg_budget);
        let _ = writeln!(
            out,
            "    gpr_spill_penalty_per_reg: {},",
            t.gpr_spill_penalty_per_reg
        );
        let _ = writeln!(
            out,
            "    vec_spill_penalty_per_reg: {},",
            t.vec_spill_penalty_per_reg
        );
        let _ = writeln!(
            out,
            "    alu: OpCost::new({}, {}),",
            t.alu.latency, t.alu.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    shift_bitwise: OpCost::new({}, {}),",
            t.shift_bitwise.latency, t.shift_bitwise.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    shifted_alu: OpCost::new({}, {}),",
            t.shifted_alu.latency, t.shifted_alu.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    lea_3op: OpCost::new({}, {}),",
            t.lea_3op.latency, t.lea_3op.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    mul: OpCost::new({}, {}),",
            t.mul.latency, t.mul.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    madd: OpCost::new({}, {}),",
            t.madd.latency, t.madd.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    msub: OpCost::new({}, {}),",
            t.msub.latency, t.msub.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    select: OpCost::new({}, {}),",
            t.select.latency, t.select.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_zero: OpCost::new({}, {}),",
            t.vec_zero.latency, t.vec_zero.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_int_alu: OpCost::new({}, {}),",
            t.vec_int_alu.latency, t.vec_int_alu.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_int_mul: OpCost::new({}, {}),",
            t.vec_int_mul.latency, t.vec_int_mul.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_int_fma: OpCost::new({}, {}),",
            t.vec_int_fma.latency, t.vec_int_fma.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_fp_alu: OpCost::new({}, {}),",
            t.vec_fp_alu.latency, t.vec_fp_alu.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_fp_mul: OpCost::new({}, {}),",
            t.vec_fp_mul.latency, t.vec_fp_mul.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_fp_fma: OpCost::new({}, {}),",
            t.vec_fp_fma.latency, t.vec_fp_fma.recip_throughput_q4
        );
        let _ = writeln!(
            out,
            "    vec_narrow: OpCost::new({}, {}),",
            t.vec_narrow.latency, t.vec_narrow.recip_throughput_q4
        );
        let _ = writeln!(out, "}};");
        out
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
    let baseline = IsaCostTable::for_architecture(host_arch);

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
    let madd = make_measurement("madd", madd_min_ns, madd_avg_ns, madd_tput_ns, cycle_ns, 0.0);

    // Each select step executes `cmp` (1 cyc) + `csel`/`cmov` + `add` (1 cyc) in series.
    let (sel_min_ns, sel_avg_ns) = run_trials(config, 16, bench_select_dep);
    let (sel_tput_ns, _) = run_trials(config, 32, bench_select_tput);
    let select = make_measurement(
        "select",
        sel_min_ns,
        sel_avg_ns,
        sel_tput_ns,
        cycle_ns,
        2.0,
    );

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

    let calibrated_table = IsaCostTable {
        gpr_reg_budget: baseline.gpr_reg_budget,
        vec_reg_budget: baseline.vec_reg_budget,
        gpr_spill_penalty_per_reg: gpr_spill,
        vec_spill_penalty_per_reg: vec_spill,
        alu: alu.quantized,
        shift_bitwise: shift_bitwise.quantized,
        shifted_alu: baseline.shifted_alu,
        lea_3op: baseline.lea_3op,
        mul: mul.quantized,
        madd: madd.quantized,
        msub: madd.quantized,
        select: select.quantized,
        vec_zero: baseline.vec_zero,
        vec_int_alu: simd_int_alu.quantized,
        vec_int_mul: simd_int_mul.quantized,
        vec_int_fma: simd_int_mla.quantized,
        vec_fp_alu: simd_fp_alu.quantized,
        vec_fp_mul: baseline.vec_fp_mul,
        vec_fp_fma: simd_fp_fma.quantized,
        vec_narrow: simd_int_alu.quantized,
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
    let recip_throughput_cycles = (tput_min_ns_per_op / cycle_ns).max(0.25);
    let quantized = OpCost::new(
        latency_cycles.round().clamp(1.0, 32.0) as u32,
        (recip_throughput_cycles * 4.0).round().clamp(1.0, 32.0) as u16,
    );
    OpMeasurement {
        name,
        min_ns_per_op,
        avg_ns_per_op,
        latency_cycles,
        recip_throughput_cycles,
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
    let mut x = black_box(0x1234_5678_9abc_def1u64);
    let mut y = black_box(0x0fed_cba9_8765_4321u64);
    for _ in 0..iters {
        // 16 strictly dependent Fibonacci-pair adds (1 cycle/op critical path).
        for _ in 0..8 {
            x = x.wrapping_add(y);
            y = y.wrapping_add(x);
        }
    }
    x ^ y
}

#[inline(never)]
fn bench_alu_tput(iters: usize) -> u64 {
    let s = black_box(0x9e37_79b9_7f4a_7c15u64);
    let mut a = [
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
            for slot in &mut a {
                *slot = slot.wrapping_add(s);
            }
        }
    }
    a.iter().fold(0u64, |acc, &v| acc ^ v)
}

#[inline(never)]
fn bench_shift_dep(iters: usize) -> u64 {
    let mut x = black_box(0x1234_5678_9abc_def1u64);
    let r = black_box(7u32);
    for _ in 0..iters {
        for _ in 0..16 {
            x = x.rotate_right(r);
        }
    }
    x
}

#[inline(never)]
fn bench_shift_tput(iters: usize) -> u64 {
    let r = black_box(7u32);
    let mut a = [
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
            for slot in &mut a {
                *slot = slot.rotate_right(r);
            }
        }
    }
    a.iter().fold(0u64, |acc, &v| acc ^ v)
}

#[inline(never)]
fn bench_mul_dep(iters: usize) -> u64 {
    let mut x = black_box(0x9e37_79b9_7f4a_7c15u64);
    let mut y = black_box(0xbf58_476d_1ce4_e5b9u64);
    for _ in 0..iters {
        for _ in 0..8 {
            x = x.wrapping_mul(y);
            y = y.wrapping_mul(x);
        }
    }
    x ^ y
}

#[inline(never)]
fn bench_mul_tput(iters: usize) -> u64 {
    let mut a0 = black_box(3u64);
    let mut a1 = black_box(5u64);
    let mut a2 = black_box(7u64);
    let mut a3 = black_box(9u64);
    let mut a4 = black_box(11u64);
    let mut a5 = black_box(13u64);
    let mut a6 = black_box(15u64);
    let mut a7 = black_box(17u64);
    let mut m = black_box(0x9e37_79b9_7f4a_7c15u64);
    for _ in 0..iters {
        // Vary `m` per unroll step so LLVM cannot fold `m^4`.
        for _ in 0..4 {
            m = m.wrapping_add(2);
            a0 = a0.wrapping_mul(m);
            a1 = a1.wrapping_mul(m);
            a2 = a2.wrapping_mul(m);
            a3 = a3.wrapping_mul(m);
            a4 = a4.wrapping_mul(m);
            a5 = a5.wrapping_mul(m);
            a6 = a6.wrapping_mul(m);
            a7 = a7.wrapping_mul(m);
        }
    }
    a0 ^ a1 ^ a2 ^ a3 ^ a4 ^ a5 ^ a6 ^ a7
}

#[inline(never)]
fn bench_madd_dep(iters: usize) -> u64 {
    let mut x = black_box(0x9e37_79b9_7f4a_7c15u64);
    let mut y = black_box(0xbf58_476d_1ce4_e5b9u64);
    let k1 = black_box(1u64);
    let k2 = black_box(3u64);
    for _ in 0..iters {
        for _ in 0..8 {
            x = x.wrapping_mul(y).wrapping_add(k1);
            y = y.wrapping_mul(x).wrapping_add(k2);
        }
    }
    x ^ y
}

#[inline(never)]
fn bench_madd_tput(iters: usize) -> u64 {
    let mut m = black_box(0x9e37_79b9_7f4a_7c15u64);
    let k = black_box(0x1234_5678u64);
    let mut a0 = black_box(3u64);
    let mut a1 = black_box(5u64);
    let mut a2 = black_box(7u64);
    let mut a3 = black_box(9u64);
    let mut a4 = black_box(11u64);
    let mut a5 = black_box(13u64);
    let mut a6 = black_box(15u64);
    let mut a7 = black_box(17u64);
    for _ in 0..iters {
        for _ in 0..4 {
            m = m.wrapping_add(2);
            a0 = a0.wrapping_mul(m).wrapping_add(k);
            a1 = a1.wrapping_mul(m).wrapping_add(k);
            a2 = a2.wrapping_mul(m).wrapping_add(k);
            a3 = a3.wrapping_mul(m).wrapping_add(k);
            a4 = a4.wrapping_mul(m).wrapping_add(k);
            a5 = a5.wrapping_mul(m).wrapping_add(k);
            a6 = a6.wrapping_mul(m).wrapping_add(k);
            a7 = a7.wrapping_mul(m).wrapping_add(k);
        }
    }
    a0 ^ a1 ^ a2 ^ a3 ^ a4 ^ a5 ^ a6 ^ a7
}

#[inline(never)]
fn bench_select_dep(iters: usize) -> u64 {
    let mut x = black_box(0x1234_5678_9abc_def1u64);
    let thresh = black_box(0x8000_0000_0000_0000u64);
    let a = black_box(0x9e37_79b9_7f4a_7c15u64);
    let b = black_box(0xbf58_476d_1ce4_e5b9u64);
    for _ in 0..iters {
        for _ in 0..16 {
            let t = x.wrapping_add(a);
            let f = x.wrapping_add(b);
            x = if x < thresh { t } else { f };
        }
    }
    x
}

#[inline(never)]
fn bench_select_tput(iters: usize) -> u64 {
    let thresh = black_box(0x8000_0000_0000_0000u64);
    let k1 = black_box(0x9e37_79b9u64);
    let k2 = black_box(0xbf58_476du64);
    let mut a = [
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
            for slot in &mut a {
                let t = slot.wrapping_add(k1);
                let f = slot.wrapping_add(k2);
                *slot = if *slot < thresh { t } else { f };
            }
        }
    }
    a.iter().fold(0u64, |acc, &v| acc ^ v)
}

#[inline(always)]
fn v8_add(a: [i16; 8], b: [i16; 8]) -> [i16; 8] {
    [
        a[0].wrapping_add(b[0]),
        a[1].wrapping_add(b[1]),
        a[2].wrapping_add(b[2]),
        a[3].wrapping_add(b[3]),
        a[4].wrapping_add(b[4]),
        a[5].wrapping_add(b[5]),
        a[6].wrapping_add(b[6]),
        a[7].wrapping_add(b[7]),
    ]
}

#[inline(always)]
fn v8_mul(a: [i16; 8], b: [i16; 8]) -> [i16; 8] {
    [
        a[0].wrapping_mul(b[0]),
        a[1].wrapping_mul(b[1]),
        a[2].wrapping_mul(b[2]),
        a[3].wrapping_mul(b[3]),
        a[4].wrapping_mul(b[4]),
        a[5].wrapping_mul(b[5]),
        a[6].wrapping_mul(b[6]),
        a[7].wrapping_mul(b[7]),
    ]
}

#[inline(always)]
fn v8_mla(a: [i16; 8], b: [i16; 8], c: [i16; 8]) -> [i16; 8] {
    [
        a[0].wrapping_mul(b[0]).wrapping_add(c[0]),
        a[1].wrapping_mul(b[1]).wrapping_add(c[1]),
        a[2].wrapping_mul(b[2]).wrapping_add(c[2]),
        a[3].wrapping_mul(b[3]).wrapping_add(c[3]),
        a[4].wrapping_mul(b[4]).wrapping_add(c[4]),
        a[5].wrapping_mul(b[5]).wrapping_add(c[5]),
        a[6].wrapping_mul(b[6]).wrapping_add(c[6]),
        a[7].wrapping_mul(b[7]).wrapping_add(c[7]),
    ]
}

#[inline(never)]
fn bench_simd_i16x8_add_dep(iters: usize) -> u64 {
    let mut a = black_box([1i16, 2, 3, 4, 5, 6, 7, 8]);
    let mut b = black_box([9i16, 10, 11, 12, 13, 14, 15, 16]);
    for _ in 0..iters {
        for _ in 0..8 {
            a = v8_add(a, b);
            b = v8_add(b, a);
        }
    }
    (a[0] as u64) ^ (b[7] as u64)
}

#[inline(never)]
fn bench_simd_i16x8_add_tput(iters: usize) -> u64 {
    let mut k = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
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
            k = v8_add(k, inc);
            v0 = v8_add(v0, k);
            v1 = v8_add(v1, k);
            v2 = v8_add(v2, k);
            v3 = v8_add(v3, k);
            v4 = v8_add(v4, k);
            v5 = v8_add(v5, k);
            v6 = v8_add(v6, k);
            v7 = v8_add(v7, k);
        }
    }
    (v0[0] ^ v1[0] ^ v2[0] ^ v3[0] ^ v4[0] ^ v5[0] ^ v6[0] ^ v7[0]) as u64
}

#[inline(never)]
fn bench_simd_i16x8_mul_dep(iters: usize) -> u64 {
    let mut a = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let mut b = black_box([19i16, 21, 23, 25, 27, 29, 31, 33]);
    for _ in 0..iters {
        for _ in 0..8 {
            a = v8_mul(a, b);
            b = v8_mul(b, a);
        }
    }
    (a[0] as u64) ^ (b[7] as u64)
}

#[inline(never)]
fn bench_simd_i16x8_mul_tput(iters: usize) -> u64 {
    let mut k = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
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
            k = v8_add(k, inc);
            v0 = v8_mul(v0, k);
            v1 = v8_mul(v1, k);
            v2 = v8_mul(v2, k);
            v3 = v8_mul(v3, k);
            v4 = v8_mul(v4, k);
            v5 = v8_mul(v5, k);
            v6 = v8_mul(v6, k);
            v7 = v8_mul(v7, k);
        }
    }
    (v0[0] ^ v1[0] ^ v2[0] ^ v3[0] ^ v4[0] ^ v5[0] ^ v6[0] ^ v7[0]) as u64
}

#[inline(never)]
fn bench_simd_i16x8_mla_dep(iters: usize) -> u64 {
    let mut a = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let mut b = black_box([19i16, 21, 23, 25, 27, 29, 31, 33]);
    let k = black_box([1i16, 3, 5, 7, 9, 11, 13, 15]);
    for _ in 0..iters {
        for _ in 0..8 {
            a = v8_mla(a, b, k);
            b = v8_mla(b, a, k);
        }
    }
    (a[0] as u64) ^ (b[7] as u64)
}

#[inline(never)]
fn bench_simd_i16x8_mla_tput(iters: usize) -> u64 {
    let mut m = black_box([3i16, 5, 7, 9, 11, 13, 15, 17]);
    let inc = black_box([2i16; 8]);
    let k = black_box([1i16, 2, 3, 4, 5, 6, 7, 8]);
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
            m = v8_add(m, inc);
            v0 = v8_mla(v0, m, k);
            v1 = v8_mla(v1, m, k);
            v2 = v8_mla(v2, m, k);
            v3 = v8_mla(v3, m, k);
            v4 = v8_mla(v4, m, k);
            v5 = v8_mla(v5, m, k);
            v6 = v8_mla(v6, m, k);
            v7 = v8_mla(v7, m, k);
        }
    }
    (v0[0] ^ v1[0] ^ v2[0] ^ v3[0] ^ v4[0] ^ v5[0] ^ v6[0] ^ v7[0]) as u64
}

#[inline(never)]
fn bench_simd_f32x4_add_dep(iters: usize) -> u64 {
    // Period-6 bounded recurrence: `(a, b) -> (a + b, b - (a + b))` stays finite.
    let mut a = black_box([1.0f32, 2.0, 3.0, 4.0]);
    let mut b = black_box([0.5f32, 1.5, 2.5, 3.5]);
    for _ in 0..iters {
        for _ in 0..8 {
            for i in 0..4 {
                a[i] += b[i];
            }
            for i in 0..4 {
                b[i] -= a[i];
            }
        }
    }
    u64::from(a[0].to_bits()) ^ u64::from(b[3].to_bits())
}

#[inline(never)]
fn bench_simd_f32x4_add_tput(iters: usize) -> u64 {
    let k = black_box([0.25f32, 0.5, 0.75, 1.0]);
    let mut lanes = [black_box([1.0f32; 4]); 8];
    for _ in 0..iters {
        for _ in 0..4 {
            for v in &mut lanes {
                for i in 0..4 {
                    v[i] += k[i];
                }
            }
        }
    }
    lanes
        .iter()
        .fold(0u64, |acc, v| acc ^ u64::from(v[0].to_bits()))
}

#[inline(never)]
fn bench_simd_f32x4_fma_dep(iters: usize) -> u64 {
    let mut a = black_box([1.0f32, 2.0, 3.0, 4.0]);
    let mut b = black_box([0.5f32, 1.5, 2.5, 3.5]);
    let m = black_box([0.5f32; 4]);
    for _ in 0..iters {
        for _ in 0..8 {
            for i in 0..4 {
                a[i] = a[i].mul_add(m[i], b[i]);
            }
            for i in 0..4 {
                b[i] = b[i].mul_add(m[i], -a[i]);
            }
        }
    }
    u64::from(a[0].to_bits()) ^ u64::from(b[3].to_bits())
}

#[inline(never)]
fn bench_simd_f32x4_fma_tput(iters: usize) -> u64 {
    let m = black_box([0.5f32; 4]);
    let k = black_box([0.25f32, 0.5, 0.75, 1.0]);
    let mut lanes = [black_box([1.0f32; 4]); 8];
    for _ in 0..iters {
        for _ in 0..4 {
            for v in &mut lanes {
                for i in 0..4 {
                    v[i] = v[i].mul_add(m[i], k[i]);
                }
            }
        }
    }
    lanes
        .iter()
        .fold(0u64, |acc, v| acc ^ u64::from(v[0].to_bits()))
}

#[inline(never)]
fn bench_spill_roundtrip(iters: usize) -> u64 {
    let mut slot = black_box(0x1234_5678_9abc_def1u64);
    let step = black_box(1u64);
    for _ in 0..iters {
        for _ in 0..16 {
            let p = black_box(&mut slot);
            *p = p.wrapping_add(step);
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
        for m in report.measurements() {
            assert!(
                m.min_ns_per_op > 0.0 && m.min_ns_per_op.is_finite(),
                "{} min_ns_per_op invalid: {}",
                m.name,
                m.min_ns_per_op
            );
            assert!(
                m.quantized.latency >= 1 && m.quantized.recip_throughput_q4 >= 1,
                "{} quantized cost must be non-zero: {:?}",
                m.name,
                m.quantized
            );
        }
        let rust_const = report.format_rust_const("CALIBRATED_HOST");
        assert!(rust_const.contains("pub(crate) const CALIBRATED_HOST: Self = Self {"));
        assert!(rust_const.contains("vec_int_fma: OpCost::new("));
        let cmp = report.format_comparison();
        assert!(cmp.contains("simd_int_mla"));
    }

    /// Run in release mode to measure real host CPU latencies and emit a
    /// ready-to-paste `IsaCostTable`:
    /// `mbx test --locked --release -p selected-instructions-to-selected-instructions calibrate_and_print_host_cost_table -- --ignored --nocapture < /dev/null`
    #[test]
    #[ignore]
    fn calibrate_and_print_host_cost_table() {
        let report = calibrate_host_cost_table(CalibrationConfig::FULL_CALIBRATION);
        println!("\n{}", report.format_comparison());
        println!("{}", report.format_rust_const("AARCH64_M4_NEOVERSE"));
    }
}
