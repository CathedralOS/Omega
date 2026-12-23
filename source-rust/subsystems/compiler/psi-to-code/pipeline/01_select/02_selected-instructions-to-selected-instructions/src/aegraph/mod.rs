// Acyclic e-graph (`aegraph`) and Sethi-Ullman register-pressure-aware DP
// optimizer over pure basic-block expression DAGs. We run on virtual-register
// selected instructions — after target ISA selection and before physical
// register allocation — on AArch64 and x86-64. Each basic block is partitioned
// into maximal pure, side-effect-free, non-trapping 64-bit scalar expression
// regions separated by barriers; with `SelectedRegionLookback`, we also try
// folding the preceding region's final pure producer into its consumers across
// independent loads and address ops (`analysis/visibility.rs`) without pulling
// the intervening instructions into the graph. Inside each region we build a
// flat-arena acyclic e-graph (`egraph.rs`), seed Stage-03 `ProvedValueRanges`
// intervals for single-def entry parameters and constants, run up to
// `MAX_SATURATION_ITERS` rounds of target-aware algebraic and strength-reduction
// rewrites (`rewrites.rs`), and pick between single- and multi-root schedules
// using sharing- and register-pressure-aware extraction (`dp_extract/`). Native
// SIMD placements rank dependency length, issue demand, and estimated spills
// before encoded bytes; x86 scalar regions compare excess GPR demand before size.

// Scope boundary: we do not rewrite across memory accesses, calls, branches,
// traps, flag-defining or flag-reading instructions, multi-def or fixed/tied
// operand instructions, or boundary settlements. Targets other than AArch64 and
// x86-64 (such as Wasm64) return `false` immediately without touching the
// function.

// Provenance: unit tests and benchmarks live under `tests/`, the empirical host
// cost calibrator and byte-level correspondence/replay harnesses live under
// `bytes/`, and optional profiling/trial instrumentation is gated behind the
// `dag-bytes`, `dag-profile`, and `dag-trial` crate features.

mod admission;
mod body;
#[cfg(feature = "dag-bytes")]
#[path = "bytes/byte_capture.rs"]
mod byte_capture;
#[path = "bytes/byte_cost/byte_cost.rs"]
mod byte_cost;
#[cfg(all(test, feature = "dag-bytes"))]
#[path = "bytes/byte_matrix.rs"]
mod byte_matrix;
#[cfg(test)]
#[path = "bytes/byte_oracle.rs"]
mod byte_oracle;
#[cfg(test)]
#[path = "bytes/byte_placement.rs"]
mod byte_placement;
#[cfg(test)]
#[path = "bytes/byte_replay/byte_replay.rs"]
mod byte_replay;
#[cfg(test)]
#[path = "bytes/byte_report.rs"]
mod byte_report;
#[cfg(test)]
#[path = "bytes/byte_site_replay/byte_site_replay.rs"]
mod byte_site_replay;
#[cfg(feature = "dag-bytes")]
#[path = "bytes/byte_sites/byte_sites.rs"]
pub(crate) mod byte_sites;
#[path = "bytes/copy_validation.rs"]
mod copy_validation;
#[cfg(test)]
#[path = "bytes/cost_calibrator.rs"]
pub(crate) mod cost_calibrator;
#[cfg(any(test, feature = "dag-profile"))]
#[path = "tests/dag_oracle.rs"]
mod dag_oracle;
#[cfg(feature = "dag-profile")]
mod dag_profile;
#[cfg(test)]
#[path = "tests/dag_tests.rs"]
mod dag_tests;
#[path = "dp_extract/dp_extract.rs"]
pub(crate) mod dp_extract;
pub(crate) mod egraph;
mod emit_rows;
#[cfg(test)]
#[path = "tests/encoded_cost_tests.rs"]
mod encoded_cost_tests;
#[path = "analysis/entry_ranges.rs"]
mod entry_ranges;
#[cfg(test)]
#[path = "tests/entry_tests.rs"]
mod entry_tests;
#[path = "analysis/known_bits.rs"]
mod known_bits;
#[path = "analysis/liveness.rs"]
mod liveness;
#[cfg(test)]
#[path = "noltis/noltis.rs"]
mod noltis;
mod placement;
mod region;
#[cfg(test)]
#[path = "tests/region_benchmarks.rs"]
mod region_benchmarks;
pub(crate) mod rewrites;
#[cfg(any(test, feature = "dag-profile"))]
mod schedule_oracle;
#[cfg(test)]
#[path = "tests/mod_tests.rs"]
mod tests;
#[cfg(feature = "dag-trial")]
#[path = "trial/trial.rs"]
pub(crate) mod trial;
#[cfg(test)]
#[path = "tests/truncation_tests.rs"]
mod truncation_tests;
#[path = "analysis/visibility.rs"]
mod visibility;
#[path = "analysis/vreg_ranges.rs"]
mod vreg_ranges;

pub(crate) use self::body::AeGraphBodyScratch;
pub(crate) use entry_ranges::EntryRanges;

#[cfg(test)]
use self::admission::is_pure_aegraph_inst;
#[cfg(feature = "dag-trial")]
use self::body::optimize_graph_body;
use self::body::{graph_event, optimize_graph_body_with_scratch};
use self::dp_extract::{DpExtraction, TargetCostModel};
use self::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use self::emit_rows::{EmitRows, integer_value_to_u64};
#[cfg(test)]
use self::emit_rows::{checked_arithmetic_kind, make_operands, merge_provenance_into};
use self::liveness::LiveImplicitUnits;
#[cfg(any(test, feature = "dag-bytes"))]
use self::region::RegionScratch;
#[cfg(test)]
use self::region::optimize_pure_region;
#[cfg(feature = "dag-profile")]
use self::region::schedule_peak_live_regs;
#[cfg(any(test, feature = "dag-bytes"))]
use operation_evidence::value_ranges::MachineValueRanges;
use register_environment::ValidatedTargetRegisterEnvironment;
#[cfg(feature = "dag-bytes")]
use register_model::RegisterUnitId;
use register_model::{RegisterClassId, RegisterOperandAccess};
#[cfg(test)]
use register_model::{RegisterConstraintKey, RegisterInstructionConstraint};
#[cfg(test)]
use selected_instructions::VirtualRegister;
#[cfg(any(test, feature = "dag-bytes"))]
use selected_instructions::VirtualRegisterOrigin;
#[cfg(feature = "dag-bytes")]
use selected_instructions::compaction::{EdgeRegister, successor_registers};
use selected_instructions::{
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, VirtualRegisterId,
};
#[cfg(feature = "dag-bytes")]
use selected_instructions::{terminator_instruction, terminator_successors};
#[cfg(test)]
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::Architecture;

const MAX_SATURATION_ITERS: usize = 3;

/// Optimizes pure basic-block expression DAGs in `function` using the acyclic
/// e-graph and Sethi-Ullman register-pressure-aware DP extractor.
///
/// Returns `true` if any basic block was rewritten.
#[cfg(test)]
pub(crate) fn optimize_function_aegraph(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<EntryRanges<'_>>,
) -> bool {
    let arch = environment.physical().model().architecture;
    if !matches!(arch, Architecture::Aarch64 | Architecture::X86_64) {
        return false;
    }
    let model = TargetCostModel::for_target(environment.target());
    let machine =
        selected_instruction_analyses::FunctionMachineContext::baseline(function, environment);
    optimize_function_aegraph_with_model(
        function,
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        &model,
        &machine,
    )
}

/// Variant taking an explicit [`TargetCostModel`] (used by unit tests to test
/// configurable register budgets and spill penalties).
#[cfg(test)]
pub(crate) fn optimize_function_aegraph_with_model(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<EntryRanges<'_>>,
    model: &TargetCostModel,
    machine: &selected_instruction_analyses::FunctionMachineContext,
) -> bool {
    let mut scratch = AeGraphBodyScratch::default();
    optimize_function_aegraph_with_scratch(
        function,
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        model,
        machine,
        &mut scratch,
    )
}

/// Variant taking both an explicit [`TargetCostModel`] and recycled per-worker
/// [`AeGraphBodyScratch`] buffers.
#[allow(clippy::too_many_arguments)]
pub(crate) fn optimize_function_aegraph_with_scratch(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    gpr64_class: RegisterClassId,
    proved_value_ranges: Option<EntryRanges<'_>>,
    model: &TargetCostModel,
    machine: &selected_instruction_analyses::FunctionMachineContext,
    scratch: &mut AeGraphBodyScratch,
) -> bool {
    #[cfg(feature = "dag-trial")]
    return trial::reuse::optimize(
        function,
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        model,
        |function| {
            optimize_graph_body(
                function,
                environment,
                keys,
                gpr64_class,
                proved_value_ranges,
                model,
                machine,
            )
        },
    );
    #[cfg(not(feature = "dag-trial"))]
    optimize_graph_body_with_scratch(
        function,
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        model,
        machine,
        scratch,
    )
}
