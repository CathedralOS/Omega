// Acyclic e-graph (`aegraph`) and Sethi-Ullman register-pressure-aware DP
// optimizer over pure basic-block expression DAGs. We run on virtual-register
// selected instructions — after target ISA selection and before physical
// register allocation — on AArch64 and x86-64. Each basic block is partitioned
// into maximal pure, side-effect-free, non-trapping scalar and packed expression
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

// Provenance: unit tests and benchmarks live under `tests/`, and the empirical
// host cost calibrator lives in `cost_calibrator.rs`.

pub(crate) mod admission;
mod body;
#[path = "byte_cost/byte_cost.rs"]
mod byte_cost;
#[cfg(test)]
mod byte_oracle;
mod copy_validation;
#[cfg(test)]
pub(crate) mod cost_calibrator;
#[cfg(test)]
#[path = "tests/dag_oracle.rs"]
mod dag_oracle;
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
pub(crate) mod numbering;
mod placement;
mod pure;
#[cfg(test)]
#[path = "tests/pure_coverage.rs"]
mod pure_coverage;
mod region;
#[cfg(test)]
#[path = "tests/region_benchmarks.rs"]
mod region_benchmarks;
pub(crate) mod rewrites;
mod skeleton;
#[cfg(test)]
#[path = "tests/mod_tests.rs"]
mod tests;
#[cfg(test)]
#[path = "tests/truncation_tests.rs"]
mod truncation_tests;
#[path = "analysis/visibility.rs"]
mod visibility;
#[path = "analysis/vreg_ranges.rs"]
mod vreg_ranges;
#[cfg(test)]
#[path = "tests/wide_tests.rs"]
mod wide_tests;

pub(crate) use self::body::{AeGraphBodyScratch, AeGraphTarget};
pub(crate) use self::emit_rows::EmitRows;
pub(crate) use entry_ranges::EntryRanges;

#[cfg(test)]
use self::admission::is_pure_aegraph_inst;
use self::body::graph_event;
use self::dp_extract::DpExtraction;
#[cfg(test)]
use self::dp_extract::TargetCostModel;
use self::egraph::{AeGraph, EClassId, ENode, RegFileClass};
use self::emit_rows::integer_value_to_u64;
#[cfg(test)]
use self::emit_rows::{checked_arithmetic_kind, make_operands};
use self::liveness::LiveImplicitUnits;
#[cfg(test)]
use self::region::RegionContext;
#[cfg(test)]
use self::region::RegionScratch;
#[cfg(test)]
use operation_evidence::value_ranges::MachineValueRanges;
#[cfg(test)]
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess};
#[cfg(test)]
use register_model::{RegisterConstraintKey, RegisterInstructionConstraint};
#[cfg(test)]
use selected_instructions::VirtualRegisterOrigin;
#[cfg(test)]
use selected_instructions::{SelectedConstraintKeys, VirtualRegister};
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, VirtualRegisterId,
};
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
    let architecture = environment.physical().model().architecture;
    if !matches!(architecture, Architecture::Aarch64 | Architecture::X86_64) {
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
    let target = AeGraphTarget {
        environment,
        keys,
        gpr64_class,
        proved_value_ranges,
        model,
        machine,
        known_has_candidate: false,
        emit_rows: None,
    };
    // Run the full region optimizer as a differential oracle for the scalar,
    // SIMD, range, lookback and barrier fixtures using this test entry point.
    let mut reference = function.clone();
    let changed = AeGraphBodyScratch::default().optimize_function(function, target);
    {
        let mut full = AeGraphBodyScratch::default();
        full.force_regions = true;
        assert_eq!(changed, full.optimize_function(&mut reference, target));
        assert_eq!(*function, reference);
    }
    changed
}

impl AeGraphBodyScratch {
    /// Optimizes pure basic-block expression DAGs in `function` reusing `self`'s
    /// per-worker scratch buffers.
    pub(crate) fn optimize_function(
        &mut self,
        function: &mut SelectedFunction,
        target: AeGraphTarget<'_>,
    ) -> bool {
        if function.payloads.has_secret_registers() || function.has_explicit_aarch64_timing_ops() {
            return false;
        }
        self.optimize_graph_body(function, target)
    }
}
