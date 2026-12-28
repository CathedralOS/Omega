// We lower a register-allocated selected instruction program into a sealed
// post-allocation physical machine plan and run the post-allocation optimization
// phase over that plan before sealing it.
//
// During register allocation in native stage 07, virtual registers received physical
// register views (`rax`, `x0`, `xmm1`), and pre-allocation machine effects were
// verified against the target register environment. However, each selected
// instruction still listed a family of candidate machine alternatives rather than
// one chosen physical instruction form, and its operand footprints still needed to
// be projected onto concrete physical storage, read, and write units.
//
// Our stage (`stage_optimized_post_allocation_machine_plan`) lowers functions in
// parallel, each in one visit, and then seals the program:
//
//     AllocatedProgramFacts (including its register environment)
//       |
//       |  plan::compute_post_allocation_machine_plan, for each function:
//       |    1. derive its machine effects from the admitted catalog
//       |    2. bind every operand to its home view's physical units and every
//       |       instruction to its unique applicable baseline alternative
//       |       (:UniqueApplicableChoice)
//       |    3. rewrite instructions onto ISA-declared OptimizationSelected forms
//       |       when their extra clobbered units are proved dead
//       |       (:DeclaredFormLiveness)
//       |    4. release the effects
//       v
//     PostAllocationMachinePlan + PostAllocationMachineOptimizationRun
//       |
//       |  ValidatedPostAllocationMachinePlan::new (:PostAllocationCustody)
//       v
//     PostAllocationMachineOutput { program: MachineBody, replay: Option<RetainedPostAllocationMachine> }
//
// We never inspect prior rewrite history to choose a different construction
// route, and we never synthesize machine encodings outside the target ISA's
// declared alternative catalog.

// Why we separate baseline alternative choice from post-allocation optimization:
//
// During baseline construction (`:UniqueApplicableChoice`), target applicability
// must identify a single legal alternative from the operand aliasing pattern
// alone (for example, whether an x86-64 two-address destination aliases the left
// source, the right source, both, or neither). Alternatives that clobber extra
// physical units not written by the baseline form — such as replacing a 10-byte
// `mov r64, 0` with a 3-byte `xor r32, r32` that clobbers `rflags` — cannot be
// chosen by local operand aliasing alone because they are only sound when those
// extra units are dead after the instruction.
//
// By constructing the complete physical unit footprint of a function first, our
// post-allocation optimization phase (`:DeclaredFormLiveness`) can compute exact
// physical-unit liveness directly over that function without reaching back to
// virtual-register live ranges or reading any other function. Both baseline construction and
// optimization-selected forms draw from the same ISA alternative table, keeping
// target instruction definitions in one place.

// Provenance and custody boundaries:
//
// We consume `RetainedAllocation` within native stage 07, including its settled
// preservation requirements and register environment. We publish `MachineBody`
// (`representations/post-allocation-machine/published`) for stage 09 frame
// planning, and return `RetainedPostAllocationMachine` separately only when the
// body retains stage inputs for explicit verification (`FixedFrameCorrespondence`).
// The common encoder (`native-encoding`) and backend machine emission read its
// current `PostAllocationMachineProgram`. That form owns physical choices and
// shares the exact unchanged function instruction/contract chunks. It retains no
// selected-program container or allocation callback.

macro_rules! stage_error_display {
    ($error:ty, $stage:literal) => {
        impl std::fmt::Display for $error {
            fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(formatter, "{}: {self:?}", $stage)
            }
        }

        impl std::error::Error for $error {}
    };
}

macro_rules! copied_accessors {
    ($($(#[$meta:meta])* $name:ident : $ty:ty),* $(,)?) => {
        $(
            $(#[$meta])*
            pub const fn $name(&self) -> $ty {
                self.$name
            }
        )*
    };
}

macro_rules! borrowed_accessors {
    ($($(#[$meta:meta])* $name:ident : $ty:ty),* $(,)?) => {
        $(
            $(#[$meta])*
            pub const fn $name(&self) -> &$ty {
                &self.$name
            }
        )*
    };
}

pub(crate) mod optimization;
pub(crate) mod plan;

use selected_instruction_analyses::{derive_machine_effects, prepared_machine_effect_catalog};
use std::sync::Arc;

use optimization::{
    DeclaredFormRules, PostAllocationMachineOptimizationError, PostAllocationMachineOptimizationRun,
};
use plan::{PlanSources, compute_post_allocation_machine_plan};
use plan::{PostAllocationMachineError, ValidatedPostAllocationMachinePlan};

/// Lower the admitted allocation into a sealed `MachineBody` directly,
/// retaining replay evidence only when the body requested independent audit.
pub(crate) fn stage_optimized_post_allocation_machine_plan(
    allocated: &crate::allocation::RetainedAllocation,
) -> Result<PostAllocationMachineOutput, OptimizedPostAllocationMachinePipelineError> {
    let allocation = allocated.facts();
    let environment = allocation.environment;
    let rules = DeclaredFormRules::resolve(
        allocation.publication.selections(),
        allocation.selected.plan.target.architecture,
    )
    .map_err(OptimizedPostAllocationMachinePipelineError::Optimization)?;
    let machine_effects = |error| {
        OptimizedPostAllocationMachinePipelineError::PostAllocation(
            PostAllocationMachineError::MachineEffects(error),
        )
    };
    let catalog =
        prepared_machine_effect_catalog(allocation.selected.plan.target, environment.constraints())
            .map_err(machine_effects)?;
    let selected = allocated.selected();
    let effects =
        derive_machine_effects(&selected, environment, &catalog).map_err(machine_effects)?;
    let (machine, optimization) = compute_post_allocation_machine_plan(
        &PlanSources {
            allocation,
            register_environment: environment.identity(),
            physical: environment.physical(),
            constraints: environment.constraints(),
            effects: &effects,
        },
        &rules,
        allocation.publication.budget(),
    )?;
    let machine = ValidatedPostAllocationMachinePlan::new(machine);
    let mut current = post_allocation_machine::PostAllocationMachineProgram {
        contracts: Arc::clone(&allocation.selected.plan.contracts),
        psi: allocation.selected.plan.psi,
        work_schedule: allocation.selected.work_schedule,
        entry: allocation.selected.plan.entry,
        machine: machine.shared_plan(),
        environment: environment.clone(),
        preservation: allocation.preservation.clone(),
        publication: Arc::clone(allocation.publication),
        phase: post_allocation_machine::PostAllocationMachinePhaseReceipt::from_parts(
            optimization.complete_selection(),
            optimization.phase_selections(),
        ),
        functions: allocation.selected.plan.functions.clone(),
        identity: [0; 32],
    };
    current.identity = current.recomputed_identity();
    let body = Arc::clone(allocated.body_facts());
    let replay = body
        .retains_stage_inputs()
        .then_some(RetainedPostAllocationMachine {
            identity: current.identity,
            machine,
            optimization,
        });
    Ok(PostAllocationMachineOutput {
        body,
        current,
        replay,
    })
}

#[derive(Debug)]
pub(crate) struct PostAllocationMachineOutput {
    pub(crate) body: Arc<physical_program::NativeBodyFacts>, // Shared native body metadata carried forward from allocation.
    pub(crate) current: post_allocation_machine::PostAllocationMachineProgram, // Sealed post-allocation program with recomputed identity hash.
    pub(crate) replay: Option<RetainedPostAllocationMachine>, // Populated only when `body.retains_stage_inputs()` is true.
}

/// Optional replay evidence retained by stage 07 when the body requests
/// independent verification (`FixedFrameCorrespondence`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RetainedPostAllocationMachine {
    identity: [u8; 32],
    machine: ValidatedPostAllocationMachinePlan, // Sealed post-allocation physical machine plan.
    optimization: PostAllocationMachineOptimizationRun, // Post-allocation optimization phase run evidence.
}

impl RetainedPostAllocationMachine {
    pub(crate) fn from_streamed_parts(
        identity: [u8; 32],
        machine: ValidatedPostAllocationMachinePlan,
        optimization: PostAllocationMachineOptimizationRun,
    ) -> Self {
        Self {
            identity,
            machine,
            optimization,
        }
    }

    pub const fn current_identity(&self) -> [u8; 32] {
        self.identity
    }

    borrowed_accessors! {
        machine: ValidatedPostAllocationMachinePlan,
        optimization: PostAllocationMachineOptimizationRun,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OptimizedPostAllocationMachinePipelineError {
    PostAllocation(PostAllocationMachineError),
    Optimization(PostAllocationMachineOptimizationError),
}

stage_error_display!(
    OptimizedPostAllocationMachinePipelineError,
    "optimized post-allocation machine staging failed"
);

impl OptimizedPostAllocationMachinePipelineError {
    /// The selected optimization that this target has no implementation of, when that is
    /// why staging failed.
    pub fn unimplemented_optimization(&self) -> Option<optimization_core::Optimization> {
        match self {
            Self::Optimization(
                PostAllocationMachineOptimizationError::NoExecutor { optimization }
                | PostAllocationMachineOptimizationError::TargetMismatch { optimization, .. },
            ) => Some(*optimization),
            Self::PostAllocation(_) | Self::Optimization(_) => None,
        }
    }
}
