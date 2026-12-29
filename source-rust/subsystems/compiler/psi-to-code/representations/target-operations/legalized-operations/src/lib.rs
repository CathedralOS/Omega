//! Target-legal execution plans consumed by native instruction selection.
//!
//! Legacy wrapper modules (`legality`) and self-re-exports have been removed;
//! import `LegalizedExactIntegerOperator` directly from `legalized_operations`:
//!
//! ```compile_fail,E0432
//! use legalized_operations::legality;
//! ```
#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Target-legal execution plans consumed by native instruction selection.
//
// After `target-operations` resolves calling policies, boundary bindings, and
// structural storage shapes, legalization lowers abstract operations into
// target-legal scalar and Unit instruction graphs (`LegalizedOperationPlan`).
// Each `LegalizedScalarFunction` carries its evaluated `CallPlan`, explicit
// scalar and structural parameter contracts, ordered basic blocks of
// target-legal instructions (`LegalizedScalarInstruction`), and explicit
// control-flow terminators (`LegalizedScalarTerminator`). Once preparation
// populates `execution` and verifies root identity and invariant-parameter
// ordering, `PreparedExecutionPlan::seal` pairs the plan with a
// `PreparationReceipt` for downstream instruction selection.

// Why we retain both semantic contracts and concrete target placements:
// instruction selection and register allocation need concrete ABI placements,
// resolved byte offsets, and explicit runtime index strides, whereas
// independent stage verification must check that every target operation still
// honors its Terminal Psi source contract and accepted obligation facts.
// Carrying `LegalizedStructuralContract`, `NativeCallOrigin`, and
// `AcceptedObligationFactIdentity` alongside the instruction graph lets
// downstream verifiers audit the stage boundary without re-running legalization.

// Module map: start with `LegalizedOperationPlan` and `PreparedExecutionPlan`
// here, then follow function graphs in `control_flow`, call contracts in
// `calls`, function ABIs in `function_abi`, structural layout inputs in
// `structural_inputs`, and target/interrupt geometry in `native_geometry` and
// `installed_interrupt_geometry`.

use optimization_core::{OptimizationUnitIdentity, OptimizationValidatorIdentity};
use semantic_vocabulary::{MachineId, ValueId, WorkScheduleIdentity};
use target::NativeTarget;
use terminal_psi::TerminalPsiIdentity;

pub mod function_abi;
pub use function_abi::LegalizedFunctionAbi;
pub use optimization_core::function_ranges;
pub mod installed_interrupt_geometry;
pub mod native_geometry;
pub mod structural_inputs;

/// The single dominating scalar that replaced a block parameter after
/// legalization checked every reachable input, including back edges.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InvariantScalarParameter {
    pub machine: MachineId,
    pub parameter: ValueId,
    pub root: ValueId,
}

#[derive(Debug, Clone, Eq)]
pub struct LegalizedOperationPlan {
    pub psi: TerminalPsiIdentity,
    pub optimization_unit: OptimizationUnitIdentity,
    pub work_schedule: WorkScheduleIdentity,
    pub target: NativeTarget,
    /// Retained deployment, kept independently of native geometry.
    pub profile: Option<target::TargetProfile>,
    pub entry: MachineId,
    pub scalar_functions: Vec<LegalizedScalarFunction>, // Ordinary ordered scalar and Unit graphs with explicit ABI transport.
    /// Sorted by (machine, parameter). The checked invocation still names
    /// the original value, while selected calls use the dominating root.
    pub invariant_scalar_parameters: std::sync::Arc<[InvariantScalarParameter]>,
    /// Interrupt installations that survived lowering, sorted and unique.
    /// These are what the driver must resolve (callback bodies, handler
    /// stacks) and bind before selection; the plan says which, the bound
    /// authority says with what.
    pub installation_operations: Vec<(
        semantic_vocabulary::MachineId,
        semantic_vocabulary::OperationId,
    )>,
    /// Each function's target calling contract, sorted by machine and unique.
    pub function_abis: std::sync::Arc<[LegalizedFunctionAbi]>,
    /// Native storage geometry of borrowed boundary inputs and owned roots
    /// reached by foreign calls. The host bridge reads it to borrow guest
    /// values. The plan carries it so selection can read it directly.
    pub borrowed_storage_layouts: runtime_abi::NativeBorrowedStorageLayouts,
    pub publication: target_vocabulary::NativePublicationFacts,
    /// Preparation fills this before sealing. A partial, unsealed operation
    /// model can omit query output; instruction selection cannot consume it.
    pub execution: Option<target_vocabulary::NativeExecutionFacts>,
    pub proved_value_ranges: operation_evidence::value_ranges::ProvedValueRanges,
    pub place_facts: std::sync::Arc<
        [(
            MachineId,
            std::sync::Arc<[operation_operands::place_facts::PlaceFact]>,
        )],
    >,
    pub inlined_origins: std::sync::Arc<
        [(
            MachineId,
            operation_operands::place_facts::InlinedProvenanceOrigins,
        )],
    >,
}

impl PartialEq for LegalizedOperationPlan {
    fn eq(&self, other: &Self) -> bool {
        self.entry == other.entry
            && self.target == other.target
            && self.profile == other.profile
            && self.work_schedule == other.work_schedule
            && self.psi == other.psi
            && self.optimization_unit == other.optimization_unit
            && self.scalar_functions.len() == other.scalar_functions.len()
            && self.installation_operations.len() == other.installation_operations.len()
            && (std::sync::Arc::ptr_eq(&self.function_abis, &other.function_abis)
                || self.function_abis == other.function_abis)
            && self.installation_operations == other.installation_operations
            && self.borrowed_storage_layouts == other.borrowed_storage_layouts
            && self.publication == other.publication
            && self.execution == other.execution
            && self.proved_value_ranges == other.proved_value_ranges
            && (std::sync::Arc::ptr_eq(
                &self.invariant_scalar_parameters,
                &other.invariant_scalar_parameters,
            ) || self.invariant_scalar_parameters == other.invariant_scalar_parameters)
            && self.scalar_functions == other.scalar_functions
            && (std::sync::Arc::ptr_eq(&self.place_facts, &other.place_facts)
                || self.place_facts == other.place_facts)
            && (std::sync::Arc::ptr_eq(&self.inlined_origins, &other.inlined_origins)
                || self.inlined_origins == other.inlined_origins)
    }
}

impl LegalizedOperationPlan {
    pub fn place_facts_for(
        &self,
        machine: MachineId,
    ) -> &[operation_operands::place_facts::PlaceFact] {
        self.place_facts
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()
            .map_or(&[], |index| self.place_facts[index].1.as_ref())
    }

    pub fn inlined_origins_for(
        &self,
        machine: MachineId,
    ) -> Option<&operation_operands::place_facts::InlinedProvenanceOrigins> {
        self.inlined_origins
            .binary_search_by_key(&machine, |(id, _)| *id)
            .ok()
            .map(|index| &self.inlined_origins[index].1)
    }

    /// Translate a checked operand once. Legalization never eliminates the
    /// root of an entry in this table.
    pub fn legalized_scalar_value(&self, machine: MachineId, value: ValueId) -> ValueId {
        self.invariant_scalar_parameters
            .binary_search_by_key(&(machine, value), |row| (row.machine, row.parameter))
            .map_or(value, |index| self.invariant_scalar_parameters[index].root)
    }

    /// The function selection starts from, with the calling plan its callers
    /// and the entry bridge must follow.
    pub fn entry_function(&self) -> Option<&LegalizedScalarFunction> {
        // Fast-path 1-based dense `MachineId` indexing before binary/linear search.
        let probe = self.entry.get().saturating_sub(1) as usize;
        if let Some(function) = self.scalar_functions.get(probe)
            && function.machine == self.entry
        {
            return Some(function);
        }
        if self.scalar_functions.len() > 4
            && self
                .scalar_functions
                .is_sorted_by_key(|function| function.machine)
        {
            return self
                .scalar_functions
                .binary_search_by_key(&self.entry, |function| function.machine)
                .ok()
                .map(|function_position| &self.scalar_functions[function_position]);
        }
        self.scalar_functions
            .iter()
            .find(|function| function.machine == self.entry)
    }

    /// The target calling contract preparation chose for `machine`.
    pub fn function_abi(&self, machine: MachineId) -> Option<&LegalizedFunctionAbi> {
        let probe = machine.get().saturating_sub(1) as usize;
        if let Some(row) = self.function_abis.get(probe)
            && row.machine == machine
        {
            return Some(row);
        }
        self.function_abis
            .binary_search_by_key(&machine, |row| row.machine)
            .ok()
            .map(|index| &self.function_abis[index])
    }
}

/// The execution plan native stage 04 publishes for instruction selection.
///
/// A prepared plan says what must execute: concrete types, placements, proof
/// identities at the operations they license, and ownership evidence per
/// function. Selection decides how the target's instructions and registers
/// carry that out. The receipt names the plan by the hash of its contents, so
/// a holder can tell that the plan it selects from is the one that was sealed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PreparedExecutionPlan {
    scalar_slabs: Vec<LegalizedSlab>,
    plan: LegalizedOperationPlan,
    receipt: PreparationReceipt,
    // The same immutable owner also lives in `plan`.
    // Keeping this reference makes the sealed input's query result unconditional.
    execution: target_vocabulary::NativeExecutionFacts,
}

impl PreparedExecutionPlan {
    pub fn seal(
        plan: LegalizedOperationPlan,
        validator: OptimizationValidatorIdentity,
    ) -> Result<Self, &'static str> {
        Self::seal_with_slabs(plan, validator, Vec::new())
    }

    pub fn seal_with_slabs(
        plan: LegalizedOperationPlan,
        validator: OptimizationValidatorIdentity,
        scalar_slabs: Vec<LegalizedSlab>,
    ) -> Result<Self, &'static str> {
        if !scalar_slabs.is_empty() && !plan.scalar_functions.is_empty() {
            return Err("duplicate legalized function storage");
        }
        let execution = plan
            .execution
            .as_ref()
            .ok_or("execution plan has no prepared callable facts")?
            .clone();
        let roots = execution.roots();
        if roots.psi != plan.psi
            || roots.optimization_unit != plan.optimization_unit
            || roots.work_schedule != plan.work_schedule
            || roots.entry != plan.entry
        {
            return Err("callable facts differ from the execution plan's preparation roots");
        }
        if plan.invariant_scalar_parameters.windows(2).any(|pair| {
            (pair[0].machine, pair[0].parameter) >= (pair[1].machine, pair[1].parameter)
        }) {
            return Err("invariant scalar parameters are not sorted and unique");
        }
        let receipt = PreparationReceipt {
            validator,
            optimization_unit: plan.optimization_unit,
            work_schedule: plan.work_schedule,
            target: plan.target,
            function_count: plan.scalar_functions.len() + scalar_slabs.len(),
        };
        Ok(Self {
            scalar_slabs,
            plan,
            receipt,
            execution,
        })
    }

    pub const fn plan(&self) -> &LegalizedOperationPlan {
        &self.plan
    }

    pub fn scalar_slabs(&self) -> &[LegalizedSlab] {
        &self.scalar_slabs
    }

    pub fn materialize_scalar_functions<Workers: function_ranges::FunctionRanges>(&mut self) {
        if !self.scalar_slabs.is_empty() {
            self.plan.scalar_functions = function_ranges::ordered::<Workers, _, _>(
                std::mem::take(&mut self.scalar_slabs).into_iter(),
                LegalizedSlab::into_function,
            );
        }
    }

    pub fn into_streaming_parts(self) -> (LegalizedOperationPlan, Vec<LegalizedSlab>) {
        (self.plan, self.scalar_slabs)
    }

    pub fn into_plan(mut self) -> LegalizedOperationPlan {
        self.materialize_scalar_functions::<function_ranges::SingleRange>();
        self.plan
    }

    pub fn target_operation_count(&self) -> u64 {
        if !self.scalar_slabs.is_empty() {
            return self
                .scalar_slabs
                .iter()
                .map(|function| function.ops.len() as u64)
                .sum();
        }
        self.plan
            .scalar_functions
            .iter()
            .flat_map(|function| &function.blocks)
            .map(|block| block.instructions.len() as u64)
            .sum()
    }

    pub const fn receipt(&self) -> PreparationReceipt {
        self.receipt
    }

    pub const fn execution_facts(&self) -> &target_vocabulary::NativeExecutionFacts {
        &self.execution
    }

    /// Actual invocation facts prepared from this plan's optimized unit,
    /// schedule and entry before instruction selection begins.
    pub fn callable_invocations(
        &self,
    ) -> &terminal_semantics::callable_values::ReachableCallableInvocations {
        self.execution.callable_invocations()
    }

    /// Retain the exact prepared entry roster when carrying this publication.
    pub fn entry_callable_invocations(
        &self,
    ) -> &[(
        MachineId,
        std::sync::Arc<terminal_semantics::callable_values::ReachableCallableInvocations>,
    )] {
        self.execution.entry_callable_invocations()
    }

    /// Lookup only: every root's input-sensitive summary was prepared before
    /// selection under this exact unit, schedule and target entry association.
    pub fn callable_invocations_from(
        &self,
        entry: MachineId,
    ) -> Option<&terminal_semantics::callable_values::ReachableCallableInvocations> {
        let summary = self.execution.callable_invocations_from(entry)?;
        let probe = entry.get().saturating_sub(1) as usize;
        let contains_entry = if self.scalar_slabs.is_empty() {
            let functions = &self.plan.scalar_functions;
            functions
                .get(probe)
                .is_some_and(|body| body.machine == entry)
                || functions.iter().any(|body| body.machine == entry)
        } else {
            self.scalar_slabs
                .get(probe)
                .is_some_and(|body| body.header().machine == entry)
                || self
                    .scalar_slabs
                    .iter()
                    .any(|body| body.header().machine == entry)
        };
        contains_entry.then_some(summary)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PreparationReceipt {
    validator: OptimizationValidatorIdentity,
    optimization_unit: OptimizationUnitIdentity,
    work_schedule: WorkScheduleIdentity,
    target: NativeTarget,
    function_count: usize,
}

impl PreparationReceipt {
    pub const fn validator(self) -> OptimizationValidatorIdentity {
        self.validator
    }

    pub const fn optimization_unit(self) -> OptimizationUnitIdentity {
        self.optimization_unit
    }

    pub const fn work_schedule(self) -> WorkScheduleIdentity {
        self.work_schedule
    }

    pub const fn target(self) -> NativeTarget {
        self.target
    }

    pub const fn function_count(self) -> usize {
        self.function_count
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LegalizedExactIntegerOperator {
    Add,
    Subtract,
    Divide,
    Multiply,
    Remainder,
}

pub mod calls;
pub use calls::LegalizedCallSourceError;
pub use calls::{
    LegalizedBoundarySettlement, LegalizedCallUnitParameter, LegalizedStructuralContract,
    NativeCallOrigin,
};

pub mod control_flow;
pub use control_flow::{
    LegalizedDescriptorOrigin, LegalizedNormalizedForeignCall, LegalizedPrivilegeExitRegisters,
    LegalizedRuntimeIndexOperand, LegalizedSaturatingOperator, LegalizedScalarArgument,
    LegalizedScalarBlock, LegalizedScalarCall, LegalizedScalarComparison, LegalizedScalarFunction,
    LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedScalarParameter,
    LegalizedScalarReturn, LegalizedScalarReturnValue, LegalizedScalarSuccessor,
    LegalizedScalarTerminator, LegalizedStructuralBinding, LegalizedStructuralCasePayload,
    LegalizedStructuralCaseSource, LegalizedStructuralCaseSuccessor, LegalizedValueDefinition,
    SaturatingCarrier, SaturatingOperation, TrappingForm, TrappingOperation,
};
pub use control_flow::{LegalizedOp32, LegalizedOpMeta, LegalizedOpView, LegalizedSlab};

#[cfg(test)]
mod tests;

mod selection;
pub use selection::PreparedInstructionSelection;
