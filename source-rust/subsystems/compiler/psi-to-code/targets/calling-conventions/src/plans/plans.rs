// We pair evaluated `CallPlan`s with `StatePlan`s to form canonical boundary
// entry contracts (`BoundaryEntryPlan`, `ValidatedBoundaryEntryPlan`) and
// verify implementation state-footprint and generated-entry evidence
// (`StateFootprintEvidence`, `StateEffectsEvidence`, `GeneratedEntryEvidence`).
// Validation canonicalizes fragment ordering (by `value_byte_offset`) and
// callback materialization ordering (by `binder`) before fingerprints or
// domain-separated commitments (`omega.boundary-calling-plan.v3`) are computed.

// Emitted footprint and instruction evidence stay strictly firewalled from
// boundary contract identity: register-allocation or codegen changes revalidate
// an implementation against its `StatePlan` ceiling and interrupted-state save
// obligations without changing the published requirement commitment. Policy
// rejections (`CallingPolicyRejection`) remain distinct from malformed accepted
// plans (`PlanDiagnostic`) and never acquire a contract identity.

// Submodules split the vocabulary and evaluation mechanics: `vocabulary.rs`
// owns the register, shape, placement, policy, and machine-state types;
// `call_plan_evaluation.rs` evaluates and validates `CallPlan`s across all
// supported targets; and `plan_identity.rs` encodes compact FNV-1a fingerprints
// and strong commitments. Unit tests live under `plans/tests/`.

mod call_plan_evaluation;
mod plan_identity;
#[cfg(test)]
mod tests;
mod vocabulary;

use crate::callback_materializations::{
    CallbackMaterializationContext, validate_callback_materializations,
};
use call_plan_evaluation::validate_call_plan_structure;
use plan_identity::Fnv1a;
use target::Architecture;

pub(crate) use call_plan_evaluation::validate_call_plan;
pub use call_plan_evaluation::{
    CANONICAL_ABI_MAX_FLAT_PARAMS, CANONICAL_ABI_MAX_FLAT_RESULTS, WasmCanonicalAbiEntryPlan,
    evaluate_call_plan, evaluate_direct_only_call_plan, evaluate_wasm_canonical_abi_entry,
};
pub use vocabulary::{
    CallPlan, CallSignature, CallingPolicy, EntryControl, EntryStack, IndirectPointerLocation,
    MachineRegime, MachineRegister, MachineState, MachineStateSet, Preemption, RegisterSet,
    StatePlan, SystemVEightbyteClass, ValueClass, ValueLocation, ValuePlacement, ValueShape,
    adapter_register_view_name, byte_size_at_offset_zero, encode_state_plan_identity,
    entry_bridge_scratch_candidates, gpr_code, indirect_result_return_register, is_vector_register,
    link_register, machine_state_for_register, requires_distinct_address_scratch,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanDiagnostic(pub std::sync::Arc<str>);

impl std::fmt::Display for PlanDiagnostic {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.0)
    }
}

impl std::error::Error for PlanDiagnostic {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryPlanDiagnostic {
    Rejected(CallingPolicyRejection),
    InvalidAcceptedPlan(PlanDiagnostic),
}

impl std::fmt::Display for BoundaryPlanDiagnostic {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Rejected(rejection) => {
                write!(
                    formatter,
                    "calling policy rejected the boundary: {}",
                    rejection.reason()
                )
            }
            Self::InvalidAcceptedPlan(diagnostic) => {
                write!(
                    formatter,
                    "calling policy accepted an invalid plan: {diagnostic}"
                )
            }
        }
    }
}

impl std::error::Error for BoundaryPlanDiagnostic {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateFootprintEvidence {
    registers: RegisterSet, // Sorted, deduplicated set of registers touched.
    machine_state: MachineStateSet, // Always a superset of `machine_state_for_registers(&registers)`.
}

impl StateFootprintEvidence {
    pub fn new(registers: RegisterSet, additional_machine_state: MachineStateSet) -> Self {
        let register_state = machine_state_for_registers(&registers);
        Self {
            registers,
            machine_state: additional_machine_state.union(register_state),
        }
    }

    pub fn registers(&self) -> &RegisterSet {
        &self.registers
    }

    pub const fn machine_state(&self) -> MachineStateSet {
        self.machine_state
    }

    pub fn evidence_report_fingerprint(&self) -> u64 {
        let mut hash = Fnv1a::new();
        hash.u8(0xe1);
        hash.register_set(self.registers());
        hash.u16(self.machine_state().bits());
        hash.finish()
    }
}

pub(crate) fn machine_state_for_registers(registers: &RegisterSet) -> MachineStateSet {
    MachineStateSet::new(registers.as_slice().iter().map(|register| match register {
        MachineRegister::X86Xmm(_) | MachineRegister::Aarch64V(_) => MachineState::VectorRegisters,
        // LP64D scalar FP registers (`RiscvF`) are classified with general register state here
        // so scalar `linux_riscv64` process-entry plans do not require RVV `VectorRegisters`.
        MachineRegister::X86Rax
        | MachineRegister::X86Rcx
        | MachineRegister::X86Rdx
        | MachineRegister::X86Rbx
        | MachineRegister::X86Rsp
        | MachineRegister::X86Rbp
        | MachineRegister::X86Rsi
        | MachineRegister::X86Rdi
        | MachineRegister::X86R8
        | MachineRegister::X86R9
        | MachineRegister::X86R10
        | MachineRegister::X86R11
        | MachineRegister::X86R12
        | MachineRegister::X86R13
        | MachineRegister::X86R14
        | MachineRegister::X86R15
        | MachineRegister::Aarch64X(_)
        | MachineRegister::Alpha(_)
        | MachineRegister::RiscvX(_)
        | MachineRegister::RiscvF(_) => MachineState::GeneralRegisters,
    }))
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StateEffectsEvidence {
    reads: RegisterSet,
    footprint: StateFootprintEvidence, // `footprint.registers()` holds written registers; `footprint.machine_state()` unions reads, writes, and additional use.
    clobbered_state: MachineStateSet, // Subset of `footprint.machine_state()` that is actually overwritten.
}

impl StateEffectsEvidence {
    pub fn empty() -> Self {
        Self::new(
            RegisterSet::default(),
            RegisterSet::default(),
            MachineStateSet::empty(),
            MachineStateSet::empty(),
        )
    }

    pub fn new(
        reads: RegisterSet,
        writes: RegisterSet,
        additional_use: MachineStateSet,
        additional_clobbers: MachineStateSet,
    ) -> Self {
        let clobbered_state = machine_state_for_registers(&writes).union(additional_clobbers);
        Self {
            footprint: StateFootprintEvidence::new(
                writes,
                additional_use
                    .union(clobbered_state)
                    .union(machine_state_for_registers(&reads)),
            ),
            reads,
            clobbered_state,
        }
    }

    pub fn conservative(footprint: StateFootprintEvidence) -> Self {
        Self {
            reads: RegisterSet::default(),
            clobbered_state: footprint.machine_state(),
            footprint,
        }
    }

    pub fn footprint(&self) -> &StateFootprintEvidence {
        &self.footprint
    }

    pub fn registers_read(&self) -> &RegisterSet {
        &self.reads
    }

    pub fn registers(&self) -> &RegisterSet {
        self.footprint.registers()
    }

    pub fn machine_state(&self) -> MachineStateSet {
        self.footprint.machine_state()
    }

    pub fn clobbered_state(&self) -> MachineStateSet {
        self.clobbered_state
    }

    pub fn compose(&self, other: &Self) -> Self {
        Self::new(
            RegisterSet::new(
                self.reads
                    .as_slice()
                    .iter()
                    .copied()
                    .chain(other.reads.as_slice().iter().copied()),
            ),
            RegisterSet::new(
                self.registers()
                    .as_slice()
                    .iter()
                    .copied()
                    .chain(other.registers().as_slice().iter().copied()),
            ),
            self.machine_state().union(other.machine_state()),
            self.clobbered_state.union(other.clobbered_state),
        )
    }

    pub fn validate(&self, plan: &StatePlan) -> Result<(), &'static str> {
        if !plan
            .permitted_transitive_use
            .contains_all(self.machine_state())
        {
            return Err("complete entry code uses machine state outside its declared ceiling");
        }
        if !plan
            .saved_state
            .contains_all(self.clobbered_state.intersection(plan.interrupted_state))
        {
            return Err(
                "complete entry code overwrites interrupted machine state it does not save",
            );
        }
        Ok(())
    }
}

impl From<StateFootprintEvidence> for StateEffectsEvidence {
    fn from(footprint: StateFootprintEvidence) -> Self {
        Self::conservative(footprint)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GeneratedEntryControl {
    FallThrough,
    Branch {
        target_byte_offset: i64,
        conditional: bool,
    },
    Call {
        field_byte_offset: u32,
    },
    LocalCall {
        target_byte_offset: i64,
    },
    Return,
    InterruptReturn,
    Stop,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratedEntryInstruction {
    pub byte_offset: u32, // Must form a gapless, non-overlapping cover starting at 0.
    pub byte_count: u32,  // Must be nonzero.
    pub effects: StateEffectsEvidence,
    pub control: GeneratedEntryControl,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GeneratedEntryEvidence {
    pub instructions: Vec<GeneratedEntryInstruction>, // Sorted by `byte_offset`; every branch/local-call target must land on an instruction boundary.
    pub effects: StateEffectsEvidence, // Aggregate union of all per-instruction `effects`.
}

impl GeneratedEntryEvidence {
    pub fn from_target_instructions(
        byte_count: usize,
        instructions: Vec<GeneratedEntryInstruction>,
        body_call_field: Option<u32>,
    ) -> Result<Self, &'static str> {
        let mut cursor = 0usize;
        let mut call_count = 0usize;
        let mut first_call = None;
        let mut reads = Vec::new();
        let mut writes = Vec::new();
        let mut use_state = MachineStateSet::empty();
        let mut clobbered_state = MachineStateSet::empty();
        for row in &instructions {
            if body_call_field.is_none()
                && matches!(row.control, GeneratedEntryControl::LocalCall { .. })
            {
                return Err("generated frame protocol contains an unaccounted call");
            }
            if row.byte_count == 0 || row.byte_offset as usize != cursor {
                return Err("generated entry instruction coverage has a gap, overlap or empty row");
            }
            cursor = cursor
                .checked_add(row.byte_count as usize)
                .ok_or("generated entry byte coverage overflows")?;
            if cursor > byte_count {
                return Err("generated entry instruction exceeds its byte image");
            }
            if let GeneratedEntryControl::Call { field_byte_offset } = row.control {
                if call_count == 0 {
                    first_call = Some(field_byte_offset);
                }
                call_count += 1;
            }
            reads.extend_from_slice(row.effects.registers_read().as_slice());
            writes.extend_from_slice(row.effects.registers().as_slice());
            use_state = use_state.union(row.effects.machine_state());
            clobbered_state = clobbered_state.union(row.effects.clobbered_state());
        }
        if cursor != byte_count {
            return Err("generated entry instructions do not cover every byte");
        }
        let calls_match = match body_call_field {
            Some(expected) => call_count == 1 && first_call == Some(expected),
            None => call_count == 0,
        };
        if !calls_match {
            return Err("generated entry body call differs from its exact relocation");
        }
        for row in &instructions {
            if let GeneratedEntryControl::Branch {
                target_byte_offset, ..
            }
            | GeneratedEntryControl::LocalCall { target_byte_offset } = row.control
                && instructions
                    .binary_search_by_key(&target_byte_offset, |target| {
                        i64::from(target.byte_offset)
                    })
                    .is_err()
            {
                return Err("generated entry branch leaves its instruction boundaries");
            }
        }
        let effects = StateEffectsEvidence::new(
            RegisterSet::new(reads),
            RegisterSet::new(writes),
            use_state,
            clobbered_state,
        );
        Ok(Self {
            instructions,
            effects,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryEntryPlan {
    pub call: CallPlan,
    pub state: StatePlan,
}

impl BoundaryEntryPlan {
    /// Commits the declared calling contract without granting validation authority.
    pub fn contract_commitment_digest(&self) -> [u8; 32] {
        let mut hash = Fnv1a::with_strong_domain(b"omega.boundary-calling-plan.v3");
        hash.call_plan(&self.call);
        hash.state_plan(&self.state);
        hash.finish_strong()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryPlanResult {
    Accepted(BoundaryEntryPlan),
    Rejected(CallingPolicyRejection),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallingPolicyRejection {
    reason: std::sync::Arc<str>,
}

impl CallingPolicyRejection {
    pub fn new(reason: impl Into<std::sync::Arc<str>>) -> Self {
        Self {
            reason: reason.into(),
        }
    }

    pub fn reason(&self) -> &str {
        &self.reason
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidatedBoundaryEntryPlan(BoundaryEntryPlan, Option<MachineRegister>);

impl ValidatedBoundaryEntryPlan {
    pub const fn adapter_frame_register(&self) -> Option<MachineRegister> {
        self.1
    }

    pub const fn plan(&self) -> &BoundaryEntryPlan {
        &self.0
    }

    pub fn contract_report_fingerprint(&self) -> u64 {
        let mut hash = Fnv1a::new();
        hash.call_plan(&self.0.call);
        hash.state_plan(&self.0.state);
        hash.finish()
    }

    pub fn contract_commitment_digest(&self) -> [u8; 32] {
        self.0.contract_commitment_digest()
    }
}

pub fn evaluate_ordinary_boundary_entry_plan(
    policy: CallingPolicy,
    signature: &CallSignature,
) -> Result<ValidatedBoundaryEntryPlan, PlanDiagnostic> {
    let call = evaluate_call_plan(policy, signature)?;
    evaluate_ordinary_boundary_entry_plan_from_call(call, signature)
}

fn evaluate_ordinary_boundary_entry_plan_from_call(
    call: CallPlan,
    signature: &CallSignature,
) -> Result<ValidatedBoundaryEntryPlan, PlanDiagnostic> {
    // The floating-control envelope around a returning import restores the
    // callee-preserved MXCSR/FPCR controls, so the ceiling includes them.
    let permitted_transitive_use =
        machine_state_for_registers(&call.ordinary_clobbers).union(MachineStateSet::new([
            MachineState::Flags,
            MachineState::InstructionPointer,
            MachineState::StackPointer,
            MachineState::ControlState,
        ]));
    let initial_regime = match call.policy.architecture() {
        Architecture::X86_64 => MachineRegime::X86Long64,
        Architecture::Aarch64 => MachineRegime::Aarch64A64 { exception_level: 0 },
        Architecture::Wasm32 => MachineRegime::Wasm32Linear,
        Architecture::Wasm64 => MachineRegime::Wasm64Linear,
        Architecture::Alpha => MachineRegime::Alpha,
        Architecture::Riscv64 => MachineRegime::Riscv64,
    };
    validate_boundary_entry_plan(
        BoundaryEntryPlan {
            call,
            state: StatePlan {
                initial_regime,
                interrupted_state: MachineStateSet::default(),
                saved_state: MachineStateSet::default(),
                restored_state: MachineStateSet::default(),
                permitted_transitive_use,
                stack: EntryStack::ProviderSelected,
                preemption: Preemption::NotApplicable,
            },
        },
        signature,
    )
}

pub fn validate_boundary_entry_plan(
    mut plan: BoundaryEntryPlan,
    signature: &CallSignature,
) -> Result<ValidatedBoundaryEntryPlan, PlanDiagnostic> {
    canonicalize_boundary_entry_plan(&mut plan);
    validate_call_plan(&plan.call, signature)?;
    validate_boundary_state_plan(plan, signature)
}

pub fn validate_boundary_entry_plan_with_callback_materializations(
    mut plan: BoundaryEntryPlan,
    signature: &CallSignature,
    context: &CallbackMaterializationContext,
) -> Result<ValidatedBoundaryEntryPlan, PlanDiagnostic> {
    canonicalize_boundary_entry_plan(&mut plan);
    validate_call_plan_structure(&plan.call, signature)?;
    validate_callback_materializations(&plan.call.callback_materializations, context)?;
    validate_boundary_state_plan(plan, signature)
}

fn validate_boundary_state_plan(
    plan: BoundaryEntryPlan,
    _signature: &CallSignature,
) -> Result<ValidatedBoundaryEntryPlan, PlanDiagnostic> {
    if plan.call.policy.architecture() != plan.state.initial_regime.architecture() {
        return Err(PlanDiagnostic(
            "calling policy and initial machine regime name different architectures".into(),
        ));
    }
    if !plan
        .state
        .interrupted_state
        .contains_all(plan.state.saved_state)
    {
        return Err(PlanDiagnostic(
            "saved machine state is not part of the interrupted state".into(),
        ));
    }
    if plan.state.saved_state != plan.state.restored_state {
        return Err(PlanDiagnostic(
            "entry plan must restore exactly the machine state it saves".into(),
        ));
    }
    let endangered = plan
        .state
        .permitted_transitive_use
        .intersection(plan.state.interrupted_state);
    if !plan.state.saved_state.contains_all(endangered) {
        return Err(PlanDiagnostic(
            "permitted transitive machine-state use includes interrupted state the entry stub does not save"
                .into(),
        ));
    }
    let ordinary_clobber_state = machine_state_for_registers(&plan.call.ordinary_clobbers);
    if !plan
        .state
        .permitted_transitive_use
        .contains_all(ordinary_clobber_state)
    {
        return Err(PlanDiagnostic(
            "ordinary call clobbers exceed the entry plan's permitted machine-state ceiling".into(),
        ));
    }
    let frame = call_plan_evaluation::adapter_frame_register(plan.call.policy);
    Ok(ValidatedBoundaryEntryPlan(plan, frame))
}

pub fn validate_boundary_plan_result(
    result: BoundaryPlanResult,
    signature: &CallSignature,
) -> Result<ValidatedBoundaryEntryPlan, BoundaryPlanDiagnostic> {
    match result {
        BoundaryPlanResult::Accepted(plan) => validate_boundary_entry_plan(plan, signature)
            .map_err(BoundaryPlanDiagnostic::InvalidAcceptedPlan),
        BoundaryPlanResult::Rejected(rejection) => Err(BoundaryPlanDiagnostic::Rejected(rejection)),
    }
}

fn canonicalize_boundary_entry_plan(plan: &mut BoundaryEntryPlan) {
    for placement in plan
        .call
        .parameters
        .iter_mut()
        .chain(plan.call.result.iter_mut())
    {
        if placement.locations.len() > 1
            && !placement
                .locations
                .is_sorted_by_key(value_location_byte_offset)
        {
            placement
                .locations
                .sort_unstable_by_key(value_location_byte_offset);
        }
    }
    if plan.call.callback_materializations.len() > 1
        && !plan
            .call
            .callback_materializations
            .is_sorted_by_key(|row| row.binder)
    {
        plan.call
            .callback_materializations
            .sort_unstable_by_key(|row| row.binder);
    }
}

fn value_location_byte_offset(location: &ValueLocation) -> u32 {
    match location {
        crate::register_or_stack_pair_pattern!(value_byte_offset, ..) => *value_byte_offset,
        ValueLocation::Indirect { .. } => 0,
    }
}
