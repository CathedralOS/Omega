// Defines the selection input boundary and binds a prepared execution plan to its
// admitted installation authority and deployment feature flags.

use legalized_operations::{LegalizedOperationPlan, LegalizedScalarFunction, PreparationReceipt};

pub(crate) enum FunctionSource<'a> {
    Owned(&'a mut LegalizedScalarFunction),
    Retained(&'a LegalizedScalarFunction),
}

impl FunctionSource<'_> {
    pub(crate) fn release_blocks(&mut self) {
        if let Self::Owned(source) = self {
            source.blocks = Vec::new();
        }
    }

    pub(crate) fn function(&self) -> &LegalizedScalarFunction {
        match self {
            Self::Owned(function) => function,
            Self::Retained(function) => function,
        }
    }
}

/// Selection may consume a published plan but cannot replace its private callees
/// and issue another plan from the same instructions and facts.
///
/// ```compile_fail,E0433
/// fn replace_callees(plan: native_body_plan::NativeBodyPlan) -> native_body_plan::NativeBodyPlan {
///     let (selection, facts, _) = plan.into_selection();
///     native_body_plan::NativeBodyPlan::from_lowering(
///         native_body_plan_issuer::TARGET_LOWERING, selection, facts, Vec::new(),
///     )
/// }
/// ```
pub struct SelectionInput {
    pub body: native_body_plan::NativeBodyPlan,
    pub entry_execution: Option<provider_cohorts::AdmittedInstalledEntryExecution>,
    pub stack: Vec<installation_conditions::InstalledInterruptStackRequirement>,
}

/// Installation authority instruction selection projects from the admitted body after
/// preparation: the interrupt installations, the installed entry, and
/// the stack each installed handler needs. It grants permission and
/// deployment resources; the plan alone says what the program does.
pub use bound_installations::BoundInstallations;

/// Why a set of installations cannot be used with a plan.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstallationBindingError {
    InterruptCohortProgram,
    EntryExecution,
    StackRequirement,
}

/// A plan together with installations that were checked to belong to it.
#[derive(Debug, Clone, Copy)]
pub(crate) struct BoundExecutionPlan<'input> {
    // Verified plan and its matched installation authority.
    plan: &'input LegalizedOperationPlan,
    receipt: PreparationReceipt,
    invocations: &'input terminal_semantics::callable_values::ReachableCallableInvocations,
    installations: &'input BoundInstallations, // Checked in `bind` to match `plan.psi`, `plan.target`, and `plan.entry`.

    // Target lowering and optimization knobs, defaulting conservatively in `bind`.
    pub(crate) remainder_mask: bool,
    pub(crate) signed_power_of_two_remainder: bool,
    pub(crate) scaled_loads: bool,
    pub(crate) target_tail_call_optimization: bool,
    pub(crate) target_instruction_fusion: bool,
    pub(crate) target_scalar_cleanup: bool,
    pub(crate) x86_deployment_features: target::X86FeatureSet,
    pub(crate) microarch_profile: Option<target::MicroarchProfile>,
    pub(crate) pgo_profile: Option<&'input optimization_core::PgoProfile>,
    pub(crate) vnni_encoding: Option<selected_instructions::instructions::VnniEncoding>,
    pub(crate) crypto_rounds: &'input [(
        semantic_vocabulary::MachineId,
        terminal_psi::CheckedCryptoRound,
    )],
    pub(crate) x86_aes_ni: bool,
    pub(crate) x86_sha_ni: bool,
    pub(crate) x86_wide_compare_exchange: bool,
    pub(crate) allow_vector128_copy: bool, // Enabled by default; callers disable when target/ABI forbids 128-bit copies.
    pub(crate) allow_opportunistic_vector_registers: bool,
    pub(crate) allow_auto_vectorize: bool,
}

impl<'input> BoundExecutionPlan<'input> {
    /// Installations name the program, target and entry they were
    /// admitted for. Refuse any that name another plan.
    pub(crate) fn bind(
        plan: &'input LegalizedOperationPlan,
        receipt: PreparationReceipt,
        installations: &'input BoundInstallations,
    ) -> Result<Self, InstallationBindingError> {
        let invocations = plan
            .execution
            .as_ref()
            .ok_or(InstallationBindingError::InterruptCohortProgram)?
            .callable_invocations();
        if installations.psi != plan.psi {
            return Err(InstallationBindingError::InterruptCohortProgram);
        }
        if installations.installed_entry.is_some_and(|entry| {
            entry.psi != plan.psi || entry.target != plan.target || entry.machine != plan.entry
        }) {
            return Err(InstallationBindingError::EntryExecution);
        }
        if installations
            .stack_requirements
            .iter()
            .any(|requirement| requirement.psi != plan.psi || requirement.target != plan.target)
        {
            return Err(InstallationBindingError::StackRequirement);
        }
        Ok(Self {
            plan,
            receipt,
            invocations,
            installations,
            remainder_mask: false,
            signed_power_of_two_remainder: false,
            scaled_loads: false,
            target_tail_call_optimization: false,
            target_instruction_fusion: false,
            target_scalar_cleanup: false,
            x86_deployment_features: target::X86FeatureSet::EMPTY,
            microarch_profile: None,
            pgo_profile: None,
            vnni_encoding: None,
            crypto_rounds: &[],
            x86_aes_ni: false,
            x86_sha_ni: false,
            x86_wide_compare_exchange: false,
            allow_vector128_copy: true,
            allow_opportunistic_vector_registers: true,
            allow_auto_vectorize: false,
        })
    }

    pub(crate) fn plan(&self) -> &'input LegalizedOperationPlan {
        self.plan
    }

    pub(crate) fn callable_invocations(
        &self,
    ) -> &'input terminal_semantics::callable_values::ReachableCallableInvocations {
        self.invocations
    }

    pub(crate) fn receipt(&self) -> PreparationReceipt {
        self.receipt
    }

    pub(crate) fn installations(&self) -> &'input BoundInstallations {
        self.installations
    }
}
