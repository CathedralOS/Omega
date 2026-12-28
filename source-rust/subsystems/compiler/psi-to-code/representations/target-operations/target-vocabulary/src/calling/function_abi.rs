// Per-function ABI contracts (`LegalizedFunctionAbi`) decided during Stage 02 lowering and
// carried unchanged into object emission and hosted entry verification.

use crate::{
    MixedStructuralScalarFunctionAbi, ScalarAbiValue, ScalarFunctionAbi, TargetStructuralParameter,
};
use calling_conventions::CallPlan;
use semantic_vocabulary::MachineId;

#[derive(Debug, Clone, Eq)]
pub struct LegalizedFunctionAbi {
    /// The register named by a checked assembly return. Its physical callee boundary must survive lowering.
    pub assembly_return: Option<terminal_psi::AsmRegisterView>,
    pub assembly_register_versions:
        std::sync::Arc<[operation_operands::values::AssemblyRegisterVersion]>,
    /// The exact-control hardware-entry arrival contract for an x86-64 `asm machine` entered by hardware.
    pub assembly_hardware_entry: Option<terminal_psi::AssemblyHardwareEntry>,
    /// True when this function (or an inlined `verbatim` callee) must preserve its exact authored assembly sequence 1:1.
    pub assembly_verbatim: bool,
    pub machine: MachineId,
    /// The function's own calling plan, whatever its result shape.
    pub call_plan: CallPlan,
    /// Sealed native inbound plan for the root and activation workers.
    pub ordinary_entry: Option<std::sync::Arc<calling_conventions::ValidatedBoundaryEntryPlan>>,
    /// One entry conversion per internal parameter. `Some(0)` is direct
    /// transport; another word is the existing runtime scalar codec. `None`
    /// means a closed scalar referent has no supported entry conversion, not
    /// that its type was missing. Internal calls need no external conversion.
    pub entry_scalar_codecs: std::sync::Arc<[Option<u64>]>,
    /// Scalar parameters in calling-plan order.
    pub scalar_parameters: std::sync::Arc<[ScalarAbiValue]>,
    /// Structural parameters in calling-plan order.
    pub structural_parameters: std::sync::Arc<[TargetStructuralParameter]>,
    /// Present when the function takes and returns scalars only.
    pub scalar: Option<ScalarFunctionAbi>,
    /// Present when the function takes structural inputs and returns a scalar.
    pub mixed_structural_scalar: Option<MixedStructuralScalarFunctionAbi>,
}

impl PartialEq for LegalizedFunctionAbi {
    fn eq(&self, other: &Self) -> bool {
        self.machine == other.machine
            && self.assembly_return == other.assembly_return
            && self.assembly_hardware_entry == other.assembly_hardware_entry
            && self.assembly_verbatim == other.assembly_verbatim
            && self.call_plan == other.call_plan
            && self.ordinary_entry == other.ordinary_entry
            && (std::sync::Arc::ptr_eq(
                &self.assembly_register_versions,
                &other.assembly_register_versions,
            ) || self.assembly_register_versions == other.assembly_register_versions)
            && (std::sync::Arc::ptr_eq(&self.entry_scalar_codecs, &other.entry_scalar_codecs)
                || self.entry_scalar_codecs == other.entry_scalar_codecs)
            && (std::sync::Arc::ptr_eq(&self.scalar_parameters, &other.scalar_parameters)
                || self.scalar_parameters == other.scalar_parameters)
            && (std::sync::Arc::ptr_eq(&self.structural_parameters, &other.structural_parameters)
                || self.structural_parameters == other.structural_parameters)
            && self.scalar == other.scalar
            && self.mixed_structural_scalar == other.mixed_structural_scalar
    }
}

impl LegalizedFunctionAbi {
    /// Every retained scalar lane, including the specialized result views.
    pub fn scalar_values(&self) -> impl Iterator<Item = &ScalarAbiValue> {
        self.scalar_parameters
            .iter()
            .chain(
                self.scalar
                    .iter()
                    .flat_map(|abi| abi.parameters.iter().chain(abi.result.iter())),
            )
            .chain(self.mixed_structural_scalar.iter().flat_map(|abi| {
                abi.scalar_parameters
                    .iter()
                    .chain(std::iter::once(&abi.result))
            }))
    }

    /// The calling plan and parameters the function publishes as its
    /// parameter ABI, when [`publishes_parameter_abi`] says it has one.
    pub fn parameter_abi(
        &self,
    ) -> Option<(&CallPlan, &[ScalarAbiValue], &[TargetStructuralParameter])> {
        publishes_parameter_abi(
            &self.call_plan,
            &self.scalar_parameters,
            &self.structural_parameters,
            self.scalar.is_some() || self.mixed_structural_scalar.is_some(),
        )
        .then_some((
            &self.call_plan,
            self.scalar_parameters.as_ref(),
            self.structural_parameters.as_ref(),
        ))
    }
}

/// Whether a function publishes its calling plan and parameters as a
/// parameter ABI: a Unit function that takes scalar arguments or owned
/// structural inputs, or a function with a result that has neither a scalar
/// nor a mixed scalar ABI.
pub fn publishes_parameter_abi(
    call_plan: &CallPlan,
    scalar_parameters: &[ScalarAbiValue],
    structural_parameters: &[TargetStructuralParameter],
    has_scalar_or_mixed_abi: bool,
) -> bool {
    let takes_inputs = !scalar_parameters.is_empty()
        || structural_parameters
            .iter()
            .any(|parameter| parameter.access == terminal_psi::StructuralAccess::Owned);
    match call_plan.result {
        None => takes_inputs,
        Some(_) => !has_scalar_or_mixed_abi,
    }
}
