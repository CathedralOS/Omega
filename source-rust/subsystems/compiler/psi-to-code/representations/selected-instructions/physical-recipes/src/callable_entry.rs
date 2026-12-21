// Callable physical entry recipes, inbound-to-internal parameter permutation validation, and identity-transport detection.
use crate::PhysicalRecipe;
use crate::native_entry_bridge::{
    NativeEntryBridgePlan, NativeEntryBridgeRequest, NativeEntryParameter,
};
use calling_conventions::BoundaryEntryPlan;
use function_identity::MachineFunctionIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableContext {
    pub psi: terminal_psi::TerminalPsiIdentity,
    pub entry: semantic_vocabulary::MachineId,
    pub effects: calling_conventions::StateEffectsEvidence,
    pub inbound: BoundaryEntryPlan,
    pub ordinals: Vec<u32>, // Permutation mapping each internal parameter index to its inbound ABI parameter ordinal.
}

pub type CallableEntry<Origin, Cpu> = PhysicalRecipe<Origin, CallableInstructions<Origin, Cpu>>;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableInstructions<Origin, Cpu> {
    pub context: CallableContext,
    pub bridge: Option<NativeEntryBridgePlan<Origin>>,
    pub cpu: Cpu,
}
impl<Origin, Cpu> CallableEntry<Origin, Cpu> {
    pub fn into_parts(self) -> CallableInstructions<Origin, Cpu> {
        self.instructions
    }
}

pub type PrivateEntry<Origin, Cpu> = PhysicalRecipe<Origin, PrivateEntryParts<Origin, Cpu>>;
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PrivateEntryParts<Origin, Cpu> {
    pub identity: MachineFunctionIdentity,
    pub transport: CallableEntry<Origin, Cpu>,
}
impl<Origin, Cpu> PrivateEntry<Origin, Cpu> {
    pub fn into_parts(self) -> PrivateEntryParts<Origin, Cpu> {
        self.instructions
    }
    pub fn bridge(&self) -> Option<&NativeEntryBridgePlan<Origin>> {
        self.instructions.transport.instructions.bridge.as_ref()
    }
    pub fn cpu_state(&self) -> &Cpu {
        &self.instructions.transport.instructions.cpu
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum EntryRequestError {
    Mismatch(&'static str),
    Unsupported(&'static str),
    Overflow,
}
use EntryRequestError as Error;
impl std::fmt::Display for EntryRequestError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(reason) | Self::Unsupported(reason) => f.write_str(reason),
            Self::Overflow => f.write_str("shared object coordinate exceeds supported size"),
        }
    }
}
impl std::error::Error for EntryRequestError {}

// Validates that `inbound_ordinals` is a bijection over `inbound.call.parameters` and pairs
// each internal parameter with its entry scalar codec. Uses a single `u64` bitmask for the
// common `<= 64` parameter case to avoid heap allocation, falling back to `Vec<bool>` above 64.
pub fn native_entry_request_from_abi(
    target: target::NativeTarget,
    abi: &target_vocabulary::LegalizedFunctionAbi,
    effects: calling_conventions::StateEffectsEvidence,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: &[u32],
) -> Result<NativeEntryBridgeRequest, Error> {
    let internal = &abi.call_plan;
    if inbound_ordinals.len() != internal.parameters.len()
        || inbound.call.parameters.len() != internal.parameters.len()
    {
        return Err(Error::Mismatch("callable entry formal count differs"));
    }
    let param_count = inbound_ordinals.len();
    let mut used_mask = 0u64;
    let mut used_large = if param_count > 64 {
        vec![false; param_count]
    } else {
        Vec::new()
    };
    let mut parameters = arena::Arena::with_capacity(param_count);
    if abi.scalar_parameters.len() + abi.structural_parameters.len() != internal.parameters.len() {
        return Err(Error::Mismatch(
            "callable body parameters differ from its retained ABI",
        ));
    }
    for (internal_ordinal, ordinal) in inbound_ordinals.iter().enumerate() {
        let ordinal_index = usize::try_from(*ordinal).map_err(|_| Error::Overflow)?;
        if inbound.call.parameters.get(ordinal_index).is_none() {
            return Err(Error::Mismatch(
                "callable entry ordinals are not a permutation",
            ));
        }
        let already_used = if param_count <= 64 {
            let bit = 1u64 << ordinal_index;
            let seen = (used_mask & bit) != 0;
            used_mask |= bit;
            seen
        } else {
            let slot = &mut used_large[ordinal_index];
            let seen = *slot;
            *slot = true;
            seen
        };
        if already_used {
            return Err(Error::Mismatch(
                "callable entry ordinals are not a permutation",
            ));
        }
        let scalar_codec = abi
            .entry_scalar_codecs
            .get(internal_ordinal)
            .ok_or(Error::Mismatch("callable entry conversion is missing"))?
            .ok_or(Error::Unsupported(
                "callable scalar referent has no native codec",
            ))?;
        parameters.insert(NativeEntryParameter {
            inbound_ordinal: *ordinal,
            scalar_codec,
        });
    }
    Ok(NativeEntryBridgeRequest {
        target,
        internal: internal.clone(),
        inbound: inbound.clone(),
        body_footprint: Some(effects),
        parameters,
    })
}

// True when the inbound ABI and internal call plan agree on policy, control, result, stack
// geometry, clobbers, and every permuted parameter's transport, so no bridge thunk is needed.
pub fn identity_transport(request: &NativeEntryBridgeRequest) -> bool {
    let internal = &request.internal;
    let inbound = &request.inbound.call;
    internal.policy == inbound.policy
        && internal.entry_control == inbound.entry_control
        && internal.result == inbound.result
        && internal.callback_materializations == inbound.callback_materializations
        && internal.stack_alignment == inbound.stack_alignment
        && internal.shadow_bytes == inbound.shadow_bytes
        && internal.ordinary_clobbers == inbound.ordinary_clobbers
        && internal
            .parameters
            .iter()
            .zip(request.parameters.iter())
            .all(|(placement, (_, parameter))| {
                inbound
                    .parameters
                    .get(parameter.inbound_ordinal as usize)
                    .is_some_and(|native| placement.has_same_parameter_transport(native))
            })
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{
        StateEffectsEvidence, process_entry::exact_hosted_physical_boundary_entry_plan,
    };
    use target::{ProgramEntryPhysicalContractPackage as Package, TargetProfile};

    #[test]
    fn native_entry_request_validates_permutations_and_identity_transport() {
        let target = TargetProfile::MacosArm64.native_target();
        let inbound = exact_hosted_physical_boundary_entry_plan(Package::MacosArm64)
            .unwrap()
            .plan()
            .clone();
        let u64_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
        let mut internal = inbound.call.clone();
        // Permute internal parameters as [3, 0, 1, 2] of inbound parameters.
        internal.parameters.rotate_right(1);
        let scalar_parameters = internal
            .parameters
            .iter()
            .enumerate()
            .map(|(i, placement)| target_vocabulary::ScalarAbiValue {
                value: semantic_vocabulary::ValueId::new((i + 1) as u64).unwrap(),
                scalar_type: u64_scalar,
                placement: placement.clone(),
            })
            .collect();
        let abi = target_vocabulary::LegalizedFunctionAbi {
            ordinary_entry: None,
            assembly_return: None,
            assembly_register_versions: Vec::new(),
            assembly_hardware_entry: None,
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            call_plan: internal,
            entry_scalar_codecs: vec![Some(0), Some(11), Some(0), Some(0)],
            scalar_parameters,
            structural_parameters: Vec::new(),
            scalar: None,
            mixed_structural_scalar: None,
        };
        let req = native_entry_request_from_abi(
            target,
            &abi,
            StateEffectsEvidence::empty(),
            &inbound,
            &[3, 0, 1, 2],
        )
        .unwrap();
        assert!(identity_transport(&req));
        let non_id = native_entry_request_from_abi(
            target,
            &abi,
            StateEffectsEvidence::empty(),
            &inbound,
            &[0, 1, 2, 3],
        )
        .unwrap();
        assert!(!identity_transport(&non_id));
        assert!(
            native_entry_request_from_abi(
                target,
                &abi,
                StateEffectsEvidence::empty(),
                &inbound,
                &[1, 1, 2, 3],
            )
            .is_err()
        );
        assert!(
            native_entry_request_from_abi(
                target,
                &abi,
                StateEffectsEvidence::empty(),
                &inbound,
                &[0, 1, 2, 4],
            )
            .is_err()
        );
    }
}
