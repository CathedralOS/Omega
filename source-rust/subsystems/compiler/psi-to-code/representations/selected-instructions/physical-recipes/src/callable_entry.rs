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
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Mismatch(reason) | Self::Unsupported(reason) => formatter.write_str(reason),
            Self::Overflow => {
                formatter.write_str("shared object coordinate exceeds supported size")
            }
        }
    }
}
impl std::error::Error for EntryRequestError {}

/// The transport decision is made while validating the exact ordinal mapping.
/// Interrupt and physical entries still require their platform bridges.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CallableEntryPlan {
    pub request: NativeEntryBridgeRequest,
    pub is_identity_transport: bool,
}

pub fn plan_callable_entry(
    target: target::NativeTarget,
    abi: &target_vocabulary::LegalizedFunctionAbi,
    effects: calling_conventions::StateEffectsEvidence,
    inbound: &BoundaryEntryPlan,
    inbound_ordinals: impl IntoIterator<Item = u32>,
) -> Result<CallableEntryPlan, Error> {
    let internal = &abi.call_plan;
    let boundary = &inbound.call;
    let parameter_count = internal.parameters.len();
    const COUNT_ERROR: Error = Error::Mismatch("callable entry formal count differs");
    if boundary.parameters.len() != parameter_count {
        return Err(COUNT_ERROR);
    }
    if abi.scalar_parameters.len() + abi.structural_parameters.len() != internal.parameters.len() {
        return Err(Error::Mismatch(
            "callable body parameters differ from its retained ABI",
        ));
    }
    let mut is_identity_transport = internal.policy == boundary.policy
        && internal.entry_control == boundary.entry_control
        && internal.result == boundary.result
        && internal.callback_materializations == boundary.callback_materializations
        && internal.stack_alignment == boundary.stack_alignment
        && internal.shadow_bytes == boundary.shadow_bytes
        && internal.ordinary_clobbers == boundary.ordinary_clobbers;

    // Keep the common case allocation-free for scratch, with the same
    // permutation check for every arity.
    let mut inline = [false; 64];
    let mut spill;
    let seen = if parameter_count <= inline.len() {
        &mut inline[..parameter_count]
    } else {
        spill = vec![false; parameter_count];
        spill.as_mut_slice()
    };
    let mut parameters = arena::Arena::with_capacity(parameter_count);
    let mut ordinals = inbound_ordinals.into_iter();
    for (internal_ordinal, placement) in internal.parameters.iter().enumerate() {
        let ordinal = ordinals.next().ok_or(COUNT_ERROR)?;
        let index = usize::try_from(ordinal).map_err(|_| Error::Overflow)?;
        if index >= parameter_count || std::mem::replace(&mut seen[index], true) {
            return Err(Error::Mismatch(
                "callable entry ordinals are not a permutation",
            ));
        }
        is_identity_transport = is_identity_transport
            && placement.has_same_parameter_transport(&boundary.parameters[index]);
        let scalar_codec = abi
            .entry_scalar_codecs
            .get(internal_ordinal)
            .ok_or(Error::Mismatch("callable entry conversion is missing"))?
            .ok_or(Error::Unsupported(
                "callable scalar referent has no native codec",
            ))?;
        parameters.insert(NativeEntryParameter {
            inbound_ordinal: ordinal,
            scalar_codec,
        });
    }
    if ordinals.next().is_some() {
        return Err(COUNT_ERROR);
    }
    Ok(CallableEntryPlan {
        request: NativeEntryBridgeRequest {
            target,
            internal: internal.clone(),
            inbound: inbound.clone(),
            body_footprint: Some(effects),
            parameters,
        },
        is_identity_transport,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{
        CallPlan, CallSignature, CallingPolicy, StateEffectsEvidence, ValueShape,
        evaluate_ordinary_boundary_entry_plan,
        process_entry::exact_hosted_physical_boundary_entry_plan,
    };
    use target::{ProgramEntryPhysicalContractPackage as Package, TargetProfile};

    fn scalar_abi(internal: CallPlan) -> target_vocabulary::LegalizedFunctionAbi {
        let u64_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .unwrap(),
        );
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
        target_vocabulary::LegalizedFunctionAbi {
            ordinary_entry: None,
            assembly_return: None,
            assembly_register_versions: std::sync::Arc::from([]),
            assembly_hardware_entry: None,
            assembly_verbatim: false,
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            entry_scalar_codecs: vec![Some(0); internal.parameters.len()].into(),
            call_plan: internal,
            scalar_parameters,
            structural_parameters: std::sync::Arc::from([]),
            scalar: None,
            mixed_structural_scalar: None,
        }
    }

    #[test]
    fn evaluated_stack_parameters_use_the_full_ordinal_mapping() {
        let signature = CallSignature {
            parameters: vec![ValueShape::integer(8, 8); 72],
            result: None,
        };
        let evaluated =
            evaluate_ordinary_boundary_entry_plan(CallingPolicy::SystemVAMD64, &signature).unwrap();
        let inbound = evaluated.plan();
        let abi = scalar_abi(inbound.call.clone());
        let mut ordinals: Vec<u32> = (0..72).collect();
        let plan = |indices: &[u32]| {
            plan_callable_entry(
                TargetProfile::LinuxX64.native_target(),
                &abi,
                StateEffectsEvidence::empty(),
                inbound,
                indices.iter().copied(),
            )
        };
        assert!(plan(&ordinals).unwrap().is_identity_transport);
        ordinals.swap(68, 71);
        assert!(!plan(&ordinals).unwrap().is_identity_transport);
        ordinals[71] = 71;
        assert_eq!(
            plan(&ordinals),
            Err(Error::Mismatch(
                "callable entry ordinals are not a permutation"
            ))
        );
    }

    #[test]
    fn native_entry_request_validates_permutations_and_identity_transport() {
        let target = TargetProfile::MacosArm64.native_target();
        let inbound = exact_hosted_physical_boundary_entry_plan(Package::MacosArm64)
            .unwrap()
            .plan()
            .clone();
        let mut internal = inbound.call.clone();
        // Permute internal parameters as [3, 0, 1, 2] of inbound parameters.
        internal.parameters.rotate_right(1);
        let mut abi = scalar_abi(internal);
        let mut codecs = abi.entry_scalar_codecs.to_vec();
        codecs[1] = Some(11);
        abi.entry_scalar_codecs = codecs.into();
        let req = plan_callable_entry(
            target,
            &abi,
            StateEffectsEvidence::empty(),
            &inbound,
            [3, 0, 1, 2],
        )
        .unwrap();
        assert!(req.is_identity_transport);
        assert_eq!(
            req.request.parameters.iter().nth(1).unwrap().1.scalar_codec,
            11
        );
        let retained = req
            .request
            .parameters
            .iter()
            .map(|(_, row)| row.inbound_ordinal);
        assert_eq!(
            plan_callable_entry(
                target,
                &abi,
                StateEffectsEvidence::empty(),
                &inbound,
                retained
            )
            .unwrap(),
            req
        );
        for ordinals in [&[3, 0, 1][..], &[3, 0, 1, 2, 0]] {
            assert_eq!(
                plan_callable_entry(
                    target,
                    &abi,
                    StateEffectsEvidence::empty(),
                    &inbound,
                    ordinals.iter().copied()
                ),
                Err(Error::Mismatch("callable entry formal count differs"))
            );
        }
        let non_id = plan_callable_entry(
            target,
            &abi,
            StateEffectsEvidence::empty(),
            &inbound,
            [0, 1, 2, 3],
        )
        .unwrap();
        assert!(!non_id.is_identity_transport);
        assert!(
            plan_callable_entry(
                target,
                &abi,
                StateEffectsEvidence::empty(),
                &inbound,
                [1, 1, 2, 3],
            )
            .is_err()
        );
        assert!(
            plan_callable_entry(
                target,
                &abi,
                StateEffectsEvidence::empty(),
                &inbound,
                [0, 1, 2, 4],
            )
            .is_err()
        );
    }
}
