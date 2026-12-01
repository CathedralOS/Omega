/*
We admit and execute Linux kernel process-identity syscalls (`getpid`,
`getpgid`) on matching Linux hosts.

Admission selects the syscall by exact target profile and Linux kernel number
(`x86_64`: 39/121, `aarch64`: 172/155), checks the declaration and validated
syscall ABI plan, and refuses any non-matching host before guest effects
without substituting another OS's process query.
*/

use calling_conventions::{CallSignature, ValueShape};
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalScalarValue,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryParameterKind};

use super::TerminalRuntimeError;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum LinuxProcessIdentityOperation {
    GetPid,
    GetPgid,
}

impl LinuxProcessIdentityOperation {
    fn from_syscall(target: TargetProfile, number: i64) -> Option<Self> {
        match (target, number) {
            (TargetProfile::LinuxX64, 39) | (TargetProfile::LinuxArm64, 172) => Some(Self::GetPid),
            (TargetProfile::LinuxX64, 121) | (TargetProfile::LinuxArm64, 155) => {
                Some(Self::GetPgid)
            }
            _ => None,
        }
    }
}

pub(super) struct LinuxProcessIdentityImport {
    signature: TerminalImportSignature,
    boundary: BoundaryMachineId,
    operation: LinuxProcessIdentityOperation,
    word: IntegerType,
}

impl LinuxProcessIdentityImport {
    pub(super) fn admit(
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(system_call) = binding.system_call() else {
            return Ok(None);
        };
        let Some(operation) =
            LinuxProcessIdentityOperation::from_syscall(system_call.target, system_call.number)
        else {
            return Ok(None);
        };
        let invalid = super::unprovisioned(
            "Linux process identity syscall differs from its exact declaration/ABI",
        );
        let word = IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
        let scalar = ScalarType::Integer(word);
        let signature = TerminalImportSignature::from(declaration);
        let result = if signature.result.is_unit() {
            None
        } else if signature.result == BoundaryMachineResult::Scalar(scalar.into()) {
            Some(ValueShape::integer(4, 4))
        } else {
            return Err(invalid());
        };
        let (parameters_match, native_parameters) = match operation {
            LinuxProcessIdentityOperation::GetPid => (
                signature.scalar_parameters.is_empty()
                    && signature.structural_parameters.is_empty()
                    && declaration.parameter_order.is_empty(),
                Vec::new(),
            ),
            LinuxProcessIdentityOperation::GetPgid => (
                signature.scalar_parameters == [scalar]
                    && signature.structural_parameters.is_empty()
                    && declaration.parameter_order == [BoundaryParameterKind::Scalar],
                vec![ValueShape::integer(4, 4)],
            ),
        };
        if !parameters_match {
            return Err(invalid());
        }
        super::admit_exact_foreign_call(
            &signature,
            declaration,
            binding,
            &CallSignature {
                parameters: native_parameters,
                result,
            },
        )?;
        if !super::host_supplies_target(system_call.target) {
            return Err(TerminalRuntimeError::missing(
                "runtime-linux-process-identity",
                format!(
                    "Linux process identity syscall {} for {} requires a matching Linux host",
                    system_call.number,
                    system_call.target.target_name(),
                ),
            ));
        }
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            operation,
            word,
        }))
    }

    fn result(&self, status: i32) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if self.signature.result.is_unit() {
            return Ok(TerminalEffectResult::Unit);
        }
        let value = IntegerValue::Signed(i128::from(status));
        if !self.word.admits(value) {
            return Err(TerminalEffectRejection::new(
                "Linux process identity result exceeds its signed 32-bit carrier",
            ));
        }
        Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            scalar_type: self.word,
            value,
        }))
    }
}

import_signature_via_clone!(LinuxProcessIdentityImport);

impl TerminalEffectHandler for LinuxProcessIdentityImport {
    handle_effect_requires_dispatch!(
        "Linux process identity syscall requires authenticated scalar dispatch"
    );

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage_buffers: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid = super::refusal(
            "Linux process identity operands differ from the admitted syscall contract",
        );
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !call.structural_arguments.is_empty()
            || !byte_buffers.is_empty()
            || !storage_buffers.is_empty()
        {
            return Err(invalid());
        }
        let status = match self.operation {
            LinuxProcessIdentityOperation::GetPid => {
                if !call.arguments.is_empty() {
                    return Err(invalid());
                }
                native_provider_runtime::linux_getpid()
            }
            LinuxProcessIdentityOperation::GetPgid => {
                let [
                    TerminalScalarValue::Integer {
                        scalar_type,
                        value: IntegerValue::Signed(pid),
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *scalar_type != self.word {
                    return Err(invalid());
                }
                let pid = i32::try_from(*pid).map_err(|_| invalid())?;
                native_provider_runtime::linux_getpgid(pid)
            }
        }
        .map_err(|error| {
            TerminalEffectRejection::new(format!("host Linux process identity syscall: {error}"))
        })?;
        self.result(status)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use calling_conventions::{CallingPolicy, evaluate_ordinary_boundary_entry_plan};
    use semantic_vocabulary::BoundaryRequirementKind;
    use target_vocabulary::{
        NormalizedForeignCallMechanism, NormalizedForeignExecution, NormalizedSystemCallBinding,
    };
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, NominalDeclarationIdentity, TerminalModule,
    };

    fn i32_type() -> IntegerType {
        IntegerType::new(IntegerSign::Signed, 32).unwrap()
    }

    fn declaration(
        scalar_parameters: Vec<ScalarType>,
        result: BoundaryMachineResult,
    ) -> BoundaryMachineDeclaration {
        let parameter_order = vec![BoundaryParameterKind::Scalar; scalar_parameters.len()];
        let identity = TerminalModule::declarations()
            .identities
            .into_builder()
            .intern("ProcessProbe::syscall");
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(1).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: false,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order,
            scalar_parameters,
            crash_routes: Vec::new(),
            structural_parameters: Vec::new(),
            result,
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    fn syscall_binding(
        target: TargetProfile,
        number: i64,
        policy: CallingPolicy,
        signature: &CallSignature,
    ) -> NormalizedForeignCallBinding {
        let boundary_entry_plan = evaluate_ordinary_boundary_entry_plan(policy, signature)
            .unwrap()
            .plan()
            .clone();
        NormalizedForeignCallBinding {
            mechanism: NormalizedForeignCallMechanism::SystemCall(NormalizedSystemCallBinding {
                target,
                number,
                requirement_identity: "ProcessProbe::syscall".into(),
                execution: NormalizedForeignExecution::NativeBinding([1; 32]),
            }),
            boundary_entry_plan,
        }
    }

    #[test]
    fn validates_syscall_plan_and_refuses_unavailable_target_host_before_execution() {
        let i32_scalar = ScalarType::Integer(i32_type());
        let getpid_decl = declaration(Vec::new(), BoundaryMachineResult::Scalar(i32_scalar.into()));
        let getpgid_decl = declaration(
            vec![i32_scalar],
            BoundaryMachineResult::Scalar(i32_scalar.into()),
        );

        for (target, policy, getpid_nr, getpgid_nr) in [
            (
                TargetProfile::LinuxX64,
                CallingPolicy::LinuxSyscallX86_64,
                39,
                121,
            ),
            (
                TargetProfile::LinuxArm64,
                CallingPolicy::LinuxSyscallAarch64,
                172,
                155,
            ),
        ] {
            let getpid_sig = CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(4, 4)),
            };
            let getpgid_sig = CallSignature {
                parameters: vec![ValueShape::integer(4, 4)],
                result: Some(ValueShape::integer(4, 4)),
            };
            let getpid_binding = syscall_binding(target, getpid_nr, policy, &getpid_sig);
            let getpgid_binding = syscall_binding(target, getpgid_nr, policy, &getpgid_sig);

            let matches_host = Some(target) == TargetProfile::host_if_supported();
            for (decl, binding) in [
                (&getpid_decl, &getpid_binding),
                (&getpgid_decl, &getpgid_binding),
            ] {
                let admitted = LinuxProcessIdentityImport::admit(decl, binding);
                if matches_host {
                    assert!(admitted.unwrap().is_some());
                } else {
                    let error = admitted
                        .err()
                        .expect("non-matching host must refuse before execution");
                    assert!(error.unavailable_before_guest_effects(), "{error}");
                    assert!(
                        matches!(
                            error,
                            TerminalRuntimeError::MissingProvision {
                                capability: "runtime-linux-process-identity",
                                ..
                            }
                        ),
                        "{error}"
                    );
                }
            }
        }
    }

    #[test]
    fn rejects_invalid_syscall_plan_or_mismatched_declaration_on_every_host() {
        let i32_scalar = ScalarType::Integer(i32_type());
        let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        // Wrong calling policy (ordinary C ABI instead of Linux syscall ABI) must fail plan validation.
        let getpid_decl = declaration(Vec::new(), BoundaryMachineResult::Scalar(i32_scalar.into()));
        let wrong_policy_binding = syscall_binding(
            TargetProfile::LinuxX64,
            39,
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(4, 4)),
            },
        );
        assert!(matches!(
            LinuxProcessIdentityImport::admit(&getpid_decl, &wrong_policy_binding),
            Err(TerminalRuntimeError::InvalidProvision(
                "foreign call binding has no valid entry mechanism"
            ))
        ));

        // Wrong parameter width on getpgid must fail declaration validation.
        let wrong_param_decl = declaration(
            vec![i64_scalar],
            BoundaryMachineResult::Scalar(i32_scalar.into()),
        );
        let getpgid_binding = syscall_binding(
            TargetProfile::LinuxX64,
            121,
            CallingPolicy::LinuxSyscallX86_64,
            &CallSignature {
                parameters: vec![ValueShape::integer(4, 4)],
                result: Some(ValueShape::integer(4, 4)),
            },
        );
        assert!(matches!(
            LinuxProcessIdentityImport::admit(&wrong_param_decl, &getpgid_binding),
            Err(TerminalRuntimeError::InvalidProvision(
                "Linux process identity syscall differs from its exact declaration/ABI"
            ))
        ));

        // Unsupported syscall number returns Ok(None) so host_imports::bind refuses it as unavailable.
        let unknown_binding = syscall_binding(
            TargetProfile::LinuxX64,
            999_999,
            CallingPolicy::LinuxSyscallX86_64,
            &CallSignature {
                parameters: Vec::new(),
                result: Some(ValueShape::integer(4, 4)),
            },
        );
        assert!(
            LinuxProcessIdentityImport::admit(&getpid_decl, &unknown_binding)
                .unwrap()
                .is_none()
        );
    }
}
