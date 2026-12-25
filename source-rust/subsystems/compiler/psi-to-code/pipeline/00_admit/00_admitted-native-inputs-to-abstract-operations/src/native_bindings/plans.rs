// Support module implementing Build locator validation and receipt sealing for
// `native_bindings::normalize_native_binding`.
use build_model::receipts::NativeBindingMaterialization;
use build_providers::plans::{
    BuildNativeBindingOrigin, EvaluatedBindingEvaluationDigest,
    EvaluatedBindingMaterializationDigest, EvaluatedBindingProducerClosureDigest,
    EvaluatedBindingReceipt, EvaluatedBindingUsage, EvaluatedForeignImport,
    EvaluatedForeignSyscall,
};
use semantic_vocabulary::NativeBindingLocator;

#[cfg(test)]
#[path = "plans_tests.rs"]
mod tests;

/// Retains the actual Build evaluation's target-specific locator and receipt.
/// The requirement identity must come from its canonical declaration; the result
/// alone grants no provider, signature, package, or execution admission.
pub fn normalize_native_binding(
    supply: &NativeBindingMaterialization,
    requirement: &str,
    service_declaration: &[u8; 32],
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<build_providers::plans::EvaluatedNativeBinding, String> {
    if requirement.is_empty() || supply.requirement_identity.as_ref() != requirement {
        return Err("completed Build binding belongs to a different requirement".into());
    }
    if *service_declaration == [0; 32] || supply.service_declaration != *service_declaration {
        return Err("completed Build binding belongs to a different service contract".into());
    }
    supply.evaluation.validate()?;
    let target = target::TargetProfile::from_canonical_target_name(&supply.target)
        .map_err(|error| error.to_string())?;
    evaluate(supply, target, identities)
}

fn evaluate(
    supply: &NativeBindingMaterialization,
    target: target::TargetProfile,
    identities: &mut terminal_psi::TerminalIdentityTableBuilder,
) -> Result<build_providers::plans::EvaluatedNativeBinding, String> {
    use build_providers::plans::EvaluatedNativeBinding;
    let selection = supply;
    let author_identity = &selection.producer_identity;
    let source_occurrence_digest = selection.source_occurrence_digest;
    let (locator, binding_digest) = match &selection.locator {
        NativeBindingLocator::FunctionField(selector) => (
            None,
            build_providers::plans::EvaluatedFunctionField::identity_for(target, selector),
        ),
        NativeBindingLocator::Import(raw) => {
            let locator = target::normalize_foreign_locator(raw.clone(), target)
                .map_err(|reason| format!("native Build locator: {reason}"))?;
            let digest = locator.identity_digest();
            (Some(locator), digest)
        }
        NativeBindingLocator::Syscall { number } => {
            // Raw syscall numbers are only a valid binding mechanism on Linux
            // targets; other OSes require foreign imports or function fields.
            if !matches!(
                target,
                target::TargetProfile::LinuxArm64
                    | target::TargetProfile::LinuxX64
                    | target::TargetProfile::LinuxRiscv64
            ) {
                return Err("native Build syscall is not applicable to its target".into());
            }
            let number = u32::try_from(*number)
                .map_err(|_| "native Build syscall number does not fit u32")?;
            (
                None,
                build_providers::plans::evaluated_syscall_identity_digest(target, number),
            )
        }
    };
    // Bind `source_occurrence_digest` into both the producer-closure and
    // evaluation digests so a retained receipt cannot be replayed across
    // different Build evaluation sites.
    let mut closure = ::wire::digest_encoder::DomainDigestEncoder::new(
        b"omega.native-build-producer-closure.v1\0",
    );
    closure.raw(
        supply
            .evaluation
            .terminal_code
            .program_fingerprint
            .as_bytes(),
    );
    closure.raw(&source_occurrence_digest);
    let closure = EvaluatedBindingProducerClosureDigest::from_bytes(closure.finish())?;
    let usage = supply.evaluation.usage;
    let build_model::contracts::EvaluationMeasurementIdentity::TerminalPsi {
        work_schedule,
        storage_schedule,
    } = usage.measurement;
    let (work_schedule, storage_schedule) = (work_schedule.marker(), storage_schedule.marker());
    let retained_usage = EvaluatedBindingUsage::from_evaluator(
        usage.usage_schema_version,
        usage.step_schedule_marker,
        usage.work_units,
        usage.invocation_work_budget,
        usage.build_log_bytes,
        usage.filesystem_operation_attempts,
        usage.peak_live_storage_cells,
        usage.peak_live_payload_bytes,
        usage.result_storage_cells,
        usage.result_payload_bytes,
    )?;
    let mut evaluation = ::wire::digest_encoder::DomainDigestEncoder::new(
        b"omega.native-build-binding-evaluation.v1\0",
    );
    evaluation.raw(&supply.evaluation.identity_digest());
    evaluation.raw(&source_occurrence_digest);
    evaluation.raw(&binding_digest.as_bytes());
    let evaluation = EvaluatedBindingEvaluationDigest::from_bytes(evaluation.finish())?;
    let mut materialization = ::wire::digest_encoder::DomainDigestEncoder::new(
        b"omega.native-build-binding-materialization.v1\0",
    );
    materialization.bytes(target.target_name().as_bytes());
    materialization.raw(&binding_digest.as_bytes());
    let materialization =
        EvaluatedBindingMaterializationDigest::from_bytes(materialization.finish())?;
    let requirement_identity = identities.intern(&supply.requirement_identity);
    let receipt = EvaluatedBindingReceipt::from_evaluation(
        Some(selection.supplier_package),
        author_identity,
        identities,
        closure,
        work_schedule,
        retained_usage,
        evaluation,
        2,
        materialization,
        binding_digest,
    )?
    .with_build_origin(
        BuildNativeBindingOrigin {
            requirement_identity,
            source_occurrence_digest,
            terminal_code: supply.evaluation.terminal_code,
            work_schedule,
            storage_schedule,
            observation_digest: supply.evaluation.observation_digest,
        },
        identities.as_table(),
    )?;
    Ok(match (locator, &selection.locator) {
        (Some(locator), _) => EvaluatedNativeBinding::Import(
            EvaluatedForeignImport::from_retained_evidence(locator, receipt)?,
        ),
        (None, NativeBindingLocator::FunctionField(selector)) => {
            EvaluatedNativeBinding::FunctionField(
                build_providers::plans::EvaluatedFunctionField::from_retained_evidence(
                    target,
                    selector.clone(),
                    receipt,
                )?,
            )
        }
        (None, NativeBindingLocator::Syscall { number }) => EvaluatedNativeBinding::Syscall(
            EvaluatedForeignSyscall::from_retained_evidence(target, *number, receipt)?,
        ),
        _ => return Err("native Build materialization changed locator mechanism".into()),
    })
}
