// Normalized Build settings decoded from an evaluated `BuildTimeValue`, separate from executed selection receipts.
//
// `EvaluatedBuildSettings` captures the authored presentation intent (`application_intent`),
// optional `application_identifier`, PE `subsystem` word, root
// `optimizations`, `x86_deployment_claim`, and per-target `elf_interpreters`.
// Optional facets (`identifier`, `elf_interpreter`) default cleanly when omitted
// by builds that predate those surfaces.
// The `x86_deployment_claim` is a single Build value that each realized x86 profile
// admits independently via `X86DeploymentClaim::admit_for`, allowing a single Build
// to bind AArch64 targets alongside x86 targets without conflict.

use super::optimization;
use crate::normalized_build_settings::{
    ElfInterpreterSelections, EvaluatedBuildSettings, X86DeploymentClaim,
};
use build_model::values::BuildTimeValue;
use target::{ApplicationIdentifier, HostedApplicationIntent};

pub fn extract_build_settings(
    build: &BuildTimeValue,
) -> Result<
    (
        EvaluatedBuildSettings,
        crate::optimization_requests::OptimizationReportRequest,
    ),
    String,
> {
    let BuildTimeValue::Struct { fields, .. } = build else {
        return Err(format!("expected a Build struct, got {build:?}"));
    };
    let field = |name: &str| -> Result<&BuildTimeValue, String> {
        fields
            .iter()
            .find(|(field, _)| field == name)
            .map(|(_, value)| value)
            .ok_or_else(|| format!("the Build carries no `{name}` field"))
    };

    let x86_deployment_claim = {
        let BuildTimeValue::Case { variant, payload } = field("x86_deployment_features")? else {
            return Err(
                "Build.x86_deployment_features is not an X86DeploymentFeatures case".to_owned(),
            );
        };
        if !payload.is_empty() {
            return Err(format!(
                "Build.x86_deployment_features case `{variant}` unexpectedly carries a payload"
            ));
        }
        match variant.rsplit("::").next().unwrap_or(variant) {
            "Baseline" => X86DeploymentClaim::Baseline,
            "AvxFma3" => X86DeploymentClaim::AvxFma3,
            "Avx512Vnni" => X86DeploymentClaim::Avx512Vnni,
            "Avx512F" => X86DeploymentClaim::Avx512F,
            "AvxVnni" => X86DeploymentClaim::AvxVnni,
            "AvxFma3AvxVnni" => X86DeploymentClaim::AvxFma3AvxVnni,
            "AesNi" => X86DeploymentClaim::AesNi,
            "ShaNi" => X86DeploymentClaim::ShaNi,
            "AesNiShaNi" => X86DeploymentClaim::AesNiShaNi,
            "CompareExchange16Bytes" => X86DeploymentClaim::CompareExchange16Bytes,
            other => {
                return Err(format!(
                    "Build.x86_deployment_features has unknown X86DeploymentFeatures case `{other}`"
                ));
            }
        }
    };

    let (application_intent, subsystem) = match field("subsystem")? {
        BuildTimeValue::Case { variant, payload } => {
            match variant.rsplit("::").next().unwrap_or(variant) {
                "Console" => (Some(HostedApplicationIntent::Console), 3u16),
                "Gui" => (Some(HostedApplicationIntent::Gui), 2),
                "EfiApplication" => (None, 10),
                "Unspecified" => match payload.iter().find(|(name, _)| name == "value") {
                    Some((_, BuildTimeValue::Int(value))) => (
                        None,
                        u16::try_from(*value).map_err(|_| {
                            format!("Unspecified subsystem value {value} exceeds a u16")
                        })?,
                    ),
                    other => {
                        return Err(format!(
                            "Unspecified subsystem must not carry an integer value, got {other:?}"
                        ));
                    }
                },
                other => return Err(format!("unknown Subsystem case `{other}`")),
            }
        }
        other => {
            return Err(format!(
                "Build.subsystem must be a Subsystem variant, got {other:?}"
            ));
        }
    };

    let application_identifier = match field("identifier") {
        Ok(BuildTimeValue::Text(bytes)) => {
            if bytes.is_empty() {
                None
            } else {
                Some(ApplicationIdentifier::new(bytes).map_err(|reason| {
                    format!("Build.identifier is not a valid application identifier: {reason}")
                })?)
            }
        }
        Ok(other) => return Err(format!("Build.identifier must be bytes, got {other:?}")),
        Err(_) => None,
    };

    let elf_interpreters = match field("elf_interpreter") {
        Ok(BuildTimeValue::Struct { fields, .. }) => elf_interpreter_selections(fields)?,
        Ok(other) => {
            return Err(format!(
                "Build.elf_interpreter must be an ElfInterpreterSelection struct, got {other:?}"
            ));
        }
        Err(_) => ElfInterpreterSelections::default(),
    };

    // Testing is enabled unless authored otherwise; builds that predate the
    // facet carry no `tests` row and keep that default.
    let tests_disabled = match field("tests") {
        Ok(BuildTimeValue::Struct { fields, .. }) => match fields
            .iter()
            .find(|(field, _)| field == "disabled")
            .map(|(_, value)| value)
        {
            Some(BuildTimeValue::Bool(value)) => *value,
            Some(other) => {
                return Err(format!(
                    "Build.tests.disabled must be a bool, got {other:?}"
                ));
            }
            None => false,
        },
        Ok(other) => {
            return Err(format!(
                "Build.tests must be a BuildTests struct, got {other:?}"
            ));
        }
        Err(_) => false,
    };

    let proof_index_expansion_terms = match field("proof") {
        Ok(BuildTimeValue::Struct { fields, .. }) => match fields
            .iter()
            .find(|(field, _)| field == "index_expansion_terms")
            .map(|(_, value)| value)
        {
            Some(BuildTimeValue::Int(value)) => {
                if *value <= 0 {
                    return Err(format!(
                        "Build.proof.index_expansion_terms must be a positive integer (got {value}); 0 is rejected rather than unlimited"
                    ));
                }
                *value as u64
            }
            Some(other) => {
                return Err(format!(
                    "Build.proof.index_expansion_terms must be an integer, got {other:?}"
                ));
            }
            None => crate::normalized_build_settings::DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
        },
        Ok(other) => {
            return Err(format!(
                "Build.proof must be a ProofWorkPolicy struct, got {other:?}"
            ));
        }
        Err(_) => crate::normalized_build_settings::DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
    };

    let (optimizations, optimization_report) = optimization::extract(field("optimizations")?)?;

    Ok((
        EvaluatedBuildSettings {
            application_intent,
            application_identifier,
            subsystem,
            optimizations,
            x86_deployment_claim,
            cpu_features: match field("cpu_features") {
                Ok(value) => super::cpu_features::extract(value, x86_deployment_claim)?,
                Err(_) => Vec::new(),
            },
            elf_interpreters,
            tests_disabled,
            proof_index_expansion_terms,
        },
        optimization_report,
    ))
}

fn elf_interpreter_selections(
    rows: &[(String, BuildTimeValue)],
) -> Result<ElfInterpreterSelections, String> {
    let mut selections = ElfInterpreterSelections::default();
    for target in target::ELF_INTERPRETER_TARGET_PROFILES {
        let name = target.target_name();
        let Some((_, value)) = rows.iter().find(|(row, _)| row == name) else {
            continue;
        };
        let BuildTimeValue::Text(bytes) = value else {
            return Err(format!(
                "Build.elf_interpreter.{name} must be bytes, got {value:?}"
            ));
        };
        if bytes.is_empty() {
            continue;
        }
        let plan = target::normalize_elf_interpreter_plan(bytes.clone(), target)
            .map_err(|error| format!("Build.elf_interpreter.{name} is invalid: {error}"))?;
        selections.set_explicit(plan);
    }
    Ok(selections)
}
