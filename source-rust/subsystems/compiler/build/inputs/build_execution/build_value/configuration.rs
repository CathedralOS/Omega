// Decodes normalized `EvaluatedBuildSettings` and `OptimizationReportRequest` from an evaluated `BuildTimeValue` for `build_value`.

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
    let field = |name: &str| -> Option<&BuildTimeValue> {
        fields
            .iter()
            .find(|(field, _)| field.as_ref() == name)
            .map(|(_, value)| value)
    };
    let required_field =
        |name: &str| field(name).ok_or_else(|| format!("the Build carries no `{name}` field"));
    let x86_deployment_claim =
        decode_x86_deployment_claim(required_field("x86_deployment_features")?)?;
    let (application_intent, subsystem) = decode_subsystem(required_field("subsystem")?)?;

    let application_identifier = match field("identifier") {
        Some(BuildTimeValue::Text(bytes)) => {
            if bytes.is_empty() {
                None
            } else {
                Some(ApplicationIdentifier::new(bytes).map_err(|reason| {
                    format!("Build.identifier is not a valid application identifier: {reason}")
                })?)
            }
        }
        Some(other) => return Err(format!("Build.identifier must be bytes, got {other:?}")),
        None => None,
    };

    let elf_interpreters = match field("elf_interpreter") {
        Some(BuildTimeValue::Struct { fields, .. }) => elf_interpreter_selections(fields)?,
        Some(other) => {
            return Err(format!(
                "Build.elf_interpreter must be an ElfInterpreterSelection struct, got {other:?}"
            ));
        }
        None => ElfInterpreterSelections::default(),
    };

    // Testing defaults to enabled; builds predating the `tests` facet omit the
    // field and keep that default.
    let tests_disabled = match field("tests") {
        Some(BuildTimeValue::Struct { fields, .. }) => match fields
            .iter()
            .find(|(field, _)| field.as_ref() == "disabled")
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
        Some(other) => {
            return Err(format!(
                "Build.tests must be a BuildTests struct, got {other:?}"
            ));
        }
        None => false,
    };

    let proof_index_expansion_terms = match field("proof") {
        Some(BuildTimeValue::Struct { fields, .. }) => match fields
            .iter()
            .find(|(field, _)| field.as_ref() == "index_expansion_terms")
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
        Some(other) => {
            return Err(format!(
                "Build.proof must be a ProofWorkPolicy struct, got {other:?}"
            ));
        }
        None => crate::normalized_build_settings::DEFAULT_PROOF_INDEX_EXPANSION_TERMS,
    };

    let (optimizations, optimization_report) =
        optimization::extract(required_field("optimizations")?)?;

    Ok((
        EvaluatedBuildSettings {
            application_intent,
            application_identifier,
            subsystem,
            optimizations,
            x86_deployment_claim,
            cpu_features: match field("cpu_features") {
                Some(value) => super::cpu_features::extract(value, x86_deployment_claim)?,
                None => Vec::new(),
            },
            elf_interpreters,
            tests_disabled,
            proof_index_expansion_terms,
        },
        optimization_report,
    ))
}

// One Build-wide claim. Each realized profile admits it independently.
fn decode_x86_deployment_claim(value: &BuildTimeValue) -> Result<X86DeploymentClaim, String> {
    let BuildTimeValue::Case { variant, payload } = value else {
        return Err(
            "Build.x86_deployment_features is not an X86DeploymentFeatures case".to_owned(),
        );
    };
    if !payload.is_empty() {
        return Err(format!(
            "Build.x86_deployment_features case `{variant}` unexpectedly carries a payload"
        ));
    }
    Ok(match variant.as_ref() {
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
    })
}

// Only named hosted cases choose presentation intent. A raw PE word never does.
fn decode_subsystem(
    value: &BuildTimeValue,
) -> Result<(Option<HostedApplicationIntent>, u16), String> {
    let BuildTimeValue::Case { variant, payload } = value else {
        return Err(format!(
            "Build.subsystem must be a Subsystem variant, got {value:?}"
        ));
    };
    match (variant.as_ref(), payload.as_slice()) {
        ("Console", []) => Ok((Some(HostedApplicationIntent::Console), 3)),
        ("Gui", []) => Ok((Some(HostedApplicationIntent::Gui), 2)),
        ("EfiApplication", []) => Ok((None, 10)),
        ("Console" | "Gui" | "EfiApplication", _) => {
            Err(format!("Subsystem::{variant} does not take a payload"))
        }
        ("Unspecified", [(name, BuildTimeValue::Int(word))]) if name.as_ref() == "value" => {
            let word = u16::try_from(*word).map_err(|_| {
                format!("Unspecified subsystem value {word} is outside the u16 range")
            })?;
            Ok((None, word))
        }
        ("Unspecified", _) => {
            Err("Subsystem::Unspecified requires exactly one integer field `value`".to_owned())
        }
        (other, _) => Err(format!("unknown Subsystem case `{other}`")),
    }
}

fn elf_interpreter_selections(
    rows: &[(Box<str>, BuildTimeValue)],
) -> Result<ElfInterpreterSelections, String> {
    let mut selections = ElfInterpreterSelections::default();
    for target in target::ELF_INTERPRETER_TARGET_PROFILES {
        let name = target.target_name();
        let Some((_, value)) = rows.iter().find(|(row, _)| row.as_ref() == name) else {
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
