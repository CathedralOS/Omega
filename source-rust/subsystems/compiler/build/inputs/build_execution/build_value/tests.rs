// Exercise returned settings through the same Build value used for execution.
use super::{BuildTimeValue, BuildValueAdmission, EvaluatedBuildSettings, X86DeploymentClaim};
use target::HostedApplicationIntent;

fn admission(include_facets: bool) -> BuildValueAdmission {
    BuildValueAdmission {
        identifier: include_facets,
        log: include_facets,
        declarations: include_facets,
        elf_interpreter: include_facets,
        cpu_features: include_facets,
        tests: include_facets,
        proof: include_facets,
    }
}

#[test]
fn optional_facets_preserve_initial_settings() {
    for (include_facets, count) in [(false, 6), (true, 13)] {
        let admission = admission(include_facets);
        let initial = admission.initial_value();
        let BuildTimeValue::Struct { fields, .. } = &initial else {
            panic!("expected a Build record");
        };
        assert_eq!(fields.len(), count);
        let (settings, _) = admission.extract(&initial).unwrap();
        assert_eq!(settings, EvaluatedBuildSettings::default());
    }
}

fn returned_case(
    setting: &str,
    variant: &str,
    payload: Vec<(Box<str>, BuildTimeValue)>,
) -> Result<EvaluatedBuildSettings, String> {
    let admission = admission(false);
    let mut returned = admission.initial_value();
    let BuildTimeValue::Struct { fields, .. } = &mut returned else {
        panic!("expected a Build record");
    };
    let (_, selected) = fields
        .iter_mut()
        .find(|(name, _)| name.as_ref() == setting)
        .unwrap();
    *selected = BuildTimeValue::Case {
        variant: Box::from(variant),
        payload,
    };
    admission.extract(&returned).map(|(settings, _)| settings)
}

fn word(value: i64) -> (Box<str>, BuildTimeValue) {
    (Box::from("value"), BuildTimeValue::Int(value))
}

#[test]
fn raw_pe_subsystem_never_selects_hosted_intent() {
    for (variant, intent, number) in [
        ("Console", Some(HostedApplicationIntent::Console), 3),
        ("Gui", Some(HostedApplicationIntent::Gui), 2),
        ("EfiApplication", None, 10),
    ] {
        let named = returned_case("subsystem", variant, vec![]).unwrap();
        assert_eq!(
            (named.application_intent, named.subsystem),
            (intent, number)
        );
        assert!(returned_case("subsystem", variant, vec![word(number.into())]).is_err());
    }
    for number in [0, 2, 3, 10, u16::MAX] {
        let raw = returned_case("subsystem", "Unspecified", vec![word(number.into())]).unwrap();
        assert_eq!((raw.application_intent, raw.subsystem), (None, number));
    }
}

#[test]
fn unspecified_requires_one_named_u16_value() {
    for payload in [
        vec![],
        vec![(Box::from("other"), BuildTimeValue::Int(2))],
        vec![(Box::from("value"), BuildTimeValue::Bool(true))],
        vec![word(2), word(3)],
    ] {
        let error = returned_case("subsystem", "Unspecified", payload).unwrap_err();
        assert!(
            error.contains("requires exactly one integer field `value`"),
            "{error}"
        );
    }
    for number in [-1, 65536] {
        assert!(returned_case("subsystem", "Unspecified", vec![word(number)]).is_err());
    }
    assert!(returned_case("subsystem", "Unknown", vec![]).is_err());
    assert!(returned_case("subsystem", "Other::Gui", vec![]).is_err());
}

#[test]
fn deployment_claims_require_payload_free_cases() {
    let setting = "x86_deployment_features";
    for (name, expected) in [
        ("Baseline", X86DeploymentClaim::Baseline),
        ("AvxFma3", X86DeploymentClaim::AvxFma3),
        ("Avx512Vnni", X86DeploymentClaim::Avx512Vnni),
        ("Avx512F", X86DeploymentClaim::Avx512F),
        ("AvxVnni", X86DeploymentClaim::AvxVnni),
        ("AvxFma3AvxVnni", X86DeploymentClaim::AvxFma3AvxVnni),
        ("AesNi", X86DeploymentClaim::AesNi),
        ("ShaNi", X86DeploymentClaim::ShaNi),
        ("AesNiShaNi", X86DeploymentClaim::AesNiShaNi),
        (
            "CompareExchange16Bytes",
            X86DeploymentClaim::CompareExchange16Bytes,
        ),
    ] {
        let settings = returned_case(setting, name, vec![]).unwrap();
        assert_eq!(settings.x86_deployment_claim, expected);
    }
    assert!(returned_case(setting, "Baseline", vec![word(1)]).is_err());
    assert!(returned_case(setting, "Avx10", vec![]).is_err());
    assert!(returned_case(setting, "Other::Baseline", vec![]).is_err());
}

#[test]
fn invalid_deployment_claim_precedes_invalid_subsystem() {
    let admission = admission(false);
    let mut returned = admission.initial_value();
    let BuildTimeValue::Struct { fields, .. } = &mut returned else {
        panic!("expected a Build record");
    };
    for (name, value) in fields {
        if matches!(name.as_ref(), "subsystem" | "x86_deployment_features") {
            *value = BuildTimeValue::Case {
                variant: Box::from("unknown"),
                payload: Vec::new(),
            };
        }
    }
    let refusal = admission.extract(&returned).unwrap_err();
    assert!(
        refusal.contains("unknown X86DeploymentFeatures case"),
        "{refusal}"
    );
}

#[test]
fn returned_optimizations_preserve_sparse_overrides_and_report() {
    use crate::optimization_requests::OptimizationReportRequest;
    use optimization_selections::Optimization;

    fn field<'a>(record: &'a mut BuildTimeValue, name: &str) -> &'a mut BuildTimeValue {
        let BuildTimeValue::Struct { fields, .. } = record else {
            panic!("expected a record containing {name}");
        };
        &mut fields
            .iter_mut()
            .find(|(key, _)| key.as_ref() == name)
            .unwrap()
            .1
    }

    let admission = admission(true);
    let mut returned = admission.initial_value();
    let options = field(&mut returned, "optimizations");
    *field(options, "human_report") = BuildTimeValue::Int(1);
    let BuildTimeValue::Array(slots) = field(options, "selected") else {
        panic!("expected optimization slots");
    };
    slots[0] = BuildTimeValue::Int(2);
    *slots.last_mut().unwrap() = BuildTimeValue::Int(1);

    let (settings, report) = admission.extract(&returned).unwrap();
    assert_eq!(report, OptimizationReportRequest::EmitHumanText);
    for (index, rule) in Optimization::ALL.into_iter().enumerate() {
        let expected = match index {
            0 => false,
            i if i + 1 == Optimization::ALL.len() => true,
            _ => rule.is_default_enabled(),
        };
        assert_eq!(settings.optimizations.contains(rule), expected, "{rule:?}");
    }
}
