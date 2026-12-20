// Constructs the interpreter's starting `BuildPlan` value under its admitted optional facets for `build_value`.

use super::BuildValueAdmission;
use build_model::values::BuildTimeValue;

// Product, package root, seal, x86 deployment, subsystem and optimizations
// are always present. Optional facets follow the admitted prelude.
fn initial_build_field_count(admission: &BuildValueAdmission) -> usize {
    const BASE_FIELDS: usize = 6;
    BASE_FIELDS
        + usize::from(admission.identifier)
        + usize::from(admission.cpu_features)
        + usize::from(admission.log)
        + usize::from(admission.declarations)
        + usize::from(admission.elf_interpreter)
        + usize::from(admission.tests)
        + usize::from(admission.proof)
}

pub(super) fn initial_value(admission: &BuildValueAdmission) -> BuildTimeValue {
    // Source cannot construct the issued seal in the Build borrowed from the host.
    let mut build_fields = Vec::with_capacity(initial_build_field_count(admission));
    build_fields.extend([
        (
            "product".to_owned(),
            BuildTimeValue::Case {
                variant: "Unselected".into(),
                payload: Vec::new(),
            },
        ),
        (
            "package_root".to_owned(),
            BuildTimeValue::Case {
                variant: "Current".into(),
                payload: Vec::new(),
            },
        ),
        (
            "seal".to_owned(),
            BuildTimeValue::Struct {
                type_name: "$OmegaBuildSeal".to_owned(),
                fields: Vec::new(),
            },
        ),
        (
            "x86_deployment_features".to_owned(),
            BuildTimeValue::Case {
                variant: "Baseline".to_owned(),
                payload: Vec::new(),
            },
        ),
        (
            "subsystem".to_owned(),
            BuildTimeValue::Case {
                variant: "Console".to_owned(),
                payload: Vec::new(),
            },
        ),
    ]);
    if admission.identifier {
        build_fields.push(("identifier".to_owned(), BuildTimeValue::Text(Vec::new())));
    }
    if admission.cpu_features {
        build_fields.push((
            "cpu_features".to_owned(),
            super::cpu_features::initial_value(),
        ));
    }
    build_fields.push((
        "optimizations".to_owned(),
        super::optimization::initial_value(),
    ));
    if admission.log {
        build_fields.push((
            "log".to_owned(),
            BuildTimeValue::Struct {
                type_name: "$OmegaBuildLogFacet".to_owned(),
                fields: Vec::new(),
            },
        ));
    }
    if admission.declarations {
        build_fields.push((
            "declarations".to_owned(),
            BuildTimeValue::Struct {
                type_name: "$OmegaBuildDeclarationsFacet".to_owned(),
                fields: Vec::new(),
            },
        ));
    }
    if admission.elf_interpreter {
        build_fields.push((
            "elf_interpreter".to_owned(),
            BuildTimeValue::Struct {
                type_name: "ElfInterpreterSelection".to_owned(),
                fields: target::ELF_INTERPRETER_TARGET_PROFILES
                    .iter()
                    .map(|target| {
                        (
                            target.target_name().to_owned(),
                            BuildTimeValue::Text(Vec::new()),
                        )
                    })
                    .collect(),
            },
        ));
    }
    // Testing starts enabled: a zero-initialized `tests` facet never silently
    // disables registered groups (wiki/spec/build/testing.md).
    if admission.tests {
        build_fields.push((
            "tests".to_owned(),
            BuildTimeValue::Struct {
                type_name: "BuildTests".to_owned(),
                fields: vec![("disabled".to_owned(), BuildTimeValue::Bool(false))],
            },
        ));
    }
    if admission.proof {
        build_fields.push((
            "proof".to_owned(),
            BuildTimeValue::Struct {
                type_name: "ProofWorkPolicy".to_owned(),
                fields: vec![(
                    "index_expansion_terms".to_owned(),
                    BuildTimeValue::Int(
                        crate::normalized_build_settings::DEFAULT_PROOF_INDEX_EXPANSION_TERMS
                            as i64,
                    ),
                )],
            },
        ));
    }
    BuildTimeValue::Struct {
        type_name: crate::build_declarations::BUILD_TYPE_NAME.to_owned(),
        fields: build_fields,
    }
}
