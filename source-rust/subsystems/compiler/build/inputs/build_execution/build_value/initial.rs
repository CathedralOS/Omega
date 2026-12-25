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
            "product".into(),
            BuildTimeValue::Case {
                variant: "Unselected".into(),
                payload: Vec::new(),
            },
        ),
        (
            "package_root".into(),
            BuildTimeValue::Case {
                variant: "Current".into(),
                payload: Vec::new(),
            },
        ),
        (
            "seal".into(),
            BuildTimeValue::Struct {
                type_name: "$OmegaBuildSeal".into(),
                fields: Vec::new(),
            },
        ),
        (
            "x86_deployment_features".into(),
            BuildTimeValue::Case {
                variant: "Baseline".into(),
                payload: Vec::new(),
            },
        ),
        (
            "subsystem".into(),
            BuildTimeValue::Case {
                variant: "Console".into(),
                payload: Vec::new(),
            },
        ),
    ]);
    if admission.identifier {
        build_fields.push(("identifier".into(), BuildTimeValue::Text(Vec::new())));
    }
    if admission.cpu_features {
        build_fields.push(("cpu_features".into(), super::cpu_features::initial_value()));
    }
    build_fields.push(("optimizations".into(), super::optimization::initial_value()));
    if admission.log {
        build_fields.push((
            "log".into(),
            BuildTimeValue::Struct {
                type_name: "$OmegaBuildLogFacet".into(),
                fields: Vec::new(),
            },
        ));
    }
    if admission.declarations {
        build_fields.push((
            "declarations".into(),
            BuildTimeValue::Struct {
                type_name: "$OmegaBuildDeclarationsFacet".into(),
                fields: Vec::new(),
            },
        ));
    }
    if admission.elf_interpreter {
        build_fields.push((
            "elf_interpreter".into(),
            BuildTimeValue::Struct {
                type_name: "ElfInterpreterSelection".into(),
                fields: target::ELF_INTERPRETER_TARGET_PROFILES
                    .iter()
                    .map(|target| {
                        (
                            target.target_name().into(),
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
            "tests".into(),
            BuildTimeValue::Struct {
                type_name: "BuildTests".into(),
                fields: vec![("disabled".into(), BuildTimeValue::Bool(false))],
            },
        ));
    }
    if admission.proof {
        build_fields.push((
            "proof".into(),
            BuildTimeValue::Struct {
                type_name: "ProofWorkPolicy".into(),
                fields: vec![(
                    "index_expansion_terms".into(),
                    BuildTimeValue::Int(
                        crate::normalized_build_settings::DEFAULT_PROOF_INDEX_EXPANSION_TERMS
                            as i64,
                    ),
                )],
            },
        ));
    }
    BuildTimeValue::Struct {
        type_name: crate::build_declarations::BUILD_TYPE_NAME.into(),
        fields: build_fields,
    }
}
