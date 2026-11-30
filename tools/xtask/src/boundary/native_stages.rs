//! Production readers of the numbered native pipeline. Each exception is one
//! Cargo package consuming one named API. Nested packages have their own identity.
use super::linear_pipeline::NATIVE_STAGES;
use super::{Allowance, Rule, under};

macro_rules! native {
    ($path:literal) => {
        concat!("source-rust/subsystems/compiler/psi-to-native", $path)
    };
}

pub(super) const DRIVER: &str = native!("");
const ANALYSES: &str =
    native!("/pipeline/06_selected-instructions-to-selected-instructions/analyses");
#[cfg(test)]
const IMAGE: &str = native!("/pipeline/15_objects-to-image/image");
#[cfg(test)]
const IMAGE_ELF: &str = native!("/pipeline/15_objects-to-image/image-elf");
#[cfg(test)]
const IMAGE_MACHO: &str = native!("/pipeline/15_objects-to-image/image-macho");
#[cfg(test)]
const IMAGE_PE: &str = native!("/pipeline/15_objects-to-image/image-pe");
pub(super) const IMAGE_EMISSION: &str = native!("/pipeline/15_objects-to-image/image-emission");
pub(super) const NATIVE_ARTIFACT: &str = native!("/pipeline/15_objects-to-image/native-artifact");
pub(super) const OBJECT_REPLAY: &str = native!("/verification/published-objects");
pub(super) const PRODUCT_PUBLICATION: &str = "source-rust/subsystems/compiler/build/publication";
const ADMITTED_NATIVE_INPUTS: &str = native!("/representations/admitted-native-inputs");
const ADMITTED_NATIVE_INPUTS_ISSUER: &str =
    native!("/representations/admitted-native-inputs/issuer");
const TARGET_BOUND_PROGRAM: &str = native!("/representations/target-bound-program");
const TARGET_BOUND_PROGRAM_ISSUER: &str = native!("/representations/target-bound-program/issuer");
const BODY_PLAN: &str = native!("/representations/target-operations/body-plan");
const PLAN_ISSUER: &str = native!("/representations/target-operations/body-plan/issuer");
const SELECTION_BODY: &str = native!("/representations/selected-instructions/selection");
const SELECTION_BODY_ISSUER: &str =
    native!("/representations/selected-instructions/selection/issuer");
const SELECTED_BODY: &str = native!("/representations/selected-instructions/published");
const SELECTED_FACTS: &str = native!("/representations/selected-instructions/published/facts");
const SELECTED_BODY_ISSUER: &str =
    native!("/representations/selected-instructions/published/issuer");
const ALLOCATED_BODY: &str = native!("/representations/register-homes/published");
const ALLOCATION_ISSUER: &str = native!("/representations/register-homes/published/issuer");
const MACHINE_BODY: &str = native!("/representations/post-allocation-machine/published");
const MACHINE_BODY_ISSUER: &str =
    native!("/representations/post-allocation-machine/published/issuer");
const ENCODED_BODY: &str = native!("/representations/machine-code/encoded");
const ENCODED_BODY_ISSUER: &str = native!("/representations/machine-code/encoded/issuer");
const RESOLVED_LAYOUT: &str = native!("/representations/machine-code/resolved");
const RESOLVED_LAYOUT_ISSUER: &str = native!("/representations/machine-code/resolved/issuer");
const PLACED_BODY: &str = native!("/representations/machine-code/placed");
const PLACED_BODY_ISSUER: &str = native!("/representations/machine-code/placed/issuer");
const PUBLISHED_OBJECT: &str = native!("/representations/object-file/published");
const PUBLISHED_OBJECT_ISSUER: &str = native!("/representations/object-file/published/issuer");
/// Program forms instruction selection consumes. Later stages read the facts
/// they need from the target vocabulary and the physical program instead.
const EARLIER_FORMS: [&str; 5] = [
    native!("/representations/abstract-operations"),
    native!("/representations/abstract-operations/optimization-unit-semantics"),
    native!("/representations/target-operations"),
    native!("/representations/target-operations/legalized-operations"),
    BODY_PLAN,
];

pub(super) fn scoped_readers() -> Vec<Allowance> {
    let stages = &NATIVE_STAGES;
    let mut readers = vec![
        (
            "source-rust/subsystems/interpreter/host/native-sponsor",
            IMAGE_EMISSION,
        ),
        (PRODUCT_PUBLICATION, NATIVE_ARTIFACT),
        (super::RETAINED_IMAGE_RUNTIME, NATIVE_ARTIFACT),
    ];
    // Published-object replay reconstructs precisely these witnesses.
    for dependency in [
        stages[3],
        stages[5],
        ANALYSES,
        stages[6],
        stages[7],
        stages[8],
        stages[11],
        stages[12],
        IMAGE_EMISSION,
    ] {
        readers.push((OBJECT_REPLAY, dependency));
    }
    readers
        .into_iter()
        .map(|(owner, dependency)| Allowance { owner, dependency })
        .collect()
}

pub(super) fn rules() -> Vec<Rule> {
    let stages = &NATIVE_STAGES;
    let readers = scoped_readers();
    let mut rules = Vec::new();
    for (index, &stage) in stages.iter().enumerate() {
        let allowed = readers
            .iter()
            .copied()
            .filter(|edge| under(edge.dependency, &[stage]))
            .collect();
        rules.push(Rule {
            owners: vec![""],
            forbidden: vec![stage],
            forbidden_packages: vec![],
            reason: "native stages are consumed by the native driver, their successor, or an explicitly scoped reader",
            except_package: Some(DRIVER),
            except_owners: stages[index..(index + 2).min(stages.len())].to_vec(),
            allowed,
        });
    }
    rules.push(Rule {
        owners: vec![stages[1]],
        forbidden: vec![stages[0]],
        forbidden_packages: vec![],
        reason: "target binding consumes the issued admitted-native-inputs representation, not stage 00 input admission",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![ADMITTED_NATIVE_INPUTS_ISSUER],
        reason: "only stage 00 input admission may issue an admitted provider demand",
        except_package: Some(ADMITTED_NATIVE_INPUTS),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[0],
            dependency: ADMITTED_NATIVE_INPUTS_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[2]],
        forbidden: vec![stages[1]],
        forbidden_packages: vec![],
        reason: "abstract lowering consumes the issued target-bound-program representation, not target binding",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![TARGET_BOUND_PROGRAM_ISSUER],
        reason: "only target binding may issue prepared native executions and bound callables",
        except_package: Some(TARGET_BOUND_PROGRAM),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[1],
            dependency: TARGET_BOUND_PROGRAM_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[3]],
        forbidden: vec![stages[2]],
        forbidden_packages: vec![],
        reason: "target lowering consumes the verified-optimization-input representation, not abstract lowering",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![stages[4]],
        forbidden: vec![stages[3]],
        forbidden_packages: vec![],
        reason: "instruction selection consumes the issued body plan directly",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![PLAN_ISSUER],
        reason: "only target lowering may issue a native body plan",
        except_package: Some(BODY_PLAN),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[3],
            dependency: PLAN_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[5]],
        forbidden: vec![stages[4]],
        forbidden_packages: vec![],
        reason: "selected optimization consumes the issued selected-instruction representation, not instruction selection",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![SELECTION_BODY_ISSUER],
        reason: "only instruction selection may issue a selected instruction body",
        except_package: Some(SELECTION_BODY),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[4],
            dependency: SELECTION_BODY_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[7]],
        forbidden: vec![stages[6]],
        forbidden_packages: vec![],
        reason: "machine lowering consumes the issued allocation representation",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![ALLOCATION_ISSUER],
        reason: "only register allocation may issue an allocated body",
        except_package: Some(ALLOCATED_BODY),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[6],
            dependency: ALLOCATION_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[8]],
        forbidden: vec![stages[7]],
        forbidden_packages: vec![],
        reason: "frame planning consumes the issued machine representation, not machine lowering",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![MACHINE_BODY_ISSUER],
        reason: "only post-allocation machine lowering may issue a machine body",
        except_package: Some(MACHINE_BODY),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[7],
            dependency: MACHINE_BODY_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[9]],
        forbidden: vec![stages[8]],
        forbidden_packages: vec![],
        reason: "selected-form encoding consumes the issued bound-framed-machine representation, not frame or entry planning",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![stages[10]],
        forbidden: vec![stages[9]],
        forbidden_packages: vec![],
        reason: "layout resolution consumes the issued encoded representation, not selected-form encoding",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![ENCODED_BODY_ISSUER],
        reason: "only selected-form encoding may issue encoded bodies and entries",
        except_package: Some(ENCODED_BODY),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[9],
            dependency: ENCODED_BODY_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[11]],
        forbidden: vec![stages[10]],
        forbidden_packages: vec![],
        reason: "function placement consumes the issued resolved-layout representation, not layout resolution",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![RESOLVED_LAYOUT_ISSUER],
        reason: "only layout resolution may issue resolved layouts and entries",
        except_package: Some(RESOLVED_LAYOUT),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[10],
            dependency: RESOLVED_LAYOUT_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[12]],
        forbidden: vec![stages[11]],
        forbidden_packages: vec![],
        reason: "object construction consumes the issued placed-body representation, not function placement",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![PLACED_BODY_ISSUER],
        reason: "only function placement may issue placed bodies and frame applications",
        except_package: Some(PLACED_BODY),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[11],
            dependency: PLACED_BODY_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[13]],
        forbidden: vec![stages[12]],
        forbidden_packages: vec![],
        reason: "image emission consumes the native-object and published-object representations, not stage 14 object construction",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![PUBLISHED_OBJECT_ISSUER],
        reason: "only object construction may issue published body and entry objects",
        except_package: Some(PUBLISHED_OBJECT),
        except_owners: vec![],
        allowed: vec![Allowance {
            owner: stages[12],
            dependency: PUBLISHED_OBJECT_ISSUER,
        }],
    });
    rules.push(Rule {
        owners: vec![stages[6]],
        forbidden: vec![],
        forbidden_packages: vec![stages[5]],
        reason: "allocation consumes the issued selected representation, not the rewrite driver",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules.push(Rule {
        owners: vec![""],
        forbidden: vec![],
        forbidden_packages: vec![SELECTED_BODY_ISSUER],
        reason: "only selected optimization may issue the completed allocation input",
        except_package: Some(SELECTED_BODY),
        except_owners: vec![],
        allowed: vec![
            Allowance {
                owner: stages[5],
                dependency: SELECTED_BODY_ISSUER,
            },
            Allowance {
                owner: SELECTED_FACTS,
                dependency: SELECTED_BODY_ISSUER,
            },
        ],
    });
    rules.push(Rule {
        owners: vec![ANALYSES],
        forbidden: vec![],
        forbidden_packages: vec![SELECTED_BODY, SELECTION_BODY],
        reason: "shared selected analyses consume facts without body publication metadata",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    // Stage 02's abstract program and stage 04's target operations stop at
    // instruction selection. The requested object audit that rejoins them to an
    // emitted object lives in the published-object verifier, outside the pipeline,
    // so no later stage package, image emission included, may depend on them.
    rules.push(Rule {
        owners: stages[5..].to_vec(),
        forbidden: vec![],
        forbidden_packages: EARLIER_FORMS.to_vec(),
        reason: "selected and later stages must read operands from the owning vocabulary",
        except_package: None,
        except_owners: vec![],
        allowed: vec![],
    });
    rules
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::tests::pkg;
    use crate::boundary::{Metadata, forbidden_dependency_violations};

    #[test]
    fn target_binding_reads_admitted_native_inputs_without_stage_00_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[1], ADMITTED_NATIVE_INPUTS, true),
            (NATIVE_STAGES[1], NATIVE_STAGES[0], false),
            (NATIVE_STAGES[1], ADMITTED_NATIVE_INPUTS_ISSUER, false),
            (DRIVER, ADMITTED_NATIVE_INPUTS_ISSUER, false),
            (NATIVE_STAGES[0], ADMITTED_NATIVE_INPUTS_ISSUER, true),
            (ADMITTED_NATIVE_INPUTS, ADMITTED_NATIVE_INPUTS_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn abstract_lowering_reads_target_bound_program_without_stage_01_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[2], TARGET_BOUND_PROGRAM, true),
            (NATIVE_STAGES[2], NATIVE_STAGES[1], false),
            (NATIVE_STAGES[2], TARGET_BOUND_PROGRAM_ISSUER, false),
            (DRIVER, TARGET_BOUND_PROGRAM_ISSUER, false),
            (NATIVE_STAGES[1], TARGET_BOUND_PROGRAM_ISSUER, true),
            (TARGET_BOUND_PROGRAM, TARGET_BOUND_PROGRAM_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn selection_can_read_the_plan_and_use_lowering_for_test_fixtures() {
        let lowering = NATIVE_STAGES[3];
        let selection = NATIVE_STAGES[4];
        for (owner, dependency, kind, permitted) in [
            (selection, BODY_PLAN, None, true),
            (selection, lowering, Some("dev"), true),
            (selection, lowering, None, false),
            (selection, lowering, Some("build"), false),
            (selection, PLAN_ISSUER, None, false),
            (DRIVER, PLAN_ISSUER, None, false),
            (lowering, PLAN_ISSUER, None, true),
            (BODY_PLAN, PLAN_ISSUER, None, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, kind)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency} ({kind:?}): {violations:?}"
            );
        }
    }

    #[test]
    fn selected_optimization_reads_the_selected_product_without_its_producer_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[5], SELECTION_BODY, true),
            (NATIVE_STAGES[5], NATIVE_STAGES[4], false),
            (NATIVE_STAGES[5], SELECTION_BODY_ISSUER, false),
            (DRIVER, SELECTION_BODY_ISSUER, false),
            (ANALYSES, SELECTION_BODY_ISSUER, false),
            (ANALYSES, SELECTION_BODY, false),
            (NATIVE_STAGES[4], SELECTION_BODY_ISSUER, true),
            (SELECTION_BODY, SELECTION_BODY_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn allocation_reads_the_selected_product_without_its_producer_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[6], SELECTED_BODY, true),
            (NATIVE_STAGES[6], ANALYSES, true),
            (NATIVE_STAGES[6], NATIVE_STAGES[5], false),
            (NATIVE_STAGES[6], SELECTED_BODY_ISSUER, false),
            (DRIVER, SELECTED_BODY_ISSUER, false),
            (ANALYSES, SELECTED_BODY_ISSUER, false),
            (ANALYSES, SELECTED_BODY, false),
            (ANALYSES, SELECTED_FACTS, true),
            (SELECTED_FACTS, SELECTED_BODY_ISSUER, true),
            (SELECTED_FACTS, ANALYSES, false),
            (NATIVE_STAGES[5], SELECTED_BODY_ISSUER, true),
            (SELECTED_BODY, SELECTED_BODY_ISSUER, true),
            (SELECTED_BODY, ANALYSES, false),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn machine_lowering_reads_the_product_without_its_producer_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[7], ALLOCATED_BODY, true),
            (NATIVE_STAGES[7], NATIVE_STAGES[6], false),
            (NATIVE_STAGES[7], ALLOCATION_ISSUER, false),
            (DRIVER, ALLOCATION_ISSUER, false),
            (NATIVE_STAGES[6], ALLOCATION_ISSUER, true),
            (ALLOCATED_BODY, ALLOCATION_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn frame_planning_reads_the_machine_product_without_its_producer_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[8], MACHINE_BODY, true),
            (NATIVE_STAGES[8], NATIVE_STAGES[7], false),
            (NATIVE_STAGES[8], MACHINE_BODY_ISSUER, false),
            (DRIVER, MACHINE_BODY_ISSUER, false),
            (NATIVE_STAGES[7], MACHINE_BODY_ISSUER, true),
            (MACHINE_BODY, MACHINE_BODY_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn target_lowering_reads_verified_optimization_input_without_stage_02() {
        let input = native!("/representations/abstract-operations/verified-optimization-input");
        for (dependency, kind, permitted) in [
            (input, None, true),
            (NATIVE_STAGES[2], None, false),
            (NATIVE_STAGES[2], Some("build"), false),
            (NATIVE_STAGES[2], Some("dev"), true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg(
                    "reader",
                    NATIVE_STAGES[3],
                    &[("dependency", dependency, kind)],
                )],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{} -> {dependency} ({kind:?}): {violations:?}",
                NATIVE_STAGES[3]
            );
        }
    }

    #[test]
    fn encoding_reads_bound_framed_machine_without_stage_09() {
        let bound = native!("/representations/bound-framed-machine");
        let entry_planning =
            native!("/pipeline/09_post-allocation-machine-to-framed-machine/entry-planning");
        for (dependency, kind, permitted) in [
            (bound, None, true),
            (NATIVE_STAGES[8], None, false),
            (entry_planning, None, false),
            (entry_planning, Some("build"), false),
            (entry_planning, Some("dev"), true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg(
                    "reader",
                    NATIVE_STAGES[9],
                    &[("dependency", dependency, kind)],
                )],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{} -> {dependency} ({kind:?}): {violations:?}",
                NATIVE_STAGES[9]
            );
        }
    }

    #[test]
    fn layout_resolution_reads_the_encoded_product_without_its_producer_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[10], ENCODED_BODY, true),
            (NATIVE_STAGES[10], NATIVE_STAGES[9], false),
            (NATIVE_STAGES[10], ENCODED_BODY_ISSUER, false),
            (DRIVER, ENCODED_BODY_ISSUER, false),
            (NATIVE_STAGES[9], ENCODED_BODY_ISSUER, true),
            (ENCODED_BODY, ENCODED_BODY_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn placement_and_object_construction_read_resolved_layout_without_stage_12_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[11], RESOLVED_LAYOUT, true),
            (NATIVE_STAGES[12], RESOLVED_LAYOUT, true),
            (NATIVE_STAGES[12], ENCODED_BODY, true),
            (NATIVE_STAGES[11], NATIVE_STAGES[10], false),
            (NATIVE_STAGES[12], NATIVE_STAGES[10], false),
            (NATIVE_STAGES[11], RESOLVED_LAYOUT_ISSUER, false),
            (NATIVE_STAGES[12], RESOLVED_LAYOUT_ISSUER, false),
            (DRIVER, RESOLVED_LAYOUT_ISSUER, false),
            (NATIVE_STAGES[10], RESOLVED_LAYOUT_ISSUER, true),
            (RESOLVED_LAYOUT, RESOLVED_LAYOUT_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn object_construction_reads_placed_body_without_stage_13_or_issuer() {
        for (owner, dependency, permitted) in [
            (NATIVE_STAGES[12], PLACED_BODY, true),
            (NATIVE_STAGES[12], NATIVE_STAGES[11], false),
            (NATIVE_STAGES[12], PLACED_BODY_ISSUER, false),
            (DRIVER, PLACED_BODY_ISSUER, false),
            (OBJECT_REPLAY, NATIVE_STAGES[11], true),
            (OBJECT_REPLAY, PLACED_BODY_ISSUER, false),
            (NATIVE_STAGES[11], PLACED_BODY_ISSUER, true),
            (PLACED_BODY, PLACED_BODY_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn image_stage_reads_object_representations_without_stage_14_or_issuer() {
        let native_object = native!("/representations/object-file");
        for package in [
            IMAGE,
            IMAGE_ELF,
            IMAGE_MACHO,
            IMAGE_PE,
            IMAGE_EMISSION,
            NATIVE_ARTIFACT,
        ] {
            for (dependency, permitted) in [
                (native_object, true),
                (PUBLISHED_OBJECT, true),
                (NATIVE_STAGES[12], false),
                (PUBLISHED_OBJECT_ISSUER, false),
            ] {
                let metadata = Metadata {
                    workspace_root: "/repo".into(),
                    packages: vec![pkg("stage15", package, &[("dependency", dependency, None)])],
                };
                let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
                assert_eq!(
                    violations.is_empty(),
                    permitted,
                    "{package} -> {dependency}: {violations:?}"
                );
            }
        }
        for (owner, dependency, permitted) in [
            (DRIVER, PUBLISHED_OBJECT_ISSUER, false),
            (OBJECT_REPLAY, NATIVE_STAGES[12], true),
            (OBJECT_REPLAY, PUBLISHED_OBJECT_ISSUER, false),
            (NATIVE_STAGES[12], PUBLISHED_OBJECT_ISSUER, true),
            (PUBLISHED_OBJECT, PUBLISHED_OBJECT_ISSUER, true),
        ] {
            let metadata = Metadata {
                workspace_root: "/repo".into(),
                packages: vec![pkg("reader", owner, &[("dependency", dependency, None)])],
            };
            let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
            assert_eq!(
                violations.is_empty(),
                permitted,
                "{owner} -> {dependency}: {violations:?}"
            );
        }
    }

    #[test]
    fn physical_stages_can_read_shared_operands_without_importing_the_earlier_program() {
        let target = native!("/representations/target-operations");
        let vocabulary = native!("/representations/target-operations/target-vocabulary");
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![
                pkg(
                    "frame",
                    NATIVE_STAGES[8],
                    &[("record", vocabulary, None), ("earlier", target, None)],
                ),
                pkg(
                    "artifact",
                    NATIVE_ARTIFACT,
                    &[("earlier", target, Some("build"))],
                ),
            ],
        };
        let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
        assert_eq!(violations.len(), 2, "{violations:?}");
        assert!(
            violations
                .iter()
                .any(|message| message.starts_with("frame -> target-operations:"))
        );
        assert!(
            violations
                .iter()
                .any(|message| message.starts_with("artifact -> target-operations:"))
        );
    }

    /// Image emission reads the object stage's handoff and the target vocabulary.
    /// Its unit tests may still build abstract fixtures, so only dev edges pass.
    #[test]
    fn image_emission_cannot_import_any_earlier_program_form() {
        let vocabulary = native!("/representations/target-operations/target-vocabulary");
        let mut production = vec![("record", vocabulary, None)];
        production.extend(EARLIER_FORMS.iter().map(|&form| ("earlier", form, None)));
        let fixtures: Vec<_> = EARLIER_FORMS
            .iter()
            .map(|&form| ("fixture", form, Some("dev")))
            .collect();
        let metadata = Metadata {
            workspace_root: "/repo".into(),
            packages: vec![
                pkg("image-emission", IMAGE_EMISSION, &production),
                pkg("image-tests", IMAGE_EMISSION, &fixtures),
                pkg(
                    "audit",
                    OBJECT_REPLAY,
                    &[
                        ("earlier", EARLIER_FORMS[0], None),
                        ("target", EARLIER_FORMS[2], None),
                    ],
                ),
            ],
        };
        let violations = forbidden_dependency_violations(&metadata, &rules()).unwrap();
        assert_eq!(violations.len(), EARLIER_FORMS.len(), "{violations:?}");
        assert!(
            violations
                .iter()
                .all(|message| message.starts_with("image-emission -> "))
        );
    }
}
