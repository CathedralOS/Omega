//! Composition grants belong to the exact assembling package. A registered
//! child never inherits the grant of a parent directory.
use super::under;

const PSI: &str = "source/subsystems/compiler/psi";
const SEMANTICS: &str = "source/subsystems/compiler/psi/semantics";
const WIRE: &str = "source/subsystems/compiler/psi/artifact/wire";
const CODEC: &str = "source/subsystems/compiler/psi/artifact/codec";
const INTERPRETER: &str = "source/subsystems/interpreter";

enum Grant {
    OwnTree(&'static [&'static str]),
    Children(&'static str),
    Packages(&'static [&'static str]),
}

use Grant::*;
const RULES: &[(&[&str], Grant)] = &[
    (
        &[
            PSI,
            SEMANTICS,
            "source/subsystems/compiler/psi/semantics/proofs",
            "source/subsystems/package-manager",
            "source/subsystems/source",
        ],
        OwnTree(&[]),
    ),
    (&[WIRE, CODEC], Children(WIRE)),
    (&["source/subsystems/compiler/psi/verify"], Children(PSI)),
    // Verifiers can compose leaf packages without the semantics umbrella.
    (
        &[
            "source/subsystems/compiler/psi/semantics/verifiers/callables_packages_and_content_verifier",
            "source/subsystems/compiler/psi/semantics/verifiers/dataflow_and_cells_verifier",
            "source/subsystems/compiler/psi/semantics/verifiers/ownership_and_sync_verifier",
        ],
        Children(SEMANTICS),
    ),
    // Execution reads saved Psi and specific structural codecs.
    (
        &[INTERPRETER],
        OwnTree(&[
            CODEC,
            WIRE,
            "source/subsystems/compiler/psi/artifact/declaration-encoding",
            "source/subsystems/compiler/psi/artifact/wire/codecs/structural/field_wire",
            "source/subsystems/compiler/psi/artifact/wire/codecs/structural/type_wire",
        ]),
    ),
    (
        &["source/subsystems/interpreter/facade"],
        Children(INTERPRETER),
    ),
    // Resident fields stage their byte footprint through the interpreter's layout codec.
    (
        &["source/subsystems/interpreter/memory/memory-providers"],
        Packages(&["source/subsystems/interpreter/memory/memory-materialization"]),
    ),
    (
        &[
            "source/subsystems/compiler/psi-to-code",
            "source/subsystems/compiler/psi-to-code/driver/alpha_native_pipeline",
            "source/subsystems/compiler/psi-to-code/driver/canonical_native_pipeline",
            "source/subsystems/compiler/psi-to-code/driver/psiart_to_admitted_input",
            "source/subsystems/compiler/psi-to-code/driver/saved_psi_to_native",
        ],
        Packages(&[CODEC, WIRE]),
    ),
];

// Only unlisted owners may fall back to direct Build registrations.
pub(super) fn permits(owner: &str, dependency: &str) -> Option<bool> {
    let (_, grant) = RULES.iter().find(|(owners, _)| owners.contains(&owner))?;
    Some(match grant {
        OwnTree(extra) => under(dependency, &[owner]) || extra.contains(&dependency),
        Children(root) => dependency != *root && under(dependency, &[root]),
        Packages(paths) => paths.contains(&dependency),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn resident_fields_compose_only_the_interpreter_materialization_package() {
        let providers = "source/subsystems/interpreter/memory/memory-providers";
        let codec = "source/subsystems/interpreter/memory/memory-materialization";
        assert_eq!(permits(providers, codec), Some(true));
        assert_eq!(permits(providers, &format!("{codec}/child")), Some(false));
        assert_eq!(
            permits(providers, "source/subsystems/compiler/psi-to-code"),
            Some(false)
        );
        assert_eq!(permits(&format!("{providers}/child"), codec), None);
    }

    #[test]
    fn explicit_grants_distinguish_trees_descendants_and_exact_packages() {
        let native = "source/subsystems/compiler/psi-to-code";
        let child = format!("{WIRE}/child");
        assert_eq!(permits(PSI, PSI), Some(true));
        assert_eq!(permits(CODEC, WIRE), Some(false));
        assert_eq!(permits(CODEC, &child), Some(true));
        assert_eq!(permits(CODEC, &format!("{WIRE}less")), Some(false));
        assert_eq!(permits(native, WIRE), Some(true));
        assert_eq!(permits(native, &child), Some(false));
        assert_eq!(permits(INTERPRETER, CODEC), Some(true));
        assert_eq!(permits(INTERPRETER, &child), Some(false));
        assert_eq!(permits(&child, WIRE), None);
    }
}
