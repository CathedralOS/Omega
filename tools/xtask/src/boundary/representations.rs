use super::{
    dependencies::{Metadata, transitive_exact_violations, transitive_forbidden_violations},
    native_stages,
    paths::*,
};

/// Earlier executable program forms: the abstract program, the optimization
/// unit, and the unit's independent semantic checker (all under this path).
pub(super) const EARLIER_PROGRAM_FORMS: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations";

/// Stage 02's working program: `TargetOperationPlan` and its control graph.
/// The records it shares with later forms live in `target-vocabulary`, nested
/// in this directory as a separate package.
pub(super) const STAGE_02_WORKING_FORM: &str =
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations";

/// Instruction selection, the installation record it is handed, and the forms
/// from the prepared plan onward. None of them is handed stage 02's working
/// program, so none may be able to name it.
pub(super) const AFTER_PREPARATION: &[&str] = &[
    PROVIDER_COHORTS,
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission",
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission/bound-installations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/body-plan",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/selection",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/published",
    "source-rust/subsystems/compiler/psi-to-code/representations/register-homes",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts",
    "source-rust/subsystems/compiler/psi-to-code/representations/machine-code",
    "source-rust/subsystems/compiler/psi-to-code/representations/object-file/published",
    "source-rust/subsystems/compiler/psi-to-code/targets/register-environment",
    native_stages::INSTRUCTION_SELECTION,
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
    native_stages::ENCODING_AND_LAYOUT,
];

/// The crate that defines the sealed Terminal Psi module
/// (`ClosedTerminalModule`) and the canonical artifact. Native forms use the
/// Psi record encoders for their identities. Reaching `terminal-codec` would let
/// those forms name the sealed module.
pub(super) const SEALED_TERMINAL_MODULE: &str =
    "source-rust/subsystems/compiler/psi/artifact/codec";

/// Selection and later forms carry shared contracts, not the prepared plan's
/// instruction graph. Follow indirect production edges as well as direct ones.
pub(super) const AFTER_SELECTION: &[&str] = &[
    PROVIDER_COHORTS,
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/selection",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/published",
    "source-rust/subsystems/compiler/psi-to-code/representations/register-homes",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts",
    "source-rust/subsystems/compiler/psi-to-code/representations/machine-code",
    "source-rust/subsystems/compiler/psi-to-code/representations/object-file/published",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
    INSTALLATION_BINDING,
    PROGRAM_ENTRY_CONTRACTS,
    native_stages::ENCODING_AND_LAYOUT,
    native_stages::IMAGE_EMISSION,
];

/// Post-selection entry and image consumers that carry private entry memory
/// records (`psi-entry-memory`) and stay isolated from all earlier native
/// program forms and provider admission.
pub(super) const ENTRY_AND_IMAGE_CONSUMERS: &[&str] = &[
    PROGRAM_ENTRY_CONTRACTS,
    INSTALLATION_BINDING,
    native_stages::IMAGE_EMISSION,
];

pub(super) const PREPARED_EXECUTION_PLAN: &str = "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations";

/// Instruction selection, the forms from the prepared plan onward, the stages
/// that turn one into the next, the target setup and installation record they
/// share, and the leaf vocabulary they carry. Instruction selection is handed
/// only the prepared execution plan and its bound installations; none of these
/// crates may reach an earlier program form. The check follows every
/// production edge, so a new path through a helper crate is caught too.
pub(super) const SELECTION_REPRESENTATIONS: &[&str] = &[
    PROVIDER_COHORTS,
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission",
    "source-rust/subsystems/compiler/psi-to-code/verification/installation-admission/bound-installations",
    "source-rust/subsystems/compiler/psi-to-code/representations/operation-operands",
    "source-rust/subsystems/compiler/psi-to-code/representations/operation-evidence",
    "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage",
    "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage/queries",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/legalized-operations",
    "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/body-plan",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/analyses",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/selection",
    "source-rust/subsystems/compiler/psi-to-code/representations/selected-instructions/published",
    "source-rust/subsystems/compiler/psi-to-code/representations/register-homes",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine",
    "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts",
    "source-rust/subsystems/compiler/psi-to-code/representations/machine-code",
    "source-rust/subsystems/compiler/psi-to-code/representations/object-file/published",
    "source-rust/subsystems/compiler/psi-to-code/targets/register-environment",
    native_stages::INSTRUCTION_SELECTION,
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions",
    "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine",
    native_stages::ENCODING_AND_LAYOUT,
];

/// Every crate named by `SELECTION_REPRESENTATIONS` or `AFTER_PREPARATION`,
/// once each.
pub(super) fn native_forms() -> Vec<&'static str> {
    let mut forms: Vec<&'static str> = SELECTION_REPRESENTATIONS
        .iter()
        .chain(AFTER_PREPARATION)
        .copied()
        .collect();
    forms.sort_unstable();
    forms.dedup();
    forms
}

enum Forbidden {
    Exact(&'static str),
    Tree(&'static str),
}

pub(super) fn violations(metadata: &Metadata) -> Result<Vec<String>, String> {
    use Forbidden::{Exact, Tree};
    let forms = native_forms();
    let declaration_encoding = "source-rust/subsystems/compiler/psi/artifact/declaration-encoding";
    let execution_scope: &[&str] = &[
        "source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/execution-scope",
    ];
    let entry_reason = "entry reachability uses the checked program entry and selected providers";
    let rules = [
        (
            execution_scope,
            Exact(VERIFIED_OPTIMIZATION_INPUT),
            entry_reason,
        ),
        (execution_scope, Exact(PROVIDER_ADMISSION), entry_reason),
        (
            &[
                TARGET_BOUND_PROGRAM,
                "source-rust/subsystems/compiler/psi-to-code/representations/target-bound-program/proposal",
                PUBLISHED_RUNTIME_INPUT,
                native_stages::NATIVE_ARTIFACT,
                native_stages::PRODUCT_PUBLICATION,
            ],
            Exact(VERIFIED_OPTIMIZATION_INPUT),
            "target-bound representations, runtime publication, and image/product publication must not reach verified-optimization-input",
        ),
        (
            SELECTION_REPRESENTATIONS,
            Tree(EARLIER_PROGRAM_FORMS),
            "a representation instruction selection reads or writes reaches an earlier program form; name the operand, operation evidence or storage contract from its owning representation",
        ),
        (
            ENTRY_AND_IMAGE_CONSUMERS,
            Tree(EARLIER_PROGRAM_FORMS),
            "entry contracts, entry planning, and image emission reach an earlier program form; name shared records from target-vocabulary or program-entry-contracts",
        ),
        (
            AFTER_PREPARATION,
            Exact(STAGE_02_WORKING_FORM),
            "a stage or form after the prepared plan reaches stage 02's working program; name the record from target-vocabulary",
        ),
        (
            ENTRY_AND_IMAGE_CONSUMERS,
            Exact(STAGE_02_WORKING_FORM),
            "entry contracts, entry planning, and image emission reach stage 02's working program; name the record from target-vocabulary",
        ),
        (
            AFTER_PREPARATION,
            Exact(PROVIDER_ADMISSION),
            "a stage or form after the prepared plan reaches provider admission; read sealed cohorts from provider-cohorts",
        ),
        (
            ENTRY_AND_IMAGE_CONSUMERS,
            Exact(PROVIDER_ADMISSION),
            "entry contracts, entry planning, and image emission reach provider admission; read sealed cohorts from provider-cohorts",
        ),
        (
            AFTER_SELECTION,
            Exact(PREPARED_EXECUTION_PLAN),
            "a selected or later form reaches the prepared instruction graph; name shared records from target-vocabulary",
        ),
        (
            forms.as_slice(),
            Exact(SEALED_TERMINAL_MODULE),
            "a native form reaches the sealed Terminal Psi module; use the Psi encoder for the record it carries",
        ),
        (
            &[
                "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations",
                "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit",
                "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage",
            ],
            Exact(
                "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage/queries",
            ),
            "a native record depends on storage queries that belong to the stages that call them",
        ),
        (
            &[declaration_encoding],
            Exact(PSI_SEMANTICS),
            "writing Psi declaration records must not compile the storage checker",
        ),
        (
            &[
                declaration_encoding,
                "source-rust/subsystems/compiler/psi-to-code/representations/abstract-operations/optimization-unit",
                "source-rust/subsystems/compiler/psi-to-code/representations/structural-storage",
            ],
            Exact("source-rust/subsystems/compiler/psi/artifact/wire"),
            "native declaration identities must use psi-declaration-encoding to keep the full artifact reader out of these crates",
        ),
    ];
    let mut violations = Vec::new();
    for (roots, forbidden, reason) in rules {
        violations.extend(match forbidden {
            Exact(package) => transitive_exact_violations(metadata, roots, package, reason)?,
            Tree(directory) => transitive_forbidden_violations(metadata, roots, directory, reason)?,
        });
    }
    Ok(violations)
}
