use super::files::*;
use std::{fs, path::Path};
pub(super) fn line_has_retired_string_representation_spelling(line: &str) -> bool {
    if !line.contains("\"string\"") {
        return false;
    }
    let compact: String = line.chars().filter(|c| !c.is_whitespace()).collect();
    if compact.contains("name==\"string\"")
        || compact.contains("name!=\"string\"")
        || compact.contains("\"string\"==name")
        || compact.contains("\"string\"!=name")
    {
        return true;
    }
    if (compact.contains(")==\"string\"")
        || compact.contains(")!=\"string\"")
        || compact.contains("\"string\"==")
        || compact.contains("\"string\"!="))
        && compact.contains(".as_str(")
    {
        return true;
    }
    if compact.contains("matches!(")
        && compact.contains(".as_str(")
        && compact.contains("\"string\"")
    {
        return true;
    }
    false
}

/// The entry points of the target-operation plan validator.
pub(super) const PLAN_VALIDATOR_ENTRIES: &[&str] = &[
    "verify_execution_plan(",
    "verify_target_operation_plan_with_closed_module(",
];
/// The crate that defines the validator, and the one production caller: the
/// explicit stage-validator request (`omega --validator ...`).
const PLAN_VALIDATOR_CALLERS: &[&str] = &[
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/preparation/",
    "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
];

/// The target-operation accessor for its working program.
pub(super) const WORKING_PROGRAM_ACCESSORS: &[&str] = &["working_program_for_validation"];
const TARGET_REPLAY_RECORD: &str = "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_replay.rs";
/// Binding belongs to the driver after preparation, not to setters on the
/// prepared stage output. Neither the old definitions nor callers may return.
pub(super) const RETIRED_INSTALLATION_SETTERS: &[&str] = &[
    "with_installed_entry_execution",
    "with_installed_stack_requirements",
];
/// Stage 04 and the published-object validator.
const WORKING_PROGRAM_READERS: &[&str] = &[
    "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_lowering/",
    "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
];

/// Both replay gateways were deleted. Naming either, including declaring its
/// module again, is refused, so object production cannot regain access to the
/// target-operation working program under another name.
const IMAGE_REPLAY_GATEWAYS: &[&str] = &["retained_working_program", "retained_source_validation"];
const IMAGE_REPLAY_READERS: &[&str] = &[
    "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/image-emission/src/function_fragments/validation/validation.rs",
];

pub(super) fn is_test_source(relative: &str) -> bool {
    relative.contains("/tests/")
        || Path::new(relative)
            .file_name()
            .is_some_and(|name| name == "tests.rs")
}

pub(super) fn line_calls_any(line: &str, entries: &[&str]) -> bool {
    let code = line.trim_start();
    !code.starts_with("//") && entries.iter().any(|entry| code.contains(entry))
}

/// Report each line in the active Rust implementation that calls one of `entries`
/// outside the files or directories in `allowed` and outside tests.
#[cfg(test)]
pub(super) fn call_violations(
    root: &Path,
    entries: &[&str],
    allowed: &[&str],
    declarations: &[(&str, &str)],
    reason: &str,
) -> Vec<String> {
    call_violations_in(root, "source-rust", entries, allowed, declarations, reason)
}

#[cfg(test)]
pub(super) fn call_violations_in(
    root: &Path,
    scope: &str,
    entries: &[&str],
    allowed: &[&str],
    declarations: &[(&str, &str)],
    reason: &str,
) -> Vec<String> {
    let mut violations = Vec::new();
    let mut files = Vec::new();
    let directory = root.join(scope);
    if !directory.is_dir() {
        return vec![format!("{scope}: implementation directory is missing")];
    }
    collect_rs_files(&directory, &mut files, &mut violations);
    for path in files {
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        if allowed.iter().any(|owner| {
            if owner.ends_with('/') {
                rel.starts_with(owner)
            } else {
                rel == *owner
            }
        }) || is_test_source(&rel)
        {
            continue;
        }
        let Some(text) = read_audited_source(&path, &rel, &mut violations) else {
            continue;
        };
        for (index, line) in text.lines().enumerate() {
            if line_calls_any(line, entries)
                && !declarations
                    .iter()
                    .any(|(file, declaration)| rel == *file && line.trim() == *declaration)
            {
                violations.push(format!("{rel}:{}: {reason}", index + 1));
            }
        }
    }
    violations
}

/// Each ordinary stage reads its current input form, carrying the instructions,
/// contracts and settled requirements its successor needs, not earlier program
/// containers. Explicit validator requests borrow original replay owners apart
/// from the ordinary path. Each row names a file, its entry and allowed arity;
/// parameters past the first are configuration.
const SINGLE_FORM_ENTRIES: &[(&str, &str, usize)] = &[
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/select_instructions.rs",
        "select_instructions",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/encoding/encode.rs",
        "encode",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/src/validate_encoding.rs",
        "validate_optimized_layout_independent_selected_form_encoding",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/resolve_layout.rs",
        "publish",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/representations/machine-code/encoding-admission/src/layout/layout.rs",
        "validate_optimized_resolved_selected_form_layout",
        1,
    ),
    (
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image/encoding-and-layout/src/resolve_layout.rs",
        "publish_function_body",
        2,
    ),
];

/// The parameters of `pub fn <name>` in `text`, split at top-level commas,
/// or `None` when the function is not defined there.
pub(super) fn public_function_parameters(text: &str, name: &str) -> Option<Vec<String>> {
    let needle = format!("pub fn {name}");
    let rest = text.match_indices(&needle).find_map(|(index, _)| {
        let rest = &text[index + needle.len()..];
        rest.starts_with(['<', '(']).then_some(rest)
    })?;
    // Skip a generic parameter list, which may itself contain parentheses.
    let mut depth = 0usize;
    let mut open = None;
    for (index, character) in rest.char_indices() {
        match character {
            '<' => depth += 1,
            '>' => depth = depth.saturating_sub(1),
            '(' if depth == 0 => {
                open = Some(index);
                break;
            }
            _ => {}
        }
    }
    let body = &rest[open? + 1..];
    let mut parameters = Vec::new();
    let mut current = String::new();
    let mut nesting = 0usize;
    for character in body.chars() {
        match character {
            '(' | '<' | '[' | '{' => nesting += 1,
            ')' if nesting == 0 => break,
            ')' | '>' | ']' | '}' => nesting = nesting.saturating_sub(1),
            ',' if nesting == 0 => {
                parameters.push(std::mem::take(&mut current));
                continue;
            }
            _ => {}
        }
        current.push(character);
    }
    parameters.push(current);
    Some(
        parameters
            .into_iter()
            .map(|parameter| parameter.trim().to_owned())
            .filter(|parameter| !parameter.is_empty())
            .collect(),
    )
}

pub fn single_form_entry_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    for &(file, name, allowed) in SINGLE_FORM_ENTRIES {
        let Ok(text) = fs::read_to_string(root.join(file)) else {
            violations.push(format!("{file}: missing; it should define `{name}`"));
            continue;
        };
        match public_function_parameters(&text, name) {
            None => violations.push(format!("{file}: `pub fn {name}` is not defined here")),
            Some(parameters) if parameters.len() != allowed => violations.push(format!(
                "{file}: `{name}` takes {} parameters, not {allowed}; carry what it needs in its input form",
                parameters.len()
            )),
            Some(_) => {}
        }
    }
    violations
}

/// Stage 04 publishes the prepared execution plan; its working program is
/// scratch that only stage 04 and validators of its output may read. A later
/// stage that read it would depend on a form the plan was meant to replace.
#[cfg(test)]
pub fn working_program_read_violations(root: &Path) -> Vec<String> {
    call_violations(
        root,
        WORKING_PROGRAM_ACCESSORS,
        WORKING_PROGRAM_READERS,
        &[(
            TARGET_REPLAY_RECORD,
            "pub fn working_program_for_validation(&self) -> &TargetOperationPlan {",
        )],
        "the target-operation working program is read outside stage 04, its validators and tests; read the prepared execution plan",
    )
}

/// Package review reads issued source demand, and an audited image reads its
/// own frozen target. Only the original publishing operations can issue them.
#[cfg(test)]
pub(super) fn retained_publication_violations(root: &Path) -> Vec<String> {
    let mut errors = call_violations_in(
        root,
        "source-rust",
        &["publish_package_review_numeric_requirements"],
        &[
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/package_review.rs",
        ],
        &[(
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/source/package_review.rs",
            "pub(crate) fn publish_package_review_numeric_requirements(",
        )],
        "package numeric review demand can only be issued when publishing the accepted provider request",
    );
    errors.extend(call_violations(
        root,
        &["issue_target_provider_demand"],
        &[
            "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers/publication.rs",
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/demand.rs",
        ],
        &[],
        "only the accepted source judgment can issue target provider demand for its published artifact",
    ));
    errors.extend(call_violations(root, &["retain_selected_body_facts"], &["source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/select_instructions.rs"], &[("source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs", "pub fn retain_selected_body_facts(")], "only instruction selection may issue the joined body facts"));
    errors.extend(call_violations(root, &["into_framed_body_facts"], &["source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/imports.rs"], &[("source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs", "pub fn into_framed_body_facts(")], "only frame publication may open the carried body facts"));
    errors.extend(call_violations(
        root,
        &["retain_target_operations"],
        &["source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_lowering/target_lowering.rs"],
        &[(TARGET_REPLAY_RECORD, "pub(crate) fn retain_target_operations(")],
        "only native program planning can issue the archived target with its emitted facts",
    ));
    errors.extend(call_violations(
        root,
        &["issue_target_audit"],
        &[TARGET_REPLAY_RECORD],
        &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary/src/publication/admission.rs",
            "pub fn issue_target_audit(&mut self) -> Result<(), &'static str> {",
        )],
        "only the target replay issuer can mint a target audit token",
    ));
    errors.extend(call_violations(
        root,
        &[
            "target_for_correspondence",
            ".retained_target_operations",
            "::retained_target_operations",
        ],
        &[
            "source-rust/subsystems/compiler/psi-to-code/tests/physical_publication/mod.rs",
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        &[
            (TARGET_REPLAY_RECORD, "pub fn target_for_correspondence(&self) -> &TargetOperationsForReplay {"),
        ],
        "only explicit object correspondence audits may inspect the original target forms",
    ));
    errors
}

/// Production must not reach stage 04 through a replay helper or its import.
#[cfg(test)]
pub fn image_replay_read_violations(root: &Path) -> Vec<String> {
    call_violations(
        root,
        IMAGE_REPLAY_GATEWAYS,
        IMAGE_REPLAY_READERS,
        &[],
        "image production names a retained-program replay gateway; read the prepared execution plan",
    )
}

/// Backend publication reads current callable facts and the carried preparation
/// root, not the target operation plan or the earlier optimization output.
#[cfg(test)]
pub fn backend_execution_plan_read_violations(root: &Path) -> Vec<String> {
    call_violations_in(
        root,
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
        &["execution_plan"],
        &[
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        &[],
        "backend production reads an earlier execution plan; read current execution contracts",
    )
}

#[cfg(test)]
pub fn representation_spelling_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    for owner in [
        "source-rust/subsystems/compiler",
        "source-rust/subsystems/interpreter",
    ] {
        let mut files = Vec::new();
        collect_rs_files(&root.join(owner), &mut files, &mut violations);
        for path in files {
            let rel = path
                .strip_prefix(root)
                .unwrap_or(&path)
                .to_string_lossy()
                .replace('\\', "/");
            let Some(text) = read_audited_source(&path, &rel, &mut violations) else {
                continue;
            };
            for (index, line) in text.lines().enumerate() {
                if line_has_retired_string_representation_spelling(line) {
                    violations.push(format!(
                        "{rel}:{}: runtime representation depends on retired text spelling",
                        index + 1
                    ));
                }
            }
        }
    }
    violations
}

struct SourceCallRule {
    scope: &'static str,              // Directory prefix under the repo root to scan.
    entries: &'static [&'static str], // Literal substrings matched on non-`//` lines.
    allowed: &'static [&'static str], // Trailing `/` matches a directory prefix; otherwise exact file path.
    declarations: &'static [(&'static str, &'static str)], // `(file, trimmed_line)` pairs exempt so definitions are not flagged as calls.
    reason: &'static str,
}

// @Volatile: keep in sync with the `#[cfg(test)]` `call_violations` wrappers above
// (`working_program_read_violations`, `retained_publication_violations`,
// `image_replay_read_violations`, `backend_execution_plan_read_violations`), which
// test these rules individually while `source_rust_audit_violations` runs them in one pass.
const SOURCE_RUST_CALL_RULES: &[SourceCallRule] = &[
    SourceCallRule {
        scope: "source-rust",
        entries: &["bind_target_reach"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/execution-scope/src/execution_scope.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/target-bound-program/native_execution_scope.rs",
            "pub fn bind_target_reach(",
        )],
        reason: "stage 01 issues reachability before a native body can be lowered",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: PLAN_VALIDATOR_ENTRIES,
        allowed: PLAN_VALIDATOR_CALLERS,
        declarations: &[],
        reason: "stage 02's plan validator is called outside the explicit validator request and tests",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: WORKING_PROGRAM_ACCESSORS,
        allowed: WORKING_PROGRAM_READERS,
        declarations: &[(
            TARGET_REPLAY_RECORD,
            "pub fn working_program_for_validation(&self) -> &TargetOperationPlan {",
        )],
        reason: "the target-operation working program is read outside stage 04, its validators and tests; read the prepared execution plan",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["publish_package_review_numeric_requirements"],
        allowed: &[
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/package_review.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/source/package_review.rs",
            "pub(crate) fn publish_package_review_numeric_requirements(",
        )],
        reason: "package numeric review demand can only be issued when publishing the accepted provider request",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["issue_target_provider_demand"],
        allowed: &[
            "source-rust/subsystems/compiler/source-to-psi/representations/published-target-providers/publication.rs",
            "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/07_checked-program-to-psi/src/provider_supply/demand.rs",
        ],
        declarations: &[],
        reason: "only the accepted source judgment can issue target provider demand for its published artifact",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["retain_selected_body_facts"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/instruction-selection/src/select_instructions.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs",
            "pub fn retain_selected_body_facts(",
        )],
        reason: "only instruction selection may issue the joined body facts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["into_framed_body_facts"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/02_allocate/03_selected-instructions-to-bound-framed-machine/entry-planning/src/imports.rs",
        ],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/post-allocation-machine/body-facts/src/lib.rs",
            "pub fn into_framed_body_facts(",
        )],
        reason: "only frame publication may open the carried body facts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["retain_target_operations"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/pipeline/01_select/01_abstract-operations-to-selected-instructions/target-lowering/src/target_lowering/target_lowering.rs",
        ],
        declarations: &[(
            TARGET_REPLAY_RECORD,
            "pub(crate) fn retain_target_operations(",
        )],
        reason: "only native program planning can issue the archived target with its emitted facts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &["issue_target_audit"],
        allowed: &[TARGET_REPLAY_RECORD],
        declarations: &[(
            "source-rust/subsystems/compiler/psi-to-code/representations/target-operations/target-vocabulary/src/publication/admission.rs",
            "pub fn issue_target_audit(&mut self) -> Result<(), &'static str> {",
        )],
        reason: "only the target replay issuer can mint a target audit token",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: &[
            "target_for_correspondence",
            ".retained_target_operations",
            "::retained_target_operations",
        ],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/tests/physical_publication/mod.rs",
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        declarations: &[(
            TARGET_REPLAY_RECORD,
            "pub fn target_for_correspondence(&self) -> &TargetOperationsForReplay {",
        )],
        reason: "only explicit object correspondence audits may inspect the original target forms",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: IMAGE_REPLAY_GATEWAYS,
        allowed: IMAGE_REPLAY_READERS,
        declarations: &[],
        reason: "image production names a retained-program replay gateway; read the prepared execution plan",
    },
    SourceCallRule {
        scope: "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
        entries: &["execution_plan"],
        allowed: &[
            "source-rust/subsystems/compiler/psi-to-code/verification/published-objects/src/verify_published_objects.rs",
        ],
        declarations: &[],
        reason: "backend production reads an earlier execution plan; read current execution contracts",
    },
    SourceCallRule {
        scope: "source-rust",
        entries: RETIRED_INSTALLATION_SETTERS,
        allowed: &[],
        declarations: &[],
        reason: "installation records mutate a prepared stage output; bind one checked receipt in the driver and pass it beside the plan",
    },
];

/// Evaluate `representation_spelling_violations` and every `SOURCE_RUST_CALL_RULES`
/// check in one parallel pass so each `.rs` file under `source-rust/` is read once.
pub(super) fn source_rust_audit_violations(root: &Path) -> Vec<String> {
    let mut violations = Vec::new();
    let rust_root = root.join("source-rust");
    if !rust_root.is_dir() {
        return vec!["source-rust: implementation directory is missing".to_owned()];
    }
    for scope in [
        "source-rust/subsystems/compiler",
        "source-rust/subsystems/interpreter",
        "source-rust/subsystems/compiler/psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image",
    ] {
        if !root.join(scope).is_dir() {
            violations.push(format!("{scope}: implementation directory is missing"));
        }
    }

    let mut files = Vec::new();
    collect_rs_files(&rust_root, &mut files, &mut violations);

    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, 8);
    let chunk_size = files.len().div_ceil(workers).max(1);

    let thread_results = std::thread::scope(|s| {
        let mut handles = Vec::new();
        for chunk in files.chunks(chunk_size) {
            handles.push(s.spawn(move || {
                let mut local = Vec::new();
                for path in chunk {
                    let rel = path
                        .strip_prefix(root)
                        .unwrap_or(path)
                        .to_string_lossy()
                        .replace('\\', "/");
                    let check_spelling = rel.starts_with("source-rust/subsystems/compiler/")
                        || rel.starts_with("source-rust/subsystems/interpreter/");
                    let is_test = is_test_source(&rel);
                    let any_call_rule = !is_test
                        && SOURCE_RUST_CALL_RULES.iter().any(|rule| {
                            (rel == rule.scope || rel.starts_with(&format!("{}/", rule.scope)))
                                && !rule.allowed.iter().any(|owner| {
                                    if owner.ends_with('/') {
                                        rel.starts_with(owner)
                                    } else {
                                        rel == *owner
                                    }
                                })
                        });
                    if !check_spelling && !any_call_rule {
                        continue;
                    }
                    let Some(text) = read_audited_source(path, &rel, &mut local) else {
                        continue;
                    };
                    if check_spelling && text.contains("\"string\"") {
                        for (index, line) in text.lines().enumerate() {
                            if line_has_retired_string_representation_spelling(line) {
                                local.push(format!(
                                    "{rel}:{}: runtime representation depends on retired text spelling",
                                    index + 1
                                ));
                            }
                        }
                    }
                    if !is_test {
                        for rule in SOURCE_RUST_CALL_RULES {
                            if !(rel == rule.scope
                                || rel.starts_with(&format!("{}/", rule.scope)))
                            {
                                continue;
                            }
                            if rule.allowed.iter().any(|owner| {
                                if owner.ends_with('/') {
                                    rel.starts_with(owner)
                                } else {
                                    rel == *owner
                                }
                            }) {
                                continue;
                            }
                            if !rule.entries.iter().any(|entry| text.contains(entry)) {
                                continue;
                            }
                            for (index, line) in text.lines().enumerate() {
                                if line_calls_any(line, rule.entries)
                                    && !rule.declarations.iter().any(|(file, declaration)| {
                                        rel == *file && line.trim() == *declaration
                                    })
                                {
                                    local.push(format!("{rel}:{}: {}", index + 1, rule.reason));
                                }
                            }
                        }
                    }
                }
                local
            }));
        }
        handles
            .into_iter()
            .flat_map(|h| h.join().expect("boundary worker thread panicked"))
            .collect::<Vec<_>>()
    });
    violations.extend(thread_results);
    violations.sort();
    violations
}
