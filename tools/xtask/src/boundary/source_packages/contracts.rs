/*
Support submodule of `boundary::source_packages` that enumerates explicit
file- and module-scoped cross-subsystem import contracts for Omega packages;
a registration grants only the listed modules, never siblings or callers.
*/

const LOWERING_BODY: &str =
    "source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/body";
const INHABITATION: &str = "psi/semantics/proofs/claims/inhabitation";
const COMPILER: &str = "source/subsystems/compiler/";
const EXECUTION_INPUTS: &str = "build/inputs/build_execution/build-execution-inputs";
const SYMBOLS: &str = "source-to-psi/representations/symbol-resolved-trees/symbol-table";
const TYPE_ANALYSIS: &str =
    "source-to-psi/pipeline/01_analyze/03_symbol-resolved-trees-to-typed-trees";
const HOST_RESULTS: &str = "build/evaluation/host/results";
const SERVICES: &str = "codecs/sections/contracts/service_reach_catalog.omg";
const BUILD_RESULT: &str = "build/evaluation/result";
const PARSE_BATCH: &str = "source-to-psi/driver/parse_source_batch";
const PURE_CALL: &str = "source-to-psi/compile_time_invocations/calls/execution";
const DEMANDS: &str = "source-to-psi/compile_time_invocations/demands_and_frontier";
const HANDOFF: &str = "source-to-psi/driver/registered_tests_and_package_handoff";
const SELECTION: &str = "build/inputs/package/selection-and-generated";
const PUBLISH: &str = "source-to-psi/pipeline/03_check/07_checked-program-to-psi";
const PROVIDER_DEMAND: &str = "psi-to-code/representations/admitted-native-inputs/provider-demand";
const PUBLISHED_PROVIDERS: &str = "source-to-psi/representations/published-target-providers";

// Match the Rust handoff. Only admission receives the completed publication.
// The rest of the native graph can reach it through admission alone.
pub(super) fn provider_handoff(owner: &str, provider: &str) -> bool {
    owner.strip_prefix(COMPILER) == Some(PROVIDER_DEMAND)
        && provider.strip_prefix(COMPILER) == Some(PUBLISHED_PROVIDERS)
}

const HOST_PROVIDERS: &str = "psi-to-code/representations/admitted-native-inputs/host-providers";
const NATIVE: &str = "psi-to-code/driver/canonical_native_pipeline";
const WASM: &str = "psi-to-code/targets/wasm";
const ADMIT_NATIVE: &str =
    "psi-to-code/pipeline/00_admit/00_admitted-native-inputs-to-abstract-operations/admit_pipeline";
const EMIT_NATIVE: &str = "psi-to-code/pipeline/03_emit/04_bound-framed-machine-to-image";
const HOSTED_ABI: &str = "psi-to-code/targets/runtime-abi";
const CODEC: &str = "psi/artifact/codec";
const SCALARS: &str = "psi/semantics/scalars/proof-bearing-scalar";
const WIRE: &str = "psi/artifact/wire";

// `imported` is `None` when checking the `build.omg` registration edge itself,
// and `Some(path)` when checking a concrete `use {pkg}/<path>` import in `file`.
// `fixture(...)` allows the manifest registration and restricts imports to `*_test.omg`.
pub(super) fn permits(owner: &str, provider: &str, file: &str, imported: Option<&str>) -> bool {
    let test = file.ends_with("_test.omg");
    let reads = |files: &[&str]| imported.is_none_or(|name| files.contains(&name));
    let fixture = |files: &[&str]| imported.is_none() || (test && reads(files));

    let reads_from = |consumer: &str, module: &str| {
        imported.is_none_or(|name| file.strip_prefix(owner) == Some(consumer) && name == module)
    };

    if owner == "source/subsystems/interpreter/memory/memory-custody"
        && provider == "source/subsystems/compiler/psi/semantics/structural/projections"
    {
        return reads(&["static_path.omg"]);
    }
    if owner == "source/subsystems/interpreter/memory/memory-references"
        && provider == "source/subsystems/compiler/psi/semantics/structural/projections"
    {
        return reads_from("/placed/placed_transfer.omg", "static_path.omg")
            || reads_from("/memory_references_test.omg", "static_path.omg")
            || reads_from("/memory_references_extra_test.omg", "static_path.omg");
    }
    // Copies read live descriptors and Psi field requirements. Only the
    // observer and its tests resolve nominal owners through Psi projections.
    if owner == "source/subsystems/interpreter/instructions/structural/structural-copy-observe" {
        return match provider {
            "source/subsystems/interpreter/memory/memory-references" => reads(&[
                "views/capture.omg",
                "views/reference_returns.omg",
                "views/origin_backings.omg",
            ]),
            "source/subsystems/compiler/psi/semantics/structural/projections" => {
                reads_from("/structural_observations.omg", "static_path.omg")
                    || reads_from("/structural_copy_observe_test.omg", "static_path.omg")
            }
            "source/subsystems/compiler/psi/semantics/structural/shared-mutation" => {
                reads(&["decoded_record.omg"])
            }
            _ => false,
        };
    }
    if owner == "source/subsystems/interpreter" {
        return provider == "source/subsystems/compiler/psi/semantics/work"
            && reads(&["meter.omg", "schedule.omg"]);
    }
    let Some(consumer) = owner.strip_prefix(COMPILER) else {
        return false;
    };
    // Parsed units carry a SourceId. Reading its index needs direct
    // registration, without granting imports from the source text package.
    if consumer == PARSE_BATCH && provider == "source/foundation/source-text" {
        return imported.is_none();
    }
    let publication_input = consumer.strip_prefix(PUBLISH) == Some("/source");
    if provider == "source/foundation/record-storage" {
        return publication_input && fixture(&["limits.omg", "reader.omg", "writer.omg"]);
    }
    // Stage 03 indexes type facts in caller-owned slices. Only its lookup
    // code and tests need the foundation table, independent of arena storage.
    if provider == "source/foundation/arena" {
        const TABLE: &str = "tables/fnv_table.omg";
        return match consumer.strip_prefix(TYPE_ANALYSIS) {
            Some("") => {
                reads_from("/type_syntax_entrypoints.omg", TABLE)
                    || reads_from("/types/side_table_fnv_lookups.omg", TABLE)
                    || reads_from("/side_table_fnv_lookups_test.omg", TABLE)
            }
            Some("/statements") => reads_from("/local_types.omg", TABLE),
            _ => false,
        };
    }
    if consumer == "facade/geometry" && provider == "source/subsystems/source/analysis" {
        return reads(&["layout/ordering.omg"]);
    }
    if consumer == "source-to-psi" && provider == "source/subsystems/source/complexity" {
        return [
            "inputs_and_estimate.omg",
            "lengths_and_summaries.omg",
            "paths.omg",
            "report.omg",
        ]
        .iter()
        .any(|module| reads_from("/driver/source_batch/complexity.omg", module));
    }
    if provider == "source/subsystems/source/rewrite" {
        return match consumer {
            "source-to-psi" => {
                imported.is_none()
                    || (file
                        .strip_prefix(owner)
                        .is_some_and(|path| path.starts_with("/driver/source_batch/rewrite/"))
                        && reads(&["plan.omg", "rules.omg", "tokens.omg"]))
            }
            "facade" => reads_from("/rewrite.omg", "plan.omg"),
            _ => false,
        };
    }
    let Some(input) = provider.strip_prefix(COMPILER) else {
        return false;
    };

    if provider_handoff(owner, provider) {
        return reads_from("/provider_demand.omg", "publication.omg")
            || reads_from("/provider_demand_test.omg", "publication.omg");
    }

    // Both compiler halves count output rows through the same overflow-checked
    // foundation type. No pass needs a dependency on the other half.
    if input == "foundation/checked-output" {
        return counts_output(consumer) && reads(&["counts.omg"]);
    }

    match (consumer, input) {
        ("facade", "source-to-psi") => {
            reads_from("/rewrite.omg", "source_to_psi_envelope.omg")
                || reads_from("/rewrite.omg", "driver/source_batch/rewrite/analysis.omg")
        }
        // Project service identities in the source driver. Target layout
        // consumes the projection and remains outside the source pipeline.
        ("source-to-psi", "psi/identities/applications") => {
            reads_from(
                "/driver/source_batch/entry/entry_policy.omg",
                "encoding.omg",
            ) || reads_from(
                "/driver/source_batch/entry/entry_methods.omg",
                "encoding.omg",
            )
        }
        ("source-to-psi", "psi/interfaces/service-surface") => reads_from(
            "/driver/source_batch/entry/entry_methods.omg",
            "commitment.omg",
        ),
        ("facade/installed_entry", "source-to-psi") => reads(&[
            "source-syntax/source_syntax.omg",
            "driver/source_batch/entry/entry_calling.omg",
            "driver/source_batch/entry/entry_candidates.omg",
            "driver/source_batch/entry/entry_methods.omg",
            "driver/source_batch/entry/entry_plan.omg",
            "driver/source_batch/entry/entry_policy.omg",
            "driver/source_batch/entry/entry_projection.omg",
            "driver/source_batch/entry/entry_realization.omg",
            "driver/source_batch/entry/entry_sources.omg",
            "driver/source_batch/entry/entry_storage.omg",
            "driver/source_batch/entry/entry_vocabulary.omg",
        ]),
        (
            "facade/installed_entry",
            "source-to-psi/driver/compile_product/entries/entry_targets_and_contracts",
        ) => reads(&["source_targets.omg"]),
        ("facade/installed_entry", "foundation") => {
            reads(&["source-provenance/source_provenance.omg"])
        }
        ("facade/installed_entry", EXECUTION_INPUTS) => {
            reads(&["build_imports.omg", "installed/installed_core.omg"])
        }
        ("facade/installed_entry", "build/inputs/source/import-resolution") => {
            reads(&["file_imports.omg"])
        }
        ("facade/installed_entry", SELECTION) => reads(&[
            "entry_contract_seed.omg",
            "package_selection_and_contracts.omg",
        ]),
        ("facade/installed_entry", "psi/identities/applications") => reads(&["encoding.omg"]),
        ("facade/installed_entry", "psi/interfaces/service-surface") => {
            reads(&["identities.omg", "service_surface.omg"])
        }
        ("facade/installed_entry", "psi/artifact/wire/codecs/providers/service_schema_wire") => {
            reads(&[
                "service_schema_wire.omg",
                "schema/schema_header.omg",
                "methods/receiver.omg",
                "methods/service_method.omg",
                "methods/method_body.omg",
            ])
        }
        ("source-to-psi/driver/core_store", WIRE) => {
            [
                "interface_summary.omg",
                "loading_and_sections.omg",
                "codecs/values/semantic_prefix.omg",
            ]
            .iter()
            .any(|module| {
                reads_from("/interface_summary_store.omg", module)
                    || reads_from("/interface_wire_test.omg", module)
            }) || reads_from(
                "/interface_summary_store.omg",
                "codecs/sections/interface/rows.omg",
            )
        }
        ("source-to-psi/driver/core_store", "build/inputs/source/core-artifact-store") => {
            reads_from("/interface_summary_store.omg", "core_artifact_store.omg")
                || reads_from("/source_key.omg", "core_artifact_store.omg")
                || reads_from("/interface_wire_test.omg", "core_artifact_store.omg")
        }
        ("source-to-psi/representations/evaluation-receipts", "build/build-time") => {
            reads(&["receipts.omg"])
        }
        (PARSE_BATCH, "source-to-psi/representations/source-files/custody") => {
            reads_from("/parse_source_batch.omg", "custody.omg")
                || reads_from("/selection_test.omg", "custody.omg")
        }
        (PARSE_BATCH, "foundation") => reads_from(
            "/parse_source_batch.omg",
            "source-provenance/source_provenance.omg",
        ),
        (PARSE_BATCH, "source-to-psi/representations/symbol-resolved-trees/source_inputs") => {
            reads_from("/parse_source_batch.omg", "source_inputs.omg")
        }
        // Stage 05 consults the same emptiness facts as Psi. It owns the
        // result-type decision, while the solver has no source dependency.
        (LOWERING_BODY, INHABITATION) => {
            reads_from("/inhabitation.omg", "inhabitation.omg")
                || reads_from("/body_test.omg", "inhabitation.omg")
        }
        // Wasm starts with Stage 00 output. Only the driver inspects artifacts.
        // The published entry carries the terminal fingerprint by value.
        (WASM, "psi-to-code/representations/function-identity") => imported.is_none(),
        (WASM, "psi-to-code/representations/abstract-operations") => {
            reads(&["abstract_operation_program.omg"])
        }
        (WASM, "psi-to-code/representations/operation-operands") => {
            reads_from("/integer_arithmetic.omg", "integer_arithmetic.omg")
        }
        // Like the Rust Wasm scheduler, read only the shared SIMD cost profile.
        (WASM, "psi-to-code/representations/selected-instructions/analyses") => reads_from(
            "/lowering/vectorize/vectorize_schedule.omg",
            "simd_cost.omg",
        ),
        (WASM, "psi-to-code/representations/machine-forms") => reads_from("/emit.omg", "entry.omg"),
        // Alpha encodes bound arithmetic directly from its typed form.
        ("psi-to-code/targets/isa-alpha", "psi-to-code/representations/machine-forms") => {
            // Bound instructions carry spans into their program's literal pool.
            reads(&["arithmetic.omg", "opcodes.omg"])
                || reads_from("/encoding.omg", "literals.omg")
                || reads_from("/lowering/frame_test.omg", "literals.omg")
        }
        ("psi-to-code/targets/isa-aarch64", "psi-to-code/representations/machine-forms") => {
            reads_from(
                "/encoding/scalar_float_and_system_forms.omg",
                "aarch64_logical_immediate.omg",
            )
        }
        ("build/planning/package-review/provider-review", provider) => {
            let module = match provider {
                "source-to-psi/representations/provider-choice-inputs" => {
                    "provider_choice_inputs.omg"
                }
                "source-to-psi/representations/source-files/custody" => "custody.omg",
                _ => return false,
            };
            reads_from("/bindings/unused_generic_import.omg", module)
                || reads_from("/provider_review_test.omg", module)
        }
        // Build owns the source selection and consumes published binding paths. It does
        // not resolve names or run type checking.
        (
            "build" | EXECUTION_INPUTS | SELECTION,
            "source-to-psi/representations/source-files/custody",
        ) => reads(&["custody.omg"]),
        ("build", "facade/build_inputs") => reads(&["selection.omg"]),
        (EXECUTION_INPUTS, "facade/build_inputs") => reads(&["selection.omg", "imports.omg"]),
        ("facade/build_inputs" | "facade/build_entry", SYMBOLS) => {
            reads(&["resolved_syntax_side_table.omg", "source_selection.omg"])
        }
        // Executed bindings copy selected paths out of the publication name
        // pool before its storage is reused. They never select source roots.
        (BUILD_RESULT, "facade/build_inputs") => {
            imported.is_none()
                || (matches!(
                    file.strip_prefix(owner),
                    Some("/executed_bindings.omg" | "/executed_bindings_test.omg")
                ) && reads(&["binding_names.omg"]))
        }
        // Registered handoff reads the selected declarations, never the frontier.
        // Pure calls charge the Build account under the scalar receipt policy.
        (PURE_CALL, "build/model") => {
            reads(&["contracts.omg", "accounting/accounting.omg"])
                || reads_from("/execution_test.omg", "accounting/work.omg")
        }
        (PURE_CALL, "build/build-time") => reads(&["receipts.omg"]),
        (HANDOFF, DEMANDS) => reads(&["demands.omg"]),
        (
            "facade/build_entry",
            "source-to-psi/representations/typed-trees/type_records/type_system_indices",
        ) => reads(&["typed_syntax_side_table.omg"]),
        ("facade/build_inputs", "source-to-psi/representations/syntax-trees") => {
            reads(&["names/identifiers.omg", "storage/relocation.omg"])
        }
        (EXECUTION_INPUTS, "source-to-psi/representations/source-files/bundled-declarations") => {
            reads(&["hardware.omg"])
        }
        // Rust package_selection/source_targets.rs consumes the same target
        // descriptors. Only the integration test runs schema selection.
        (SELECTION, "source-to-psi/driver/compile_product/entries/entry_targets_and_contracts") => {
            reads(&["source_targets.omg"]) || fixture(&["entry_contracts.omg"])
        }

        // The host maps checked service IDs to issued identities. Executed
        // bindings consume its result and only their tests build a catalog.
        (HOST_RESULTS, WIRE) => {
            imported.is_none()
                || (matches!(
                    file.strip_prefix(owner),
                    Some("/service_catalog.omg" | "/binding_tickets_test.omg")
                ) && reads(&[SERVICES]))
        }
        (BUILD_RESULT, WIRE) => {
            imported.is_none()
                || (file.strip_prefix(owner) == Some("/executed_bindings_test.omg")
                    && fixture(&[SERVICES]))
        }

        // Activation reads the argument layout from the published artifact.
        ("build/evaluation/activation", WIRE) => reads(&[
            "codecs/sections/structure/structural_catalog.omg",
            "codecs/values/semantic_prefix.omg",
        ]),
        ("build/evaluation/activation", "psi/artifact/declaration-encoding") => {
            reads(&["declarations/places.omg"])
                || fixture(&["declarations/structural_fields.omg", "error.omg"])
        }
        (
            "build/evaluation/activation" | PUBLISH,
            "psi/artifact/wire/codecs/structural/field_wire",
        ) => reads(&["structural_field_wire.omg"]),

        // Checked publication encodes declarations, blocks and storage. Earlier
        // source stages never get these writer inputs.
        (PUBLISH, "psi/identities/applications") => {
            reads_from("/production/boundary_identity.omg", "encoding.omg")
        }
        (PUBLISH, "psi/artifact/wire/codecs/structural/type_wire") => {
            reads(&["structural_type_wire.omg"])
        }
        (PUBLISH, "psi/artifact/wire/codecs/machines/block_wire") => reads(&["block_wire.omg"]),
        (PUBLISH, "psi/artifact/wire/codecs/storage/storage_operations") => {
            reads(&["storage_operations.omg"])
        }
        (_, "psi/artifact/authorization") if publication_input => {
            reads(&["authorization.omg", "selection_questions.omg"])
        }
        (_, "psi/artifact/publication") if publication_input => {
            reads(&["machine_provenance.omg", "published_entry.omg"])
        }

        // The wire reader identifies scalar operations by their portable tags.
        // Only the enclosing codec interprets the evidence for a goal.
        (WIRE, "psi/semantics/proofs/bounded") => {
            imported.is_none()
                || (file.strip_prefix(owner) == Some("/verification/proofs/equality_and_order.omg")
                    && imported == Some("kernel/equality_and_order_rules.omg"))
        }
        (WIRE, SCALARS) => reads(&["proof_bearing_scalar.omg"]),
        (CODEC, SCALARS) => reads(&["canonical_goal.omg"]),
        (CODEC, "psi/semantics/invocations/calls/callable-reachable") => {
            reads_from("/inspection/callable_inputs.omg", "callable_reachable.omg")
        }
        (CODEC, "psi/semantics/supply/logical-providers") => reads_from(
            "/inspection/selected_providers.omg",
            "logical_providers.omg",
        ),
        (CODEC, "psi/interfaces/service-surface") => {
            reads_from("/publication/provider_surface.omg", "commitment.omg")
                || reads_from("/publication/provider_surface.omg", "identities.omg")
                || reads_from("/publication/provider_surface.omg", "service_surface.omg")
                || reads_from(
                    "/publication/provider_selections_test.omg",
                    "commitment.omg",
                )
        }
        (CODEC, "psi/types/portable-propositions") => reads_from(
            "/publication/contract_digest.omg",
            "integer_comparisons.omg",
        ),
        (CODEC, "psi/semantics/structural/projections") => {
            reads(&["primitive_place.omg"]) || fixture(&["static_path.omg"])
        }
        (CODEC, "foundation") => {
            reads(&["semantic-records/source/identity.omg"])
                || fixture(&[
                    "numerics/integer_carrier.omg",
                    "semantic-records/scalars/integer_types.omg",
                ])
        }

        // Native compilation starts at the public driver. Only its wire-format
        // test fixtures construct blocks directly.
        ("facade/test_support", "source-to-psi") => {
            reads(&["driver/source_batch/entry/test_entry.omg"])
        }
        ("facade/test_support", PUBLISH) => reads(&["production/build_requests.omg"]),
        ("facade/test_support", SYMBOLS) => reads(&["resolved_syntax_side_table.omg"]),
        (
            "facade/test_support",
            "source-to-psi/representations/checked-program"
            | "source-to-psi/representations/lowered-program"
            | "source-to-psi/representations/typed-trees/type_records/type_system_indices",
        ) => imported.is_none(),
        ("facade", "psi-to-code") => reads(&["driver/psi_to_native.omg"]),
        ("facade/build_entry", EXECUTION_INPUTS) => reads(&["execution_and_snapshot.omg"]),
        ("facade/build_entry", "source-to-psi/representations/syntax-trees") => {
            reads(&["storage/relocation.omg"])
        }
        ("facade/geometry", "psi-to-code/targets/calling-conventions") => {
            reads(&["vocabulary.omg", "layout/terminal_layout.omg"])
        }
        ("facade/geometry", "psi/artifact/declaration-encoding") => reads(&[
            "declarations/places.omg",
            "error.omg",
            "tags.omg",
            "terms/integer_values.omg",
            "wire.omg",
        ]),
        ("facade/geometry", "psi/artifact/wire/codecs/structural/field_wire") => {
            reads(&["structural_field_wire.omg"])
        }
        ("facade/geometry", "psi/artifact/wire/codecs/structural/type_wire") => {
            reads(&["structural_type_wire.omg"])
        }
        ("facade", NATIVE) => reads(&[
            "canonical_native_pipeline.omg",
            "psiart_to_canonical_native.omg",
        ]),
        (NATIVE, "psi/artifact/wire/codecs/machines/block_wire") => fixture(&["block_wire.omg"]),
        // Provider installation binds its grants to the admitted manifest.
        (HOST_PROVIDERS, "psi/artifact/authorization") => reads(&["authorization.omg"]),
        // Admission owns hosted import selection. Bound images consume the
        // typed metadata and the standalone Mach-O reader checks the ABI.
        (ADMIT_NATIVE, HOSTED_ABI) => reads(&["hosted_imports.omg"]),
        ("psi-to-code/representations/machine-forms", HOSTED_ABI) => {
            reads_from("/entry.omg", "hosted_imports.omg")
        }
        (EMIT_NATIVE, HOSTED_ABI) => fixture(&["hosted_imports.omg"]),
        (package, HOSTED_ABI) => match package.strip_prefix(EMIT_NATIVE) {
            Some("/emit_pipeline") => {
                fixture(&["hosted_imports.omg"])
                    || reads_from("/container.omg", "hosted_imports.omg")
            }
            Some("/image-macho") => reads(&["hosted_imports.omg"]),
            _ => false,
        },
        _ => false,
    }
}

fn counts_output(consumer: &str) -> bool {
    const PASSES: &str =
        "source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees/passes";
    matches!(
        consumer,
        PASSES
            | "source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program/verdict/verdict_checks"
            | "source-to-psi/pipeline/03_check/07_checked-program-to-psi/provider_supply"
            | "psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/egraph"
    ) || matches!(
        consumer.strip_prefix(PASSES),
        Some(
            "/applications/applied_conformances"
                | "/applications/applied_implementation_args"
                | "/applications/call_sites"
                | "/applications/domain_applications"
                | "/applications/type_expression_sites"
                | "/specialization/quotients_and_integer_families"
                | "/specialization/specialization_index"
        )
    )
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::boundary::{build_fixture, source_subsystem_violations};
    use std::fs;

    #[test]
    fn parsed_units_only_read_the_selection_and_admitted_file_keys() {
        let owner = format!("{COMPILER}{PARSE_BATCH}");
        let driver = format!("{owner}/parse_source_batch.omg");
        let test = format!("{owner}/selection_test.omg");
        let store = format!("{owner}/store/toolchain_store.omg");
        let text = "source/foundation/source-text";
        assert!(permits(&owner, text, "build.omg", None));
        assert!(!permits(&owner, text, &driver, Some("source_text.omg")));
        for (path, module) in [
            (
                "source-to-psi/representations/source-files/custody",
                "custody.omg",
            ),
            ("foundation", "source-provenance/source_provenance.omg"),
            (
                "source-to-psi/representations/symbol-resolved-trees/source_inputs",
                "source_inputs.omg",
            ),
        ] {
            let source = format!("{COMPILER}{path}");
            assert!(permits(&owner, &source, "build.omg", None));
            assert!(permits(&owner, &source, &driver, Some(module)));
            assert_eq!(
                permits(&owner, &source, &test, Some(module)),
                module == "custody.omg"
            );
            assert!(!permits(&owner, &source, &driver, Some("other.omg")));
            assert!(!permits(&owner, &source, &store, Some(module)));
        }
    }

    #[test]
    fn source_receipts_only_read_the_build_time_charge_policy() {
        let owner = format!("{COMPILER}source-to-psi/representations/evaluation-receipts");
        let provider = format!("{COMPILER}build/build-time");
        assert!(permits(&owner, &provider, "build.omg", None));
        assert!(permits(
            &owner,
            &provider,
            "accounting.omg",
            Some("receipts.omg")
        ));
        assert!(!permits(
            &owner,
            &provider,
            "accounting.omg",
            Some("scalars.omg")
        ));
    }

    #[test]
    fn interface_store_reads_only_summary_tables_and_load_inputs() {
        let owner = format!("{COMPILER}source-to-psi/driver/core_store");
        let provider = format!("{COMPILER}psi/artifact/wire");
        assert!(permits(&owner, &provider, "build.omg", None));
        let file = format!("{owner}/interface_summary_store.omg");
        for module in [
            "interface_summary.omg",
            "loading_and_sections.omg",
            "codecs/values/semantic_prefix.omg",
            "codecs/sections/interface/rows.omg",
        ] {
            assert!(permits(&owner, &provider, &file, Some(module)));
            assert!(!permits(
                &owner,
                &provider,
                &format!("{owner}/source_key.omg"),
                Some(module)
            ));
        }
        assert!(!permits(&owner, &provider, &file, Some("wire.omg")));
    }

    #[test]
    fn interface_store_uses_artifact_framing_without_declaration_queries() {
        let owner = format!("{COMPILER}source-to-psi/driver/core_store");
        let provider = format!("{COMPILER}build/inputs/source/core-artifact-store");
        assert!(permits(&owner, &provider, "build.omg", None));
        for module in [
            "source_key.omg",
            "interface_summary_store.omg",
            "interface_wire_test.omg",
        ] {
            let file = format!("{owner}/{module}");
            assert!(permits(
                &owner,
                &provider,
                &file,
                Some("core_artifact_store.omg")
            ));
            assert!(!permits(
                &owner,
                &provider,
                &file,
                Some("declaration_queries.omg")
            ));
        }
        assert!(!permits(
            &owner,
            &provider,
            &format!("{owner}/other.omg"),
            Some("core_artifact_store.omg")
        ));
    }

    #[test]
    fn lowering_body_reads_only_the_semantic_inhabitation_solver() {
        let owner = format!("{COMPILER}{LOWERING_BODY}");
        let provider = format!("{COMPILER}{INHABITATION}");
        let solver = Some("inhabitation.omg");
        assert!(permits(
            &owner,
            &provider,
            &format!("{owner}/build.omg"),
            None
        ));
        for module in ["inhabitation.omg", "body_test.omg"] {
            let file = format!("{owner}/{module}");
            assert!(permits(&owner, &provider, &file, solver));
            assert!(!permits(
                &owner,
                &provider,
                &file,
                Some("inhabitation_test.omg")
            ));
        }
        assert!(!permits(
            &owner,
            &provider,
            &format!("{owner}/outcome.omg"),
            solver
        ));
        assert!(!permits(
            &provider,
            &owner,
            &format!("{provider}/inhabitation.omg"),
            solver
        ));
    }

    #[test]
    fn type_analysis_limits_arena_access_to_the_declared_fnv_lookups() {
        let stage = format!("{COMPILER}{TYPE_ANALYSIS}");
        let arena = "source/foundation/arena";
        let table = Some("tables/fnv_table.omg");
        for (package, module) in [
            ("", "type_syntax_entrypoints.omg"),
            ("", "types/side_table_fnv_lookups.omg"),
            ("", "side_table_fnv_lookups_test.omg"),
            ("/statements", "local_types.omg"),
        ] {
            let owner = format!("{stage}{package}");
            let file = format!("{owner}/{module}");
            assert!(permits(&owner, arena, &format!("{owner}/build.omg"), None));
            assert!(permits(&owner, arena, &file, table));
            assert!(!permits(
                &owner,
                arena,
                &file,
                Some("arena_entrypoints.omg")
            ));
            assert!(!permits(
                &owner,
                arena,
                &format!("{owner}/other.omg"),
                table
            ));
        }
        for owner in [
            format!("{stage}/expressions"),
            format!("{COMPILER}{PUBLISH}"),
        ] {
            assert!(!permits(&owner, arena, &format!("{owner}/build.omg"), None));
            assert!(!permits(
                &owner,
                arena,
                &format!("{owner}/local_types.omg"),
                table
            ));
        }
    }

    #[test]
    fn service_catalog_stays_with_host_resolution_and_binding_fixtures() {
        let wire = format!("{COMPILER}{WIRE}");
        for (owner, file, allowed) in [
            (HOST_RESULTS, "service_catalog.omg", true),
            (HOST_RESULTS, "binding_tickets_test.omg", true),
            (HOST_RESULTS, "binding_tickets.omg", false),
            (BUILD_RESULT, "executed_bindings_test.omg", true),
            (BUILD_RESULT, "executed_bindings.omg", false),
            (BUILD_RESULT, "other_test.omg", false),
        ] {
            let owner = format!("{COMPILER}{owner}");
            let file = format!("{owner}/{file}");
            assert_eq!(permits(&owner, &wire, &file, Some(SERVICES)), allowed);
            assert!(!permits(
                &owner,
                &wire,
                &file,
                Some("codecs/values/semantic_prefix.omg")
            ));
        }
    }

    #[test]
    fn unused_generic_import_takes_the_materialization_and_its_text_only() {
        let owner = format!("{COMPILER}build/planning/package-review/provider-review");
        let production = format!("{owner}/bindings/unused_generic_import.omg");
        for (package, module) in [
            ("provider-choice-inputs", "provider_choice_inputs.omg"),
            ("source-files/custody", "custody.omg"),
        ] {
            let provider = format!("{COMPILER}source-to-psi/representations/{package}");
            assert!(permits(&owner, &provider, "build.omg", None));
            assert!(permits(&owner, &provider, &production, Some(module)));
            assert!(!permits(&owner, &provider, &production, Some("other.omg")));
            assert!(!permits(
                &owner,
                &provider,
                &format!("{owner}/provider_review.omg"),
                Some(module)
            ));
        }
    }

    #[test]
    fn build_cannot_register_or_import_frontend_storage() {
        for package in ["build", EXECUTION_INPUTS, BUILD_RESULT] {
            let owner = format!("{COMPILER}{package}");
            for (provider, module) in [
                (SYMBOLS, "resolved_syntax_side_table.omg"),
                (SYMBOLS, "source_selection.omg"),
                (
                    "source-to-psi/representations/syntax-trees",
                    "storage/relocation.omg",
                ),
                (
                    "source-to-psi/representations/typed-trees/type_records/type_system_indices",
                    "typed_syntax_side_table.omg",
                ),
            ] {
                let input = format!("{COMPILER}{provider}");
                assert!(!permits(
                    &owner,
                    &input,
                    &format!("{owner}/build.omg"),
                    None
                ));
                assert!(!permits(
                    &owner,
                    &input,
                    &format!("{owner}/executed_bindings.omg"),
                    Some(module)
                ));
            }
        }
    }

    #[test]
    fn executed_bindings_can_copy_names_but_cannot_select_roots() {
        let owner = format!("{COMPILER}{BUILD_RESULT}");
        let symbols = format!("{COMPILER}facade/build_inputs");
        let names = Some("binding_names.omg");
        assert!(permits(
            &owner,
            &symbols,
            &format!("{owner}/build.omg"),
            None
        ));
        for name in ["executed_bindings.omg", "executed_bindings_test.omg"] {
            let file = format!("{owner}/{name}");
            assert!(permits(&owner, &symbols, &file, names));
            assert!(!permits(&owner, &symbols, &file, Some("selection.omg")));
        }
        assert!(!permits(
            &owner,
            &symbols,
            &format!("{owner}/result.omg"),
            names
        ));
        assert!(!permits(
            &owner,
            &symbols,
            &format!("{owner}/nested/executed_bindings.omg"),
            names
        ));
    }

    #[test]
    fn pure_calls_only_take_accounting_and_the_receipt_policy() {
        let owner = format!("{COMPILER}{PURE_CALL}");
        let model = format!("{COMPILER}build/model");
        let policy = format!("{COMPILER}build/build-time");
        let file = format!("{owner}/execution.omg");
        let test = format!("{owner}/execution_test.omg");
        assert!(permits(&owner, &model, "build.omg", None));
        assert!(permits(&owner, &model, &file, Some("contracts.omg")));
        assert!(permits(
            &owner,
            &model,
            &file,
            Some("accounting/accounting.omg")
        ));
        assert!(permits(&owner, &model, &test, Some("accounting/work.omg")));
        assert!(!permits(&owner, &model, &file, Some("accounting/work.omg")));
        assert!(permits(&owner, &policy, &file, Some("receipts.omg")));
        assert!(!permits(&owner, &policy, &file, Some("scalars.omg")));
        assert!(!permits(
            &format!("{COMPILER}{DEMANDS}"),
            &model,
            "build.omg",
            None
        ));
    }

    #[test]
    fn registered_tests_share_selection_without_the_invocation_frontier() {
        let provider = format!("{COMPILER}{DEMANDS}");
        let owner = format!("{COMPILER}{HANDOFF}");
        assert!(permits(&owner, &provider, "build.omg", None));
        assert!(permits(&owner, &provider, "read.omg", Some("demands.omg")));
        assert!(!permits(
            &owner,
            &provider,
            "read.omg",
            Some("frontier.omg")
        ));
        assert!(!permits(
            &format!("{owner}/nested"),
            &provider,
            "read.omg",
            Some("demands.omg")
        ));
    }

    #[test]
    fn only_the_relation_checker_reads_the_bounded_order_rules() {
        let owner = format!("{COMPILER}{WIRE}");
        let provider = format!("{COMPILER}psi/semantics/proofs/bounded");
        let file = format!("{owner}/verification/proofs/equality_and_order.omg");
        let rules = Some("kernel/equality_and_order_rules.omg");
        assert!(permits(&owner, &provider, "build.omg", None));
        assert!(permits(&owner, &provider, &file, rules));
        assert!(!permits(&owner, &provider, "other.omg", rules));
        assert!(!permits(&owner, &provider, &file, Some("bounded_test.omg")));
    }

    #[test]
    fn wasm_reads_the_admitted_program_and_its_typed_operands() {
        let owner = format!("{COMPILER}{WASM}");
        let file = format!("{owner}/emit.omg");
        let plan = format!("{COMPILER}psi-to-code/representations/abstract-operations");
        let ops = format!("{COMPILER}psi-to-code/representations/operation-operands");
        let arith = format!("{owner}/integer_arithmetic.omg");
        let published = format!("{COMPILER}psi-to-code/representations/machine-forms");
        assert!(permits(&owner, &plan, "build.omg", None));
        assert!(permits(
            &owner,
            &plan,
            &file,
            Some("abstract_operation_program.omg")
        ));
        assert!(permits(
            &owner,
            &ops,
            &arith,
            Some("integer_arithmetic.omg")
        ));
        assert!(permits(&owner, &published, &file, Some("entry.omg")));
        let identity = format!("{COMPILER}psi-to-code/representations/function-identity");
        assert!(permits(&owner, &identity, "build.omg", None));
        assert!(!permits(
            &owner,
            &identity,
            &file,
            Some("function_identity.omg")
        ));
        assert!(!permits(
            &owner,
            &plan,
            &file,
            Some("storage_mutations.omg")
        ));
        assert!(!permits(
            &owner,
            &ops,
            &file,
            Some("integer_arithmetic.omg")
        ));
        assert!(!permits(&owner, &published, &arith, Some("entry.omg")));
        assert!(!permits(
            &owner,
            &format!("{COMPILER}{CODEC}"),
            &file,
            Some("inspection/scalar_inspection.omg")
        ));
        assert!(!permits(
            &owner,
            &format!("{COMPILER}{WIRE}"),
            "build.omg",
            None
        ));
    }

    #[test]
    fn wasm_scheduler_reads_only_simd_costs_from_selected_analyses() {
        let owner = format!("{COMPILER}{WASM}");
        let scheduler = format!("{owner}/lowering/vectorize/vectorize_schedule.omg");
        let analyses =
            format!("{COMPILER}psi-to-code/representations/selected-instructions/analyses");
        assert!(permits(&owner, &analyses, "build.omg", None));
        assert!(permits(
            &owner,
            &analyses,
            &scheduler,
            Some("simd_cost.omg")
        ));
        assert!(!permits(
            &owner,
            &analyses,
            &scheduler,
            Some("analyses.omg")
        ));
        assert!(!permits(
            &owner,
            &analyses,
            &format!("{owner}/emit.omg"),
            Some("simd_cost.omg")
        ));
    }

    #[test]
    fn alpha_reads_bound_literals_only_at_encoding_and_in_its_frame_fixture() {
        let owner = format!("{COMPILER}psi-to-code/targets/isa-alpha");
        let provider = format!("{COMPILER}psi-to-code/representations/machine-forms");
        let file = format!("{owner}/operations.omg");
        assert!(permits(&owner, &provider, "build.omg", None));
        assert!(permits(&owner, &provider, &file, Some("arithmetic.omg")));
        for source in ["encoding.omg", "lowering/frame_test.omg"] {
            let consumer = format!("{owner}/{source}");
            assert!(permits(&owner, &provider, &consumer, Some("literals.omg")));
            assert!(!permits(&owner, &provider, &consumer, Some("memory.omg")));
        }
        for source in ["selection/operations.omg", "nested/encoding.omg"] {
            let consumer = format!("{owner}/{source}");
            assert!(!permits(&owner, &provider, &consumer, Some("literals.omg")));
        }
        assert!(!permits(&owner, &provider, &file, Some("memory.omg")));
        assert!(!permits(
            &format!("{owner}/nested"),
            &provider,
            &file,
            Some("arithmetic.omg")
        ));
    }

    #[test]
    fn native_import_metadata_does_not_expose_runtime_or_raw_psi() {
        let owner = format!("{COMPILER}{ADMIT_NATIVE}");
        let provider = format!("{COMPILER}{HOSTED_ABI}");
        assert!(permits(&owner, &provider, "build.omg", None));
        assert!(permits(
            &owner,
            &provider,
            "external_imports.omg",
            Some("hosted_imports.omg")
        ));
        assert!(!permits(
            &owner,
            &provider,
            "external_imports.omg",
            Some("runtime_abi.omg")
        ));
        let bridge = format!(
            "{COMPILER}psi-to-code/pipeline/01_select/02_selected-instructions-to-selected-instructions/aegraph/bridge"
        );
        for package in [
            "psi/interfaces/boundary-machines",
            "psi/machines/operations",
            "psi/machines/core",
            HOSTED_ABI,
        ] {
            assert!(!permits(
                &bridge,
                &format!("{COMPILER}{package}"),
                "build.omg",
                None
            ));
        }
    }

    #[test]
    fn wire_and_codec_read_distinct_scalar_records() {
        let provider = format!("{COMPILER}{SCALARS}");
        for (package, allowed, forbidden) in [
            (WIRE, "proof_bearing_scalar.omg", "canonical_goal.omg"),
            (CODEC, "canonical_goal.omg", "proof_bearing_scalar.omg"),
        ] {
            let owner = format!("{COMPILER}{package}");
            assert!(permits(&owner, &provider, "build.omg", None));
            assert!(permits(&owner, &provider, "read.omg", Some(allowed)));
            assert!(!permits(&owner, &provider, "read.omg", Some(forbidden)));
        }
    }

    #[test]
    fn provider_selection_reads_only_logical_realizations() {
        let owner = format!("{COMPILER}{CODEC}");
        let provider = format!("{COMPILER}psi/semantics/supply/logical-providers");
        let file = format!("{owner}/inspection/selected_providers.omg");
        assert!(permits(&owner, &provider, "build.omg", None));
        assert!(permits(
            &owner,
            &provider,
            &file,
            Some("logical_providers.omg")
        ));
        assert!(!permits(&owner, &provider, &file, Some("conservation.omg")));
        assert!(!permits(
            &owner,
            &provider,
            &format!("{owner}/publication/provider_candidates.omg"),
            Some("logical_providers.omg")
        ));
    }

    #[test]
    fn artifact_dependencies_are_scoped_to_the_consuming_file_and_import() {
        for (consumer, input, path, module) in [
            (
                CODEC,
                "psi/interfaces/service-surface",
                "publication/provider_surface.omg",
                "service_surface.omg",
            ),
            (
                CODEC,
                "psi/interfaces/service-surface",
                "publication/provider_selections_test.omg",
                "commitment.omg",
            ),
            (
                CODEC,
                "psi/semantics/invocations/calls/callable-reachable",
                "inspection/callable_inputs.omg",
                "callable_reachable.omg",
            ),
            (
                CODEC,
                "psi/types/portable-propositions",
                "publication/contract_digest.omg",
                "integer_comparisons.omg",
            ),
            (
                PUBLISH,
                "psi/identities/applications",
                "production/boundary_identity.omg",
                "encoding.omg",
            ),
        ] {
            let owner = format!("{COMPILER}{consumer}");
            let provider = format!("{COMPILER}{input}");
            let file = format!("{owner}/{path}");
            assert!(permits(&owner, &provider, "build.omg", None));
            assert!(permits(&owner, &provider, &file, Some(module)));
            assert!(!permits(&owner, &provider, &file, Some("other.omg")));
            assert!(!permits(
                &owner,
                &provider,
                &format!("{owner}/sibling.omg"),
                Some(module)
            ));
        }
    }

    #[test]
    fn checked_output_is_not_a_general_foundation_grant() {
        let owner = format!("{COMPILER}{PUBLISH}/provider_supply");
        let provider = format!("{COMPILER}foundation/checked-output");
        let file = format!("{owner}/supply_resolution.omg");
        assert!(permits(&owner, &provider, &file, Some("counts.omg")));
        assert!(!permits(&owner, &provider, &file, Some("private.omg")));
        assert!(!permits(
            &owner,
            &format!("{provider}/nested"),
            &file,
            Some("counts.omg")
        ));
        assert!(!permits(
            &format!("{owner}/nested"),
            &provider,
            &file,
            Some("counts.omg")
        ));
    }

    #[test]
    fn publication_registration_cannot_import_wire() {
        let root =
            std::env::temp_dir().join(format!("omega-publication-wire-{}", std::process::id()));
        let publication = root.join(COMPILER).join(PUBLISH);
        let wire = root.join("source/foundation/wire");
        fs::create_dir_all(&publication).unwrap();
        fs::create_dir_all(&wire).unwrap();
        fs::write(wire.join("build.omg"), build_fixture("wire", &[])).unwrap();
        fs::write(wire.join("bytes.omg"), "").unwrap();
        fs::write(
            publication.join("build.omg"),
            build_fixture(
                "checked_program_to_psi",
                &["../../../../../../foundation/wire"],
            ),
        )
        .unwrap();
        assert_eq!(source_subsystem_violations(&root), Vec::<String>::new());
        for name in ["publish.omg", "publish_test.omg"] {
            fs::write(publication.join(name), "use {wire}/bytes.omg;").unwrap();
        }
        let findings = source_subsystem_violations(&root);
        fs::remove_dir_all(&root).unwrap();
        assert_eq!(findings.len(), 2, "{findings:?}");
        for name in ["publish.omg", "publish_test.omg"] {
            assert!(
                findings.iter().any(|finding| finding.contains(name)),
                "{findings:?}"
            );
        }
    }

    #[test]
    fn native_block_fixtures_cannot_authorize_the_driver_or_a_sibling() {
        let root = std::env::temp_dir().join(format!("omega-wire-contract-{}", std::process::id()));
        let driver = root.join(COMPILER).join(NATIVE);
        let blocks = root
            .join(COMPILER)
            .join("psi/artifact/wire/codecs/machines/block_wire");
        fs::create_dir_all(&driver).unwrap();
        fs::create_dir_all(&blocks).unwrap();
        fs::write(
            blocks.join("build.omg"),
            build_fixture("psi_wire_block_wire", &[]),
        )
        .unwrap();
        fs::write(blocks.join("block_wire.omg"), "").unwrap();
        let manifest = build_fixture(
            "consumer",
            &["../../../psi/artifact/wire/codecs/machines/block_wire"],
        );
        fs::write(driver.join("build.omg"), &manifest).unwrap();
        let wire = "use {psi_wire_block_wire}/block_wire.omg;";
        fs::write(driver.join("blocks_test.omg"), wire).unwrap();
        assert_eq!(source_subsystem_violations(&root), Vec::<String>::new());

        fs::write(driver.join("production.omg"), wire).unwrap();
        fs::write(
            driver.join("other_test.omg"),
            "use {psi_wire_block_wire}/other.omg;",
        )
        .unwrap();
        let sibling = driver.with_file_name("other_driver");
        fs::create_dir_all(&sibling).unwrap();
        fs::write(sibling.join("build.omg"), &manifest).unwrap();
        fs::write(sibling.join("blocks_test.omg"), wire).unwrap();
        let findings = source_subsystem_violations(&root);
        fs::remove_dir_all(&root).unwrap();
        assert_eq!(findings.len(), 4, "{findings:?}");
        for rejected in [
            "canonical_native_pipeline/production.omg",
            "canonical_native_pipeline/other_test.omg",
            "other_driver/build.omg",
            "other_driver/blocks_test.omg",
        ] {
            assert!(
                findings.iter().any(|finding| finding.contains(rejected)),
                "{rejected}: {findings:?}"
            );
        }
    }

    #[test]
    fn native_admission_can_receive_but_cannot_issue_source_publications() {
        let owner = format!("{COMPILER}{PROVIDER_DEMAND}");
        let source = format!("{COMPILER}{PUBLISHED_PROVIDERS}");
        let driver = format!("{COMPILER}psi-to-code/driver/inputs/inputs_and_suppliers");
        let api = Some("publication.omg");
        assert!(permits(
            &owner,
            &source,
            &format!("{owner}/build.omg"),
            None
        ));
        for file in ["provider_demand.omg", "provider_demand_test.omg"] {
            let path = format!("{owner}/{file}");
            assert!(permits(&owner, &source, &path, api));
            assert!(!permits(&owner, &source, &path, Some("issue.omg")));
        }
        assert!(!permits(
            &owner,
            &source,
            &format!("{owner}/other.omg"),
            api
        ));
        assert!(!permits(
            &driver,
            &source,
            &format!("{driver}/build.omg"),
            None
        ));
        for (start, current, target, forbidden) in [
            (&owner, &owner, &source, false),
            (&driver, &owner, &source, false),
            (&driver, &driver, &source, true),
            (&driver, &owner, &format!("{source}/issuer"), true),
            (&driver, &source, &format!("{COMPILER}source-to-psi"), true),
            (&format!("{COMPILER}psi"), &owner, &source, true),
        ] {
            assert_eq!(
                super::super::forbidden_path(start, current, target),
                forbidden
            );
        }
    }

    #[test]
    fn host_providers_read_admission_without_source_selection() {
        let owner = format!("{COMPILER}{HOST_PROVIDERS}");
        let auth = format!("{COMPILER}psi/artifact/authorization");
        let api = Some("authorization.omg");
        assert!(permits(&owner, &auth, "build.omg", None));
        assert!(permits(&owner, &auth, "host_providers.omg", api));
        assert!(!permits(
            &owner,
            &auth,
            "host_providers.omg",
            Some("selection_questions.omg")
        ));
        assert!(!permits(
            &format!("{COMPILER}{NATIVE}"),
            &auth,
            "driver.omg",
            api
        ));
    }

    #[test]
    fn observation_and_transfer_paths_read_only_static_projections() {
        let copy = "source/subsystems/interpreter/instructions/structural/structural-copy-observe";
        let projections = "source/subsystems/compiler/psi/semantics/structural/projections";
        let memory = "source/subsystems/interpreter/memory/memory-references";
        let custody = "source/subsystems/interpreter/memory/memory-custody";
        assert!(permits(custody, projections, "build.omg", None));
        assert!(permits(
            custody,
            projections,
            "affine_frontier.omg",
            Some("static_path.omg")
        ));
        assert!(!permits(
            custody,
            projections,
            "affine_frontier.omg",
            Some("primitive_place.omg")
        ));
        let transfer = format!("{memory}/placed/placed_transfer.omg");
        assert!(permits(memory, projections, "build.omg", None));
        assert!(permits(
            memory,
            projections,
            &transfer,
            Some("static_path.omg")
        ));
        assert!(!permits(
            memory,
            projections,
            &transfer,
            Some("primitive_place.omg")
        ));
        assert!(!permits(
            memory,
            projections,
            &format!("{memory}/views/capture.omg"),
            Some("static_path.omg")
        ));
        assert!(permits(copy, projections, "build.omg", None));
        for file in [
            "structural_observations.omg",
            "structural_copy_observe_test.omg",
        ] {
            let reader = format!("{copy}/{file}");
            assert!(permits(copy, projections, &reader, Some("static_path.omg")));
            assert!(!permits(
                copy,
                projections,
                &reader,
                Some("primitive_place.omg")
            ));
        }
        assert!(!permits(
            copy,
            projections,
            &format!("{copy}/leaf_copy.omg"),
            Some("static_path.omg")
        ));
    }

    #[test]
    fn structural_copy_uses_only_resident_paths_and_decoded_requirements() {
        let copy = "source/subsystems/interpreter/instructions/structural/structural-copy-observe";
        let memory = "source/subsystems/interpreter/memory/memory-references";
        let semantics = "source/subsystems/compiler/psi/semantics/structural/shared-mutation";
        for (provider, input, unrelated) in [
            (memory, "views/reference_returns.omg", "placed/placed.omg"),
            (semantics, "decoded_record.omg", "shared_mutation.omg"),
        ] {
            assert!(permits(copy, provider, "build.omg", None));
            assert!(permits(copy, provider, "leaf_copy.omg", Some(input)));
            assert!(!permits(copy, provider, "leaf_copy.omg", Some(unrelated)));
            assert!(!permits(
                &format!("{copy}/other"),
                provider,
                "build.omg",
                None
            ));
        }
    }

    #[test]
    fn interpreter_only_reads_work_accounting_and_the_public_artifact_api() {
        let owner = "source/subsystems/interpreter";
        let work = format!("{COMPILER}psi/semantics/work");
        let publication = format!("{COMPILER}psi/artifact/publication");
        assert!(permits(owner, &work, "engine.omg", Some("meter.omg")));
        assert!(!permits(owner, &work, "engine.omg", Some("unrelated.omg")));
        assert!(!permits(owner, &publication, "build.omg", None));
        assert!(!permits(
            owner,
            &publication,
            "engine.omg",
            Some("published_entry.omg")
        ));
    }
}
