// End-to-end and regression tests for the additive side-table pipeline across Stages 02–07.

use std::path::PathBuf;
use std::sync::Arc;

use super::{
    SideTablePipelineRequest, check_syntax_via_side_tables, publish_syntax_via_side_tables,
};
use crate::driver::frontend_stats::FrontendStageStats;
use crate::test_support::frontend_fixture::Lexer;
use optimization::PsiOptimizationSelections;
use terminal_codec::CanonicalTerminalArtifact;

mod callback_dependencies;
mod composition_stress_fuzzer;
mod constants;

fn parse_fixture_raw(
    source_text: &str,
) -> (syntax_trees::SyntaxTrees, crate::source_inputs::SourceMap) {
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_checked_instance(
            "side_table_diff/main.omg".into(),
            source_text,
            "side_table_diff".into(),
            Some(
                semantic_vocabulary::PackageKeyIdentity::from_digest([0x55; 32])
                    .expect("fixture package identity"),
            ),
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = Lexer::new(source_text).tokenize().expect("lex fixture");
    let mut syntax = syntax_trees::SyntaxTrees::new(source_id);
    source_parser::parse_with_shared_source(
        &mut syntax,
        source_id,
        source_admission::SlabStr::from(source_text),
        &tokens,
    )
    .expect("parse fixture");
    (syntax, sources)
}

fn parse_fixture(
    source_text: &str,
) -> (
    syntax_trees::SyntaxTrees,
    Arc<crate::source_inputs::SourceMap>,
) {
    let (syntax, sources) = parse_fixture_raw(source_text);
    (syntax, Arc::new(sources))
}

#[test]
fn checked_asm_popfq_requires_the_builtin_machine_control_service() {
    let source = include_str!(
        "../../../../../../samples/spec/language/checked_asm_flag_restore/local/main.omg"
    );
    assert_pipeline_accepts(source);
    for denied in [
        source.replace("reaches MachineControl", "reaches none"),
        format!("public boundary trait MachineControl {{}}\n{source}"),
    ] {
        assert_pipeline_refuses(&denied, "assembly operation reaches MachineControl outside");
    }
}

#[test]
fn checked_asm_record_fields_preserve_the_entry_obligation() {
    let valid = include_str!(
        "../../../../../../samples/spec/verification/checked_asm_nominal_predicate/local/main.omg"
    );
    let invalid = include_str!(
        "../../../../../../samples/spec/verification/checked_asm_nominal_predicate/invalid_local/main.omg"
    );
    assert_pipeline_accepts(valid);
    assert_pipeline_refuses(
        invalid,
        "cannot prove the entry requirement of assembly block `done` from the incoming register state",
    );
}

fn check_additive_pipeline(
    source_text: &str,
) -> Result<super::SideTableCheckedProgram, Vec<diagnostics::Diagnostic>> {
    let (syntax, sources) = parse_fixture(source_text);
    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
    request.resolution.sources = Some(sources);
    check_syntax_via_side_tables(request)
}

fn assert_diagnostics_contain(diagnostics: &[diagnostics::Diagnostic], expected_fragment: &str) {
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains(expected_fragment)),
        "expected diagnostic containing `{expected_fragment}`, got: {diagnostics:?}"
    );
}

fn assert_pipeline_accepts(source_text: &str) -> super::SideTableCheckedProgram {
    check_additive_pipeline(source_text).unwrap_or_else(|diagnostics| {
        panic!("expected additive pipeline to accept fixture, got: {diagnostics:?}")
    })
}

fn assert_pipeline_refuses(source_text: &str, expected_fragment: &str) {
    let diagnostics = check_additive_pipeline(source_text)
        .err()
        .expect("expected additive pipeline refusal");
    assert_diagnostics_contain(&diagnostics, expected_fragment);
}

fn assert_pipeline_fails(source_text: &str) {
    assert!(
        check_additive_pipeline(source_text).is_err(),
        "expected additive pipeline to refuse fixture"
    );
}

fn publish_sample(
    relative_path: &str,
) -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    let repository_root = repo_root();
    let library_root = repository_root.join("source/library");
    publish_sample_entry_with_imports(&repository_root, relative_path, &library_root)
}

fn publish_sealed_sample(relative_path: &str) -> CanonicalTerminalArtifact {
    let artifact = publish_sample(relative_path)
        .unwrap_or_else(|diagnostics| panic!("{relative_path}: {diagnostics:?}"));
    assert_sealed_psi_artifact(&artifact);
    artifact
}

fn assert_sample_publishes(relative_path: &str) {
    let _ = publish_sealed_sample(relative_path);
}

fn assert_sample_refuses(relative_path: &str, expected_fragment: &str) {
    let diagnostics = publish_sample(relative_path)
        .err()
        .unwrap_or_else(|| panic!("{relative_path} published unexpectedly"));
    assert_diagnostics_contain(&diagnostics, expected_fragment);
}

fn publish_sealed_portable(source_text: &str, include_core: bool) -> CanonicalTerminalArtifact {
    let artifact =
        publish_additive_portable(source_text, include_core).unwrap_or_else(|diagnostics| {
            panic!("expected portable publication, got: {diagnostics:?}")
        });
    assert_sealed_psi_artifact(&artifact);
    artifact
}

fn assert_portable_publishes(source_text: &str, include_core: bool) {
    let _ = publish_sealed_portable(source_text, include_core);
}

fn assert_portable_refuses(source_text: &str, include_core: bool, expected_fragment: &str) {
    let diagnostics = publish_additive_portable(source_text, include_core)
        .expect_err("expected portable publication refusal");
    assert_diagnostics_contain(&diagnostics, expected_fragment);
}

fn assert_portable_fails(source_text: &str, include_core: bool) {
    assert!(
        publish_additive_portable(source_text, include_core).is_err(),
        "expected portable publication to fail"
    );
}

fn assert_entry_publishes(
    source_text: &str,
    entry_name: &str,
    include_core: bool,
) -> CanonicalTerminalArtifact {
    publish_additive_portable_for_entry(source_text, entry_name, include_core).unwrap_or_else(
        |diagnostics| panic!("expected entry `{entry_name}` to publish, got: {diagnostics:?}"),
    )
}

fn assert_entry_refuses(
    source_text: &str,
    entry_name: &str,
    include_core: bool,
    expected_fragment: &str,
) {
    let diagnostics = publish_additive_portable_for_entry(source_text, entry_name, include_core)
        .err()
        .unwrap_or_else(|| panic!("expected entry `{entry_name}` to be refused"));
    assert_diagnostics_contain(&diagnostics, expected_fragment);
}

fn assert_artifact_returns_true(artifact: &CanonicalTerminalArtifact) {
    assert_eq!(
        execute_sealed_psi_artifact(artifact),
        SealedPsiExecutionOutcome::Executed(
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Scalar(
                    terminal_interpreter::TerminalScalarValue::BooleanBits(
                        true,
                        semantic_vocabulary::BooleanWidth::BYTE,
                    )
                )
            )
        )
    );
}

fn assert_artifact_returns_unit(artifact: &CanonicalTerminalArtifact) {
    assert_eq!(
        execute_sealed_psi_artifact(artifact),
        SealedPsiExecutionOutcome::Executed(
            terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )
        )
    );
}

fn create_unique_temp_dir(prefix: &str) -> PathBuf {
    let unique_nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |duration| duration.as_nanos());
    let temp_dir = std::env::temp_dir().join(format!("{prefix}_{unique_nanos}"));
    std::fs::create_dir_all(&temp_dir).expect("create temp test directory");
    temp_dir
}

fn load_entry_request_with_library(
    entry_path: &std::path::Path,
    library_root: &std::path::Path,
) -> Result<SideTablePipelineRequest, Vec<diagnostics::Diagnostic>> {
    let import_roots = super::SideTableImportRoots::with_library_root(library_root);
    super::SideTablePipelineRequest::from_entry_file_with_imports(
        entry_path,
        &import_roots,
        &mut crate::CompileTimings::default(),
    )
}

#[test]
fn resource_rejections_identify_the_failed_obligation() {
    for (sample, reason) in [
        (
            "resources/indexed_element_mut_loan/invalid_local",
            "state `bump` receives `@mutable rooms[selected]` as mutable more than once (conflicting loans)",
        ),
        (
            "resources/guarded_line_loan/invalid_local",
            "state `receive` receives `@mutable line` as mutable more than once while local borrow `held` is still active",
        ),
        (
            "resources/placed_linear_field_refill/invalid_placed_second_take",
            "owned storage is used after its value was transferred or consumed",
        ),
        (
            "resources/shared_byte_view_rebinding/invalid_local",
            "requires mutable source access",
        ),
        (
            "resources/reference_arrival_handoff/invalid_local",
            "owned storage is used after its value was transferred or consumed",
        ),
        (
            "verification/erased_array_evidence/runtime_read",
            "runtime use of an erased binding",
        ),
        (
            "verification/predicate_array_copy/invalid_local",
            "domain `[u16; 4]::ZeroTail` requires `self[3] == 0`",
        ),
        (
            "verification/erased_reference_contract/invalid_local",
            "record.value == 7",
        ),
    ] {
        let path = format!("samples/spec/{sample}/main.omg");
        assert_sample_refuses(&path, reason);
    }
}

#[test]
fn erased_reference_observations_keep_field_order_and_runtime_slots() {
    let source = r#"
data Evidence { left: i32; right: i32; }
machine keep(record [erased]: @Evidence, runtime: i32, last [erased]: @i32) -> i32
requires record.left == 3
requires record.right == 5
requires $last == 7 { runtime }
public machine main() -> bool8 {
    let record: Evidence = Evidence { left: 3, right: 5 };
    let last: i32 = 7;
    keep(@record, 41, @last) == 41
}
"#;
    assert_main_returns_true(source);
    for (before, after, reason) in [
        ("left: 3", "left: 5", "record.left == 3"),
        ("right: 5", "right: 3", "record.right == 5"),
        ("last: i32 = 7", "last: i32 = 5", "last == 7"),
    ] {
        let invalid = source.replace(before, after);
        assert_pipeline_refuses(&invalid, reason);
    }
}

#[test]
fn source_obligations_keep_the_declaring_names() {
    for (case, expected) in [
        (
            "language/open_array_const_implementation",
            "cannot bind `Implementation` to conformance `Selected`",
        ),
        (
            "language/open_record_const_implementation",
            "expected a complete `Reading` implementation",
        ),
        ("language/projection_receiver_call", "bool8::Held"),
        ("verification/domain_predicate_call", "bool8::Held"),
    ] {
        let path = format!("samples/spec/{case}/invalid_local/main.omg");
        assert_sample_refuses(&path, expected);
    }
}

#[test]
fn guarded_bound_requires_a_disproved_crash_route() {
    let source = "
        const DENOMINATOR: u64 = 1u64;
        machine bound() -> u64 crashes? Trap DENOMINATOR == 0u64 {
            transition DENOMINATOR == 0u64 {
                true -> fail(),
                false -> (7u64 / DENOMINATOR)
            }
            machine fail() -> u64 crashes? Trap { crash Trap; }
        }
        machine main() -> u64 ensures result <= bound() { 7u64 }
    ";
    assert_pipeline_accepts(source);
    let unknown = "
        machine bound(value: u64) -> u64 crashes? Trap value == 0u64 { value }
        machine main(value: u64) -> u64 ensures result <= bound(value) { value }
    ";
    let Err(errors) = check_additive_pipeline(unknown) else {
        panic!("assumed an unknown guard false")
    };
    assert_diagnostics_contain(&errors, "call `bound` has no observation-free");
    assert_pipeline_refuses(
        &source.replace("= 1u64;", "= 0u64;"),
        "call `bound` has no observation-free",
    );
}

#[test]
fn lowering_violation_preserves_the_call_and_rule() {
    let source = "machine read() -> u64 { 1 } machine main() { read(); }";
    let errors = check_additive_pipeline(source)
        .err()
        .expect("an unused call result requires explicit discard");
    let [error] = errors.as_slice() else {
        panic!("{errors:?}");
    };
    assert_eq!(
        error.refusal_kind,
        Some(diagnostics::CheckingRefusalKind::RuleViolation.into())
    );
    assert_eq!(
        error.message,
        "use the returned value or explicitly discard it with `_ =`"
    );
    let span = error.source_span.expect("call site");
    assert_eq!(span.span.start, source.rfind("read()").unwrap());
    assert_pipeline_accepts(&source.replace("read();", "_ = read();"));
}

#[test]
fn cleanup_targets_the_resolved_machine_and_rejects_unknown_owners() {
    use syntax_trees::item::Item;
    let root = repo_root();
    let library = root.join("source/library");
    let fixture_path = root.join(
        "source-rust/subsystems/compiler/source-to-chi/tests/fixtures/cleanup/tier1/distinct_owner/main.omg",
    );
    let source = std::fs::read_to_string(&fixture_path).expect("read distinct_owner fixture");
    let import_roots = super::SideTableImportRoots::with_library_root(&library);
    let request = super::SideTablePipelineRequest::from_entry_file_with_imports(
        &fixture_path,
        &import_roots,
        &mut crate::CompileTimings::default(),
    )
    .expect("load fixture with imports");
    let program = super::resolve_to_side_table(request.resolution);
    assert!(program.is_ok(), "{:?}", program.side_table.refusals());
    let ticket = program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find_map(|handle| match program.ast.root_item(handle) {
            Item::Data(data) if data.name.as_str(&program.ast) == "Ticket" => Some(data),
            _ => None,
        })
        .expect("expected Ticket");
    assert!(
        ticket.access_policy.is_some(),
        "expected access policy on Ticket"
    );

    let check_with_imports = |name: &str, text: &str| {
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!("omega_distinct_owner_{name}_{unique}"));
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let entry = dir.join("main.omg");
        std::fs::write(&entry, text).expect("write temp entry");
        let req = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry,
            &import_roots,
            &mut crate::CompileTimings::default(),
        );
        let result = req.and_then(check_syntax_via_side_tables);
        let _ = std::fs::remove_dir_all(&dir);
        result
    };
    check_with_imports("valid", &source).expect("valid cleanup declaration");
    let wrong_owner = source.replace("callable(finish)", "callable(Unknown::finish)");
    assert!(check_with_imports("wrong_owner", &wrong_owner).is_err());
}

#[test]
fn exact_integer_field_cast_to_float_without_core_imports() {
    let source = r#"
        data Format { rate: u32; }
        machine convert(format: Format) -> f64 { format.rate as f64 }
        machine main() -> f64 { convert(Format { rate: 16777217 }) }
    "#;
    assert_portable_publishes(source, false);

    // 2^24 + 1 requires rounding to f32. A carrier cast must preserve the value.
    assert_portable_refuses(
        &source.replace("f64", "f32"),
        false,
        "exactly representable in f32",
    );
}

#[test]
fn exact_float_cast_to_integer_without_core_imports() {
    let source = r#"
        machine main() -> u32 {
            let value: f64 = 12.0;
            value as u32
        }
    "#;
    assert_portable_publishes(source, false);

    // A fraction can satisfy the conversion's range but still fail the cast.
    assert_portable_refuses(
        &source.replace("12.0", "12.75"),
        false,
        "exactly representable in the target integer",
    );
}

fn publish_additive_portable(
    source_text: &str,
    include_core: bool,
) -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    let (syntax, sources) = parse_fixture_raw(source_text);
    let request = if include_core {
        SideTablePipelineRequest::with_bundled_core(syntax, sources)?
    } else {
        let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        request
    };
    let produced = publish_syntax_via_side_tables(request)?;
    assert!(produced.source_selections().is_none());
    assert!(produced.evidence().is_some());
    produced.into_portable_publication().map_err(|error| {
        vec![diagnostics::Diagnostic::error(format!(
            "additive portable publication seal failed: {error:?}"
        ))]
    })
}

fn assert_sealed_psi_artifact(artifact: &CanonicalTerminalArtifact) {
    assert!(
        artifact.semantic_bytes().starts_with(b"PSITERM\0"),
        "published semantic bytes must begin with PSITERM\\0 magic"
    );
    assert!(
        !artifact.view().module().machines.is_empty(),
        "published module must contain at least one machine"
    );
    let container_bytes = artifact.to_bytes();
    let decoded = CanonicalTerminalArtifact::from_bytes(&container_bytes)
        .expect("sealed CanonicalTerminalArtifact bytes must round-trip cleanly");
    assert_eq!(decoded.semantic_bytes(), artifact.semantic_bytes());
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../..")
        .canonicalize()
        .expect("resolve repository root")
}

#[test]
fn mixed_signature_publishes_the_stored_types_in_wire_order() {
    let artifact = publish_sealed_portable(
        r#"
data Cell [copy] { value: u64; }
machine replace(slot: @mutable u64, next: u64, cell: Cell, flag: @bool8) -> Cell {
    $slot = match $flag { true -> next, false -> cell.value };
    cell
}
machine read(cell: Cell) -> u64 { cell.value }
machine main() {
    mutable value: u64 = 1;
    let flag: bool8 = true;
    let cell: Cell = replace(@mutable value, 7, Cell { value: 2 }, @flag);
    let observed: u64 = read(cell);
}
"#,
        false,
    );
    let view = artifact.view();
    let module = view.module();
    let machine = module
        .machines
        .iter()
        .find(|m| m.parameter_order.len() == 4)
        .unwrap();
    let declaration = machine.declaration.as_ref().unwrap();
    let storage = |index: usize| {
        module
            .structural_type(machine.structural_parameters[index].structural_type)
            .unwrap()
            .identity
    };
    let read = module
        .machines
        .iter()
        .find(|m| m.parameter_order.len() == 1)
        .unwrap();
    let scalar = read.declaration.as_ref().unwrap().result_type;
    assert_eq!(
        declaration.parameter_types,
        [storage(0), scalar, storage(1), storage(2)]
    );
    assert_eq!(declaration.result_type, storage(1));
}

#[test]
fn with_bundled_core_preloads_toolchain_indexing_declarations() {
    let source_text = "machine main() {}\n";
    let (syntax, sources) = parse_fixture_raw(source_text);
    let user_item_count = syntax.items.item_count();
    let request =
        SideTablePipelineRequest::with_bundled_core(syntax, sources).expect("preload bundled core");
    assert!(
        request.resolution.syntax.items.item_count() > user_item_count,
        "bundled core loading must append toolchain declarations into SyntaxTrees"
    );
    let sources = request
        .resolution
        .sources
        .as_ref()
        .expect("bundled core request retains SourceMap");
    assert!(
        sources.files().any(|file| {
            file.origin == source_admission::SourceOrigin::Toolchain
                && file.path.ends_with("collections/indexing.omg")
        }),
        "bundled core SourceMap must register core/collections/indexing.omg as Toolchain"
    );
    assert!(
        sources.files().any(|file| {
            file.origin == source_admission::SourceOrigin::Toolchain
                && file.path.ends_with("math/nat.omg")
        }),
        "bundled core SourceMap must register core/math/nat.omg as Toolchain"
    );
}

#[test]
fn publish_stage_retains_the_accepted_standalone_and_inspection_modules() {
    let source_text = "\
machine helper(value: u64) -> u64 {
    value +% 7
}

machine main() -> u64 {
    helper(35)
}
";
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_checked_instance(
            "standalone_driver_cutover/main.omg".into(),
            source_text,
            "standalone_driver_cutover".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let parsed = crate::ParsedStageSources::parse(Arc::new(sources), vec![source_id], Vec::new())
        .expect("parse standalone stage source");

    let stage_source = crate::StageSource {
        parsed: std::sync::Arc::new(parsed.clone()),
        product: crate::compile_product::ProductSourceInputs {
            reach_policy: Arc::new(
                semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default(),
            ),
            build_accounting: None,
            declaration_scope: None,
            build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: None,
            root_binding_requests: &[],
            policy: crate::compile_product::ProductPolicyInputs::default(),
            default_provider_selections: &[],
            native_bindings: crate::compile_product::NativeBindingInputs::default(),
            optimizations: PsiOptimizationSelections::default(),
            proof_index_expansion_terms: 0,
            automatic_discharge: crate::AutomaticDischargeMode::default(),
        },
    };

    let mut stats = FrontendStageStats::default();
    let mut timings = crate::CompileTimings::enabled();
    let (psi, completed) = crate::driver::publish_stage(
        stage_source,
        crate::compile_product::ProductEntry::BuildBindings,
        None,
        None,
        &mut timings,
        Some(&mut stats),
    )
    .expect("standalone stage source should publish");

    assert_sealed_psi_artifact(&psi);
    assert_eq!(
        terminal_codec::terminal_psi_identity(completed.summary.module()).unwrap(),
        psi.view().identity(),
    );
    assert_eq!(stats.syntax.root_item_count, 2);
    assert_eq!(stats.typed.machine_count, 2);
    assert!(stats.lowered_psi.machine_count >= 1);
    assert!(stats.baseline.is_some());

    // Named inspection entry (`ProductEntry::Inspection`) also routes through side tables.
    let inspect_stage = crate::StageSource {
        parsed: std::sync::Arc::new(parsed),
        product: crate::compile_product::ProductSourceInputs {
            reach_policy: Arc::new(
                semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default(),
            ),
            build_accounting: None,
            declaration_scope: None,
            build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
            targets: &[],
            realization_targets: &[],
            calling_targets: &[],
            subject: None,
            root_binding_requests: &[],
            policy: crate::compile_product::ProductPolicyInputs::default(),
            default_provider_selections: &[],
            native_bindings: crate::compile_product::NativeBindingInputs::default(),
            optimizations: PsiOptimizationSelections::default(),
            proof_index_expansion_terms: 0,
            automatic_discharge: crate::AutomaticDischargeMode::default(),
        },
    };
    let (inspected_psi, inspected_completed) = crate::driver::publish_stage(
        inspect_stage,
        crate::compile_product::ProductEntry::Inspection("helper"),
        None,
        None,
        &mut crate::CompileTimings::default(),
        None,
    )
    .expect("named standalone inspection entry should publish");
    assert_sealed_psi_artifact(&inspected_psi);
    assert_eq!(
        terminal_codec::terminal_psi_identity(inspected_completed.summary.module()).unwrap(),
        inspected_psi.view().identity(),
    );
}

#[test]
fn side_table_pipeline_settles_compile_time_constant_execution_requests() {
    let source_text = "\
machine compute_seed() -> u64 {
    20 +% 22
}

machine main() -> u64 {
    compute_seed()
}
";
    let (syntax, sources) = parse_fixture(source_text);
    let mut seed_request = SideTablePipelineRequest::from_syntax_trees(syntax.clone());
    seed_request.resolution.sources = Some(Arc::clone(&sources));
    let resolved_preview =
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(seed_request.resolution);
    let typed_preview =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_preview);
    let prepared_preview = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &typed_preview.ast,
        &typed_preview.dense_index,
        &typed_preview.resolved,
        &typed_preview.typed,
    );
    let compute_spec = prepared_preview
        .specs
        .iter()
        .enumerate()
        .find_map(|(index, spec)| {
            let handle = typed_preview
                .dense_index
                .items
                .handle_at(spec.declaration_index as usize)?;
            let machine = typed_preview.ast.root_item(handle).as_machine()?;
            (machine.name.as_str(&typed_preview.ast) == "compute_seed")
                .then(|| prepared_source::side_table::SpecId::from_zero_based(index))
        })
        .expect("compute_seed specialization exists");

    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax)
        .with_compile_time_requests(vec![
            crate::compile_time_invocations::side_table::SideTableExecutionRequest::Constant {
                symbol_id: 999,
                entry_specialization: compute_spec,
                scalar_arguments: Vec::new(),
                prerequisites: Vec::new(),
            },
        ]);
    request.resolution.sources = Some(sources);

    let checked = check_syntax_via_side_tables(request)
        .expect("side-table pipeline should settle compile-time request and pass Stage 06");
    assert!(
        checked.stats.prepared.constant_count >= 1,
        "settled compile-time constant must be installed into PreparedSideTable before Stage 05"
    );
}

fn collect_main_sample_directories(
    dir: &std::path::Path,
    repo_root: &std::path::Path,
    sample_directories: &mut Vec<(String, Vec<String>)>,
) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    let mut subdirs = Vec::new();
    let mut non_build_omgs = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            subdirs.push(path);
        } else if path.extension().and_then(|ext| ext.to_str()) == Some("omg") {
            let file_name = path.file_name().and_then(|name| name.to_str());
            if file_name != Some("build.omg") {
                non_build_omgs.push(path);
            }
        }
    }
    non_build_omgs.sort();
    if let Some(main_pos) = non_build_omgs
        .iter()
        .position(|path| path.file_name().and_then(|name| name.to_str()) == Some("main.omg"))
    {
        let main_path = non_build_omgs.remove(main_pos);
        if let Ok(main_rel) = main_path.strip_prefix(repo_root) {
            let main_rel_str = main_rel.to_string_lossy().replace('\\', "/");
            let mut files = Vec::with_capacity(1 + non_build_omgs.len());
            files.push(main_rel_str.clone());
            for sibling in non_build_omgs {
                if let Ok(rel) = sibling.strip_prefix(repo_root) {
                    files.push(rel.to_string_lossy().replace('\\', "/"));
                }
            }
            sample_directories.push((main_rel_str, files));
        }
    }
    subdirs.sort();
    for subdir in subdirs {
        collect_main_sample_directories(&subdir, repo_root, sample_directories);
    }
}

fn standalone_product_inputs() -> crate::compile_product::ProductSourceInputs<'static> {
    crate::compile_product::ProductSourceInputs {
        reach_policy: Arc::new(
            semantic_vocabulary::dependency_reach::ExecutionReachPolicy::default(),
        ),
        build_accounting: None,
        declaration_scope: None,
        build_host: semantic_vocabulary::source_selections::ProductTarget::LinuxX86_64,
        targets: &[],
        realization_targets: &[],
        calling_targets: &[],
        subject: None,
        root_binding_requests: &[],
        policy: crate::compile_product::ProductPolicyInputs::default(),
        default_provider_selections: &[],
        native_bindings: crate::compile_product::NativeBindingInputs::default(),
        optimizations: PsiOptimizationSelections::default(),
        proof_index_expansion_terms: 0,
        automatic_discharge: crate::AutomaticDischargeMode::default(),
    }
}

fn publish_sample_files_via_side_tables(
    root: &std::path::Path,
    rel_paths: &[String],
    product_inputs: &crate::compile_product::ProductSourceInputs<'_>,
) -> Result<crate::PublishedPsi, Vec<diagnostics::Diagnostic>> {
    let mut sources = crate::source_inputs::SourceMap::default();
    let mut roots = Vec::with_capacity(rel_paths.len());
    for rel_path in rel_paths {
        let source_text = std::fs::read_to_string(root.join(rel_path)).map_err(|error| {
            vec![diagnostics::Diagnostic::error(format!(
                "read sample {rel_path}: {error}"
            ))]
        })?;
        let source_id = sources
            .add_checked_instance(
                PathBuf::from(rel_path),
                source_text.as_str(),
                PathBuf::from("samples"),
                None,
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        roots.push(source_id);
    }
    let parsed = crate::ParsedStageSources::parse(Arc::new(sources), roots, Vec::new())?;
    crate::driver::publish_stage(
        crate::StageSource {
            parsed: std::sync::Arc::new(parsed),
            product: product_inputs.clone(),
        },
        crate::compile_product::ProductEntry::BuildBindings,
        None,
        None,
        &mut crate::CompileTimings::default(),
        None,
    )
    .map(|(psi, _)| psi)
}

fn classify_side_table_failure(diagnostics: &[diagnostics::Diagnostic]) -> String {
    let Some(first) = diagnostics.first() else {
        return "unknown (empty diagnostics)".to_owned();
    };
    let msg = first.message.as_str();
    if let Some(rest) = msg.strip_prefix("side-table resolution refused (") {
        let kind = rest.trim_end_matches(')');
        return format!("Stage 02 resolve: {kind}");
    }
    if let Some(rest) = msg.strip_prefix("side-table typing refused (") {
        let kind = rest.trim_end_matches(')');
        return format!("Stage 03 type: {kind}");
    }
    if first.stage == Some(diagnostics::DiagnosticStage::Preparation) {
        return format!("Stage 04 prepare: {msg}");
    }
    if first.stage == Some(diagnostics::DiagnosticStage::Lowering) {
        return format!("Stage 05 lower: {msg}");
    }
    if let Some(kind) = first.refusal_kind {
        if matches!(
            kind,
            diagnostics::RefusalKind::Publication(
                diagnostics::PublicationRefusalKind::AcceptedPublicationFailed
            )
        ) {
            let detail: String = msg.chars().take(120).collect();
            return format!("Stage 07 publish: {detail}");
        }
        return format!("Stage 06/01 ({kind:?})");
    }
    let summary: String = msg.chars().take(72).collect();
    format!("Other: {summary}")
}

fn sample_has_use_import(source_text: &str) -> bool {
    source_text.lines().any(|line| {
        let trimmed = line.trim_start();
        trimmed.starts_with("use ") || trimmed.starts_with("public use ")
    })
}

fn sample_is_negative_path(root: &std::path::Path, rel_path: &str) -> bool {
    let entry_path = root.join(rel_path);
    if let Some(dir) = entry_path.parent() {
        let sample_json = dir.join("sample.json");
        if let Ok(text) = std::fs::read_to_string(&sample_json) {
            return text.contains("\"intended-invalid\"")
                || text.contains("\"invalid-control\"")
                || text.contains("\"expected-incomplete\"");
        }
        for marker in [
            "expected.txt",
            "expected_error.txt",
            "expected_diagnostic.txt",
            "expected_native_error.txt",
        ] {
            if dir.join(marker).is_file() {
                return true;
            }
        }
    }
    false
}

fn publish_sample_entry_with_imports(
    root: &std::path::Path,
    main_rel_path: &str,
    library_root: &std::path::Path,
) -> Result<terminal_codec::CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    let entry_path = root.join(main_rel_path);
    let mut import_roots = super::SideTableImportRoots::with_library_root(library_root);
    if let Some(entry_dir) = entry_path.parent() {
        import_roots.register_build_manifest_paths(entry_dir);
    }
    let request = super::SideTablePipelineRequest::from_entry_file_with_imports(
        &entry_path,
        &import_roots,
        &mut crate::CompileTimings::default(),
    )?;
    let produced = publish_syntax_via_side_tables(request)?;
    produced.into_portable_publication().map_err(|error| {
        vec![diagnostics::Diagnostic::error(format!(
            "side-table portable publication seal failed: {error:?}"
        ))]
    })
}

#[test]
fn from_entry_file_with_imports_loads_sibling_and_bundled_library_modules() {
    let root = repo_root();
    let library_root = root.join("source/library");
    let temp_dir = create_unique_temp_dir("omega_side_table_imports");

    // Only the entry file is seeded. The imported guard must keep its
    // private callee reachable even though no arm body calls it.
    let helper_source = "\
machine has_offset(value: u64) -> bool8 { value != 0u64 }
public machine add_offset(value: u64) -> u64 {
    let outcome: u64 = match { has_offset(value) -> value +% 10, _ -> 10u64 }; outcome
}
";
    let main_source = "\
use helper.omg;
use {omega}/language/core/numeric/numeric_policy.omg;

public machine main() -> u64 {
    let x: u64 in |numeric_policy|::Wrapping = 32u64 as + |numeric_policy|::Wrapping;
    |helper|::add_offset(x as - |numeric_policy|::Wrapping)
}
";
    std::fs::write(temp_dir.join("helper.omg"), helper_source).expect("write helper.omg");
    let main_path = temp_dir.join("main.omg");
    std::fs::write(&main_path, main_source).expect("write main.omg");

    let import_roots = super::SideTableImportRoots::with_library_root(&library_root);
    let request = super::SideTablePipelineRequest::from_entry_file_with_imports(
        &main_path,
        &import_roots,
        &mut crate::CompileTimings::default(),
    )
    .expect("load entry file with sibling and bundled library imports");
    assert!(
        request.resolution.top_level_bindings.len() >= 3,
        "must wire sibling `helper`, bundled `numeric_policy`, and transitive `integer` top-level bindings"
    );
    let sources = request
        .resolution
        .sources
        .as_ref()
        .expect("import loader retains SourceMap");
    assert!(
        sources
            .files()
            .any(|file| file.path.ends_with("helper.omg")),
        "SourceMap must include sibling helper.omg"
    );
    assert!(
        sources.files().any(
            |file| file.origin == source_admission::SourceOrigin::Toolchain
                && file.path.ends_with("numeric_policy.omg")
        ),
        "SourceMap must include bundled numeric_policy.omg as Toolchain"
    );

    let produced = publish_syntax_via_side_tables(request)
        .expect("entry with sibling + bundled library imports must publish via side tables");
    let artifact = produced
        .into_portable_publication()
        .expect("seal imported program artifact");
    assert!(
        artifact.semantic_bytes().starts_with(b"PSITERM\0"),
        "published imported artifact must begin with PSITERM\\0 magic"
    );
    assert!(
        !artifact.view().module().machines.is_empty(),
        "published imported module must contain at least one machine"
    );

    let invalid = main_source.replace("as - |numeric_policy|::Wrapping", "as u64");
    std::fs::write(&main_path, invalid).expect("write invalid carrier cast");
    let request = super::SideTablePipelineRequest::from_entry_file_with_imports(
        &main_path,
        &import_roots,
        &mut crate::CompileTimings::default(),
    )
    .expect("load the same sibling and library imports");
    let Err(errors) = publish_syntax_via_side_tables(request) else {
        panic!("a carrier cast must not discard Wrapping");
    };
    assert_diagnostics_contain(
        &errors,
        "this cast names a carrier on a domain-qualified value",
    );

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn same_file_call_keeps_its_contract_across_distinct_same_named_data() {
    let directory = create_unique_temp_dir("omega_same_file_calls");
    let library = repo_root().join("source/library");
    std::fs::write(
        directory.join("main.omg"),
        "use helper.omg; public machine main() { _ = |helper|::read(); }",
    )
    .unwrap();
    std::fs::write(
        directory.join("storage.omg"),
        "public data Span [copy] { count: u64; }
         public data Row [copy] { span: Span; }",
    )
    .unwrap();
    // helper.Span -> storage.Row -> storage.Span is finite.
    let helper = "use storage.omg;
        data Span [copy] { row: |storage|::Row; }
        public machine read() -> u64 { measure(Span { .. }, 1u64) }
        machine measure(value: Span, limit: u64) -> u64
            requires limit > 0u64
        { value.row.span.count }";
    let publish = |source: &str| {
        std::fs::write(directory.join("helper.omg"), source).unwrap();
        publish_sample_entry_with_imports(&directory, "main.omg", &library)
    };
    let artifact = publish(helper).expect("a private machine with a finite parameter must publish");
    assert_sealed_psi_artifact(&artifact);
    for (source, expected) in [
        (
            helper.replace("measure(Span", "missing(Span"),
            "UndeclaredIdentifier",
        ),
        (
            helper.replace("1u64", "0u64"),
            "cannot prove requires contract for call measure",
        ),
    ] {
        let diagnostics = publish(&source).expect_err("invalid call must fail");
        assert_diagnostics_contain(&diagnostics, expected);
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn named_issuer_and_raw_identity_contract_twins() {
    let root = repo_root();
    let library = root.join("source/library");
    let domains = "source-rust/application/tests/fixtures/domains";
    let floats = "source-rust/subsystems/compiler/tests/fixtures/fact_transport/tier2";
    for path in [
        format!("{domains}/run/access_plan_issuer/main.omg"),
        format!("{floats}/float_identity_ok.omg"),
        "source-rust/application/tests/fixtures/contracts/pass/counted_quantity_partition/main.omg"
            .to_owned(),
    ] {
        let artifact =
            publish_additive_sample_entry_for_parity(&root, &path, &library, true, "main")
                .unwrap_or_else(|errors| panic!("{path}: {errors:?}"));
        assert_sealed_psi_artifact(&artifact);
        let outcome = execute_sealed_psi_artifact(&artifact);
        assert!(
            matches!(
                outcome,
                SealedPsiExecutionOutcome::Executed(
                    terminal_interpreter::TerminalExecutionStatus::Complete(_)
                )
            ),
            "{path}: {outcome:?}"
        );
    }
    for (path, obligation) in [
        (
            format!("{domains}/fail/access_plan_other_issuer/main.omg"),
            "not one of the domain's establishment routes",
        ),
        (
            format!("{floats}/float_signed_zeros_bad.omg"),
            "cannot prove ensures contract for exit",
        ),
        (
            format!("{floats}/float_eq_to_identity_bad.omg"),
            "cannot prove ensures contract for exit",
        ),
    ] {
        assert_sample_refuses(&path, obligation);
    }
}

#[test]
fn finite_service_ceiling_accepts_forwarded_imported_implementation() {
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/service_reach");
    let artifact = publish_sample_entry_with_imports(
        &fixtures,
        "pass/imported_implementation/main.omg",
        &repo_root().join("source/library"),
    )
    .expect("a forwarded implementation retains its concrete service reach");
    assert_sealed_psi_artifact(&artifact);
}

#[test]
fn excluded_allocation_cases_establish_only_the_guarded_payloads() {
    let source = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/data_layout/pass/excluded_allocation_cases/main.omg"
    ));
    check_additive_pipeline(source).expect("each remaining allocation is ready");
    for missing in ["first", "second"] {
        let guard = format!("{missing} in Allocation::Failed -> 0u64,");
        let unguarded = source.replace(&guard, "");
        assert_pipeline_refuses(&unguarded, "cannot prove selected case for payload access");
    }
}

#[test]
fn sum_case_membership_across_boolean_carriers_preserves_join_and_later_guards() {
    let source = r#"
public data Kind [copy] {
    case PureLiteral;
    case Regex;
    case Teddy;
}

public data Holder [copy] {
    kind: Kind;
    flag: bool8;
}

machine need_bounds(
    first: u64,
    second: u64
) -> u64
    requires first <= 10u64 && second <= 20u64
    reaches none
{
    first + second
}

machine need_pure(
    holder: @Holder
) -> u64
    requires holder.kind in Kind::PureLiteral
    reaches none
{
    1u64
}

machine need_either(
    flag_a: bool,
    flag_b: bool
) -> u64
    requires !flag_a || flag_b
    reaches none
{
    2u64
}

public machine test_unsized_bool_and_not_with_sum(
    first: u64,
    second: u64,
    holder: @Holder
) -> u64
    reaches none
{
    let eligible: bool8 = first <= 10u64 && second <= 20u64 && !(holder.kind in Kind::Teddy);
    let out: u64 = match !eligible {
        true -> 0u64,
        false -> need_bounds(first, second)
    };
    out
}

public machine test_bool1_and_unsized_after_sum_join(
    holder: @Holder,
    flag_a: bool,
    flag_b: bool,
    left_value: u64,
    right_value: u64
) -> u64
    reaches none
{
    let is_pure_bit: bool1 = holder.kind in Kind::PureLiteral;
    let first_choice: u64 = match is_pure_bit {
        true -> need_pure(holder) +| left_value,
        false -> right_value
    };
    let second_choice: u64 = match (holder.kind in Kind::PureLiteral) && holder.flag {
        true -> need_pure(holder) +| first_choice,
        false -> first_choice
    };
    let out: u64 = match !flag_a || flag_b {
        true -> need_either(flag_a, flag_b) +| second_choice,
        false -> 0u64
    };
    out
}

public machine main() -> u64
    reaches none
{
    let holder: Holder = Holder { kind: Kind::PureLiteral, flag: true };
    test_unsized_bool_and_not_with_sum(5u64, 6u64, @holder)
        +| test_bool1_and_unsized_after_sum_join(@holder, false, true, 3u64, 4u64)
}
"#;
    check_additive_pipeline(source).expect(
        "sum-case membership across bool, bool1, and bool8 must preserve join and guard facts",
    );

    // Negative twin 1: dropping the upper bound on `second` at the caller must still be refused.
    let unguarded_bounds = source.replace(
        "first <= 10u64 && second <= 20u64 && !(holder.kind in Kind::Teddy)",
        "first <= 10u64 && !(holder.kind in Kind::Teddy)",
    );
    assert_pipeline_refuses(
        &unguarded_bounds,
        "cannot prove requires contract for call need_bounds",
    );

    // Negative twin 2: calling `need_pure` on the false arm of a `bool1` membership test must be refused.
    let inverted_pure = source.replace(
        "true -> need_pure(holder) +| left_value,\n        false -> right_value",
        "true -> left_value,\n        false -> need_pure(holder) +| right_value",
    );
    assert_pipeline_refuses(
        &inverted_pure,
        "cannot prove requires contract for call need_pure",
    );
}

#[test]
fn owned_sum_field_preserves_guarded_claims_until_dispatch() {
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/data_layout");
    let artifact = publish_sample_entry_with_imports(
        &fixtures,
        "pass/owned_sum_field/main.omg",
        &repo_root().join("source/library"),
    )
    .expect("moving a whole field preserves its alternative payload claims");
    assert_sealed_psi_artifact(&artifact);
}

#[test]
fn nested_records_with_the_same_local_name_are_not_recursive() {
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/data_layout");
    let artifact = publish_sample_entry_with_imports(
        &fixtures,
        "pass/distinct_nested_names/main.omg",
        &repo_root().join("source/library"),
    )
    .expect("outer Span contains inner Packet, not a recursive use of outer Span");
    assert_sealed_psi_artifact(&artifact);
}

#[test]
fn layout_queries_publish_through_a_transparent_record_alias() {
    let source = r#"
        data Pair [copy] { first: u64; second: u64; }
        data Storage = Pair;
        public machine main() -> u64 {
            size_of::<Storage>() +% align_of::<Storage>()
        }
    "#;
    assert_portable_publishes(source, false);
}

#[test]
fn fixed_layout_recasts_require_writable_backing_and_exact_size() {
    let source = r#"
        public machine main() {
            mutable words: [u32; 3] = [11u32, 23u32, 37u32];
            let bytes: @mutable [u8; 4] = @mutable words[1..2] as @mutable [u8; 4];
            bytes[0] = 0u8;
        }
    "#;
    assert_pipeline_accepts(source);
    for (from, to) in [
        ("mutable words:", "let words:"),
        ("@mutable words[", "@words["),
        ("1..2", "1..3"),
        ("1..2", "3..4"),
        ("1..2", "2..1"),
    ] {
        assert!(
            check_additive_pipeline(&source.replace(from, to)).is_err(),
            "{to}"
        );
    }
}

#[test]
fn fixed_layout_same_element_window_checks_the_measured_extent() {
    let source = r#"
        machine read_window(bytes: @[u8; 512], offset: u64) -> u8
        requires offset <= 480u64 {
            let window: @[u8; 32] = @bytes[offset..(offset + 32u64)] as @[u8; 32];
            window[31u64]
        }
    "#;
    assert_pipeline_accepts(source);
    for (from, to) in [
        ("+ 32u64", "+ 31u64"),
        ("480u64", "481u64"),
        ("as @[u8; 32]", "as @mutable [u8; 32]"),
    ] {
        assert!(
            check_additive_pipeline(&source.replace(from, to)).is_err(),
            "a window with {to} must be refused"
        );
    }
}

#[test]
fn fixed_layout_window_requires_the_payload_guard_before_lending() {
    let source = r#"
        data Packet [copy] requires self.count >= 42u32 { count: u32; }
        machine consume(packet: @Packet) -> u32 { packet.count }
        machine read_count(words: @mutable [u32; 3]) -> u32 {
            let view: @mutable Packet = @mutable words[1..2] as @mutable Packet;
            transition view.count >= 42u32 {
                true -> consume(@$view),
                false -> 0u32
            }
        }
    "#;
    assert_pipeline_accepts(source);
    for guard in ["true", "view.count >= 41u32"] {
        let unchecked = source.replace("view.count >= 42u32", guard);
        assert_pipeline_refuses(&unchecked, "unestablished recast target");
    }
}

#[test]
fn fixed_layout_field_casts_report_the_declared_predicate() {
    for (carrier, predicate, required, valid, invalid) in [
        (
            "u64",
            "self >= 42u64 && self <= 42u64",
            "self >= 42 && self <= 42",
            "42u64",
            "41u64",
        ),
        (
            "u3",
            "self >= 5u3 && self <= 7u3",
            "self >= 5 && self <= 7",
            "5u3",
            "4u3",
        ),
    ] {
        let program = |literal: &str| {
            format!(
                r#"
            public domain {carrier}::Delivered requires {predicate};
            data Payload [copy] {{ field: {carrier} in Delivered; }}
            machine make() -> Payload {{
                mutable value: Payload;
                value.field = {literal} as +Delivered;
                value
            }}
        "#
            )
        };
        assert_pipeline_accepts(&program(valid));
        let Err(errors) = check_additive_pipeline(&program(invalid)) else {
            panic!("accepted {invalid} in {carrier}::Delivered");
        };
        let obligation = format!("domain `{carrier}::Delivered` requires `{required}`");
        assert_diagnostics_contain(&errors, &obligation);
    }
}

#[test]
fn layout_storage_preserves_nested_copy_permission() {
    let root = repo_root();
    let library = root.join("source/library");
    let fixtures =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/layout_storage");
    let artifact = publish_sample_entry_with_imports(&fixtures, "pass/copy/main.omg", &library)
        .expect("a copyable timestamp stays copyable under a fixed layout");
    assert_sealed_psi_artifact(&artifact);

    for case in ["affine", "lookalike"] {
        let path = format!("refuse/{case}/main.omg");
        let Err(errors) = publish_sample_entry_with_imports(&fixtures, &path, &library) else {
            panic!("a copyable parent must not erase {case} ownership");
        };
        assert_diagnostics_contain(
            &errors,
            "parent type permissions erase a nested ownership obligation",
        );
    }
}

#[test]
fn qualified_result_refinement_preserves_the_exact_parent_issuer() {
    let root = repo_root();
    let library = root.join("source/library");
    let fixtures = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/fixtures/domains/qualified_result");
    let publish = |case| publish_sample_entry_with_imports(&fixtures, case, &library);
    let artifact = publish("issued/main.omg").expect("a checked parent can be refined");
    assert_sealed_psi_artifact(&artifact);
    let Err(errors) = publish("unissued/main.omg") else {
        panic!("a child cannot bypass its parent issuer");
    };
    let refusal = "this cast adds `Ticket::Issued` in a machine that is not one of the domain's establishment routes";
    assert_diagnostics_contain(&errors, refusal);
}

#[test]
fn partition_transfers_the_residual_before_returning_the_detached_owner() {
    assert_sample_publishes("samples/spec/resources/borrowed_content_partition/main.omg");
}

#[test]
fn ordinary_parent_conformer_remains_callable_through_its_declared_requirement() {
    assert_sample_publishes(
        "samples/spec/build/generic_calling_policy/controls/ordinary_parent_owner/main.omg",
    );
}

#[test]
fn direct_boundary_conformer_call_names_the_required_slot() {
    let Err(errors) =
        publish_sample("samples/spec/build/selected_provider_issuance/invalid_local/main.omg")
    else {
        panic!("an ordinary call cannot establish selected issuance");
    };
    assert!(
        errors.iter().any(|error| {
            error
                .message
                .contains("a boundary conformer is callable only through its provider slot")
                && error.message.contains("InitialSupply::acquire")
                && error.message.contains("InitialSupplyProvider::acquire")
        }),
        "{errors:?}"
    );
}

#[test]
fn access_policy_contract_publication() {
    for case in [
        "domain_erasure_established",
        "domain_grant_erasure",
        "established_by_domains",
        "content_interval_adjacency",
        "content_interval_adjacency/local",
        "generic_content_transfer/local",
        "finite_family_owned_field/local",
        "may_write_computed_receiver/local",
        "progress_selector/local",
        "progress_selector/callable_parameter",
        "progress_selector/inherited",
        "scalar_boundary_parameter/local",
        "scalar_domain_call_guarantee/local",
        "shared_qualification_erasure/local",
        "structural_issuer_forwarding/local",
    ] {
        let path = format!("samples/spec/language/{case}/main.omg");
        assert_sample_publishes(&path);
    }
}

#[test]
fn access_policy_contract_refusals() {
    let termination = "termination contract does not cover that exact subject";
    for (case, obligation) in [
        (
            "content_interval_adjacency/invalid_local",
            "interval pieces overlap or leave an unproved gap",
        ),
        (
            "generic_content_transfer/invalid_local",
            "content equation needs a proof",
        ),
        (
            "finite_family_owned_field/invalid_local",
            "cannot prove ensures contract for exit",
        ),
        (
            "may_write_computed_receiver/invalid_local",
            "cannot prove index is within length 4",
        ),
        ("progress_selector/invalid_local", termination),
        ("progress_selector/invalid_callable_parameter", termination),
        ("progress_selector/invalid_inherited", termination),
        (
            "scalar_boundary_parameter/invalid_local",
            "cannot prove requires contract for call issue",
        ),
        (
            "scalar_domain_call_guarantee/invalid_local",
            "cannot prove the value of this cast is in the domain",
        ),
        (
            "shared_qualification_erasure/invalid_local",
            "not one of the domain's establishment routes",
        ),
        (
            "structural_issuer_forwarding/invalid_local",
            "not one of the domain's establishment routes",
        ),
    ] {
        let path = format!("samples/spec/language/{case}/main.omg");
        assert_sample_refuses(&path, obligation);
    }
}

#[test]
fn empty_issuer_plan_refuses_source_establishment() {
    assert_sample_refuses(
        "source-rust/subsystems/compiler/source-to-chi/tests/fixtures/access/refuse/empty_issuers/main.omg",
        "access policy permits no source issuer",
    );
}

#[test]
fn access_policy_contract_rejects_unadmitted_access_views() {
    let root = repo_root();
    let library = root.join("source/library");
    let sample = std::fs::read_to_string(
        root.join("samples/spec/language/may_write_computed_receiver/local/main.omg"),
    )
    .unwrap();
    let directory = std::env::temp_dir().join(format!("omega_policy_views_{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let entry = directory.join("main.omg");
    for (before, after, reason) in [
        (
            "write: true",
            "write: false",
            "access policy does not authorize a write",
        ),
        (
            "offset: 0",
            "offset: 8",
            "unsettled fixed layout or access plan",
        ),
    ] {
        let changed = sample.replacen(before, after, 1);
        assert_ne!(changed, sample);
        std::fs::write(&entry, changed).unwrap();
        let result = publish_sample_entry_with_imports(&directory, "main.omg", &library);
        std::fs::remove_file(&entry).unwrap();
        let Err(errors) = result else {
            panic!("published an unauthorized view with {after}")
        };
        assert_diagnostics_contain(&errors, reason);
    }
    std::fs::remove_dir(&directory).unwrap();
}

#[test]
fn external_access_view_read_and_write_twins() {
    let root = repo_root();
    let library = root.join("source/library");
    for sample_dir in [
        "samples/spec/resources/device_access_mmio/valid",
        "samples/spec/build/installed_entry_storage",
        "samples/spec/build/installed_entry_storage/local",
    ] {
        let result =
            publish_sample_entry_with_imports(&root.join(sample_dir), "main.omg", &library);
        assert!(
            result.is_ok(),
            "expected {sample_dir} to publish cleanly, got {result:?}"
        );
    }
    for (sample_dir, expected_fragment) in [
        (
            "samples/spec/resources/device_access_mmio/invalid",
            "field `command` is not readable under its access policy",
        ),
        (
            "samples/spec/build/installed_entry_storage/invalid_local",
            "cannot prove requires contract",
        ),
    ] {
        let Err(errors) =
            publish_sample_entry_with_imports(&root.join(sample_dir), "main.omg", &library)
        else {
            panic!("expected {sample_dir} to be rejected");
        };
        assert_diagnostics_contain(&errors, expected_fragment);
    }
}

#[test]
fn stored_mutable_slice_loan_twins() {
    let root = repo_root();
    let library = root.join("source/library");
    let valid_dir = root.join("samples/spec/resources/captured_window_slot_retirement/local");
    let valid_result = publish_sample_entry_with_imports(&valid_dir, "main.omg", &library);
    assert!(
        valid_result.is_ok(),
        "expected captured_window_slot_retirement/local to publish cleanly, got {valid_result:?}"
    );
    let invalid_dir =
        root.join("samples/spec/resources/captured_window_slot_retirement/invalid_local");
    let Err(errors) = publish_sample_entry_with_imports(&invalid_dir, "main.omg", &library) else {
        panic!("expected captured_window_slot_retirement/invalid_local to be rejected");
    };
    assert_diagnostics_contain(&errors, "while local borrow `windows` is still active");
}

#[test]
fn negative_standalone_samples_fail_closed_soundness_audit() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();

    // Negative standalone samples that MUST always be refused by the additive side-table pipeline.
    let required_refused = [
        "samples/spec/language/alias_fact_transfer/invalid_local/main.omg",
        "samples/spec/language/blocking_ceiling/invalid_ceiling/main.omg",
        "samples/spec/language/blocking_ceiling/transparent_refinement/invalid_selection/main.omg",
        "samples/spec/language/bounded_products/invalid_local/main.omg",
        "samples/spec/language/bounded_scalar_sums/invalid_local/main.omg",
        "samples/spec/language/closed_integer_bound/invalid_local/main.omg",
        "samples/spec/language/domain_carrier_identity/invalid_local/main.omg",
        "samples/spec/language/runtime_index_application/invalid_local/main.omg",
        "samples/spec/language/scoped_scalar_initializer/invalid_local/main.omg",
        "samples/spec/language/selected_scalar_initializer/invalid_local/main.omg",
    ];
    for rel_path in required_refused {
        let result =
            publish_sample_files_via_side_tables(&root, &[rel_path.to_owned()], &product_inputs);
        assert!(
            result.is_err(),
            "negative sample `{rel_path}` must fail closed through the additive side-table pipeline"
        );
    }

    // Valid `crashes? Trap` runtime-trap sample (must compile cleanly; traps at runtime).
    let runtime_trap_sample = "samples/spec/language/float_comparison_route/invalid_local/main.omg";
    let trap_psi = publish_sample_files_via_side_tables(
        &root,
        &[runtime_trap_sample.to_owned()],
        &product_inputs,
    )
    .expect(
        "valid runtime-trap sample `float_comparison_route/invalid_local/main.omg` must compile",
    );
    assert_sealed_psi_artifact(&trap_psi);
}

#[test]
fn standalone_publication_observes_declaration_usage_and_import_advisories() {
    let source_text = "\
machine used_helper(value: u64) -> u64 {
    value +% 1
}

machine unused_helper(value: u64) -> u64 {
    value +% 2
}

machine main() -> u64 {
    used_helper(41)
}
";
    let mut sources = crate::source_inputs::SourceMap::default();
    let source_id = sources
        .add_checked_instance(
            "usage_side_table/main.omg".into(),
            source_text,
            "usage_side_table".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let parsed = crate::ParsedStageSources::parse(Arc::new(sources), vec![source_id], Vec::new())
        .expect("parse standalone source for usage advisories");

    let stage_source = crate::StageSource {
        parsed: std::sync::Arc::new(parsed.clone()),
        product: standalone_product_inputs(),
    };
    let mut usage = crate::DeclarationUsageAdvisories::default();
    let (psi, completed) = crate::driver::publish_stage(
        stage_source,
        crate::compile_product::ProductEntry::BuildBindings,
        None,
        Some(&mut usage),
        &mut crate::CompileTimings::default(),
        None,
    )
    .expect("standalone source with declaration_usage should publish");
    assert_sealed_psi_artifact(&psi);
    assert_eq!(
        terminal_codec::terminal_psi_identity(completed.summary.module()).unwrap(),
        psi.view().identity(),
    );
    let diagnostics = usage.warnings();
    assert_diagnostics_contain(&diagnostics, "`unused_helper`");
    assert!(
        !diagnostics
            .iter()
            .any(|diag| diag.message.contains("`used_helper`") || diag.message.contains("`main`")),
        "side-table declaration usage must not flag used_helper or main: {diagnostics:?}"
    );

    // Verify FileImportAdvisories::observe_build_from_side_tables operates without TypedTrees.
    let syntax = parsed.syntax.clone().into_trees();
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(
        syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax),
    );
    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    let mut import_advisories = crate::FileImportAdvisories::default();
    import_advisories.observe_build_from_side_tables(
        &parsed,
        &typed.ast,
        &typed.dense_index,
        &prepared,
    );
    assert!(import_advisories.warnings().is_empty());
}

#[test]
fn product_driver_observes_ungranted_and_granted_boundary_claim_advisories() {
    let build_text = "machine build() {}\n";
    let product_text = "\
boundary machine claimed_axiom(value: u64) -> u64
    ensures result == value;

boundary machine plain_boundary(value: u64) -> u64;

boundary machine operational_boundary() reaches none;

machine main() -> u64 {
    0
}
";
    let mut sources = crate::source_inputs::SourceMap::default();
    let build_id = sources
        .add_checked_instance(
            "claim_advisory/build.omg".into(),
            build_text,
            "claim_advisory".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    let product_id = sources
        .add_checked_instance(
            "claim_advisory/main.omg".into(),
            product_text,
            "claim_advisory".into(),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let parsed =
        crate::ParsedStageSources::parse(Arc::new(sources), vec![build_id, product_id], Vec::new())
            .expect("parse sources for boundary claim advisory test");

    // Negative twin: without a Build grant, both `claimed_axiom` and result-bearing
    // `plain_boundary` emit standing unproved-axiom warnings, while a resultless
    // non-claiming boundary (`operational_boundary`) does not.
    let mut ungranted_usage = crate::DeclarationUsageAdvisories::default();
    let _ = crate::driver::publish_stage(
        crate::StageSource {
            parsed: std::sync::Arc::new(parsed.clone()),
            product: standalone_product_inputs(),
        },
        crate::compile_product::ProductEntry::BuildBindings,
        None,
        Some(&mut ungranted_usage),
        &mut crate::CompileTimings::default(),
        None,
    )
    .expect("ungranted own-package boundary claim should publish with a standing warning");
    let ungranted_warnings = ungranted_usage.warnings();
    assert_diagnostics_contain(&ungranted_warnings, "boundary claim `claimed_axiom`");
    assert_diagnostics_contain(&ungranted_warnings, "boundary claim `plain_boundary`");
    assert!(
        !ungranted_warnings.iter().any(|diag| diag
            .message
            .contains("boundary claim `operational_boundary`")),
        "resultless boundary without ensures must not emit a boundary claim warning: {ungranted_warnings:?}"
    );

    // Positive twin: once Build grants `BoundaryAcceptance` for `claimed_axiom`,
    // the product driver suppresses the standing boundary-claim warning.
    let build_file = parsed
        .files
        .get(build_id)
        .expect("build source present")
        .clone();
    let grant_span = source_text::SourceSpan::new(build_id, source_text::Span::new(8, 13));
    let grant_request = Arc::new(crate::declaration_selection::ProductDeclarationRequest {
        operation: crate::declaration_selection::BuildOperation::BoundaryAcceptance,
        operands: vec![crate::declaration_selection::ProductDeclarationOperand {
            path: Box::from("claimed_axiom"),
            source_span: grant_span,
            application: None,
        }]
        .into(),
        source_span: grant_span,
    });
    let declared = [grant_request.clone()];
    let executed = [crate::declaration_selection::ExecutedProductSelection {
        request: grant_request,
        test_group: None,
        static_environment: None,
        target: None,
        selecting_machine: Some(grant_span),
        composition: None,
    }];
    let activation = source_admission::RetainedDeclaration::from_source_occurrence(
        build_file,
        grant_span.span,
        symbols::SymbolKind::Machine,
    );
    let mut granted_product = standalone_product_inputs();
    granted_product.policy.activation = Some(&activation);
    granted_product.policy.declared = &declared;
    granted_product.policy.executed = &executed;

    let mut granted_usage = crate::DeclarationUsageAdvisories::default();
    let _ = crate::driver::publish_stage(
        crate::StageSource {
            parsed: std::sync::Arc::new(parsed),
            product: granted_product,
        },
        crate::compile_product::ProductEntry::BuildBindings,
        None,
        Some(&mut granted_usage),
        &mut crate::CompileTimings::default(),
        None,
    )
    .expect("Build-granted boundary claim should publish cleanly");
    let granted_warnings = granted_usage.warnings();
    assert!(
        !granted_warnings
            .iter()
            .any(|diag| diag.message.contains("boundary claim `claimed_axiom`")),
        "granted claimed_axiom must not emit a boundary claim warning: {granted_warnings:?}"
    );
}

#[test]
fn overloaded_boundary_and_sum_payload_qualification_foreign_identity_fixes() {
    let root = repo_root();
    let library_root = root.join("source/library");

    let positive_samples = [
        "samples/programs/basics/temperature_convert/main.omg",
        "samples/programs/arithmetic/fibonacci_golden/main.omg",
        "samples/programs/arithmetic/sensor_min_max/main.omg",
        "samples/programs/interpreters/token_interpreter/main.omg",
        "samples/programs/interpreters/stack_vm/main.omg",
        "samples/programs/systems/event_log/main.omg",
        "samples/programs/scientific/powder_diffraction_indexing/main.omg",
        "samples/programs/scientific/ordinary_kriging/main.omg",
        "samples/programs/scientific/molecular_pair_distribution/main.omg",
        "samples/programs/scientific/laminate_stiffness_response/main.omg",
        "samples/programs/scientific/operating_envelope/main.omg",
        "samples/programs/scientific/layered_particle_settling/main.omg",
        "samples/programs/rendering/bouncing_ball_2d/main.omg",
    ];
    for sample in positive_samples {
        let artifact = publish_sample(sample).unwrap_or_else(|diags| {
            let details: Vec<&str> = diags.iter().map(|d| d.message.as_str()).collect();
            panic!(
                "positive sample `{sample}` must publish cleanly, got: {} ({})",
                classify_side_table_failure(&diags),
                details.join(" | ")
            )
        });
        assert!(
            artifact.semantic_bytes().starts_with(b"PSITERM\0"),
            "{sample} must seal canonical PSITERM"
        );
    }

    // Fail-closed negative twin: calling `I32::from_f64` with an undeclared policy
    // (`Wrapping` instead of `Saturating`/`Trapping`) must still be refused.
    let temp_dir = create_unique_temp_dir("omega_foreign_id_neg");
    let invalid_source = "\
use {omega}/language/core/float/float_operations.omg;
use {omega}/language/core/numeric/numeric_policy.omg;

machine main() -> i32 {
    let bad: i32 in |numeric_policy|::Wrapping = |float_operations|::I32::from_f64(3.5);
    bad as - |numeric_policy|::Wrapping
}
";
    let invalid_path = temp_dir.join("main.omg");
    std::fs::write(&invalid_path, invalid_source).expect("write negative twin");
    let neg_result = load_entry_request_with_library(&invalid_path, &library_root)
        .and_then(publish_syntax_via_side_tables);
    let _ = std::fs::remove_dir_all(&temp_dir);
    assert!(
        neg_result.is_err(),
        "undeclared `I32::from_f64` policy overload (`Wrapping`) must fail closed"
    );
}

#[test]
fn zero_omitted_literals_nested_policy_arrays_and_float_casts_foreign_identity_fixes() {
    let root = repo_root();
    let library_root = root.join("source/library");

    let positive_samples = [
        "samples/programs/text/parse_number/main.omg",
        "samples/programs/text/text_padding/main.omg",
    ];
    for sample in positive_samples {
        let artifact = publish_sample(sample).unwrap_or_else(|diags| {
            let details: Vec<&str> = diags.iter().map(|d| d.message.as_str()).collect();
            panic!(
                "positive sample `{sample}` must publish cleanly, got: {} ({})",
                classify_side_table_failure(&diags),
                details.join(" | ")
            )
        });
        assert!(
            artifact.semantic_bytes().starts_with(b"PSITERM\0"),
            "{sample} must seal canonical PSITERM"
        );
    }

    // Positive nested fixed-array literal (`[[u32; 2]; 2]` with unsuffixed inner literals).
    let nested_array_source = "\
data Grid { cells: [[u32; 2]; 2]; }
machine main() -> u32 {
    mutable grid: Grid;
    grid.cells = [[1, 2], [3, 4]];
    grid.cells[1][1]
}
";
    assert_portable_publishes(nested_array_source, false);

    // Positive integer-to-float cast (`u8 as f64`) with imported `float_operations.omg`
    // (must retain `F64::from_u8` boundary without an explicit call).
    let temp_dir = create_unique_temp_dir("omega_float_cast_pos");
    let float_cast_source = "\
use {omega}/language/core/float/float_operations.omg;

machine main() -> f64 {
    let byte: u8 = 48;
    (byte as f64) + 2.0
}
";
    let float_cast_path = temp_dir.join("main.omg");
    std::fs::write(&float_cast_path, float_cast_source).expect("write float cast test");
    let float_cast_result = load_entry_request_with_library(&float_cast_path, &library_root)
        .and_then(publish_syntax_via_side_tables);
    let _ = std::fs::remove_dir_all(&temp_dir);
    let float_cast_artifact = float_cast_result
        .expect("`u8 as f64` with imported `float_operations.omg` must lower via F64::from_u8")
        .into_portable_publication()
        .expect("seal float cast portable artifact");
    assert!(
        float_cast_artifact
            .semantic_bytes()
            .starts_with(b"PSITERM\0"),
        "float cast artifact must seal canonical PSITERM"
    );

    // Fail-closed negative twin: omitting a record field without `..` must still be refused.
    let invalid_source = "\
data Pair { first: u64; second: u64; }
machine main() -> u64 {
    let pair: Pair = Pair { first: 1 };
    pair.first
}
";
    assert_portable_fails(invalid_source, false);
}

fn assert_main_returns_true(source: &str) {
    use terminal_interpreter::{
        TerminalExecutionResult, TerminalExecutionStatus, TerminalScalarValue,
    };
    let artifact =
        publish_additive_portable_for_entry(source, "main", false).expect("publish checked main");
    assert_eq!(
        execute_sealed_psi_artifact(&artifact),
        SealedPsiExecutionOutcome::Executed(TerminalExecutionStatus::Complete(
            TerminalExecutionResult::Scalar(TerminalScalarValue::BooleanBits(
                true,
                semantic_vocabulary::BooleanWidth::BYTE
            ))
        ))
    );
}

#[test]
fn boolean_integer_casts_evaluate_the_operand_once() {
    assert_main_returns_true(
        "
        machine take(flag: @mutable bool8) -> bool8 {
            let old: bool8 = $flag;
            $flag = !old;
            old
        }
        machine main() -> bool8 {
            mutable flag: bool8 = false;
            let first: i8 = take(@mutable flag) as i8;
            let second: u64 = take(@mutable flag) as u64;
            let pair_ok: bool8 = first == 0i8 && second == 1u64 && !flag;
            let zero: i8 = (take(@mutable flag) && false) as i8;
            let after_and: bool8 = flag;
            let one: u64 = (take(@mutable flag) || true) as u64;
            pair_ok && zero == 0i8 && after_and && one == 1u64 && !flag && (true as u1) == 1u1
        }
        ",
    );
}

#[test]
fn record_cleanup_checks_only_the_selected_sum_payload_and_all_its_siblings() {
    let source =
        include_str!("../../tests/fixtures/nested_case_disposition/run/active_payload/main.omg");
    let artifact = assert_entry_publishes(source, "main", false);
    assert_artifact_returns_unit(&artifact);

    let skipped = source.replace(
        "Outcome::Issued { ticket } -> consume(move ticket)",
        "Outcome::Issued { .. } -> 0",
    );
    let sibling = source
        .replace("priority: u64;", "other: Ticket;")
        .replace("priority: 1", "other: Ticket { number: 1 }")
        .replace("priority: 2", "other: Ticket { number: 2 }");
    for unconsumed in [skipped, sibling] {
        assert_pipeline_refuses(&unconsumed, "a linear value is still held");
    }
}

#[test]
fn local_matches_on_borrowed_sum_fields_preserve_access_and_backing() {
    assert_main_returns_true(
        "
        data Row [copy] { value: u8; }
        data Reply [copy] {
            case Empty;
            case Value(item: Row);
        }
        data Cell [copy] { reply: Reply; }
        machine read(cell: @Cell) -> u8 {
            let value: u8 = match @cell.reply {
                Reply::Empty -> 0u8,
                Reply::Value { item } -> item.value
            };
            value
        }
        machine write(cell: @mutable Cell) -> bool8 {
            let changed: bool8 = match @mutable cell.reply {
                Reply::Empty -> false,
                Reply::Value { item } -> {
                    item.value = 7u8;
                    true
                }
            };
            changed
        }
        machine main() -> bool8 {
            mutable cell: Cell = Cell { reply: Reply::Value { item: Row { value: 3u8 } } };
            let before: u8 = read(@cell);
            let ok: bool8 = write(@mutable cell);
            before == 3u8 && ok && read(@cell) == 7u8
        }
        ",
    );
}

#[test]
fn typed_local_match_preserves_applied_nullary_cases() {
    let source = "
        data Reply<T> { case Failed; case Ok(value: T); }
        machine choose(flag: bool8) -> Reply<u8> {
            let out: Reply<u8> = match flag {
                true -> Reply::<u8>::Failed,
                false -> Reply::<u8>::Ok { value: 7u8 }
            };
            out
        }
        machine read(reply: Reply<u8>) -> u8 {
            transition reply {
                Reply::Failed -> 0u8,
                Reply::Ok { value } -> value
            }
        }
        machine main() -> bool8 {
            read(choose(true)) == 0u8 && read(choose(false)) == 7u8
        }
    ";
    assert_main_returns_true(source);

    let invalid = source.replace("Reply::<u8>::Failed", "Reply::<u16>::Failed");
    let errors = check_additive_pipeline(&invalid)
        .err()
        .expect("the nullary case must have the exact destination application");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("TypeMismatch")
                && error.message.contains("Reply<u8>")
                && error.message.contains("Reply<u16>")),
        "{errors:?}"
    );
}

#[test]
fn nested_match_preserves_applied_nullary_cases_through_block_tails() {
    assert_main_returns_true(
        "
        data Reply<T> { case Failed; case Ok(value: T); }
        machine choose(ready: bool8, flag: bool8) -> Reply<u8> {
            let out: Reply<u8> = match {
                ready -> {
                    match flag {
                        true -> Reply::<u8>::Ok { value: 7u8 },
                        false -> Reply::<u8>::Failed
                    }
                },
                _ -> Reply::<u8>::Ok { value: 1u8 }
            };
            out
        }
        machine read(reply: Reply<u8>) -> u8 {
            transition reply {
                Reply::Failed -> 0u8,
                Reply::Ok { value } -> value
            }
        }
        machine main() -> bool8 {
            read(choose(true, false)) == 0u8 && read(choose(true, true)) == 7u8
                && read(choose(false, false)) == 1u8
        }
        ",
    );
}

#[test]
fn stored_sum_dispatch_requires_the_selected_case_to_belong_to_the_referent() {
    let source = include_str!("../../tests/fixtures/sum_pattern_owner/run/borrowed/main.omg");
    let artifact = assert_entry_publishes(source, "main", false);
    assert_artifact_returns_unit(&artifact);
    for (pattern, wrong_owner, case) in [
        ("Status::Ready ->", "Result::Ready ->", "Result::Ready"),
        (
            "Status::<u64>::Error { code }",
            "Result::<u64>::Error { code }",
            "Result::Error",
        ),
    ] {
        let mismatched = source.replace(pattern, wrong_owner);
        let errors = check_additive_pipeline(&mismatched)
            .err()
            .expect("a case with the same name on another sum must be rejected");
        let start = mismatched.find(wrong_owner).unwrap();
        assert!(
            errors.iter().any(|error| {
                error.message.contains(case)
                    && error.message.contains("does not belong to `Status<u64>`")
                    && error
                        .source_span
                        .is_some_and(|location| location.span.start == start)
            }),
            "{errors:?}"
        );
    }
}

#[test]
fn saved_match_reads_the_sum_behind_a_stored_reference() {
    let source = r#"
data Packet [copy] {
    case Empty;
    case Payload(value: u64);
}

data Envelope<'a> { packet: @'a Packet; }
machine read<'a>(view: @Envelope<'a>) -> u64
    reaches none
{
    transition view.packet {
        Packet::Payload { value } -> value,
        _ -> 0
    }
}

machine main() -> bool8 {
    let first: Packet = Packet::Payload { value: 27 };
    let second: Packet = Packet::Empty;
    let left: Envelope = Envelope { packet: @first };
    let right: Envelope = Envelope { packet: @second };
    read(@left) == 27 && read(@right) == 0
}
"#;
    assert_main_returns_true(source);
    let invalid = source.replace("Payload { value }", "Payload { missing as value }");
    assert_entry_refuses(&invalid, "main", false, "has no field `missing`");
}

#[test]
fn nested_matches_keep_each_saved_payload_on_its_selected_case() {
    assert_main_returns_true(
        "
        data Pair [copy] { left: u64; right: u64; }
        data Node [copy] { case Single(item: u64); case Double(item: Pair); }
        machine choose(x: Node, y: Node) -> bool8 {
            let outcome: bool8 = match x {
                Node::Double { item as pair } ->
                    match y {
                        Node::Single { item as number } -> pair.left == number,
                        _ -> false
                    },
                _ -> false
            };
            outcome
        }
        machine main() -> bool8 {
            choose(Node::Double { item: Pair { left: 7, right: 10 } }, Node::Single { item: 7 })
        }
    ",
    );
}

#[test]
fn resource_cast_erases_only_the_displayed_reference_membership() {
    let root = repo_root();
    let library = root.join("source/library");
    let publish = |path: &str| {
        publish_sample_entry_with_imports(
            &root,
            &format!("samples/spec/resources/non_owning_reference_erasure/{path}main.omg"),
            &library,
        )
    };
    for path in ["", "local/"] {
        let artifact = publish(path).unwrap_or_else(|errors| panic!("{path}: {errors:?}"));
        assert_sealed_psi_artifact(&artifact);
    }
    let errors = publish("invalid_local/").expect_err("erasure cannot issue a second domain");
    assert!(
        errors.iter().any(
            |error| error.message.contains("this cast adds `Storage::Reissued`")
                && error
                    .message
                    .contains("its input has no retained membership to forward")
        ),
        "{errors:?}"
    );
}

#[test]
fn resource_callable_selection_retains_the_declared_suspension_bound() {
    let source = "
data Callback = machine(value: u64) -> u64 suspends? reaches none;
public machine selected(value: u64) -> u64 suspends? reaches none { value }
machine main() -> bool8 suspends? {
    let callback: Callback = selected;
    let observed: u64 = suspends? invoke callback(42u64);
    observed == 42u64
}
";
    for (program, suspends) in [
        (source.to_owned(), true),
        (
            source.replace("u64 suspends? reaches none {", "u64 reaches none {"),
            false,
        ),
    ] {
        let artifact = assert_entry_publishes(&program, "main", false);
        let module = artifact.view().module();
        let operation = module
            .operations()
            .find(|operation| operation.kind.callable_invocation().is_some())
            .expect("runtime callable invocation");
        let call = operation.kind.callable_invocation().unwrap();
        assert!(
            module
                .execution
                .callables
                .contract(call.contract)
                .unwrap()
                .envelope
                .suspends
        );
        assert_eq!(operation.suspension_crossing.is_some(), suspends);
        if suspends {
            let mut damaged = module.clone();
            damaged.execution.suspension_call_sites[0].frontier_commitment = [0; 32];
            assert!(terminal_codec::admit_psi_publication(&damaged).is_err());
        }
        assert_eq!(
            module.execution.suspension_call_sites.len(),
            usize::from(suspends)
        );
    }
}

#[test]
fn runtime_callable_rejects_same_named_machine_and_allows_non_callable_local() {
    let source = include_str!("../../tests/fixtures/runtime_callable/run/shared_name/main.omg");
    assert_main_returns_true(source);

    // Parameter of callable type colliding with same-file `machine encode` must fail closed.
    let colliding_parameter = source
        .replace("operation: Transform", "encode: Transform")
        .replace("invoke operation(value)", "invoke encode(value)");
    assert_entry_refuses(
        &colliding_parameter,
        "main",
        false,
        "collides with a visible machine",
    );

    // Local of callable type colliding with same-file `machine encode` must fail closed.
    let colliding_local = source.replace(
        "    invoke operation(value)",
        "    let encode: Transform = operation;\n    invoke encode(value)",
    );
    assert_entry_refuses(
        &colliding_local,
        "main",
        false,
        "collides with a visible machine",
    );

    // Non-callable local sharing a name with same-file `machine value` stays valid, even beside `value(n)`.
    let non_callable_local = "
data Span { base: u64; length: u64; }
machine value(n: u64) -> u64 reaches none { n +% 1u64 }
machine length(span: @Span) -> u64 reaches none { span.length }
machine add_current(n: u64, value: u64) -> u64 reaches none { value +% value(n) }
machine measure(whole: Span) -> u64 reaches none {
    let expected: u64 = length(@whole);
    let { base, length } = move whole;
    base +% length +% expected
}
machine invoke(x: u64) -> u64 reaches none { x +% 1u64 }
machine main() -> bool8 {
    add_current(9u64, 32u64) == 42u64
        && measure(Span { base: 2u64, length: 5u64 }) == 12u64
        && invoke(41u64) == 42u64
}
";
    assert_main_returns_true(non_callable_local);

    // Runtime machine values in locals, fields, arrays, parenthesized call results,
    // nested invoke, transition arms, and static `const` callables work cleanly.
    let invoke_forms = "
data Unary = machine(x: u64) -> u64 reaches none;
data Factory = machine() -> Unary reaches none;
data Ops { step: Unary; }
machine inc(x: u64) -> u64 reaches none { x +% 1u64 }
machine get_inc() -> Unary reaches none { inc }
machine apply_static<const Step: Unary>(x: u64) -> u64 reaches none { Step(x) }
machine run_forms(cb: Unary, ops: @Ops, table: @[Unary; 2], flag: bool8) -> u64 reaches none {
    let a: u64 = invoke cb(1u64);
    let b: u64 = invoke ops.step(a);
    let c: u64 = invoke table[0](b);
    let d: u64 = invoke (get_inc())(c);
    let maker: Factory = get_inc;
    let e: u64 = invoke (invoke maker())(d);
    let f: u64 = apply_static::<inc>(e);
    transition flag {
        true -> invoke cb(f),
        false -> done(f)
    }
    machine done(v: u64) -> u64 reaches none { v }
}
machine main() -> bool8 {
    let ops: Ops = Ops { step: inc };
    let table: [Unary; 2] = [inc, inc];
    run_forms(inc, @ops, @table, true) == 8u64
}
";
    assert_main_returns_true(invoke_forms);

    // Calling a runtime callable without `invoke` must fail closed (local, field, array, call result).
    for (label, invalid, expected_msg) in [
        (
            "bare local callable",
            source.replace("invoke operation(value)", "operation(value)"),
            "must be called with `invoke`",
        ),
        (
            "bare field callable",
            invoke_forms.replace("invoke ops.step(a)", "ops.step(a)"),
            "must be called with `invoke`",
        ),
        (
            "bare indexed callable",
            invoke_forms.replace("invoke table[0](b)", "table[0](b)"),
            "must be called with `invoke`",
        ),
        (
            "bare returned callable",
            invoke_forms.replace("invoke (get_inc())(c)", "(get_inc())(c)"),
            "must be called with `invoke`",
        ),
        (
            "invoke on static machine",
            invoke_forms.replace(
                "run_forms(inc, @ops, @table, true)",
                "invoke run_forms(inc, @ops, @table, true)",
            ),
            "`invoke` requires a runtime machine value",
        ),
        (
            "invoke on static const callable",
            invoke_forms.replace("Step(x)", "invoke Step(x)"),
            "`invoke` requires a runtime machine value",
        ),
        (
            "colliding nested machine callable local",
            "
data Unary = machine(x: u64) -> u64 reaches none;
machine inc(x: u64) -> u64 reaches none { x +% 1u64 }
machine outer() -> u64 reaches none {
    let helper: Unary = inc;
    invoke helper(1u64)
    machine helper(x: u64) -> u64 reaches none { x }
}
machine main() -> bool8 { outer() == 2u64 }
"
            .to_owned(),
            "collides with a visible machine",
        ),
        (
            "colliding destructured callable field",
            "
data Unary = machine(x: u64) -> u64 reaches none;
data Holder { read: Unary; }
machine read(x: u64) -> u64 reaches none { x +% 1u64 }
machine run(h: Holder) -> u64 reaches none {
    let { read } = move h;
    invoke read(1u64)
}
machine main() -> bool8 { run(Holder { read: read }) == 2u64 }
"
            .to_owned(),
            "collides with a visible machine",
        ),
        (
            "colliding borrowed callable local",
            "
data Unary = machine(x: u64) -> u64 reaches none;
machine inc(x: u64) -> u64 reaches none { x +% 1u64 }
machine run(f: @Unary) -> u64 reaches none {
    let inc: @Unary = f;
    let _copy: Unary = $inc;
    0u64
}
machine main() -> bool8 { let f: Unary = inc; run(@f) == 0u64 }
"
            .to_owned(),
            "collides with a visible machine",
        ),
    ] {
        let errors = publish_additive_portable_for_entry(&invalid, "main", false)
            .expect_err(&format!("{label} must be rejected"));
        assert_diagnostics_contain(&errors, expected_msg);
    }
}

#[test]
fn selected_call_reports_authored_requires_after_splitting_conjunctions() {
    let source =
        include_str!("../../tests/fixtures/runtime_callable/run/contract_clauses/main.omg");
    assert_main_returns_true(source);
    for (arguments, clause) in [
        ("61u64, 40u64", 1),
        ("60u64, 39u64", 2),
        ("60u64, 41u64", 2),
    ] {
        let invalid = source.replace("60u64, 40u64", arguments);
        let errors = publish_additive_portable_for_entry(&invalid, "main", false)
            .expect_err("both bounds on each operand must be checked");
        let message = format!("cannot prove requires clause {clause} of the called machine");
        assert_diagnostics_contain(&errors, &message);
    }
}

#[test]
fn public_forwarder_infers_only_the_invoked_callback() {
    let source = include_str!("../../tests/fixtures/runtime_callable/run/public_forward/main.omg");
    assert_main_returns_true(source);
    let omitted = source.replace("invokes first", "");
    assert_ne!(source, omitted);
    assert_main_returns_true(&omitted);
    let wrong = source.replace("invokes first", "invokes second");
    assert_entry_refuses(&wrong, "main", false, "synchronous invocation");
}

#[test]
fn transition_result_rejects_a_unit_arm_in_a_value_machine() {
    let source = include_str!("../../tests/fixtures/transition_result/run/scalar/main.omg");
    assert_main_returns_true(source);
    let invalid = source.replace("true -> 2u64", "true -> {}");
    assert_entry_refuses(&invalid, "main", false, "cannot return unit");
}

#[test]
fn indexed_record_slice_extent_satisfies_the_callee_contract() {
    let source =
        include_str!("../../tests/fixtures/boolean_match/run/indexed_slice_extent/main.omg");
    assert_pipeline_accepts(source);
    let nonzero_cursor = source.replace("@mutable out[..count], 0)", "@mutable out[..count], 1)");
    assert_pipeline_refuses(
        &nonzero_cursor,
        "requires contract for call inspect from probe",
    );
    let unmatched_length = source.replace("@mutable out[..count]", "@mutable out[..]");
    assert_pipeline_refuses(
        &unmatched_length,
        "requires contract for call inspect from probe",
    );
}

#[test]
fn indexed_record_guard_identifies_the_same_nested_field() {
    let source = include_str!("../../tests/fixtures/boolean_match/run/nested_index/main.omg");
    assert_pipeline_accepts(source);
    let other_field = source.replace(
        "values[nodes[node.child].slot]",
        "values[nodes[node.child].child]",
    );
    assert_pipeline_refuses(&other_field, "cannot prove storage index bounds");
}

#[test]
fn indexed_record_remaining_capacity_bounds_the_exact_sum() {
    let source = include_str!("../../tests/fixtures/boolean_match/run/indexed_capacity/main.omg");
    let borrowed = source.replace("span: Span = spans", "span: @Span = @spans");
    for program in [source, borrowed.as_str()] {
        assert_pipeline_accepts(program);
        let unchecked = program.replace("span.count > bytes.length - span.start -> 0,", "");
        assert_pipeline_refuses(&unchecked, "may overflow");
    }
}

#[test]
fn indexed_record_widened_field_and_conditional_slice_preserve_bounds() {
    let widened_guard = r#"
public data Item [copy] {
    slot: u32;
}

public machine probe(items: @[Item], cursor: u64, data: @[u64]) -> u64
    requires cursor > 0
    requires cursor <= items.length
    reaches none
{
    let item: Item = items[cursor - 1];
    let slot: u64 = item.slot as u64;
    let value: u64 = match slot == 0 || slot > data.length {
        true -> 0,
        false -> data[slot - 1]
    };
    value
}
"#;
    assert_pipeline_accepts(widened_guard);
    let missing_nonzero = widened_guard.replace("slot == 0 || ", "");
    assert_pipeline_refuses(&missing_nonzero, "may overflow");

    let conditional_slice = r#"
public data Item [copy] {
    start: u64;
    count: u64;
}

public machine probe(items: @[Item], cursor: u64, data: @[u64]) -> u64
    requires cursor > 0
    requires cursor <= items.length
    reaches none
{
    let item: Item = items[cursor - 1];
    let first: u64 = item.start;
    let count: u64 = item.count;
    let value: u64 = match {
        count != 0 && (first > data.length || count > data.length - first) -> 0,
        _ -> {
            let view: @[u64] = match count == 0 {
                true -> @data[..0],
                false -> @data[first..first + count]
            };
            view.length
        }
    };
    value
}
"#;
    assert_pipeline_accepts(conditional_slice);
    let missing_capacity = conditional_slice.replace(" || count > data.length - first", "");
    assert_pipeline_refuses(&missing_capacity, "may overflow");

    // Constant-indexed borrowed element field read inside a short-circuit `&&`
    // chain must keep its `StructuralRead` form across join arrival checks
    // (rather than converting to `IntegerField` on a slice view).
    let constant_indexed_borrow_chain = r#"
public data Entry [copy] {
    start: u64;
    count: u64;
}

machine require_bound(limit: u64) -> bool8
    requires limit <= 65534u64
    reaches none
{
    true
}

public machine probe(entries: @[Entry], limit: u64) -> bool8
    requires entries.length >= 1u64
    reaches none
{
    let entry: @Entry = @entries[0u64];
    let valid: bool8 = limit <= 65534u64 && entry.count == 1u64;
    let outcome: bool8 = match !valid {
        true -> false,
        false -> require_bound(limit)
    };
    outcome
}
"#;
    assert_pipeline_accepts(constant_indexed_borrow_chain);
    let constant_indexed_wrong_arm = constant_indexed_borrow_chain.replace(
        "true -> false,\n        false -> require_bound(limit)",
        "true -> require_bound(limit),\n        false -> false",
    );
    assert_pipeline_refuses(
        &constant_indexed_wrong_arm,
        "requires contract for call require_bound from probe",
    );

    // Computed-index `StructuralRead` inside a guarded branch of a tail-recursive
    // machine must transport through loop-invariant parameter equalities and
    // match the canonical `StructuralRead` equation on join arrival checks.
    let recursive_computed_index = r#"
public data Route [copy] {
    target_block: u64;
}

public machine walk_routes(
    start: u64,
    end: u64,
    targets: @[u32],
    routes: @[Route],
    cursor: u64,
    branch: bool8
) -> bool8
    requires start <= cursor && cursor <= end && end <= 1000u64
    terminates by end - cursor
    reaches none
{
    let outcome: bool8 = match cursor < end {
        false -> true,
        true -> {
            let edge: u64 = (cursor - start) * 2u64;
            match {
                !branch -> walk_routes(start, end, targets, routes, cursor + 1u64, branch),
                edge >= targets.length || (targets[edge] as u64) >= routes.length -> false,
                branch && (edge + 1u64 >= targets.length || (targets[edge + 1u64] as u64) >= routes.length) -> false,
                _ -> {
                    let first: u64 = routes[targets[edge] as u64].target_block;
                    let second: u64 = match branch {
                        true -> routes[targets[edge + 1u64] as u64].target_block,
                        false -> 0u64
                    };
                    first == second
                }
            }
        }
    };
    outcome
}
"#;
    assert_pipeline_accepts(recursive_computed_index);
    let missing_second_route_guard =
        recursive_computed_index.replace(" || (targets[edge + 1u64] as u64) >= routes.length", "");
    assert_pipeline_refuses(
        &missing_second_route_guard,
        "cannot prove index is within length",
    );

    // Adjacent computed-index reads (`units[position]` and `units[next]` with
    // `next = position + 1`) must not create a `Value -> StructuralRead -> Value`
    // rewrite cycle in linear order transport when proving exact arithmetic.
    let surrogate_pair_exact_arithmetic = r#"
public machine decode_pair(units: @[u16], position: u64) -> u32
    requires position < units.length
    reaches none
{
    let first: u32 = units[position] as u32;
    let next: u64 = position + 1u64;
    let outcome: u32 = match first >= 55296u32 && first <= 56319u32 && next < units.length {
        true -> {
            let second: u32 = units[next] as u32;
            match second >= 56320u32 && second <= 57343u32 {
                true -> 65536u32 + (first - 55296u32) * 1024u32 + (second - 56320u32),
                false -> 0u32
            }
        },
        false -> 0u32
    };
    outcome
}
"#;
    assert_pipeline_accepts(surrogate_pair_exact_arithmetic);
    let missing_second_lower_bound =
        surrogate_pair_exact_arithmetic.replace("second >= 56320u32 && ", "");
    assert_pipeline_refuses(&missing_second_lower_bound, "may overflow");
}

#[test]
fn disjunctive_guard_preserves_indexed_record_bounds_on_fallthrough() {
    let source = include_str!("../../tests/fixtures/boolean_match/run/disjunctive_guard/main.omg");
    let transition = source
        .replace("let size: u64 = match", "transition")
        .replace("};\n    size", "}");
    let extracted_local = source
        .replace(
            "    let size: u64 = match {\n        span.first >= span.start || span.start >= span.stop || span.stop > bytes.length -> 0,",
            "    let skip: bool8 = span.first >= span.start || span.start >= span.stop || span.stop > bytes.length;\n    let size: u64 = match {\n        skip -> 0,",
        );
    let extracted_transition = extracted_local
        .replace("let size: u64 = match", "transition")
        .replace("};\n    size", "}");
    let extracted_subject_match = extracted_local.replace(
        "match {\n        skip -> 0,\n        _ -> read(bytes, span.stop)",
        "match skip {\n        true -> 0,\n        false -> read(bytes, span.stop)",
    );
    let extracted_negated = extracted_local
        .replace(
            "    let size: u64 = match {\n        skip -> 0,\n        _ -> read(bytes, span.stop)",
            "    let keep: bool8 = !skip;\n    let size: u64 = match {\n        keep -> read(bytes, span.stop),\n        _ -> 0",
        );

    for program in [
        source,
        transition.as_str(),
        extracted_local.as_str(),
        extracted_transition.as_str(),
    ] {
        assert_pipeline_accepts(program);
        let unchecked = program.replace(" || span.stop > bytes.length", "");
        assert_pipeline_refuses(&unchecked, "requires contract for call read from probe");
        let equality_only =
            program.replace("span.stop > bytes.length", "span.stop == bytes.length");
        assert_pipeline_refuses(&equality_only, "requires contract for call read from probe");
        let wrong_edge = program.replace(
            "-> 0,\n        _ -> read(bytes, span.stop)",
            "-> read(bytes, span.stop),\n        _ -> 0",
        );
        assert_pipeline_refuses(&wrong_edge, "requires contract for call read from probe");
    }

    assert_pipeline_accepts(&extracted_subject_match);
    assert_pipeline_accepts(&extracted_negated);

    // Conjunction stored in an immutable Boolean local proves bounds on the true arm
    // and refuses reading on the false arm or missing the upper-bound comparison.
    let conjunction_local = extracted_local
        .replace(
            "let skip: bool8 = span.first >= span.start || span.start >= span.stop || span.stop > bytes.length;",
            "let valid: bool8 = span.first < span.start && span.start < span.stop && span.stop <= bytes.length;",
        )
        .replace(
            "skip -> 0,\n        _ -> read(bytes, span.stop)",
            "valid -> read(bytes, span.stop),\n        _ -> 0",
        );
    assert_pipeline_accepts(&conjunction_local);
    let conjunction_wrong_edge = conjunction_local.replace(
        "valid -> read(bytes, span.stop),\n        _ -> 0",
        "valid -> 0,\n        _ -> read(bytes, span.stop)",
    );
    assert_pipeline_refuses(
        &conjunction_wrong_edge,
        "requires contract for call read from probe",
    );

    // Mutating an unrelated field keeps the bound; mutating the observed field,
    // overwriting the observed record, or mutating the record through a call
    // between evaluating `skip` and branching must refuse.
    let unrelated_field_write = extracted_local
        .replace(
            "let span: Span = spans[position.index];",
            "mutable span: Span = spans[position.index];",
        )
        .replace(
            "    let size: u64 = match {",
            "    span.first = 0;\n    let size: u64 = match {",
        );
    assert_pipeline_accepts(&unrelated_field_write);

    let mutated_observed_field = extracted_local
        .replace(
            "let span: Span = spans[position.index];",
            "mutable span: Span = spans[position.index];",
        )
        .replace(
            "    let size: u64 = match {",
            "    span.stop = 999;\n    let size: u64 = match {",
        );
    assert_pipeline_refuses(
        &mutated_observed_field,
        "requires contract for call read from probe",
    );

    let overwritten_observed_record = extracted_local
        .replace(
            "requires position.index < spans.length",
            "requires position.index < spans.length\n    requires 0 < spans.length",
        )
        .replace(
            "let span: Span = spans[position.index];",
            "mutable span: Span = spans[position.index];",
        )
        .replace(
            "    let size: u64 = match {",
            "    span = spans[0];\n    let size: u64 = match {",
        );
    assert_pipeline_refuses(
        &overwritten_observed_record,
        "requires contract for call read from probe",
    );

    let call_mutated_record = extracted_local
        .replace(
            "machine read(",
            "machine clobber(target: @mutable Span) reaches none { target.stop = 999; }\n\nmachine read(",
        )
        .replace(
            "let span: Span = spans[position.index];",
            "mutable span: Span = spans[position.index];",
        )
        .replace(
            "    let size: u64 = match {",
            "    clobber(@mutable span);\n    let size: u64 = match {",
        );
    assert_pipeline_refuses(
        &call_mutated_record,
        "requires contract for call read from probe",
    );
}

#[test]
fn boolean_value_match_requires_complementary_unguarded_patterns() {
    let source = include_str!("../../tests/fixtures/boolean_match/run/wrapping_subject/main.omg");
    let pair = "true -> true,\n        false -> false,";
    assert!(source.contains(pair));
    assert_main_returns_true(source);
    assert_main_returns_true(&source.replace(pair, "false -> false, true -> true,"));

    for incomplete in [
        "true -> true,",
        "true -> true, true -> false,",
        "true if raw == 1u64 -> true, false -> false,",
        "true -> true, false if raw == 1u64 -> false,",
    ] {
        assert_entry_refuses(
            &source.replace(pair, incomplete),
            "main",
            false,
            "last guard covers",
        );
    }
}

#[test]
fn match_joins_only_normally_returning_arms() {
    let source = include_str!("../../tests/fixtures/matches/run/never_arm/main.omg");
    assert_main_returns_true(source);
    assert_main_returns_true(&source.replace("Empty", "Never"));
    assert_main_returns_true(&source.replace("-> stop()", "-> { stop() }"));

    // An inhabited result still has to match, even when the callee always crashes.
    for name in ["Empty", "Never"] {
        let invalid = source.replace(" requires false", "").replace("Empty", name);
        assert_entry_refuses(&invalid, "main", false, "TypeMismatch");
    }
}

#[test]
fn a_match_payload_can_restore_vacant_storage_only_once() {
    let source = include_str!("../../tests/fixtures/matches/run/owned_payload/main.omg");
    assert_main_returns_true(source);
    let invalid = source
        .replace(
            "machine restore",
            "machine take(first: Item, second: Item) -> Item { first }\nmachine restore",
        )
        .replace(
            "Outcome::Kept { item } -> item",
            "Outcome::Kept { item } -> take(item, item)",
        );
    assert_entry_refuses(
        &invalid,
        "main",
        false,
        "owned storage is used after its value was transferred or consumed",
    );
}

#[test]
fn a_match_payload_reborrows_stored_exclusive_access() {
    let source = include_str!("../../tests/fixtures/matches/run/stored_loan/main.omg");
    assert_main_returns_true(source);
    let invalid = source
        .replace(
            "cell: @mutable Cell",
            "cell: @mutable Cell, other: @mutable Cell",
        )
        .replace("store(active.body)", "store(active.body, active.body)");
    assert_entry_refuses(&invalid, "main", false, "as mutable more than once");
}

#[test]
fn recursive_dispatch_keeps_the_case_only_for_the_selected_element() {
    let source = "
data Part [copy] { code: u64; }
data Choice [copy] { case Empty; case Found(value: Part); }
data Table { items: [Choice; 2]; }
machine selected(table: @mutable Table, index: u64) -> bool8
    terminates by index
{
    let accepted: bool8 = match index > 0u64 && index <= table.items.length {
        false -> false,
        true -> match table.items[index - 1u64] {
            Choice::Found { value } -> {
                let read: u64 = value.code;
                read == 7u64
            },
            _ -> false
        }
    };
    transition {
        index == 0u64 || index > table.items.length -> true,
        accepted -> selected(table, index - 1u64),
        _ -> false
    }
}
machine main() -> bool8 {
    mutable table: Table = Table { items: [Choice::Found { value: Part { code: 7u64 } }, Choice::Empty] };
    selected(@mutable table, 1u64)
}
";
    assert_main_returns_true(source);
    for invalid in [
        source.replace("value.code", "table.items[1u64].value.code"),
        source.replace(
            "let read:",
            "table.items[index - 1u64] = Choice::Empty; let read:",
        ),
    ] {
        assert_entry_refuses(&invalid, "main", false, "cannot prove selected case");
    }
}

#[test]
fn payload_bindings_read_the_selected_call_and_index() {
    let source = "
data Choice [copy] { case Empty; case Found(value: u64); }
machine choose() -> Choice { Choice::Found { value: 7u64 } }
machine selected(items: @[Choice], index: u64) -> bool8 {
    let outcome: bool8 = match index < items.length {
        false -> false,
        true -> {
            match items[index] {
                Choice::Found { value } -> value == 7u64,
                _ -> false
            }
        }
    };
    outcome
}
machine main() -> bool8 {
    let items: [Choice; 1] = [choose()];
    let outcome: bool8 = match choose() {
        Choice::Found { value } -> value == 7u64 && selected(@items[..], 0u64),
        _ -> false
    };
    outcome
}
";
    assert_main_returns_true(source);
}

#[test]
fn shared_slices_of_constant_arrays_keep_their_backing() {
    let source = r#"
const NAME: [u8; 2] = "ab";
machine starts_with(bytes: @[u8], expected: u8) -> bool8 {
    bytes.length > 0u64 && bytes[0u64] == expected
}
machine main() -> bool8 {
    starts_with(@NAME[..], 97u8) && starts_with(@NAME[1u64..], 98u8)
}
"#;
    assert_main_returns_true(source);
    for range in ["..", "1u64.."] {
        let exclusive = format!(
            r#"
const NAME: [u8; 2] = "ab";
machine overwrite(bytes: @mutable [u8]) {{
    match bytes.length > 0u64 {{ true -> {{ bytes[0u64] = 0u8; }}, _ -> {{}} }};
}}
machine main() {{ overwrite(@mutable NAME[{range}]); }}
"#
        );
        assert_entry_refuses(&exclusive, "main", false, "writable backing storage");
    }
}

#[test]
fn qualified_record_array_keeps_issued_elements_through_a_stored_borrow() {
    let root = repo_root();
    let library = root.join("source/library");
    let family = "samples/spec/resources/linear_owner_borrowed_projection";
    let _artifact =
        publish_sample_entry_with_imports(&root, &format!("{family}/local/main.omg"), &library)
            .expect("the stored array reference preserves issued element memberships");
    let errors = publish_sample_entry_with_imports(
        &root,
        &format!("{family}/invalid_local/main.omg"),
        &library,
    )
    .expect_err("the owner still holds an exclusive borrow");
    assert_diagnostics_contain(&errors, "while local borrow");
}

#[test]
fn returned_mutable_slice_preserves_extent_across_a_local_write() {
    let root = repo_root();
    let library = root.join("source/library");
    let family = "samples/spec/resources/mutable_slice_element_write_bound";
    let _artifact =
        publish_sample_entry_with_imports(&root, &format!("{family}/local/main.omg"), &library)
            .expect("writing index one preserves the two-element lower bound");
    let errors = publish_sample_entry_with_imports(
        &root,
        &format!("{family}/invalid_local/main.omg"),
        &library,
    )
    .expect_err("the lower bound does not cover index two");
    assert_diagnostics_contain(&errors, "cannot prove storage index bounds");
}

#[test]
fn writes_through_fixed_windows_preserve_parent_slice_length() {
    let source = include_str!("../../tests/fixtures/slices/run/window_writes/main.omg");
    assert_main_returns_true(source);
    assert_main_returns_true(&source.replace("fill(first);", "first[0u64] = 5u8;"));
    assert_main_returns_true(&source.replace("fill(first);", "$first = [5u8, 6u8];"));

    let outside = source.replace("bytes[2u64..4u64]", "bytes[3u64..5u64]");
    assert_pipeline_refuses(&outside, "cannot prove subslice range");
}

#[test]
fn writing_a_window_invalidates_the_previous_element_value() {
    use diagnostics::CheckingRefusalKind::UnprovedCallRequirement;

    let source = include_str!("../../tests/fixtures/slices/refuse/stale_window_contents/main.omg");
    assert_pipeline_accepts(&source.replace("first[0u64] = 5u8;", ""));
    let errors = check_additive_pipeline(source)
        .err()
        .expect("the written element can differ from the original");
    assert_eq!(errors.len(), 1, "the index is still in bounds: {errors:?}");
    assert_eq!(errors[0].refusal_kind, Some(UnprovedCallRequirement.into()));
}

#[test]
fn replacing_a_slice_descriptor_invalidates_the_old_length() {
    let source = include_str!("../../tests/fixtures/slices/refuse/replaced_descriptor/main.omg");
    let call = "replace(buffer, shorter);";
    assert_pipeline_accepts(&source.replace(call, ""));
    for source in [
        source.to_string(),
        source.replace(" && shorter.length == 2u64", ""),
        source.replace(call, "buffer.bytes = shorter;"),
    ] {
        assert_pipeline_refuses(&source, "cannot prove index is within length");
    }
}

#[test]
fn observed_temporaries_survive_local_reads_but_cannot_escape() {
    let source = include_str!("../../tests/fixtures/borrows/run/observed_temporary/main.omg");
    assert_main_returns_true(source);
    assert_main_returns_true(&source.replace("data Mask", "data Mask [copy]"));

    let escaping = include_str!("../../tests/fixtures/borrows/refuse/escaping_temporary/main.omg");
    assert_entry_refuses(
        escaping,
        "main",
        false,
        "returned loan would outlive its local backing storage",
    );
}

#[test]
fn simultaneous_temporary_borrows_retain_distinct_values_and_refuse_mutation() {
    let source = "
machine ordered(first: @u64, second: @u64) -> bool8 { $first < $second }
machine main() -> bool8 { ordered(@41u64, @42u64) }
";
    let artifact = assert_entry_publishes(source, "main", false);
    assert_artifact_returns_true(&artifact);
    let mutable = source.replace("@41u64", "@mutable 41u64");
    assert!(publish_additive_portable_for_entry(&mutable, "main", false).is_err());
}

#[test]
fn returned_references_slice_views_and_shared_rvalue_borrows_foreign_identity_fixes() {
    // Returned non-slice references (`-> @'storage mutable T`, `-> @write T`) and returned
    // mutable slice views (`-> @'samples mutable [f64]`, `-> @'storage mutable [u8]`) publish
    // through Stage 05 without `ForeignIdentity`.
    let positive_samples = [
        "samples/spec/language/may_write_choice/local/main.omg",
        "samples/spec/language/may_write_choice/main.omg",
        "samples/spec/language/may_write_named_state/local/main.omg",
        "samples/spec/language/may_write_named_state/main.omg",
        "samples/spec/language/may_write_nested_helper/local/main.omg",
        "samples/spec/language/may_write_nested_helper/main.omg",
        "samples/spec/language/returned_write_destination/local/main.omg",
        "samples/spec/language/returned_write_destination/main.omg",
    ];
    for sample in positive_samples {
        assert_sample_publishes(sample);
    }

    // Shared rvalue borrows (`@42`, `@[7, 9]`) lower via `OwnedTemporary` and publish cleanly.
    let shared_rvalue_borrow_source = "\
machine read_scalar(value: @u64) -> u64 { $value }
machine read_first(bytes: @[u8; 2]) -> u8 { bytes[0] }
machine main() -> bool8 {
    let first: u64 = read_scalar(@42);
    let second: u8 = read_first(@[7, 9]);
    first == 42 && second == 7
}
";
    assert_portable_publishes(shared_rvalue_borrow_source, false);

    // Fail-closed negative twins: mutable and write-only borrows of rvalue literals must stay refused.
    let invalid_mutable_rvalue = "\
machine overwrite(slot: @mutable u64) { $slot = 9; }
machine main() { overwrite(@mutable 0); }
";
    assert_portable_fails(invalid_mutable_rvalue, false);

    let invalid_write_from_shared = "\
machine escalate(slot: @i32) -> @write i32 { slot }
machine main() {
    let value: i32 = 7;
    let destination: @write i32 = escalate(@value);
    $destination = 42;
}
";
    assert_portable_fails(invalid_write_from_shared, false);
}

#[test]
fn mutable_ref_locals_member_referent_and_match_slice_views_foreign_identity_fixes() {
    let positive_samples = [
        "samples/spec/language/may_write_stored_rebind/local/main.omg",
        "samples/programs/scientific/hidden_markov_inference/main.omg",
        "samples/programs/algorithms/dijkstra_binary_heap/main.omg",
        "samples/programs/systems/vending_machine/main.omg",
        "samples/programs/collections/open_address_map/main.omg",
    ];
    for sample in positive_samples {
        assert_sample_publishes(sample);
    }

    // Stored reference field member projection (`holder.worker.identifier`) crosses
    // `ExpressionKind::Referent` before `ExpressionKind::Field`.
    let member_referent_source = "\
data Worker { identifier: u32; }
data Holder<'view> { worker: @'view Worker; }
machine read_id(holder: Holder) -> u32 { holder.worker.identifier }
machine main() -> bool8 {
    let worker: Worker = Worker { identifier: 7 };
    let holder: Holder = Holder { worker: @worker };
    read_id(holder) == 7
}
";
    assert_portable_publishes(member_referent_source, false);

    // Fail-closed negative twin: rebinding a `mutable @mutable u64` local to a shared `@u64` must be refused.
    let invalid_rebind_shared = "\
machine main() {
    mutable target: u64 = 1;
    let readonly: u64 = 2;
    mutable slot: @mutable u64 = @mutable target;
    slot = @readonly;
    $slot = 9;
}
";
    assert_portable_fails(invalid_rebind_shared, false);
}

#[test]
#[ignore]
fn full_samples_standalone_side_table_sweep() {
    let root = repo_root();
    let mut all_sample_dirs = Vec::new();
    collect_main_sample_directories(&root.join("samples/programs"), &root, &mut all_sample_dirs);
    collect_main_sample_directories(
        &root.join("samples/spec/language"),
        &root,
        &mut all_sample_dirs,
    );
    all_sample_dirs.sort_by(|left, right| left.0.cmp(&right.0));

    let product_inputs = standalone_product_inputs();

    let library_root = root.join("source/library");
    let mut pos_total = 0usize;
    let mut pos_passed = 0usize;
    let mut pos_no_use_total = 0usize;
    let mut pos_no_use_passed = 0usize;
    let mut pos_use_total = 0usize;
    let mut pos_use_passed = 0usize;
    let mut multi_pos_total = 0usize;
    let mut multi_pos_passed = 0usize;
    let mut neg_total = 0usize;
    let mut neg_refused = 0usize;
    let mut neg_accepted = Vec::new();

    let mut buckets: Vec<(String, usize, Vec<String>)> = Vec::new();
    let mut no_use_buckets: Vec<(String, usize, Vec<String>)> = Vec::new();
    let mut use_buckets: Vec<(String, usize, Vec<String>)> = Vec::new();
    let mut multi_buckets: Vec<(String, usize, Vec<String>)> = Vec::new();

    let record_bucket = |table: &mut Vec<(String, usize, Vec<String>)>, key: String, path: &str| {
        if let Some((_, count, examples)) = table.iter_mut().find(|(k, _, _)| *k == key) {
            *count += 1;
            if examples.len() < 3 {
                examples.push(path.to_owned());
            }
        } else {
            table.push((key, 1, vec![path.to_owned()]));
        }
    };

    for (main_rel_path, files) in &all_sample_dirs {
        let is_negative = sample_is_negative_path(&root, main_rel_path);
        let is_multi_file = files.len() > 1;
        let has_use = files.iter().any(|rel| {
            std::fs::read_to_string(root.join(rel))
                .map(|text| sample_has_use_import(&text))
                .unwrap_or(false)
        });
        let result = if has_use || is_multi_file {
            publish_sample_entry_with_imports(&root, main_rel_path, &library_root)
                .map(|artifact| artifact.semantic_bytes().starts_with(b"PSITERM\0"))
        } else {
            publish_sample_files_via_side_tables(&root, files, &product_inputs)
                .map(|psi| psi.semantic_bytes().starts_with(b"PSITERM\0"))
        };

        if is_negative {
            neg_total += 1;
            match result {
                Ok(_) => neg_accepted.push(main_rel_path.clone()),
                Err(_) => neg_refused += 1,
            }
        } else {
            pos_total += 1;
            if !has_use {
                pos_no_use_total += 1;
            } else {
                pos_use_total += 1;
            }
            if is_multi_file {
                multi_pos_total += 1;
            }
            match result {
                Ok(has_magic) => {
                    assert!(has_magic);
                    pos_passed += 1;
                    if !has_use {
                        pos_no_use_passed += 1;
                    } else {
                        pos_use_passed += 1;
                    }
                    if is_multi_file {
                        multi_pos_passed += 1;
                    }
                }
                Err(diagnostics) => {
                    let bucket = classify_side_table_failure(&diagnostics);
                    record_bucket(&mut buckets, bucket.clone(), main_rel_path);
                    if !has_use {
                        record_bucket(&mut no_use_buckets, bucket.clone(), main_rel_path);
                    } else {
                        record_bucket(&mut use_buckets, bucket.clone(), main_rel_path);
                    }
                    if is_multi_file {
                        record_bucket(&mut multi_buckets, bucket, main_rel_path);
                    }
                }
            }
        }
    }

    buckets.sort_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0)));
    no_use_buckets.sort_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0)));
    use_buckets.sort_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0)));
    multi_buckets.sort_by(|left, right| right.1.cmp(&left.1).then_with(|| left.0.cmp(&right.0)));

    eprintln!("=== FULL SAMPLES STANDALONE + IMPORT-WIRED SIDE-TABLE SWEEP ===");
    eprintln!(
        "ALL_POSITIVE_MAIN_SAMPLES: {pos_passed}/{pos_total} passed ({} failed)",
        pos_total - pos_passed
    );
    eprintln!(
        "USE_IMPORT_POSITIVE_MAIN_SAMPLES: {pos_use_passed}/{pos_use_total} passed ({} failed)",
        pos_use_total - pos_use_passed
    );
    eprintln!(
        "MULTI_FILE_POSITIVE_MAIN_SAMPLES: {multi_pos_passed}/{multi_pos_total} passed ({} failed)",
        multi_pos_total - multi_pos_passed
    );
    eprintln!(
        "PURE_NO_USE_POSITIVE_MAIN_SAMPLES: {pos_no_use_passed}/{pos_no_use_total} passed ({} failed)",
        pos_no_use_total - pos_no_use_passed
    );
    eprintln!(
        "NEGATIVE_MAIN_SAMPLES: {neg_refused}/{neg_total} refused ({} accepted)",
        neg_accepted.len()
    );
    if !neg_accepted.is_empty() {
        eprintln!(
            "NEGATIVE_ACCEPTED_SAMPLES: {:?}",
            &neg_accepted[..neg_accepted.len().min(12)]
        );
    }
    eprintln!("TOP_FAILURE_BUCKETS_ALL_POSITIVE:");
    for (bucket, count, examples) in buckets.iter().take(10) {
        eprintln!("  {count:4}  {bucket}  e.g. {examples:?}");
    }
    eprintln!("TOP_FAILURE_BUCKETS_USE_IMPORTS:");
    for (bucket, count, examples) in use_buckets.iter().take(10) {
        eprintln!("  {count:4}  {bucket}  e.g. {examples:?}");
    }
    eprintln!("TOP_FAILURE_BUCKETS_MULTI_FILE:");
    for (bucket, count, examples) in multi_buckets.iter().take(10) {
        eprintln!("  {count:4}  {bucket}  e.g. {examples:?}");
    }
    eprintln!("TOP_FAILURE_BUCKETS_PURE_NO_USE:");
    for (bucket, count, examples) in no_use_buckets.iter().take(10) {
        eprintln!("  {count:4}  {bucket}  e.g. {examples:?}");
    }
}

#[test]
fn gui_windowed_apps_publish_via_side_tables() {
    for rel in [
        "samples/programs/gui/image_viewer/main.omg",
        "samples/programs/gui/window_app/main.omg",
        "samples/programs/gui/window_demo/main.omg",
    ] {
        let artifact = publish_sample(rel)
            .unwrap_or_else(|diags| panic!("{rel} failed to publish via side-tables: {diags:?}"));
        let module = artifact.view().module();
        assert!(module.entry.is_some(), "{rel} must publish its entry");
        terminal_codec::admit_psi_publication(module)
            .unwrap_or_else(|why| panic!("{rel} must pass publication admission: {why:?}"));
        assert_eq!(
            terminal_codec::first_unreviewed_publication_row(module, module.entry),
            None,
            "{rel} must pass native synchronization review"
        );
        assert!(
            artifact.semantic_bytes().starts_with(b"PSITERM\0"),
            "{rel} must publish canonical PSITERM artifact"
        );
    }
}

// A synchronous service invocation remains open until installation. The GUI
// examples only call their platform providers and have no such invocation.
#[test]
fn open_service_invocation_requires_service_metadata() {
    let artifact = assert_entry_publishes(
        "
boundary trait Notice { machine send() reaches Notice; }
public boundary trait Host { machine poll() reaches Host invokes Notice; }
machine main() reaches Host { Host::poll(); }
",
        "main",
        false,
    );
    let module = artifact.view().module();
    terminal_codec::admit_psi_publication(module).unwrap();
    assert!(terminal_codec::first_unreviewed_row(module, module.entry).is_some());
    assert!(terminal_codec::first_unreviewed_publication_row(module, module.entry).is_some());
    let mut incomplete = module.clone();
    incomplete.interfaces.services.clear();
    assert!(terminal_codec::admit_psi_publication(&incomplete).is_err());
}

#[test]
fn provider_library_without_entry_fails_closed() {
    let (lib_syntax, lib_sources) = parse_fixture_raw(
        "public boundary trait Ping { machine ping() -> u64 reaches none; }\n\
         public Impl satisfies Ping { machine ping() -> u64 { 1 } }",
    );
    let mut lib_request = super::SideTablePipelineRequest::from_syntax_trees(lib_syntax);
    lib_request.resolution.sources = Some(std::sync::Arc::new(lib_sources));
    let lib_result = super::publish_syntax_via_side_tables(lib_request);
    assert!(
        lib_result.is_err(),
        "library module with public boundary-trait conformance and no main/entry_start must fail closed"
    );
}

#[test]
fn case_index_on_an_explicit_constructor_preserves_the_selected_case() {
    let source = r#"
data Mode [copy] { case Off; case On; }
data Range<const State: Mode> { n: u64; }
machine read(value: Range<Mode::On>) -> u64 { value.n }
machine main() -> u64 { read(Range::<Mode::On> { n: 17 }) }
"#;
    assert_portable_publishes(source, false);
    let changed = source.replace("Range::<Mode::On>", "Range::<Mode::Off>");
    let Err(diagnostics) = publish_additive_portable(&changed, false) else {
        panic!("passed a differently indexed constructor");
    };
    assert!(format!("{diagnostics:?}").contains("State = Mode::On"));
}

#[test]
fn case_index_checks_the_declared_sum_and_uses_the_evaluated_case() {
    let source = r#"
data Mode [copy] { case Off; case On; }
data Other [copy] { case Off; case On; }
const ENABLED: Mode = Mode::On;
data Token<const State: Mode> [linear, erased] {}
machine take(token: Token<Mode::On>) { let {} = move token; }
machine main() -> u64 {
    let t: Token<ENABLED> = Token {};
    take(move t);
    42
}
"#;
    for arg in ["ENABLED", "Mode::On"] {
        let program = source.replace("Token<ENABLED>", &format!("Token<{arg}>"));
        assert_portable_publishes(&program, false);
    }
    let mismatch = source.replace("Token<ENABLED>", "Token<Mode::Off>");
    assert_portable_fails(&mismatch, false);
    let returning = source.replace(
        "machine take(token: Token<Mode::On>) { let {} = move token; }",
        "machine keep(token: Token<Mode::On>) -> Token<ENABLED> { move token }
         machine take(token: Token<Mode::On>) { let {} = keep(move token); }",
    );
    assert_portable_publishes(&returning, false);
    let changed = returning.replace("-> Token<ENABLED>", "-> Token<Mode::Off>");
    let Err(diagnostics) = publish_additive_portable(&changed, false) else {
        panic!("returned the wrong case");
    };
    assert!(format!("{diagnostics:?}").contains("State = Mode::Off"));
    for arg in ["7", "Other::On", "true"] {
        // Use the identical index at both sites to isolate carrier checking
        // from ordinary argument compatibility.
        let program = source
            .replace("Token<ENABLED>", "Token<Mode::On>")
            .replace("Token<Mode::On>", &format!("Token<{arg}>"));
        assert!(publish_additive_portable(&program, false).is_err(), "{arg}");
    }
}

#[test]
fn qualified_const_generic_wrong_type_is_refused() {
    // Passing a `u64` const to a `const N: i32` parameter must still fail with TypeMismatch.
    let (neg_syntax, neg_sources) = parse_fixture_raw(
        "const WIDTH: u64 = 4;\n\
         data Holder<const N: i32> { x: i32; }\n\
         machine main(h: Holder<WIDTH>) {}",
    );
    let mut neg_request = super::SideTablePipelineRequest::from_syntax_trees(neg_syntax);
    neg_request.resolution.sources = Some(std::sync::Arc::new(neg_sources));
    let neg_resolved =
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(neg_request.resolution);
    let neg_typed =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(neg_resolved);
    assert!(
        neg_typed
            .typed
            .type_refusals
            .iter()
            .any(|r| r.kind == typed_trees::side_table::TypeRefusalKind::TypeMismatch),
        "mismatched const generic argument type (`u64` for `const N: i32`) must fail closed with TypeMismatch"
    );
}

#[test]
fn nested_program_entry_resolves_from_the_manifest_package_root() {
    // This sample's entry is below the package root. Load its import graph
    // from the manifest, then parse only the product sources for Stage 02.
    let root = repo_root();
    let sample = root.join("samples/programs/scientific/spectrometer_attribution");
    let library = root.join("source/library");
    let roots = super::SideTableImportRoots::with_library_root(&library);
    let manifest = sample.join("build.omg");
    let entry = sample.join("spectrometer/program.omg");
    let loaded = SideTablePipelineRequest::from_entry_file_with_imports(
        &manifest,
        &roots,
        &mut crate::CompileTimings::default(),
    )
    .expect("load the nested entry and its imports")
    .resolution;
    let mut files = Arc::unwrap_or_clone(loaded.sources.unwrap());
    let build_library = library.join("build");
    files.retain_selected_sources(|file| {
        file.path.as_ref() != manifest.as_path() && !file.path.starts_with(&build_library)
    });
    let primary = files
        .selected_files()
        .find(|file| file.path.as_ref() == entry.as_path())
        .expect("manifest imports the program")
        .source_id;
    let parsed =
        crate::ParsedStageSources::parse(Arc::new(files), vec![primary], loaded.top_level_bindings)
            .expect("parse the product");
    let request = parsed.into_side_table_request(primary).unwrap();
    let program = super::resolve_to_side_table(request.resolution);
    assert!(program.is_ok(), "{:?}", program.side_table.refusals());
}

#[test]
fn positive_samples_stage02_resolution() {
    let root = repo_root();
    let library_root = root.join("source/library");
    let mut failures = Vec::new();
    let full_sweep = std::env::var_os("OMEGA_STAGE02_SAMPLE_SWEEP").is_some();
    for (cohort, example) in [
        (
            "samples/spec/language",
            "transparent_generic_aliases/qualified_cases/field",
        ),
        ("samples/programs", "basics/temperature_convert"),
    ] {
        let mut entries = Vec::new();
        if full_sweep {
            collect_main_sample_directories(&root.join(cohort), &root, &mut entries);
        } else {
            entries.push((format!("{cohort}/{example}/main.omg"), Vec::new()));
        }
        let mut checked = 0;
        for (relative, _) in entries {
            if sample_is_negative_path(&root, &relative) {
                continue;
            }
            checked += 1;
            let entry = root.join(&relative);
            let mut roots = super::SideTableImportRoots::with_library_root(&library_root);
            roots.register_build_manifest_paths(entry.parent().unwrap());
            let request = match SideTablePipelineRequest::from_entry_file_with_imports(
                &entry,
                &roots,
                &mut crate::CompileTimings::default(),
            ) {
                Ok(request) => request,
                Err(errors) => {
                    failures.push(format!("{relative}: load: {errors:?}"));
                    continue;
                }
            };
            let sources = Arc::clone(request.resolution.sources.as_ref().unwrap());
            let resolved = super::resolve_to_side_table(request.resolution);
            for refusal in resolved.side_table.refusals() {
                let file = sources.get(refusal.span.source_id).unwrap();
                let span = refusal.span.span;
                let name = file.source.get(span.start..span.end);
                failures.push(format!(
                    "{relative}: {:?} {name:?} at {}:{}",
                    refusal.kind,
                    file.path.display(),
                    span.start
                ));
            }
        }
        assert!(checked > 0);
        eprintln!("{cohort}: checked {checked} positive entries");
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn gui_samples_stage02_resolution_is_clean() {
    let root = repo_root();
    let library_root = root.join("source/library");
    let gui_entries = [
        "samples/programs/gui/dungeon_crawler/main.omg",
        "samples/programs/gui/dungeon_crawler_models/main.omg",
        "samples/programs/gui/dungeon_crawler_smoke/main.omg",
        "samples/programs/gui/image_viewer/main.omg",
        "samples/programs/gui/window_app/main.omg",
        "samples/programs/gui/window_demo/main.omg",
    ];
    let mut failures = Vec::new();
    for rel in gui_entries {
        let entry_path = root.join(rel);
        let mut import_roots = super::SideTableImportRoots::with_library_root(&library_root);
        if let Some(entry_dir) = entry_path.parent() {
            import_roots.register_build_manifest_paths(entry_dir);
        }
        let mut timings = crate::CompileTimings::default();
        let request = match super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry_path,
            &import_roots,
            &mut timings,
        ) {
            Ok(req) => req,
            Err(diags) => {
                failures.push(format!(
                    "{rel}: import load failed: {:?}",
                    diags.first().map(|d| &d.message)
                ));
                continue;
            }
        };
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        if !resolved.side_table.resolve_refusals.is_empty() {
            for r in resolved.side_table.resolve_refusals.iter().take(5) {
                failures.push(format!("{rel}: Stage 02 refusal: {r:?}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "GUI samples had Stage 02 resolution refusals:\n{}",
        failures.join("\n")
    );

    // Fail-closed negative twin: a nonexistent package root must not be registered by
    // `register_build_manifest_paths`, and an unknown type must still fail closed with
    // `ResolveRefusalKind::UndeclaredType`.
    let mut neg_roots = super::SideTableImportRoots::with_library_root(&library_root);
    neg_roots.register_build_manifest_paths(&root.join("samples/programs/gui/dungeon_crawler"));
    assert!(
        super::manifest::read_package_product_name(
            &root.join("samples/programs/gui/dungeon_crawler/engine")
        )
        .as_deref()
            == Some("dungeon_core"),
        "engine/build.omg must declare BuildProduct::Package name `dungeon_core`"
    );
    assert!(
        super::manifest::read_package_product_name(&root.join("samples/programs/gui/window_app"))
            .is_none(),
        "Application manifest must not be misread as BuildProduct::Package"
    );
    let (neg_syntax, neg_sources) = parse_fixture_raw("machine main(x: MissingGuiType) {}");
    let mut neg_request = super::SideTablePipelineRequest::from_syntax_trees(neg_syntax);
    neg_request.resolution.sources = Some(std::sync::Arc::new(neg_sources));
    let neg_resolved =
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(neg_request.resolution);
    assert!(
        neg_resolved.side_table.resolve_refusals.iter().any(
            |r| r.kind == symbol_resolved_trees::side_table::ResolveRefusalKind::UndeclaredType
        ),
        "unknown type must still fail closed with UndeclaredType"
    );
}

#[test]
fn dungeon_crawler_gui_samples_pass_stage03_and_stage04_with_qualified_const_extents() {
    let root = repo_root();
    let library_root = root.join("source/library");
    for rel in [
        "samples/programs/gui/dungeon_crawler/main.omg",
        "samples/programs/gui/dungeon_crawler/windows.omg",
        "samples/programs/gui/dungeon_crawler_smoke/main.omg",
        "samples/programs/gui/dungeon_crawler_models/main.omg",
    ] {
        let entry_path = root.join(rel);
        let mut import_roots = super::SideTableImportRoots::with_library_root(&library_root);
        if let Some(entry_dir) = entry_path.parent() {
            import_roots.register_build_manifest_paths(entry_dir);
        }
        let mut timings = crate::CompileTimings::default();
        let request = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry_path,
            &import_roots,
            &mut timings,
        )
        .unwrap_or_else(|e| panic!("{rel}: load failed: {e:?}"));
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        assert!(
            resolved.side_table.resolve_refusals.is_empty(),
            "{rel}: expected 0 Stage 02 refusals, got {:?}",
            resolved.side_table.resolve_refusals
        );
        let typed = symbol_resolved_trees_to_typed_trees::side_table::type_resolved_syntax_program(
            resolved,
        );
        assert!(
            typed.typed.refusals().is_empty(),
            "{rel}: expected 0 Stage 03 refusals, got {:?}",
            typed.typed.refusals()
        );
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_options(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
            typed_trees_to_prepared_typed_trees::PreparationOptions {
                specialization_requests: &request.specialization_requests,
                ..Default::default()
            },
        );
        assert!(
            prepared.refusals().is_empty(),
            "{rel}: expected 0 Stage 04 refusals, got {:?}",
            prepared.refusals()
        );
    }

    // Fail-closed negative twin 1: non-constant array extent must still be refused.
    let (neg_extent_syntax, neg_extent_sources) =
        parse_fixture_raw("data BadExtent { values: [i32; NO_SUCH_CONST]; }\nmachine main() {}");
    let mut neg_extent_req = super::SideTablePipelineRequest::from_syntax_trees(neg_extent_syntax);
    neg_extent_req.resolution.sources = Some(Arc::new(neg_extent_sources));
    let neg_extent_resolved =
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(neg_extent_req.resolution);
    let neg_extent_typed =
        symbol_resolved_trees_to_typed_trees::side_table::type_resolved_syntax_program(
            neg_extent_resolved,
        );
    assert!(
        neg_extent_typed
            .typed
            .refusals()
            .iter()
            .any(|r| { r.kind == typed_trees::side_table::TypeRefusalKind::InvalidArrayExtent }),
        "unknown const array extent must fail closed with InvalidArrayExtent, got {:?}",
        neg_extent_typed.typed.refusals()
    );

    // Fail-closed negative twin 2: signed const passed to `const N: u64` generic param must still
    // be refused with TypeMismatch.
    let (neg_const_syntax, neg_const_sources) = parse_fixture_raw(
        "const NEG: i32 = -1;\ndata Boxed<const N: u64> { values: [i32; N]; }\nmachine main(b: Boxed<NEG>) {}",
    );
    let mut neg_const_req = super::SideTablePipelineRequest::from_syntax_trees(neg_const_syntax);
    neg_const_req.resolution.sources = Some(Arc::new(neg_const_sources));
    let neg_const_resolved =
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(neg_const_req.resolution);
    let neg_const_typed =
        symbol_resolved_trees_to_typed_trees::side_table::type_resolved_syntax_program(
            neg_const_resolved,
        );
    assert!(
        neg_const_typed
            .typed
            .refusals()
            .iter()
            .any(|r| { r.kind == typed_trees::side_table::TypeRefusalKind::TypeMismatch }),
        "signed const for u64 const generic param must fail closed with TypeMismatch, got {:?}",
        neg_const_typed.typed.refusals()
    );
}

#[test]
fn nested_generic_machine_and_qualified_const_static_args_specialize_cleanly() {
    let valid_nested_src = r#"
const LIMIT: u64 = 4;

machine leaf<const Rooms: u64>(x: u64) -> u64
requires Rooms >= 1 && x < Rooms {
    x
}

machine outer<const Rooms: u64>(x: u64) -> u64
requires Rooms >= 1 && x < Rooms {
    transition true {
        true -> inner(x),
        _ -> (0)
    }
    machine inner(x: u64) -> u64
    requires Rooms >= 1 && x < Rooms {
        leaf::<Rooms>(x)
    }
}

machine main() -> u64 {
    outer::<LIMIT>(2)
}
"#;
    assert!(
        publish_additive_portable(valid_nested_src, false).is_ok(),
        "nested generic machine forwarding const param + named const static arg must publish cleanly: {:?}",
        publish_additive_portable(valid_nested_src, false).err()
    );

    // Fail-closed negative twin: passing a const violating `requires Rooms >= 1` must be refused.
    let invalid_zero_src = r#"
const ZERO: u64 = 0;

machine leaf<const Rooms: u64>() -> u64
requires Rooms >= 1 {
    Rooms
}

machine outer<const Rooms: u64>() -> u64
requires Rooms >= 1 {
    transition true {
        true -> inner(),
        _ -> (0)
    }
    machine inner() -> u64
    requires Rooms >= 1 {
        leaf::<Rooms>()
    }
}

machine main() -> u64 {
    outer::<ZERO>()
}
"#;
    assert_portable_fails(invalid_zero_src, false);
}

#[derive(Debug, PartialEq)]
enum SealedPsiExecutionOutcome {
    Executed(terminal_interpreter::TerminalExecutionStatus),
    SkippedRequiresArgumentsOrSupply(String),
    Failed(String),
}

fn execute_sealed_psi_artifact(artifact: &CanonicalTerminalArtifact) -> SealedPsiExecutionOutcome {
    let program = match terminal_interpreter::TerminalProgram::borrow(artifact.view()) {
        Ok(program) => program,
        Err(error) => {
            return SealedPsiExecutionOutcome::Failed(format!("borrow failed: {error:?}"));
        }
    };
    let mut instance =
        match program.instantiate(terminal_interpreter::TerminalInstantiation::default()) {
            Ok(instance) => instance,
            Err(error) => {
                return SealedPsiExecutionOutcome::SkippedRequiresArgumentsOrSupply(format!(
                    "{error:?}"
                ));
            }
        };
    let mut meter = terminal_work::WorkMeter::with_budget(20_000_000);
    match instance.invoke(&mut meter) {
        Ok(status) => SealedPsiExecutionOutcome::Executed(status),
        Err(error) => {
            let rendered = format!("{error:?}");
            if rendered.contains("EntryArgument")
                || rendered.contains("MissingSupply")
                || rendered.contains("UnsupportedCapability")
                || rendered.contains("Boundary")
            {
                SealedPsiExecutionOutcome::SkippedRequiresArgumentsOrSupply(rendered)
            } else {
                SealedPsiExecutionOutcome::Failed(format!("invoke failed: {rendered}"))
            }
        }
    }
}

fn publish_additive_portable_for_entry(
    source_text: &str,
    entry_name: &str,
    include_core: bool,
) -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    let (syntax, sources) = parse_fixture_raw(source_text);
    let mut request = if include_core {
        SideTablePipelineRequest::with_bundled_core(syntax, sources)?
    } else {
        let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
        request.resolution.sources = Some(Arc::new(sources));
        request
    };
    request.entry_machine_name = Some(Box::from(entry_name));
    let produced = publish_syntax_via_side_tables(request)?;
    produced.into_portable_publication().map_err(|error| {
        vec![diagnostics::Diagnostic::error(format!(
            "additive portable publication seal failed: {error:?}"
        ))]
    })
}

fn publish_additive_sample_entry_for_parity(
    root: &std::path::Path,
    main_rel_path: &str,
    library_root: &std::path::Path,
    has_use_or_multi: bool,
    entry_name: &str,
) -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    if has_use_or_multi {
        let entry_path = root.join(main_rel_path);
        let mut import_roots = super::SideTableImportRoots::with_library_root(library_root);
        if let Some(entry_dir) = entry_path.parent() {
            import_roots.register_build_manifest_paths(entry_dir);
        }
        let mut request = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry_path,
            &import_roots,
            &mut crate::CompileTimings::default(),
        )?;
        request.entry_machine_name = Some(Box::from(entry_name));
        let produced = publish_syntax_via_side_tables(request)?;
        produced.into_portable_publication().map_err(|error| {
            vec![diagnostics::Diagnostic::error(format!(
                "side-table portable publication seal failed: {error:?}"
            ))]
        })
    } else {
        let source_text = std::fs::read_to_string(root.join(main_rel_path)).map_err(|error| {
            vec![diagnostics::Diagnostic::error(format!(
                "read sample {main_rel_path}: {error}"
            ))]
        })?;
        publish_additive_portable_for_entry(&source_text, entry_name, true)
    }
}

#[test]
fn soundness_five_negative_samples_and_positive_twins() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();

    let pairs: &[(&str, &str, bool)] = &[
        (
            "samples/spec/language/body_bearing_comparison/local/main.omg",
            "samples/spec/language/body_bearing_comparison/invalid_local/main.omg",
            false,
        ),
        (
            "samples/spec/language/selected_crash_formal/local/main.omg",
            "samples/spec/language/selected_crash_formal/invalid_local/main.omg",
            false,
        ),
        (
            "samples/spec/language/domain_membership_test/local/main.omg",
            "samples/spec/language/domain_membership_test/invalid_local/main.omg",
            true,
        ),
        (
            "samples/spec/language/outcome_structural_evidence/local/main.omg",
            "samples/spec/language/outcome_structural_evidence/invalid_local/main.omg",
            true,
        ),
    ];

    let mut failures = Vec::new();
    for &(pos_rel, neg_rel, uses_imports) in pairs {
        let pos_res = if uses_imports {
            publish_sample(pos_rel).map(|_| ())
        } else {
            publish_sample_files_via_side_tables(&root, &[pos_rel.to_owned()], &product_inputs)
                .map(|_| ())
        };
        if let Err(errs) = &pos_res {
            failures.push(format!(
                "POS FAIL {pos_rel}: {:?}",
                errs.first().map(|d| &d.message)
            ));
        }

        let neg_res = if uses_imports {
            publish_sample(neg_rel).map(|_| ())
        } else {
            publish_sample_files_via_side_tables(&root, &[neg_rel.to_owned()], &product_inputs)
                .map(|_| ())
        };
        match neg_res {
            Err(errs) => {
                eprintln!(
                    "PASS twin: pos={pos_rel} {:?}, neg={neg_rel} REFUSED ({:?})",
                    pos_res.is_ok(),
                    errs.first().map(|d| &d.message)
                );
            }
            Ok(()) => {
                failures.push(format!("NEG ACCEPTED {neg_rel}"));
            }
        }
    }
    assert!(
        failures.is_empty(),
        "failures:
{}",
        failures.join(
            "
"
        )
    );

    // 5th family: float_comparison_route/invalid_local is a valid runtime-trap program (`role: program`, `expected_native_exit: trap`).
    let trap_rel = "samples/spec/language/float_comparison_route/invalid_local/main.omg";
    publish_sample_files_via_side_tables(&root, &[trap_rel.to_owned()], &product_inputs)
        .expect("float_comparison_route/invalid_local should compile as a runtime-trap program");
}

#[test]
fn tail_bucket_dispatch_domain_const_float_and_alias_fixes_and_negative_twins() {
    let root = repo_root();
    let library_root = root.join("source/library");
    let product_inputs = standalone_product_inputs();

    // 1. Non-place sum-record dispatch subjects + qualified case owner soundness:
    let generic_psi = publish_sample_files_via_side_tables(
        &root,
        &["samples/spec/language/generic_case_subject/local/main.omg".to_owned()],
        &product_inputs,
    )
    .expect("generic_case_subject/local must publish via side tables");
    assert_sealed_psi_artifact(&generic_psi);
    assert!(
        publish_sample_files_via_side_tables(
            &root,
            &["samples/spec/language/generic_case_subject/invalid_local/main.omg".to_owned()],
            &product_inputs,
        )
        .is_err(),
        "generic_case_subject/invalid_local (mismatched Other::Value on Choice<u64>) must fail closed"
    );

    // 2. Sum case payload domain constraints (`value: u64 in PayloadValue`) + negative twin:
    let prefix_psi = publish_sample_files_via_side_tables(
        &root,
        &["samples/spec/language/prefix_case_identity/local/main.omg".to_owned()],
        &product_inputs,
    )
    .expect("prefix_case_identity/local must publish via side tables");
    assert_sealed_psi_artifact(&prefix_psi);
    assert!(
        publish_sample_files_via_side_tables(
            &root,
            &["samples/spec/language/prefix_case_identity/invalid_local/main.omg".to_owned()],
            &product_inputs,
        )
        .is_err(),
        "prefix_case_identity/invalid_local must fail closed"
    );

    // 3. `build.omg` `with_alias` + `FileAlias` import wiring (`checked_dependency_reuse`):
    let cdr_entry = root.join("samples/spec/language/checked_dependency_reuse/main.omg");
    let mut cdr_roots = super::SideTableImportRoots::with_library_root(&library_root);
    cdr_roots.register_build_manifest_paths(cdr_entry.parent().expect("entry parent"));
    let cdr_request = super::SideTablePipelineRequest::from_entry_file_with_imports(
        &cdr_entry,
        &cdr_roots,
        &mut crate::CompileTimings::default(),
    )
    .expect("checked_dependency_reuse must load aliased dependency");
    assert!(
        cdr_request
            .resolution
            .sources
            .as_ref()
            .is_some_and(|sources| sources.files().any(|file| file
                .path
                .ends_with("support/checked_dependency_reuse/main.omg"))),
        "checked_dependency_reuse must load support/checked_dependency_reuse/main.omg via build.omg with_alias"
    );
    if let Err(diags) = publish_sample("samples/spec/language/checked_dependency_reuse/main.omg") {
        assert!(
            !diags
                .iter()
                .any(|diag| diag.message.contains("UndeclaredIdentifier")),
            "checked_dependency_reuse must not fail Stage 02 with UndeclaredIdentifier, got: {diags:?}"
        );
    }

    // 4. Suffixed & signed float const folding (`-0.0f32`, `1.0f32`, `-0.0f64`) + negative twin:
    for rel in [
        "samples/spec/language/crash_entry_signed_zero/local/main.omg",
        "samples/spec/language/named_float_literal_bits/local/main.omg",
    ] {
        let result = if rel.contains("named_float_literal_bits") {
            publish_sample(rel).map(|_| ())
        } else {
            publish_sample_files_via_side_tables(&root, &[rel.to_owned()], &product_inputs)
                .map(|_| ())
        };
        if let Err(diags) = result {
            assert!(
                !diags.iter().any(|diag| {
                    matches!(
                        diag.refusal_kind,
                        Some(diagnostics::RefusalKind::Driver(
                            diagnostics::DriverRefusalKind::CompileTimeInvocationFailed
                        ))
                    )
                }),
                "{rel} must not fail with CompileTimeInvocationFailed, got: {diags:?}"
            );
        }
    }
    assert!(
        publish_sample_files_via_side_tables(
            &root,
            &["samples/spec/language/named_float_literal_bits/invalid_local/main.omg".to_owned()],
            &product_inputs,
        )
        .is_err(),
        "named_float_literal_bits/invalid_local must fail closed"
    );
}

#[test]
fn side_table_boundary_mutable_slice_reference_outputs_cover_slice_programs() {
    for rel in [
        "samples/programs/algorithms/record_range_search/main.omg",
        "samples/spec/language/recursive_buffer_fill/main.omg",
    ] {
        let res = publish_sample(rel);
        assert!(
            res.is_ok(),
            "expected `{rel}` to publish cleanly via side-table boundary reference outputs, got: {:?}",
            res.err()
                .and_then(|errs| errs.first().map(|diag| diag.message.clone()))
        );
    }
}

#[test]
fn primary_source_id_prefers_entry_file_and_keeps_entryless_invalid_refused() {
    for rel in [
        "samples/programs/algorithms/binary_search_viz/main.omg",
        "samples/programs/algorithms/bubble_sort/main.omg",
        "samples/spec/language/domain_membership_test/local/main.omg",
    ] {
        let res = publish_sample(rel);
        assert!(
            res.is_ok(),
            "expected `{rel}` to select its entry primary_source_id and publish cleanly, got: {:?}",
            res.err()
                .and_then(|errs| errs.first().map(|diag| diag.message.clone()))
        );
    }

    let neg_rel = "samples/programs/interpreters/calculator_rpn/controls/past_top/main.omg";
    let neg_res = publish_sample(neg_rel);
    assert!(
        neg_res.is_err(),
        "entryless intended-invalid `{neg_rel}` must remain refused fail-closed"
    );
}

#[test]
fn recast_float_bits_and_private_acyclic_termination_and_negative_twins() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();

    // 1. Scalar reference recast (`@f32 as @u32`, `@f64 as @u64`) + integer-to-float const coercion:
    assert_sample_publishes("samples/spec/language/named_float_literal_bits/local/main.omg");
    assert!(
        publish_sample_files_via_side_tables(
            &root,
            &["samples/spec/language/named_float_literal_bits/invalid_local/main.omg".to_owned()],
            &product_inputs,
        )
        .is_err(),
        "named_float_literal_bits/invalid_local must fail closed"
    );

    // An explicit opt-out remains part of a private helper's contract even without a cycle.
    let acyclic_source = "machine helper(value: u64) -> u64 {
    value
}
public machine main() -> u64 {
    helper(7u64)
}
";
    assert_portable_publishes(acyclic_source, false);
    let opted_out =
        acyclic_source.replace("-> u64 {\n    value", "-> u64 terminates? {\n    value");
    assert_portable_refuses(
        &opted_out,
        false,
        "guarantees termination but calls `helper`",
    );

    let cyclic_source = "machine spin(value: u64) -> u64 terminates? {
    transition { _ -> spin(value) }
}
public machine main() -> u64 {
    spin(7u64)
}
";
    assert_portable_fails(cyclic_source, false);
}

#[test]
fn inferred_array_equation_call_positive_and_negative_twins() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();

    for pos_rel in [
        "samples/spec/language/inferred_array_equation_call/local/main.omg",
        "samples/spec/language/inferred_array_equation_call/main.omg",
    ] {
        publish_sample_files_via_side_tables(&root, &[pos_rel.to_owned()], &product_inputs)
            .unwrap_or_else(|errs| panic!("expected {pos_rel} to publish cleanly: {errs:?}"));
    }

    let neg_rel = "samples/spec/language/inferred_array_equation_call/invalid_local/main.omg";
    let neg_res =
        publish_sample_files_via_side_tables(&root, &[neg_rel.to_owned()], &product_inputs);
    assert!(
        neg_res.is_err(),
        "expected {neg_rel} to fail closed when array equation does not hold"
    );
}

#[test]
fn storage_location_twins_use_the_selected_place() {
    let source = "
        machine alignment(word: @u64) -> u64
            ensures result == align_of(word)
        { align_of(word) }
        machine main() {
            let word: u64 = 42u64;
            let local: u64 = align_of(word);
            let borrowed: u64 = alignment(@word);
        }
    ";
    let _ = publish_additive_portable(source, false)
        .expect("observe the local and the same borrowed word");
    assert!(
        publish_additive_portable(&source.replace("{ align_of(word) }", "{ 1u64 }"), false)
            .is_err()
    );
    assert!(
        publish_additive_portable("machine main() { let n: u64 = align_of(1u64); }", false)
            .is_err()
    );
    assert!(
        publish_additive_portable(
            "machine main() { let x: u64 = 7u64; let n: address = address_of(x); }",
            false,
        )
        .is_err()
    );
    assert_main_returns_true(
        "
        machine align_of(x: u64) -> u64 { x }
        machine address_of(x: u64) -> u64 { x }
        machine main() -> bool8 { align_of(77u64) == 77u64 && address_of(99u64) == 99u64 }
    ",
    );
}

#[test]
fn trailing_unit_tail_call_signed_rank_and_address_of_twins() {
    for rel in [
        "samples/programs/scientific/exact_contingency_inference/controls/recursive_unit/main.omg",
        "samples/spec/language/nested_machine_signed_rank/local/main.omg",
    ] {
        let _ = publish_sample(rel)
            .unwrap_or_else(|err| panic!("expected positive sample {rel} to publish: {err:?}"));
    }
    let neg_rel = "samples/spec/language/nested_machine_signed_rank/invalid_local/main.omg";
    assert!(
        publish_sample(neg_rel).is_err(),
        "expected {neg_rel} to fail closed on unproved signed rank"
    );

    let address_of_positive = r#"
data Pair { before: u64; count: u64; }
machine main() crashes? Trap {
    mutable value: Pair = Pair { before: 11, count: 73 };
    let whole: address = address_of(@value);
    let member: address = address_of(@value.count);
    match whole == address_of(@value) && member == address_of(@value.count) {
        true -> done(),
        false -> bad()
    };
    machine done() {}
    machine bad() crashes? Trap { crash Trap; }
}
"#;
    let _ = publish_additive_portable(address_of_positive, false)
        .unwrap_or_else(|err| panic!("expected address_of(@place) sample to publish: {err:?}"));

    let non_tail_recursive_unit_negative = r#"
machine countdown(remaining: u64, sink: @mutable u64)
terminates by remaining
requires remaining <= 10
{
    transition remaining > 0 {
        true -> step(remaining, sink),
        false -> done()
    }
    machine step(remaining: u64, sink: @mutable u64)
    requires remaining > 0 && remaining <= 10
    {
        countdown(remaining - 1, sink);
        $sink = 1;
    }
    machine done() {}
}
machine main() {
    mutable sink: u64 = 0;
    countdown(2, @mutable sink);
}
"#;
    assert_portable_fails(non_tail_recursive_unit_negative, false);
}

#[test]
fn public_bodies_infer_service_reach_and_enforce_explicit_ceilings() {
    let source = "
boundary trait Notice { machine send() reaches Notice; }
public machine signal() { Notice::send(); }
public machine main() { signal(); }
";
    let artifact = assert_entry_publishes(source, "main", false);
    let module = artifact.semantic_module();
    assert_eq!(module.machines.len(), 2);
    let reach = &module.interfaces.boundary_machines[0].published_service_ceiling;
    assert_eq!(reach.len(), 1);
    assert_eq!(&module.interfaces.root_service_reach.concrete, reach);
    for machine in &module.machines {
        assert_eq!(&machine.published_service_ceiling, reach);
        assert!(machine.published_synchronous_entries.is_empty());
    }

    for (caller, callee) in [("signal", "Notice::send"), ("main", "signal")] {
        let invalid = source.replace(
            &format!("machine {caller}()"),
            &format!("machine {caller}() reaches none"),
        );
        let errors = publish_additive_portable_for_entry(&invalid, "main", false)
            .expect_err("an explicit empty ceiling must reject direct and transitive reach");
        assert!(
            errors.iter().any(|error| {
                error.message.contains("reaches `none`") && error.message.contains(callee)
            }),
            "{errors:?}"
        );
    }
}

#[test]
fn closed_service_reach_compares_argument_values_across_calls() {
    let source = "
boundary trait Notice<const Tag: u64> { machine send() reaches none; }
machine signal() reaches Notice<17u64> {}
public machine main() reaches Notice<17u64> { signal(); }
";
    let artifact = assert_entry_publishes(source, "main", false);
    let module = artifact.semantic_module();
    assert_eq!(module.interfaces.root_service_reach.concrete.len(), 1);
    let invalid = source.replace(
        "main() reaches Notice<17u64>",
        "main() reaches Notice<29u64>",
    );
    let errors = publish_additive_portable_for_entry(&invalid, "main", false)
        .expect_err("a different application cannot authorize the call");
    assert!(
        errors
            .iter()
            .any(|error| { error.message.contains("reaches") && error.message.contains("signal") }),
        "{errors:?}"
    );
}

#[test]
fn public_forwarding_infers_invocations_without_adding_service_reach() {
    let source = "
boundary trait Notice { machine send() reaches Notice; }
public machine signal() reaches none invokes Notice {}
public machine forward() reaches none { signal(); }
machine main() reaches none { forward(); }
";
    let artifact = assert_entry_publishes(source, "main", false);
    let module = artifact.semantic_module();
    assert_eq!(module.machines.len(), 3);
    for machine in &module.machines {
        assert!(machine.published_service_ceiling.is_empty());
        assert_eq!(machine.published_synchronous_entries.len(), 1);
    }
    let invalid = source.replace("invokes Notice {}", "invokes Notice { Notice::send(); }");
    assert_entry_refuses(&invalid, "main", false, "reaches");
}

#[test]
fn pure_no_use_invokes_service_and_domain_pattern_match_twins() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();
    for rel in [
        "samples/spec/language/checked_asm_compare_preserves/local/main.omg",
        "samples/spec/language/invokes_callable_ceiling/valid/main.omg",
        "samples/spec/language/domain_pattern_match_bound/local/main.omg",
    ] {
        let files = vec![rel.to_owned()];
        publish_sample_files_via_side_tables(&root, &files, &product_inputs)
            .unwrap_or_else(|err| panic!("expected positive sample {rel} to publish: {err:?}"));
    }
    for rel in [
        "samples/spec/language/invokes_callable_ceiling/invalid/main.omg",
        "samples/spec/language/domain_membership_test/invalid_local/main.omg",
    ] {
        let files = vec![rel.to_owned()];
        assert!(
            publish_sample_files_via_side_tables(&root, &files, &product_inputs).is_err(),
            "expected negative sample {rel} to fail closed"
        );
    }
}

#[test]
fn stage03_scalar_binding_domain_check_allows_compound_qualified_expressions() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();
    for (rel, uses_imports) in [
        ("samples/programs/algorithms/longest_run/main.omg", true),
        ("samples/programs/algorithms/maze_flood/main.omg", true),
        (
            "samples/spec/language/selected_scalar_initializer/local/main.omg",
            false,
        ),
    ] {
        let res = if uses_imports {
            publish_sample(rel).map(|_| ())
        } else {
            publish_sample_files_via_side_tables(&root, &[rel.to_owned()], &product_inputs)
                .map(|_| ())
        };
        assert!(
            res.is_ok(),
            "expected `{rel}` to pass Stage 03 domain check and publish cleanly, got: {:?}",
            res.err()
                .and_then(|errs| errs.first().map(|diag| diag.message.clone()))
        );
    }
}

#[test]
fn generic_boundary_const_and_application_arguments_twins() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();
    for rel in [
        "samples/spec/language/simd_lane_bounds/valid/main.omg",
        "samples/spec/language/method_array_operand_inference/local/main.omg",
        "samples/spec/language/method_array_operand_inference/main.omg",
        "samples/spec/language/generic_terminated_array/local/main.omg",
        "samples/spec/language/target_family_open_const/local/main.omg",
        "samples/spec/language/target_family_open_const/target_body/main.omg",
        "samples/spec/language/target_family_callback_guarantee/local/main.omg",
        "samples/spec/language/target_family_callback_guarantee/target_body/main.omg",
        "samples/spec/language/target_family_contract_operand/local/main.omg",
        "samples/spec/language/target_family_contract_operand/target_body/main.omg",
        "samples/spec/language/generic_requirement_statement_call/local/main.omg",
    ] {
        let files = vec![rel.to_owned()];
        publish_sample_files_via_side_tables(&root, &files, &product_inputs)
            .unwrap_or_else(|err| panic!("expected positive sample {rel} to publish: {err:?}"));
    }
    for rel in [
        "samples/spec/language/simd_lane_bounds/invalid/main.omg",
        "samples/spec/language/method_array_operand_inference/invalid_local/main.omg",
        "samples/spec/language/generic_terminated_array/invalid_local/main.omg",
        "samples/spec/language/generic_requirement_statement_call/invalid_local/main.omg",
        "samples/spec/language/target_family_open_const/invalid_local/main.omg",
    ] {
        let files = vec![rel.to_owned()];
        assert!(
            publish_sample_files_via_side_tables(&root, &files, &product_inputs).is_err(),
            "expected negative sample {rel} to fail closed"
        );
    }
}

#[test]
fn side_table_soundness_five_twins() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .ancestors()
        .nth(4)
        .expect("workspace root")
        .to_path_buf();
    let library_root = root.join("source/library");

    // All 5 intended-invalid samples must be refused fail-closed by the side-table pipeline.
    let negative_samples = [
        "samples/spec/language/atomic_param_swap_and_bool/invalid_bound/main.omg",
        "samples/spec/language/generic_requirement_statement_call/invalid_local/main.omg",
        "samples/spec/language/owned_semantic_schema/invalid_local/main.omg",
        "samples/spec/language/task_activation_surface/invalid_unqualified_task/main.omg",
        "samples/spec/language/unannotated_direct_boundary_call/invalid_local/main.omg",
    ];
    for rel in negative_samples {
        let res = publish_sample_entry_with_imports(&root, rel, &library_root);
        assert!(
            res.is_err(),
            "intended-invalid sample `{rel}` must be refused fail-closed"
        );
    }

    // Positive twins for the enforced mechanisms must continue to publish cleanly.
    let positive_samples = [
        "samples/spec/language/owned_semantic_schema/local/main.omg",
        "samples/spec/language/unannotated_direct_boundary_call/local/main.omg",
    ];
    for rel in positive_samples {
        let res = publish_sample_entry_with_imports(&root, rel, &library_root);
        assert!(
            res.is_ok(),
            "positive twin `{rel}` must still publish cleanly: {:?}",
            res.err()
        );
    }

    // Inline positive twins for Atomic<bool in FalseOnly> with qualified operand and
    // generic caller forwarding its own open `@T` parameter.
    let valid_atomic_domain_src = r#"
domain bool8::FalseOnly requires self == false;
data Cells { flag: Atomic<bool8 in FalseOnly>; }
machine write_flag(flag: @Atomic<bool8 in FalseOnly>, value: bool8 in FalseOnly) {
    flag.store(value, NoOrdering);
}
machine main() {
    let cells: Cells;
    write_flag(@cells.flag, false as +FalseOnly);
}
"#;
    assert_portable_publishes(valid_atomic_domain_src, false);

    let valid_generic_ref_src = r#"
machine sink<T>(value: @T, hits: @mutable u64) { $hits = 1; }
machine notify<T>(value: @T, hits: @mutable u64) {
    let held: @T = value;
    sink::<T>(held, hits);
}
machine main() {
    let subject: u64 = 7;
    mutable hits: u64 = 0;
    notify::<u64>(@subject, @mutable hits);
}
"#;
    assert!(
        publish_additive_portable(valid_generic_ref_src, false).is_ok(),
        "generic caller passing `@T` for `@T` must publish cleanly"
    );

    // Verify metadata-based negative classifier distinguishes runtime-trap/positive controls
    // from intended-invalid samples.
    assert!(sample_is_negative_path(
        &root,
        "samples/spec/language/atomic_param_swap_and_bool/invalid_bound/main.omg"
    ));
    assert!(!sample_is_negative_path(
        &root,
        "samples/spec/language/float_comparison_route/invalid_local/main.omg"
    ));
    assert!(!sample_is_negative_path(
        &root,
        "samples/spec/language/atomic_param_swap_and_bool/positive/main.omg"
    ));
}

#[test]
fn nominal_carrier_and_guarded_call_twins() {
    use diagnostics::{CheckingRefusalKind, RefusalKind};
    let root = repo_root();
    let library = root.join("source/library");
    let publish = |case: &str| {
        let path = format!("samples/spec/language/{case}/main.omg");
        publish_additive_sample_entry_for_parity(&root, &path, &library, true, "main").map(|_| ())
    };
    for case in [
        "applied_requirement_indices",
        "applied_requirement_indices/local",
        "applied_requirement_indices/target_body",
        "qualified_field_capacity/local",
        "guarded_call_entry/local",
    ] {
        publish(case).unwrap_or_else(|errors| panic!("{case} {errors:?}"));
    }
    let errors =
        publish("applied_requirement_indices/invalid_local").expect_err("wrong type index");
    assert_diagnostics_contain(
        &errors,
        "this value's type carries `Payload::Tagged` at (Word) and the local it initializes declares `Payload::Tagged` at (Other)",
    );
    assert_diagnostics_contain(&errors, "while reading the body of `forward`");
    for (case, refusal) in [
        (
            "qualified_field_capacity/invalid_local",
            CheckingRefusalKind::UnprovedDataDomain,
        ),
        (
            "guarded_call_entry/invalid_local",
            CheckingRefusalKind::UnprovedCallRequirement,
        ),
    ] {
        let errors = publish(case).expect_err("invalid sample published");
        assert!(
            errors
                .iter()
                .any(|error| error.refusal_kind == Some(RefusalKind::Checking(refusal))),
            "{case} {errors:?}"
        );
    }
}

#[test]
fn record_extent_twins() {
    // The u24 occupies three bytes but needs four-byte alignment. The
    // trailing byte shares the last word. A fixed array uses the full stride.
    assert_main_returns_true(
        "
        data Header { tag: u8; code: u24; flags: u8; }
        data Page { values: [u24; 3]; tail: u8; }
        const HEADER_BYTES: u64 = size_of::<Header>();
        machine main() -> bool8 {
            HEADER_BYTES == 8u64 && align_of::<Header>() == 4u64
                && size_of::<Page>() == 16u64 && align_of::<Page>() == 4u64
        }
        ",
    );
    assert_main_returns_true(
        "
        machine limit() -> u64 { 4 }
        data Block { prefix: u8; body: [u8; limit()]; tail: u8; }
        machine main() -> bool8 {
            size_of::<Block>() == 6u64 && align_of::<Block>() == 1u64
        }
        ",
    );
    assert_main_returns_true(
        "
        machine limit() -> u64 { 4 }
        data Block { body: [u8; limit()]; }
        machine size_of<T>() -> u64 { 77 }
        machine main() -> bool8 { size_of::<Block>() == 77u64 }
        ",
    );
}

#[test]
fn target_extent_twins() {
    use syntax_trees::item::Item;
    use typed_trees_to_prepared_typed_trees::ExplicitProviderBinding;
    let root = repo_root().join("samples/spec/language/target_scoped_constant_realization");
    for case in [
        "",
        "local",
        "target_body",
        "invalid_local",
        "invalid_target_body",
    ] {
        let text = std::fs::read_to_string(root.join(case).join("main.omg")).unwrap();
        let (syntax, sources) = parse_fixture(&text);
        let mut seed = SideTablePipelineRequest::from_syntax_trees(syntax.clone());
        seed.resolution.sources = Some(sources.clone());
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(seed.resolution);
        let symbol = |name: &str| {
            resolved
                .ast
                .root_item_handles()
                .iter()
                .find_map(|&handle| {
                    let ident = match resolved.ast.items.item(handle) {
                        Item::Trait(definition) => &definition.name,
                        Item::Conformance(conformance) => conformance.alias.as_ref()?,
                        _ => return None,
                    };
                    (ident.as_str(&resolved.ast) == name).then(|| {
                        resolved
                            .side_table
                            .item_symbol(&resolved.dense_index, handle)
                            .unwrap()
                            .raw()
                    })
                })
                .unwrap_or_else(|| panic!("provider or requirement {name} missing"))
        };
        let check = |providers: &[&str], source_text: &str| {
            let (syntax, sources) = parse_fixture(source_text);
            let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
            request.resolution.sources = Some(sources);
            request.entry_machine_name = Some("main".into());
            let policies = super::SideTablePolicyBindings {
                providers: providers
                    .iter()
                    .map(|provider| ExplicitProviderBinding {
                        requirement_symbol_id: symbol("Answer"),
                        provider_symbol_id: symbol(provider),
                        kind: prepared_source::side_table::ProviderBindingKind::BoundaryRequirement,
                    })
                    .collect(),
                ..Default::default()
            };
            let checked = super::check_syntax_via_side_tables_with_policies(request, &policies)?;
            checked_program_to_psi::publish_checked_program(
                checked.checked.program(),
                terminal_codec::TerminalPublication::Portable,
                &mut crate::CompileTimings::default(),
            )
            .map(|_| ())
        };
        for (provider, bytes) in [("Small", 4), ("Large", 8)] {
            let result = check(&[provider], &text);
            if case.starts_with("invalid") {
                let errors = result.expect_err("an extent of two cannot discharge observed - 4");
                assert!(
                    errors.iter().any(|error| matches!(
                        error.refusal_kind,
                        Some(diagnostics::RefusalKind::Checking(
                            diagnostics::CheckingRefusalKind::UnprovedOperationSafety
                        ))
                    )),
                    "{case} {provider} {errors:?}"
                );
            } else {
                result.unwrap_or_else(|errors| panic!("{case} {provider} {errors:?}"));
            }
            if case.is_empty() {
                // Both exact subtractions must be safe. Merely proving size >= 4
                // would miss a stale provider choice shared by both targets.
                let exact = text.replace("match size_of", &format!(
                    "let low: u64 = size_of::<Main>() - {bytes}u64; let high: u64 = {bytes}u64 - size_of::<Main>(); match size_of"
                ));
                assert_ne!(exact, text);
                check(&[provider], &exact).unwrap_or_else(|errors| panic!("{provider} {errors:?}"));
            }
        }
        if case.is_empty() {
            let unused = text.replace("size_of::<Main>()", "size_of::<u64>()");
            assert_ne!(unused, text);
            check(&[], &unused).expect("an unrelated layout does not demand the provider");
            let nested = text.replace("size_of::<Main>()", "size_of::<Wrapped>()");
            let nested = format!("{nested}\ndata Wrapped {{ value: Main; }}");
            check(&["Small"], &nested).expect("the selected provider closes the nested extent");
            assert!(
                check(&[], &nested).is_err(),
                "nested extent published without a provider"
            );
            for providers in [&[][..], &["Small", "Large"][..]] {
                assert!(
                    check(providers, &text).is_err(),
                    "unresolved providers {providers:?} published"
                );
            }
        }
    }
}

#[test]
fn trait_param_nominal_domains_and_target_family_contract_twins() {
    for rel in [
        "samples/programs/algorithms/binary_search_viz/main.omg",
        "samples/programs/algorithms/bubble_sort/main.omg",
        "samples/programs/basics/print_number/main.omg",
        "samples/programs/gui/image_viewer/main.omg",
        "samples/spec/language/target_family_callback_guarantee/local/main.omg",
        "samples/spec/language/target_family_callback_guarantee/target_body/main.omg",
        "samples/spec/language/target_family_contract_operand/local/main.omg",
        "samples/spec/language/target_family_contract_operand/target_body/main.omg",
    ] {
        let _ = publish_sample(rel)
            .unwrap_or_else(|err| panic!("expected positive sample {rel} to publish: {err:?}"));
    }
    for rel in [
        "samples/spec/language/task_activation_surface/invalid_unqualified_task/main.omg",
        "samples/spec/language/target_family_callback_guarantee/invalid_local/main.omg",
        "samples/spec/language/target_family_callback_guarantee/invalid_target_body/main.omg",
        "samples/spec/language/target_family_contract_operand/invalid_local/main.omg",
        "samples/spec/language/target_family_contract_operand/invalid_target_body/main.omg",
    ] {
        assert!(
            publish_sample(rel).is_err(),
            "expected negative sample {rel} to fail closed"
        );
    }
}

#[test]
fn reflection_capacity_and_wire_protocol_twins() {
    let run = |rel: &str| publish_sample(rel);

    let pos_rc = run("samples/spec/language/reflection_capacity/local/main.omg");
    assert!(
        pos_rc.is_ok(),
        "expected reflection_capacity/local to publish cleanly, got: {:?}",
        pos_rc.err()
    );

    let neg_rc = run("samples/spec/language/reflection_capacity/invalid_local/main.omg");
    assert!(
        neg_rc.is_err(),
        "expected reflection_capacity/invalid_local to fail closed"
    );

    let wp = run("samples/programs/systems/wire_protocol/main.omg");
    if let Err(diags) = wp {
        assert!(
            !diags.iter().any(|d| matches!(
                d.refusal_kind,
                Some(diagnostics::RefusalKind::Driver(
                    diagnostics::DriverRefusalKind::CompileTimeInvocationFailed
                ))
            )),
            "expected wire_protocol to clear CompileTimeInvocationFailed, got: {diags:?}"
        );
    }
}

fn assert_side_table_twins(sample: &str, positive: &str, negative: &str) {
    let root = repo_root();
    let library = root.join("source/library");
    let publish = |case: &str| {
        let path = format!("samples/spec/language/{sample}/{case}/main.omg");
        publish_additive_sample_entry_for_parity(&root, &path, &library, true, "main")
    };
    let invalid = publish(negative)
        .err()
        .unwrap_or_else(|| panic!("{sample} invalid twin published"));
    let refused = invalid.iter().any(|diagnostic| match sample {
        "some_package_lifetime" => diagnostic.message.contains("package fields must agree"),
        "open_index_distributivity" => {
            diagnostic.message.contains("domain indices must match")
                && diagnostic
                    .message
                    .contains("cannot prove same-family record indices are equal")
        }
        "named_const_callable_family" => {
            diagnostic
                .message
                .contains("expects an array with 5 elements")
                && diagnostic.message.contains("the supplied array has 4")
        }
        _ => matches!(
            diagnostic.refusal_kind,
            Some(diagnostics::RefusalKind::Checking(
                diagnostics::CheckingRefusalKind::UnprovedCallRequirement
            ))
        ),
    });
    assert!(
        refused,
        "{sample} refused for the wrong reason: {invalid:?}"
    );
    let artifact =
        publish(positive).unwrap_or_else(|errors| panic!("{sample} failed to publish: {errors:?}"));
    assert_sealed_psi_artifact(&artifact);
    let outcome = execute_sealed_psi_artifact(&artifact);
    assert!(
        matches!(
            outcome,
            SealedPsiExecutionOutcome::Executed(
                terminal_interpreter::TerminalExecutionStatus::Complete(_)
            )
        ),
        "{sample} did not complete: {outcome:?}"
    );
}

#[test]
fn language_rejection_twins_preserve_the_responsible_obligation() {
    let root = repo_root();
    let library = root.join("source/library");
    for (family, case, expected) in [
        (
            "method_array_operand_inference",
            "returned_reference",
            "storage is changed while a conflicting reference remains live",
        ),
        (
            "nested_machine_invocation",
            "local",
            "this value has scalar carrier `bool` but the machine's result requires `u64`",
        ),
        (
            "outcome_structural_evidence",
            "local",
            "cannot prove ensures contract for exit from pick at statement 1: above(6, gate.threshold)",
        ),
        (
            "reflection_declaration_inspection",
            "local",
            "requirement `type == type` in the signature of `describe`",
        ),
    ] {
        let publish = |variant: &str| {
            let path = format!("samples/spec/language/{family}/{variant}/main.omg");
            publish_additive_sample_entry_for_parity(&root, &path, &library, true, "main")
        };
        let artifact = publish(case).unwrap_or_else(|errors| panic!("{family}: {errors:?}"));
        assert_sealed_psi_artifact(&artifact);
        let errors = publish(&format!("invalid_{case}"))
            .err()
            .unwrap_or_else(|| panic!("{family} accepted invalid twin"));
        assert_diagnostics_contain(&errors, expected);
    }
}

#[test]
fn static_binding_named_const_callable_family() {
    assert_side_table_twins("named_const_callable_family", "local", "invalid_local");
}

#[test]
fn static_binding_machine_tuple_dispatch() {
    assert_side_table_twins("machine_tuple_dispatch", "local", "invalid_local");
}

#[test]
fn static_binding_some_package_lifetime() {
    assert_side_table_twins("some_package_lifetime", "valid", "invalid");
}

#[test]
fn static_binding_open_index_distributivity() {
    assert_side_table_twins("open_index_distributivity", "local", "invalid_local");
}

#[test]
fn static_callback_template_retains_the_declared_contract() {
    let artifact =
        publish_sample("samples/spec/language/static_callback_reach/local/main.omg").unwrap();
    let mut applications = 0;
    for machine in &artifact.view().module().machines {
        if let Some(application) = machine.closed_reach_application.as_ref() {
            let declaration = machine.declaration.as_ref().unwrap();
            assert_eq!(application.template_base_commitment, declaration.contract);
            assert_ne!(application.template_base_commitment, [0; 32]);
            applications += 1;
        }
    }
    assert!(applications > 0);
}

#[test]
fn side_table_conformance_const_and_static_callback_twins() {
    let positive_samples = [
        "samples/spec/language/open_const_implementation/local/main.omg",
        "samples/spec/language/open_const_implementation/main.omg",
        "samples/spec/language/open_record_const_implementation/local/main.omg",
        "samples/spec/language/open_record_const_implementation/main.omg",
        "samples/spec/language/lexical_generic_bound/local/main.omg",
        "samples/spec/language/static_callback_reach/local/main.omg",
    ];
    for rel in positive_samples {
        let res = publish_sample(rel);
        assert!(
            res.is_ok(),
            "positive sample `{rel}` must publish cleanly: {:?}",
            res.err()
        );
    }

    let negative_samples = [
        "samples/spec/language/open_const_implementation/invalid_local/main.omg",
        "samples/spec/language/open_record_const_implementation/invalid_local/main.omg",
        "samples/spec/language/lexical_generic_bound/invalid_local/main.omg",
        "samples/spec/language/static_callback_reach/invalid_local/main.omg",
    ];
    for rel in negative_samples {
        let res = publish_sample(rel);
        assert!(
            res.is_err(),
            "intended-invalid sample `{rel}` must be refused fail-closed"
        );
    }
}

#[test]
fn const_index_zeroed_fields_retain_their_invariants() {
    let source = r#"
data State [copy] { case Idle(ticks: u64); case Running; }
data Counter [copy] requires count < 4 { count: u64; }
data Player [copy] { state: State; counter: Counter; }
machine main() -> u64 {
    let player: Player = Player { .. };
    player.counter.count
}
"#;
    assert_portable_publishes(source, false);
    assert!(publish_additive_portable(&source.replace("count < 4", "count > 0"), false).is_err());
}

#[test]
fn const_index_fixed_array_field_uses_named_argument() {
    let source = r#"
const LIMIT: u64 = 4;
data Buffer<const Capacity: u64> { bytes: [u8; Capacity]; }
machine size<const Capacity: u64>(buffer: @Buffer<Capacity>) -> u64
requires Capacity == 4 { buffer.bytes.length }
machine main() -> u64 {
    let buffer: Buffer<LIMIT> = Buffer { bytes: [1, 2, 3, 4] };
    size::<LIMIT>(@buffer)
}
"#;
    assert_portable_publishes(source, false);
    assert!(
        publish_additive_portable(&source.replace("Capacity == 4", "Capacity == 5"), false)
            .is_err()
    );
}

#[test]
fn const_index_dungeon_crawler_apps_publish() {
    let mut failures = Vec::new();
    for rel in [
        "samples/programs/gui/dungeon_crawler_models/main.omg",
        "samples/programs/gui/dungeon_crawler_smoke/main.omg",
        "samples/programs/gui/dungeon_crawler/windows.omg",
    ] {
        match publish_sample(rel) {
            Ok(artifact) => assert_sealed_psi_artifact(&artifact),
            Err(errors) => failures.push(format!("{rel}: {errors:?}")),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn const_index_record_equations_publish() {
    for rel in [
        "samples/spec/language/inferred_record_equation_call/main.omg",
        "samples/spec/language/inferred_record_equation_call/local/main.omg",
    ] {
        let artifact = publish_sealed_sample(rel);
        let outcome = execute_sealed_psi_artifact(&artifact);
        assert!(
            matches!(
                outcome,
                SealedPsiExecutionOutcome::Executed(
                    terminal_interpreter::TerminalExecutionStatus::Complete(_)
                )
            ),
            "{rel}: {outcome:?}"
        );
    }
}

#[test]
fn const_index_conflicting_record_equation_is_refused() {
    let root = repo_root();
    let rel = "samples/spec/language/inferred_record_equation_call/invalid_local/main.omg";
    let errors = publish_sample(rel).expect_err("EIGHT conflicts with Token<SEVEN>");
    assert!(
        errors.iter().any(|error| matches!(
            error.refusal_kind,
            Some(diagnostics::RefusalKind::Checking(
                diagnostics::CheckingRefusalKind::UnprovedCallRequirement
            ))
        )),
        "{errors:?}"
    );

    // Keep the explicit constructor and call, changing only the selected constant.
    let source = std::fs::read_to_string(root.join(rel)).expect("read negative twin");
    let matched = source.replace("Token<SEVEN>, EIGHT", "Token<SEVEN>, SEVEN");
    assert_portable_publishes(&matched, false);
}

#[test]
fn dimensional_stack_audit_and_voice_period_tracking_twins() {
    for positive in [
        "samples/programs/scientific/dimensional_stack_audit/main.omg",
        "samples/programs/scientific/voice_period_tracking/main.omg",
    ] {
        let res = publish_sample(positive);
        assert!(
            res.is_ok(),
            "expected positive sample {positive} to publish cleanly, got: {:?}",
            res.err()
        );
    }

    for negative in [
        "samples/programs/scientific/dimensional_stack_audit/controls/invalid_contract/main.omg",
        "samples/programs/scientific/voice_period_tracking/controls/type_mismatch/main.omg",
    ] {
        let res = publish_sample(negative);
        assert!(
            res.is_err(),
            "expected negative control {negative} to fail closed"
        );
    }
}

#[test]
fn value_indexed_data_checks_authored_erased_fields() {
    let program = "data Entry [copy] requires value < limit { limit [erased]: u32; value: u32; }
        machine main() -> u32 {
            let item: Entry = Entry { value: 8, limit: 9 };
            item.value
        }";
    assert_portable_publishes(program, false);
    for changed in ["limit: 8", "limit: 7", "value: 9"] {
        assert!(publish_additive_portable(&program.replace("limit: 9", changed), false).is_err());
    }
}

#[test]
fn value_indexed_data_checks_copied_indices() {
    let program = "data Index<Limit: u32> [copy] requires value < Limit { value: u32; }
        machine probe(limit:u32, other:u32)->u32 requires limit>=9 && other>=9 {
            let indexed:Index<limit> = Index{value:8};
            let kept:Index<limit> = indexed;
            kept.value
        }
        machine main()->u32 { probe(9,10) }";
    assert_portable_publishes(program, false);
    assert!(
        publish_additive_portable(
            &program.replace("kept:Index<limit>", "kept:Index<other>"),
            false
        )
        .is_err()
    );
}

#[test]
fn value_indexed_data_publication_and_refusals() {
    use diagnostics::{CheckingRefusalKind, RefusalKind};
    for family in [
        "runtime_index_application",
        "source_indexed_family",
        "source_indexed_binary_tree",
        "source_indexed_type_parameter",
    ] {
        for variant in ["", "local/"] {
            let path = format!("samples/spec/language/{family}/{variant}main.omg");
            assert_sample_publishes(&path);
        }
        let path = format!("samples/spec/language/{family}/invalid_local/main.omg");
        let errors = publish_sample(&path)
            .err()
            .unwrap_or_else(|| panic!("{path} published"));
        let expected = if family == "runtime_index_application" {
            CheckingRefusalKind::UnprovedDataDomain
        } else {
            CheckingRefusalKind::UnprovedLaw
        };
        assert!(
            errors
                .iter()
                .any(|error| error.refusal_kind == Some(RefusalKind::Checking(expected))),
            "{path} must reach the constructor obligation: {errors:?}"
        );
    }
}

#[test]
fn value_indexed_data_refuses_mismatched_evidence_and_invalid_induction() {
    let source = std::fs::read_to_string(
        repo_root().join("samples/spec/language/source_indexed_type_parameter/main.omg"),
    )
    .unwrap();
    assert_portable_publishes(&source, false);
    for (original, changed) in [
        (
            "kept [erased]: Vector<bool8, 1, 7>",
            "kept [erased]: Vector<bool8, 1, 8>",
        ),
        ("bounded::<bool8, 1, 7>", "bounded::<bool8, 1, 8>"),
        ("tail: nil", "tail: true"),
        (
            "::<T, previous, previous_total>(tail)",
            "::<T, previous, previous>(tail)",
        ),
        ("terminates by Length", "terminates by Total"),
        ("<= 10 * embed(Length)", "<= 9 * embed(Length)"),
    ] {
        assert!(source.contains(original));
        let invalid = source.replacen(original, changed, 1);
        assert!(
            publish_additive_portable(&invalid, false).is_err(),
            "accepted {changed}"
        );
    }
}

#[test]
fn stage05_tail_deref_inferred_service_width_named_const_and_record_const_twins() {
    let root = repo_root();
    let library_root = root.join("source").join("library");

    let positive_samples = [
        "samples/spec/language/callback_result_relation/disjoint_write/main.omg",
        "samples/spec/language/dynamic_trait_dispatch/target_body/main.omg",
        "samples/spec/language/indexed_crash_guard/target_body/main.omg",
        "samples/spec/language/integer_width_positive/positive/main.omg",
        "samples/spec/language/data_where_standing/predicate_helper/controls/literal/main.omg",
    ];
    for rel in positive_samples {
        let res = publish_sample_entry_with_imports(&root, rel, &library_root);
        assert!(
            res.is_ok(),
            "positive sample `{rel}` must publish cleanly: {:?}",
            res.err()
        );
    }

    let negative_samples = [
        "samples/spec/language/callback_result_relation/invalid_same_element_write/main.omg",
        "samples/spec/language/callback_result_relation/invalid_overwrite/main.omg",
        "samples/spec/language/indexed_crash_guard/invalid_local/main.omg",
        "samples/spec/language/unannotated_direct_boundary_call/invalid_local/main.omg",
        "samples/spec/language/data_where_standing/predicate_helper/invalid_local/main.omg",
        "samples/spec/language/data_where_standing/predicate_helper/invalid_const_name_window/main.omg",
        "samples/spec/language/data_where_standing/predicate_helper/controls/literal_invalid/main.omg",
        "samples/spec/language/integer_width_positive/invalid_unproved_width/main.omg",
        "samples/spec/language/data_where_standing/write_only/controls/enclosing_array_violation/main.omg",
        "samples/spec/language/data_where_standing/write_only/controls/enclosing_owner_violation/main.omg",
        "samples/spec/language/data_where_standing/write_only/controls/outer_owner_violation/main.omg",
        "samples/spec/language/data_where_standing/write_only/controls/recast_owner_violation/main.omg",
    ];
    for rel in negative_samples {
        let res = publish_sample_entry_with_imports(&root, rel, &library_root);
        assert!(
            res.is_err(),
            "negative twin `{rel}` must be refused fail-closed"
        );
    }

    // Fail-closed negative twin for zero-width integer carrier `u<0>`.
    let invalid_zero_width = r#"
machine keep<const N: u64>(x: u<N>) -> u<N> { x }
machine main() {
    let v: u<0> = keep::<0>(0u64);
}
"#;
    assert_portable_fails(invalid_zero_width, false);
}

#[test]
fn cauchy_const_generic_and_witness_field_stage03_twins() {
    let root = repo_root();
    let library_root = root.join("source/library");
    for rel in [
        "samples/programs/verification/exponential_grid/main.omg",
        "samples/programs/verification/taylor_tail/main.omg",
    ] {
        let entry_path = root.join(rel);
        let mut import_roots = super::SideTableImportRoots::with_library_root(&library_root);
        if let Some(entry_dir) = entry_path.parent() {
            import_roots.register_build_manifest_paths(entry_dir);
        }
        let request = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry_path,
            &import_roots,
            &mut crate::CompileTimings::default(),
        )
        .unwrap_or_else(|err| panic!("failed to load {rel}: {err:?}"));
        let resolved_prog =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        assert!(
            resolved_prog.is_ok(),
            "expected {rel} to pass Stage 02: {:?}",
            resolved_prog.side_table.refusals()
        );
        let typed_prog =
            symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved_prog);
        assert!(
            typed_prog.is_ok(),
            "expected {rel} to pass Stage 03 without TypeMismatch: {:?}",
            typed_prog.refusals()
        );
    }
    // Fail-closed negative twin: mismatched concrete const generic argument (`u16` for `u64`).
    let invalid_source = "data Boxed<const N: u64> { value: u64; }
machine bad<const M: u16>(x: Boxed<M>) -> u64 { x.value }
machine main() -> u64 { 0 }
";
    let (neg_syntax, neg_sources) = parse_fixture_raw(invalid_source);
    let mut neg_request = super::SideTablePipelineRequest::from_syntax_trees(neg_syntax);
    neg_request.resolution.sources = Some(Arc::new(neg_sources));
    let neg_resolved =
        syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(neg_request.resolution);
    let neg_typed =
        symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(neg_resolved);
    assert!(
        neg_typed
            .refusals()
            .iter()
            .any(|refusal| refusal.kind == typed_trees::side_table::TypeRefusalKind::TypeMismatch),
        "expected mismatched const generic argument `u16` for `u64` to fail closed with TypeMismatch, got {:?}",
        neg_typed.refusals()
    );
}

#[test]
fn use_import_tail_structural_law_refusals() {
    let root = repo_root();
    let library = root.join("source/library");
    let mut failures = Vec::new();
    for (program, premise, tautology) in [
        (
            "math_proofs",
            "Bag(items) == Bag(before)",
            "Bag(items) == Bag(items)",
        ),
        (
            "structural_proofs",
            "Succ { prev: right }",
            "Succ { prev: left }",
        ),
    ] {
        let path = format!("samples/programs/verification/{program}/main.omg");
        let source = std::fs::read_to_string(root.join(path)).unwrap();
        let invalid = source.replacen(premise, tautology, 1);
        assert_ne!(invalid, source);
        let directory =
            std::env::temp_dir().join(format!("omega_{program}_{}", std::process::id()));
        std::fs::create_dir_all(&directory).unwrap();
        let entry = directory.join("main.omg");
        std::fs::write(&entry, invalid).unwrap();
        let result = publish_sample_entry_with_imports(&directory, "main.omg", &library);
        std::fs::remove_file(entry).unwrap();
        std::fs::remove_dir(directory).unwrap();
        match result {
            Err(errors)
                if errors
                    .iter()
                    .any(|error| error.message.contains("cannot prove")) => {}
            result => failures.push(format!("{program}: {:?}", result.err())),
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn use_import_tail_structural_laws() {
    let mut failures = Vec::new();
    for program in ["math_proofs", "structural_proofs"] {
        let path = format!("samples/programs/verification/{program}/main.omg");
        if let Err(errors) = publish_sample(&path) {
            failures.push(format!("{path} {errors:?}"));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn use_import_tail_finite_families() {
    let mut failures = Vec::new();
    for family in [
        "finite_family_exclusive_result",
        "finite_family_input_index",
        "finite_family_static_inline_result",
    ] {
        for placement in ["local", "invalid_local"] {
            let path = format!("samples/spec/language/{family}/{placement}/main.omg");
            let result = publish_sample(&path);
            if result.is_ok() != (placement == "local") {
                failures.push(format!("{path} unexpected verdict {:?}", result.err()));
            }
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn use_import_tail_applied_callable_and_float_meaning_twins() {
    let root = repo_root();
    let library = root.join("source/library");
    for family in ["float_meaning_result", "static_callable_type_requirements"] {
        let directory = format!("samples/spec/language/{family}");
        let artifact = publish_sample_entry_with_imports(
            &root,
            &format!("{directory}/local/main.omg"),
            &library,
        )
        .unwrap_or_else(|errors| panic!("{family} must publish: {errors:?}"));
        assert_sealed_psi_artifact(&artifact);
        let errors = publish_sample_entry_with_imports(
            &root,
            &format!("{directory}/invalid_local/main.omg"),
            &library,
        )
        .expect_err("wrong operation or unsatisfied type requirement must fail");
        let reason = if family == "float_meaning_result" {
            "cannot prove ensures contract for exit"
        } else {
            "TypeMismatch"
        };
        assert_diagnostics_contain(&errors, reason);
    }
}

#[test]
fn use_import_tail_recursive_predicate_follows_statement_subjects() {
    let root = repo_root();
    let library = root.join("source/library");
    let path = "samples/programs/verification/verified_sorted_insert/main.omg";
    assert_sample_publishes(path);

    let source = std::fs::read_to_string(root.join(path)).unwrap();
    let unsorted = source.replace("values[2] = 5;", "values[2] = 2;");
    assert_ne!(source, unsorted);
    let directory =
        std::env::temp_dir().join(format!("omega_unsorted_seed_{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let entry = directory.join("main.omg");
    std::fs::write(&entry, unsorted).unwrap();
    let result = publish_sample_entry_with_imports(&directory, "main.omg", &library);
    std::fs::remove_file(entry).unwrap();
    std::fs::remove_dir(directory).unwrap();
    let errors = result.expect_err("an inversion must invalidate the seed guarantee");
    assert!(
        errors.iter().any(|error| error.refusal_kind
            == Some(diagnostics::CheckingRefusalKind::UnprovedGuarantee.into())),
        "{errors:?}"
    );
}

#[test]
fn inherited_default_preserves_invocation_arguments_and_checks_its_body() {
    let source = r#"
trait Read<Value> {
    machine read<const Count: u64>(value: Value) -> u64
    ensures result == Count
    { Count }
    machine echo<Other>(value: Other) -> Other { value }
}
Selected satisfies Read<u8> {}
machine main() crashes? Trap {
    let first: u64 = Selected::read::<7u64>(0u8);
    let second: u64 = Selected::read::<19u64>(0u8);
    let echoed: u64 = Selected::echo::<u64>(second);
    transition first == 7u64 && echoed == 19u64 {
        true -> done(),
        _ -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let artifact = assert_entry_publishes(source, "main", false);
    let execution = execute_sealed_psi_artifact(&artifact);
    assert!(
        matches!(
            execution,
            SealedPsiExecutionOutcome::Executed(
                terminal_interpreter::TerminalExecutionStatus::Complete(_)
            )
        ),
        "{execution:?}"
    );
    let invalid = source.replace("{ Count }", "{ 0u64 }");
    let Err(errors) = publish_additive_portable_for_entry(&invalid, "main", false) else {
        panic!("a false default guarantee must be refused");
    };
    assert!(
        errors.iter().any(|error| error.refusal_kind
            == Some(diagnostics::CheckingRefusalKind::UnprovedGuarantee.into())),
        "{errors:?}"
    );
}

#[test]
fn inherited_supplier_and_numeric_publication_twins() {
    let root = repo_root();
    let library_root = root.join("source/library");
    let aliases = "samples/spec/language/transparent_generic_aliases";
    let scientific = "samples/programs/scientific/w100";
    let mut failures = Vec::new();
    let mut check = |path: String, positive: bool| {
        let entry = format!("{path}/main.omg");
        match publish_additive_sample_entry_for_parity(&root, &entry, &library_root, true, "main") {
            Ok(artifact) if positive => {
                assert_sealed_psi_artifact(&artifact);
                // target_body declares a boundary whose implementation is supplied by Build.
                if entry.starts_with(aliases) && !entry.ends_with("/target_body/main.omg") {
                    let outcome = execute_sealed_psi_artifact(&artifact);
                    if !matches!(
                        outcome,
                        SealedPsiExecutionOutcome::Executed(
                            terminal_interpreter::TerminalExecutionStatus::Complete(_)
                        )
                    ) {
                        failures.push(format!("{entry} did not complete: {outcome:?}"));
                    }
                }
            }
            Ok(_) => failures.push(format!("unexpected publication of {entry}")),
            Err(errors) if positive => failures.push(format!("{entry}: {errors:?}")),
            Err(errors) => {
                let expected = if entry.contains("/invalid_alias/") {
                    "conflicting loans"
                } else {
                    "TypeMismatch"
                };
                if !errors.iter().any(|error| error.message.contains(expected)) {
                    failures.push(format!("{entry} expected {expected}: {errors:?}"));
                }
            }
        }
    };
    check(format!("{aliases}/rhs_captured_supplier"), true);
    check(format!("{aliases}/invalid_rhs_captured_supplier"), false);
    for case in [
        "call_result",
        "const_name",
        "field",
        "match_join",
        "other_machine",
        "other_state",
        "parameter",
        "target_body",
    ] {
        check(format!("{aliases}/rhs_captured_supplier/{case}"), true);
        check(
            format!("{aliases}/rhs_captured_supplier/invalid_{case}"),
            false,
        );
    }
    for (family, first, second, invalid) in [
        (
            "nf02_numeric_accuracy_policy",
            "classification",
            "error_budget",
            "invalid_suffix",
        ),
        (
            "nf03_complex_carrier_ops",
            "phasor_power",
            "quadrature_rotation",
            "invalid_alias",
        ),
    ] {
        check(format!("{scientific}/{family}/{first}"), true);
        check(format!("{scientific}/{family}/{second}"), true);
        check(format!("{scientific}/{family}/{invalid}"), false);
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn transparent_generic_aliases_const_extent_and_captured_supplier_twins() {
    for rel in [
        "samples/spec/language/transparent_generic_aliases/rhs_const_expression/main.omg",
        "samples/spec/language/transparent_generic_aliases/rhs_const_scope/main.omg",
    ] {
        let _ = publish_sample(rel).unwrap_or_else(|errs| {
            panic!("expected transparent generic alias sample `{rel}` to publish cleanly: {errs:?}")
        });
    }
    for rel in [
        "samples/spec/language/transparent_generic_aliases/invalid_rhs_const_expression/main.omg",
        "samples/spec/language/transparent_generic_aliases/invalid_rhs_const_scope/main.omg",
        "samples/spec/language/transparent_generic_aliases/invalid_rhs_captured_supplier/main.omg",
    ] {
        assert!(
            publish_sample(rel).is_err(),
            "expected invalid transparent generic alias sample `{rel}` to fail closed"
        );
    }
}

#[test]
fn stage05_checker_defect_field_where_index_and_atomic_bounded_fetch_twins() {
    let run = |rel: &str| publish_sample(rel);

    for rel in [
        "samples/spec/language/field_where_index/main.omg",
        "samples/spec/language/field_where_index/local/main.omg",
    ] {
        let outcome = run(rel);
        assert!(
            outcome.is_ok(),
            "expected {rel} to publish cleanly via side-table pipeline, got: {:?}",
            outcome.err()
        );
    }

    // Fail-closed negative twin 1: domain-entry literal violating `u32::AtMost<100>` (`101 <= 100` false).
    let neg_atomic = r#"
domain<const Bound: u32> u32::AtMost<Bound> requires self <= Bound;
data Cell { value: Atomic<u32 in AtMost<100>>; }
machine main() {
    let cell: Cell;
    cell.value.store(101 as +AtMost<100>, NoOrdering);
}
"#;
    let neg_atomic_outcome = check_additive_pipeline(neg_atomic);
    assert!(
        neg_atomic_outcome.is_err(),
        "expected `101 as +AtMost<100>` to fail closed in Stage 06"
    );

    // Fail-closed negative twin 2: mismatched const implementation argument must remain distinct.
    let neg_impl_forwarding = r#"
trait Tag { machine mark(); }
Choice<'held, const Index: u64> satisfies Tag { machine mark() {} }
data Holder<const Implementation: Tag> [copy] { value: u64; }
machine observed<'environment, const N: u64>(value: Holder<Choice<'environment, N>>) -> u64 { value.value }
machine main() -> u64 {
    let value: Holder<Choice<'environment, 8u64> > = Holder { value: 42u64 };
    observed::<7u64>(value)
}
"#;
    let neg_impl_outcome = check_additive_pipeline(neg_impl_forwarding);
    assert!(
        neg_impl_outcome.is_err(),
        "expected mismatched `Choice<'environment, 8u64>` vs `observed::<7u64>` to fail closed"
    );
}

fn assert_reviewed_provider_crossing(artifact: &CanonicalTerminalArtifact) {
    let mut module = artifact.view().module().clone();
    // Portable Psi can describe the requirement before installation.
    // Neither execution path has a provider at this point.
    assert!(terminal_codec::first_unreviewed_row(&module, module.entry).is_some());
    assert!(terminal_codec::first_unreviewed_publication_row(&module, module.entry).is_some());
    let execution = &mut module.execution;
    let index = execution
        .suspension_call_plans
        .iter()
        .position(|plan| {
            matches!(
                plan.target,
                terminal_psi::TerminalSuspensionCallTarget::Boundary(_)
            )
        })
        .expect("the provider call suspends with the counter on loan");
    let plan = &mut execution.suspension_call_plans[index];
    assert!(!plan.loans.occurrences.is_empty());
    // Even a matching commitment cannot license a forged loan frontier.
    plan.loans = Default::default();
    execution.suspension_call_sites[index].frontier_commitment =
        terminal_psi::suspension_frontier_commitment(&module.identities, plan);
    assert!(terminal_codec::admit_psi_publication(&module).is_err());
    module.execution.suspension_call_plans.remove(index);
    module.execution.suspension_call_sites.remove(index);
    module.execution.suspension_call_plan_count -= 1;
    assert!(terminal_codec::admit_psi_publication(&module).is_err());
}

#[test]
fn stage05_publication_and_refusal_twins() {
    use diagnostics::CheckingRefusalKind;
    let root = repo_root();
    let library = root.join("source/library");
    let publish = |sample: &str| {
        publish_sample_entry_with_imports(&root, &format!("samples/{sample}"), &library)
    };
    for sample in [
        "spec/language/implementation_region_forwarding/main.omg",
        "spec/language/implementation_region_forwarding/local/main.omg",
        "spec/language/atomic_bounded_fetch/main.omg",
        "spec/language/atomic_bounded_fetch/local/main.omg",
        "programs/scientific/chromatogram_component_fit/main.omg",
        "spec/language/nested_machine_invocation/suspending_cycle/controls/borrowed_backing/main.omg",
        "spec/language/nested_machine_lexicographic_rank/local/main.omg",
    ] {
        let artifact = publish(sample).unwrap_or_else(|errors| panic!("{sample}: {errors:?}"));
        assert_sealed_psi_artifact(&artifact);
        if sample.contains("borrowed_backing") {
            assert_reviewed_provider_crossing(&artifact);
        }
    }
    let assert_refused =
        |case: &str,
         result: Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>>,
         kind,
         reason: &str| {
            let Err(errors) = result else {
                panic!("{case} unexpectedly published")
            };
            assert!(
                errors.iter().any(|diagnostic| diagnostic.refusal_kind
                    == Some(diagnostics::RefusalKind::Checking(kind))
                    && diagnostic.message.contains(reason)),
                "{case}: {errors:?}"
            );
        };
    for (sample, kind, reason) in [
        (
            "spec/language/implementation_region_forwarding/invalid_local/main.omg",
            CheckingRefusalKind::RuleViolation,
            "captured region",
        ),
        (
            "spec/language/atomic_bounded_fetch/invalid_local/main.omg",
            CheckingRefusalKind::UnprovedArrivalInvariant,
            "AtMost",
        ),
        (
            "programs/scientific/chromatogram_component_fit/controls/intended_invalid/invalid.omg",
            CheckingRefusalKind::UnprovedCallRequirement,
            "index `5`",
        ),
        (
            "spec/language/nested_machine_invocation/suspending_cycle/invalid_local/main.omg",
            CheckingRefusalKind::RuleViolation,
            "call may suspend",
        ),
        (
            "spec/language/nested_machine_lexicographic_rank/invalid_local/main.omg",
            CheckingRefusalKind::UnprovedTermination,
            "measure decreases",
        ),
    ] {
        assert_refused(sample, publish(sample), kind, reason);
    }
    // Stage 03 now rejects the mismatched implementation before Stage 05.
    // Require both sides of the contract, at the argument and the returned call.
    let source = std::fs::read_to_string(
        root.join("samples/spec/language/implementation_region_forwarding/main.omg"),
    )
    .unwrap();
    let call = "forward::<8u64>(value)";
    let invalid = source.replace("forward::<N>(value)", call);
    let errors = publish_additive_portable_for_entry(&invalid, "main", true)
        .expect_err("different generic implementations must not publish");
    for (expression, expected) in [
        (
            "value",
            "the parameter expects `Holder<Choice<8>>` but got `Holder<Choice<N>>`",
        ),
        (
            call,
            "the machine's result expects `Holder<Choice<N>>` but got `Holder<Choice<8>>`",
        ),
    ] {
        assert!(
            errors.iter().any(|error| error.message.contains(expected)
                && error
                    .message
                    .contains("these types select different implementations (TypeMismatch)")
                && error
                    .source_span
                    .is_some_and(|source| invalid.get(source.span.start..source.span.end)
                        == Some(expression))),
            "{errors:?}"
        );
    }
    for (sample, from, to, kind, reason) in [
        (
            "atomic_bounded_fetch",
            "fetch_and(mask",
            "fetch_or(mask",
            CheckingRefusalKind::IncompleteProof,
            "atomic update",
        ),
        (
            "atomic_bounded_fetch",
            "store(99 as + AtMost<100>",
            "store(99 as + AtMost<101>",
            CheckingRefusalKind::RuleViolation,
            "exact resident type",
        ),
    ] {
        let source =
            std::fs::read_to_string(root.join(format!("samples/spec/language/{sample}/main.omg")))
                .unwrap();
        assert!(source.contains(from));
        let outcome = publish_additive_portable_for_entry(&source.replace(from, to), "main", true);
        assert_refused(to, outcome, kind, reason);
    }
}

#[test]
fn stage05_checker_defect_ranking_literal_and_qualified_slice_twins() {
    for rel in [
        "samples/programs/arithmetic/recursive_sum/main.omg",
        "samples/programs/collections/subslice_sum/main.omg",
        "samples/programs/collections/heat_grid/main.omg",
        "samples/programs/arithmetic/dot_product/main.omg",
        "samples/programs/algorithms/horner_eval/main.omg",
        "samples/programs/collections/segmented_packet_checksum/main.omg",
    ] {
        let outcome = publish_sample(rel);
        assert!(
            outcome.is_ok(),
            "expected {rel} to publish cleanly via side-table pipeline, got: {:?}",
            outcome.err()
        );
    }

    // Fail-closed negative twin 1: non-increasing u32 cursor under `Nat::IncreasingTo(3)`
    // must be refused by Stage 06 termination checking (not accepted or mis-typed).
    let neg_ranking = r#"
machine stall(y: u32)
requires y <= 2
terminates by y -> Nat::IncreasingTo(3)
{
    transition y < 2 {
        true -> stall(y),
        _ -> done()
    }
    machine done() {}
}
machine main() { stall(0); }
"#;
    assert_pipeline_fails(neg_ranking);

    // Fail-closed negative twin 2: passing a plain `@[i32]` slice to a parameter requiring
    // `@[i32 in Wrapping]` must fail closed rather than dropping the element policy.
    let neg_slice_policy = r#"
domain i32::Positive requires self > 0;
data Boxed { arr: [i32; 2]; }
machine take(s: @[i32 in Positive]) -> i32 { s[0] as -Positive }
machine main() -> i32 {
    mutable b: Boxed;
    b.arr[0] = 1;
    b.arr[1] = 2;
    let s: @[i32] = @b.arr[..];
    take(s)
}
"#;
    assert_pipeline_fails(neg_slice_policy);
}

#[test]
fn stage06_unproved_guarantee_byte_predicates_and_conformance_bool_twins() {
    for rel in [
        "samples/programs/basics/text_greeting/main.omg",
        "samples/programs/systems/status_report/main.omg",
        "samples/programs/text/string_catalog/main.omg",
        "samples/spec/language/static_evidence_premise/local/main.omg",
    ] {
        let outcome = publish_sample(rel);
        assert!(
            outcome.is_ok(),
            "expected {rel} to publish cleanly via side-table pipeline, got: {:?}",
            outcome.err()
        );
    }

    // Fail-closed negative twin 1: `NoKept` returns `false`, so `project::<NoKept>(true)`
    // must fail closed on `requires Proof::holds(kept)`.
    let neg_premise = r#"
trait Kept {
    machine holds(value: bool8) -> bool8 reaches none;
}
machine no_holds(value: bool8) -> bool8 { false }
NoKept satisfies Kept {
    machine holds(value: bool8) -> bool8 { no_holds(value) }
}
machine project<const Proof: Kept>(kept: bool8) -> bool8
requires kept == true
requires Proof::holds(kept)
ensures result == Proof::holds(kept)
{
    Proof::holds(kept)
}
machine main() -> bool8 {
    project::<NoKept>(true)
}
"#;
    assert_pipeline_fails(neg_premise);

    // Fail-closed negative twin 2: a fixed `[u8; 8]` field without an `Ascii` invariant
    // must NOT satisfy `ensures result in Ascii` via `EstablishElementView` or `ByteSequenceSubslice`.
    let neg_unqualified_bytes = r#"
public machine ascii_only(bytes: @[u8]) -> bool8 reaches none;
domain [u8]::Ascii requires ascii_only(@self[..]);
data RawBuffer requires used <= 8 { storage: [u8; 8]; used: u64; }
machine bad_live(buffer: @RawBuffer) -> @[u8] in Ascii {
    let prefix: @[u8] = @buffer.storage[..buffer.used];
    prefix as +Ascii
}
machine main() {
    mutable b: RawBuffer;
    b.used = 0;
    _ = bad_live(@b);
}
"#;
    assert_pipeline_fails(neg_unqualified_bytes);
}

#[test]
fn stage03_alias_const_params_open_array_const_args_and_atomic_zero_omission_twins() {
    let root = repo_root();
    let library_root = root.join("source/library");

    // Positive 1: open const-array generic arguments and unqualified AtomicCell `{ .. }`
    // zero-omission publish cleanly through Stage 07.
    for rel in [
        "samples/spec/language/open_array_const_implementation/main.omg",
        "samples/spec/language/open_array_const_implementation/local/main.omg",
        "samples/spec/language/case_payload_atomic/main.omg",
    ] {
        let outcome = publish_sample(rel);
        assert!(
            outcome.is_ok(),
            "expected {rel} to publish cleanly through Stage 07, got: {:?}",
            outcome.err()
        );
    }

    // Positive 2: `bounded_activation` (importing `activation.omg` + `task.omg` with
    // cross-file `TypeAlias` const generic parameter `TaskWorker<Arguments, R>`) passes
    // Stage 02 + Stage 03 with zero TypeMismatch refusals.
    for rel in [
        "samples/spec/language/bounded_activation/main.omg",
        "samples/spec/language/bounded_activation/local/main.omg",
    ] {
        let entry_path = root.join(rel);
        let mut import_roots = super::SideTableImportRoots::with_library_root(&library_root);
        if let Some(entry_dir) = entry_path.parent() {
            import_roots.register_build_manifest_paths(entry_dir);
        }
        let request = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry_path,
            &import_roots,
            &mut crate::CompileTimings::default(),
        )
        .unwrap_or_else(|err| panic!("failed to load {rel}: {err:?}"));
        let resolved =
            syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
        assert!(
            resolved.is_ok(),
            "expected {rel} to pass Stage 02: {:?}",
            resolved.side_table.refusals()
        );
        let typed = symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram::from_resolved_program(
            resolved,
        );
        assert!(
            typed.typed.is_ok(),
            "expected {rel} to pass Stage 03 without TypeMismatch: {:?}",
            typed.typed.refusals()
        );
    }

    // Negative twin 1: narrow-width integer literal overflow in const-array generic argument
    // must still fail closed in Stage 03.
    let neg_overflow =
        "machine take<const A: [u7; 2]>() {} public machine main() { take::<([5u7, 128u7])>(); }";
    assert_pipeline_fails(neg_overflow);

    // Negative twin 2: mismatched const-array length in generic argument must fail closed.
    let neg_len = "machine take<const A: [u64; 2]>() {} public machine main() { take::<([1u64, 2u64, 3u64])>(); }";
    assert_pipeline_fails(neg_len);
}

#[test]
fn scientific_integer_and_slice_obligations() {
    use diagnostics::CheckingRefusalKind::{UnprovedCallRequirement, UnprovedOperationSafety};

    let check_twins = |valid: &str, invalid: &str, refusal: diagnostics::CheckingRefusalKind| {
        assert_pipeline_accepts(valid);
        let errors = check_additive_pipeline(invalid)
            .err()
            .expect("invalid twin passed");
        assert_eq!(
            errors[0].refusal_kind,
            Some(refusal.into()),
            "{invalid}: {errors:?}"
        );
    };

    check_twins(
        "machine main() -> i32 { 0 - 1 }",
        "machine main() -> u64 { 0 - 1 }",
        UnprovedOperationSafety,
    );
    let slice = |start: i32, end: i32| {
        format!(
            r#"
        machine main() {{
            let values: [i32; 3] = [1, 2, 3];
            let start: i32 = {start};
            let end: i32 = {end};
            let part: @[i32] = @values[start..end];
        }}
    "#
        )
    };
    check_twins(&slice(1, 3), &slice(1, 4), UnprovedCallRequirement);
    check_twins(&slice(1, 3), &slice(-1, 3), UnprovedOperationSafety);
}

#[test]
fn scientific_programs_publish_and_controls_fail_at_their_obligations() {
    use diagnostics::CheckingRefusalKind::{
        UnclosedInvariantWindow, UnprovedArrivalInvariant, UnprovedCallRequirement,
        UnprovedOperationSafety,
    };

    let publish = |entry: &str| {
        let path = format!("samples/programs/scientific/{entry}");
        publish_sample(&path)
    };
    for sample in [
        "bounded_sequence_alignment",
        "d_optimal_calibration_design",
        "finite_horizon_controller",
        "instrument_hysteresis",
        "layered_toolpath_coverage",
        "qpcr_standard_curve",
        "resource_scheduler",
        "watershed_spill_analysis",
    ] {
        let artifact = publish(&format!("{sample}/main.omg"))
            .unwrap_or_else(|errors| panic!("{sample}: {errors:?}"));
        assert!(artifact.semantic_bytes().starts_with(b"PSITERM\0"));
    }
    for (entry, refusal) in [
        (
            "bounded_sequence_alignment/invalid/out_of_bounds.omg",
            UnprovedCallRequirement,
        ),
        (
            "d_optimal_calibration_design/controls/candidate_bound/main.omg",
            UnprovedCallRequirement,
        ),
        (
            "invalid_finite_horizon_controller/main.omg",
            UnprovedCallRequirement,
        ),
        (
            "invalid_instrument_hysteresis_intended/main.omg",
            UnclosedInvariantWindow,
        ),
        (
            "layered_toolpath_coverage/controls/out_of_bounds/main.omg",
            UnprovedCallRequirement,
        ),
        (
            "qpcr_standard_curve/controls/standard_bound/main.omg",
            UnprovedCallRequirement,
        ),
        (
            "resource_scheduler/intended_invalid/invalid.omg",
            UnprovedCallRequirement,
        ),
        (
            "watershed_spill_analysis/intended_invalid/invalid.omg",
            UnprovedCallRequirement,
        ),
        (
            "invalid_gravimetric_mixture/main.omg",
            UnprovedArrivalInvariant,
        ),
        (
            "invalid_pareto_experiment_selection_source/main.omg",
            UnprovedOperationSafety,
        ),
    ] {
        let errors = publish(entry)
            .err()
            .unwrap_or_else(|| panic!("{entry} published"));
        // A signed index can require both a representable cast and an in-bounds proof.
        // Require the sample's obligation independently of diagnostic ordering.
        assert!(
            errors
                .iter()
                .any(|error| error.refusal_kind == Some(refusal.into()))
                && errors.iter().all(|error| error.refusal_kind
                    != Some(diagnostics::CheckingRefusalKind::CheckerDefect.into())),
            "{entry}: {errors:?}"
        );
    }
}

#[test]
fn exponential_grid_and_core_nat_math_term_twins() {
    let root = repo_root();
    let library = root.join("source/library");

    // 1. `exponential_grid/arithmetic.omg` lowers through Stage 05/06 cleanly on pure side-tables.
    assert_sample_publishes("samples/programs/verification/exponential_grid/arithmetic.omg");

    // 2. Positive/negative twin for core `|nat|::add`, `|nat|::mul`, `as |nat|::Nat`, and
    //    `Nat::Zero`/`Nat::Succ` inside `|proof|::Identity::<|nat|::Nat>(...)`.
    let positive_source = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;

let StepEq(a: |nat|::Nat, b: |nat|::Nat, total: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(
        |nat|::add(|nat|::mul(a, |nat|::Nat::Succ { prev: |nat|::Nat::Zero }), b),
        |nat|::add(total, |nat|::Nat::Zero)
    );

public machine check_step(a: u64, b: u64) -> u64
    requires a <= 1000, b <= 1000
    ensures StepEq(embed(a) as |nat|::Nat, embed(b) as |nat|::Nat, embed(result) as |nat|::Nat)
{
    transition { _ -> a + b }
}
"#;
    let negative_false_equation = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;

let StepEq(a: |nat|::Nat, b: |nat|::Nat, total: |nat|::Nat): |proof|::Type<0> =
    |proof|::Identity::<|nat|::Nat>(
        |nat|::add(|nat|::mul(a, |nat|::Nat::Succ { prev: |nat|::Nat::Zero }), b),
        |nat|::add(total, |nat|::Nat::Zero)
    );

public machine check_step(a: u64, b: u64) -> u64
    requires a <= 1000, b <= 1000
    ensures StepEq(embed(a) as |nat|::Nat, embed(b) as |nat|::Nat, embed(result) as |nat|::Nat)
{
    transition { _ -> a + b + 1 }
}
"#;
    let negative_non_core_call = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;

machine fake_add(a: |nat|::Nat, b: |nat|::Nat) -> |nat|::Nat {
    transition a {
        |nat|::Nat::Zero -> b,
        |nat|::Nat::Succ { prev } -> b
    }
}

public machine check_fake(a: u64, b: u64) -> u64
    requires a <= 1000, b <= 1000
    ensures |proof|::Identity::<|nat|::Nat>(
        fake_add(embed(a) as |nat|::Nat, embed(b) as |nat|::Nat),
        embed(result) as |nat|::Nat
    )
{
    transition { _ -> a + b }
}
"#;
    let negative_signed_cast_to_nat = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;

public machine check_signed(a: i64) -> i64
    ensures |proof|::Identity::<|nat|::Nat>(
        embed(a) as |nat|::Nat,
        embed(result) as |nat|::Nat
    )
{
    transition { _ -> a }
}
"#;

    let temp_dir = create_unique_temp_dir("omega_core_nat_math_twins");
    let run_inline = |name: &str, src: &str| {
        let entry = temp_dir.join(format!("{name}.omg"));
        std::fs::write(&entry, src).expect("write test case");
        let request = load_entry_request_with_library(&entry, &library)?;
        publish_syntax_via_side_tables(request)
    };

    let _ = run_inline("positive", positive_source)
        .unwrap_or_else(|errors| panic!("positive core nat math twin must publish: {errors:?}"));

    // Two files export the same equation name. Only the selected definition
    // states the equality proved by this machine.
    let (declarations, machine) = positive_source.split_once("public machine").unwrap();
    let equation = declarations.replace("let StepEq", "public let StepEq");
    std::fs::write(temp_dir.join("sum.omg"), &equation).unwrap();
    std::fs::write(
        temp_dir.join("other.omg"),
        equation.replace("add(total,", "add(a,"),
    )
    .unwrap();
    let imported = format!(
        "use sum.omg; use other.omg; use {{omega}}/language/core/math/nat.omg; public machine{}",
        machine.replace("ensures StepEq", "ensures |sum|::StepEq")
    );
    let selected =
        run_inline("selected", &imported).expect("use the selected equation even with a namesake");
    assert!(selected.evidence().is_some());
    let wrong = run_inline("wrong", &imported.replace("|sum|", "|other|"))
        .expect_err("the other equation is false for nonzero b");
    assert!(
        wrong.iter().any(|error| error.refusal_kind
            == Some(diagnostics::CheckingRefusalKind::UnprovedGuarantee.into())),
        "{wrong:?}"
    );

    let false_eq_errors = run_inline("negative_false_eq", negative_false_equation)
        .expect_err("false core nat identity must be refused");
    assert!(
        false_eq_errors.iter().any(|error| {
            error.refusal_kind == Some(diagnostics::CheckingRefusalKind::UnprovedGuarantee.into())
        }),
        "expected UnprovedGuarantee for false nat identity, got: {false_eq_errors:?}"
    );

    let non_core_errors = run_inline("negative_non_core", negative_non_core_call)
        .expect_err("non-core call in Nat identity must be refused fail-closed");
    assert!(
        !non_core_errors.is_empty(),
        "expected fail-closed refusal for non-core call in Nat identity"
    );

    let signed_cast_errors = run_inline("negative_signed_cast", negative_signed_cast_to_nat)
        .expect_err("signed embed cast to Nat must be refused fail-closed");
    assert!(
        !signed_cast_errors.is_empty(),
        "expected fail-closed refusal for signed embed cast to Nat"
    );

    let negative_literal_cast_to_nat = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;

public machine check_neg_lit() -> u64
    ensures |proof|::Identity::<|nat|::Nat>(
        (-1) as |nat|::Nat,
        |nat|::Nat::Zero
    )
{
    transition { _ -> 0 }
}
"#;
    let neg_lit_errors = run_inline("negative_lit_cast", negative_literal_cast_to_nat)
        .expect_err("negative literal cast to Nat must be refused fail-closed");
    assert!(
        !neg_lit_errors.is_empty(),
        "expected fail-closed refusal for negative literal cast to Nat"
    );

    let negative_saturating_sub_call = r#"
use {omega}/language/core/proof/foundation.omg as proof;
use {omega}/language/core/math/nat.omg;

public machine check_sat_sub(a: u64, b: u64) -> u64
    ensures |proof|::Identity::<|nat|::Nat>(
        |nat|::saturating_sub(embed(a) as |nat|::Nat, embed(b) as |nat|::Nat),
        embed(result) as |nat|::Nat
    )
{
    transition { _ -> 0 }
}
"#;
    let sat_sub_errors = run_inline("negative_sat_sub", negative_saturating_sub_call).expect_err(
        "core nat saturating_sub in mathematical integer term must be refused fail-closed",
    );
    assert!(
        !sat_sub_errors.is_empty(),
        "expected fail-closed refusal for saturating_sub in Nat identity"
    );

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn named_access_policy_rules_and_generic_domain_twins() {
    let root = repo_root();
    let library = root.join("source/library");
    let temp_dir = create_unique_temp_dir("omega_named_access_policy_twins");
    let publish_inline = |name: &str,
                          src: &str|
     -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
        let entry = temp_dir.join(format!("{name}.omg"));
        std::fs::write(&entry, src).expect("write test case");
        let request = load_entry_request_with_library(&entry, &library)?;
        let produced = publish_syntax_via_side_tables(request)?;
        assert!(produced.evidence().is_some());
        produced.into_portable_publication().map_err(|error| {
            vec![diagnostics::Diagnostic::error(format!(
                "additive portable publication seal failed: {error:?}"
            ))]
        })
    };

    let positive_cursor = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Cursor {
    handle: u64;
    offset: u64;
}

public domain Cursor::Open access CursorAccess;
CursorAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema,
            |layout|::Issuance::Only { routes: [|reflect|::callable(Store::open)] }
        );
        |access|::allow_writers(@mutable plan, schema, [|reflect|::callable(Store::next)]);
        |access|::allow_writers(@mutable plan, |reflect|::field(Cursor::handle), []);
        |access|::allow_readers(
            @mutable plan,
            |reflect|::field(Cursor::handle),
            [|reflect|::callable(Store::next), |reflect|::callable(Store::close)]
        );
        plan
    }
}

public boundary trait Store {
    machine open() -> Cursor in Cursor::Open reaches none;
    machine next(cursor: @mutable Cursor in Cursor::Open) -> u64 reaches none;
    machine close(cursor: Cursor in Cursor::Open) reaches none;
}

public machine main(cursor: Cursor in Cursor::Open) -> u64 {
    cursor.offset
}
"#;
    let artifact = publish_inline("positive_cursor", positive_cursor).unwrap_or_else(|errors| {
        panic!("positive named AccessPolicy cursor must publish: {errors:?}")
    });
    assert_sealed_psi_artifact(&artifact);
    let cursor_domain = artifact
        .view()
        .module()
        .types
        .structural_domains
        .iter()
        .find(|domain| domain.access_policy.is_some())
        .expect("Cursor::Open must publish a StructuralDomainAccessPlan");
    let plan = cursor_domain.access_policy.as_ref().unwrap();
    assert_eq!(plan.readers.len(), 1);
    assert_eq!(plan.writers.len(), 2);

    let module = artifact.view().module();
    for (_, callers) in plan.readers.iter().chain(&plan.writers) {
        for (_, route) in callers {
            let terminal_psi::StructuralEstablishmentRoute::BoundaryRequirement {
                declaration,
                requirement_identity,
            } = route
            else {
                panic!("Store access must be granted through a boundary requirement");
            };
            let method = module
                .interfaces
                .boundary_machines
                .iter()
                .find(|method| method.identity == *requirement_identity)
                .and_then(|method| method.declaration.as_ref())
                .expect("a Store method must carry its declaration");
            assert_eq!(declaration, &method.source.state);
        }
    }

    let negative_unauthorized_read = positive_cursor.replace("cursor.offset", "cursor.handle");
    let read_errors = publish_inline("negative_read", &negative_unauthorized_read)
        .expect_err("unauthorized read of sealed Cursor::handle must be refused");
    assert!(
        !read_errors.is_empty(),
        "expected refusal for unauthorized Cursor::handle read"
    );

    let negative_unauthorized_write = positive_cursor.replace(
        "public machine main(cursor: Cursor in Cursor::Open) -> u64 {\n    cursor.offset\n}",
        "public machine main(cursor: Cursor in Cursor::Open) -> u64 {\n    mutable local_cursor: Cursor in Cursor::Open = move cursor;\n    local_cursor.offset = 1;\n    local_cursor.offset\n}",
    );
    let write_errors = publish_inline("negative_write", &negative_unauthorized_write)
        .expect_err("unauthorized write to sealed Cursor must be refused");
    assert!(
        !write_errors.is_empty(),
        "expected refusal for unauthorized Cursor write"
    );

    let negative_wrong_owner = format!(
        "public data Other {{ handle: u64; }}\n{}",
        positive_cursor.replace("Cursor::handle", "Other::handle")
    );
    let owner_errors = publish_inline("negative_owner", &negative_wrong_owner)
        .expect_err("field rule naming another data type must fail closed");
    assert!(
        !owner_errors.is_empty(),
        "expected fail-closed refusal for mismatched field owner"
    );

    let positive_generic = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Box<T> {
    value: u64;
}

public BoxLiveAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema,
            |layout|::Issuance::Only { routes: [|reflect|::callable(make)] }
        );
        |access|::allow_writers(@mutable plan, schema, []);
        plan
    }
}

public domain<T> Box<T>::Live<T> access BoxLiveAccess;

public machine make<T>(v: u64) -> Box<T> in Live<T> {
    let boxed: Box<T> = Box { value: v };
    boxed as +Box::Live<T>
}

public machine main() -> u64 {
    let boxed: Box<u64> in Box::Live<u64> = make::<u64>(7);
    boxed.value
}
"#;
    let generic_artifact =
        publish_inline("positive_generic", positive_generic).unwrap_or_else(|errors| {
            panic!("positive generic AccessPolicy domain must publish: {errors:?}")
        });
    assert_sealed_psi_artifact(&generic_artifact);

    let negative_generic_forge = positive_generic.replace(
        "let boxed: Box<u64> in Box::Live<u64> = make::<u64>(7);",
        "let raw: Box<u64> = Box { value: 7 };\n    let boxed: Box<u64> in Box::Live<u64> = raw as +Box::Live<u64>;",
    );
    let forge_errors = publish_inline("negative_generic_forge", &negative_generic_forge)
        .expect_err("unauthorized issuer for generic Box::Live<u64> must be refused");
    assert!(
        !forge_errors.is_empty(),
        "expected Stage 06 refusal for unauthorized generic issuer"
    );

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn short_circuit_boolean_preserves_left_operand_observations_and_obligations() {
    use diagnostics::CheckingRefusalKind::{UnprovedCallRequirement, UnprovedOperationSafety};

    // 1. Negative + positive twins: `lhs || true` and `lhs && false` must preserve
    //    operation safety obligations in `lhs` rather than folding `lhs` away.
    for (operator, rhs) in [("||", "true"), ("&&", "false")] {
        let negative_div = format!(
            "public machine main(divisor: u64) -> bool8 {{ (10u64 / divisor == 2u64) {operator} {rhs} }}"
        );
        let errors = check_additive_pipeline(&negative_div)
            .err()
            .unwrap_or_else(|| {
                panic!("unproved division on lhs of `{operator} {rhs}` must be refused")
            });
        assert!(
            errors
                .iter()
                .any(|error| error.refusal_kind == Some(UnprovedOperationSafety.into())),
            "expected UnprovedOperationSafety for `{operator} {rhs}`, got: {errors:?}"
        );

        let positive_div = format!(
            "public machine main(divisor: u64) -> bool8 requires divisor > 0u64 {{ (10u64 / divisor == 2u64) {operator} {rhs} }}"
        );
        assert_pipeline_accepts(&positive_div);

        let negative_call = format!(
            r#"
machine require_positive(value: u64) -> bool8
    requires value > 0u64
{{
    value == 1u64
}}

public machine main(value: u64) -> bool8 {{
    require_positive(value) {operator} {rhs}
}}
"#
        );
        let call_errors = check_additive_pipeline(&negative_call)
            .err()
            .unwrap_or_else(|| {
                panic!("unproved call requirement on lhs of `{operator} {rhs}` must be refused")
            });
        assert!(
            call_errors
                .iter()
                .any(|error| error.refusal_kind == Some(UnprovedCallRequirement.into())),
            "expected UnprovedCallRequirement for `{operator} {rhs}`, got: {call_errors:?}"
        );

        let positive_call = format!(
            r#"
machine require_positive(value: u64) -> bool8
    requires value > 0u64
{{
    value == 1u64
}}

public machine main(value: u64) -> bool8
    requires value > 0u64
{{
    require_positive(value) {operator} {rhs}
}}
"#
        );
        assert_pipeline_accepts(&positive_call);
    }

    // 2. Runtime side-effect preservation: `lhs || true` and `lhs && false` must
    //    still execute `lhs`, while `true || rhs` and `false && rhs` short-circuit `rhs`.
    let side_effects_source = r#"
machine bump_and_false(hits: @mutable u64) -> bool8 {
    $hits = $hits +% 1u64;
    false
}

machine bump_and_true(hits: @mutable u64) -> bool8 {
    $hits = $hits +% 1u64;
    true
}

public machine main() -> bool8 {
    mutable evaluated_hits: u64 = 0u64;
    let first: bool8 = bump_and_false(@mutable evaluated_hits) || true;
    let second: bool8 = bump_and_true(@mutable evaluated_hits) && false;

    mutable skipped_hits: u64 = 0u64;
    let third: bool8 = true || bump_and_true(@mutable skipped_hits);
    let fourth: bool8 = false && bump_and_true(@mutable skipped_hits);

    first && !second && third && !fourth && evaluated_hits == 2u64 && skipped_hits == 0u64
}
"#;
    assert_main_returns_true(side_effects_source);

    // 3. Constant-left short-circuiting still skips `rhs` obligations (used by generic
    //    type-equality guards like `T == u64 && ...`).
    for (lhs, operator) in [("true", "||"), ("false", "&&")] {
        let short_circuited = format!(
            "public machine main(divisor: u64) -> bool8 {{ {lhs} {operator} (10u64 / divisor == 2u64) }}"
        );
        assert_pipeline_accepts(&short_circuited);
    }
}

fn publish_with_optimizations(
    source_text: &str,
    optimizations: PsiOptimizationSelections,
) -> CanonicalTerminalArtifact {
    let (syntax, sources) = parse_fixture_raw(source_text);
    let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
    request.resolution.sources = Some(Arc::new(sources));
    request.optimization = optimizations;
    let produced = publish_syntax_via_side_tables(request)
        .unwrap_or_else(|errors| panic!("publication failed: {errors:?}"));
    produced
        .into_portable_publication()
        .expect("portable publication seal must succeed")
}

#[test]
fn crash_guard_survives_branch_cleanup_and_dead_scalar_elimination() {
    use optimization::PsiOptimization;

    // Matching false unwraps the comparison and swaps the outgoing edges.
    // Only the crash site's predicate still needs the original condition.
    let source = r#"
public machine main(value: u64) crashes? Trap {
    match value <= 1024 {
        false -> { crash Trap; },
        true -> {}
    };
}
"#;
    let passes = PsiOptimizationSelections::new([
        PsiOptimization::ControlFlowCleanup,
        PsiOptimization::DeadPureScalarElimination,
    ])
    .expect("valid control-flow and liveness passes");
    let _ = publish_with_optimizations(source, passes);
}

#[test]
fn state_specialization_preserves_branch_guards_for_contract_proofs() {
    use optimization::PsiOptimization;

    // A three-arm literal match joins `ctx` in [0, 2]. StateSpecialization
    // must not fold the `ctx <= 2u64` branch guard into `true`, or Pass 2
    // loses the edge proposition needed to discharge `callee`'s requires clause.
    let source = r#"
public machine main(above: bool8, left: bool8, skip: bool8) -> bool8 {
    let ctx: u64 = match {
        above && left -> 2u64,
        above || left -> 1u64,
        _ -> 0u64
    };
    let accepted: bool8 = ctx <= 2u64 && (skip || callee(ctx));
    let more: bool8 = match !skip && ctx <= 2u64 {
        true -> callee(ctx),
        false -> false
    };
    accepted && more
}

machine callee(ctx: u64) -> bool8
requires ctx <= 2u64 {
    ctx < 3u64
}
"#;
    let passes = PsiOptimizationSelections::new([PsiOptimization::StateSpecialization])
        .expect("valid state specialization pass");
    let _ = publish_with_optimizations(source, passes);
}

#[test]
fn fixed_byte_array_preserves_positions_without_repeating_literal_producers() {
    use terminal_psi::OperationKind;

    for source in [
        "public machine main() -> [u8; 3] { [7u8, 42u8, 7u8] }",
        "const TABLE: [u8; 3] = [7u8, 42u8, 7u8]; public machine main() -> [u8; 3] { TABLE }",
    ] {
        let artifact = publish_with_optimizations(source, PsiOptimizationSelections::default());
        let mut producers = Vec::new();
        let mut arrays = 0;
        for operation in artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
        {
            if let OperationKind::IntegerConstant { value } = &operation.kind {
                producers.push((operation.result.scalar().unwrap().id, *value));
            }
            if let OperationKind::EstablishScalarArray { elements } = &operation.kind {
                arrays += 1;
                assert_eq!(producers.len(), 2);
                assert_eq!(
                    producers[0].1,
                    semantic_vocabulary::IntegerValue::Unsigned(7)
                );
                assert_eq!(
                    producers[1].1,
                    semantic_vocabulary::IntegerValue::Unsigned(42)
                );
                assert_eq!(
                    elements.as_slice(),
                    &[producers[0].0, producers[1].0, producers[0].0]
                );
            }
        }
        assert_eq!(arrays, 1);
    }
}

#[test]
fn stage_05_preserves_unoptimized_runtime_constants_and_boolean_comparisons() {
    use optimization::PsiOptimization;
    use terminal_psi::OperationKind;

    let count_ops = |artifact: &CanonicalTerminalArtifact,
                     predicate: &dyn Fn(&OperationKind) -> bool|
     -> usize {
        artifact
            .view()
            .module()
            .machines
            .iter()
            .flat_map(|machine| machine.operations())
            .filter(|operation| predicate(&operation.kind))
            .count()
    };

    // 1. Runtime `2u64 + 3u64` and `2u64 +% 3u64` must lower to integer adds in
    //    unoptimized Psi, and `2u64 +% 3u64` folds when SCCP is selected.
    let runtime_add_source = r#"
public machine main() -> u64 {
    2u64 + 3u64
}
"#;
    let unopt_add =
        publish_with_optimizations(runtime_add_source, PsiOptimizationSelections::default());
    assert_eq!(
        count_ops(&unopt_add, &|kind| {
            matches!(kind, OperationKind::ExactIntegerAdd { .. })
        }),
        1,
        "unoptimized Psi must preserve runtime `2u64 + 3u64` as ExactIntegerAdd"
    );

    let runtime_wrapping_add_source = r#"
public machine main() -> u64 {
    2u64 +% 3u64
}
"#;
    let unopt_wrapping_add = publish_with_optimizations(
        runtime_wrapping_add_source,
        PsiOptimizationSelections::default(),
    );
    assert_eq!(
        count_ops(&unopt_wrapping_add, &|kind| {
            matches!(kind, OperationKind::WrappingIntegerAdd { .. })
        }),
        1,
        "unoptimized Psi must preserve runtime `2u64 +% 3u64` as WrappingIntegerAdd"
    );
    let sccp_wrapping_add = publish_with_optimizations(
        runtime_wrapping_add_source,
        PsiOptimizationSelections::new([PsiOptimization::SparseConditionalConstantPropagation])
            .expect("valid SCCP selection"),
    );
    assert_eq!(
        count_ops(&sccp_wrapping_add, &|kind| {
            matches!(kind, OperationKind::WrappingIntegerAdd { .. })
        }),
        0,
        "SCCP must fold runtime `2u64 +% 3u64`"
    );

    // 2. `const` item references still fold in Stage 05 even when optimizations are empty.
    let const_ref_source = r#"
const X: u64 = 2u64 + 3u64;

public machine main() -> u64 {
    X
}
"#;
    let unopt_const =
        publish_with_optimizations(const_ref_source, PsiOptimizationSelections::default());
    assert_eq!(
        count_ops(&unopt_const, &|kind| {
            matches!(kind, OperationKind::ExactIntegerAdd { .. })
        }),
        0,
        "const item reference `X` must fold in Stage 05"
    );
    assert_eq!(
        count_ops(&unopt_const, &|kind| {
            matches!(
                kind,
                OperationKind::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Unsigned(5),
                }
            )
        }),
        1,
        "const item reference `X` must emit IntegerConstant(5)"
    );

    // 3. User-written `flag == true` must preserve BooleanEqual in unoptimized Psi.
    let bool_eq_source = r#"
public machine main(flag: bool8) -> bool8 {
    flag == true
}
"#;
    let unopt_bool_eq =
        publish_with_optimizations(bool_eq_source, PsiOptimizationSelections::default());
    assert_eq!(
        count_ops(&unopt_bool_eq, &|kind| {
            matches!(kind, OperationKind::BooleanEqual { .. })
        }),
        1,
        "unoptimized Psi must preserve `flag == true` as BooleanEqual"
    );

    // 4. Negative integer literals `-1i64` still lower cleanly.
    let negative_literal_source = r#"
public machine main() -> i64 {
    -1i64
}
"#;
    let unopt_neg = publish_with_optimizations(
        negative_literal_source,
        PsiOptimizationSelections::default(),
    );
    assert_eq!(
        count_ops(&unopt_neg, &|kind| {
            matches!(
                kind,
                OperationKind::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Signed(-1),
                }
            )
        }),
        1,
        "negative integer literal `-1i64` must lower to IntegerConstant(-1)"
    );
}

fn publish_inline_with_bundled_library(
    test_name: &str,
    source: &str,
) -> Result<terminal_codec::CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
    let library_root = repo_root().join("source/library");
    let temp_dir = std::env::temp_dir().join(format!(
        "omega_side_table_{test_name}_{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&temp_dir);
    std::fs::create_dir_all(&temp_dir).expect("create temp test dir");
    let main_path = temp_dir.join("main.omg");
    std::fs::write(&main_path, source).expect("write main.omg");
    let result = publish_sample_entry_with_imports(&temp_dir, "main.omg", &library_root);
    let _ = std::fs::remove_dir_all(&temp_dir);
    result
}

#[test]
fn applied_domain_predicate_preserves_the_selected_type() {
    let program = r#"
data Payload [copy] {
    case Number(value: i32);
    case Flag(value: bool8);
}
domain<T> Payload::Typed<T> requires ((self in Payload::Number) && T == i32)
    || ((self in Payload::Flag) && T == bool8);
public machine main() -> u64 {
    let number: Payload in Typed<i32> = (Payload::Number { value: 7 }) as + Typed<i32>;
    0u64
}
"#;
    let publish = |source| publish_inline_with_bundled_library("applied_domain", source);
    assert_sealed_psi_artifact(&publish(program).expect("the number case carries i32"));
    let wrong = program.replace("Typed<i32>", "Typed<bool8>");
    let errors = publish(&wrong).expect_err("a number cannot establish the flag predicate");
    assert_diagnostics_contain(&errors, "cannot prove");
}

#[test]
fn borrowed_array_domain_removal_preserves_the_call_loan() {
    let program = r#"
use {omega}/language/core/collections/byte_observation.omg as observations;
domain [u8; 2]::Text requires |observations|::valid_utf8(@self[..]);
machine size(bytes: @[u8; 2]) -> u64 { bytes.length }
machine forward(text: @[u8; 2] in Text) -> u64 { size(text as - Text) }
public machine main() -> u64 {
    let text: [u8; 2] in Text = "ok" as + Text;
    forward(@text)
}
"#;
    let publish = |source| publish_inline_with_bundled_library("borrowed_array_cast", source);
    assert_sealed_psi_artifact(&publish(program).expect("explicit domain removal"));
    let implicit = program.replace("text as - Text", "text");
    let errors = publish(&implicit).expect_err("the call cannot discard an attached domain");
    assert_diagnostics_contain(&errors, "Text");
}

#[test]
fn overloaded_byte_domain_checks_the_owned_literal() {
    for (array, view, valid, invalid) in [
        ("valid_utf8", "no_nul", r"!\x00", r"\xff!"),
        ("no_nul", "valid_utf8", r"\xff!", r"!\x00"),
    ] {
        let publish = |literal: &str| {
            let program = format!(
                r#"
use {{omega}}/language/core/collections/byte_observation.omg as obs;
domain [u8]::Text requires |obs|::{view}(@self[..]);
domain [u8; 2]::Text requires |obs|::{array}(@self[..]);
public machine main() -> u64 {{
    let a: [u8; 2] in Text = "{literal}" as +Text;
    0u64
}}
"#
            );
            publish_inline_with_bundled_library("overloaded_byte_domain", &program)
        };
        drop(publish(valid).unwrap());
        let errors = publish(invalid).expect_err("cast used the other carrier's observation");
        assert_diagnostics_contain(&errors, "a byte literal's contents do not establish");
    }
}

#[test]
fn byte_literal_establishes_the_declared_whole_view_predicate() {
    let view = include_str!("../../tests/fixtures/domains/run/whole_byte_view/main.omg");
    let array = view
        .replace("@[u8]", "[u8; 2]")
        .replace("domain[u8]", "domain [u8; 2]");
    for source in [view, &array] {
        for (name, invalid) in [("valid_utf8", r"\xff!"), ("no_nul", r"!\x00")] {
            let valid = source.replace("valid_utf8", name);
            let _artifact = publish_inline_with_bundled_library(name, &valid)
                .unwrap_or_else(|errors| panic!("{errors:?}"));
            let errors = publish_inline_with_bundled_library(name, &valid.replace("ok", invalid))
                .expect_err("invalid byte literal was qualified");
            assert_diagnostics_contain(&errors, "a byte literal's contents do not establish");
        }
    }
}

#[test]
fn match_returning_reference_and_policy_mutable_slice_parameter() {
    let source = r#"
use {omega}/language/core/numeric/numeric_policy.omg;

machine select_row<'row>(
    first: @'row [i64 in |numeric_policy|::Wrapping; 4],
    second: @'row [i64 in |numeric_policy|::Wrapping; 4],
    which: i64
) -> @'row [i64 in |numeric_policy|::Wrapping; 4] {
    transition which {
        0 -> first,
        _ -> second
    }
}

machine select_mutable_window<'row>(
    row: @'row mutable [i64 in |numeric_policy|::Wrapping; 4],
    which: i64
) -> @'row mutable [i64 in |numeric_policy|::Wrapping]
ensures result.length == 2 {
    transition which {
        0 -> @mutable row[0..2],
        _ -> @mutable row[2..4]
    }
}

machine write_pair(window: @mutable [i64 in |numeric_policy|::Wrapping])
requires window.length >= 2 {
    window[0] = 7 as + |numeric_policy|::Wrapping;
    window[1] = 11 as + |numeric_policy|::Wrapping;
}

public machine main() -> bool8 {
    mutable left: [i64 in |numeric_policy|::Wrapping; 4] = [
        1 as + |numeric_policy|::Wrapping,
        2 as + |numeric_policy|::Wrapping,
        3 as + |numeric_policy|::Wrapping,
        4 as + |numeric_policy|::Wrapping
    ];
    let right: [i64 in |numeric_policy|::Wrapping; 4] = [
        5 as + |numeric_policy|::Wrapping,
        6 as + |numeric_policy|::Wrapping,
        8 as + |numeric_policy|::Wrapping,
        9 as + |numeric_policy|::Wrapping
    ];
    let window: @mutable [i64 in |numeric_policy|::Wrapping] =
        select_mutable_window(@mutable left, 1);
    write_pair(window);
    let chosen_left: @[i64 in |numeric_policy|::Wrapping; 4] =
        select_row(@left, @right, 0);
    let chosen_right: @[i64 in |numeric_policy|::Wrapping; 4] =
        select_row(@left, @right, 1);
    chosen_left[2] == 7 && chosen_left[3] == 11 && chosen_right[0] == 5
}
"#;
    let _ = publish_inline_with_bundled_library("match_ref_policy_slice", source).unwrap_or_else(
        |errors| {
            panic!("reference-returning match and policy mutable slice must publish: {errors:?}")
        },
    );
}

#[test]
fn policy_qualified_borrowed_scalar_parameter_through_state_loan() {
    let positive = r#"
use {omega}/language/core/numeric/numeric_policy.omg;

data Row {
    cells: [i32 in |numeric_policy|::Wrapping; 2];
}

machine store(
    value: @mutable i32 in |numeric_policy|::Wrapping,
    incoming: i32 in |numeric_policy|::Wrapping
) {
    $value = incoming;
}

machine visit(rows: @mutable [Row; 2]) {
    transition { _ -> apply(@mutable rows[1].cells[1], 42 as + |numeric_policy|::Wrapping) }
    machine apply(
        value: @mutable i32 in |numeric_policy|::Wrapping,
        incoming: i32 in |numeric_policy|::Wrapping
    ) {
        store(value, incoming);
    }
}

public machine main() -> bool8 {
    mutable rows: [Row; 2];
    visit(@mutable rows);
    rows[1].cells[1] == 42 && rows[1].cells[0] == 0
}
"#;
    let _ = publish_inline_with_bundled_library("policy_scalar_loan_pos", positive).unwrap_or_else(
        |errors| panic!("policy-qualified borrowed scalar state loan must publish: {errors:?}"),
    );

    let negative = r#"
use {omega}/language/core/numeric/numeric_policy.omg;

data Row {
    cells: [i32 in |numeric_policy|::Wrapping; 2];
}

machine store(
    value: @mutable i32 in |numeric_policy|::Wrapping,
    incoming: i32 in |numeric_policy|::Wrapping
) {
    $value = incoming;
}

machine visit(rows: @mutable [Row; 2]) {
    transition { _ -> apply(@rows[1].cells[1], 42 as + |numeric_policy|::Wrapping) }
    machine apply(
        value: @mutable i32 in |numeric_policy|::Wrapping,
        incoming: i32 in |numeric_policy|::Wrapping
    ) {
        store(value, incoming);
    }
}

public machine main() -> bool8 {
    mutable rows: [Row; 2];
    visit(@mutable rows);
    rows[1].cells[1] == 42
}
"#;
    assert!(
        publish_inline_with_bundled_library("policy_scalar_loan_neg", negative).is_err(),
        "shared borrow passed to mutable policy-qualified scalar parameter must be rejected"
    );
}

#[test]
fn negative_diagnostics_preserve_termination_reach_domain_callback_and_evidence_detail() {
    let root = repo_root();
    let product_inputs = standalone_product_inputs();

    let cases: &[(&str, &[&str])] = &[
        (
            "samples/spec/language/termination_ceiling/invalid_ceiling/main.omg",
            &[
                "machine `caller` guarantees termination but calls `may_diverge`",
                "(termination)",
            ],
        ),
        (
            "samples/spec/language/unannotated_direct_boundary_call/invalid_local/main.omg",
            &["reaches `none`", "main.omg::Mark", "(service reach)"],
        ),
        (
            "samples/spec/language/static_callback_reach/invalid_local/main.omg",
            &[
                "a selected static callback exceeds its authored reach bound: it reaches `Extra` but the requirement permits `Console`",
                "reaches `Console` but its call of `quiet` contributes `Extra`",
            ],
        ),
        (
            "samples/spec/language/static_evidence_premise/invalid_local/main.omg",
            &["the goal is false", "NoKept.holds(kept)"],
        ),
    ];

    for (rel_path, expected_fragments) in cases {
        let Err(diagnostics) =
            publish_sample_files_via_side_tables(&root, &[(*rel_path).to_owned()], &product_inputs)
        else {
            panic!("negative sample `{rel_path}` must be rejected");
        };
        let rendered = diagnostics
            .iter()
            .map(|diag| diag.message.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        for fragment in *expected_fragments {
            assert!(
                rendered.contains(fragment),
                "sample `{rel_path}` missing expected diagnostic fragment `{fragment}` in:\n{rendered}"
            );
        }
    }

    let library = root.join("source/library");
    let task_dir =
        root.join("samples/spec/language/task_activation_surface/invalid_unqualified_task");
    let Err(diagnostics) = publish_sample_entry_with_imports(&task_dir, "main.omg", &library)
    else {
        panic!("task_activation_surface/invalid_unqualified_task must be rejected");
    };
    let rendered = diagnostics
        .iter()
        .map(|diag| diag.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    for fragment in [
        "this value's type carries no domain",
        "declares `Task::Live`",
        "while reading the body of `settle`",
    ] {
        assert!(
            rendered.contains(fragment),
            "task_activation_surface missing expected fragment `{fragment}` in:\n{rendered}"
        );
    }
}

#[test]
fn stored_reference_local_return_preserves_parameter_lifetime_and_rejects_local_escape() {
    // Positive shared twin: returning a stored reference local (`let view: @u64 = @value.value; view`)
    // must return the existing reference descriptor directly without re-borrowing the local slot.
    let positive_shared = r#"
public data Cell [copy] { value: u64; }

public machine project<'storage>(value: @'storage Cell) -> @'storage u64 {
    let view: @u64 = @value.value;
    view
}

public machine main() -> bool8 {
    let cell: Cell = Cell { value: 19u64 };
    let view: @u64 = project(@cell);
    $view == 19u64
}
"#;
    assert_main_returns_true(positive_shared);

    // Positive mutable twin: returning a stored mutable reference local also preserves
    // the caller's backing lifetime without re-borrowing the local slot.
    let positive_mutable = r#"
public data Cell { value: u64; }

public machine project_mut<'storage>(value: @'storage mutable Cell) -> @'storage mutable u64 {
    let view: @mutable u64 = @mutable value.value;
    view
}

public machine main() -> bool8 {
    mutable cell: Cell = Cell { value: 19u64 };
    let view: @mutable u64 = project_mut(@mutable cell);
    $view = 42u64;
    cell.value == 42u64
}
"#;
    assert_main_returns_true(positive_mutable);

    // Fail-closed negative twin: a stored reference local borrowing stack storage
    // must still be rejected by loan-escape checking.
    let negative_local_escape = r#"
public data Cell [copy] { value: u64; }

public machine escape<'storage>(value: @'storage Cell) -> @'storage u64 {
    let local_cell: Cell = Cell { value: 19u64 };
    let view: @u64 = @local_cell.value;
    view
}

public machine main() -> bool8 {
    let cell: Cell = Cell { value: 19u64 };
    let view: @u64 = escape(@cell);
    $view == 19u64
}
"#;
    assert_pipeline_fails(negative_local_escape);
}

#[test]
fn synthetic_conformance_body_resolves_nested_generic_boundary_calls() {
    use crate::driver::frontend_pipeline::{
        SideTableLoweringRequest, lower_side_table_compilation,
    };
    use prepared_typed_trees_to_chi::{SideTableEntryScope, SideTableLoweringInput};
    use syntax_trees::item::Item;

    let run_with_provider_conformance = |source_text: &str| {
        let (syntax, sources) = parse_fixture(source_text);
        let mut request = SideTablePipelineRequest::from_syntax_trees(syntax);
        request.resolution.sources = Some(sources.clone());
        let resolved = super::resolve_to_side_table(request.resolution);
        assert!(
            resolved.is_ok(),
            "Stage 02 resolution must succeed: {:?}",
            resolved.side_table.refusals()
        );
        let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
        assert!(
            typed.is_ok(),
            "Stage 03 typing must succeed: {:?}",
            typed.typing_diagnostics()
        );
        let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table_with_options(
            &typed.ast,
            &typed.dense_index,
            &typed.resolved,
            &typed.typed,
            typed_trees_to_prepared_typed_trees::PreparationOptions::default(),
        );
        let provider_conformances: Vec<(u32, bool)> = typed
            .ast
            .root_item_handles()
            .iter()
            .filter_map(|&handle| match typed.ast.root_item(handle) {
                Item::Conformance(_) => typed
                    .resolved
                    .item_symbol(&typed.dense_index, handle)
                    .map(|symbol| (symbol.raw(), true)),
                _ => None,
            })
            .collect();
        assert!(
            !provider_conformances.is_empty(),
            "fixture must declare provider conformances"
        );
        lower_side_table_compilation(
            SideTableLoweringInput {
                syntax: &typed.ast,
                dense_index: &typed.dense_index,
                resolved: &typed.resolved,
                typed: &typed.typed,
                prepared: &prepared,
                entry_specialization: Some(
                    super::find_entry_specialization_by_name(
                        &typed.ast,
                        &typed.dense_index,
                        &prepared,
                        "main",
                    )
                    .expect("exercise the provider through main"),
                ),
            },
            SideTableLoweringRequest {
                sources: Some(&sources),
                entry_scope: SideTableEntryScope::ProductOrPrimaryFile,
                provider_conformance_symbols: &provider_conformances,
                collect_mathematics: true,
                ..Default::default()
            },
        )
    };

    // Positive twin: a generic provider conformance method (`ForwardingProvider::forward<Value, Alt>`)
    // calls another generic boundary trait (`Identity::<Value>::identity`), which must be specialized
    // and bound to the synthetic conformance call-site scope.
    let positive_source = r#"
data Payload { value: u64; }
domain<Value> Payload::Tagged<Value>;
data Word {}
data Other {}

boundary trait Identity<Value> {
    machine identity(value: Payload in Tagged<Value>) -> Payload in Tagged<Value> reaches none;
}

Provider satisfies Identity<Word> {
    machine identity(value: Payload in Tagged<Word>) -> Payload in Tagged<Word> { value }
}

boundary trait Forwarding {
    machine forward<Value, Alt>(value: Payload in Tagged<Value>) -> Payload in Tagged<Value>
    reaches Identity<Value>;
}

ForwardingProvider satisfies Forwarding {
    machine forward<Value, Alt>(value: Payload in Tagged<Value>) -> Payload in Tagged<Value>
    reaches Identity<Value>
    {
        let first: Payload in Tagged<Value> = Identity::<Value>::identity(value);
        Identity::<Value>::identity(first)
    }
}

public machine main() -> bool8 reaches Identity<Word>, Forwarding {
    let payload: Payload in Tagged<Word> = Payload { value: 29u64 } as +Tagged<Word>;
    let result: Payload in Tagged<Word> = Forwarding::forward::<Word, Other>(payload);
    result.value == 29u64
}
"#;
    let lowered = run_with_provider_conformance(positive_source);
    assert!(
        lowered.is_ok(),
        "synthetic conformance body calling generic boundary trait must lower cleanly, got: {:?}",
        lowered.err()
    );

    // Negative twin: calling `Identity::<Alt>::identity(value)` with a `Payload in Tagged<Value>`
    // must fail closed when `Value != Alt`.
    let negative_source = r#"
data Payload { value: u64; }
domain<Value> Payload::Tagged<Value>;
data Word {}
data Other {}

boundary trait Identity<Value> {
    machine identity(value: Payload in Tagged<Value>) -> Payload in Tagged<Value> reaches none;
}

Provider satisfies Identity<Word> {
    machine identity(value: Payload in Tagged<Word>) -> Payload in Tagged<Word> { value }
}

OtherProvider satisfies Identity<Other> {
    machine identity(value: Payload in Tagged<Other>) -> Payload in Tagged<Other> { value }
}

boundary trait Forwarding {
    machine forward<Value, Alt>(value: Payload in Tagged<Value>) -> Payload in Tagged<Value>
    reaches Identity<Value>, Identity<Alt>;
}

ForwardingProvider satisfies Forwarding {
    machine forward<Value, Alt>(value: Payload in Tagged<Value>) -> Payload in Tagged<Value>
    reaches Identity<Value>, Identity<Alt>
    {
        Identity::<Alt>::identity(value)
    }
}

public machine main() -> bool8 reaches Identity<Word>, Identity<Other>, Forwarding {
    let payload: Payload in Tagged<Word> = Payload { value: 29u64 } as +Tagged<Word>;
    let result: Payload in Tagged<Word> = Forwarding::forward::<Word, Other>(payload);
    result.value == 29u64
}
"#;
    assert!(
        run_with_provider_conformance(negative_source).is_err(),
        "mismatched domain index in synthetic conformance body must fail closed"
    );
}

#[test]
fn scalar_diagnostic_and_lowering_regressions() {
    // 1. Unbounded unsigned subtraction without proof is lowered and refused for overflow,
    //    while the guarded version passes.
    let unbounded_invalid = r#"
machine diff_u(left: u, right: u) -> u { left - right }
public machine main() { _ = diff_u(5u, 10u); }
"#;
    let err = check_additive_pipeline(unbounded_invalid)
        .err()
        .expect("unbounded subtraction must fail");
    assert_diagnostics_contain(&err, "may overflow");

    let unbounded_valid = r#"
machine diff_u(left: u, right: u) -> u
requires right <= left
{ left - right }
public machine main() -> bool8 { diff_u(10u, 5u) == 5u }
"#;
    assert_pipeline_accepts(unbounded_valid);

    // 2. Runtime value-generic call arguments (local and field) are substituted into requires
    //    diagnostics and counterexamples.
    let runtime_local_invalid = r#"
machine read_at<Index: u32>(items: @[u8]) -> u8
requires Index < items.length
{
    items[Index]
}
public machine indexed(items: @[u8]) -> u8
requires items.length == 4
{
    let count: u32 = 4;
    read_at::<count>(items)
}
"#;
    let err = check_additive_pipeline(runtime_local_invalid)
        .err()
        .expect("out-of-bounds local index must fail");
    assert!(
        err.iter().any(|diag| {
            diag.message
                .contains("cannot prove requires contract for call read_at from indexed: count < items.length")
                && diag.message.contains("counterexample: items.length = 4")
        }),
        "expected substituted local runtime generic diagnostic, got: {err:?}"
    );

    let runtime_field_invalid = r#"
data Held { count: u32; }
machine read_at<Index: u32>(items: @[u8]) -> u8
requires Index < items.length
{
    items[Index]
}
public machine indexed(items: @[u8]) -> u8
requires items.length == 4
{
    let held: Held = Held { count: 4 };
    read_at::<held.count>(items)
}
"#;
    let err = check_additive_pipeline(runtime_field_invalid)
        .err()
        .expect("out-of-bounds field index must fail");
    assert!(
        err.iter().any(|diag| {
            diag.message
                .contains("cannot prove requires contract for call read_at from indexed: held.count < items.length")
                && diag
                    .message
                    .contains("counterexample: held.count = 4, items.length = 4")
        }),
        "expected substituted field runtime generic diagnostic, got: {err:?}"
    );

    // 3. Array element carrier mismatch names the receiving element and both array carriers.
    let array_row_invalid = r#"
public machine pair(a: [u64; 2]) -> [[u64; 2]; 2] {
    let first: [u64; 2] = a;
    let wrong: [u32; 2] = [7, 11];
    [first, wrong]
}
"#;
    let err = check_additive_pipeline(array_row_invalid)
        .err()
        .expect("mismatched array row carrier must fail");
    assert!(
        err.iter().any(|diag| {
            diag.message.contains(
                "the array element it initializes requires the array carrier `[u64; 2]` but the supplied array has carrier `[u32; 2]`",
            )
        }),
        "expected array element carrier mismatch diagnostic, got: {err:?}"
    );

    // 4. Domain entry cast failure reports the authored domain requires predicate.
    let domain_cast_invalid = r#"
domain i64::Nonnegative requires self >= 0;
public machine issue(value: i64) -> i64 in Nonnegative
requires value >= -1
{
    value as +Nonnegative
}
"#;
    let err = check_additive_pipeline(domain_cast_invalid)
        .err()
        .expect("unproved domain cast must fail");
    assert!(
        err.iter().any(|diag| {
            diag.message
                .contains("cannot prove the value of this cast is in the domain it adds")
                && diag
                    .message
                    .contains("domain `i64::Nonnegative` requires `self >= 0`")
        }),
        "expected domain requires predicate in cast diagnostic, got: {err:?}"
    );
}

#[test]
fn carrier_qualified_domains_sharing_leaf_name_resolve_to_matching_carrier_twins() {
    let positive = r#"
public data Capacity { token: u64; }
public domain Capacity::Available;

public data SharedCapacity { token: u64; }
public domain SharedCapacity::Available;

public machine main() -> u64 {
    let shared_raw: SharedCapacity = SharedCapacity { token: 1 };
    let shared: SharedCapacity in SharedCapacity::Available = shared_raw as +SharedCapacity::Available;
    let mutable_raw: Capacity = Capacity { token: 2 };
    let mutable_cap: Capacity in Capacity::Available = mutable_raw as +Capacity::Available;
    shared.token + mutable_cap.token
}
"#;
    assert_pipeline_accepts(positive);

    let negative = r#"
public data Capacity { token: u64; }
public domain Capacity::Available;

public data SharedCapacity { token: u64; }
public domain SharedCapacity::Available;

public machine main() -> u64 {
    let mutable_raw: Capacity = Capacity { token: 2 };
    let mutable_cap: Capacity in Capacity::Available = mutable_raw as +SharedCapacity::Available;
    mutable_cap.token
}
"#;
    let errors = check_additive_pipeline(negative)
        .err()
        .expect("casting `Capacity` with `SharedCapacity::Available` must be rejected");
    let combined = errors
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !combined.contains("internal compiler error"),
        "wrong-carrier domain cast must not ICE, got: {combined}"
    );
}

#[test]
fn structural_call_argument_domain_mismatch_rejected_before_stage06_twins() {
    let positive = r#"
public data Buffer { value: u64; }
public domain Buffer::Owned;
public domain Buffer::Extra;

machine touch(buffer: @mutable Buffer in Buffer::Owned) {
    buffer.value = 1;
}

public machine main() -> u64 {
    mutable buffer: Buffer in Buffer::Owned = Buffer { value: 0 } as +Buffer::Owned;
    touch(@mutable buffer);
    buffer.value
}
"#;
    assert_pipeline_accepts(positive);

    let negative = r#"
public data Buffer { value: u64; }
public domain Buffer::Owned;
public domain Buffer::Extra;

machine touch(buffer: @mutable Buffer in Buffer::Owned) {
    buffer.value = 1;
}

public machine main() -> u64 {
    mutable buffer: Buffer in Buffer::Owned & Buffer::Extra = Buffer { value: 0 } as +Buffer::Owned +Buffer::Extra;
    touch(@mutable buffer);
    buffer.value
}
"#;
    let errors = check_additive_pipeline(negative).err().expect(
        "passing extra structural domain to narrower mutable borrow formal must be rejected",
    );
    let combined = errors
        .iter()
        .map(|diagnostic| diagnostic.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        combined.contains(
            "this value's type carries `Buffer::Owned` and `Buffer::Extra` and the parameter it is passed for declares `Buffer::Owned`"
        ),
        "expected Stage 05 parameter domain mismatch diagnostic, got: {combined}"
    );
    assert!(
        !combined.contains("internal compiler error")
            && !combined.contains("invalid declared structural qualifications"),
        "must reject cleanly in Stage 05 without Stage 06 ICE, got: {combined}"
    );
}

#[test]
fn resource_loan_array_and_domain_diagnostics() {
    // 1. Exclusive byte view stored in a fixed array literal: valid 1-byte slice checks,
    //    empty 0-byte slice fails with index bound proof failure (not persistent-loan shape error).
    let valid_byte_view = r#"
public machine main() -> bool8 {
    mutable backing: [u8; 1] = [19];
    let windows: [@mutable [u8]; 1] = [@mutable backing[0..1]];
    let selected: [@mutable [u8]; 1] = windows;
    selected[0][0] == 19 && selected[0].length == 1
}
"#;
    assert_pipeline_accepts(valid_byte_view);

    let invalid_byte_view = r#"
public machine main() -> bool8 {
    mutable backing: [u8; 1] = [19];
    let windows: [@mutable [u8]; 1] = [@mutable backing[0..0]];
    let selected: [@mutable [u8]; 1] = windows;
    selected[0][0] == 19
}
"#;
    let errors = check_additive_pipeline(invalid_byte_view)
        .err()
        .expect("empty stored exclusive byte view must be rejected");
    assert_diagnostics_contain(&errors, "cannot prove index");

    // 2. Stored reference descriptor inside an array literal (`[view.receipt][0]`):
    //    violated cleanup contract reports requires failure.
    let stored_ref_array_invalid = r#"
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;
data Receipt [linear] access |layout|::DroppedBy<|reflect|::callable(drop_receipt)> { code: u64; }
machine drop_receipt(receipt: Receipt) requires receipt.code == 7 {
    let Receipt { code as _ } = move receipt;
}
data View<'borrow> { receipt: @'borrow Receipt; }
machine capture<'borrow>(receipt: @'borrow Receipt) -> View<'borrow> {
    View { receipt: receipt }
}
machine read_code(receipt: @Receipt) -> u64 { receipt.code }
public machine main() -> u64 {
    read_code([capture(@Receipt { code: 6 }).receipt][0])
}
"#;
    let errors = {
        let root = repo_root();
        let library = root.join("source/library");
        let dir = create_unique_temp_dir("omega_stored_ref_array");
        let entry = dir.join("main.omg");
        std::fs::write(&entry, stored_ref_array_invalid).expect("write temp entry");
        let result = load_entry_request_with_library(&entry, &library)
            .and_then(check_syntax_via_side_tables);
        let _ = std::fs::remove_dir_all(&dir);
        result
            .err()
            .expect("violated cleanup contract on borrowed temporary in array literal must reject")
    };
    assert_diagnostics_contain(
        &errors,
        "cannot prove requires contract for call drop_receipt",
    );

    // 3. Use-after-move in call arguments formats as `unestablished storage: ...`.
    let use_after_move = r#"
data Cell { value: i64; }
data Views<'storage> { first: @'storage Cell; }
machine consume<'storage>(views: Views<'storage>, extra: @'storage Cell) -> i64 {
    views.first.value + extra.value
}
public machine main() -> i64 {
    let cell: Cell = Cell { value: 1 };
    let views: Views = Views { first: @cell };
    consume(views, views.first)
}
"#;
    let errors = check_additive_pipeline(use_after_move)
        .err()
        .expect("use after move in call arguments must be rejected");
    assert!(
        errors.iter().any(|diag| {
            diag.message.contains(
                "unestablished storage: owned storage is used after its value was transferred or consumed",
            )
        }),
        "expected canonical unestablished storage diagnostic, got: {errors:?}"
    );

    // 4. Scalar domain entry cast diagnostic includes qualified domain name and requires clause.
    let invalid_domain_cast = r#"
domain u64::PositiveSmall requires self > 0 && self < 8;
public machine main() -> u64 in PositiveSmall {
    0u64 as +PositiveSmall
}
"#;
    let errors = check_additive_pipeline(invalid_domain_cast)
        .err()
        .expect("0u64 as +PositiveSmall must be rejected");
    assert!(
        errors.iter().any(|diag| {
            diag.message
                .contains("cannot prove the value of this cast is in the domain it adds")
                && diag
                    .message
                    .contains("domain `u64::PositiveSmall` requires `self > 0 && self < 8`")
        }),
        "expected qualified domain + requires diagnostic, got: {errors:?}"
    );
}

#[test]
fn dynamic_returned_view_membership_twins() {
    let positive = r#"
public domain [u8]::NonEmpty requires self.length > 0u64;
data Window = machine<'input>(first: @'input [u8] in NonEmpty, second: @'input [u8] in NonEmpty) -> @'input [u8] in NonEmpty reaches none;
trait Selector {
    machine pick<'input>(first: @'input [u8] in NonEmpty, second: @'input [u8] in NonEmpty) -> @'input [u8] in NonEmpty;
}
First satisfies Selector {
    machine pick<'input>(first: @'input [u8] in NonEmpty, second: @'input [u8] in NonEmpty) -> @'input [u8] in NonEmpty {
        let bytes: @'input [u8] in NonEmpty = first;
        bytes
    }
}
machine inspect(bytes: @[u8] in NonEmpty) -> u64 {
    (bytes as -NonEmpty).length
}
public machine main() -> u64 {
    let first: @[u8] in NonEmpty = "a" as +NonEmpty;
    let second: @[u8] in NonEmpty = "bc" as +NonEmpty;
    let chosen: Window = First::pick;
    inspect(invoke chosen(first, second))
}
"#;
    assert_pipeline_accepts(positive);

    let negative = r#"
public domain [u8]::NonEmpty requires self.length > 0u64;
data Window = machine<'input>(first: @'input [u8] in NonEmpty, second: @'input [u8] in NonEmpty) -> @'input [u8] reaches none;
trait Selector {
    machine pick<'input>(first: @'input [u8] in NonEmpty, second: @'input [u8] in NonEmpty) -> @'input [u8];
}
First satisfies Selector {
    machine pick<'input>(first: @'input [u8] in NonEmpty, second: @'input [u8] in NonEmpty) -> @'input [u8] {
        let bytes: @'input [u8] in NonEmpty = first;
        bytes as -NonEmpty
    }
}
machine inspect(bytes: @[u8] in NonEmpty) -> u64 {
    (bytes as -NonEmpty).length
}
public machine main() -> u64 {
    let first: @[u8] in NonEmpty = "a" as +NonEmpty;
    let second: @[u8] in NonEmpty = "bc" as +NonEmpty;
    let chosen: Window = First::pick;
    inspect(invoke chosen(first, second))
}
"#;
    assert_pipeline_refuses(negative, "carries no domain");
}

#[test]
fn subtrait_conformance_static_bound_and_member_name_twins() {
    let positive = r#"
trait Base {
    machine run(value: u64) -> u64;
}
trait Refined : Base {
    machine run_checked(value: u64) -> u64
    requires value >= 3u64;
}
Impl satisfies Refined {
    machine run(value: u64) -> u64 {
        transition value >= 3u64 {
            true -> emit(value),
            false -> 0u64
        }
        machine emit(value: u64) -> u64
        requires value >= 3u64
        {
            value
        }
    }
    machine run_checked(value: u64) -> u64
    requires value >= 3u64
    {
        run(value)
    }
}
machine invoke<const Selected: Base>(value: u64) -> u64 {
    Selected::run(value)
}
public machine main() -> u64 {
    invoke::<Impl>(5u64)
}
"#;
    assert_pipeline_accepts(positive);

    let negative = r#"
trait Base {
    machine run(value: u64) -> u64;
}
trait Refined : Base {
    machine run_checked(value: u64) -> u64
    requires value >= 3u64;
}
Impl satisfies Refined {
    machine run(value: u64) -> u64 {
        transition value >= 2u64 {
            true -> emit(value),
            false -> 0u64
        }
        machine emit(value: u64) -> u64
        requires value >= 3u64
        {
            value
        }
    }
    machine run_checked(value: u64) -> u64
    requires value >= 3u64
    {
        run(value)
    }
}
machine invoke<const Selected: Base>(value: u64) -> u64 {
    Selected::run(value)
}
public machine main() -> u64 {
    invoke::<Impl>(5u64)
}
"#;
    assert_pipeline_refuses(negative, "requires contract for call emit from Impl::run");
}

#[test]
fn simd_scoped_selected_package_and_shared_erasure_diagnostics() {
    for (case, fragments) in [
        (
            "simd_lane_bounds/invalid",
            &["packed operation immediate out of range"][..],
        ),
        (
            "scoped_scalar_initializer/invalid_local",
            &[
                "cannot prove the value of this cast is in the domain it adds",
                "domain `u64::BelowIndex` requires `self < 4`",
            ][..],
        ),
        (
            "selected_scalar_initializer/invalid_local",
            &[
                "cannot prove the value of this cast is in the domain it adds",
                "domain `i32::Selected` requires `self == 1 || self == 38`",
            ][..],
        ),
        (
            "some_package_lifetime/invalid",
            &["conflicting generic arguments"][..],
        ),
        (
            "shared_qualification_erasure/invalid_local",
            &[
                "this cast adds `Ticket::Other` in a machine that is not one of the domain's establishment routes",
            ][..],
        ),
    ] {
        let path = format!("samples/spec/language/{case}/main.omg");
        let Err(errors) = publish_sample(&path) else {
            panic!("{case} published without proof");
        };
        for fragment in fragments {
            assert_diagnostics_contain(&errors, fragment);
        }
    }
}

#[test]
fn theorem_requirement_parameter_and_premise_twins() {
    let positive = r#"
data DoubleNonnegative = machine(value: i32)
    requires value >= 0 && value <= 100
    ensures value + value >= 0;

machine sum_nonneg_lemma(value: i32)
requires value >= 0 && value <= 100
ensures value + value >= 0
{}

machine checked_double<Lemma: DoubleNonnegative>(value: i32) -> i32
requires value >= 0 && value <= 100
ensures result >= 0
{
    Lemma(value);
    value + value
}

public machine main() -> i32 {
    checked_double::<sum_nonneg_lemma>(21)
}
"#;
    assert_pipeline_accepts(positive);

    let negative = positive.replace("Lemma(value);", "Lemma(-1);");
    assert_pipeline_refuses(&negative, "premise 1 of the supplied theorem");
}

#[test]
fn saved_case_predicate_through_reference_twins() {
    let positive = r#"
domain u64::Divisor requires self > 0;
data Choice [copy] { case Empty; case Full(amount: u64 in Divisor); }
machine clear(destination: @mutable Choice) { $destination = Choice::Empty; }
machine capture<'storage, Value>(choice: Value, other: @mutable Choice) -> Value requires Value == @'storage mutable Choice { clear(other); choice }
machine probe(input: Choice) -> u64 {
    mutable choice: Choice = input;
    mutable other: Choice = Choice::Full { amount: 7 as +Divisor };
    let saved: bool8 = capture::<@mutable Choice>(@mutable choice, @mutable other) in Choice::Full;
    let alias: bool8 = saved;
    clear(@mutable other);
    let result: u64 = match alias { true -> 490 / (choice.amount as -Divisor), false -> 0 };
    transition other in Choice::Empty { true -> result, false -> 777 }
}
public machine main() -> u64 {
    probe(Choice::Full { amount: 7 as +Divisor })
}
"#;
    assert_pipeline_accepts(positive);

    let negative = positive.replace("clear(@mutable other);", "clear(@mutable choice);");
    assert_pipeline_refuses(&negative, "cannot prove selected case for payload access");
}

#[test]
fn boundary_callable_identity_matches_calling_abi_while_reach_diagnostic_keeps_file_prefix() {
    // Positive twin: a non-toolchain boundary trait keeps its canonical `Trait::method`
    // callable identity so `CheckedBoundaryCallable::matches_calling_abi` succeeds against
    // a native/provider CallingAbiIdentity.
    let valid_source = r#"
public boundary trait ConsoleIo {
    machine read() -> u64
        reaches ConsoleIo;
}
public machine main() -> u64 reaches ConsoleIo {
    ConsoleIo::read()
}
"#;
    let checked = assert_pipeline_accepts(valid_source);
    let elaboration = checked.checked.program().elaboration();
    let module = &elaboration.module;
    let boundary = module
        .interfaces
        .boundary_machines
        .iter()
        .find(|row| {
            row.declaration.as_ref().is_some_and(|decl| {
                module.identities.text(decl.source.callable) == Some("ConsoleIo::read")
            })
        })
        .expect("boundary machine must keep canonical `ConsoleIo::read` callable identity");
    let declaration = boundary.declaration.as_ref().expect("boundary declaration");
    let matching_abi = semantic_vocabulary::CallingAbiIdentity {
        requirement_identity: "ConsoleIo::read".into(),
        declaring_application: "ConsoleIo".into(),
        operands: Vec::new(),
    };
    assert!(
        elaboration
            .boundary_display_name(boundary.id)
            .is_some_and(|name| name.ends_with("::ConsoleIo::read")),
        "diagnostic display name must preserve source file qualification, got {:?}",
        elaboration.boundary_display_name(boundary.id)
    );
    assert_eq!(
        declaration.matches_calling_abi(&module.identities, &matching_abi),
        Ok(true),
        "canonical boundary callable identity must match its CallingAbiIdentity"
    );
    let mismatched_abi = semantic_vocabulary::CallingAbiIdentity {
        requirement_identity: "OtherIo::read".into(),
        declaring_application: "OtherIo".into(),
        operands: Vec::new(),
    };
    assert_eq!(
        declaration.matches_calling_abi(&module.identities, &mismatched_abi),
        Ok(false),
        "mismatched declaration CallingAbiIdentity must still be rejected"
    );

    // Negative twin: exceeding service reach still reports the file-qualified display name.
    let invalid_source = valid_source.replace("reaches ConsoleIo {", "reaches none {");
    let errors = check_additive_pipeline(&invalid_source)
        .err()
        .expect("boundary call under `reaches none` must be rejected");
    let rendered = errors
        .iter()
        .map(|diag| diag.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        rendered.contains("ConsoleIo::read") && rendered.contains("(service reach)"),
        "expected file-qualified boundary service-reach diagnostic, got:\n{rendered}"
    );
}

#[test]
fn irrefutable_subject_binding_match_and_transition_twins() {
    let positive = r#"
data Inspection [copy] {
    case Ok(code: u64);
    case Failed(detail: u64);
    case Invalid;
}

machine positive(input: u64, fallback: u64) -> u64
    requires fallback > 0u64
    ensures result > 0u64 {
    transition input > 0u64 { true -> input, false -> fallback }
}

machine report(value: Inspection) -> u64 ensures result > 0u64 {
    transition value {
        Inspection::Ok { code } -> positive(code, 1u64),
        Inspection::Failed { detail } -> positive(detail, 2u64),
        Inspection::Invalid -> 99u64
    }
}

machine classify_match(value: Inspection) -> u64 ensures result > 0u64 {
    let outcome: u64 = match value {
        Inspection::Ok { code } -> positive(code, 1u64),
        other -> report(other)
    };
    outcome
}

machine classify_transition(value: Inspection) -> u64 ensures result > 0u64 {
    transition value {
        Inspection::Ok { code } -> positive(code, 1u64),
        other -> report(other)
    }
}

public machine main() -> u64 {
    let first: u64 = classify_match(Inspection::Failed { detail: 7u64 });
    let second: u64 = classify_transition(Inspection::Invalid);
    transition first > 0u64 && second > 0u64 {
        true -> 1u64,
        false -> 0u64
    }
}
"#;
    assert_pipeline_accepts(positive);

    let affine = positive.replace("Inspection [copy]", "Inspection");
    assert_pipeline_accepts(&affine);
    let twice = affine.replacen(
        "other -> report(other)",
        "other -> { _ = report(other); report(other) }",
        1,
    );
    let errors = check_additive_pipeline(&twice)
        .err()
        .expect("a second use must not reacquire the subject");
    assert_diagnostics_contain(
        &errors,
        "owned storage is used after its value was transferred or consumed",
    );

    // Negative twin: returning 0 from the irrefutable subject-binding arm must still fail the postcondition.
    let negative = positive.replace("other -> report(other)", "other -> 0u64");
    let errors = check_additive_pipeline(&negative)
        .err()
        .expect("violated postcondition in irrefutable subject binding arm must be rejected");
    assert!(
        !errors.is_empty(),
        "expected postcondition refusal for irrefutable subject binding negative twin"
    );
}

#[test]
fn mixed_sum_case_and_guarded_wildcard_match_twins() {
    let positive = r#"
data Mode [copy] {
    case Fast(level: u64);
    case Safe;
    case Off;
}

machine score(mode: Mode, boost: bool8) -> u64 ensures result > 0u64 {
    let selected: u64 = match mode {
        Mode::Fast { level } -> match level > 0u64 { true -> level, false -> 1u64 },
        _ if boost -> 10u64,
        _ -> 2u64
    };
    selected
}

public machine main() -> u64 {
    score(Mode::Safe, true)
}
"#;
    assert_pipeline_accepts(positive);

    // Negative twin: returning 0 in the guarded wildcard arm must still fail the postcondition.
    let negative = positive.replace("_ if boost -> 10u64,", "_ if boost -> 0u64,");
    assert_pipeline_refuses(
        &negative,
        "cannot prove ensures contract for exit from score",
    );
}

#[test]
fn scalar_type_qualified_cast_retains_predicate_arrival_obligation_twins() {
    let positive = r#"
domain u64::NonZero requires self > 0u64;

machine to_nonzero(value: u64) -> u64 in NonZero
requires value > 0u64
{
    value as u64 +NonZero
}

public machine main() -> u64 {
    to_nonzero(5u64) as -NonZero
}
"#;
    assert_pipeline_accepts(positive);

    // Negative twin: without `requires value > 0u64`, Stage 06 must refuse the unproved predicate
    // obligation cleanly rather than accepting or ICEing with MalformedStructuralFoundation.
    let negative = positive.replace("requires value > 0u64\n", "");
    let errors = check_additive_pipeline(&negative)
        .err()
        .expect("unproved type-qualified scalar domain cast must be rejected");
    let rendered = errors
        .iter()
        .map(|diag| diag.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        !rendered.contains("MalformedStructuralFoundation")
            && !rendered.contains("internal compiler error"),
        "negative twin must fail as an unproved obligation, not an ICE:\n{rendered}"
    );
}

#[test]
fn callable_contract_publishes_service_reach_and_conformance_infers_empty_reach() {
    let valid_source = r#"
public boundary trait Journal {
    machine note(value: u64) -> u64
    ensures result == value
    reaches Journal;
}

InlineJournal satisfies Journal {
    machine note(value: u64) -> u64 ensures result == value { value }
}

data SourceGet = machine(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches Journal;

trait Source {
    machine get(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches Journal;
}

JournaledSource satisfies Source {
    machine get(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    reaches Journal
    {
        let noted: u64 = Journal::note(value);
        noted + 1u64
    }
}

QuietSource satisfies Source {
    machine get(value: u64) -> u64
    requires value == 100u64
    ensures result >= 100u64
    { value }
}

public machine observe(value: u64) -> u64
requires value == 100u64
ensures result >= 100u64
reaches none
{
    let selected: SourceGet = QuietSource::get;
    invoke selected(value)
}

public machine main() -> bool8 {
    observe(100u64) == 100u64
}
"#;
    assert!(
        check_additive_pipeline(valid_source).is_ok(),
        "non-reaching conformance selected into reaching callable contract must pass under `reaches none`: {:?}",
        check_additive_pipeline(valid_source).err()
    );

    // Negative twin 1: selecting JournaledSource::get under `reaches none` must fail closed.
    let invalid_caller = valid_source.replace(
        "let selected: SourceGet = QuietSource::get;",
        "let selected: SourceGet = JournaledSource::get;",
    );
    assert_pipeline_fails(&invalid_caller);

    // Negative twin 2: selecting JournaledSource::get into a `reaches none` callable contract
    // must fail closed on the callable service ceiling.
    let invalid_ceiling = valid_source
        .replace("reaches Journal;", "reaches none;")
        .replace(
            "let selected: SourceGet = QuietSource::get;",
            "let selected: SourceGet = JournaledSource::get;",
        );
    assert_pipeline_fails(&invalid_ceiling);
}

#[test]
fn atomic_generic_cell_member_calls_resolve_and_enforce_resident_domains() {
    let valid_source = r#"
domain<const Bound: u32> u32::AtMost<Bound> requires self <= Bound;
data Cell { value: Atomic<u32 in AtMost<100>>; }

machine swap_value(cell: @Atomic<u32 in AtMost<100>>, next: u32 in AtMost<100>) -> u32 ensures result <= 100 {
    let previous: u32 in AtMost<100> = cell.swap(next, NoOrdering);
    previous as -AtMost<100>
}

machine mutate(cell: @Cell, mask: u32) -> u32 requires mask <= 63 ensures result <= 100 {
    let prior: u32 in AtMost<100> = cell.value.fetch_and(mask, NoOrdering);
    prior as -AtMost<100>
}

public machine main() -> u32 {
    let cell: Cell;
    cell.value.store(99 as +AtMost<100>, NoOrdering);
    let swapped: u32 = swap_value(@cell.value, 42 as +AtMost<100>);
    let prior: u32 = mutate(@cell, 63);
    let observed: u32 = cell.value.load(NoOrdering) as -AtMost<100>;
    swapped + prior + observed
}
"#;
    assert!(
        check_additive_pipeline(valid_source).is_ok(),
        "parameterized Atomic<T in D> member calls must resolve and check cleanly: {:?}",
        check_additive_pipeline(valid_source).err()
    );

    // Negative twin: supplying an undomained operand to a domain-qualified Atomic cell must fail closed.
    let invalid_source = r#"
domain<const Bound: u32> u32::AtMost<Bound> requires self <= Bound;
data Cell { value: Atomic<u32 in AtMost<100>>; }

machine write_raw(cell: @Atomic<u32 in AtMost<100>>, raw: u32) {
    cell.store(raw, NoOrdering);
}

public machine main() {
    let cell: Cell;
    write_raw(@cell.value, 10);
}
"#;
    assert_pipeline_refuses(
        invalid_source,
        "atomic operand must have the cell's exact resident type, including its domains",
    );
}

#[test]
fn untyped_integer_literal_and_unary_negation_in_float_expressions_lower_as_float_constants() {
    let valid_source = r#"
public machine polynomial(angle: f64) -> f64 {
    let square: f64 = angle * angle;
    let shifted: f64 = 1 + square;
    let negated: f64 = -shifted;
    negated
}

public machine narrow(value: f32) -> f32 {
    let shifted: f32 = 2 + value;
    -shifted
}

public machine main() -> f64 {
    polynomial(0.5)
}
"#;
    assert!(
        check_additive_pipeline(valid_source).is_ok(),
        "untyped integer literals and unary negation in float expressions must lower as float constants: {:?}",
        check_additive_pipeline(valid_source).err()
    );

    // Negative twin: a suffixed integer literal must not coerce to a float operand.
    let invalid_source = r#"
public machine bad(angle: f64) -> f64 {
    1u64 + angle
}

public machine main() -> f64 {
    bad(0.5)
}
"#;
    assert_pipeline_fails(invalid_source);
}

#[test]
fn sibling_subslices_end_before_the_next_iteration() {
    let source = r#"
machine pair(name: @[u8], owner: @[u8]) -> bool8 {
    transition name.length > 0 && owner.length > 0 {
        true -> name[0] == 3u8 && owner[0] == 1u8,
        false -> false
    }
}

machine walk(text: @[u8], index: u64) -> bool8
    requires index <= text.length
    terminates by text.length - index {
    transition {
        index == text.length -> true,
        text.length - index < 3 -> false,
        _ -> walk_advance(text, index)
    }

    machine walk_advance(text: @[u8], index: u64) -> bool8
    requires index <= text.length
    terminates by text.length - index
        requires index != text.length
        requires text.length - index >= 3 {
            let row: @[u8] = @text[index..index + 3];
            let selected_branch: bool8 = pair(@row[2..], @row[..1]);
            transition selected_branch {
                true -> walk(text, index + 3),
                false -> false
            }
        }
}

machine main() -> bool8 {
    let good: [u8; 6] = [1u8, 2u8, 3u8, 1u8, 2u8, 3u8];
    let bad: [u8; 6] = [1u8, 2u8, 3u8, 1u8, 2u8, 4u8];
    walk(@good[..], 0) && !walk(@bad[..], 0)
}
"#;
    assert_main_returns_true(source);
    assert_main_returns_true(&source.replace("u8", "u32"));
}

#[test]
fn borrowed_field_view_survives_short_circuit_reslicing() {
    assert_main_returns_true(
        r#"
data Text { length: u64; bytes: [u8; 12]; }
data Page { text: Text; }
data Book { page: Page; enabled: bool8; }
data Library { book: Book; }

machine page(book: @Book) -> @Page { @book.page }
machine enabled(book: @Book) -> bool8 { book.enabled }
machine view(text: @Text) -> @[u8] {
    transition text.length <= 12 {
        true -> (@text.bytes[0..text.length]),
        false -> (@text.bytes[..])
    }
}
machine size(bytes: @[u8]) -> u64 { bytes.length }
machine matches(first: @[u8], second: @[u8]) -> bool8 { first.length == second.length }

machine read(library: @Library, expected: @[u8]) -> u64 {
    let current: @Book = @library.book;
    let selected: @Page = page(current);
    let contents: @[u8] = view(@selected.text);
    let end: u64 = size(contents);
    let outcome: u64 = match enabled(current) && end <= contents.length && matches(expected, @contents[0..end]) {
        true -> end,
        false -> 0
    };
    outcome
}

machine main() -> bool8 {
    mutable library: Library;
    library.book.enabled = true;
    library.book.page.text.length = 3;
    let found: u64 = read(@library, "abc");
    let missed: u64 = read(@library, "extra");
    library.book.enabled = false;
    found == 3 && missed == 0 && read(@library, "abc") == 0
}
"#,
    );
}

#[test]
fn shared_context_cannot_carry_a_view_into_exclusive_work_state() {
    let source = r#"
data Shared<'loan> {
    view: @'loan [u8];
}

machine work(context: @Shared, state: @mutable [u8; 4]) {
    state[0] = 5u8;
}

public machine main() {
    mutable storage: [u8; 4];
    mutable other: [u8; 4];
    let context: Shared = Shared { view: @storage[..] };
    work(@context, @mutable storage);
}
"#;
    let disjoint = source.replace("@mutable storage", "@mutable other");
    if let Err(errors) = check_additive_pipeline(&disjoint) {
        panic!("disjoint work storage refused: {errors:?}");
    }
    let Err(errors) = check_additive_pipeline(source) else {
        panic!("shared context exposed a slice into mutable work storage");
    };
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("conflicting reference")
                || error.message.contains("both mutable and read-only")),
        "{errors:?}"
    );
}

#[test]
fn conflicting_call_loan_reports_exact_lender_expression_and_active_borrow() {
    let invalid_twice_exclusive = r#"
machine receive(line: @mutable [u8; 4]) {
    line[0] = 7u8;
}

public machine main() {
    mutable line: [u8; 4];
    let held: @mutable [u8; 4] = @mutable line;
    receive(@mutable line);
    held[1] = 9u8;
}
"#;
    let Err(err) = check_additive_pipeline(invalid_twice_exclusive) else {
        panic!("overlapping mutable call loan while local borrow is active must fail");
    };
    let rendered = err
        .iter()
        .map(|d| d.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        rendered.contains(
            "state `receive` receives `@mutable line` as mutable more than once while local borrow `held` is still active"
        ),
        "expected exact lender expression in conflicting-loan diagnostic, got:\n{rendered}"
    );

    let valid_sequential = r#"
machine receive(line: @mutable [u8; 4]) {
    line[0] = 7u8;
}

public machine main() {
    mutable line: [u8; 4];
    let held: @mutable [u8; 4] = @mutable line;
    held[1] = 9u8;
    receive(@mutable line);
}
"#;
    assert!(
        check_additive_pipeline(valid_sequential).is_ok(),
        "sequential non-overlapping mutable loans must pass: {:?}",
        check_additive_pipeline(valid_sequential).err()
    );
}

#[test]
fn authenticated_layout_storage_and_private_callback_satisfies_are_enforced() {
    use crate::compile_product::{
        partition_root_and_callback_bindings_from_side_tables,
        validate_exported_data_const_from_side_tables,
    };
    use crate::declaration_selection::{ProductEntryBinding, RootBindingSelection};

    let source_text = r#"
public boundary trait PluginInit {
    machine init(seed: i32) -> i32 reaches none;
}
public data LayoutStorage<Value, Layout> { value: Value; }
public trait PrivateCallbackSlot<Value, Layout, const Requirement: u64> {}
public data PluginEntry { major: u32; }
public data PluginEntryLayout {}
public InitSlot satisfies PrivateCallbackSlot<PluginEntry, PluginEntryLayout, callable(PluginInit::init)> {}
public machine valid_init(seed: i32) -> i32 satisfies PluginInit::init reaches none { seed }
public machine structural_init(seed: i32) -> i32 reaches none { seed }
public const PLUGIN_ENTRY: LayoutStorage<PluginEntry, PluginEntryLayout> = 0;
"#;
    let (syntax, sources) = parse_fixture(source_text);
    let source_id = sources.files().next().expect("fixture source").source_id;
    let mut resolution = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
    resolution.sources = Some(sources.clone());
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(resolution);
    let mut side_table = resolved.side_table.clone();

    let const_sym = resolved
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find_map(|handle| match resolved.ast.root_item(handle) {
            syntax_trees::item::Item::Const(c)
                if c.declaration.name.as_str(&resolved.ast) == "PLUGIN_ENTRY" =>
            {
                side_table.item_symbol(&resolved.dense_index, handle)
            }
            _ => None,
        })
        .expect("PLUGIN_ENTRY const symbol");
    let layout_sym = resolved
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find_map(|handle| match resolved.ast.root_item(handle) {
            syntax_trees::item::Item::Data(d)
                if d.name.as_str(&resolved.ast) == "LayoutStorage" =>
            {
                side_table.item_symbol(&resolved.dense_index, handle)
            }
            _ => None,
        })
        .expect("LayoutStorage symbol");

    let span = source_text::SourceSpan::new(source_id, source_text::Span::new(0, 1));

    // Negative twin: unauthenticated lookalike LayoutStorage must fail closed.
    let unauth_err = validate_exported_data_const_from_side_tables(
        &resolved.ast,
        &resolved.dense_index,
        &side_table,
        const_sym,
        "PLUGIN_ENTRY",
        span,
    )
    .expect_err("unauthenticated LayoutStorage lookalike must be rejected");
    assert!(
        unauth_err
            .message
            .contains("must have an immutable `CLayout`/`LayoutStorage` type"),
        "{unauth_err:?}"
    );

    // Positive twin: authenticated LayoutStorage symbol passes.
    side_table.layout_storage_symbols.push(layout_sym);
    validate_exported_data_const_from_side_tables(
        &resolved.ast,
        &resolved.dense_index,
        &side_table,
        const_sym,
        "PLUGIN_ENTRY",
        span,
    )
    .expect("authenticated LayoutStorage export must pass");

    let names = crate::compile_product::ProductNames {
        sources: &sources,
        resolved: &side_table,
    };

    // Positive twin: explicit `satisfies PluginInit::init` passes.
    let valid_req = vec![ProductEntryBinding {
        slot: Box::from("InitSlot"),
        implementation: RootBindingSelection::AuthoredPath(Box::from("valid_init")),
        source_span: span,
    }];
    let (_, bindings) = partition_root_and_callback_bindings_from_side_tables(
        &resolved.ast,
        &resolved.dense_index,
        &side_table,
        names,
        &valid_req,
        &[],
        true,
    )
    .expect("explicit satisfies callback must pass");
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0].slot_path.as_ref(), "InitSlot");
    assert_eq!(bindings[0].implementation_path.as_ref(), "valid_init");

    // Negative twin: structural signature coincidence without `satisfies` must fail closed.
    let invalid_req = vec![ProductEntryBinding {
        slot: Box::from("InitSlot"),
        implementation: RootBindingSelection::AuthoredPath(Box::from("structural_init")),
        source_span: span,
    }];
    let error = partition_root_and_callback_bindings_from_side_tables(
        &resolved.ast,
        &resolved.dense_index,
        &side_table,
        names,
        &invalid_req,
        &[],
        true,
    )
    .expect_err("structural coincidence without satisfies must be rejected");
    let rendered = error
        .iter()
        .map(|d| d.message.as_str())
        .collect::<Vec<_>>()
        .join("\n");
    assert!(
        rendered.contains("must explicitly declare `satisfies` for requirement")
            && rendered.contains("structural signature coincidence is not accepted"),
        "unexpected diagnostic:\n{rendered}"
    );
}

#[test]
fn generic_slice_return_specializations_do_not_alias_element_types() {
    let root = repo_root();
    let library_root = root.join("source/library");
    let import_roots = super::SideTableImportRoots::with_library_root(&library_root);

    let compile_with_library = |name: &str, source: &str| {
        let dir = std::env::temp_dir().join(format!(
            "omega_generic_slice_return_{}_{}",
            std::process::id(),
            name
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let entry_path = dir.join("main.omg");
        std::fs::write(&entry_path, source).expect("write temp source");
        let result = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry_path,
            &import_roots,
            &mut crate::CompileTimings::default(),
        )
        .and_then(|mut request| {
            request.entry_machine_name = Some(Box::from("exercise"));
            publish_syntax_via_side_tables(request)
        });
        let _ = std::fs::remove_dir_all(&dir);
        result
    };

    // Positive twin: two distinct `resident::borrow_slice_mut` specializations
    // must each lower their own concrete element type and projected field
    // domains rather than reusing the first specialization's `TypeId`-cached
    // slice record.
    let valid_source = r#"
use {omega}/language/core/memory/each.omg;
use {omega}/language/core/memory/region.omg;
use {omega}/language/core/memory/resident.omg;
use {omega}/language/core/numeric/numeric_policy.omg;

public data First {
    value: u64;
}

public data Second {
    words: [u32 in |numeric_policy|::Wrapping; 8];
}

public data SlotBuffer<Value> [linear]
    requires embed(self.stride) == embed(size_of::<Value>()), embed(self.base) % embed(align_of::<Value>()) == 0 {
    base: address;
    count: u64;
    stride: u64;
    live [erased]: |each|::EachAt<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, Value, base> in |resident|::Resident::Live<|resident|::Movable>, base, stride, 0u64, count> in |each|::EachAt::Custody;
}

public data SlotPair [linear] {
    first: SlotBuffer<First>;
    second: SlotBuffer<Second>;
}

machine consume_first(slots: @mutable [First]) -> u64
reaches none {
    slots.length
}

machine consume_second(slots: @mutable [Second]) -> u64
reaches none {
    slots.length
}

public machine exercise(
    first_storage: SlotBuffer<First>,
    second_storage: SlotBuffer<Second>
) -> SlotPair
reaches none {
    mutable first_buffer: SlotBuffer<First> = move first_storage;
    let first_base: address = first_buffer.base;
    let first_count: u64 = first_buffer.count;
    let first_stride: u64 = first_buffer.stride;
    let _first_len: u64 = consume_first(
        |resident|::borrow_slice_mut::<First, first_base, first_stride, first_count>(
            first_base,
            first_count,
            @mutable first_buffer.live
        )
    );
    mutable second_buffer: SlotBuffer<Second> = move second_storage;
    let second_base: address = second_buffer.base;
    let second_count: u64 = second_buffer.count;
    let second_stride: u64 = second_buffer.stride;
    let _second_len: u64 = consume_second(
        |resident|::borrow_slice_mut::<Second, second_base, second_stride, second_count>(
            second_base,
            second_count,
            @mutable second_buffer.live
        )
    );
    SlotPair {
        first: move first_buffer,
        second: move second_buffer
    }
}
"#;
    let artifact = compile_with_library("positive", valid_source)
        .unwrap_or_else(|errors| {
            panic!("distinct resident slice specializations must publish: {errors:?}")
        })
        .into_portable_publication()
        .expect("portable publication");
    let module = artifact.view().module();
    let mut callables: Vec<_> = module
        .interfaces
        .boundary_machines
        .iter()
        .map(|row| {
            module
                .identities
                .text(row.identity)
                .expect("boundary identity")
        })
        .collect();
    callables.sort_unstable();
    for pair in callables.windows(2) {
        assert_ne!(
            pair[0], pair[1],
            "distinct applications need distinct callables"
        );
    }

    // Negative twin: passing `@mutable [Second]` where `@mutable [First]` is
    // required must fail closed.
    let invalid_source = valid_source.replace(
        "let _second_len: u64 = consume_second(",
        "let _second_len: u64 = consume_first(",
    );
    assert_ne!(invalid_source, valid_source);
    assert!(
        compile_with_library("negative", &invalid_source).is_err(),
        "passing a Second slice to consume_first must fail closed"
    );
}

#[test]
fn generic_body_cast_keeps_the_placement_of_an_empty_run() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/memory/region.omg;
use {omega}/language/core/types/reflect.omg;

data Slot [copy] { index: u32; }

domain<T> T::Inbox;
domain<T> T::Outbox;

public data Backing [linear] {
    base: address;
    length: u64;
    region [erased]: |region|::Region<|region|::ActiveVirtual, |region|::Access::ReadWrite, |region|::UnknownFill, base, length> in |region|::Region::Backed & |region|::Region::Vacant;
}

data Run<P, T> [linear] {
    storage: Backing;
}

RunLiveAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
        reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Unrestricted)
    }
}

domain<P, T> Run<P, T>::Live<P, T> access RunLiveAccess;

machine empty<P, T>(
    backing: Backing
) -> Run<P, T> in Run::Live<P, T>
    reaches none
{
    let raw: Run<P, T> = Run::<P, T> { storage: move backing };
    raw as + Run::Live<P, T>
}

machine release_empty<P, T>(
    run: Run<P, T> in Run::Live<P, T>
) -> Backing
    reaches none
{
    let plain: Run<P, T> = run as - Run::Live<P, T>;
    let { storage } = move plain;
    move storage
}

public machine main(
    storage: Backing
) -> Backing
    reaches none
{
    let empty_run: Run<Element in Inbox, Element> in Run::Live<Element in Inbox, Element> =
        empty::<Element in Inbox, Element>(move storage);
    release_empty::<Element in Inbox, Element>(move empty_run)
}
"#;
    for element in ["u8", "Slot"] {
        let source = source.replace("Element", element);
        let _artifact = publish_inline_with_bundled_library("empty_run_placement", &source)
            .unwrap_or_else(|errors| panic!("empty and release must agree on Inbox: {errors:?}"));
        let crossed = source.replace(
            &format!("release_empty::<{element} in Inbox"),
            &format!("release_empty::<{element} in Outbox"),
        );
        let errors = publish_inline_with_bundled_library("crossed_empty_run", &crossed)
            .expect_err("an Inbox run cannot be released as an Outbox run");
        assert!(
            errors
                .iter()
                .any(|error| error.message.contains("Run::Live")
                    && error.message.contains("Inbox")
                    && error.message.contains("Outbox")
                    && error
                        .source_span
                        .is_some_and(|source| crossed.get(source.span.start..source.span.end)
                            == Some("empty_run"))),
            "{errors:?}"
        );
    }
}

#[test]
fn resolved_field_domains_are_checked_at_the_initializer() {
    for (result, constructor) in [("Line", "Line"), ("Rows", "Rows::Filled")] {
        for (initializer, mismatch) in [
            ("supply()", Some("no domain")),
            ("supply() as Cell + Other", Some("`Cell::Other`")),
            (
                "supply() as Cell + Recorded + Other",
                Some("`Cell::Recorded` and `Cell::Other`"),
            ),
            ("supply() as Cell + Recorded", None),
        ] {
            let source = format!(
                "data Cell {{ count: u64; }}
                 domain Cell::Recorded;
                 domain Cell::Other;
                 data Line {{ cell: Cell in Recorded; }}
                 data Rows {{ case Filled(cell: Cell in Recorded); case Empty; }}
                 machine supply() -> Cell {{ Cell {{ count: 42 }} }}
                 public machine main() {{
                     let value: {result} = {constructor} {{ cell: {initializer} }};
                 }}"
            );
            let checked = check_additive_pipeline(&source);
            let Some(carried) = mismatch else {
                checked.expect("a matching domain must initialize the field");
                continue;
            };
            // A cast entry is sourced at its operator. Otherwise the
            // diagnostic belongs to the call that produced the value.
            let expected_offset = source
                .rfind('+')
                .unwrap_or_else(|| source.rfind(initializer).unwrap());
            let errors = checked.err().expect("field domains must match exactly");
            assert!(
                matches!(&errors[..], [error]
                if error.message.contains(&format!("carries {carried} and the field it initializes declares `Cell::Recorded`"))
                    && error.source_span.is_some_and(|origin|
                        origin.span.start == expected_offset && origin.span.end > origin.span.start)),
                "{errors:?}"
            );
        }
    }
}

#[test]
fn destructured_record_field_keeps_its_declared_domain() {
    let source =
        include_str!("../../tests/fixtures/domains/pass/destructured_record_field/main.omg");
    for spelling in ["Marked", "Token in Ready"] {
        let qualified = source.replace("token: Marked;", &format!("token: {spelling};"));
        let _artifact = publish_inline_with_bundled_library("destructured_record", &qualified)
            .unwrap_or_else(|errors| {
                panic!("repacking a {spelling} field must succeed: {errors:?}")
            });
    }
    let plain = source.replace("token: Marked;", "token: Token;");
    let errors = publish_inline_with_bundled_library("plain_record", &plain)
        .expect_err("an unqualified field must not gain a domain during destructuring");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("Token::Ready")
                && error.message.contains("carries no domain")),
        "{errors:?}"
    );
}

#[test]
fn inferred_boundary_arguments_preserve_each_pattern_binding_domain() {
    let source =
        include_str!("../../tests/fixtures/domains/pass/inferred_pattern_arguments/main.omg");
    let artifact = publish_inline_with_bundled_library("pattern_placements", source)
        .unwrap_or_else(|errors| panic!("each arm must use its own placement: {errors:?}"));
    let module = artifact.view().module();
    let views: Vec<_> = module
        .interfaces
        .boundary_machines
        .iter()
        .map(|row| {
            module
                .identities
                .text(row.identity)
                .expect("boundary identity")
        })
        .filter(|name| name.contains("as_slice"))
        .collect();
    assert_eq!(views.len(), 2, "{views:?}");
    assert_ne!(views[0], views[1]);

    let crossed = source.replacen(
        "Run::as_slice(",
        "Run::as_slice::<Entry in Outbox, Entry>(",
        1,
    );
    let errors = publish_inline_with_bundled_library("crossed_pattern_placement", &crossed)
        .expect_err("an explicit Outbox argument must not accept an Inbox payload");
    assert!(
        errors
            .iter()
            .any(|error| error.message.contains("Run::Live")
                && error.message.contains("Inbox")
                && error.message.contains("Outbox")),
        "{errors:?}"
    );
}

#[test]
fn byte_run_specializations_distinguish_domains_on_the_same_carrier() {
    let source = r#"
use {omega}/language/core/memory/access.omg;
use {omega}/language/core/memory/layout.omg;
use {omega}/language/core/types/reflect.omg;

public data Backing [linear] {
    base: address;
    length: u64;
}

public data Run<P, T> [linear] {
    count: u64;
}

public RunLiveAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan
        reaches none {
        |access|::new_plan(@schema, |layout|::Issuance::Only { routes: [] })
    }
}

public domain<P, T> Run<P, T>::Live<P, T> access RunLiveAccess;

public boundary machine ByteRun::as_slice<'backing, P, T>(
    run: @'backing Run<P, T> in Run::Live<P, T>
) -> @'backing [T]
    reaches none
    ensures result.length == run.count;

public boundary machine ByteRun::initialize_zeroed_bytes<P>(
    backing: Backing
) -> Run<P, u8> in Run::Live<P, u8>
    reaches none;

public boundary machine ByteRun::retire_byte_run<P>(
    run: Run<P, u8> in Run::Live<P, u8>
) -> Backing
    reaches none;

public domain<T> T::Inbox;
public domain<T> T::Outbox;

public data InboxBytes = Run<u8 in Inbox, u8> in Run::Live<u8 in Inbox, u8>;

public data Mailbox {
    outgoing: Run<u8 in Outbox, u8> in Run::Live<u8 in Outbox, u8>;
}

public machine main(
    incoming: @InboxBytes,
    mailbox: @Mailbox,
    storage: Backing
) -> Backing
    reaches none
{
    let _received: u64 = ByteRun::as_slice(incoming).length;
    let _sent: u64 = ByteRun::as_slice(@mailbox.outgoing).length;
    let first: Run<u8 in Inbox, u8> in Run::Live<u8 in Inbox, u8> =
        ByteRun::initialize_zeroed_bytes::<u8 in Inbox>(move storage);
    let next: Backing =
        ByteRun::retire_byte_run::<u8 in Inbox>(move first);
    let second: Run<u8 in Outbox, u8> in Run::Live<u8 in Outbox, u8> =
        ByteRun::initialize_zeroed_bytes::<u8 in Outbox>(move next);
    let last: Backing =
        ByteRun::retire_byte_run::<u8 in Outbox>(move second);
    let again: Run<u8 in Inbox, u8> in Run::Live<u8 in Inbox, u8> =
        ByteRun::initialize_zeroed_bytes::<u8 in Inbox>(move last);
    ByteRun::retire_byte_run::<u8 in Inbox>(move again)
}
"#;
    let inferred = source.replace("retire_byte_run::<u8 in Inbox>", "retire_byte_run");
    for (name, example) in [
        ("run_placements", source),
        ("inferred_run_placement", inferred.as_str()),
    ] {
        let artifact = publish_inline_with_bundled_library(name, example)
            .unwrap_or_else(|errors| panic!("{name} must publish: {errors:?}"));
        let module = artifact.view().module();
        let identities: Vec<_> = module
            .interfaces
            .boundary_machines
            .iter()
            .map(|row| {
                module
                    .identities
                    .text(row.identity)
                    .expect("boundary identity")
            })
            .collect();
        for operation in ["initialize_zeroed_bytes", "retire_byte_run", "as_slice"] {
            let names: Vec<_> = identities
                .iter()
                .filter(|name| name.contains(operation))
                .collect();
            assert_eq!(
                names.len(),
                2,
                "{operation} must reuse Inbox: {identities:?}"
            );
            assert_ne!(names[0], names[1], "each placement needs its own callable");
        }
    }

    let crossed = source.replace(
        "retire_byte_run::<u8 in Inbox>(move first)",
        "retire_byte_run::<u8 in Outbox>(move first)",
    );
    let errors = publish_inline_with_bundled_library("crossed_run_placement", &crossed)
        .expect_err("an Inbox run must not be retired as an Outbox run");
    assert!(
        errors.iter().any(|error| {
            error.refusal_kind == Some(diagnostics::CheckingRefusalKind::RuleViolation.into())
                && error.message.contains("Run::Live")
                && error.message.contains("Inbox")
                && error.message.contains("Outbox")
                && error.source_span.is_some_and(|source| {
                    crossed.get(source.span.start..source.span.end) == Some("first")
                })
        }),
        "{errors:?}"
    );
}

#[test]
fn resident_mut_slice_element_borrow_supports_atomic_records_and_refuses_unsound_twins() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let root = manifest_dir
        .ancestors()
        .find(|dir| dir.join("source/library/core/memory/resident.omg").exists())
        .expect("workspace root with source/library");
    let library_root = root.join("source/library");
    let import_roots = super::SideTableImportRoots::with_library_root(&library_root);

    let compile_with_library = |name: &str, entry: &str, source: &str| {
        let dir = std::env::temp_dir().join(format!(
            "omega_resident_mut_slice_atomic_{}_{}",
            std::process::id(),
            name
        ));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let entry_path = dir.join("main.omg");
        std::fs::write(&entry_path, source).expect("write temp source");
        let result = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry_path,
            &import_roots,
            &mut crate::CompileTimings::default(),
        )
        .and_then(|mut request| {
            request.entry_machine_name = Some(Box::from(entry));
            publish_syntax_via_side_tables(request)
        });
        let _ = std::fs::remove_dir_all(&dir);
        result
    };

    let valid_source = r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

public data PoolState {
    counter: AtomicU64;
    value: u64;
}

public data PoolBuffer [linear]
    requires embed(self.stride) == embed(size_of::<PoolState>()), embed(self.base) % embed(align_of::<PoolState>()) == 0 {
    base: address;
    count: u64;
    stride: u64;
    live [erased]: |each|::EachAt<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, PoolState, base> in |resident|::Resident::Live<|resident|::Movable>, base, stride, 0u64, count> in |each|::EachAt::Custody;
}

machine bump(pool: @mutable PoolState) -> u64
reaches none {
    let previous: u64 = pool.counter.fetch_add(1u64, ReceivePublish);
    pool.value = previous;
    previous
}

machine bump_from_slice(pool_slice: @mutable [PoolState]) -> u64
requires pool_slice.length >= 1u64
reaches none {
    bump(@mutable pool_slice[0u64])
}

public machine exercise_direct(
    backing: PoolBuffer
) -> PoolBuffer
reaches none {
    mutable pool_buffer: PoolBuffer = move backing;
    let base: address = pool_buffer.base;
    let count: u64 = pool_buffer.count;
    let stride: u64 = pool_buffer.stride;
    let pool_slice: @mutable [PoolState] =
        |resident|::borrow_slice_mut::<PoolState, base, stride, count>(base, count, @mutable pool_buffer.live);
    let _direct: u64 = match pool_slice.length >= 1u64 {
        true -> bump(@mutable pool_slice[0u64]),
        false -> 0u64
    };
    let _via_helper: u64 = match pool_slice.length >= 1u64 {
        true -> bump_from_slice(pool_slice),
        false -> 0u64
    };
    move pool_buffer
}
"#;
    let _ = compile_with_library("positive", "exercise_direct", valid_source).unwrap_or_else(
        |errors| {
            panic!("mutable element borrow of resident PoolState slice must publish: {errors:?}")
        },
    );

    // Negative twin 1: taking `@mutable` from a shared `resident::borrow_slice` must fail closed.
    let shared_slice_source = r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

public data PoolState {
    counter: AtomicU64;
    value: u64;
}

public data PoolBuffer [linear]
    requires embed(self.stride) == embed(size_of::<PoolState>()), embed(self.base) % embed(align_of::<PoolState>()) == 0 {
    base: address;
    count: u64;
    stride: u64;
    live [erased]: |each|::EachAt<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, PoolState, base> in |resident|::Resident::Live<|resident|::Movable>, base, stride, 0u64, count> in |each|::EachAt::Custody;
}

machine bump(pool: @mutable PoolState) -> u64
reaches none {
    let previous: u64 = pool.counter.fetch_add(1u64, ReceivePublish);
    pool.value = previous;
    previous
}

public machine exercise_shared_refused(
    backing: PoolBuffer
) -> PoolBuffer
reaches none {
    let pool_buffer: PoolBuffer = move backing;
    let base: address = pool_buffer.base;
    let count: u64 = pool_buffer.count;
    let stride: u64 = pool_buffer.stride;
    let pool_slice: @[PoolState] =
        |resident|::borrow_slice::<|region|::Access::ReadWrite, |resident|::Movable, PoolState, base, stride, count>(base, count, @pool_buffer.live);
    let _direct: u64 = match pool_slice.length >= 1u64 {
        true -> bump(@mutable pool_slice[0u64]),
        false -> 0u64
    };
    move pool_buffer
}
"#;
    assert!(
        compile_with_library(
            "negative_shared",
            "exercise_shared_refused",
            shared_slice_source
        )
        .is_err(),
        "mutably borrowing an element of a shared resident::borrow_slice must fail closed"
    );

    // Negative twin 2: aliasing two `@mutable` borrows of the same resident slice element must fail closed.
    let aliased_source = r#"
use {omega}/language/core/memory/each.omg as each;
use {omega}/language/core/memory/region.omg as region;
use {omega}/language/core/memory/resident.omg as resident;

public data PoolState {
    counter: AtomicU64;
    value: u64;
}

public data PoolBuffer [linear]
    requires embed(self.stride) == embed(size_of::<PoolState>()), embed(self.base) % embed(align_of::<PoolState>()) == 0 {
    base: address;
    count: u64;
    stride: u64;
    live [erased]: |each|::EachAt<|region|::ActiveVirtual, |resident|::Resident<|region|::ActiveVirtual, |region|::Access::ReadWrite, PoolState, base> in |resident|::Resident::Live<|resident|::Movable>, base, stride, 0u64, count> in |each|::EachAt::Custody;
}

machine bump_two(first: @mutable PoolState, second: @mutable PoolState) -> u64
reaches none {
    let previous: u64 = first.counter.fetch_add(1u64, ReceivePublish);
    second.value = previous;
    previous
}

public machine exercise_alias_refused(
    backing: PoolBuffer
) -> PoolBuffer
reaches none {
    mutable pool_buffer: PoolBuffer = move backing;
    let base: address = pool_buffer.base;
    let count: u64 = pool_buffer.count;
    let stride: u64 = pool_buffer.stride;
    let pool_slice: @mutable [PoolState] =
        |resident|::borrow_slice_mut::<PoolState, base, stride, count>(base, count, @mutable pool_buffer.live);
    let _aliased: u64 = match pool_slice.length >= 1u64 {
        true -> bump_two(@mutable pool_slice[0u64], @mutable pool_slice[0u64]),
        false -> 0u64
    };
    move pool_buffer
}
"#;
    assert!(
        compile_with_library("negative_alias", "exercise_alias_refused", aliased_source).is_err(),
        "two simultaneous mutable borrows of the same resident slice element must fail closed"
    );
}

#[test]
fn build_obligations_preserve_source_identity() {
    for (valid, original, replacement, expected) in [
        (
            "boundary trait Meter { machine read(limit: u64, value: u64) reaches none requires limit <= 4 && value <= 60; }
             machine main() reaches Meter { Meter::read(4, 60); }",
            "4, 60", "4, 61", "value <= 60"
        ),
        (
            "domain u64::Small requires self <= 60;
             data Cell { value: u64 in Small; }
             machine take(value: u64 in Small) {}
             machine read(cells: @[Cell; 3]) { take(cells[1].value); }",
            "value: u64 in Small;", "value: u64;", "the parameter it is passed for declares `u64::Small`"
        ),
        (
            "data Mode { case Fast; case Slow; }
             machine choose() -> Mode { Mode::Fast }",
            "Mode::Fast", "Mode::Missing", "data `Mode` has no member `Missing`"
        ),
        (
            "data Cell { value: u64; }
             machine read(cell: @mutable Cell) { let alias: @mutable Cell = cell; }",
            "cell: @mutable", "cell: @", "this value grants only shared access"
        ),
    ] {
        assert_pipeline_accepts(valid);
        let invalid = valid.replace(original, replacement);
        assert_pipeline_refuses(&invalid, expected);
    }
}

#[test]
fn finite_call_permissions_follow_the_declared_generic_only() {
    let root = repo_root();
    let library = root.join("source/library");
    let publish = |case: &str| {
        let path = format!("samples/spec/language/finite_family_const_roster/{case}/main.omg");
        publish_additive_sample_entry_for_parity(&root, &path, &library, true, "main")
    };
    let artifact = publish("local").unwrap_or_else(|errors| panic!("{errors:?}"));
    assert_sealed_psi_artifact(&artifact);
    let Err(errors) = publish("invalid_local") else {
        panic!("ordinary runtime argument reached a const-only kernel");
    };
    assert_diagnostics_contain(
        &errors,
        "cannot pass a runtime value to `const` finite-family parameter",
    );
}

#[test]
fn indexed_record_contract_preserves_both_bounds_and_the_selected_field() {
    let source = include_str!("../../tests/fixtures/indexed_contract/run/record_field/main.omg");
    assert_pipeline_accepts(source);
    for bound in ["row < 4 && ", "column < 3 && "] {
        assert_pipeline_refuses(
            &source.replace(bound, ""),
            "contract index is not proved within its collection extent",
        );
    }
}

#[test]
fn range_failure_signed_index() {
    let source = include_str!("../../tests/fixtures/signed_index/refuse/outside_range/main.omg");
    assert_pipeline_accepts(&source.replace("-1", "1"));
    assert_pipeline_refuses(source, "cannot prove index is within length 8");
}

#[test]
fn range_failure_literal_difference() {
    let source =
        include_str!("../../tests/fixtures/literal_difference/refuse/outside_range/main.omg");
    assert_pipeline_accepts(&source.replace("0 - 1", "1 - 1"));
    assert_pipeline_refuses(
        source,
        "this anonymous calculation has the exact value -1, which does not fit in `u64`",
    );
}

#[test]
fn range_failure_matrix_extent() {
    let source = include_str!("../../tests/fixtures/matrix_extent/refuse/outside_range/main.omg");
    assert_pipeline_accepts(&source.replace("values[6]", "values[5]"));
    assert_pipeline_refuses(source, "cannot prove index `6` is within length 6");
}

#[test]
fn result_domain_overload_requires_the_declared_marker() {
    let source = include_str!("../../tests/fixtures/result_domain/accept/overload/main.omg");
    assert_pipeline_accepts(source);
    let mismatch = source.replace("in Duration { measure", "in Distance { measure");
    assert_pipeline_fails(&mismatch);
}

#[test]
fn layout_query_on_reference_to_nominal_record_uses_reference_descriptor() {
    let source = "
        data string [copy] requires self.value >= 7 {
            before: u64;
            value: u64;
            after: u64;
        }
        machine main() -> u64 {
            size_of::<@string>()
        }
    ";
    let checked = assert_pipeline_accepts(source);
    let has_reference_layout_subject = checked
        .checked
        .program()
        .elaboration()
        .module
        .scalars
        .scalar_applications
        .declarations()
        .iter()
        .any(|app| {
            if let terminal_psi::ScalarApplication::LayoutObservation { subject, .. } = app {
                checked
                    .checked
                    .program()
                    .elaboration()
                    .module
                    .types
                    .structural_types
                    .iter()
                    .find(|decl| decl.id == *subject)
                    .is_some_and(|decl| {
                        matches!(
                            decl.shape,
                            terminal_psi::StructuralTypeShape::Reference { .. }
                        )
                    })
            } else {
                false
            }
        });
    assert!(
        has_reference_layout_subject,
        "size_of::<@string>() must observe a Reference descriptor rather than unwrapping to the referent record"
    );
}

#[test]
fn retained_mutable_loan_restores_nested_array_field_domain_invariants() {
    let valid = "
        domain u64::ResidentValue requires self >= 0 && self <= 2147483647 && self != 42;
        domain u64::MarkerValue requires self >= 0 && self <= 100;
        data Cell [copy] { value: u64 in ResidentValue; }
        data Buffer [copy] { marker: u64 in MarkerValue; cells: [Cell; 3]; }
        data Pending<'source> [linear] { slot: u64; }
        boundary trait Writer {
            machine register<'source>(buffer: @'source mutable Buffer) -> Pending<'source> reaches none;
            machine complete<'source>(pending: Pending<'source>) reaches none;
        }
        machine main() reaches Writer {
            mutable buffer: Buffer = Buffer {
                marker: 91u64 as +MarkerValue,
                cells: [
                    Cell { value: 1u64 as +ResidentValue },
                    Cell { value: 37u64 as +ResidentValue },
                    Cell { value: 2u64 as +ResidentValue }
                ]
            };
            let pending: Pending = Writer::register(@mutable buffer);
            Writer::complete(pending);
            let remaining: u64 = 2147483647u64 - (buffer.cells[1].value as -ResidentValue);
            let marker_remaining: u64 = 100u64 - (buffer.marker as -MarkerValue);
            let _sum: u64 = remaining +% marker_remaining;
        }
    ";
    assert_pipeline_accepts(valid);
    let invalid = valid.replace(
        "Writer::complete(pending);",
        "let _forbidden: u64 = buffer.cells[1].value as -ResidentValue;\nWriter::complete(pending);",
    );
    assert_pipeline_fails(&invalid);
}

#[test]
fn constant_record_array_checks_each_domain_cast() {
    let source = r#"
        domain u64::Small requires self <= 100 && self != 42;
        data Cell [copy] { value: u64 in Small; }
        const VALUES: [Cell; 2] = [Cell { value: 1u64 as +Small }, Cell { value: 100u64 as +Small }];
        machine main() -> u64 { VALUES[1].value as -Small }
    "#;
    assert_pipeline_accepts(source);
    for invalid in ["101u64", "42u64"] {
        let errors = check_additive_pipeline(&source.replace("100u64", invalid))
            .err()
            .expect("invalid element");
        assert!(errors.iter().any(|error| error.message.contains("constant `VALUES` evaluation: cannot prove the value of this cast is in the domain it adds") && error.message.contains("self <= 100 && self != 42")), "{errors:?}");
    }
}

#[test]
fn stored_scalar_domain_bounds_a_fresh_read() {
    let source = r#"
        domain u64::Small requires self <= 100;
        data Box [copy] { number: u64 in Small; }
        machine consume(boxed: Box) -> u64 { 100u64 - (boxed.number as -Small) }
        machine main() -> u64 { consume(Box { number: 1u64 as +Small }) }
    "#;
    assert_pipeline_accepts(source);
    assert_pipeline_refuses(&source.replace("100u64", "99u64"), "may overflow");
}

#[test]
fn package_review_delegates_only_the_named_boundary_input() {
    let fixture = include_str!("../../tests/fixtures/access/run/review_member/main.omg");
    let directory =
        std::env::temp_dir().join(format!("omega-review-member-{}", std::process::id()));
    std::fs::create_dir_all(&directory).unwrap();
    let directory = std::fs::canonicalize(&directory).unwrap();
    let entry = directory.join("main.omg");
    let review = |source: &str| {
        std::fs::write(&entry, source).unwrap();
        let library = repo_root().join("source/library");
        let roots = super::SideTableImportRoots::with_library_root(&library);
        let mut timings = crate::CompileTimings::default();
        let loaded =
            SideTablePipelineRequest::from_entry_file_with_imports(&entry, &roots, &mut timings)
                .unwrap()
                .resolution;
        let mut files = Arc::unwrap_or_clone(loaded.sources.unwrap());
        let package = semantic_vocabulary::PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
        files.bind_anonymous_owner(&directory, package).unwrap();
        let primary = files
            .selected_files()
            .find(|file| file.path.as_ref() == entry.as_path())
            .unwrap()
            .source_id;
        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files),
            vec![primary],
            loaded.top_level_bindings,
        )
        .unwrap();
        let stage = crate::StageSource {
            parsed: std::sync::Arc::new(parsed),
            product: crate::compile_product::ProductSourceInputs {
                subject: Some(package),
                ..standalone_product_inputs()
            },
        };
        crate::compile_product::compile_product_for_review(&stage, &mut timings).map(
            |(reviewed, _)| {
                let module = reviewed.psi.view().module();
                assert!(module.entry.is_none());
                assert!(module.interfaces.provider_selections.is_empty());
            },
        )
    };
    for valid in [
        fixture.to_string(),
        fixture.replace("Local satisfies Store", "public Local satisfies Store"),
    ] {
        review(&valid).expect("a private helper can read the authorized input");
        for denied in [
            valid.replace("callable(Store::read)", "callable(Store::other)"),
            valid.replace("0u64", "inspect(cursor)"),
            valid.replace("machine inspect", "public machine inspect"),
        ] {
            let errors = review(&denied).expect_err("every path must authorize the read");
            assert_diagnostics_contain(&errors, "not allowed to read");
        }
    }
    std::fs::remove_dir_all(directory).unwrap();
}

#[test]
fn shared_slice_of_shared_byte_views_crosses_boundary_under_live_run() {
    let root = repo_root();
    let library = root.join("source/library");
    let temp_dir = create_unique_temp_dir("omega_shared_slice_of_byte_views_twins");
    let publish_inline = |name: &str,
                          src: &str|
     -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
        let entry = temp_dir.join(format!("{name}.omg"));
        std::fs::write(&entry, src).expect("write test case");
        let request = load_entry_request_with_library(&entry, &library)?;
        let produced = publish_syntax_via_side_tables(request)?;
        assert!(produced.evidence().is_some());
        produced.into_portable_publication().map_err(|error| {
            vec![diagnostics::Diagnostic::error(format!(
                "additive portable publication seal failed: {error:?}"
            ))]
        })
    };

    let valid_source = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Vault {
    secret: [u8; 4];
    public_bytes: [u8; 4];
}

public domain Vault::Sealed access VaultAccess;
VaultAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema,
            |layout|::Issuance::Only { routes: [|reflect|::callable(VaultStore::open)] }
        );
        |access|::allow_readers(
            @mutable plan,
            |reflect|::field(Vault::secret),
            [|reflect|::callable(VaultStore::open)]
        );
        plan
    }
}

public boundary trait VaultStore {
    machine open() -> Vault in Vault::Sealed reaches none;
}

public boundary trait ProcessLaunch {}

public boundary trait Launcher {
    machine spawn(
        executable: @[u8],
        arguments: @[@[u8]]
    ) -> u64
    blocks?
    reaches ProcessLaunch;
}

machine helper(vault: @Vault in Vault::Sealed) -> u64
reaches Launcher + ProcessLaunch
blocks? {
    let empty_args: [@[u8]; 0] = [];
    let literal_args: [@[u8]; 1] = ["arg"];
    let local_bytes: [u8; 4] = [1, 2, 3, 4];
    let local_args: [@[u8]; 1] = [@local_bytes[..]];
    let _first: u64 = blocks? Launcher::spawn("tool", @empty_args[..]);
    let _second: u64 = blocks? Launcher::spawn("tool", @literal_args[..]);
    let third: u64 = blocks? Launcher::spawn("tool", @local_args[..]);
    let _keep_vault: u8 = vault.public_bytes[0];
    third
}

public machine main(vault: @Vault in Vault::Sealed) -> u64
reaches Launcher + ProcessLaunch
blocks? {
    blocks? helper(vault)
}
"#;
    let artifact = publish_inline("shared_slice_of_bytes_positive", valid_source)
        .unwrap_or_else(|errors| {
            panic!(
                "ungoverned @[@[u8]] boundary arguments must pass alongside restricted storage: {errors:?}"
            )
        });
    assert_sealed_psi_artifact(&artifact);

    // Negative twin: passing a reader-restricted byte slice inside `@[@[u8]]`
    // must still fail closed.
    let restricted_source = valid_source.replace(
        "let local_args: [@[u8]; 1] = [@local_bytes[..]];",
        "let local_args: [@[u8]; 1] = [@vault.secret[..]];",
    );
    assert!(
        publish_inline("shared_slice_of_bytes_negative", &restricted_source).is_err(),
        "a reader-restricted byte slice inside @[@[u8]] must fail closed"
    );
    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn authorized_boundary_operations_on_access_policy_domain_twins() {
    let root = repo_root();
    let library = root.join("source/library");
    let temp_dir = create_unique_temp_dir("omega_authorized_boundary_access_policy");
    let publish_inline = |name: &str,
                          src: &str|
     -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
        let entry = temp_dir.join(format!("{name}.omg"));
        std::fs::write(&entry, src).expect("write test case");
        let request = load_entry_request_with_library(&entry, &library)?;
        let produced = publish_syntax_via_side_tables(request)?;
        assert!(produced.evidence().is_some());
        produced.into_portable_publication().map_err(|error| {
            vec![diagnostics::Diagnostic::error(format!(
                "additive portable publication seal failed: {error:?}"
            ))]
        })
    };

    let valid_source = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data DirCursor {
    handle: u64;
    offset: u64;
}

public domain DirCursor::Open access DirCursorAccess;
DirCursorAccess satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(
            @schema,
            |layout|::Issuance::Only { routes: [|reflect|::callable(DirService::open_dir)] }
        );
        |access|::allow_writers(@mutable plan, schema, [|reflect|::callable(DirService::read_next)]);
        |access|::allow_writers(@mutable plan, |reflect|::field(DirCursor::handle), []);
        |access|::allow_readers(
            @mutable plan,
            |reflect|::field(DirCursor::handle),
            [|reflect|::callable(DirService::read_next), |reflect|::callable(DirService::close_dir)]
        );
        plan
    }
}

public data ReadDir [linear] {
    cursor: DirCursor in DirCursor::Open;
}

public data OpenDirResult {
    case Error;
    case Ok(directory: ReadDir);
}

public boundary trait DirService {
    machine open_dir(path: @[u8]) -> OpenDirResult blocks? reaches none;
    machine read_next(directory: @mutable ReadDir) -> u64 blocks? reaches none;
    machine close_dir(directory: ReadDir) -> u64 blocks? reaches none;
}

public boundary trait UnauthorizedDirService {
    machine steal(directory: @mutable ReadDir) -> u64 blocks? reaches none;
}

machine scan_helper(dir_handle: @mutable ReadDir) -> u64
reaches DirService
blocks? {
    blocks? DirService::read_next(dir_handle)
}

public machine main() -> u64
reaches DirService
blocks? {
    let outcome: u64 = match blocks? DirService::open_dir("src") {
        OpenDirResult::Error -> 0u64,
        OpenDirResult::Ok { directory } -> {
            let count: u64 = blocks? scan_helper(@mutable directory);
            _ = blocks? DirService::close_dir(move directory);
            count
        }
    };
    outcome
}
"#;
    let artifact = publish_inline("authorized_dir_positive", valid_source)
        .unwrap_or_else(|errors| {
            panic!(
                "authorized open/read_next/close_dir boundary calls on governed ReadDir must pass: {errors:?}"
            )
        });
    assert_sealed_psi_artifact(&artifact);

    // Negative twin: calling an unauthorized boundary trait on `@mutable ReadDir`
    // must still fail closed.
    let unauthorized_source = valid_source
        .replace(
            "reaches DirService",
            "reaches DirService + UnauthorizedDirService",
        )
        .replace(
            "blocks? DirService::read_next(dir_handle)",
            "blocks? UnauthorizedDirService::steal(dir_handle)",
        );
    assert!(
        publish_inline("authorized_dir_negative", &unauthorized_source).is_err(),
        "an unauthorized boundary trait mutating governed ReadDir must fail closed"
    );
    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn nonpkgrev_local_mutable_slice_service_parents_and_plain_scalar_carrier_twins() {
    let root = repo_root();
    let library = root.join("source/library");
    let temp_dir = create_unique_temp_dir("omega_nonpkgrev_part1_twins");
    let publish_inline = |name: &str,
                          source_text: &str|
     -> Result<CanonicalTerminalArtifact, Vec<diagnostics::Diagnostic>> {
        let entry = temp_dir.join(format!("{name}.omg"));
        std::fs::write(&entry, source_text).expect("write test case");
        let request = load_entry_request_with_library(&entry, &library)?;
        let produced = publish_syntax_via_side_tables(request)?;
        produced.into_portable_publication().map_err(|error| {
            vec![diagnostics::Diagnostic::error(format!(
                "additive portable publication seal failed: {error:?}"
            ))]
        })
    };

    // 1. C4 twin: disjoint mutable subslices from a local `@mutable [i32]` view pass,
    //    while a mutable subslice from a shared local `@[i32]` view fails closed.
    let disjoint_valid = r#"
public machine exercise() -> i32 crashes? Trap {
    mutable entries: [i32; 4] = [10, 20, 30, 40];
    let items: @mutable [i32] = @mutable entries[..];
    let left: @mutable [i32] = @mutable items[0..2];
    let right: @mutable [i32] = @mutable items[2..4];
    left[0] = 11;
    right[1] = 41;
    entries[0] + entries[3]
}
"#;
    let disjoint_artifact = publish_inline("disjoint_local_view_pos", disjoint_valid)
        .unwrap_or_else(|errors| {
            panic!(
                "disjoint mutable subslices from local `@mutable [i32]` must publish: {errors:?}"
            )
        });
    assert_sealed_psi_artifact(&disjoint_artifact);

    let disjoint_invalid = disjoint_valid.replace(
        "let items: @mutable [i32] = @mutable entries[..];",
        "let items: @[i32] = @entries[..];",
    );
    assert!(
        publish_inline("disjoint_local_view_neg", &disjoint_invalid).is_err(),
        "a mutable subslice from a shared local `@[i32]` view must fail closed"
    );

    // 2. C5: multiple service parents declared in reverse ServiceId order publish canonically.
    let service_parents_source = r#"
public boundary trait FirstParent {
    machine first() -> u64 reaches none;
}

public boundary trait SecondParent {
    machine second() -> u64 reaches none;
}

public boundary trait ChildService: SecondParent + FirstParent {
    machine child() -> u64 reaches none;
}

public machine main() -> u64
reaches ChildService + FirstParent + SecondParent {
    _ = FirstParent::first();
    _ = SecondParent::second();
    ChildService::child()
}
"#;
    let service_parents_artifact = publish_inline("service_parents_order", service_parents_source)
        .unwrap_or_else(|errors| {
            panic!("multiple service parents must publish in canonical ServiceId order: {errors:?}")
        });
    assert_sealed_psi_artifact(&service_parents_artifact);

    // 3. C1: a policy-qualified `i64 in Wrapping` must not capture the canonical plain `i64`
    //    field carrier passed `@mutable cursor.position` to a boundary taking `@mutable i64`.
    let plain_carrier_source = r#"
use {omega}/language/core/numeric/numeric_policy.omg;

data Cursor {
    wrapped: i64 in |numeric_policy|::Wrapping;
    position: i64;
}

public boundary trait PositionHost {
    machine advance(position: @mutable i64) -> i64 reaches none;
}

public machine main() -> i64
reaches PositionHost {
    mutable cursor: Cursor = Cursor {
        wrapped: (1i64) as + |numeric_policy|::Wrapping,
        position: 0i64,
    };
    PositionHost::advance(@mutable cursor.position)
}
"#;
    let plain_carrier_artifact = publish_inline("plain_scalar_carrier", plain_carrier_source)
        .unwrap_or_else(|errors| {
            panic!("plain `i64` field alongside `i64 in Wrapping` must publish: {errors:?}")
        });
    assert_sealed_psi_artifact(&plain_carrier_artifact);
    let analyses = terminal_semantics::module_analyses::ModuleAnalyses::new(
        plain_carrier_artifact.semantic_module(),
    )
    .expect("prepare body service analyses");
    terminal_semantics::body_services::body_service_reaches_in(&analyses, &[])
        .expect("plain scalar field actual must match formal boundary telescope");

    let _ = std::fs::remove_dir_all(&temp_dir);
}

#[test]
fn generic_slice_specializations_emit_unique_structural_type_identities() {
    assert_portable_publishes(
        r#"
machine slice_len<T>(xs: @[T]) -> u64 {
    xs.length
}

machine main() -> u64 {
    let a: [u32; 2] = [1, 2];
    let b: [u64; 3] = [1, 2, 3];
    let s1: u64 = slice_len(@a[..]);
    let s2: u64 = slice_len(@b[..]);
    transition s1 == s2 {
        true -> 1,
        false -> 0
    }
}
"#,
        false,
    );
}

#[test]
fn generic_structural_domain_specializations_emit_unique_domain_identities() {
    assert_portable_publishes(
        r#"
data Holder<T> [copy] {
    value: T;
    count: u64;
}

domain<T> Holder<T>::NonEmpty<T> requires self.count > 0;

machine check_holder<T>(holder: Holder<T> in Holder::NonEmpty<T>) -> u64 {
    holder.count
}

machine main() -> u64 {
    let a: Holder<u32> = Holder { value: 1u32, count: 2u64 };
    let b: Holder<u64> = Holder { value: 3u64, count: 4u64 };
    let c1: u64 = check_holder(a as + Holder::NonEmpty<u32>);
    let c2: u64 = check_holder(b as + Holder::NonEmpty<u64>);
    transition c1 == c2 {
        true -> 1,
        false -> 0
    }
}
"#,
        false,
    );
}

#[test]
fn declaration_only_product_checks_as_inventory_and_stays_non_executable() {
    let mut sources = crate::source_inputs::SourceMap::default();
    let build_id = sources
        .add_checked_instance(
            PathBuf::from("build.omg"),
            "machine build() {}\n",
            PathBuf::from("."),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Build,
        )
        .source_id;
    let main_id = sources
        .add_checked_instance(
            PathBuf::from("main.omg"),
            "public data Table {\n    value: u8;\n}\n",
            PathBuf::from("."),
            None,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let parsed =
        crate::ParsedStageSources::parse(Arc::new(sources), vec![build_id, main_id], Vec::new())
            .expect("declaration-only package source must parse");
    let stage = crate::StageSource {
        parsed: std::sync::Arc::new(parsed),
        product: standalone_product_inputs(),
    };
    let mut timings = artifacts::compile_timings::CompileTimings::default();
    let compiled =
        crate::compile_product::compile_product_via_side_tables(&stage, None, &mut timings)
            .expect("declaration-only product must pass inventory review");
    let module = compiled.psi.semantic_module();
    assert!(module.entry.is_none());
    assert!(module.machines.is_empty());
    // Fail-closed negative twins: executable publication, interpreter, and
    // native lowering must continue to refuse the declaration-only module.
    assert!(
        terminal_codec::admit_psi_publication(module)
            .unwrap_err()
            .contains("tag 255")
    );
    assert_eq!(
        terminal_codec::first_unreviewed_row(module, None),
        Some((0, 255))
    );
    assert_eq!(
        terminal_codec::first_unreviewed_publication_row(module, None),
        Some((0, 255))
    );
}

fn bundled_inline_request(source: &str) -> SideTablePipelineRequest {
    SideTablePipelineRequest::from_sources_with_bundled_core(&[], &[("main.omg", source)])
        .expect("inline source parses")
}

fn check_and_publish_inline(source: &str) -> [Result<(), Vec<diagnostics::Diagnostic>>; 2] {
    let check = check_syntax_via_side_tables(bundled_inline_request(source)).map(|_| ());
    let publish = publish_syntax_via_side_tables(bundled_inline_request(source)).map(|_| ());
    [check, publish]
}

#[test]
fn judge_prepared_side_table_checks_positive_and_refuses_invalid() {
    let checked = check_syntax_via_side_tables(bundled_inline_request(
        "machine main(x: u64) -> u64 requires x > 0 reaches none { x }",
    ))
    .expect("valid side-table program should pass Stage 05 + Stage 06");
    assert!(checked.stats.typed.machine_count > 0);

    let refusal = check_syntax_via_side_tables(bundled_inline_request(
        "machine main(x: u64) -> u64 ensures result > 10 reaches none { x }",
    ))
    .err()
    .expect("unproved postcondition must fail closed in Stage 06");
    assert!(!refusal.is_empty());
}

#[test]
fn judge_and_publish_prepared_side_table_seals_valid_and_refuses_invalid() {
    let produced = publish_syntax_via_side_tables(bundled_inline_request(
        "machine main() -> u64 reaches none { 42u64 }",
    ))
    .expect("valid side-table program should publish sealed Psi");
    let sealed = produced
        .into_portable_publication()
        .expect("portable Psi seal");
    assert!(sealed.semantic_bytes().starts_with(b"PSITERM\0"));

    let refusal = publish_syntax_via_side_tables(bundled_inline_request(
        "machine main(x: u64) -> u64 ensures result > 10 reaches none { x }",
    ))
    .expect_err("invalid side-table program must fail closed before publication");
    assert!(!refusal.is_empty());
}

#[test]
fn prepared_contract_call_refusal_points_to_the_nested_call() {
    let source = "machine above(x: u64) -> bool8 reaches none {
        mutable flag: bool8 = false;
        flag = x > 0;
        flag
    }
    machine main(x: u64) -> u64 requires x < 10 && above(x) reaches none { x }";
    for result in check_and_publish_inline(source) {
        let diagnostics =
            result.expect_err("the predicate uses an assignment outside the inline subset");
        let [error] = diagnostics.as_slice() else {
            panic!("{diagnostics:?}");
        };
        assert!(
            error
                .message
                .contains("unsupported call expression in contract proposition")
        );
        let span = error.source_span.expect("predicate call").span;
        assert_eq!(span.start, source.rfind("above(x)").unwrap());
    }
}

#[test]
fn prepared_unused_result_keeps_the_rule_and_call_site() {
    let source = "machine read() -> u64 { 1 } machine main() { read(); }";
    for result in check_and_publish_inline(source) {
        let diagnostics = result.expect_err("a call result needs an explicit discard");
        let [error] = diagnostics.as_slice() else {
            panic!("{diagnostics:?}");
        };
        assert_eq!(
            error.refusal_kind,
            Some(diagnostics::CheckingRefusalKind::RuleViolation.into())
        );
        assert_eq!(
            error.message,
            "use the returned value or explicitly discard it with `_ =`"
        );
        assert_eq!(
            error.source_span.expect("call site").span.start,
            source.rfind("read()").unwrap()
        );
    }
}

#[test]
fn prepared_indexed_constructors_reach_their_law_in_check_and_publication() {
    use diagnostics::{CheckingRefusalKind, RefusalKind};
    let family = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../../samples/spec/language/source_indexed_type_parameter");
    for variant in ["local", "invalid_local"] {
        let source = std::fs::read_to_string(family.join(variant).join("main.omg")).unwrap();
        for result in check_and_publish_inline(&source) {
            if variant == "local" {
                result.expect("the constructor adds seven to the total");
            } else {
                let diagnostics = result.expect_err("adding eight cannot establish the same total");
                assert!(
                    diagnostics.iter().any(|diagnostic| diagnostic.refusal_kind
                        == Some(RefusalKind::Checking(CheckingRefusalKind::UnprovedLaw))),
                    "{diagnostics:?}"
                );
            }
        }
    }
}

#[test]
fn nested_inductive_citation_uses_the_actual_arguments() {
    use diagnostics::{CheckingRefusalKind, RefusalKind};

    for arguments in ["right, left", "right, right"] {
        let source = format!(
            "data Count {{ case Zero; case Next(previous: Count); }}
             boundary machine equal(first: Count, second: Count) -> Count
             reaches none ensures first == second;
             machine lemma(first: Count, second: Count) -> Count
             ensures first == second {{
                 transition {{ _ -> step(second, first) }}
                 machine step(left: Count, right: Count) -> Count {{
                     equal({arguments});
                     transition {{ _ -> Count::Zero }}
                 }}
             }}
             machine main() -> u64 {{ 0u64 }}"
        );
        let verdict = check_syntax_via_side_tables(bundled_inline_request(&source));
        if arguments == "right, left" {
            verdict.expect("the helper substitutes the two caller arguments");
        } else {
            let diagnostics = verdict
                .err()
                .expect("a reflexive citation cannot establish equality");
            assert!(
                diagnostics.iter().any(|diagnostic| diagnostic.refusal_kind
                    == Some(RefusalKind::Checking(CheckingRefusalKind::UnprovedLaw))),
                "{diagnostics:?}"
            );
        }
    }
}

#[test]
fn recursive_runtime_parameter_still_requires_finite_storage() {
    let source = "data Count { case Zero; case Next(previous: Count); }
         machine main(value: Count) -> Count { value }";
    let request = bundled_inline_request(source);
    let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request.resolution);
    assert!(resolved.is_ok(), "Stage 02 resolution should succeed");
    let typed = symbol_resolved_trees_to_typed_trees::type_resolved_syntax_program(resolved);
    assert!(typed.is_ok(), "Stage 03 typing should succeed");
    let prepared = typed_trees_to_prepared_typed_trees::prepare_syntax_side_table(
        &typed.ast,
        &typed.dense_index,
        &typed.resolved,
        &typed.typed,
    );
    use terminal_check_tables::{Construct, RefusalReason, RefusalSite};
    let Err(refusal) = crate::driver::frontend_pipeline::lower_side_table_compilation(
        prepared_typed_trees_to_chi::SideTableLoweringInput {
            syntax: &typed.ast,
            dense_index: &typed.dense_index,
            resolved: &typed.resolved,
            typed: &typed.typed,
            prepared: &prepared,
            entry_specialization: None,
        },
        crate::driver::frontend_pipeline::SideTableLoweringRequest {
            collect_mathematics: true,
            ..Default::default()
        },
    ) else {
        panic!("a recursive runtime parameter cannot have a finite layout")
    };
    assert_eq!(refusal.reason, RefusalReason::Unsupported);
    assert!(matches!(
        refusal.site,
        RefusalSite::Machine(_, Construct::Machine)
    ));
    let diagnostics = check_syntax_via_side_tables(bundled_inline_request(source))
        .err()
        .expect("recursive runtime storage must be refused");
    assert_eq!(
        diagnostics[0].message,
        format!("unsupported construct: {}", refusal.detail)
    );
}

#[test]
fn conditional_boundary_is_not_an_unconditional_inductive_axiom() {
    let source = "data Count { case Zero; case Next(previous: Count); }
         boundary machine conditional(first: Count, second: Count) -> Count
         reaches none requires first == second ensures first == second;
         machine lemma(first: Count, second: Count) -> Count
         ensures first == second {
             conditional(first, second);
             transition { _ -> Count::Zero }
         }
         machine main() -> u64 { 0u64 }";
    let diagnostics = check_syntax_via_side_tables(bundled_inline_request(source))
        .err()
        .expect("the citation has no evidence for its precondition");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.stage == Some(diagnostics::DiagnosticStage::Lowering))
    );
}

#[test]
fn internal_inductive_citation_requires_the_instantiated_premise() {
    for premise in ["left == right", "left == left"] {
        let source = format!(
            "data Count {{ case Zero; case Next(previous: Count); }}
             machine first(left: Count, right: Count) -> Count {{
                 transition {{ _ -> left }}
             }}
             machine equal(left: Count, right: Count) -> Count
             requires left == right ensures left == right {{
                 transition {{ _ -> first(left, right) }}
             }}
             machine cite(left: Count, right: Count) -> Count
             requires {premise} ensures first(left, left) == first(left, right) {{
                 _ = equal(left, right);
                 transition {{ _ -> first(left, right) }}
             }}
             machine main() {{}}"
        );
        let verdict = check_syntax_via_side_tables(bundled_inline_request(&source));
        if premise == "left == right" {
            verdict.expect("the caller establishes the premise");
        } else {
            let diagnostics = verdict
                .err()
                .expect("reflexivity cannot discharge the citation");
            assert_diagnostics_contain(&diagnostics, "premise");
        }
    }
}

#[test]
fn borrowed_array_predicate_checks_the_referent() {
    for last in [0, 1] {
        let source = format!(
            "domain [u16; 2]::Terminated requires self[1] == 0;
             data Name<'scope> {{ words: @'scope [u16; 2] in Terminated; }}
             machine main() {{
                 mutable words: [u16; 2];
                 words[0] = 5;
                 words[1] = {last};
                 let name: Name = Name {{ words: (@words) as +Terminated }};
             }}"
        );
        let verdict = check_syntax_via_side_tables(bundled_inline_request(&source));
        if last == 0 {
            verdict.expect("the final word establishes the predicate");
        } else {
            let diagnostics = verdict.err().expect("the last element is nonzero");
            assert_diagnostics_contain(&diagnostics, "Terminated");
        }
    }
}

#[test]
fn selected_decoder_preserves_the_proved_payload_field() {
    let source = "data Pair [copy] { first: u8; last: u8; }
        data Result [copy] { case Ok(value: Pair); case Invalid; }
        trait Decoder {
            machine valid(input: Pair) -> bool8 reaches none;
            machine decode(input: Pair) -> Result reaches none;
        }
        Local satisfies Decoder {
            machine valid(input: Pair) -> bool8 reaches none { input.first == 1u8 }
            machine decode(input: Pair) -> Result reaches none {
                transition input.first == 1u8 {
                    true -> Result::Ok { value: Pair { first: input.first, last: input.FIELD } },
                    false -> Result::Invalid
                }
            }
        }
        machine read(input: Pair) -> Result
        requires input.first == 1u8
        ensures result in Result::Ok
        ensures result.value.last == input.last { Local::decode(input) }
        machine inspect(input: Pair) -> Result {
            let outcome: Result = match Local::valid(input) { true -> read(input), false -> Result::Invalid }; outcome
        }
        machine main() {}";
    for field in ["last", "first"] {
        let verdict =
            check_syntax_via_side_tables(bundled_inline_request(&source.replace("FIELD", field)));
        if field == "last" {
            verdict.expect("validity implies the decoder returns both fields");
        } else {
            let diagnostics = verdict
                .err()
                .expect("the first field cannot stand in for the last");
            assert_diagnostics_contain(&diagnostics, "ensures");
        }
    }
}

#[test]
fn closed_provider_checks_borrowed_slice_fields_of_mutable_packed_record() {
    let positive = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Token {
    id: u64;
}
public domain Token::Locked access ReadOnly;
ReadOnly satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_writers(@mutable plan, schema, []);
        plan
    }
}

public data FastBus<'m> {
    wram: @'m mutable [u8];
    rom: @'m [u8];
    writes: u64;
}
public boundary trait BlockProvider {
    machine run<'m>(bus: @mutable FastBus<'m>) -> u64 reaches none;
}

machine dispatch<'m>(wram: @'m mutable [u8], rom: @'m [u8]) -> u64 reaches none {
    mutable bus: FastBus<'m> = FastBus { wram: wram, rom: rom, writes: 0u64 };
    BlockProvider::run(@mutable bus)
}

public machine main() -> u64 reaches none {
    mutable open: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    let rom: [u8; 4] = [5u8, 6u8, 7u8, 8u8];
    let token: Token in Token::Locked = Token { id: 9u64 } as +Token::Locked;
    dispatch(@mutable open[..], @rom[..]) ^ token.id
}
"#;
    let negative = r#"
use {omega}/language/core/memory/access.omg as access;
use {omega}/language/core/memory/layout.omg as layout;
use {omega}/language/core/types/reflect.omg as reflect;

public data Token {
    id: u64;
}
public domain Token::Locked access ReadOnly;
ReadOnly satisfies |layout|::AccessPolicy {
    machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {
        mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);
        |access|::allow_writers(@mutable plan, schema, []);
        plan
    }
}

public data LockedBus<'m> {
    wram: @'m mutable [u8];
    token: @'m mutable Token in Token::Locked;
}
public boundary trait BlockProvider {
    machine run_locked<'m>(bus: @mutable LockedBus<'m>) -> u64 reaches none;
}

machine dispatch<'m>(wram: @'m mutable [u8], token: @'m mutable Token in Token::Locked) -> u64 reaches none {
    mutable bus: LockedBus<'m> = LockedBus { wram: wram, token: token };
    BlockProvider::run_locked(@mutable bus)
}

public machine main() -> u64 reaches none {
    mutable open: [u8; 4] = [1u8, 2u8, 3u8, 4u8];
    mutable token: Token in Token::Locked = Token { id: 9u64 } as +Token::Locked;
    dispatch(@mutable open[..], @mutable token)
}
"#;
    let check_with_stdlib = |name: &str, text: &str| {
        let unique = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos());
        let dir = std::env::temp_dir().join(format!("omega_packed_rec_prov_{name}_{unique}"));
        std::fs::create_dir_all(&dir).expect("create temp dir");
        let entry = dir.join("main.omg");
        std::fs::write(&entry, text).expect("write temp entry");
        let library_root = repo_root().join("source/library");
        let import_roots = super::SideTableImportRoots::with_library_root(&library_root);
        let req = super::SideTablePipelineRequest::from_entry_file_with_imports(
            &entry,
            &import_roots,
            &mut crate::CompileTimings::default(),
        );
        let verdict = req.and_then(check_syntax_via_side_tables);
        let _ = std::fs::remove_dir_all(&dir);
        verdict
    };

    check_with_stdlib("pos", positive).expect(
        "closed provider taking packed record with ungoverned mutable/immutable slices must pass under a governed root",
    );

    let err = check_with_stdlib("neg", negative)
        .err()
        .expect("passing a write-restricted governed borrow inside a mutable packed record to an unauthorized provider must be refused");
    assert!(
        !err.is_empty(),
        "expected refusal for governed borrow inside packed record passed to unauthorized provider"
    );
}

#[test]
fn old_boolean_proposition_reads_entry_state_and_rejects_misuse() {
    let positive = r#"
data FlagState {
    closed: bool8;
    count: u64;
}

machine write_when_open(state: @mutable FlagState) -> u64
    ensures !old(state.closed) || result == 0u64
    ensures old(state.closed) || state.closed
    reaches none
{
    transition state.closed {
        true -> 0u64,
        false -> mark_closed(state)
    }

    machine mark_closed(state: @mutable FlagState) -> u64
        ensures result == 1u64 && state.closed
        reaches none
    {
        state.closed = true;
        1u64
    }
}

public machine main() -> u64 reaches none {
    mutable state: FlagState = FlagState { closed: false, count: 0u64 };
    write_when_open(@mutable state)
}
"#;
    for result in check_and_publish_inline(positive) {
        result.expect("old(bool8) proposition in ensures must check and publish");
    }

    let negative_entry_vs_exit = r#"
data FlagState {
    closed: bool8;
}

machine flip(state: @mutable FlagState) -> u64
    ensures old(state.closed)
    reaches none
{
    state.closed = true;
    1u64
}

public machine main() -> u64 reaches none {
    mutable state: FlagState = FlagState { closed: false };
    flip(@mutable state)
}
"#;
    for result in check_and_publish_inline(negative_entry_vs_exit) {
        let diagnostics = result.expect_err(
            "ensures old(state.closed) must check entry state and fail when entry was false",
        );
        assert!(!diagnostics.is_empty());
    }

    let negative_requires_old = r#"
data FlagState {
    closed: bool8;
}

machine bad(state: @mutable FlagState) -> u64
    requires !old(state.closed)
    reaches none
{
    0u64
}

public machine main() -> u64 reaches none {
    mutable state: FlagState = FlagState { closed: false };
    bad(@mutable state)
}
"#;
    for result in check_and_publish_inline(negative_requires_old) {
        let diagnostics = result.expect_err("old(...) in requires must be refused");
        assert!(
            diagnostics.iter().any(|d| d
                .message
                .contains("old(...) is only allowed in ensures clauses")),
            "unexpected diagnostics: {diagnostics:?}"
        );
    }

    let negative_bool_cast = r#"
data FlagState {
    closed: bool8;
}

machine bad_cast(state: @mutable FlagState) -> u64
    ensures old(state.closed as u8) == 0u8 || result == 0u64
    reaches none
{
    0u64
}

public machine main() -> u64 reaches none {
    mutable state: FlagState = FlagState { closed: false };
    bad_cast(@mutable state)
}
"#;
    for result in check_and_publish_inline(negative_bool_cast) {
        let diagnostics = result.expect_err("bool8 as u8 cast in contract must fail cleanly");
        assert!(
            diagnostics
                .iter()
                .any(|d| d.message.contains("unsupported cast in contract clause")),
            "expected clean unsupported-cast refusal instead of malformed proposition: {diagnostics:?}"
        );
    }

    let negative_old_case_membership = r#"
data Phase {
    case Open;
    case Closed;
}

data Conn {
    phase: Phase;
}

machine bad_case(conn: @mutable Conn) -> u64
    ensures old(conn.phase) in Phase::Open
    reaches none
{
    conn.phase = Phase::Open;
    1u64
}

public machine main() -> u64 reaches none {
    mutable conn: Conn = Conn { phase: Phase::Closed };
    bad_case(@mutable conn)
}
"#;
    for result in check_and_publish_inline(negative_old_case_membership) {
        let diagnostics = result.expect_err(
            "ensures old(conn.phase) in Phase::Open must check entry state and fail when entry was not proven Open",
        );
        assert!(!diagnostics.is_empty());
    }

    let negative_old_wrapped_case_membership = r#"
data Phase {
    case Open;
    case Closed;
}

data Conn {
    phase: Phase;
}

machine bad_case_wrapped(conn: @mutable Conn) -> u64
    ensures old(conn.phase in Phase::Open)
    reaches none
{
    conn.phase = Phase::Open;
    1u64
}

public machine main() -> u64 reaches none {
    mutable conn: Conn = Conn { phase: Phase::Closed };
    bad_case_wrapped(@mutable conn)
}
"#;
    for result in check_and_publish_inline(negative_old_wrapped_case_membership) {
        let diagnostics = result.expect_err(
            "ensures old(conn.phase in Phase::Open) must check entry state and fail when entry was not proven Open",
        );
        assert!(!diagnostics.is_empty());
    }
}

#[test]
fn old_structural_case_membership_reads_entry_state_and_rejects_misuse() {
    // Positive 1: unmodified @mutable variant preserves case equality across entry and exit,
    // and both `old(x.phase) in Phase::Open` and `old(x.phase in Phase::Open)` observe entry
    // state even after the body mutates `conn.phase` to `Phase::Closed`.
    let positive = r#"
data Phase {
    case Open;
    case Closed;
}

data Conn {
    phase: Phase;
    count: u64;
}

machine keep_phase(conn: @mutable Conn) -> u64
    ensures (conn.phase in Phase::Open) == (old(conn.phase) in Phase::Open)
    ensures (conn.phase in Phase::Closed) == old(conn.phase in Phase::Closed)
    reaches none
{
    conn.count = 1u64;
    conn.count
}

machine close_if_open(conn: @mutable Conn) -> u64
    requires conn.phase in Phase::Open
    ensures old(conn.phase) in Phase::Open
    ensures old(conn.phase in Phase::Open)
    ensures conn.phase in Phase::Closed
    reaches none
{
    conn.phase = Phase::Closed;
    1u64
}

machine conditional_close(conn: @mutable Conn) -> u64
    ensures !old(conn.phase in Phase::Open) || conn.phase in Phase::Closed
    reaches none
{
    transition conn.phase {
        Phase::Open -> do_close(conn),
        Phase::Closed -> 0u64
    }

    machine do_close(conn: @mutable Conn) -> u64
        ensures conn.phase in Phase::Closed
        reaches none
    {
        conn.phase = Phase::Closed;
        1u64
    }
}

public machine main() -> u64 reaches none {
    mutable conn: Conn = Conn { phase: Phase::Open, count: 0u64 };
    _ = keep_phase(@mutable conn);
    let r: u64 = close_if_open(@mutable conn);
    _ = conditional_close(@mutable conn);
    r
}
"#;
    for result in check_and_publish_inline(positive) {
        result.expect(
            "entry-state old(...) structural case membership in ensures must check and publish",
        );
    }
    let produced = publish_syntax_via_side_tables(bundled_inline_request(positive))
        .expect("entry-state old(...) structural case membership must publish");
    let sealed = produced
        .into_portable_publication()
        .expect("entry-state old(...) structural case membership must seal to portable Psi");
    assert!(sealed.semantic_bytes().starts_with(b"PSITERM\0"));

    // Negative 1: mutated variant must reject `(x.phase in Open) == (old(x.phase) in Open)`.
    let negative_mutated_biconditional = r#"
data Phase {
    case Open;
    case Closed;
}

data Conn {
    phase: Phase;
}

machine mutate_phase(conn: @mutable Conn) -> u64
    requires conn.phase in Phase::Open
    ensures (conn.phase in Phase::Open) == (old(conn.phase) in Phase::Open)
    reaches none
{
    conn.phase = Phase::Closed;
    1u64
}

public machine main() -> u64 reaches none {
    mutable conn: Conn = Conn { phase: Phase::Open };
    mutate_phase(@mutable conn)
}
"#;
    for result in check_and_publish_inline(negative_mutated_biconditional) {
        let diagnostics = result.expect_err(
            "mutated variant must reject `(conn.phase in Open) == (old(conn.phase) in Open)`",
        );
        assert!(!diagnostics.is_empty());
    }

    // Negative 2: `old(...)` on case membership in `requires` must still be refused.
    for clause in [
        "requires old(conn.phase) in Phase::Open",
        "requires old(conn.phase in Phase::Open)",
    ] {
        let source = format!(
            r#"
data Phase {{
    case Open;
    case Closed;
}}

data Conn {{
    phase: Phase;
}}

machine bad_requires(conn: @mutable Conn) -> u64
    {clause}
    reaches none
{{
    0u64
}}

public machine main() -> u64 reaches none {{
    mutable conn: Conn = Conn {{ phase: Phase::Open }};
    bad_requires(@mutable conn)
}}
"#
        );
        for result in check_and_publish_inline(&source) {
            let diagnostics = result.expect_err("old(...) case membership in requires must fail");
            assert!(
                diagnostics.iter().any(|d| d
                    .message
                    .contains("old(...) is only allowed in ensures clauses")),
                "unexpected diagnostics for `{clause}`: {diagnostics:?}"
            );
        }
    }
}
