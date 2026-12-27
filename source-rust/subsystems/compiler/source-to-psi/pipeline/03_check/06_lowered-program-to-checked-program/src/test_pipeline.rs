// Lowers Omega source fixtures through frozen `SyntaxTrees` and Stages 02 -> 05 side-tables, dropping frontend tables at the Stage 05 cliff before Stage 06 checking runs.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use diagnostics::Diagnostic;
use prepared_source::side_table::SpecId;
use terminal_check_tables::RootPurpose;
use terminal_check_tables::compilation::{
    CompilationForPublication, PreparedCompilation, TerminalCompilation,
};
use terminal_check_tables::mathematics::MathematicalSignature;
use terminal_check_tables::program::Elaboration;

pub(crate) const CORE_INDEXING_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/collections/indexing.omg"
));
pub(crate) const CORE_NAT_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/math/nat.omg"
));
pub(crate) const CORE_ALGEBRA_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/proof/algebra.omg"
));
pub(crate) const CORE_BYTE_OBSERVATION_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/collections/byte_observation.omg"
));
pub(crate) const CORE_INTEGER_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/numeric/integer.omg"
));
pub(crate) const CORE_NUMERIC_POLICY_SOURCE: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../../source/library/core/numeric/numeric_policy.omg"
));

pub(crate) fn find_entry_specialization_by_name(
    syntax: &syntax_trees::SyntaxTrees,
    dense_index: &syntax_trees::DenseSyntaxIndex,
    prepared: &prepared_source::side_table::PreparedSideTable,
    entry_name: &str,
) -> Option<SpecId> {
    let target_decl_index = syntax.roots.items.iter().copied().find_map(|handle| {
        let machine = syntax.root_item(handle).as_machine()?;
        if machine.name.as_str(syntax) == entry_name {
            dense_index.items.slot_index(handle)
        } else {
            None
        }
    })?;
    prepared.specs.iter().enumerate().find_map(|(index, spec)| {
        if spec.declaration_index == target_decl_index && spec.type_args.length == 0 {
            Some(SpecId::from_zero_based(index))
        } else {
            None
        }
    })
}

pub(crate) fn build_request_with_core(
    source: &str,
    package: Option<semantic_vocabulary::PackageKeyIdentity>,
    extra_core: &[(&str, &str)],
) -> crate::resolution::ResolutionRequest {
    let mut sources = crate::source_inputs::SourceMap::default();
    let root = PathBuf::from("fixture");
    let main_id = sources
        .add_checked_instance(
            root.join("main.omg"),
            source,
            root,
            package,
            source_admission::SourceOrigin::User,
            source_admission::SourceResolutionStratum::Base,
            source_provenance::DependencyScope::Product,
        )
        .source_id;
    let tokens = crate::frontend_fixture::Lexer::new(source)
        .tokenize()
        .expect("tokenize fixture source");
    let mut syntax = crate::frontend_fixture::parse_syntax_trees_with_id(main_id, &tokens)
        .expect("parse fixture");

    let core_root = Path::new("core");
    let foundation_source = std::str::from_utf8(bundled_declarations::bytes(
        language_core::bundled_files::BundledFile::CoreFoundation,
    ))
    .expect("bundled foundation UTF-8");
    let default_core: &[(&str, &str)] = &[
        ("collections/indexing.omg", CORE_INDEXING_SOURCE),
        ("proof/foundation.omg", foundation_source),
        ("proof/algebra.omg", CORE_ALGEBRA_SOURCE),
        ("math/nat.omg", CORE_NAT_SOURCE),
    ];
    let mut all_core: Vec<(String, String)> = default_core
        .iter()
        .map(|(rel, text)| ((*rel).to_owned(), (*text).to_owned()))
        .collect();
    if source.contains("numeric_policy") {
        all_core.push((
            "numeric/integer.omg".to_owned(),
            CORE_INTEGER_SOURCE.to_owned(),
        ));
        all_core.push((
            "numeric/numeric_policy.omg".to_owned(),
            CORE_NUMERIC_POLICY_SOURCE.to_owned(),
        ));
    }
    for (rel, text) in extra_core {
        all_core.push(((*rel).to_owned(), (*text).to_owned()));
    }
    if source.contains("memory/layout.omg")
        || source.contains("memory/access.omg")
        || source.contains("types/reflect.omg")
    {
        let core_disk_root =
            Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../../../../../source/library/core");
        let mut loaded: Vec<String> = all_core.iter().map(|(rel, _)| rel.clone()).collect();
        let mut queue: std::collections::VecDeque<String> = [
            "memory/layout.omg",
            "memory/access.omg",
            "types/reflect.omg",
        ]
        .into_iter()
        .map(str::to_owned)
        .collect();
        while let Some(rel) = queue.pop_front() {
            if loaded.iter().any(|existing| existing == &rel) {
                continue;
            }
            loaded.push(rel.clone());
            let text = std::fs::read_to_string(core_disk_root.join(&rel))
                .unwrap_or_else(|error| panic!("read core file {rel}: {error}"));
            for line in text.lines() {
                let trimmed = line.trim();
                if let Some(rest) = trimmed.strip_prefix("use ") {
                    let target = rest
                        .split_whitespace()
                        .next()
                        .unwrap_or("")
                        .trim_end_matches(';');
                    if !target.is_empty()
                        && !target.starts_with('{')
                        && !loaded.iter().any(|existing| existing == target)
                    {
                        queue.push_back(target.to_owned());
                    }
                }
            }
            all_core.push((rel, text));
        }
    }
    for (rel, text) in &all_core {
        let core_id = sources
            .add_checked_instance(
                core_root.join(rel),
                text.as_str(),
                core_root.to_path_buf(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let mut scratch = tokens::TokenScratch::default();
        let lexed = source_lexer::lex_unit_reusing(text, &mut scratch).expect("lex bundled core");
        source_parser::parse_with_shared_source(
            &mut syntax,
            core_id,
            source_admission::SlabStr::from(text.as_str()),
            &lexed,
        )
        .expect("parse bundled core");
    }

    crate::resolution::ResolutionRequest {
        syntax,
        sources: Some(Arc::new(sources)),
        top_level_bindings: Vec::new(),
    }
}

pub(crate) fn lower_request_for_entry(
    request: crate::resolution::ResolutionRequest,
    entry_name: Option<&str>,
    publication: Option<terminal_codec::TerminalPublication>,
) -> Result<
    (
        Elaboration,
        MathematicalSignature,
        Vec<terminal_check_tables::compilation::GenericForms>,
    ),
    Vec<Diagnostic>,
> {
    let sources = request.sources.clone();
    let resolved_program = crate::resolution::resolve_to_side_table(request);
    if !resolved_program.is_ok() {
        return Err(resolved_program
            .side_table
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table resolution refused ({:?})",
                    refusal.kind
                ))
                .with_source_span(refusal.span)
            })
            .collect());
    }
    let typed_program = crate::typing::type_resolved_syntax_program(resolved_program);
    if !typed_program.is_ok() {
        return Err(typed_program
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!("side-table typing refused ({:?})", refusal.kind))
                    .with_source_span(refusal.span)
            })
            .collect());
    }
    let prepared = crate::preparation::prepare_syntax_side_table(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
    );
    if !prepared.is_ok() {
        return Err(prepared
            .refusals()
            .iter()
            .map(|refusal| {
                Diagnostic::error(format!(
                    "side-table preparation refused ({:?})",
                    refusal.kind
                ))
            })
            .collect());
    }
    let entry_specialization = match entry_name {
        Some(name) => find_entry_specialization_by_name(
            &typed_program.ast,
            &typed_program.dense_index,
            &prepared,
            name,
        ),
        None => None,
    };
    let input = crate::lowering::SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization,
    };
    let lowered = crate::lowering::lower_side_table_compilation(
        input,
        crate::lowering::SideTableLoweringRequest {
            sources: publication
                .is_none()
                .then_some(sources.as_deref())
                .flatten(),
            entry_scope: if publication.is_some() {
                crate::lowering::SideTableEntryScope::Auto
            } else {
                crate::lowering::SideTableEntryScope::PrimaryFile
            },
            publication: publication.unwrap_or_default(),
            collect_mathematics: publication.is_none(),
            ..Default::default()
        },
    )
    .map_err(|refusal| {
        vec![Diagnostic::error(format!(
            "side-table lowering refused ({:?}: {})",
            refusal.reason, refusal.detail
        ))]
    })?;
    let (elaboration, mathematics) = (lowered.elaboration, lowered.mathematics);
    let forms = crate::lowering::lower_side_table_declaration_forms(
        crate::lowering::SideTableLoweringInput {
            syntax: &typed_program.ast,
            dense_index: &typed_program.dense_index,
            resolved: &typed_program.resolved,
            typed: &typed_program.typed,
            prepared: &prepared,
            entry_specialization,
        },
        crate::lowering::SideTableTarget::default(),
    )
    .map_err(|refusal| {
        vec![Diagnostic::error(format!(
            "side-table declaration forms refused ({:?}: {})",
            refusal.reason, refusal.detail
        ))]
    })?;
    Ok((elaboration, mathematics, forms))
}

pub(crate) fn prepare_compilation_from_request(
    request: crate::resolution::ResolutionRequest,
    entry_name: Option<&str>,
    publication: Option<terminal_codec::TerminalPublication>,
    root_purpose: RootPurpose,
) -> Result<TerminalCompilation, Vec<Diagnostic>> {
    let (elaboration, mathematics, forms) =
        lower_request_for_entry(request, entry_name, publication)?;
    Ok(TerminalCompilation::Prepared(PreparedCompilation {
        root_purpose,
        synchronization_providers: Vec::new(),
        closure: Ok(elaboration),
        further: Vec::new(),
        arrivals: Vec::new(),
        forms,
        witnesses: Vec::new(),
        specializations: arena::IdTable::default(),
        selection_witnesses: Vec::new(),
        mathematics,
    }))
}

pub(crate) fn lower_entry_with_core(source: &str) -> Elaboration {
    let request = build_request_with_core(source, None, &[]);
    let (elaboration, _, _) =
        lower_request_for_entry(request, Some("entry"), None).expect("lower entry with core");
    elaboration
}

pub(crate) fn lower_source_with_core_entry(
    source: &str,
    entry_name: Option<&str>,
) -> Result<Elaboration, Vec<Diagnostic>> {
    let request = build_request_with_core(source, None, &[]);
    let (elaboration, _, _) = lower_request_for_entry(request, entry_name, None)?;
    Ok(elaboration)
}

pub(crate) fn lower_source_with_core_and_publication(
    source: &str,
    entry_name: Option<&str>,
    publication: terminal_codec::TerminalPublication,
) -> Elaboration {
    let request = build_request_with_core(source, None, &[]);
    let (elaboration, _, _) = lower_request_for_entry(request, entry_name, Some(publication))
        .expect("lower source with publication");
    elaboration
}

pub(crate) fn prepare_source_with_core(
    source: &str,
    entry_name: Option<&str>,
) -> TerminalCompilation {
    let request = build_request_with_core(source, None, &[]);
    prepare_compilation_from_request(request, entry_name, None, RootPurpose::Execution)
        .expect("prepare source with core")
}

pub(crate) fn judge_compilation_source(
    source: &str,
    entry_name: Option<&str>,
) -> Vec<crate::RouteVerdict> {
    let program = prepare_source_with_core(source, entry_name);
    crate::judge_compilation(program)
        .into_iter()
        .map(|result| result.expect("checker must return a route verdict"))
        .collect()
}

pub(crate) fn judge_with_byte_observation(source: &str) -> crate::RouteVerdict {
    let full = format!("use {{omega}}/language/core/collections/byte_observation.omg;\n{source}");
    let request = build_request_with_core(
        &full,
        None,
        &[(
            "collections/byte_observation.omg",
            CORE_BYTE_OBSERVATION_SOURCE,
        )],
    );
    let (elaboration, _, _) = lower_request_for_entry(request, Some("entry"), None)
        .expect("lower byte_observation fixture");
    crate::judge(Ok(elaboration)).expect("checker must return a route verdict")
}

pub(crate) fn judge_compilation_with_byte_observation(source: &str) -> Vec<crate::RouteVerdict> {
    let full = format!("use {{omega}}/language/core/collections/byte_observation.omg;\n{source}");
    let request = build_request_with_core(
        &full,
        None,
        &[(
            "collections/byte_observation.omg",
            CORE_BYTE_OBSERVATION_SOURCE,
        )],
    );
    let program =
        prepare_compilation_from_request(request, Some("entry"), None, RootPurpose::Execution)
            .expect("prepare byte_observation fixture");
    crate::judge_compilation(program)
        .into_iter()
        .map(|result| result.expect("checker must return a route verdict"))
        .collect()
}

pub(crate) fn judge_with_float_ops(source: &str) -> crate::RouteVerdict {
    crate::judge(Ok(lower_entry_with_core(source))).expect("checker must return a route verdict")
}

pub(crate) fn lower_source_with_core_checked(
    source: &str,
    entry_name: Option<&str>,
) -> terminal_check_tables::Checked<Elaboration> {
    let request = build_request_with_core(source, None, &[]);
    let sources = request.sources.clone();
    let resolved_program = crate::resolution::resolve_to_side_table(request);
    assert!(
        resolved_program.is_ok(),
        "side-table resolution refused: {:?}",
        resolved_program.side_table.refusals()
    );
    let typed_program = crate::typing::type_resolved_syntax_program(resolved_program);
    assert!(
        typed_program.is_ok(),
        "side-table typing refused: {:?}",
        typed_program.refusals()
    );
    let prepared = crate::preparation::prepare_syntax_side_table(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
    );
    assert!(
        prepared.is_ok(),
        "side-table preparation refused: {:?}",
        prepared.refusals()
    );
    let entry_specialization = entry_name.and_then(|name| {
        find_entry_specialization_by_name(
            &typed_program.ast,
            &typed_program.dense_index,
            &prepared,
            name,
        )
    });
    let input = crate::lowering::SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization,
    };
    crate::lowering::lower_side_table_compilation(
        input,
        crate::lowering::SideTableLoweringRequest {
            sources: sources.as_deref(),
            entry_scope: crate::lowering::SideTableEntryScope::PrimaryFile,
            collect_mathematics: true,
            ..Default::default()
        },
    )
    .map(|lowered| lowered.elaboration)
}

pub(crate) fn side_table_compilation_from_request(
    request: crate::resolution::ResolutionRequest,
    entry_name: Option<&str>,
) -> impl CompilationForPublication<Source = ()> {
    let program =
        prepare_compilation_from_request(request, entry_name, None, RootPurpose::Execution)
            .expect("prepare side-table compilation");
    crate::SideTableTestCompilation { program }
}

pub(crate) fn lower_generic_entry_with_core(source: &str, name: &str) -> Elaboration {
    let request = build_request_with_core(source, None, &[]);
    let sources = request.sources.clone();
    let resolved_program = crate::resolution::resolve_to_side_table(request);
    assert!(
        resolved_program.is_ok(),
        "generic resolution refused: {:?}",
        resolved_program.side_table.refusals()
    );
    let typed_program = crate::typing::type_resolved_syntax_program(resolved_program);
    assert!(
        typed_program.is_ok(),
        "generic typing refused: {:?}",
        typed_program.refusals()
    );
    let prepared = crate::preparation::prepare_syntax_side_table(
        &typed_program.ast,
        &typed_program.dense_index,
        &typed_program.resolved,
        &typed_program.typed,
    );
    assert!(
        prepared.is_ok(),
        "generic preparation refused: {:?}",
        prepared.refusals()
    );
    let input = crate::lowering::SideTableLoweringInput {
        syntax: &typed_program.ast,
        dense_index: &typed_program.dense_index,
        resolved: &typed_program.resolved,
        typed: &typed_program.typed,
        prepared: &prepared,
        entry_specialization: None,
    };
    let forms = crate::lowering::lower_side_table_declaration_forms(
        input,
        crate::lowering::SideTableTarget::default(),
    )
    .expect("lower generic declaration forms");
    if let Some(form) = forms.into_iter().find(|form| form.name.as_ref() == name)
        && let Ok(mut list) = form.forms
        && !list.is_empty()
    {
        return list.remove(0);
    }
    let entry_specialization = find_entry_specialization_by_name(
        &typed_program.ast,
        &typed_program.dense_index,
        &prepared,
        name,
    );
    crate::lowering::lower_side_table_compilation(
        crate::lowering::SideTableLoweringInput {
            syntax: &typed_program.ast,
            dense_index: &typed_program.dense_index,
            resolved: &typed_program.resolved,
            typed: &typed_program.typed,
            prepared: &prepared,
            entry_specialization,
        },
        crate::lowering::SideTableLoweringRequest {
            sources: sources.as_deref(),
            entry_scope: crate::lowering::SideTableEntryScope::PrimaryFile,
            collect_mathematics: true,
            ..Default::default()
        },
    )
    .expect("lower non-generic entry")
    .elaboration
}
