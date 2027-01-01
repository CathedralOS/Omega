// Support coordinator that admits Build declarations, opaque representations, native bindings, native exports, root grants, and behavior exclusions into one policy record.
use super::super::ProductPolicyInputs;
use super::behavior_exclusions::SideTableAuthoredBehaviorExclusion;
use super::declaration_lookup::{
    SideTableAuthoredRootGrant, SideTableOpaqueRepresentationSelection,
    collect_opaque_representations_from_side_tables, collect_product_root_grants_from_side_tables,
};
use super::declarations::SideTableAdmittedProductDeclarations;
use crate::compile_product::bindings::native_binding_declarations::{
    BoundaryServices, SideTableNativeBindingSelection, collect_native_bindings_from_side_tables,
};
use crate::compile_product::bindings::native_export_data::SideTableAdmittedNativeExportConstant;
#[cfg(test)]
use crate::declaration_selection::ExecutedNativeBinding;
use diagnostics::Diagnostic;
use diagnostics::DriverRefusalKind;
#[cfg(test)]
use symbol_resolved_trees::side_table::ResolvedSideTable;
use symbol_resolved_trees::side_table::SymbolId;
#[cfg(test)]
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Admitted native export machine keyed by Stage 02 [`SymbolId`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedNativeExportMachine {
    pub symbol: SymbolId, // Stage 02 symbol of the non-generic, non-boundary Product machine.
    pub declaration_path: Box<str>, // Authored Build operand path kept for diagnostics and reporting.
    pub target: semantic_vocabulary::source_selections::ProductTarget, // Target receiving the exported symbol.
    pub source_span: source_text::SourceSpan,                          // Build export request span.
}

/// Admitted Product policy assembled from frozen `SyntaxTrees`,
/// `ResolvedSideTable`, and `SourceMap`.
#[derive(Debug, Default, Clone)]
pub struct SideTableAdmittedProductPolicy {
    pub representations: Vec<SideTableOpaqueRepresentationSelection>, // Admitted opaque-to-carrier mappings.
    pub native_bindings: Vec<SideTableNativeBindingSelection>, // Admitted native binding selections.
    pub native_export_machines: Vec<SideTableAdmittedNativeExportMachine>, // Admitted exported Product machines.
    pub native_export_constants: Vec<SideTableAdmittedNativeExportConstant>, // Admitted exported data constants.
    pub grants: Vec<SideTableAuthoredRootGrant>, // Admitted boundary acceptance root grants.
    pub declarations: SideTableAdmittedProductDeclarations, // Admitted service audits and deferred descriptions.
    pub exclusions: Vec<SideTableAuthoredBehaviorExclusion>, // Admitted service and enum behavior exclusions.
    pub wire_protocol_report: Option<super::declarations::wire_compatibility::WireProtocolReport>, // Post-Stage 06 deterministic `04_wire_protocols.txt` report.
}

/// Admits declarations, root grants, opaque representations, native bindings,
/// and behavior exclusions over frozen `SyntaxTrees`, `ResolvedSideTable`, and
/// `SourceMap`.
pub(in super::super) fn admit_product_policy_from_side_tables(
    services: &mut BoundaryServices<'_>,
    activation: Option<SymbolId>,
    supplier_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    request: &ProductPolicyInputs<'_>,
) -> Result<SideTableAdmittedProductPolicy, Vec<Diagnostic>> {
    let (syntax, dense_index, resolved, sources) = (
        services.syntax,
        services.dense,
        services.resolved,
        services.files,
    );
    if let (Some(root_pkg), Some(owner_pkg)) = (supplier_package, request.activation_owner)
        && root_pkg != owner_pkg
        && let Some(event) = request.executed.iter().find(|event| {
            event.request.operation
                == crate::declaration_selection::BuildOperation::WireCompatibilityRequest
        })
    {
        return Err(vec![
            Diagnostic::error(
                "wire compatibility demands may only be registered by the root Build, not a non-root dependency",
            )
            .with_refusal_kind(DriverRefusalKind::BuildRequestAuthorInvalid)
            .with_source_span(event.request.source_span),
        ]);
    }
    let root_package = supplier_package.or(request.activation_owner);
    let declarations = super::declarations::admit_from_side_tables_for_root(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        root_package,
        request.declared,
        request.executed,
    )?;
    let representations = collect_opaque_representations_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        request.declared,
        request.executed,
    )?;
    let native_bindings = collect_native_bindings_from_side_tables(
        services,
        supplier_package,
        request.native_bindings,
    )?;
    let grants = collect_product_root_grants_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        request.declared,
        request.executed,
    )?;
    let exclusions = super::behavior_exclusions::admit_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        request.declared,
        request.executed,
        request.exclusions,
    )?;
    let mut native_export_machines = Vec::new();
    let mut native_export_constants = Vec::new();
    let export_candidates = (!request.native_exports.is_empty()).then(|| {
        use syntax_trees::item::Item;
        let mut index = super::declaration_lookup::RootNameIndex::new();
        for &item in syntax.root_item_handles() {
            let name = match syntax.root_item(item) {
                Item::Machine(machine)
                    if !machine.boundary && machine.type_parameters.is_empty() =>
                {
                    &machine.name
                }
                Item::Const(value) => &value.declaration.name,
                Item::Conformance(_)
                | Item::Data(_)
                | Item::Domain(_)
                | Item::Measure(_)
                | Item::Package(_)
                | Item::Use(_)
                | Item::Machine(_)
                | Item::Trait(_)
                | Item::TypeAlias(_) => continue,
            };
            let source = name.source_span().source_id;
            if sources.source_is_selected(source)
                && sources.get(source).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                })
            {
                index.insert(name.as_str(syntax), item);
            }
        }
        index
    });
    let mut export_data_index: Option<
        crate::compile_product::bindings::native_export_data::ExportDataRootIndex,
    > = None;
    for export in request.native_exports {
        let source_span = export.request.source_span;
        let refuse = |message: String| {
            vec![
                Diagnostic::error(message)
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(source_span),
            ]
        };
        let [operand] = export.request.operands.as_ref() else {
            return Err(refuse("native export needs one Product declaration".into()));
        };
        let path = &operand.path;
        let author = sources
            .get(source_span.source_id)
            .and_then(|original| sources.rejoined_source_id(original))
            .and_then(|selected| sources.get(selected))
            .ok_or_else(|| refuse(format!("native export `{path}` lost its Build author")))?;
        let (selected, member) = crate::compile_product::ProductNames { sources, resolved }
            .resolve(author.source_id, path)
            .map_err(|reason| refuse(format!("native export `{path}`: {reason}")))?;
        let mut candidates = export_candidates
            .as_ref()
            .into_iter()
            .flat_map(|index| index.iter_named(member))
            .filter_map(|item| {
                use syntax_trees::item::Item;
                let (name, public, constant) = match syntax.root_item(item) {
                    Item::Machine(machine)
                        if !machine.boundary && machine.type_parameters.is_empty() =>
                    {
                        (&machine.name, machine.is_public, false)
                    }
                    Item::Const(value) => {
                        (&value.declaration.name, value.declaration.is_public, true)
                    }
                    _ => return None,
                };
                let source = name.source_span().source_id;
                if name.as_str(syntax) != member || selected.is_some_and(|target| target != source)
                {
                    return None;
                }
                let file = sources.get(source)?;
                let same_package = file.package_identity == author.package_identity
                    && file.package_root == author.package_root;
                // Cross-package native exports require both an explicit file-alias
                // selection and a `public` declaration; unqualified names only
                // match within the Build author's own package.
                if !same_package && (selected.is_none() || !public) {
                    return None;
                }
                Some((resolved.item_symbol(dense_index, item)?, constant))
            });
        let Some((symbol, constant)) = candidates.next().filter(|_| candidates.next().is_none())
        else {
            return Err(refuse(format!(
                "native export `{path}` does not name a unique Product machine or constant"
            )));
        };
        if constant {
            let data_index = export_data_index.get_or_insert_with(|| {
                crate::compile_product::bindings::native_export_data::ExportDataRootIndex::new(
                    syntax,
                    dense_index,
                    resolved,
                )
            });
            crate::compile_product::bindings::native_export_data::validate_exported_data_const_with_index(
                syntax,
                dense_index,
                resolved,
                data_index,
                symbol,
                path,
                source_span,
            )
            .map_err(|error| vec![error])?;
            native_export_constants.push(SideTableAdmittedNativeExportConstant {
                symbol,
                declaration_path: path.clone(),
                target: export.target,
                source_span,
            });
        } else {
            native_export_machines.push(SideTableAdmittedNativeExportMachine {
                symbol,
                declaration_path: path.clone(),
                target: export.target,
                source_span,
            });
        }
    }
    Ok(SideTableAdmittedProductPolicy {
        representations,
        native_bindings,
        native_export_machines,
        native_export_constants,
        grants,
        declarations,
        exclusions,
        wire_protocol_report: None,
    })
}

#[cfg(test)]
mod tests {
    use super::{BoundaryServices, admit_product_policy_from_side_tables};
    use crate::compile_product::ProductPolicyInputs;
    use crate::declaration_selection::{
        BuildOperation, EnumExclusionRequest, ExclusionVocabulary, ExecutedEnumExclusion,
        ExecutedNativeBinding, ExecutedProductSelection, ProductDeclarationOperand,
        ProductDeclarationRequest,
    };
    use diagnostics::DriverRefusalKind;
    use semantic_vocabulary::source_selections::ProductTarget;
    use semantic_vocabulary::{CrashCause, NativeBindingLocator};
    use std::path::PathBuf;
    use std::sync::Arc;
    use symbol_resolved_trees::side_table::SymbolId;

    #[test]
    fn admit_product_policy_from_side_tables_admits_bindings_audits_grants_and_exclusions() {
        let build_source = "machine build() { }\n";
        let product_source = "\
use {omega}/language/core/memory/representation.omg as representation;
public boundary trait Clock {
    machine now() reaches none;
}
public boundary machine host_tick() reaches none;
boundary data Handle;
data RawHandle { raw: u64; }
HandleStorage satisfies |representation|::OpaqueRepresentation<Handle, RawHandle> { }
";
        let mut build_sources = crate::source_inputs::SourceMap::from_files(Vec::new());
        let mut build_file = build_sources
            .add_with_metadata(
                PathBuf::from("build.omg"),
                build_source.to_owned(),
                PathBuf::from("."),
                None,
                source_admission::SourceOrigin::User,
            )
            .clone();
        build_file.dependency_scope = source_provenance::DependencyScope::Build;
        let build_source_id = build_file.source_id;
        let mut sources = crate::source_inputs::SourceMap::from_files(vec![build_file]);
        let product_source_id = sources
            .add_with_metadata(
                PathBuf::from("src/lib.omg"),
                product_source.to_owned(),
                PathBuf::from("src"),
                None,
                source_admission::SourceOrigin::User,
            )
            .source_id;

        let mut syntax = syntax_trees::SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        use language_core::bundled_files::BundledFile;
        crate::append_bundled_core_files(
            &mut syntax,
            &mut sources,
            &[BundledFile::CoreFoundation, BundledFile::CoreRepresentation],
        )
        .expect("parse the bundled representation trait");
        let conversion = std::fs::read_to_string(
            PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .join("../../../../source/library/core/types/conversion.omg"),
        )
        .expect("read representation dependency");
        let conversion_id = sources
            .add_with_metadata(
                PathBuf::from("core/types/conversion.omg"),
                conversion.clone(),
                PathBuf::from("core"),
                None,
                source_admission::SourceOrigin::Toolchain,
            )
            .source_id;
        for (source_id, text) in [
            (conversion_id, conversion.as_str()),
            (build_source_id, build_source),
            (product_source_id, product_source),
        ] {
            let lexed =
                source_lexer::lex_unit_reusing(text, &mut scratch).expect("lex policy source");
            source_parser::parse_with_shared_source(
                &mut syntax,
                source_id,
                source_admission::SlabStr::from(text),
                &lexed,
            )
            .expect("parse policy source");
        }
        let mut request = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        request.sources = Some(Arc::new(sources.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(request);
        assert!(
            resolved.is_ok(),
            "unexpected Stage 02 refusals: {:?}",
            resolved.resolution_diagnostics()
        );

        let build_span =
            source_text::SourceSpan::new(build_source_id, source_text::Span::new(8, 13));
        let audit_req = Arc::new(ProductDeclarationRequest {
            source_span: build_span,
            operation: BuildOperation::ServiceAudit,
            operands: vec![ProductDeclarationOperand {
                path: Box::from("Clock"),
                source_span: build_span,
                application: None,
            }]
            .into(),
        });
        let grant_req = Arc::new(ProductDeclarationRequest {
            source_span: build_span,
            operation: BuildOperation::BoundaryAcceptance,
            operands: vec![ProductDeclarationOperand {
                path: Box::from("host_tick"),
                source_span: build_span,
                application: None,
            }]
            .into(),
        });
        let opaque_req = Arc::new(ProductDeclarationRequest {
            source_span: build_span,
            operation: BuildOperation::RepresentationSelection,
            operands: vec![
                ProductDeclarationOperand {
                    path: Box::from("Handle"),
                    source_span: build_span,
                    application: None,
                },
                ProductDeclarationOperand {
                    path: Box::from("HandleStorage"),
                    source_span: build_span,
                    application: None,
                },
            ]
            .into(),
        });
        let native_req = Arc::new(ProductDeclarationRequest {
            source_span: build_span,
            operation: BuildOperation::NativeBinding,
            operands: vec![ProductDeclarationOperand {
                path: Box::from("Clock::now"),
                source_span: build_span,
                application: None,
            }]
            .into(),
        });

        let declared = vec![
            Arc::clone(&audit_req),
            Arc::clone(&grant_req),
            Arc::clone(&opaque_req),
        ];
        let executed = vec![
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: None,
                request: audit_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: None,
                request: grant_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
            ExecutedProductSelection {
                test_group: None,
                static_environment: None,
                target: None,
                request: opaque_req,
                selecting_machine: Some(build_span),
                composition: None,
            },
        ];
        let native_bindings = vec![ExecutedNativeBinding {
            request: native_req,
            target: ProductTarget::LinuxX86_64,
            locator: NativeBindingLocator::Syscall { number: 1 },
            selecting_machine: build_span,
        }];
        let exclusions = vec![ExecutedEnumExclusion {
            request: EnumExclusionRequest {
                source_span: build_span,
                vocabulary: ExclusionVocabulary::CrashCause,
            },
            code: 0,
            selecting_machine: build_span,
        }];

        let inputs = ProductPolicyInputs {
            declared: &declared,
            executed: &executed,
            native_bindings: &native_bindings,
            exclusions: &exclusions,
            ..ProductPolicyInputs::default()
        };
        let activation = SymbolId::new(1).expect("non-zero symbol id");
        let admitted = admit_product_policy_from_side_tables(
            &mut BoundaryServices::new(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &sources,
            ),
            Some(activation),
            None,
            &inputs,
        )
        .expect("product policy should admit cleanly from side-tables");

        assert_eq!(admitted.declarations.service_audits.len(), 1);
        assert_eq!(admitted.grants.len(), 1);
        assert_eq!(admitted.representations.len(), 1);
        assert_eq!(admitted.native_bindings.len(), 1);
        assert_eq!(
            admitted.native_bindings[0].resolved.identity(),
            "lib.omg::Clock::now"
        );
        assert_eq!(admitted.exclusions.len(), 1);
        assert_eq!(
            admitted.exclusions[0].kind,
            crate::compile_product::SideTableBehaviorExclusionKind::CrashCause(CrashCause::Trap)
        );

        let missing_activation = admit_product_policy_from_side_tables(
            &mut BoundaryServices::new(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &sources,
            ),
            None,
            None,
            &inputs,
        )
        .unwrap_err();
        assert_eq!(
            missing_activation[0].refusal_kind,
            Some(DriverRefusalKind::BuildRequestActivationMissing.into())
        );
    }
}

/// Validates native binding formation operands and delegates to
/// `capture_package_intents_from_side_tables`.
#[cfg(test)]
pub(crate) fn capture_package_native_bindings_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    package: semantic_vocabulary::PackageKeyIdentity,
    formations: &[crate::declaration_selection::NativeBindingFormation],
    executed: &[ExecutedNativeBinding],
) -> Result<
    (
        Vec<crate::compile_product::bindings::native_binding_declarations::SideTableCapturedNativeDeclaration>,
        Vec<SideTableNativeBindingSelection>,
    ),
    Vec<Diagnostic>,
>{
    if formations.is_empty() && executed.is_empty() {
        return Ok((Vec::new(), Vec::new()));
    }
    for formation in formations {
        if formation.request.operands.len() != 1 {
            return Err(vec![
                Diagnostic::error("native formation lost its exact requirement operand")
                    .with_refusal_kind(DriverRefusalKind::NativeBindingInvalid)
                    .with_source_span(formation.request.source_span),
            ]);
        }
    }
    crate::compile_product::bindings::native_binding_declarations::capture_package_intents_from_side_tables(
        syntax,
        dense_index,
        resolved,
        sources,
        package,
        formations,
        executed,
    )
}

#[cfg(test)]
mod side_table_product_policy_tests {
    use super::*;
    use crate::declaration_selection::{
        BuildOperation, NativeBindingFormation, ProductDeclarationRequest,
    };
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;
    use std::sync::Arc;

    #[test]
    fn side_table_capture_package_native_bindings_validates_and_fails_closed() {
        let mut files = crate::source_inputs::SourceMap::default();
        let package = PackageKeyIdentity::from_digest([0x55; 32]).unwrap();
        let source = "public boundary trait Clock { machine now() -> u64 reaches Clock; }
public machine main() -> u64 { 0u64 }";
        let sid = files
            .add_checked_instance(
                Path::new("pkg/main.omg").to_path_buf(),
                source,
                "pkg".into(),
                Some(package),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let parsed =
            crate::ParsedStageSources::parse(Arc::new(files.clone()), vec![sid], vec![]).unwrap();
        let syntax = parsed.syntax.into_trees();
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        // Positive: empty formations + executed bindings succeeds cleanly.
        let (declarations, intents) = capture_package_native_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            package,
            &[],
            &[],
        )
        .expect("empty native bindings capture succeeds");
        assert!(declarations.is_empty() && intents.is_empty());

        // Negative twin (fail closed): formation missing its exact requirement operand is refused.
        let occ = SourceSpan::new(sid, Span::new(0, 6));
        let malformed_formation = NativeBindingFormation {
            author: occ,
            request: Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::NativeBinding,
                operands: Vec::new().into(),
                source_span: occ,
            }),
            author_package: Some(package),
            root_scope: true,
            declaration_path: Box::from("Clock::now"),
            callable_identity: Box::from("Clock::now"),
            source_occurrence_digest: [0u8; 32],
            resolution_stratum: source_admission::SourceResolutionStratum::Base,
        };
        let error = capture_package_native_bindings_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            package,
            &[malformed_formation],
            &[],
        )
        .expect_err("formation with missing operand must be refused");
        assert!(error[0].message.contains("exact requirement operand"));
    }
}
