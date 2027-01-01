// Support admission pass for Build `ServiceAudit`, `ServiceDescription`,
// `MathematicsExport`, and `WireCompatibilityRequest` declarations over frozen
// `SyntaxTrees`.

#[path = "wire_compatibility.rs"]
pub(crate) mod wire_compatibility;

pub use wire_compatibility::SideTableAdmittedWireCompatibilityDemand;

use crate::declaration_selection::BuildOperation;
use crate::declaration_selection::ExecutedProductSelection;
use crate::declaration_selection::ProductDeclarationRequest;
use diagnostics::{Diagnostic, DriverRefusalKind};
use std::sync::Arc;
use symbol_resolved_trees::side_table::{ResolvedSideTable, SymbolId};
use syntax_trees::item::{Item, MathematicalDefinition, MathematicalDefinitionHandle};
use syntax_trees::{DenseSyntaxIndex, SyntaxTrees};

/// Checked Product mathematical definition selected by an executed
/// `Build::export_mathematics` call.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedMathematicalExport {
    pub symbol_id: SymbolId,
    pub package_identity: Option<semantic_vocabulary::PackageKeyIdentity>,
    pub module_path: Box<str>,
    pub canonical_name: Box<str>,
    pub source_content_digest: [u8; 32],
}

/// Product service, mathematical export, and wire-compatibility declarations
/// keyed by Stage 02 [`SymbolId`]s.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct SideTableAdmittedProductDeclarations {
    pub service_audits: Vec<SymbolId>, // Deduplicated Stage 02 symbols of executed `ServiceAudit` boundary traits.
    pub service_descriptions: Vec<(Box<str>, SymbolId)>, // Authored path -> unique Stage 02 symbol for deferred `ServiceDescription`s.
    pub mathematical_exports: Box<[SideTableAdmittedMathematicalExport]>, // Deduplicated executed `Build::export_mathematics` roots.
    pub wire_compatibility: Box<[SideTableAdmittedWireCompatibilityDemand]>, // Deduplicated executed `Build::require_wire_compatibility` demands.
}

/// A source number and a lowered service number are both local to one assembly.
/// Identify the boundary by the admitted source revision and declaration span.
pub(in super::super) fn boundary_key(
    file: &source_admission::SourceFile,
    span: source_text::SourceSpan,
) -> Result<[u8; 32], String> {
    let mut entry = source_admission::source_identity::canonical_source_entry(file)?;
    entry.extend_from_slice(&(span.span.start as u64).to_le_bytes());
    entry.extend_from_slice(&(span.span.end as u64).to_le_bytes());
    Ok(source_provenance::source_content_digest(&entry))
}

pub(in super::super) fn find_unique_boundary_trait_in_syntax<'syntax>(
    syntax: &'syntax SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    occurrence: source_text::SourceSpan,
    path: &str,
) -> Option<(SymbolId, &'syntax syntax_trees::item::TraitDefinition)> {
    let scope =
        super::declaration_lookup::SideTableProductScope::new(sources, resolved, occurrence, path);
    let mut matches = syntax
        .root_item_handles()
        .iter()
        .copied()
        .filter_map(|handle| {
            let Item::Trait(definition) = syntax.root_item(handle) else {
                return None;
            };
            if !definition.is_boundary {
                return None;
            }
            let name = definition.name.as_str(syntax);
            let span = definition.name.source_span();
            let file = sources.get(span.source_id)?;
            if !sources.source_is_selected(span.source_id)
                || file.dependency_scope != source_provenance::DependencyScope::Product
                || !scope.contains(sources, name, span, definition.is_public)
            {
                return None;
            }
            let symbol = resolved.item_symbol(dense_index, handle)?;
            Some((symbol, definition))
        });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

fn find_unique_indexed_boundary_trait<'syntax>(
    syntax: &'syntax SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    index: &super::declaration_lookup::RootNameIndex,
    occurrence: source_text::SourceSpan,
    path: &str,
) -> Option<(SymbolId, &'syntax syntax_trees::item::TraitDefinition)> {
    let scope =
        super::declaration_lookup::SideTableProductScope::new(sources, resolved, occurrence, path);
    let mut matches = index.iter_named(scope.leaf_name()).filter_map(|handle| {
        let Item::Trait(definition) = syntax.root_item(handle) else {
            return None;
        };
        let name = definition.name.as_str(syntax);
        let span = definition.name.source_span();
        if !scope.contains(sources, name, span, definition.is_public) {
            return None;
        }
        let symbol = resolved.item_symbol(dense_index, handle)?;
        Some((symbol, definition))
    });
    match (matches.next(), matches.next()) {
        (Some(found), None) => Some(found),
        _ => None,
    }
}

#[inline]
fn fnv1a_math_name_hash(name: &str) -> u64 {
    let mut hash = 0xcbf29ce484222325u64;
    for &byte in name.as_bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

/// Flat hash-bucketed index over Product-scope mathematical definitions keyed by leaf name.
struct MathematicalDefinitionIndex {
    heads: arena::FlatFnvMap<u64, u32>,
    nodes: Vec<(SymbolId, MathematicalDefinitionHandle, u32)>,
}

impl MathematicalDefinitionIndex {
    fn build(
        syntax: &SyntaxTrees,
        resolved: &ResolvedSideTable,
        sources: &crate::source_inputs::SourceMap,
    ) -> Self {
        let mut index = Self {
            heads: arena::FlatFnvMap::new(),
            nodes: Vec::new(),
        };
        for &(symbol, handle) in &resolved.mathematical_definitions {
            let definition = syntax.root_mathematical_definition(handle);
            let span = definition.name.source_span();
            if sources.source_is_selected(span.source_id)
                && sources.get(span.source_id).is_some_and(|file| {
                    file.dependency_scope == source_provenance::DependencyScope::Product
                })
            {
                let key = fnv1a_math_name_hash(definition.name.as_str(syntax));
                let prev = index.heads.get(key).copied().unwrap_or(u32::MAX);
                let slot = index.nodes.len() as u32;
                index.nodes.push((symbol, handle, prev));
                index.heads.insert(key, slot);
            }
        }
        index
    }

    fn iter_named<'index>(
        &'index self,
        name: &str,
    ) -> impl Iterator<Item = (SymbolId, MathematicalDefinitionHandle)> + 'index {
        let mut cursor = self
            .heads
            .get(fnv1a_math_name_hash(name))
            .copied()
            .unwrap_or(u32::MAX);
        std::iter::from_fn(move || {
            if cursor == u32::MAX {
                return None;
            }
            let (symbol, handle, next) = self.nodes[cursor as usize];
            cursor = next;
            Some((symbol, handle))
        })
    }
}

fn is_transparent_mathematical_definition(definition: &MathematicalDefinition) -> bool {
    match definition.body {
        syntax_trees::item::MathematicalDefinitionBody::Definition(expression) => {
            expression.is_valid()
        }
        syntax_trees::item::MathematicalDefinitionBody::DependentArrow { body, .. } => {
            body.is_valid()
        }
        syntax_trees::item::MathematicalDefinitionBody::Assumption => false,
    }
}

fn admit_executed_mathematical_export(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    index: &MathematicalDefinitionIndex,
    event: &ExecutedProductSelection,
) -> Result<SideTableAdmittedMathematicalExport, Vec<Diagnostic>> {
    if activation.is_none() {
        return Err(refuse(
            &event.request,
            DriverRefusalKind::BuildRequestActivationMissing,
            "mathematical export has no authoritative Build activation",
        ));
    }
    if event.target.is_some() || event.composition.is_some() || event.test_group.is_some() {
        return Err(refuse(
            &event.request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "mathematical export accepts no target, composition mode, or test group configuration",
        ));
    }
    let has_build_origin = sources
        .get(event.request.source_span.source_id)
        .and_then(|original| sources.rejoined_source_id(original))
        .and_then(|rejoined| sources.get(rejoined))
        .is_some_and(|file| file.dependency_scope == source_provenance::DependencyScope::Build);
    if !has_build_origin {
        return Err(refuse(
            &event.request,
            DriverRefusalKind::BuildRequestAuthorInvalid,
            "mathematical export must originate from a Build-scope source",
        ));
    }
    if let Some(selecting_span) = event.selecting_machine {
        let author = super::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
            syntax,
            dense_index,
            resolved,
            sources,
            selecting_span,
        )
        .or_else(|| {
            super::declaration_lookup::authored_requests::resolve_build_author_in_syntax(
                syntax,
                dense_index,
                resolved,
                sources,
                event.request.source_span,
            )
        });
        if author.is_none() {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestAuthorInvalid,
                "executed mathematical export has no authoritative Build-scope author",
            ));
        }
    }
    event.request.validate_shape().map_err(|reason| {
        refuse(
            &event.request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            reason,
        )
    })?;
    let [operand] = event.request.operands.as_ref() else {
        return Err(refuse(
            &event.request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            "mathematical export requires one exact mathematical `let` declaration operand",
        ));
    };
    let scope = super::declaration_lookup::SideTableProductScope::new(
        sources,
        resolved,
        operand.source_span,
        &operand.path,
    );
    let mut matches = index
        .iter_named(scope.leaf_name())
        .filter_map(|(symbol_id, handle)| {
            let definition = syntax.root_mathematical_definition(handle);
            let name = definition.name.as_str(syntax);
            let span = definition.name.source_span();
            if !scope.contains(sources, name, span, definition.is_public) {
                return None;
            }
            let file = sources.get(span.source_id)?;
            Some((symbol_id, definition, file))
        });
    let (symbol_id, definition, file) = match (matches.next(), matches.next()) {
        (Some(found), None) => found,
        (Some(_), Some(_)) => {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "mathematical export operand `{}` is ambiguous across visible declarations",
                    operand.path
                ),
            ));
        }
        (None, _) => {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "mathematical export operand `{}` must name one visible public, transparent mathematical `let` declaration",
                    operand.path
                ),
            ));
        }
    };
    if !definition.is_public {
        return Err(refuse(
            &event.request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "mathematical export operand `{}` must name a `public` mathematical `let` declaration",
                operand.path
            ),
        ));
    }
    if !is_transparent_mathematical_definition(definition) {
        return Err(refuse(
            &event.request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "mathematical export operand `{}` must name a transparent mathematical `let` definition, not a bodyless `boundary let` assumption",
                operand.path
            ),
        ));
    }
    let module_path = file.logical_filename().map_err(|reason| {
        refuse(
            &event.request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "mathematical export operand `{}` lost its canonical module path: {reason}",
                operand.path
            ),
        )
    })?;
    let source_content_digest = sources.content_digest(file.source_id).ok_or_else(|| {
        refuse(
            &event.request,
            DriverRefusalKind::BuildRequestOperandInvalid,
            format!(
                "mathematical export operand `{}` lost its source content digest",
                operand.path
            ),
        )
    })?;
    Ok(SideTableAdmittedMathematicalExport {
        symbol_id,
        package_identity: file.package_identity,
        module_path: module_path.into_boxed_str(),
        canonical_name: Box::from(definition.name.as_str(syntax)),
        source_content_digest,
    })
}

/// Admits `ServiceAudit`, `ServiceDescription`, `MathematicsExport`, and
/// executed-only `WireCompatibilityRequest` declarations over frozen
/// `SyntaxTrees`, `ResolvedSideTable`, and `SourceMap`.
pub fn admit_from_side_tables(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<SideTableAdmittedProductDeclarations, Vec<Diagnostic>> {
    admit_from_side_tables_for_root(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        None,
        declared,
        executed,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn admit_from_side_tables_for_root(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    sources: &crate::source_inputs::SourceMap,
    activation: Option<SymbolId>,
    root_package: Option<semantic_vocabulary::PackageKeyIdentity>,
    declared: &[Arc<ProductDeclarationRequest>],
    executed: &[ExecutedProductSelection],
) -> Result<SideTableAdmittedProductDeclarations, Vec<Diagnostic>> {
    let mut boundary_trait_index: Option<super::declaration_lookup::RootNameIndex> = None;
    let build_index = || {
        let mut index = super::declaration_lookup::RootNameIndex::new();
        for &handle in syntax.root_item_handles() {
            if let Item::Trait(definition) = syntax.root_item(handle)
                && definition.is_boundary
            {
                let span = definition.name.source_span();
                if sources.source_is_selected(span.source_id)
                    && sources.get(span.source_id).is_some_and(|file| {
                        file.dependency_scope == source_provenance::DependencyScope::Product
                    })
                {
                    index.insert(definition.name.as_str(syntax), handle);
                }
            }
        }
        index
    };
    let mut service_audits = Vec::new();
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::ServiceAudit)
    {
        if activation.is_none() {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestActivationMissing,
                "service audit has no authoritative Build activation",
            ));
        }
        event.request.validate_shape().map_err(|reason| {
            refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [operand] = event.request.operands.as_ref() else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "service audit requires one exact boundary trait operand",
            ));
        };
        let index = boundary_trait_index.get_or_insert_with(build_index);
        let Some((symbol, _)) = find_unique_indexed_boundary_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            operand.source_span,
            &operand.path,
        ) else {
            return Err(refuse(
                &event.request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "service audit operand `{}` must name one visible boundary trait declaration",
                    operand.path
                ),
            ));
        };
        if !service_audits.contains(&symbol) {
            service_audits.push(symbol);
        }
    }
    let mut service_descriptions: Vec<(Box<str>, SymbolId)> = Vec::new();
    for request in declared
        .iter()
        .filter(|request| request.operation == BuildOperation::ServiceDescription)
    {
        request.validate_shape().map_err(|reason| {
            refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                reason,
            )
        })?;
        let [operand] = request.operands.as_ref() else {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                "service description requires one exact boundary trait operand",
            ));
        };
        let index = boundary_trait_index.get_or_insert_with(build_index);
        let Some((symbol, _)) = find_unique_indexed_boundary_trait(
            syntax,
            dense_index,
            resolved,
            sources,
            index,
            operand.source_span,
            &operand.path,
        ) else {
            return Err(refuse(
                request,
                DriverRefusalKind::BuildRequestOperandInvalid,
                format!(
                    "service description operand `{}` must name one visible boundary trait declaration",
                    operand.path
                ),
            ));
        };
        if let Some((_, previous)) = service_descriptions
            .iter()
            .find(|(path, _)| path.as_ref() == operand.path.as_ref())
        {
            if *previous != symbol {
                return Err(refuse(
                    request,
                    DriverRefusalKind::BuildRequestOperandInvalid,
                    "one deferred service path denotes distinct declarations",
                ));
            }
        } else {
            service_descriptions.push((operand.path.clone(), symbol));
        }
    }
    // Resolve ONLY executed `BuildOperation::MathematicsExport` selections;
    // uncalled Build helpers and unexecuted branches register zero exports.
    let mut mathematical_exports: Vec<SideTableAdmittedMathematicalExport> = Vec::new();
    let mut math_index: Option<MathematicalDefinitionIndex> = None;
    for event in executed
        .iter()
        .filter(|event| event.request.operation == BuildOperation::MathematicsExport)
    {
        let index = math_index
            .get_or_insert_with(|| MathematicalDefinitionIndex::build(syntax, resolved, sources));
        let admitted = admit_executed_mathematical_export(
            syntax,
            dense_index,
            resolved,
            sources,
            activation,
            index,
            event,
        )?;
        if !mathematical_exports
            .iter()
            .any(|existing| existing.symbol_id == admitted.symbol_id)
        {
            mathematical_exports.push(admitted);
        }
    }
    // Resolve ONLY executed `BuildOperation::WireCompatibilityRequest`
    // selections; unexecuted declared calls demand nothing.
    let wire_compatibility = wire_compatibility::resolve_executed_wire_compatibility_demands(
        syntax,
        dense_index,
        resolved,
        sources,
        activation,
        root_package,
        executed,
    )?;
    Ok(SideTableAdmittedProductDeclarations {
        service_audits,
        service_descriptions,
        mathematical_exports: mathematical_exports.into_boxed_slice(),
        wire_compatibility,
    })
}

fn refuse(
    request: &ProductDeclarationRequest,
    kind: DriverRefusalKind,
    reason: impl Into<String>,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(reason)
            .with_refusal_kind(kind)
            .with_source_span(request.source_span),
    ]
}

#[cfg(test)]
mod side_table_declarations_tests {
    use super::*;
    use crate::declaration_selection::{ProductDeclarationOperand, ProductDeclarationRequest};
    use semantic_vocabulary::PackageKeyIdentity;
    use source_text::{SourceSpan, Span};
    use std::path::Path;

    #[test]
    fn admit_from_side_tables_audits_visible_boundary_and_refuses_private_cross_package_or_wire() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_a = PackageKeyIdentity::from_digest([0x61; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([0x62; 32]).unwrap();
        let build_id = files
            .add_checked_instance(
                Path::new("pkg_a/build.omg").to_path_buf(),
                "public machine build_entry() -> u32 { 0u32 }",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let prod_a = files
            .add_checked_instance(
                Path::new("pkg_a/main.omg").to_path_buf(),
                "boundary trait LocalClock { machine now() -> u64 reaches LocalClock; }",
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let prod_b = files
            .add_checked_instance(
                Path::new("pkg_b/lib.omg").to_path_buf(),
                "public boundary trait PublicClock { machine now() -> u64 reaches PublicClock; }
boundary trait HiddenClock { machine now() -> u64 reaches HiddenClock; }",
                "pkg_b".into(),
                Some(pkg_b),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;

        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files.clone()),
            vec![build_id, prod_a, prod_b],
            vec![],
        )
        .unwrap();
        let syntax = parsed.syntax.into_trees();
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(resolved.is_ok());

        let occ = SourceSpan::new(build_id, Span::new(0, 6));
        let activation = SymbolId::new(1).unwrap();
        let make_audit = |path: &str| {
            let request = Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::ServiceAudit,
                operands: vec![ProductDeclarationOperand {
                    path: Box::from(path),
                    source_span: occ,
                    application: None,
                }]
                .into(),
                source_span: occ,
            });
            ExecutedProductSelection {
                request,
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine: None,
                composition: None,
            }
        };

        // Positive: same-package private boundary trait + cross-package public boundary trait pass.
        let admitted = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_audit("LocalClock"), make_audit("PublicClock")],
        )
        .expect("visible service audits succeed");
        assert_eq!(admitted.service_audits.len(), 2);

        // Negative twin 1: private cross-package boundary trait refused fail-closed.
        let hidden_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_audit("HiddenClock")],
        )
        .expect_err("private cross-package boundary trait must be refused");
        assert!(hidden_err[0].message.contains("visible boundary trait"));

        // Negative twin 2: missing Build activation refused fail-closed.
        let no_act_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            None,
            &[],
            &[make_audit("LocalClock")],
        )
        .expect_err("missing activation must be refused");
        assert!(
            no_act_err[0]
                .message
                .contains("authoritative Build activation")
        );
    }

    #[test]
    fn admit_from_side_tables_resolves_executed_mathematics_exports_and_enforces_negative_twins() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_a = PackageKeyIdentity::from_digest([0x71; 32]).unwrap();
        let pkg_b = PackageKeyIdentity::from_digest([0x72; 32]).unwrap();
        let build_source = "\
use cantor.omg as cantor;
use other.omg as other;
public machine build_entry() -> u32 { helper() }
machine helper() -> u32 { 0u32 }
machine uncalled_helper() -> u32 { 0u32 }
";
        let cantor_source = "\
use {omega}/language/core/proof/foundation.omg as foundation;
public let identity_poly<u: |foundation|::Level, A: |foundation|::Type<u>>(x: A): A = x;
public let arrow_poly<u: |foundation|::Level, A: |foundation|::Type<u>>(): (x: A) -> A = (x: A) -> x;
let private_lemma(): bool8 = true;
public boundary let axiom_assumption(): bool8;
public let shared_name(): bool8 = true;
public machine ordinary_machine() -> u32 { 0u32 }
public data OrdinaryData { field: u32; }
public trait OrdinaryTrait { machine ping() reaches none; }
public const ORDINARY_CONST: u32 = 7u32;
";
        let other_source = "\
public let shared_name() : bool8 = false;
let foreign_private() : bool8 = true;
public let foreign_public() : bool8 = true;
";
        let build_id = files
            .add_checked_instance(
                Path::new("pkg_a/build.omg").to_path_buf(),
                build_source,
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let cantor_id = files
            .add_checked_instance(
                Path::new("pkg_a/cantor.omg").to_path_buf(),
                cantor_source,
                "pkg_a".into(),
                Some(pkg_a),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let other_id = files
            .add_checked_instance(
                Path::new("pkg_b/other.omg").to_path_buf(),
                other_source,
                "pkg_b".into(),
                Some(pkg_b),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;

        let mut syntax = SyntaxTrees::default();
        let mut scratch = tokens::TokenScratch::default();
        crate::append_bundled_core_files(
            &mut syntax,
            &mut files,
            &[language_core::bundled_files::BundledFile::CoreFoundation],
        )
        .expect("append bundled proof foundation");
        for (source_id, text) in [
            (build_id, build_source),
            (cantor_id, cantor_source),
            (other_id, other_source),
        ] {
            let lexed =
                source_lexer::lex_unit_reusing(text, &mut scratch).expect("lex math export source");
            source_parser::parse_with_shared_source(
                &mut syntax,
                source_id,
                source_admission::SlabStr::from(text),
                &lexed,
            )
            .expect("parse math export source");
        }
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        req.top_level_bindings = vec![
            crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                build_id, cantor_id, "cantor",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                build_id, other_id, "other",
            ),
        ];
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(
            resolved.is_ok(),
            "Stage 02 resolution failed: {:?}",
            resolved.resolution_diagnostics()
        );

        let helper_start = build_source.find("machine helper()").unwrap() + "machine ".len();
        let helper_span = SourceSpan::new(build_id, Span::new(helper_start, helper_start + 6));
        let build_occ = SourceSpan::new(build_id, Span::new(0, 6));
        let activation = SymbolId::new(1).unwrap();

        let make_request = |path: &str,
                            span: SourceSpan,
                            application: Option<
            Arc<crate::declaration_selection::product_operands::ProductStaticOperandGraph>,
        >| {
            Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::MathematicsExport,
                operands: vec![ProductDeclarationOperand {
                    path: Box::from(path),
                    source_span: span,
                    application,
                }]
                .into(),
                source_span: span,
            })
        };
        let make_executed = |request: Arc<ProductDeclarationRequest>,
                             selecting_machine: Option<SourceSpan>| {
            ExecutedProductSelection {
                request,
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine,
                composition: None,
            }
        };

        // Positive twin 1 & 2: executed `Build::export_mathematics` (including polymorphic `let`,
        // dependent-arrow `let`, cross-package public `let`, and Build helper author) resolves
        // exact declaration identity + source content digest and deduplicates repeated selections.
        let poly_req = make_request("|cantor|::identity_poly", build_occ, None);
        let arrow_req = make_request("|cantor|::arrow_poly", build_occ, None);
        let foreign_req = make_request("|other|::foreign_public", build_occ, None);
        let unexecuted_req = make_request("|cantor|::shared_name", build_occ, None);
        let admitted = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[
                Arc::clone(&poly_req),
                Arc::clone(&arrow_req),
                Arc::clone(&foreign_req),
                Arc::clone(&unexecuted_req),
            ],
            &[
                make_executed(Arc::clone(&poly_req), Some(helper_span)),
                make_executed(Arc::clone(&poly_req), Some(helper_span)),
                make_executed(Arc::clone(&arrow_req), Some(helper_span)),
                make_executed(Arc::clone(&foreign_req), Some(helper_span)),
            ],
        )
        .expect("executed mathematical exports must succeed");
        assert_eq!(admitted.mathematical_exports.len(), 3);
        let poly_export = &admitted.mathematical_exports[0];
        assert_eq!(poly_export.package_identity, Some(pkg_a));
        assert_eq!(poly_export.module_path.as_ref(), "cantor.omg");
        assert_eq!(poly_export.canonical_name.as_ref(), "identity_poly");
        assert_eq!(
            poly_export.source_content_digest,
            files.content_digest(cantor_id).unwrap()
        );
        assert_eq!(
            admitted.mathematical_exports[1].canonical_name.as_ref(),
            "arrow_poly"
        );
        assert_eq!(
            admitted.mathematical_exports[2].package_identity,
            Some(pkg_b)
        );
        assert_eq!(
            admitted.mathematical_exports[2].module_path.as_ref(),
            "other.omg"
        );
        assert_eq!(
            admitted.mathematical_exports[2].canonical_name.as_ref(),
            "foreign_public"
        );
        assert_eq!(
            admitted.mathematical_exports[2].source_content_digest,
            files.content_digest(other_id).unwrap()
        );

        // Negative twin: unexecuted `Build::export_mathematics` (e.g. `if false` or uncalled
        // Build helper) appears only in `declared` and produces zero exports.
        let unexecuted_only = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[Arc::clone(&poly_req)],
            &[],
        )
        .expect("unexecuted mathematical export produces zero exports");
        assert!(unexecuted_only.mathematical_exports.is_empty());

        // Negative twins: private `let` (same-package & cross-package), `boundary let` assumption,
        // applied generic `def::<u0>`, ordinary machine/data/trait/const, missing/renamed symbol,
        // ambiguous unqualified import, spoofed non-Build source/author, missing activation.
        let private_same = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_executed(
                make_request("|cantor|::private_lemma", build_occ, None),
                Some(helper_span),
            )],
        )
        .expect_err("same-package private `let` must be refused");
        assert!(private_same[0].message.contains("`public`"));

        let private_foreign = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_executed(
                make_request("|other|::foreign_private", build_occ, None),
                Some(helper_span),
            )],
        )
        .expect_err("cross-package private `let` must be refused");
        assert!(private_foreign[0].message.contains("visible public"));

        let assumption_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_executed(
                make_request("|cantor|::axiom_assumption", build_occ, None),
                Some(helper_span),
            )],
        )
        .expect_err("bodyless `boundary let` assumption must be refused");
        assert!(assumption_err[0].message.contains("boundary let"));

        let applied_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_executed(
                make_request(
                    "|cantor|::identity_poly",
                    build_occ,
                    Some(Arc::new(
                        crate::declaration_selection::product_operands::ProductStaticOperandGraph::default(),
                    )),
                ),
                Some(helper_span),
            )],
        )
        .expect_err("applied generic operand must be refused");
        assert!(
            applied_err[0]
                .message
                .contains("without generic or ordinary application")
        );

        for non_math in [
            "|cantor|::ordinary_machine",
            "|cantor|::OrdinaryData",
            "|cantor|::OrdinaryTrait",
            "|cantor|::ORDINARY_CONST",
            "|cantor|::renamed_or_missing",
        ] {
            let err = admit_from_side_tables(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &files,
                Some(activation),
                &[],
                &[make_executed(
                    make_request(non_math, build_occ, None),
                    Some(helper_span),
                )],
            )
            .expect_err("non-mathematical or missing symbol must be refused");
            assert!(
                err[0].message.contains("mathematical `let`"),
                "unexpected message for `{non_math}`: {}",
                err[0].message
            );
        }

        let ambiguous_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_executed(
                make_request("shared_name", build_occ, None),
                Some(helper_span),
            )],
        )
        .expect_err("ambiguous unqualified mathematical export must be refused");
        assert!(ambiguous_err[0].message.contains("ambiguous"));

        let spoofed_product_span = SourceSpan::new(cantor_id, Span::new(0, 6));
        let spoofed_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            &[],
            &[make_executed(
                make_request("|cantor|::identity_poly", spoofed_product_span, None),
                Some(spoofed_product_span),
            )],
        )
        .expect_err("non-Build spoofed mathematical export must be refused");
        assert!(spoofed_err[0].message.contains("Build-scope"));

        let no_activation_err = admit_from_side_tables(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            None,
            &[],
            &[make_executed(Arc::clone(&poly_req), Some(helper_span))],
        )
        .expect_err("missing activation must be refused");
        assert!(
            no_activation_err[0]
                .message
                .contains("authoritative Build activation")
        );
    }

    #[test]
    fn admit_from_side_tables_resolves_executed_wire_compatibility_and_enforces_twins() {
        let mut files = crate::source_inputs::SourceMap::default();
        let pkg_root = PackageKeyIdentity::from_digest([0x81; 32]).unwrap();
        let pkg_dep = PackageKeyIdentity::from_digest([0x82; 32]).unwrap();
        let root_build_source = "\
use schemas.omg as schemas;
use dep_schemas.omg as dep_schemas;
public machine build_entry() -> u32 { helper() }
machine helper() -> u32 { 0u32 }
";
        let dep_build_source = "\
public machine dep_build_entry() -> u32 { 0u32 }
";
        let schemas_source = "\
public data ChannelEdge { id: u32; }
public data EventLineage { id: u32; }
public data LocalSchema { v: u32; }
public data PeerSchema { v: u32; }
public data AmbiguousSchema { v: u32; }
public trait NotAData { machine ping() reaches none; }
";
        let dep_schemas_source = "\
public data AmbiguousSchema { v: u64; }
data DepPrivateSchema { v: u64; }
public data DepPublicPeer { v: u64; }
";
        let root_build_id = files
            .add_checked_instance(
                Path::new("pkg_root/build.omg").to_path_buf(),
                root_build_source,
                "pkg_root".into(),
                Some(pkg_root),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let dep_build_id = files
            .add_checked_instance(
                Path::new("pkg_dep/build.omg").to_path_buf(),
                dep_build_source,
                "pkg_dep".into(),
                Some(pkg_dep),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Build,
            )
            .source_id;
        let schemas_id = files
            .add_checked_instance(
                Path::new("pkg_root/schemas.omg").to_path_buf(),
                schemas_source,
                "pkg_root".into(),
                Some(pkg_root),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let dep_schemas_id = files
            .add_checked_instance(
                Path::new("pkg_dep/dep_schemas.omg").to_path_buf(),
                dep_schemas_source,
                "pkg_dep".into(),
                Some(pkg_dep),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;

        let parsed = crate::ParsedStageSources::parse(
            Arc::new(files.clone()),
            vec![root_build_id, dep_build_id, schemas_id, dep_schemas_id],
            vec![],
        )
        .unwrap();
        let syntax = parsed.syntax.into_trees();
        let mut req = syntax_trees_to_symbol_resolved_trees::ResolutionRequest::new(syntax);
        req.sources = Some(Arc::new(files.clone()));
        req.top_level_bindings = vec![
            crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                root_build_id,
                schemas_id,
                "schemas",
            ),
            crate::source_symbols::SourceScopedTopLevelBinding::product_file_import(
                root_build_id,
                dep_schemas_id,
                "dep_schemas",
            ),
        ];
        let resolved = syntax_trees_to_symbol_resolved_trees::resolve_to_side_table(req);
        assert!(
            resolved.is_ok(),
            "Stage 02 resolution failed: {:?}",
            resolved.resolution_diagnostics()
        );

        let helper_start = root_build_source.find("machine helper()").unwrap() + "machine ".len();
        let helper_span = SourceSpan::new(root_build_id, Span::new(helper_start, helper_start + 6));
        let root_occ = SourceSpan::new(root_build_id, Span::new(0, 6));
        let dep_occ = SourceSpan::new(dep_build_id, Span::new(0, 6));
        let product_occ = SourceSpan::new(schemas_id, Span::new(0, 6));
        let activation = SymbolId::new(1).unwrap();

        let make_wire_request = |span: SourceSpan, operands: &[&str]| {
            Arc::new(ProductDeclarationRequest {
                operation: BuildOperation::WireCompatibilityRequest,
                operands: operands
                    .iter()
                    .map(|path| ProductDeclarationOperand {
                        path: Box::from(*path),
                        source_span: span,
                        application: None,
                    })
                    .collect::<Vec<_>>()
                    .into(),
                source_span: span,
            })
        };
        let make_executed = |request: Arc<ProductDeclarationRequest>,
                             selecting_machine: Option<SourceSpan>| {
            ExecutedProductSelection {
                request,
                test_group: None,
                static_environment: None,
                target: None,
                selecting_machine,
                composition: None,
            }
        };

        // Positive twin 1: unexecuted declared `Build::require_wire_compatibility`
        // demands nothing and passes both declaration admission and the Wave 17B seam.
        let valid_req = make_wire_request(
            root_occ,
            &[
                "|schemas|::ChannelEdge",
                "|schemas|::EventLineage",
                "|schemas|::LocalSchema",
                "|dep_schemas|::DepPublicPeer",
                "Readable",
                "PreserveUnknown",
                "CompleteMigration",
            ],
        );
        let unexecuted = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            Some(pkg_root),
            &[Arc::clone(&valid_req)],
            &[],
        )
        .expect("unexecuted wire compatibility demand must pass cleanly");
        assert!(unexecuted.wire_compatibility.is_empty());
        wire_compatibility::enforce_wire_compatibility_demands(&unexecuted.wire_compatibility)
            .expect("empty wire compatibility demands must pass post-resolution gate");

        // Positive twin 2: executed root-Build demand resolves all 4 Data SymbolIds + exact
        // 5-fact bitmask, deduplicates identical demands, and still refuses at the Wave 17B seam.
        let admitted = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            Some(pkg_root),
            &[Arc::clone(&valid_req)],
            &[
                make_executed(Arc::clone(&valid_req), Some(helper_span)),
                make_executed(Arc::clone(&valid_req), Some(helper_span)),
            ],
        )
        .expect("valid executed wire compatibility demand resolves cleanly");
        assert_eq!(admitted.wire_compatibility.len(), 1);
        let demand = &admitted.wire_compatibility[0];
        assert_ne!(demand.edge_symbol, demand.lineage_symbol);
        assert_ne!(demand.local_symbol, demand.peer_symbol);
        assert_eq!(
            demand.demanded_facts_mask,
            wire_compatibility::WIRE_FACT_READABLE
                | wire_compatibility::WIRE_FACT_PRESERVE_UNKNOWN
                | wire_compatibility::WIRE_FACT_COMPLETE_MIGRATION
        );
        let pending_err =
            wire_compatibility::enforce_wire_compatibility_demands(&admitted.wire_compatibility)
                .expect_err("executed demand must not silently succeed before Wave 17B");
        assert!(
            pending_err[0]
                .message
                .contains("wire compatibility directional evaluation pending Wave 17B")
        );

        // Negative twin 1: <5 operands.
        let too_few = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            Some(pkg_root),
            &[],
            &[make_executed(
                make_wire_request(
                    root_occ,
                    &[
                        "|schemas|::ChannelEdge",
                        "|schemas|::EventLineage",
                        "|schemas|::LocalSchema",
                        "|schemas|::PeerSchema",
                    ],
                ),
                Some(helper_span),
            )],
        )
        .expect_err("<5 operands must fail closed");
        assert!(too_few[0].message.contains("operand count"));

        // Negative twin 2: duplicate fact (`Readable, Readable`).
        let dup_fact = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            Some(pkg_root),
            &[],
            &[make_executed(
                make_wire_request(
                    root_occ,
                    &[
                        "|schemas|::ChannelEdge",
                        "|schemas|::EventLineage",
                        "|schemas|::LocalSchema",
                        "|schemas|::PeerSchema",
                        "Readable",
                        "Readable",
                    ],
                ),
                Some(helper_span),
            )],
        )
        .expect_err("duplicate fact must fail closed");
        assert!(dup_fact[0].message.contains("requested twice"));

        // Negative twin 3: unknown fact (`Strict`).
        let unknown_fact = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            Some(pkg_root),
            &[],
            &[make_executed(
                make_wire_request(
                    root_occ,
                    &[
                        "|schemas|::ChannelEdge",
                        "|schemas|::EventLineage",
                        "|schemas|::LocalSchema",
                        "|schemas|::PeerSchema",
                        "Strict",
                    ],
                ),
                Some(helper_span),
            )],
        )
        .expect_err("unknown fact must fail closed");
        assert!(
            unknown_fact[0]
                .message
                .contains("unknown wire compatibility fact")
        );

        // Negative twins 4-7: missing, ambiguous, non-Data, and private cross-package operands.
        for (bad_operand, expected_substr) in [
            ("|schemas|::MissingSchema", "visible Product `data`"),
            ("AmbiguousSchema", "ambiguous"),
            ("|schemas|::NotAData", "visible Product `data`"),
            ("|dep_schemas|::DepPrivateSchema", "visible Product `data`"),
        ] {
            let err = admit_from_side_tables_for_root(
                &resolved.ast,
                &resolved.dense_index,
                &resolved.side_table,
                &files,
                Some(activation),
                Some(pkg_root),
                &[],
                &[make_executed(
                    make_wire_request(
                        root_occ,
                        &[
                            "|schemas|::ChannelEdge",
                            "|schemas|::EventLineage",
                            "|schemas|::LocalSchema",
                            bad_operand,
                            "Writable",
                        ],
                    ),
                    Some(helper_span),
                )],
            )
            .expect_err("invalid nominal Data operand must fail closed");
            assert!(
                err[0].message.contains(expected_substr),
                "unexpected message for `{bad_operand}`: {}",
                err[0].message
            );
        }

        // Negative twin 8: non-root dependency Build calling `Build::require_wire_compatibility`.
        let non_root_err = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            Some(pkg_root),
            &[],
            &[make_executed(
                make_wire_request(
                    dep_occ,
                    &[
                        "|schemas|::ChannelEdge",
                        "|schemas|::EventLineage",
                        "|schemas|::LocalSchema",
                        "|schemas|::PeerSchema",
                        "Canonical",
                    ],
                ),
                None,
            )],
        )
        .expect_err("non-root dependency Build call must fail closed");
        assert!(non_root_err[0].message.contains("root Build"));

        // Negative twin 9: non-Build Product source spoofing the call.
        let product_spoof_err = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            Some(activation),
            Some(pkg_root),
            &[],
            &[make_executed(
                make_wire_request(
                    product_occ,
                    &[
                        "|schemas|::ChannelEdge",
                        "|schemas|::EventLineage",
                        "|schemas|::LocalSchema",
                        "|schemas|::PeerSchema",
                        "Readable",
                    ],
                ),
                None,
            )],
        )
        .expect_err("Product-scope spoofed call must fail closed");
        assert!(product_spoof_err[0].message.contains("Build-scope"));

        // Negative twin 10: missing Build activation.
        let no_act_err = admit_from_side_tables_for_root(
            &resolved.ast,
            &resolved.dense_index,
            &resolved.side_table,
            &files,
            None,
            Some(pkg_root),
            &[],
            &[make_executed(Arc::clone(&valid_req), Some(helper_span))],
        )
        .expect_err("missing activation must fail closed");
        assert!(
            no_act_err[0]
                .message
                .contains("authoritative Build activation")
        );
    }
}
