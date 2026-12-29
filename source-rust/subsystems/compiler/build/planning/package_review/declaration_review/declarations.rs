// Provides fail-closed package-review refusal helpers, scope ownership checks, and source-free nominal identity construction.

use diagnostics::Diagnostic;
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::PackageKeyIdentity;

pub(in crate::planning::package_review) fn unavailable(
    what: impl std::fmt::Display,
) -> Vec<Diagnostic> {
    vec![
        Diagnostic::error(format!(
            "package review cannot retain {what} from the accepted declaration"
        ))
        .with_refusal_kind(diagnostics::BuildRefusalKind::PackageReviewInvalid),
    ]
}

/// Source-free package ownership predicate matching `source_subjects::contains`
/// for Product/Build review without touching `TypedTrees`.
pub(in crate::planning::package_review) fn owns_in_scope_from_file(
    file: &source_admission::SourceFile,
    source_is_selected: bool,
    package: PackageKeyIdentity,
    scope: source_provenance::DependencyScope,
) -> bool {
    source_is_selected
        && !file.origin.is_toolchain()
        && file.dependency_scope == scope
        && file.package_identity == Some(package)
}

/// Source-free nominal identity builder matching `compiler::reviewed_nominal_identity`
/// over `(SourceFile, declaration_path, toolchain_sources)` without `TypedTrees`.
pub(in crate::planning::package_review) fn domain_path(
    declarations: &source_compiler::compile_product::PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    file: &source_admission::SourceFile,
    domain: &syntax_trees::item::DomainDefinition,
) -> Result<String, Vec<Diagnostic>> {
    let ast = &declarations.syntax.ast;
    let logical = file.logical_filename().map_err(unavailable)?;
    let local = domain.name.as_str(ast);
    let target_ref = if domain.target_type.is_valid() {
        let mut current = domain.target_type;
        while let syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } =
            ast.type_references.type_reference(current)
        {
            current = *base_type;
        }
        Some(current)
    } else {
        None
    };
    let target = match target_ref {
        Some(target_ref) => crate::planning::package_review::callables::declared_type(
            declarations,
            files,
            target_ref,
            None,
        )?,
        None => "unit".to_owned(),
    };
    Ok(format!("declaration(path({logical}::{local}),{target})"))
}

pub(in crate::planning::package_review) fn nominal_identity_from_parts(
    file: &source_admission::SourceFile,
    declaration_path: &str,
    toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    use review_evidence::record::{
        PackageReviewNominalOwner, PackageReviewToolchainSourceIdentity,
    };

    if declaration_path.is_empty() {
        return Err(unavailable("a declaration without a stable path"));
    }
    let owner = if let Some(package) = file.package_identity {
        PackageReviewNominalOwner::Package(package)
    } else if file.origin.is_toolchain() {
        let position = build_consent::sorted_slice::lookup_sorted_by_key(
            toolchain_sources,
            &file.source_id.0,
            |(source, _)| source.0,
        )
        .ok_or_else(|| unavailable("a toolchain declaration without its exact source"))?;
        PackageReviewNominalOwner::ToolchainSource(PackageReviewToolchainSourceIdentity {
            digest: toolchain_sources[position].1,
        })
    } else {
        return Err(unavailable(
            "a declaration without package or toolchain custody",
        ));
    };
    Ok(PackageReviewNominalIdentity {
        owner,
        path: declaration_path.to_owned(),
    })
}

pub(in crate::planning::package_review) fn unique_root_item_for_symbol(
    declarations: &source_compiler::compile_product::PackageDeclarations,
    target_raw_symbol: u32,
) -> Option<syntax_trees::item::ItemHandle> {
    let syntax = &declarations.syntax;
    let mut matching_items =
        syntax
            .ast
            .root_item_handles()
            .iter()
            .copied()
            .filter(|&item_handle| {
                syntax
                    .resolved
                    .item_symbol(&syntax.dense_index, item_handle)
                    .map(|symbol| symbol.raw())
                    == Some(target_raw_symbol)
            });
    let first_match = matching_items.next()?;
    if matching_items.next().is_some() {
        return None;
    }
    Some(first_match)
}

pub(in crate::planning::package_review) fn selected_file_at(
    files: &source_compiler::representations::source_inputs::SourceMap,
    span: source_text::SourceSpan,
) -> Option<&source_admission::SourceFile> {
    files
        .file_at(span)
        .filter(|file| files.source_is_selected(file.source_id))
}

pub(in crate::planning::package_review) fn selected_owned_file_at(
    files: &source_compiler::representations::source_inputs::SourceMap,
    span: source_text::SourceSpan,
) -> Option<&source_admission::SourceFile> {
    selected_file_at(files, span)
        .filter(|file| file.origin.is_toolchain() || file.package_identity.is_some())
}

pub(in crate::planning::package_review) fn declaration_nominal_identity(
    files: &source_compiler::representations::source_inputs::SourceMap,
    file: &source_admission::SourceFile,
    local_name: &str,
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let toolchain_sources = files.toolchain_source_identities().map_err(unavailable)?;
    declaration_nominal_identity_with_sources(file, local_name, toolchain_sources)
}

pub(in crate::planning::package_review) fn declaration_nominal_identity_with_sources(
    file: &source_admission::SourceFile,
    local_name: &str,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    let declaration_path = format!(
        "{}::{local_name}",
        file.logical_filename().map_err(unavailable)?
    );
    nominal_identity_from_parts(file, &declaration_path, exact_toolchain_sources)
}

pub(in crate::planning::package_review) fn service_trait_nominal_identity(
    file: &source_admission::SourceFile,
    trait_name: &str,
    exact_toolchain_sources: &[(source_text::SourceId, [u8; 32])],
) -> Result<PackageReviewNominalIdentity, Vec<Diagnostic>> {
    if file.origin.is_toolchain() {
        nominal_identity_from_parts(file, trait_name, exact_toolchain_sources)
    } else {
        declaration_nominal_identity_with_sources(file, trait_name, exact_toolchain_sources)
    }
}

pub(in crate::planning::package_review) fn data_variant_at<'a>(
    ast: &'a syntax_trees::SyntaxTrees,
    data: &syntax_trees::item::DataDefinition,
    ordinal: usize,
) -> Option<&'a syntax_trees::item::DataVariant> {
    ast.items
        .data_members(data.members)
        .iter()
        .filter_map(|member| match member {
            syntax_trees::item::DataMember::Variant(variant) => Some(variant),
            syntax_trees::item::DataMember::Field(_)
            | syntax_trees::item::DataMember::Retired(_) => None,
        })
        .nth(ordinal)
}

pub(in crate::planning::package_review) fn resolve_data_variant_identities<'a>(
    declarations: &'a source_compiler::compile_product::PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    parent_raw_symbol: u32,
    ordinal: usize,
    public_visibility_error: Option<&dyn Fn(&str) -> Vec<Diagnostic>>,
    incomplete: &dyn Fn() -> Vec<Diagnostic>,
) -> Result<
    (
        PackageReviewNominalIdentity,
        PackageReviewNominalIdentity,
        &'a syntax_trees::item::DataVariant,
    ),
    Vec<Diagnostic>,
> {
    let ast = &declarations.syntax.ast;
    let data_handle =
        unique_root_item_for_symbol(declarations, parent_raw_symbol).ok_or_else(incomplete)?;
    let syntax_trees::item::Item::Data(data) = ast.root_item(data_handle) else {
        return Err(incomplete());
    };
    let data_file = selected_file_at(files, data.name.source_span()).ok_or_else(incomplete)?;
    if let Some(visibility_error) = public_visibility_error
        && !data.is_public
        && !data_file.origin.is_toolchain()
    {
        return Err(visibility_error(data.name.as_str(ast)));
    }
    let variant = data_variant_at(ast, data, ordinal).ok_or_else(incomplete)?;
    let data_identity = declaration_nominal_identity(files, data_file, data.name.as_str(ast))?;
    let mut case_identity = data_identity.clone();
    case_identity.path.push_str("::");
    case_identity.path.push_str(variant.name.as_str(ast));
    Ok((data_identity, case_identity, variant))
}

pub(in crate::planning::package_review) fn collect_type_and_const_parameters(
    declarations: &source_compiler::compile_product::PackageDeclarations,
    files: &source_compiler::representations::source_inputs::SourceMap,
    raw_parameters: &[syntax_trees::item::TypeParameter],
    owner_path: &str,
    incomplete: &dyn Fn() -> Vec<Diagnostic>,
) -> Result<Vec<review_evidence::record::PackagePolicyTypeParameter>, Vec<Diagnostic>> {
    use review_evidence::record::{
        PackagePolicyTypeParameter, PackagePolicyTypeParameterKind, PackageReviewDataProperties,
        PackageReviewTypeIdentity,
    };
    use syntax_trees::item::TypeParameterKind;

    let mut type_parameters = Vec::with_capacity(raw_parameters.len());
    for parameter in raw_parameters {
        let kind = match parameter.kind {
            TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
            TypeParameterKind::Const { type_reference } => {
                let canonical = super::super::callables::declared_type(
                    declarations,
                    files,
                    type_reference,
                    Some(owner_path),
                )?;
                PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity { canonical })
            }
            TypeParameterKind::Implementation
            | TypeParameterKind::Value { .. }
            | TypeParameterKind::Proof { .. }
            | TypeParameterKind::Machine { .. }
            | TypeParameterKind::Proposition { .. }
            | TypeParameterKind::SomeType => return Err(incomplete()),
        };
        type_parameters.push(PackagePolicyTypeParameter {
            kind,
            bounds: PackageReviewDataProperties {
                multiplicity: parameter.bounds.multiplicity,
            },
        });
    }
    Ok(type_parameters)
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(in crate::planning::package_review) enum WriteOnlyReferencePolicy {
    PeelThrough,
    StopAtWriteOnly,
    RejectWriteOnly,
}

pub(in crate::planning::package_review) fn peel_constrained_and_reference_type(
    ast: &syntax_trees::SyntaxTrees,
    mut reference: syntax_trees::types::TypeReferenceHandle,
    max_depth: Option<usize>,
    write_only_policy: WriteOnlyReferencePolicy,
) -> Result<syntax_trees::types::TypeReferenceHandle, ()> {
    use syntax_trees::types::TypeReferenceNode;

    let mut steps = 0usize;
    loop {
        if let Some(limit) = max_depth
            && steps >= limit
        {
            break;
        }
        match ast.type_references.type_reference(reference) {
            TypeReferenceNode::Constrained { base_type, .. } => {
                reference = *base_type;
            }
            TypeReferenceNode::Reference {
                referee, access, ..
            } => {
                if *access == language_core::ReferenceAccess::WriteOnly {
                    match write_only_policy {
                        WriteOnlyReferencePolicy::PeelThrough => {}
                        WriteOnlyReferencePolicy::StopAtWriteOnly => break,
                        WriteOnlyReferencePolicy::RejectWriteOnly => return Err(()),
                    }
                }
                reference = *referee;
            }
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => break,
        }
        steps += 1;
    }
    Ok(reference)
}

pub(in crate::planning::package_review) fn collection_element_type(
    ast: &syntax_trees::SyntaxTrees,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<syntax_trees::types::TypeReferenceHandle> {
    use syntax_trees::types::TypeReferenceNode;

    match ast.type_references.type_reference(reference) {
        TypeReferenceNode::FixedArray { element_type, .. }
        | TypeReferenceNode::Slice { element_type } => Some(*element_type),
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::Named(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => None,
    }
}

pub(in crate::planning::package_review) fn single_identifier_name(
    ast: &syntax_trees::SyntaxTrees,
    handle: syntax_trees::expression::ExpressionHandle,
) -> Option<&str> {
    if let syntax_trees::expression::ExpressionNode::Name {
        members,
        application: None,
    } = ast.expressions.expression(handle)
        && let [identifier] = ast.expressions.identifier_path_members(*members)
    {
        Some(identifier.as_str(ast))
    } else {
        None
    }
}

pub(in crate::planning::package_review) fn nominal_type_name_from_identity(
    identity: &PackageReviewNominalIdentity,
) -> Option<String> {
    use application_identity::type_identity::{
        encoding::{atom, byte_atom, compound},
        vocabulary::{Label, NameForm, OwnerForm},
    };
    use review_evidence::record::PackageReviewNominalOwner;

    let owner_atom = match &identity.owner {
        PackageReviewNominalOwner::Package(package) => {
            byte_atom(OwnerForm::Package, &package.digest())
        }
        PackageReviewNominalOwner::ToolchainSource(source) => {
            byte_atom(OwnerForm::ToolchainSource, &source.digest)
        }
        PackageReviewNominalOwner::Unresolved => return None,
    };
    Some(compound(
        NameForm::Nominal,
        [owner_atom, atom(Label::Path, &identity.path)],
    ))
}
