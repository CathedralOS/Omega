// Authenticates public, memberless representation witnesses against the bundled representation trait without coupling them to provider selection.
use super::{
    callables,
    declarations::{nominal_identity_from_parts, unavailable},
};
use diagnostics::Diagnostic;
use review_evidence::record::*;
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::item::{ConformanceItem, Item};

pub(super) fn is_representation_conformance(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    witness: &ConformanceItem,
) -> bool {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let Some((_, trait_symbol)) = syntax
        .resolved
        .static_conformance_argument(witness.trait_name.source_span())
    else {
        return false;
    };
    let mut matches = ast.root_item_handles().iter().copied().filter(|&handle| {
        syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(trait_symbol)
    });
    let (Some(handle), None) = (matches.next(), matches.next()) else {
        return false;
    };
    matches!(
        ast.root_item(handle),
        Item::Trait(schema) if declarations.is_representation_trait(files, schema)
    )
}

pub(super) fn candidate(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    identity: PackageReviewNominalIdentity,
    witness: &ConformanceItem,
) -> Result<PackagePolicyRepresentationAvailability, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    if !witness.is_public
        || witness.alias.is_none()
        || !witness.members.is_empty()
        || !witness.lifetime_parameters.is_empty()
        || !witness.type_parameters.is_empty()
        || !witness.trait_lifetime_arguments.is_empty()
    {
        return Err(unavailable(format!(
            "the complete conformance of {}",
            identity.path
        )));
    }
    let (witness_symbol, trait_symbol) = syntax
        .resolved
        .static_conformance_argument(witness.trait_name.source_span())
        .ok_or_else(|| unavailable("the checked conformance target"))?;
    let declaration = |symbol| {
        let mut matches = ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
        });
        let (Some(handle), None) = (matches.next(), matches.next()) else {
            return Err(unavailable("one resolved representation declaration"));
        };
        Ok(ast.root_item(handle))
    };
    if !matches!(declaration(witness_symbol)?, Item::Conformance(selected) if std::ptr::eq(selected,witness))
    {
        return Err(unavailable("the matching representation witness"));
    }
    let nominal = |name: &syntax_trees::identifier::Identifier| {
        let file = files
            .file_at(name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .ok_or_else(|| unavailable("the checked representation source"))?;
        let path = format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            name.as_str(ast)
        );
        nominal_identity_from_parts(
            file,
            &path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )
    };
    let Item::Trait(schema) = declaration(trait_symbol)? else {
        return Err(unavailable("the representation trait"));
    };
    if !declarations.is_representation_trait(files, schema)
        || !schema.machines.is_empty()
        || !schema.fields.is_empty()
        || !schema.parents.is_empty()
    {
        return Err(unavailable("the exact bundled representation trait"));
    }
    let [subject, underlying] = ast
        .type_references
        .type_reference_handles(witness.trait_arguments)
    else {
        return Err(unavailable("two representation arguments"));
    };
    let argument = |reference, expected| {
        let symbol = syntax
            .resolved
            .type_symbol(&syntax.dense_index, reference)
            .ok_or_else(|| unavailable("a checked representation argument"))?;
        let Item::Data(data) = declaration(symbol)? else {
            return Err(unavailable("a named representation data type"));
        };
        let arity_matches = match ast.type_references.type_reference(reference) {
            syntax_trees::types::TypeReferenceNode::Named(_) => data.type_parameters.is_empty(),
            syntax_trees::types::TypeReferenceNode::Generic {
                arguments,
                lifetime_arguments,
                ..
            } => {
                // Only the underlying `CheckedShape` carrier may be a generic instantiation;
                // the exposed `BoundaryOpaque` subject must be a closed nominal type.
                expected == language_core::DataSupplyMode::CheckedShape
                    && lifetime_arguments.is_empty()
                    && ast.type_references.type_reference_handles(*arguments).len()
                        == ast.items.type_parameters(data.type_parameters).len()
            }
            _ => false,
        };
        if !data.is_public
            || data.supply_mode != expected
            || data.cleanup_selection.is_some()
            || !arity_matches
            || !data.lifetime_parameters.is_empty()
        {
            return Err(unavailable(
                "a closed public representation argument with its required supply",
            ));
        }
        let canonical =
            callables::declared_type(declarations, files, reference, Some(&identity.path))?;
        Ok((
            nominal(&data.name)?,
            PackageReviewTypeIdentity { canonical },
        ))
    };
    let (opaque, subject_type) = argument(*subject, language_core::DataSupplyMode::BoundaryOpaque)?;
    let (carrier, underlying_type) =
        argument(*underlying, language_core::DataSupplyMode::CheckedShape)?;
    Ok(PackagePolicyRepresentationAvailability {
        opaque,
        carrier,
        conformance: PackagePolicyConformanceShape {
            identity,
            lifetime_parameter_count: 0,
            type_parameters: Vec::new(),
            interface: PackageReviewEvidenceInterface {
                trait_identity: nominal(&schema.name)?,
                lifetime_arguments: Vec::new(),
                arguments: vec![subject_type, underlying_type],
                requirements: Vec::new(),
            },
        },
    })
}
