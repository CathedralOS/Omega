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
            syntax_trees::types::TypeReferenceNode::Reference { .. }
            | syntax_trees::types::TypeReferenceNode::Constrained { .. }
            | syntax_trees::types::TypeReferenceNode::FixedArray { .. }
            | syntax_trees::types::TypeReferenceNode::Slice { .. }
            | syntax_trees::types::TypeReferenceNode::StaticSelection(_)
            | syntax_trees::types::TypeReferenceNode::ConstructorCarrier(_)
            | syntax_trees::types::TypeReferenceNode::Callable { .. }
            | syntax_trees::types::TypeReferenceNode::ConstExpression(_)
            | syntax_trees::types::TypeReferenceNode::SomeOpening(_)
            | syntax_trees::types::TypeReferenceNode::Unit => false,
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

pub(super) fn selected_representations(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    package: semantic_vocabulary::PackageKeyIdentity,
    selections: &[source_compiler::compile_product::SideTableOpaqueRepresentationSelection],
    producer_availability: &[PackagePolicyRepresentationAvailability],
) -> Result<Vec<PackagePolicyRepresentationSelection>, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let exact_toolchain = files.toolchain_source_identities().map_err(unavailable)?;
    let mut selected = Vec::with_capacity(selections.len());
    for selection in selections {
        let incomplete = || unavailable("the selected opaque representation");
        let conformance_symbol = selection.conformance_symbol.ok_or_else(incomplete)?;
        let trait_symbol = selection.trait_symbol.ok_or_else(incomplete)?;
        let find_item = |symbol| {
            let mut matches = ast.root_item_handles().iter().copied().filter(|&handle| {
                syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
            });
            let (Some(handle), None) = (matches.next(), matches.next()) else {
                return Err(incomplete());
            };
            Ok(ast.root_item(handle))
        };
        let Item::Conformance(witness) = find_item(conformance_symbol)? else {
            return Err(incomplete());
        };
        if witness.alias.is_none()
            || !witness.members.is_empty()
            || !witness.lifetime_parameters.is_empty()
            || !witness.type_parameters.is_empty()
            || !witness.trait_lifetime_arguments.is_empty()
        {
            return Err(incomplete());
        }
        let nominal = |name: &syntax_trees::identifier::Identifier| {
            let file = files
                .file_at(name.source_span())
                .filter(|file| files.source_is_selected(file.source_id))
                .ok_or_else(incomplete)?;
            let path = format!(
                "{}::{}",
                file.logical_filename().map_err(unavailable)?,
                name.as_str(ast)
            );
            nominal_identity_from_parts(file, &path, exact_toolchain)
        };
        let conf_alias = witness.alias.as_ref().ok_or_else(incomplete)?;
        let declaration = nominal(conf_alias)?;
        let Item::Trait(schema) = find_item(trait_symbol)? else {
            return Err(incomplete());
        };
        if !declarations.is_representation_trait(files, schema) {
            return Err(incomplete());
        }
        let trait_identity = nominal(&schema.name)?;
        let Item::Data(opaque_data) = find_item(selection.opaque_symbol)? else {
            return Err(incomplete());
        };
        let Item::Data(carrier_data) = find_item(selection.carrier_symbol)? else {
            return Err(incomplete());
        };
        let opaque = nominal(&opaque_data.name)?;
        let carrier = nominal(&carrier_data.name)?;
        let [subject_ref, underlying_ref] = ast
            .type_references
            .type_reference_handles(witness.trait_arguments)
        else {
            return Err(incomplete());
        };
        let public_owner = witness.is_public.then_some(declaration.path.as_str());
        let subject_canonical =
            callables::declared_type(declarations, files, *subject_ref, public_owner)?;
        let underlying_canonical =
            callables::declared_type(declarations, files, *underlying_ref, public_owner)?;
        let trait_arguments = vec![
            PackageReviewTypeIdentity {
                canonical: subject_canonical,
            },
            PackageReviewTypeIdentity {
                canonical: underlying_canonical,
            },
        ];
        // If this conformance is already in `producer_availability`, verify exact agreement.
        if let Some(candidate) = producer_availability
            .iter()
            .find(|candidate| candidate.conformance.identity == declaration)
            && (candidate.opaque != opaque
                || candidate.carrier != carrier
                || candidate.conformance.interface.trait_identity != trait_identity
                || candidate.conformance.interface.arguments != trait_arguments)
        {
            return Err(incomplete());
        }
        let copy_disposition = match selection.copy {
            source_compiler::OpaqueRepresentationCopyDisposition::CheckedSemanticCopy => {
                PackageReviewOpaqueRepresentationCopyDisposition::CheckedSemanticCopy
            }
            source_compiler::OpaqueRepresentationCopyDisposition::PlacementOnly => {
                PackageReviewOpaqueRepresentationCopyDisposition::PlacementOnly
            }
        };
        selected.push(PackagePolicyRepresentationSelection {
            opaque,
            carrier,
            selection_owner: PackageReviewNominalOwner::Package(package),
            application: PackagePolicyClosedConformanceApplication {
                declaration,
                lifetime_arguments: Vec::new(),
                type_arguments: Vec::new(),
                const_arguments: Vec::new(),
                machine_arguments: Vec::new(),
                trait_identity,
                trait_lifetime_arguments: Vec::new(),
                trait_arguments,
                rows: Vec::new(),
            },
            origin: PackageReviewOpaqueRepresentationApplicationOrigin::NamedConformance,
            lifecycle: PackageReviewOpaqueRepresentationLifecycleDisposition::Inert,
            copy_disposition,
        });
    }
    selected.sort_by(|left, right| left.opaque.cmp(&right.opaque));
    if selected
        .windows(2)
        .any(|pair| pair[0].opaque == pair[1].opaque)
    {
        return Err(unavailable("one selected representation per opaque type"));
    }
    Ok(selected)
}
