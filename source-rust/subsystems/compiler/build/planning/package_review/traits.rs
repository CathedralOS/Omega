// Projects public traits and non-opaque, non-boundary public conformances into fail-closed review shapes.
use super::{
    callables,
    declarations::{nominal_identity_from_parts, unavailable},
};
use application_identity::type_identity::{
    encoding::{atom, compound},
    schema_region,
    vocabulary::{ArrayLengthForm, Label, TypeForm},
};
use diagnostics::Diagnostic;
use review_evidence::record::*;
use source_compiler::{
    compile_product::PackageDeclarations, representations::source_inputs::SourceMap,
};
use syntax_trees::{
    item::{
        ConformanceItem, ConformanceMember, Item, StateSignature, TraitDefinition, TypeParameter,
        TypeParameterKind,
    },
    types::{TypeReferenceHandle, TypeReferenceNode},
};

pub(super) fn trait_shape(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    identity: PackageReviewNominalIdentity,
    definition: &TraitDefinition,
) -> Result<PackagePolicyTraitShape, Vec<Diagnostic>> {
    let syntax = &declarations.syntax.ast;
    let incomplete = || unavailable(format!("the complete public trait of {}", identity.path));
    if !definition.is_public
        || !definition.lifetime_parameters.is_empty()
        || !definition.conformance_bounds.is_empty()
        || !definition.requires.is_empty()
        || !definition.fields.is_empty()
        || !definition.requires_facts.is_empty()
        || definition.refines.is_some()
        || !definition.refinement_clauses.is_empty()
    {
        return Err(incomplete());
    }
    let raw_parameters = syntax.items.type_parameters(definition.type_parameters);
    let mut type_parameters = Vec::with_capacity(raw_parameters.len());
    for parameter in raw_parameters {
        let kind = match parameter.kind {
            TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
            TypeParameterKind::Const { type_reference } => {
                let canonical = callables::declared_type(
                    declarations,
                    files,
                    type_reference,
                    Some(&identity.path),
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
    let mut parents = Vec::new();
    for &parent_ref in syntax
        .type_references
        .type_reference_handles(definition.parents)
    {
        let arg_refs = match syntax.type_references.type_reference(parent_ref) {
            TypeReferenceNode::Generic {
                lifetime_arguments,
                arguments,
                ..
            } => {
                if !lifetime_arguments.is_empty() {
                    return Err(incomplete());
                }
                syntax.type_references.type_reference_handles(*arguments)
            }
            TypeReferenceNode::Reference { .. }
            | TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::StaticSelection(_)
            | TypeReferenceNode::ConstructorCarrier(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::SomeOpening(_)
            | TypeReferenceNode::Unit => &[][..],
        };
        let parent_symbol = declarations
            .syntax
            .resolved
            .type_symbol(&declarations.syntax.dense_index, parent_ref)
            .ok_or_else(incomplete)?;
        let mut owners = syntax.root_item_handles().iter().copied().filter(|&item| {
            declarations
                .syntax
                .resolved
                .item_symbol(&declarations.syntax.dense_index, item)
                == Some(parent_symbol)
        });
        let (Some(parent_handle), None) = (owners.next(), owners.next()) else {
            return Err(incomplete());
        };
        let Item::Trait(parent_trait) = syntax.root_item(parent_handle) else {
            return Err(incomplete());
        };
        let parent_file = files
            .file_at(parent_trait.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .ok_or_else(incomplete)?;
        if !parent_trait.is_public && !parent_file.origin.is_toolchain() {
            return Err(unavailable(format!(
                "private declaration `{}` in the public trait of `{}`",
                parent_trait.name.as_str(syntax),
                identity.path
            )));
        }
        let parent_path = format!(
            "{}::{}",
            parent_file.logical_filename().map_err(unavailable)?,
            parent_trait.name.as_str(syntax)
        );
        let parent_identity = nominal_identity_from_parts(
            parent_file,
            &parent_path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        let mut arguments = Vec::with_capacity(arg_refs.len());
        for &arg_ref in arg_refs {
            let canonical =
                callables::declared_type(declarations, files, arg_ref, Some(&identity.path))?;
            arguments.push(PackageReviewTypeIdentity { canonical });
        }
        parents.push(PackageReviewTraitParent {
            kind: if parent_trait.is_boundary {
                PackageReviewTraitCompositionKind::ServiceReach
            } else {
                PackageReviewTraitCompositionKind::Policy
            },
            identity: parent_identity,
            lifetime_arguments: Vec::new(),
            arguments,
        });
    }
    parents.sort_by(|left, right| {
        left.identity
            .cmp(&right.identity)
            .then_with(|| left.arguments.cmp(&right.arguments))
    });
    parents.dedup();
    let mut requirements = Vec::new();
    for &signature_handle in syntax.items.state_signatures(definition.machines) {
        let signature = syntax.items.state_signature(signature_handle);
        requirements.push(trait_requirement(
            declarations,
            files,
            &identity,
            definition.is_boundary,
            raw_parameters,
            signature,
        )?);
    }
    requirements.sort_by(|left, right| left.identity.cmp(&right.identity));
    if requirements
        .windows(2)
        .any(|pair| pair[0].identity == pair[1].identity)
    {
        return Err(unavailable(format!(
            "unique requirements on public trait {}",
            identity.path
        )));
    }
    Ok(PackagePolicyTraitShape {
        identity,
        is_boundary: definition.is_boundary,
        lifetime_parameter_count: 0,
        type_parameters,
        conformance_bounds: Vec::new(),
        parents,
        requirements,
    })
}

pub(crate) fn project_static_type_parameter(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_path: &str,
    parameter: &TypeParameter,
    incomplete: &impl Fn() -> Vec<Diagnostic>,
) -> Result<PackagePolicyTypeParameter, Vec<Diagnostic>> {
    let syntax = &declarations.syntax.ast;
    let resolved_syntax = &declarations.syntax;
    let nominal_contract = |owner_trait_sym,
                            method_ordinal: u32,
                            trait_arguments: &[TypeReferenceHandle]|
     -> Result<PackagePolicyTypeParameterKind, Vec<Diagnostic>> {
        let mut matches = syntax
            .root_item_handles()
            .iter()
            .copied()
            .filter(|&handle| {
                resolved_syntax
                    .resolved
                    .item_symbol(&resolved_syntax.dense_index, handle)
                    == Some(owner_trait_sym)
            });
        let (Some(trait_handle), None) = (matches.next(), matches.next()) else {
            return Err(incomplete());
        };
        let Item::Trait(callback_trait) = syntax.root_item(trait_handle) else {
            return Err(incomplete());
        };
        let callback_file = files
            .file_at(callback_trait.name.source_span())
            .filter(|file| files.source_is_selected(file.source_id))
            .ok_or_else(incomplete)?;
        let callback_trait_path = format!(
            "{}::{}",
            callback_file.logical_filename().map_err(unavailable)?,
            callback_trait.name.as_str(syntax)
        );
        let callback_trait_identity = nominal_identity_from_parts(
            callback_file,
            &callback_trait_path,
            files.toolchain_source_identities().map_err(unavailable)?,
        )?;
        let callback_signature_handle = syntax
            .items
            .state_signatures(callback_trait.machines)
            .get(method_ordinal as usize)
            .copied()
            .ok_or_else(incomplete)?;
        let callback_signature = syntax.items.state_signature(callback_signature_handle);
        let mut callback_requirement_identity = callback_trait_identity.clone();
        callback_requirement_identity.path.push_str("::");
        callback_requirement_identity
            .path
            .push_str(callback_signature.name.as_str(syntax));
        let mut projected_arguments = Vec::with_capacity(trait_arguments.len());
        for &argument in trait_arguments {
            projected_arguments.push(PackageReviewTypeIdentity {
                canonical: callables::declared_type(
                    declarations,
                    files,
                    argument,
                    Some(owner_path),
                )?,
            });
        }
        Ok(PackagePolicyTypeParameterKind::Machine(
            PackagePolicyMachineParameterContract::Nominal {
                trait_identity: callback_trait_identity,
                requirement_identity: callback_requirement_identity,
                trait_arguments: projected_arguments,
            },
        ))
    };
    let kind = match &parameter.kind {
        TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
        TypeParameterKind::Const { type_reference } => {
            if let Some((owner_trait_sym, method_ordinal)) = resolved_syntax
                .resolved
                .type_symbol(&resolved_syntax.dense_index, *type_reference)
                .and_then(|symbol| resolved_syntax.resolved.trait_method(symbol))
            {
                if !matches!(
                    syntax.type_references.type_reference(*type_reference),
                    TypeReferenceNode::Named(_)
                ) {
                    return Err(incomplete());
                }
                nominal_contract(owner_trait_sym, method_ordinal, &[])?
            } else {
                let canonical = callables::declared_type(
                    declarations,
                    files,
                    *type_reference,
                    Some(owner_path),
                )?;
                PackagePolicyTypeParameterKind::Const(PackageReviewTypeIdentity { canonical })
            }
        }
        TypeParameterKind::Machine {
            contract:
                Some(syntax_trees::item::MachineParameterContract::Nominal {
                    trait_arguments, ..
                }),
        } => {
            let param_sym = resolved_syntax
                .resolved
                .parameter_symbol(parameter.name.source_span())
                .ok_or_else(incomplete)?;
            let req_sym = resolved_syntax
                .resolved
                .nominal_contracts
                .iter()
                .find_map(|&(param, req)| (param == param_sym).then_some(req))
                .ok_or_else(incomplete)?;
            let (owner_trait_sym, method_ordinal) = resolved_syntax
                .resolved
                .trait_method(req_sym)
                .ok_or_else(incomplete)?;
            let trait_argument_handles = syntax
                .type_references
                .type_reference_handles(*trait_arguments);
            nominal_contract(owner_trait_sym, method_ordinal, trait_argument_handles)?
        }
        TypeParameterKind::Implementation
        | TypeParameterKind::Value { .. }
        | TypeParameterKind::Proof { .. }
        | TypeParameterKind::Machine { .. }
        | TypeParameterKind::Proposition { .. }
        | TypeParameterKind::SomeType => return Err(incomplete()),
    };
    Ok(PackagePolicyTypeParameter {
        kind,
        bounds: PackageReviewDataProperties {
            multiplicity: parameter.bounds.multiplicity,
        },
    })
}

fn trait_requirement(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner: &PackageReviewNominalIdentity,
    is_boundary: bool,
    owner_parameters: &[TypeParameter],
    signature: &StateSignature,
) -> Result<PackagePolicyTraitRequirement, Vec<Diagnostic>> {
    let syntax = &declarations.syntax.ast;
    let mut identity = owner.clone();
    identity.path.push_str("::");
    identity.path.push_str(signature.name.as_str(syntax));
    let incomplete = || {
        unavailable(format!(
            "the complete requirement signature of {}",
            identity.path
        ))
    };
    // Same-stack byte budgets and native callback parameters are only meaningful on boundary requirements.
    if signature.spelling.is_some()
        || !signature.conformance_bounds.is_empty()
        || (!is_boundary && !signature.native_callback_parameters.is_empty())
        || signature.suspend_modality.is_guaranteed()
        || signature.block_modality.is_guaranteed()
        || (signature.admitted_same_stack_bytes != 0
            && (!is_boundary || signature.default_body.is_some()))
    {
        return Err(incomplete());
    }
    let raw_signature_parameters = syntax.items.type_parameters(signature.type_parameters);
    let mut type_parameters = Vec::with_capacity(raw_signature_parameters.len());
    for parameter in raw_signature_parameters {
        type_parameters.push(project_static_type_parameter(
            declarations,
            files,
            &owner.path,
            parameter,
            &incomplete,
        )?);
    }
    let mut lifetimes = TraitRegions {
        names: &signature.lifetime_parameters,
        count: signature.lifetime_parameters.len(),
    };
    let parameters = syntax
        .items
        .state_parameters(signature.parameters)
        .iter()
        .map(|&handle| {
            let parameter = syntax.items.state_parameter(handle);
            let canonical = trait_member_type(
                declarations,
                files,
                owner_parameters,
                raw_signature_parameters,
                parameter.type_reference,
                &identity.path,
                &mut lifetimes,
                false,
                0,
            )?;
            Ok(PackageReviewSignatureParameter {
                name: parameter.name.as_str(syntax).to_owned(),
                type_identity: PackageReviewTypeIdentity { canonical },
                is_const: parameter.is_const,
                is_mutable: parameter.is_mutable,
            })
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    let return_type = signature
        .return_type
        .is_valid()
        .then(|| {
            let canonical = trait_member_type(
                declarations,
                files,
                owner_parameters,
                raw_signature_parameters,
                signature.return_type,
                &identity.path,
                &mut lifetimes,
                true,
                0,
            )?;
            Ok::<_, Vec<Diagnostic>>(PackageReviewTypeIdentity { canonical })
        })
        .transpose()?;
    let service_reach = if signature.contract_axes.reaches.is_open() {
        if !signature.service_reaches.is_empty() {
            return Err(incomplete());
        }
        None
    } else {
        let mut reaches = Vec::new();
        for &reach_ref in syntax
            .type_references
            .type_reference_handles(signature.service_reaches)
        {
            reaches.push(resolved_service_reach_in_scope(
                declarations,
                files,
                owner_parameters,
                raw_signature_parameters,
                reach_ref,
                &owner.path,
                true,
            )?);
        }
        reaches.sort();
        reaches.dedup();
        Some(reaches)
    };
    if signature.service_reach_is_installation_bound && service_reach.is_none() {
        return Err(incomplete());
    }
    let published_crash = if signature.contract_axes.crashes.is_open() {
        if !super::contracts::requirement_crash_routes(
            declarations,
            files,
            owner_parameters,
            signature,
            &owner.path,
        )?
        .is_empty()
        {
            return Err(incomplete());
        }
        None
    } else {
        Some(super::contracts::requirement_crash_routes(
            declarations,
            files,
            owner_parameters,
            signature,
            &owner.path,
        )?)
    };
    let mut synchronous_invocations = Vec::new();
    for &invoke_ref in syntax
        .type_references
        .type_reference_handles(signature.invokes)
    {
        if let TypeReferenceNode::Named(ident) = syntax.type_references.type_reference(invoke_ref)
            && let Some(position) = parameters
                .iter()
                .position(|param| param.name == ident.as_str(syntax))
        {
            synchronous_invocations.push(PackageReviewSynchronousInvocation::Parameter(
                position as u32,
            ));
        } else {
            synchronous_invocations.push(PackageReviewSynchronousInvocation::Service(
                resolved_service_reach_in_scope(
                    declarations,
                    files,
                    owner_parameters,
                    raw_signature_parameters,
                    invoke_ref,
                    &owner.path,
                    true,
                )?,
            ));
        }
    }
    synchronous_invocations.sort();
    synchronous_invocations.dedup();
    let termination = if signature.terminates_guarantee {
        PackagePolicyTermination::Terminates {
            premises: Vec::new(),
        }
    } else {
        PackagePolicyTermination::NoGuarantee
    };
    let native_callback_parameters = signature
        .native_callback_parameters
        .iter()
        .map(|callback| PackageReviewNativeCallbackParameter {
            name: callback.name.as_str(syntax).to_owned(),
            native_ordinal: callback.native_ordinal,
            binder: callback.binder.as_str(syntax).to_owned(),
        })
        .collect();
    Ok(PackagePolicyTraitRequirement {
        identity,
        spelling: None,
        has_default_realization: signature.default_body.is_some(),
        lifetime_parameter_count: lifetimes.count,
        type_parameters,
        conformance_bounds: Vec::new(),
        parameters,
        native_callback_parameters,
        structural_parameter_positions: Vec::new(),
        return_type,
        contracts: super::contracts::requirement_clauses(
            declarations,
            files,
            owner_parameters,
            signature,
            Some(&owner.path),
        )?,
        published_crash,
        service_reach,
        service_reach_is_installation_bound: signature.service_reach_is_installation_bound,
        synchronous_invocations,
        suspends: signature.suspends,
        blocks: signature.blocks,
        admitted_same_stack_bytes: signature.admitted_same_stack_bytes,
        termination,
        returned_borrow_origins: Vec::new(),
        parameter_qualification_preconditions: Vec::new(),
    })
}

pub(super) fn resolved_public_service_reach(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    reference: TypeReferenceHandle,
    owner_path: &str,
) -> Result<PackageReviewServiceIdentity, Vec<Diagnostic>> {
    resolved_service_reach_in_scope(declarations, files, &[], &[], reference, owner_path, true)
}

pub(super) fn resolved_service_reach_in_scope(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_parameters: &[TypeParameter],
    signature_parameters: &[TypeParameter],
    reference: TypeReferenceHandle,
    owner_path: &str,
    require_public: bool,
) -> Result<PackageReviewServiceIdentity, Vec<Diagnostic>> {
    use application_identity::type_identity::{
        encoding::{CoordinateTag, bare, byte_atom},
        vocabulary::{NameForm, OwnerForm},
    };

    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || unavailable(format!("the service reach of {owner_path}"));
    let generic_arguments = match ast.type_references.type_reference(reference) {
        TypeReferenceNode::Named(_) => None,
        TypeReferenceNode::Generic {
            lifetime_arguments,
            arguments,
            ..
        } if lifetime_arguments.is_empty() => {
            Some(ast.type_references.type_reference_handles(*arguments))
        }
        TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => return Err(incomplete()),
    };
    let symbol = syntax
        .resolved
        .type_symbol(&syntax.dense_index, reference)
        .ok_or_else(incomplete)?;
    let mut matches =
        ast.root_item_handles().iter().copied().filter(|&handle| {
            syntax.resolved.item_symbol(&syntax.dense_index, handle) == Some(symbol)
        });
    let (Some(handle), None) = (matches.next(), matches.next()) else {
        return Err(incomplete());
    };
    let Item::Trait(target) = ast.root_item(handle) else {
        return Err(incomplete());
    };
    let target_type_parameters = ast.items.type_parameters(target.type_parameters);
    if !target.is_boundary || !target.lifetime_parameters.is_empty() {
        return Err(incomplete());
    }
    match generic_arguments {
        None if !target_type_parameters.is_empty() => return Err(incomplete()),
        Some(args) if args.is_empty() || args.len() != target_type_parameters.len() => {
            return Err(incomplete());
        }
        _ => {}
    }
    let file = files
        .file_at(target.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(incomplete)?;
    if require_public && !target.is_public && !file.origin.is_toolchain() {
        return Err(unavailable(format!(
            "private service `{}` in the public reach of `{owner_path}`",
            target.name.as_str(ast)
        )));
    }
    let path = if file.origin.is_toolchain() {
        target.name.as_str(ast).to_owned()
    } else {
        format!(
            "{}::{}",
            file.logical_filename().map_err(unavailable)?,
            target.name.as_str(ast)
        )
    };
    let declaration = nominal_identity_from_parts(
        file,
        &path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let application = if let Some(args) = generic_arguments {
        let mut encoded_args = Vec::with_capacity(args.len());
        let mut regions = TraitRegions {
            names: &[],
            count: 0,
        };
        for &arg_handle in args {
            let encoded = if !owner_parameters.is_empty() || !signature_parameters.is_empty() {
                trait_member_type(
                    declarations,
                    files,
                    owner_parameters,
                    signature_parameters,
                    arg_handle,
                    owner_path,
                    &mut regions,
                    false,
                    0,
                )?
            } else {
                callables::declared_type(declarations, files, arg_handle, Some(owner_path))?
            };
            encoded_args.push(encoded);
        }
        let owner_part = match declaration.owner {
            PackageReviewNominalOwner::Package(package) => {
                byte_atom(OwnerForm::Package, &package.digest())
            }
            PackageReviewNominalOwner::ToolchainSource(_) => bare(OwnerForm::Toolchain),
            PackageReviewNominalOwner::Unresolved => return Err(incomplete()),
        };
        let nominal = compound(
            NameForm::Nominal,
            [owner_part, atom(Label::Path, &declaration.path)],
        );
        let canonical = format!(
            "trait-application({},arguments({}),lifetimes())",
            atom(CoordinateTag::Declaration, &nominal),
            encoded_args.join(",")
        );
        if application_identity::type_identity::validate_trait_application(&canonical).is_err() {
            return Err(incomplete());
        }
        Some(PackageReviewTypeIdentity { canonical })
    } else {
        None
    };
    Ok(PackageReviewServiceIdentity {
        declaration,
        application,
    })
}

pub(super) struct TraitRegions<'a> {
    pub(super) names: &'a [syntax_trees::identifier::Identifier],
    pub(super) count: usize,
}

#[allow(clippy::too_many_arguments)]
pub(super) fn trait_member_type(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    owner_parameters: &[TypeParameter],
    signature_parameters: &[TypeParameter],
    reference: TypeReferenceHandle,
    owner_path: &str,
    regions: &mut TraitRegions<'_>,
    result: bool,
    depth: usize,
) -> Result<String, Vec<Diagnostic>> {
    if depth > 64 {
        return Err(unavailable("a bounded trait requirement type"));
    }
    let syntax = &declarations.syntax.ast;
    let is_param = |name: &str| {
        owner_parameters
            .iter()
            .chain(signature_parameters.iter())
            .any(|parameter| parameter.name.as_str(syntax) == name)
    };
    match syntax.type_references.type_reference(reference) {
        TypeReferenceNode::Named(name) if is_param(name.as_str(syntax)) => Ok(compound(
            TypeForm::Named,
            [atom(Label::Name, name.as_str(syntax))],
        )),
        TypeReferenceNode::Reference {
            access,
            referee,
            lifetime,
        } => {
            let ordinal = match lifetime {
                Some(name) => regions
                    .names
                    .iter()
                    .position(|declared| declared.as_str(syntax) == name.as_str(syntax))
                    .ok_or_else(|| unavailable("a declared requirement lifetime"))?,
                None if !result => {
                    let ordinal = regions.count;
                    regions.count += 1;
                    ordinal
                }
                None if regions.count == 1 => 0,
                None => {
                    return Err(unavailable(
                        "a unique input lifetime for the returned requirement borrow",
                    ));
                }
            };
            let form = match access {
                language_core::ReferenceAccess::Mutable => TypeForm::MutableReference,
                language_core::ReferenceAccess::WriteOnly => TypeForm::WriteOnlyReference,
                language_core::ReferenceAccess::Shared => TypeForm::Reference,
            };
            Ok(compound(
                form,
                [
                    trait_member_type(
                        declarations,
                        files,
                        owner_parameters,
                        signature_parameters,
                        *referee,
                        owner_path,
                        regions,
                        result,
                        depth + 1,
                    )?,
                    schema_region(ordinal),
                ],
            ))
        }
        TypeReferenceNode::Slice { element_type } => Ok(compound(
            TypeForm::Slice,
            [trait_member_type(
                declarations,
                files,
                owner_parameters,
                signature_parameters,
                *element_type,
                owner_path,
                regions,
                result,
                depth + 1,
            )?],
        )),
        TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::Literal(length),
        } => Ok(compound(
            TypeForm::Array,
            [
                trait_member_type(
                    declarations,
                    files,
                    owner_parameters,
                    signature_parameters,
                    *element_type,
                    owner_path,
                    regions,
                    result,
                    depth + 1,
                )?,
                atom(ArrayLengthForm::Literal, &length.to_string()),
            ],
        )),
        TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::ConstParameter(name),
        } if is_param(name.as_str(syntax)) => Ok(compound(
            TypeForm::Array,
            [
                trait_member_type(
                    declarations,
                    files,
                    owner_parameters,
                    signature_parameters,
                    *element_type,
                    owner_path,
                    regions,
                    result,
                    depth + 1,
                )?,
                atom(ArrayLengthForm::ConstParameter, name.as_str(syntax)),
            ],
        )),
        TypeReferenceNode::FixedArray {
            element_type,
            length: syntax_trees::types::FixedArrayLength::Expression(expr_ref),
        } => {
            let TypeReferenceNode::ConstExpression(expr) =
                syntax.type_references.type_reference(*expr_ref)
            else {
                return Err(unavailable("the checked array extent"));
            };
            let mut combined =
                Vec::with_capacity(owner_parameters.len() + signature_parameters.len());
            combined.extend_from_slice(owner_parameters);
            combined.extend_from_slice(signature_parameters);
            let encoded = super::extent::extent_expression(declarations, files, &combined, *expr)?;
            Ok(compound(
                TypeForm::Array,
                [
                    trait_member_type(
                        declarations,
                        files,
                        owner_parameters,
                        signature_parameters,
                        *element_type,
                        owner_path,
                        regions,
                        result,
                        depth + 1,
                    )?,
                    compound(ArrayLengthForm::ConstExpression, [encoded]),
                ],
            ))
        }
        TypeReferenceNode::Generic {
            lifetime_arguments, ..
        } if lifetime_arguments.is_empty()
            && (!owner_parameters.is_empty() || !signature_parameters.is_empty()) =>
        {
            let mut combined =
                Vec::with_capacity(owner_parameters.len() + signature_parameters.len());
            combined.extend_from_slice(owner_parameters);
            combined.extend_from_slice(signature_parameters);
            super::extent::open_type(declarations, files, &combined, owner_path, reference, depth)
                .or_else(|_| {
                    callables::declared_type(declarations, files, reference, Some(owner_path))
                })
        }
        TypeReferenceNode::Named(_) => {
            if let Some(symbol) = declarations
                .syntax
                .resolved
                .type_symbol(&declarations.syntax.dense_index, reference)
                && let Some(handle) = syntax.root_item_handles().iter().copied().find(|&handle| {
                    declarations
                        .syntax
                        .resolved
                        .item_symbol(&declarations.syntax.dense_index, handle)
                        == Some(symbol)
                })
                && let syntax_trees::item::Item::Data(data) = syntax.root_item(handle)
                && data.generic_instance.is_none()
                && !data.lifetime_parameters.is_empty()
                && syntax
                    .items
                    .type_parameters(data.type_parameters)
                    .is_empty()
            {
                let file = files
                    .file_at(data.name.source_span())
                    .filter(|file| files.source_is_selected(file.source_id))
                    .ok_or_else(|| unavailable("the checked nominal type source"))?;
                if !data.is_public && !file.origin.is_toolchain() {
                    return Err(unavailable(format!(
                        "private declaration `{}` in the public type of `{owner_path}`",
                        data.name.as_str(syntax)
                    )));
                }
                let nominal =
                    callables::declared_type(declarations, files, reference, Some(owner_path))?;
                let mut parts = Vec::with_capacity(1 + data.lifetime_parameters.len());
                // Extract the inner `name(...)` payload from `named(name(...))` if present,
                // otherwise pass the nominal identity directly inside `generic(name(...), ...)`.
                let inner_name = nominal
                    .strip_prefix("named(name(")
                    .and_then(|rest| rest.strip_suffix("))"));
                if let Some(inner_name) = inner_name {
                    parts.push(format!("name({inner_name})"));
                } else {
                    parts.push(atom(Label::Name, &nominal));
                }
                for _ in &data.lifetime_parameters {
                    let ordinal = if !result {
                        let ordinal = regions.count;
                        regions.count += 1;
                        ordinal
                    } else if regions.count == 1 {
                        0
                    } else {
                        let ordinal = regions.count;
                        regions.count += 1;
                        ordinal
                    };
                    parts.push(schema_region(ordinal));
                }
                return Ok(compound(TypeForm::Generic, parts));
            }
            callables::declared_type(declarations, files, reference, Some(owner_path))
        }
        TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Generic { .. }
        | TypeReferenceNode::StaticSelection(_)
        | TypeReferenceNode::ConstructorCarrier(_)
        | TypeReferenceNode::Callable { .. }
        | TypeReferenceNode::ConstExpression(_)
        | TypeReferenceNode::SomeOpening(_)
        | TypeReferenceNode::Unit => {
            callables::declared_type(declarations, files, reference, Some(owner_path))
        }
    }
}

/// Retain a public non-boundary, non-opaque conformance (such as `FixedLayout`
/// or a public ordinary trait conformance). Boundary providers require provider
/// review and remain fail-closed here.
pub(super) fn public_conformance_shape(
    declarations: &PackageDeclarations,
    files: &SourceMap,
    module: &terminal_psi::TerminalModule,
    handle: syntax_trees::item::ItemHandle,
    identity: PackageReviewNominalIdentity,
    witness: &ConformanceItem,
    mut check_helper: impl FnMut(
        &terminal_psi::TerminalModule,
        semantic_vocabulary::MachineId,
    ) -> Result<(), Vec<Diagnostic>>,
) -> Result<PackagePolicyConformanceShape, Vec<Diagnostic>> {
    let syntax = &declarations.syntax;
    let ast = &syntax.ast;
    let incomplete = || unavailable(format!("the complete conformance of {}", identity.path));
    if !witness.is_public
        || witness.alias.is_none()
        || !witness.lifetime_parameters.is_empty()
        || !witness.trait_lifetime_arguments.is_empty()
    {
        return Err(incomplete());
    }
    let raw_witness_parameters = ast.items.type_parameters(witness.type_parameters);
    let mut type_parameters = Vec::with_capacity(raw_witness_parameters.len());
    for parameter in raw_witness_parameters {
        let kind = match parameter.kind {
            TypeParameterKind::Type => PackagePolicyTypeParameterKind::Type,
            TypeParameterKind::Const { type_reference } => {
                let canonical = callables::declared_type(
                    declarations,
                    files,
                    type_reference,
                    Some(&identity.path),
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
    let (witness_symbol, trait_symbol) = syntax
        .resolved
        .static_conformance_argument(witness.trait_name.source_span())
        .ok_or_else(|| unavailable("the checked conformance target"))?;
    if syntax.resolved.item_symbol(&syntax.dense_index, handle) != Some(witness_symbol) {
        return Err(incomplete());
    }
    let mut matches = ast
        .root_item_handles()
        .iter()
        .copied()
        .filter(|&candidate| {
            syntax.resolved.item_symbol(&syntax.dense_index, candidate) == Some(trait_symbol)
        });
    let (Some(trait_handle), None) = (matches.next(), matches.next()) else {
        return Err(unavailable("one resolved conformance trait"));
    };
    let Item::Trait(schema) = ast.root_item(trait_handle) else {
        return Err(unavailable("the conformance trait"));
    };
    let trait_file = files
        .file_at(schema.name.source_span())
        .filter(|file| files.source_is_selected(file.source_id))
        .ok_or_else(|| unavailable("the checked conformance trait source"))?;
    if !schema.is_public && !trait_file.origin.is_toolchain() {
        return Err(incomplete());
    }
    let members = ast.items.conformance_members(witness.members);
    // Marker conformances (such as `FixedLayout`) have no members and therefore no
    // `indexed_helpers` entry; populated conformances must verify every specialized body.
    if !members.is_empty() {
        if !members
            .iter()
            .all(|member| matches!(member, ConformanceMember::Machine(_)))
        {
            return Err(incomplete());
        }
        let helper = declarations
            .indexed_helpers
            .iter()
            .find(|helper| helper.symbol == witness_symbol.raw())
            .ok_or_else(incomplete)?;
        for &instance in &helper.instances {
            check_helper(module, instance)?;
        }
    }
    let trait_path = format!(
        "{}::{}",
        trait_file.logical_filename().map_err(unavailable)?,
        schema.name.as_str(ast)
    );
    let trait_identity = nominal_identity_from_parts(
        trait_file,
        &trait_path,
        files.toolchain_source_identities().map_err(unavailable)?,
    )?;
    let arguments = ast
        .type_references
        .type_reference_handles(witness.trait_arguments)
        .iter()
        .map(|&reference| {
            let canonical = if raw_witness_parameters.is_empty() {
                callables::declared_type(declarations, files, reference, Some(&identity.path))?
            } else {
                super::extent::open_type(
                    declarations,
                    files,
                    raw_witness_parameters,
                    &identity.path,
                    reference,
                    0,
                )?
            };
            Ok(PackageReviewTypeIdentity { canonical })
        })
        .collect::<Result<Vec<_>, Vec<Diagnostic>>>()?;
    if arguments.len() != ast.items.type_parameters(schema.type_parameters).len() {
        return Err(incomplete());
    }
    let mut requirements = Vec::new();
    for &signature_handle in ast.items.state_signatures(schema.machines) {
        let signature = ast.items.state_signature(signature_handle);
        let mut req_identity = trait_identity.clone();
        req_identity.path.push_str("::");
        req_identity.path.push_str(signature.name.as_str(ast));
        requirements.push(PackageReviewEvidenceRequirement {
            declaring_trait: trait_identity.clone(),
            declaring_trait_lifetime_arguments: Vec::new(),
            declaring_trait_arguments: arguments.clone(),
            requirement: req_identity,
        });
    }
    requirements.sort();
    Ok(PackagePolicyConformanceShape {
        identity,
        lifetime_parameter_count: 0,
        type_parameters,
        interface: PackageReviewEvidenceInterface {
            trait_identity,
            lifetime_arguments: Vec::new(),
            arguments,
            requirements,
        },
    })
}
