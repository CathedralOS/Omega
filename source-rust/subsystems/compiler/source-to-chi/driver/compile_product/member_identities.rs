// We encode closed Product declarations (boundary trait parameters, data fields,
// review types, and opaque representation applications) in the canonical byte
// and string vocabulary shared with package handoff and native binding
// consumers. Every declaration gets two distinct encodings: a declaration
// identity anchored to its source file's package digest (or toolchain origin
// prefix) plus logical path, and an application identity that captures the
// overload's nominal path, parameter mutability/constness/types, and result
// dispatch. The `member_types` submodule handles recursive closed-type encoding
// so occurrence-level qualifiers, elided regions, and domain memberships survive
// past Stage 03 carrier erasure.

// Scope boundary: we only encode closed declarations whose opaque carrier types
// stay within the recursion limit. Open generic declarations are refused
// fail-closed here.

mod member_types;

use crate::source_inputs::SourceMap;
use application_identity::type_identity::{
    encoding::{CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound},
    normalized_result_dispatch, package_declaration_identity,
    vocabulary::{Label, NameForm, OwnerForm, TypeForm},
};
use member_types::{Qualification, member_type};
use prepared_typed_trees_to_lowered_program::side_table_lowering::declaration_identities::{
    declaration_identity, source_path,
};
use source_admission::SourceOrigin;
use source_text::SourceSpan;
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::item::{
    DataDefinition, DataField, DataVariant, StateParameterNode, StateSignature, TraitDefinition,
};
use syntax_trees::types::TypeReferenceNode;

fn nominal_name(
    files: &SourceMap,
    declared_at: SourceSpan,
    local: &str,
    exact_toolchain: bool,
) -> Result<String, String> {
    let (source, path) = source_path(files, declared_at, local)?;
    let owner = match source.package_identity {
        Some(package) => byte_atom(OwnerForm::Package, &package.digest()),
        None if source.origin.is_toolchain() && exact_toolchain => {
            let digest = files.toolchain_source_identity_digest(source.source_id)?;
            byte_atom(OwnerForm::ToolchainSource, &digest)
        }
        None if source.origin.is_toolchain() => bare(OwnerForm::Toolchain),
        None => return Err("selected type has no package identity".into()),
    };
    Ok(compound(
        NameForm::Nominal,
        [owner, atom(Label::Path, &path)],
    ))
}

pub(super) struct ParameterIdentities {
    pub requirement_identity: Vec<u8>, // Source-anchored declaration identity of the owning requirement.
    pub requirement_application: Vec<u8>, // Overload-identifying callable coordinate (path, params, result dispatch).
    pub parameter_identity: Vec<u8>, // Source-anchored declaration identity of the selected formal.
    pub qualified_type: Vec<u8>, // Package-qualified closed type encoding of the selected formal.
}

pub(super) fn parameter_identities(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    owner: &TraitDefinition,
    signature: &StateSignature,
    selected: &StateParameterNode,
) -> Result<ParameterIdentities, String> {
    let syntax = &program.ast;
    // Result domains participate in dispatch (including behind borrowed returns
    // and type aliases). Encode outer reference/constrained/named/generic result
    // types with canonical package-qualified domain normalization so reflection
    // and native-binding coordinates match package review exactly.
    let mut result = signature.return_type;
    let mut result_dispatch = String::new();
    while result.is_valid() {
        match syntax.type_references.type_reference(result) {
            TypeReferenceNode::Reference { referee, .. } => result = *referee,
            TypeReferenceNode::Constrained { .. }
            | TypeReferenceNode::Named(_)
            | TypeReferenceNode::Generic { .. } => {
                let encoded_result = member_type(
                    program,
                    files,
                    signature.return_type,
                    Qualification::PackageQualified,
                    false,
                )?;
                result_dispatch = normalized_result_dispatch(Some(&encoded_result));
                break;
            }
            _ => break,
        }
    }
    let local = format!(
        "{}::{}",
        owner.name.as_str(syntax),
        signature.name.as_str(syntax)
    );
    let span = signature.name.source_span();
    let (source, path) = source_path(files, span, &local)?;
    let mut parts = Vec::new();
    for &handle in syntax.items.state_parameters(signature.parameters) {
        let formal = syntax.items.state_parameter(handle);
        parts.push(compound(
            CoordinateTag::Parameter,
            [
                atom(
                    CoordinateTag::Mutable,
                    if formal.is_mutable { "yes" } else { "no" },
                ),
                atom(
                    CoordinateTag::Const,
                    if formal.is_const { "yes" } else { "no" },
                ),
                member_type(
                    program,
                    files,
                    formal.type_reference,
                    Qualification::Ordinary,
                    false,
                )?,
            ],
        ));
    }
    let application = compound(
        CoordinateTag::NamedCallable,
        [
            atom(
                CoordinateTag::Path,
                &nominal_name(files, span, &local, false)?,
            ),
            atom(CoordinateTag::Parameters, &parts.join(",")),
            atom(CoordinateTag::ResultDispatch, &result_dispatch),
        ],
    );
    let requirement = callable_declaration_path(&path, &application);
    let parameter = format!("{path}::{}", selected.name.as_str(syntax));
    Ok(ParameterIdentities {
        requirement_identity: declaration_identity(source, &requirement)?.into_bytes(),
        requirement_application: application.into_bytes(),
        parameter_identity: declaration_identity(source, &parameter)?.into_bytes(),
        qualified_type: member_type(
            program,
            files,
            selected.type_reference,
            Qualification::PackageQualified,
            false,
        )?
        .into_bytes(),
    })
}

pub(super) struct FieldIdentities {
    pub owner_identity: Vec<u8>, // Source-anchored declaration identity of the owning data record.
    pub owner_application: Vec<u8>, // Nominal type form of the owning data record.
    pub member_identity: Vec<u8>, // Source-anchored declaration identity of the selected field.
    pub qualified_type: Vec<u8>, // Package-qualified closed type encoding of the selected field.
}

pub(super) struct CaseIdentities {
    pub owner_identity: Vec<u8>,
    pub owner_application: Vec<u8>,
    pub member_identity: Vec<u8>,
}

pub(super) fn encode_nominal_type(
    files: &SourceMap,
    declared_at: SourceSpan,
    local: &str,
) -> Result<String, String> {
    let nominal = nominal_name(files, declared_at, local, false)?;
    Ok(compound(TypeForm::Named, [atom(Label::Name, &nominal)]))
}

pub(super) fn applied_owner_application(
    files: &SourceMap,
    owner_span: SourceSpan,
    owner_name: &str,
    applied_lifetimes: &[Box<str>],
    applied_types: &[Box<str>],
) -> Result<Vec<u8>, String> {
    let nominal = nominal_name(files, owner_span, owner_name, false)?;
    if applied_lifetimes.is_empty() && applied_types.is_empty() {
        return Ok(compound(TypeForm::Named, [atom(Label::Name, &nominal)]).into_bytes());
    }
    let mut parts = vec![atom(Label::Name, &nominal)];
    if !applied_lifetimes.is_empty() {
        parts.push(atom(
            Label::Encoding,
            &format!("regions({})", applied_lifetimes.join(",")),
        ));
    }
    if !applied_types.is_empty() {
        parts.push(atom(
            Label::Encoding,
            &format!("args({})", applied_types.join(",")),
        ));
    }
    Ok(compound(TypeForm::Named, parts).into_bytes())
}

pub(super) fn case_identities(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    owner: &DataDefinition,
    variant: &DataVariant,
    applied_lifetimes: &[Box<str>],
    applied_types: &[Box<str>],
) -> Result<CaseIdentities, String> {
    let name = owner.name.as_str(&program.ast);
    let span = owner.name.source_span();
    let (source, path) = source_path(files, span, name)?;
    let member = format!("{path}::{}", variant.name.as_str(&program.ast));
    Ok(CaseIdentities {
        owner_identity: declaration_identity(source, &path)?.into_bytes(),
        owner_application: applied_owner_application(
            files,
            span,
            name,
            applied_lifetimes,
            applied_types,
        )?,
        member_identity: declaration_identity(source, &member)?.into_bytes(),
    })
}

pub(super) fn field_identities(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    owner: &DataDefinition,
    variant: Option<&DataVariant>,
    field: &DataField,
    applied_lifetimes: &[Box<str>],
    applied_types: &[Box<str>],
    substituted_type: Option<Box<str>>,
) -> Result<FieldIdentities, String> {
    let name = owner.name.as_str(&program.ast);
    let span = owner.name.source_span();
    let (source, path) = source_path(files, span, name)?;
    let member = match variant {
        Some(variant) => format!(
            "{path}::{}::{}",
            variant.name.as_str(&program.ast),
            field.name.as_str(&program.ast)
        ),
        None => format!("{path}::{}", field.name.as_str(&program.ast)),
    };
    let mut qualified_type = match substituted_type {
        Some(encoded) => encoded.into_string(),
        None => member_type(
            program,
            files,
            field.type_reference,
            Qualification::PackageQualified,
            false,
        )?,
    };
    if !applied_lifetimes.is_empty()
        && let syntax_trees::types::TypeReferenceNode::Reference {
            lifetime: Some(lt), ..
        } = program
            .ast
            .type_references
            .type_reference(field.type_reference)
    {
        let lt_name = lt.as_str(&program.ast).trim_start_matches('\'');
        if let Some(lt_index) = owner
            .lifetime_parameters
            .iter()
            .position(|param| param.as_str(&program.ast).trim_start_matches('\'') == lt_name)
            && let Some(applied) = applied_lifetimes.get(lt_index)
        {
            qualified_type = format!("{qualified_type}@[{applied}]");
        }
    }
    Ok(FieldIdentities {
        owner_identity: declaration_identity(source, &path)?.into_bytes(),
        owner_application: applied_owner_application(
            files,
            span,
            name,
            applied_lifetimes,
            applied_types,
        )?,
        member_identity: declaration_identity(source, &member)?.into_bytes(),
        qualified_type: qualified_type.into_bytes(),
    })
}

pub(super) fn review_type(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> Result<String, String> {
    member_type(
        program,
        files,
        reference,
        Qualification::PackageQualified,
        true,
    )
}

pub(super) fn authenticated_layout_subject(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    carrier: typed_trees::side_table::TypeId,
) -> Option<typed_trees::side_table::TypeId> {
    member_types::authenticated_layout_subject(program, files, carrier)
}

// Unlike `declaration_identity`, opaque representation commitments can also
// describe unnamed user-package declarations, so we fall back to `"user::..."`
// instead of refusing when `package_identity` is `None`.
fn opaque_declaration_identity(
    files: &SourceMap,
    declared_at: SourceSpan,
    local: &str,
) -> Result<String, String> {
    let (source, path) = source_path(files, declared_at, local)?;
    if let Some(package) = source.package_identity {
        return Ok(package_declaration_identity(package, &path));
    }
    let prefix = match source.origin {
        SourceOrigin::Toolchain => "toolchain",
        SourceOrigin::ToolchainContract => "toolchain-contract",
        SourceOrigin::ToolchainLibrary => "toolchain-library",
        SourceOrigin::User => "user",
    };
    Ok(format!("{prefix}::{path}"))
}

fn find_root_item_by_symbol(
    program: &TypedSyntaxProgram,
    symbol: symbol_resolved_trees::side_table::SymbolId,
) -> Option<&syntax_trees::item::Item> {
    program
        .ast
        .root_item_handles()
        .iter()
        .copied()
        .find(|&handle| program.resolved.item_symbol(&program.dense_index, handle) == Some(symbol))
        .map(|handle| program.ast.root_item(handle))
}

fn canonical_opaque_type_identity(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> Result<String, String> {
    use syntax_trees::types::TypeReferenceHandle;
    enum Part {
        Type(TypeReferenceHandle),
        Finish,
        Text(&'static str),
        Length(Box<str>),
    }
    let syntax = &program.ast;
    let types = &syntax.type_references;
    let mut active = Vec::new();
    let mut result = String::new();
    let mut pending = vec![Part::Type(reference)];
    while let Some(part) = pending.pop() {
        let reference = match part {
            Part::Finish => {
                active.pop();
                continue;
            }
            Part::Text(text) => {
                result.push_str(text);
                continue;
            }
            Part::Length(length) => {
                result.push_str("; ");
                result.push_str(&length);
                result.push(']');
                continue;
            }
            Part::Type(reference) => reference,
        };
        let index = program
            .dense_index
            .type_reference_slot(reference)
            .ok_or("opaque carrier lost its type reference")?;
        if active.contains(&index) {
            return Err("cyclic opaque carrier type reference".into());
        }
        active.push(index);
        pending.push(Part::Finish);
        let node = types.type_reference(reference);
        match node {
            TypeReferenceNode::Named(name)
            | TypeReferenceNode::Generic {
                base_name: name, ..
            } => {
                if let Some(symbol) = program
                    .resolved
                    .type_symbol(&program.dense_index, reference)
                    && let Some(syntax_trees::item::Item::Data(data)) =
                        find_root_item_by_symbol(program, symbol)
                {
                    result.push_str(&opaque_declaration_identity(
                        files,
                        data.name.source_span(),
                        data.name.as_str(syntax),
                    )?);
                } else {
                    result.push_str(name.as_str(syntax));
                }
                if let TypeReferenceNode::Generic { arguments, .. } = node {
                    let arguments = types.type_reference_handles(*arguments);
                    if !arguments.is_empty() {
                        result.push('<');
                        pending.push(Part::Text(">"));
                        for (arg_index, &arg) in arguments.iter().enumerate().rev() {
                            pending.push(Part::Type(arg));
                            if arg_index != 0 {
                                pending.push(Part::Text(", "));
                            }
                        }
                    }
                }
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                result.push('[');
                pending.push(Part::Length(length.display_name(syntax).into_boxed_str()));
                pending.push(Part::Type(*element_type));
            }
            TypeReferenceNode::Constrained { base_type, .. } => {
                pending.push(Part::Type(*base_type))
            }
            _ => return Err("opaque carrier has an unsupported type reference form".into()),
        }
    }
    Ok(result)
}

pub(crate) fn opaque_representation_application(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    selection: &super::policy::declaration_lookup::SideTableOpaqueRepresentationSelection,
) -> Result<application_identity::opaque_representations::SelectedOpaqueApplication, String> {
    use application_identity::conformance_identity::{
        ConformanceIdentityDescription, source_identity_commitments,
    };
    use application_identity::opaque_representations::{
        OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION, OpaqueRepresentationApplicationOrigin,
        OpaqueRepresentationCopyDisposition, OpaqueRepresentationLifecycleDisposition,
        SelectedOpaqueApplication, selected_application_commitment,
    };
    let syntax = &program.ast;
    let Some(syntax_trees::item::Item::Data(opaque_data)) =
        find_root_item_by_symbol(program, selection.opaque_symbol)
    else {
        return Err("selected opaque representation lost its opaque data declaration".into());
    };
    let opaque_identity = opaque_declaration_identity(
        files,
        opaque_data.name.source_span(),
        opaque_data.name.as_str(syntax),
    )?;
    let witness = selection.witness;
    let carrier_identity =
        canonical_opaque_type_identity(program, files, witness.carrier_type_reference)?;
    let Some(syntax_trees::item::Item::Conformance(conformance)) =
        find_root_item_by_symbol(program, witness.conformance_symbol)
    else {
        return Err("selected opaque representation lost its conformance declaration".into());
    };
    let alias = conformance
        .alias
        .as_ref()
        .ok_or("selected opaque representation conformance lost its alias")?;
    let conformance_identity =
        opaque_declaration_identity(files, alias.source_span(), alias.as_str(syntax))?;
    let Some(syntax_trees::item::Item::Trait(trait_def)) =
        find_root_item_by_symbol(program, witness.trait_symbol)
    else {
        return Err("selected opaque representation lost its trait declaration".into());
    };
    let trait_identity = opaque_declaration_identity(
        files,
        trait_def.name.source_span(),
        trait_def.name.as_str(syntax),
    )?;
    let trait_arguments = [opaque_identity.as_str(), carrier_identity.as_str()];
    let description = ConformanceIdentityDescription {
        declaration: &conformance_identity,
        trait_name: &trait_identity,
        lifetime_arguments: &[],
        type_arguments: &[],
        trait_lifetime_arguments: &[],
        trait_arguments: &trait_arguments,
        const_arguments: Vec::new(),
        machine_arguments: Vec::new(),
        machine_operands: Vec::new(),
        rows: Vec::new(),
    };
    let identity_encoding = description.encoded_bytes();
    let (application_report_fingerprint, conformance_application_commitment) =
        source_identity_commitments(&identity_encoding);
    let lifecycle = OpaqueRepresentationLifecycleDisposition::Inert;
    let copy_disposition = match selection.copy {
        crate::OpaqueRepresentationCopyDisposition::CheckedSemanticCopy => {
            OpaqueRepresentationCopyDisposition::CheckedSemanticCopy
        }
        crate::OpaqueRepresentationCopyDisposition::PlacementOnly => {
            OpaqueRepresentationCopyDisposition::PlacementOnly
        }
    };
    let origin = OpaqueRepresentationApplicationOrigin::NamedConformance;
    let commitment = selected_application_commitment(
        conformance_application_commitment,
        lifecycle,
        copy_disposition,
        origin,
    );
    Ok(SelectedOpaqueApplication {
        opaque_identity: opaque_identity.into(),
        carrier_identity: carrier_identity.into(),
        conformance_identity: conformance_identity.into(),
        application_report_fingerprint,
        conformance_application_commitment,
        identity_encoding,
        schema_version: OPAQUE_REPRESENTATION_APPLICATION_SCHEMA_VERSION,
        origin,
        lifecycle,
        copy_disposition,
        selected_application_commitment: commitment,
    })
}
