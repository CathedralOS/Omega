//! Encode closed Product declarations in the same vocabulary as the package
//! and native binding consumers. The application identifies an overload,
//! while the declaration additionally binds that overload to its source.
mod member_types;

use crate::source_inputs::SourceMap;
use application_identity::type_identity::{
    encoding::{CoordinateTag, atom, bare, byte_atom, callable_declaration_path, compound},
    package_declaration_identity,
    vocabulary::{Label, NameForm, OwnerForm, TypeForm},
};
use language_core::bundled_files::BundledFile;
use member_types::{Qualification, member_type};
use source_admission::{SourceFile, SourceOrigin};
use source_text::SourceSpan;
use symbol_resolved_trees_to_typed_trees::TypedSyntaxProgram;
use syntax_trees::item::{
    DataDefinition, DataField, StateParameterNode, StateSignature, TraitDefinition,
};
use syntax_trees::types::TypeReferenceNode;

fn source_path<'map>(
    files: &'map SourceMap,
    declared_at: SourceSpan,
    local: &str,
) -> Result<(&'map SourceFile, String), String> {
    let source = files
        .file_at(declared_at)
        .filter(|source| files.source_is_selected(source.source_id))
        .ok_or("member identity lost its selected declaration file")?;
    let path = match source_symbol_table::source_symbols::recognize_bundled_core_file(source) {
        Some(BundledFile::CoreX86_64) => format!("x86_64::{local}"),
        Some(BundledFile::CoreAarch64) => format!("aarch64::{local}"),
        _ if matches!(
            source.origin,
            SourceOrigin::Toolchain | SourceOrigin::ToolchainContract
        ) =>
        {
            local.to_owned()
        }
        _ => {
            let name = files
                .logical_filename(source.source_id)
                .ok_or("member identity lost its logical filename")??;
            format!("{name}::{local}")
        }
    };
    Ok((source, path))
}

fn nominal_name(files: &SourceMap, declared_at: SourceSpan, local: &str) -> Result<String, String> {
    let (source, path) = source_path(files, declared_at, local)?;
    let owner = match source.package_identity {
        Some(package) => byte_atom(OwnerForm::Package, &package.digest()),
        None if source.origin.is_toolchain() => bare(OwnerForm::Toolchain),
        None => return Err("selected type has no package identity".into()),
    };
    Ok(compound(
        NameForm::Nominal,
        [owner, atom(Label::Path, &path)],
    ))
}

fn declaration_identity(source: &SourceFile, path: &str) -> Result<String, String> {
    if let Some(package) = source.package_identity {
        return Ok(package_declaration_identity(package, path));
    }
    let prefix = match source.origin {
        SourceOrigin::Toolchain => "toolchain",
        SourceOrigin::ToolchainContract => "toolchain-contract",
        SourceOrigin::ToolchainLibrary => "toolchain-library",
        SourceOrigin::User => return Err("selected declaration has no package identity".into()),
    };
    Ok(format!("{prefix}::{path}"))
}

pub(super) struct ParameterIdentities {
    pub requirement_identity: Vec<u8>,
    pub requirement_application: Vec<u8>,
    pub parameter_identity: Vec<u8>,
    pub qualified_type: Vec<u8>,
}

pub(super) fn parameter_identities(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    owner: &TraitDefinition,
    signature: &StateSignature,
    selected: &StateParameterNode,
) -> Result<ParameterIdentities, String> {
    let syntax = &program.ast;
    // Result domains participate in dispatch. Refuse them until their
    // normalized terms are available, even under a borrowed return.
    let mut result = signature.return_type;
    while result.is_valid() {
        match syntax.type_references.type_reference(result) {
            TypeReferenceNode::Reference { referee, .. } => result = *referee,
            TypeReferenceNode::Constrained { .. } => {
                return Err("member description requires a normalized result dispatch set".into());
            }
            TypeReferenceNode::Named(_) | TypeReferenceNode::Generic { .. } => {
                // An alias can hide a constrained return. Only encode an empty
                // result dispatch when the expansion also has no qualifiers.
                member_type(program, files, result, Qualification::Ordinary)?;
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
                )?,
            ],
        ));
    }
    let application = compound(
        CoordinateTag::NamedCallable,
        [
            atom(CoordinateTag::Path, &nominal_name(files, span, &local)?),
            atom(CoordinateTag::Parameters, &parts.join(",")),
            atom(CoordinateTag::ResultDispatch, ""),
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
        )?
        .into_bytes(),
    })
}

pub(super) struct FieldIdentities {
    pub owner_identity: Vec<u8>,
    pub owner_application: Vec<u8>,
    pub member_identity: Vec<u8>,
    pub qualified_type: Vec<u8>,
}

pub(super) fn field_identities(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    owner: &DataDefinition,
    field: &DataField,
) -> Result<FieldIdentities, String> {
    let name = owner.name.as_str(&program.ast);
    let span = owner.name.source_span();
    let (source, path) = source_path(files, span, name)?;
    let nominal = nominal_name(files, span, name)?;
    let member = format!("{path}::{}", field.name.as_str(&program.ast));
    Ok(FieldIdentities {
        owner_identity: declaration_identity(source, &path)?.into_bytes(),
        owner_application: compound(TypeForm::Named, [atom(Label::Name, &nominal)]).into_bytes(),
        member_identity: declaration_identity(source, &member)?.into_bytes(),
        qualified_type: member_type(
            program,
            files,
            field.type_reference,
            Qualification::PackageQualified,
        )?
        .into_bytes(),
    })
}

pub(super) fn review_type(
    program: &TypedSyntaxProgram,
    files: &SourceMap,
    reference: syntax_trees::types::TypeReferenceHandle,
) -> Result<String, String> {
    member_type(program, files, reference, Qualification::PackageQualified)
}
