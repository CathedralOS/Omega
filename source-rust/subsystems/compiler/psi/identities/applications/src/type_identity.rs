// We canonicalize, validate, and query structural, nominal, callable, and
// trait-application identities across Psi. Every canonical identity is an
// escaped `tag(arg,...)` string parsed single-pass by `framing::Reader`,
// `grammar`, and `index` into `TypeIdentityPackageOwnerVisitor` callbacks
// without allocating an intermediate AST.
//
// Consumers choose how strict the walk is through their visitor and reader
// flags: portable validators use the default `TypeIdentityPackageOwnerVisitor`
// methods, which refuse unpinned `toolchain-owner` names and application-scope
// regions (`region(...)`, `elided-region`, `unresolved-region`). Single-
// compilation checks use `DeclarationIdentitySyntax`, which enforces syntax
// and a 128-level recursion cap while optionally admitting schema binder
// regions (`signature_regions`) or rejecting unpinned toolchain owners
// (`require_exact_owners`). Two projection passes ride on the same grammar
// walk: `exact_type_describes` rewrites `toolchain-source-owner(...)` to
// `toolchain-owner` to compare an exact type against a declared one, and
// `schema_carrier_region_count` erases `region(owner(schema),ordinal(N))`
// arguments (rewriting region-only `generic(...)` back to `named(...)`) to
// compare a declaration schema against its erased runtime carrier.
//
// This module owns framing, grammar validation, owner-digest shape checks, and
// structural/ABI identity correspondence. It does not resolve symbols, check
// package digests against a loaded package graph, or verify runtime parameter
// types inside `closed_callable_matches` — callers enforce those through their
// own visitor hooks and ABI/declaration validators.
//
// Tests live in `exact_type_tests.rs`, `nominal_operand_tests.rs`,
// `signature_region_tests.rs`, `callable_display/tests.rs`,
// `package_applications/tests.rs`, and `src/tests/type_identity_vocabulary.rs`.

pub mod package_applications;

/// Encodes a built-in compiler type name from its atom string.
pub fn compiler_type_name(atom: &str) -> String {
    use vocabulary::{Label, NameForm, Spelled};
    let form_tag = NameForm::CompilerType.spelling();
    let atom_tag = Label::Atom.spelling();
    let atom_escaped_len = encoding::escaped_len(atom);
    let mut output = String::with_capacity(form_tag.len() + atom_tag.len() + atom_escaped_len + 4);
    output.push_str(form_tag);
    output.push('(');
    encoding::push_framed_atom_with_len(&mut output, atom_tag, atom, atom_escaped_len);
    output.push(')');
    output
}

/// Encodes the full named type identity for a built-in compiler atom.
pub fn compiler_type_identity(atom: &str) -> String {
    use vocabulary::{Label, NameForm, Spelled, TypeForm};
    let named_tag = TypeForm::Named.spelling();
    let name_tag = Label::Name.spelling();
    let form_tag = NameForm::CompilerType.spelling();
    let atom_tag = Label::Atom.spelling();
    // Each special byte in `atom` is escaped once for `atom(...)` and again
    // for the outer `name(...)`, expanding 1 byte into `\\\` + byte (+3 bytes).
    let special_count = encoding::escaped_len(atom) - atom.len();
    let capacity = named_tag.len()
        + name_tag.len()
        + form_tag.len()
        + atom_tag.len()
        + atom.len()
        + special_count * 3
        + 12;
    let mut output = String::with_capacity(capacity);
    output.push_str(named_tag);
    output.push('(');
    output.push_str(name_tag);
    output.push('(');
    output.push_str(form_tag);
    output.push_str("\\(");
    output.push_str(atom_tag);
    output.push_str("\\(");
    if special_count == 0 {
        output.push_str(atom);
    } else {
        let bytes = atom.as_bytes();
        let mut segment_start = 0;
        for (byte_index, &byte) in bytes.iter().enumerate() {
            if matches!(byte, b'\\' | b'(' | b')' | b',') {
                if segment_start < byte_index {
                    output.push_str(&atom[segment_start..byte_index]);
                }
                output.push_str("\\\\\\");
                output.push(byte as char);
                segment_start = byte_index + 1;
            }
        }
        if segment_start < bytes.len() {
            output.push_str(&atom[segment_start..]);
        }
    }
    output.push_str("\\)\\)))");
    output
}

/// Inverse of `compiler_type_identity`. User types named after primitives
/// stay nominal and return `None`.
pub fn compiler_type_atom(identity: &str) -> Option<String> {
    use vocabulary::{Label, NameForm, TypeForm};
    let mut visitor = DeclarationIdentitySyntax::default();
    let mut value_type = framing::Reader::new(identity);
    value_type.expect_tag(TypeForm::Named).ok()?;
    value_type.expect(b'(').ok()?;
    let name = value_type.atom(Label::Name, &mut visitor).ok()?;
    value_type.expect(b')').ok()?;
    value_type.finish().ok()?;
    let mut name = framing::Reader::new(&name);
    name.expect_tag(NameForm::CompilerType).ok()?;
    name.expect(b'(').ok()?;
    let atom = name.atom(Label::Atom, &mut visitor).ok()?.into_owned();
    name.expect(b')').ok()?;
    name.finish().ok()?;
    Some(atom)
}

/// Canonical identity framing shared by producers and validators.
/// Passing an identity across crates must keep these escaped bytes intact.
pub mod encoding;

mod callable_display;
mod framing;
mod grammar;
mod index;
mod lifetime_partition;
mod result_dispatch;
pub mod vocabulary;
pub use callable_display::{callable_display_path, callable_display_signature, display_type};
pub use lifetime_partition::normalize_requirement_lifetime_partition;
pub use result_dispatch::{normalized_result_dispatch, result_dispatch_matches_result_type};

/// Formats a package declaration identity from its package digest and path.
pub fn package_declaration_identity(
    package: semantic_vocabulary::PackageKeyIdentity,
    path: &str,
) -> String {
    let owner = wire::digest_encoder::hex(&package.digest());
    let mut identity = String::with_capacity("package:".len() + owner.len() + 2 + path.len());
    identity.push_str("package:");
    identity.push_str(&owner);
    identity.push_str("::");
    identity.push_str(path);
    identity
}

/// Checks that a closed requirement declaration and its calling ABI share the
/// same template, declaring trait application, and ordered static arguments.
pub fn closed_requirement_matches_calling_abi(
    declaration: &str,
    template: &str,
    nominal_template: &str,
    callable: &str,
    abi: &semantic_vocabulary::CallingAbiIdentity,
) -> Result<bool, TypeIdentityVisitError> {
    use encoding::CoordinateTag;
    use semantic_vocabulary::CallingOperandKind;
    use vocabulary::Label;

    abi.validate().map_err(|_| Error::MalformedIdentity)?;
    if template.is_empty() {
        return Err(Error::MalformedIdentity);
    }
    let mut syntax = DeclarationIdentitySyntax::default();
    let mut reader = framing::Reader::new(declaration);
    reader.callable_regions = true;
    reader.expect_tag(CoordinateTag::ClosedRequirement)?;
    let matched = grammar::compound(&mut reader, &mut syntax, |reader, syntax| {
        let actual_template = reader.atom(CoordinateTag::Template, syntax)?;
        reader.expect(b',')?;
        let owner = reader.atom(CoordinateTag::TraitApplication, syntax)?;
        let mut owner_reader = framing::Reader::new(&owner);
        owner_reader.callable_regions = true;
        trait_application(&mut owner_reader, syntax)?;
        owner_reader.finish()?;
        reader.expect(b',')?;
        reader.expect_tag(CoordinateTag::LocalArguments)?;
        let (operands_match, omitted_callbacks) =
            grammar::compound(reader, syntax, |reader, syntax| {
                let mut ordinal = 0_usize;
                let mut abi_index = 0_usize;
                let mut matched = true;
                let mut omitted_callbacks = Vec::new();
                while !reader.next(b')') {
                    if ordinal != 0 {
                        reader.expect(b',')?;
                    }
                    reader.expect_tag(CoordinateTag::Parameter)?;
                    let (matches, is_omitted_callback) =
                        grammar::compound(reader, syntax, |reader, syntax| {
                            let kind = reader.atom(Label::Kind, syntax)?;
                            reader.expect(b',')?;
                            let start = reader.position();
                            index::static_argument(reader, syntax)?;
                            let identity = reader.consumed_since(start);
                            if let Some(operand) = abi.operands.get(abi_index)
                                && usize::try_from(operand.ordinal).ok() == Some(ordinal)
                            {
                                let kind_matches = match operand.kind {
                                    CallingOperandKind::Type => kind == "type",
                                    CallingOperandKind::Const => kind == "const",
                                    CallingOperandKind::Value => {
                                        kind == "value" || kind == "runtime-carrier"
                                    }
                                    CallingOperandKind::Machine => kind == "machine",
                                    CallingOperandKind::Implementation => kind == "conformance",
                                    CallingOperandKind::Proposition => kind == "proposition",
                                    CallingOperandKind::Proof => kind == "proof",
                                };
                                Ok((kind_matches && identity == operand.identity.as_ref(), false))
                            } else {
                                // Native callback binders share one target-closed calling ABI
                                // and are intentionally omitted from `abi.operands`.
                                Ok((kind == "machine", kind == "machine"))
                            }
                        })?;
                    if is_omitted_callback {
                        omitted_callbacks.push(ordinal);
                    } else {
                        abi_index = abi_index
                            .checked_add(1)
                            .ok_or(Error::ResourceLimitExceeded)?;
                    }
                    matched &= matches;
                    ordinal = ordinal.checked_add(1).ok_or(Error::ResourceLimitExceeded)?;
                }
                Ok((
                    matched && abi_index == abi.operands.len(),
                    omitted_callbacks,
                ))
            })?;
        Ok((
            actual_template == template
                && owner == abi.declaring_application.as_ref()
                && operands_match,
            omitted_callbacks,
        ))
    })?;
    reader.finish()?;
    Ok(matched.0
        && closed_callable_matches(
            callable,
            template,
            nominal_template,
            abi,
            &matched.1,
            &mut syntax,
        )?)
}

/// Checks that a closed callable matches the given method template and ABI
/// arguments during package review. Rejects malformed or unsupported identities.
pub fn closed_callable_matches_calling_abi_with_callbacks(
    callable: &str,
    semantic_template: &str,
    nominal_template: &str,
    abi: &semantic_vocabulary::CallingAbiIdentity,
    omitted_callbacks: &[usize],
) -> Result<bool, TypeIdentityVisitError> {
    abi.validate().map_err(|_| Error::MalformedIdentity)?;
    closed_callable_matches(
        callable,
        semantic_template,
        nominal_template,
        abi,
        omitted_callbacks,
        &mut DeclarationIdentitySyntax::default(),
    )
}

/// Checks whether a `CallingOperandKind::Machine` ABI operand
/// (`static-application(const-name(nominal), const-name(entry), const-name(callable))`)
/// matches a `ClosedReachArgument::Machine` (`package:<digest>::declaration(path(...),<callable>)`).
pub fn machine_operand_matches_declaration(
    operand: &str,
    semantic_declaration: &str,
) -> Result<bool, TypeIdentityVisitError> {
    if operand == semantic_declaration {
        return Ok(true);
    }
    let mut syntax = DeclarationIdentitySyntax::default();
    let mut reader = framing::Reader::new(operand);
    reader.callable_regions = true;
    if reader
        .expect_tag(vocabulary::IndexForm::StaticApplication)
        .is_err()
    {
        return Ok(false);
    }
    let (nominal_text, callable_text) =
        grammar::compound(&mut reader, &mut syntax, |reader, syntax| {
            let nominal = reader.atom(vocabulary::IndexForm::ConstName, syntax)?;
            reader.expect(b',')?;
            let _entry = reader.atom(vocabulary::IndexForm::ConstName, syntax)?;
            reader.expect(b',')?;
            let callable = reader.atom(vocabulary::IndexForm::ConstName, syntax)?;
            Ok((nominal, callable))
        })?;
    reader.finish()?;
    let (callable_path, _) = callable_coordinates(&callable_text, &mut syntax)?;
    if callable_path != nominal_text {
        return Ok(false);
    }
    let mut nominal = framing::Reader::new(&nominal_text);
    nominal.expect_tag(vocabulary::NameForm::Nominal)?;
    let (owner, digest, declared_path) =
        grammar::compound(&mut nominal, &mut syntax, grammar::nominal_coordinates)?;
    nominal.finish()?;
    let package = match (owner, digest) {
        (vocabulary::OwnerForm::Package, Some(digest)) => {
            semantic_vocabulary::PackageKeyIdentity::from_digest(digest)
                .ok_or(Error::MalformedIdentity)?
        }
        _ => return Err(Error::UnsupportedEmbeddedName),
    };
    let declared_path = encoding::callable_declaration_path(&declared_path, &callable_text);
    Ok(package_declaration_identity(package, &declared_path) == semantic_declaration)
}

fn trait_application<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut framing::Reader<'_>,
    syntax: &mut V,
) -> Result {
    use encoding::CoordinateTag;
    reader.expect_tag(CoordinateTag::TraitApplication)?;
    grammar::compound(reader, syntax, |reader, syntax| {
        grammar::name_atom(reader, CoordinateTag::Declaration, syntax)?;
        for tag in [CoordinateTag::Arguments, CoordinateTag::Lifetimes] {
            reader.expect(b',')?;
            reader.expect_tag(tag)?;
            grammar::compound(reader, syntax, |reader, syntax| {
                let mut first = true;
                while !reader.next(b')') {
                    if !first {
                        reader.expect(b',')?;
                    }
                    first = false;
                    index::static_argument(reader, syntax)?;
                }
                Ok(())
            })?;
        }
        Ok(())
    })
}

/// Recover the entire declared path only after validating its callable and
/// matching its exact nominal owner, including the package or source digest.
pub fn declared_callable_path<'text>(
    callable: &str,
    nominal: &'text str,
) -> Option<std::borrow::Cow<'text, str>> {
    let mut syntax = DeclarationIdentitySyntax::default();
    let (selected, _) = callable_coordinates(callable, &mut syntax).ok()?;
    if selected != nominal {
        return None;
    }
    let mut reader = framing::Reader::new(nominal);
    reader.expect_tag(vocabulary::NameForm::Nominal).ok()?;
    let (owner, digest, path) =
        grammar::compound(&mut reader, &mut syntax, grammar::nominal_coordinates).ok()?;
    reader.finish().ok()?;
    matches!(
        (owner, digest),
        (
            vocabulary::OwnerForm::Package | vocabulary::OwnerForm::ToolchainSource,
            Some(_)
        ) | (vocabulary::OwnerForm::Toolchain, None)
    )
    .then_some(path)
}

/// Checks that `callable` is well-framed and belongs to `nominal`.
pub fn callable_belongs_to_declaration(callable: &str, nominal: &str) -> bool {
    callable_coordinates(callable, &mut DeclarationIdentitySyntax::default())
        .is_ok_and(|(path, _)| path == nominal)
}

fn callable_coordinates<'a, V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    callable: &'a str,
    syntax: &mut V,
) -> Result<(std::borrow::Cow<'a, str>, std::borrow::Cow<'a, str>)> {
    use encoding::CoordinateTag;
    let mut reader = framing::Reader::new(callable);
    reader.callable_regions = true;
    reader.expect_tag(CoordinateTag::NamedCallable)?;
    let coordinates = grammar::compound(&mut reader, syntax, |reader, syntax| {
        let path = reader.atom(CoordinateTag::Path, syntax)?;
        grammar::semantic_name(&path, syntax, true)?;
        reader.expect(b',')?;
        let parameters = reader.atom(CoordinateTag::Parameters, syntax)?;
        reader.expect(b',')?;
        reader.opaque(CoordinateTag::ResultDispatch, syntax)?;
        Ok((path, parameters))
    })?;
    reader.finish()?;
    Ok(coordinates)
}

fn closed_callable_matches<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    callable: &str,
    semantic_template: &str,
    nominal_template: &str,
    abi: &semantic_vocabulary::CallingAbiIdentity,
    omitted_callbacks: &[usize],
    syntax: &mut V,
) -> Result<bool> {
    use encoding::CoordinateTag;
    let (path, parameters) = callable_coordinates(callable, syntax)?;
    let (template_path, _) = callable_coordinates(&abi.requirement_identity, syntax)?;
    let mut nominal = framing::Reader::new(nominal_template);
    nominal.expect_tag(vocabulary::NameForm::Nominal)?;
    let (owner, digest, declared_path) =
        grammar::compound(&mut nominal, syntax, grammar::nominal_coordinates)?;
    nominal.finish()?;
    let expected_semantic = match (owner, digest) {
        (vocabulary::OwnerForm::Package, Some(digest)) => {
            if template_path != nominal_template {
                return Ok(false);
            }
            let package = semantic_vocabulary::PackageKeyIdentity::from_digest(digest)
                .ok_or(Error::MalformedIdentity)?;
            let declared_path =
                encoding::callable_declaration_path(&declared_path, &abi.requirement_identity);
            package_declaration_identity(package, &declared_path)
        }
        (vocabulary::OwnerForm::Toolchain, None)
        | (vocabulary::OwnerForm::ToolchainSource, Some(_)) => {
            let mut template_nominal = framing::Reader::new(&template_path);
            template_nominal.expect_tag(vocabulary::NameForm::Nominal)?;
            let (template_owner, template_digest, template_declared_path) =
                grammar::compound(&mut template_nominal, syntax, grammar::nominal_coordinates)?;
            template_nominal.finish()?;
            if !matches!(
                (template_owner, template_digest),
                (vocabulary::OwnerForm::Toolchain, None)
                    | (vocabulary::OwnerForm::ToolchainSource, Some(_))
            ) || template_declared_path != declared_path
            {
                return Ok(false);
            }
            let declared_path =
                encoding::callable_declaration_path(&declared_path, &abi.requirement_identity);
            format!("toolchain::{declared_path}")
        }
        _ => return Err(Error::UnsupportedEmbeddedName),
    };
    if expected_semantic != semantic_template {
        return Ok(false);
    }
    let mut reader = framing::Reader::new(&parameters);
    reader.callable_regions = true;
    reader.expect_tag(CoordinateTag::ClosedRequirement)?;
    let matches = grammar::compound(&mut reader, syntax, |reader, syntax| {
        let template = reader.atom(CoordinateTag::Template, syntax)?;
        reader.expect(b',')?;
        let owner = reader.atom(CoordinateTag::TraitApplication, syntax)?;
        reader.expect(b',')?;
        reader.expect_tag(CoordinateTag::LocalArguments)?;
        let operands_match = grammar::compound(reader, syntax, |reader, syntax| {
            let mut ordinal = 0_usize;
            let mut abi_index = 0_usize;
            let mut matched = true;
            while !reader.next(b')') {
                if ordinal != 0 {
                    reader.expect(b',')?;
                }
                let start = reader.position();
                index::static_argument(reader, syntax)?;
                let identity = reader.consumed_since(start);
                if let Some(operand) = abi.operands.get(abi_index)
                    && usize::try_from(operand.ordinal).ok() == Some(ordinal)
                {
                    matched &= identity == operand.identity.as_ref();
                    abi_index = abi_index
                        .checked_add(1)
                        .ok_or(Error::ResourceLimitExceeded)?;
                } else {
                    matched &=
                        !omitted_callbacks.is_empty() && omitted_callbacks.contains(&ordinal);
                }
                ordinal = ordinal.checked_add(1).ok_or(Error::ResourceLimitExceeded)?;
            }
            Ok(matched && abi_index == abi.operands.len())
        })?;
        reader.expect(b',')?;
        // Skip runtime parameter types here; declaration and ABI checks verify them.
        reader.opaque(CoordinateTag::Parameters, syntax)?;
        Ok(path == template_path
            && template == abi.requirement_identity.as_ref()
            && owner == abi.declaring_application.as_ref()
            && operands_match)
    })?;
    reader.finish()?;
    Ok(matches)
}

// Validates identity syntax and recursion depth only; callers verify ownership.
#[derive(Default)]
struct DeclarationIdentitySyntax {
    depth: usize, // Current nesting depth; capped at 128 in `enter` to bound stack use.
    signature_regions: bool, // True only for declaration/schema readers that permit `region(owner(schema),...)`.
    require_exact_owners: bool, // When true, rejects unpinned `toolchain-owner` names.
}

impl TypeIdentityPackageOwnerVisitor for DeclarationIdentitySyntax {
    fn enter(&mut self) -> Result {
        self.depth = self
            .depth
            .checked_add(1)
            .ok_or(Error::ResourceLimitExceeded)?;
        if self.depth > 128 {
            return Err(Error::ResourceLimitExceeded);
        }
        Ok(())
    }
    fn leave(&mut self) {
        self.depth -= 1;
    }
    fn reserve(&mut self, _: usize) -> Result {
        Ok(())
    }
    fn package_owner(&mut self, _: [u8; 32]) -> Result {
        Ok(())
    }
    fn embedded_name(&mut self, name: &str) -> Result {
        if name.is_empty() {
            return Err(Error::MalformedIdentity);
        }
        Ok(())
    }
    fn descriptive_toolchain_owner(&mut self) -> Result {
        if self.require_exact_owners {
            return Err(Error::MalformedIdentity);
        }
        Ok(())
    }
    fn schema_region(&mut self, _: u32) -> Result {
        if self.signature_regions {
            Ok(())
        } else {
            Err(Error::Unadmitted(vocabulary::Unadmitted::ApplicationScope))
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeIdentityVisitError {
    MalformedIdentity,
    ResourceLimitExceeded,
    AllocationFailed,
    UnknownPackage,
    UnsupportedEmbeddedName,
    Unadmitted(vocabulary::Unadmitted),
}

impl std::fmt::Display for TypeIdentityVisitError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(match self {
            Self::MalformedIdentity => "malformed canonical type identity",
            Self::ResourceLimitExceeded => "canonical identity resource limit exceeded",
            Self::AllocationFailed => "canonical identity allocation failed",
            Self::UnknownPackage => "canonical identity refers to an unknown package",
            Self::UnsupportedEmbeddedName => "unsupported embedded canonical name",
            Self::Unadmitted(vocabulary::Unadmitted::InvalidIdentity) => {
                "canonical identity carries a marker of an invalid identity"
            }
            Self::Unadmitted(vocabulary::Unadmitted::ApplicationScope) => {
                "canonical identity carries a region of an application scope"
            }
        })
    }
}

impl std::error::Error for TypeIdentityVisitError {}

pub trait TypeIdentityPackageOwnerVisitor {
    fn enter(&mut self) -> Result<(), TypeIdentityVisitError>;
    fn leave(&mut self);
    fn reserve(&mut self, owned_bytes: usize) -> Result<(), TypeIdentityVisitError>;
    fn package_owner(&mut self, digest: [u8; 32]) -> Result<(), TypeIdentityVisitError>;
    fn embedded_name(&mut self, name: &str) -> Result<(), TypeIdentityVisitError>;

    /// Called for toolchain declarations without a pinned revision.
    /// Portable identities reject these by default.
    fn descriptive_toolchain_owner(&mut self) -> Result<(), TypeIdentityVisitError> {
        Err(TypeIdentityVisitError::Unadmitted(
            vocabulary::Unadmitted::InvalidIdentity,
        ))
    }

    fn nominal_declaration(
        &mut self,
        _owner: vocabulary::OwnerForm,
        _digest: Option<[u8; 32]>,
        _path: &str,
    ) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn static_name(&mut self, _name: &str) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn enter_static_application(&mut self) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn leave_static_application(&mut self) {}

    fn enter_static_argument(&mut self, _ordinal: u32) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn static_argument(
        &mut self,
        _ordinal: u32,
        _identity: &str,
    ) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn enter_type(&mut self, _form: vocabulary::TypeForm) -> Result<(), TypeIdentityVisitError> {
        Ok(())
    }

    fn leave_type(&mut self, _form: vocabulary::TypeForm) {}

    fn enter_type_metadata(&mut self) {}

    fn leave_type_metadata(&mut self) {}

    fn schema_region(&mut self, _ordinal: u32) -> Result<(), TypeIdentityVisitError> {
        Err(TypeIdentityVisitError::Unadmitted(
            vocabulary::Unadmitted::ApplicationScope,
        ))
    }
}

pub fn visit_type_identity_package_owners(
    identity: &str,
    visitor: &mut impl TypeIdentityPackageOwnerVisitor,
) -> Result<(), TypeIdentityVisitError> {
    let mut reader = framing::Reader::new(identity);
    grammar::type_identity(&mut reader, visitor)?;
    reader.finish()
}

/// Validates type-description syntax within a single compilation. Allows
/// unpinned local toolchain names; callers must still verify exact identities.
pub fn validate_source_type_description(description: &str) -> Result<(), TypeIdentityVisitError> {
    visit_type_identity_package_owners(description, &mut DeclarationIdentitySyntax::default())
}

/// Reads the outer carrier of a complete source type description. Qualification
/// is still part of the original application; arrays, references and nominal
/// wrappers each remain their own carrier.
pub fn source_type_carrier(description: &str) -> Result<&str, TypeIdentityVisitError> {
    let mut reader = framing::Reader::new(description);
    let mut syntax = DeclarationIdentitySyntax::default();
    let (start, end) = parse_constrained_carrier(&mut reader, &mut syntax)?;
    reader.finish()?;
    Ok(&description[start..end])
}

fn parse_constrained_carrier<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut framing::Reader<'_>,
    visitor: &mut V,
) -> Result<(usize, usize)> {
    if reader.peek::<vocabulary::TypeForm>() == Some(vocabulary::TypeForm::Constrained) {
        reader.production::<vocabulary::TypeForm>()?;
        grammar::compound(reader, visitor, |reader, visitor| {
            let span = parse_constrained_carrier(reader, visitor)?;
            while reader.next(b',') {
                reader.expect(b',')?;
                grammar::constraint(reader, visitor)?;
            }
            Ok(span)
        })
    } else {
        let start = reader.position();
        grammar::type_identity(reader, visitor)?;
        Ok((start, reader.position()))
    }
}

/// Checks whether `exact` matches `declared` after stripping toolchain source
/// revisions from nominal owners. Paths, digests, structure, and constants must match.
pub fn exact_type_describes(declared: &str, exact: &str) -> bool {
    let needs_projection = declared != exact;
    let mut reader = framing::Reader::new(exact);
    reader.project_owners(needs_projection);
    let mut syntax = DeclarationIdentitySyntax {
        require_exact_owners: true,
        ..Default::default()
    };
    grammar::type_identity(&mut reader, &mut syntax)
        .and_then(|()| reader.finish())
        .is_ok()
        && reader.projected().as_deref().unwrap_or(exact) == declared
}

#[cfg(test)]
mod exact_type_tests;

/// Returns the raw argument list slice of a named generic type application,
/// keeping all lifetime, machine, and const arguments intact.
pub fn named_application_arguments<'a>(
    description: &'a str,
    expected_name: &str,
) -> Result<Option<&'a str>, TypeIdentityVisitError> {
    visit_named_arguments(description, expected_name, false, |_| {})
}

/// Splits a named generic application's top-level arguments, handling nested
/// commas and applications.
pub fn named_application_operands<'a>(
    description: &'a str,
    expected_name: &str,
) -> Result<Option<Vec<&'a str>>, TypeIdentityVisitError> {
    named_operands(description, expected_name, false)
}

/// Like `named_application_operands`, but allows bound signature regions.
pub fn declared_application_operands<'a>(
    description: &'a str,
    expected_name: &str,
) -> Result<Option<Vec<&'a str>>, TypeIdentityVisitError> {
    named_operands(description, expected_name, true)
}

#[derive(Default)]
struct ErasedSchema {
    edits: Vec<(usize, usize, &'static str)>, // Byte-range replacements into `declared`, sorted before streaming comparison.
    regions: Vec<(usize, u32)>, // `(owner_start_offset, schema_ordinal)` pairs collected during the walk.
}

/// Verifies that `declared` equals `carrier` after erasing bound borrow regions,
/// and returns the region count. When `first_region` is set, requires region
/// ordinals to run sequentially from it in source order.
pub fn schema_carrier_region_count(
    declared: &str,
    carrier: &str,
    first_region: Option<u32>,
) -> Option<u32> {
    let mut syntax = DeclarationIdentitySyntax {
        signature_regions: true,
        ..Default::default()
    };
    let mut reader = framing::Reader::new(declared);
    reader.erased_schema = Some(ErasedSchema::default());
    grammar::type_identity(&mut reader, &mut syntax).ok()?;
    reader.finish().ok()?;
    let mut schema = reader.erased_schema?;
    let count = u32::try_from(schema.regions.len()).ok()?;
    if let Some(first) = first_region {
        if schema.regions.len() > 1 && !schema.regions.is_sorted_by_key(|(position, _)| *position) {
            schema
                .regions
                .sort_unstable_by_key(|(position, _)| *position);
        }
        if !schema
            .regions
            .iter()
            .map(|(_, ordinal)| *ordinal)
            .eq(first..first.checked_add(count)?)
        {
            return None;
        }
    }
    if schema.edits.len() > 1 && !schema.edits.is_sorted_by_key(|(start, _, _)| *start) {
        schema.edits.sort_unstable_by_key(|(start, _, _)| *start);
    }
    let mut start = 0;
    let mut expected = carrier.bytes();
    for (from, to, replacement) in schema.edits {
        for byte in declared
            .get(start..from)?
            .bytes()
            .chain(replacement.bytes())
        {
            if expected.next()? != byte {
                return None;
            }
        }
        start = to;
    }
    expected.eq(declared.get(start..)?.bytes()).then_some(count)
}

/// Erases bound borrow regions from `declared` and returns `(carrier, region_count)`.
pub fn erase_schema_regions(declared: &str) -> Option<(String, u32)> {
    let mut syntax = DeclarationIdentitySyntax {
        signature_regions: true,
        ..Default::default()
    };
    let mut reader = framing::Reader::new(declared);
    reader.erased_schema = Some(ErasedSchema::default());
    grammar::type_identity(&mut reader, &mut syntax).ok()?;
    reader.finish().ok()?;
    let mut schema = reader.erased_schema?;
    let count = u32::try_from(schema.regions.len()).ok()?;
    if schema.edits.len() > 1 && !schema.edits.is_sorted_by_key(|(start, _, _)| *start) {
        schema.edits.sort_unstable_by_key(|(start, _, _)| *start);
    }
    let mut output_text = String::with_capacity(declared.len());
    let mut start = 0;
    for (from, to, replacement) in schema.edits {
        output_text.push_str(declared.get(start..from)?);
        output_text.push_str(replacement);
        start = to;
    }
    output_text.push_str(declared.get(start..)?);
    Some((output_text, count))
}

/// Re-numbers bound borrow regions in `declared` sequentially from `first_region`
/// in source order, returning `(rebound, region_count)`.
pub fn rebind_schema_regions(declared: &str, first_region: u32) -> Option<(String, u32)> {
    let mut syntax = DeclarationIdentitySyntax {
        signature_regions: true,
        ..Default::default()
    };
    let mut reader = framing::Reader::new(declared);
    reader.erased_schema = Some(ErasedSchema::default());
    grammar::type_identity(&mut reader, &mut syntax).ok()?;
    reader.finish().ok()?;
    let schema = reader.erased_schema?;
    let mut region_spans: Vec<(usize, usize)> = schema
        .edits
        .into_iter()
        .filter(|(_, _, replacement)| replacement.is_empty())
        .map(|(from, to, _)| (from + 1, to))
        .collect();
    if region_spans.len() != schema.regions.len() {
        return None;
    }
    if region_spans.len() > 1 && !region_spans.is_sorted_by_key(|(start, _)| *start) {
        region_spans.sort_unstable_by_key(|(start, _)| *start);
    }
    let count = u32::try_from(region_spans.len()).ok()?;
    let mut output_text = String::with_capacity(declared.len());
    let mut cursor = 0;
    for (index, (from, to)) in region_spans.into_iter().enumerate() {
        output_text.push_str(declared.get(cursor..from)?);
        let ordinal = first_region.checked_add(u32::try_from(index).ok()?)?;
        output_text.push_str(&schema_region(ordinal as usize));
        cursor = to;
    }
    output_text.push_str(declared.get(cursor..)?);
    Some((output_text, count))
}

/// Read a complete borrowed schema type and return its original referent.
pub fn schema_referent(
    description: &str,
    access: vocabulary::TypeForm,
    ordinal: u32,
) -> Option<&str> {
    use vocabulary::TypeForm;
    let mut reader = framing::Reader::new(description);
    if !matches!(
        access,
        TypeForm::Reference | TypeForm::MutableReference | TypeForm::WriteOnlyReference
    ) || reader.production::<TypeForm>().ok()? != access
    {
        return None;
    }
    let mut syntax = DeclarationIdentitySyntax {
        signature_regions: true,
        ..Default::default()
    };
    let (start, end) = grammar::compound(&mut reader, &mut syntax, |reader, visitor| {
        let start = reader.position();
        grammar::type_identity(reader, visitor)?;
        let end = reader.position();
        reader.expect(b',')?;
        let region_start = reader.position();
        grammar::declared_region(reader, visitor, 0)?;
        if description[region_start..reader.position()] != schema_region(ordinal as usize) {
            return Err(TypeIdentityVisitError::MalformedIdentity);
        }
        Ok((start, end))
    })
    .ok()?;
    reader.finish().ok()?;
    description.get(start..end)
}

pub fn schema_region(ordinal: usize) -> String {
    use encoding::{atom, compound};
    use vocabulary::{Label, RegionForm};
    compound(
        RegionForm::Region,
        [
            atom(Label::Owner, "schema"),
            atom(Label::Ordinal, &ordinal.to_string()),
        ],
    )
}

fn named_operands<'a>(
    description: &'a str,
    expected_name: &str,
    signature_regions: bool,
) -> Result<Option<Vec<&'a str>>, TypeIdentityVisitError> {
    let mut operands = Vec::new();
    let matched =
        visit_named_arguments(description, expected_name, signature_regions, |argument| {
            operands.push(argument);
        })?;
    Ok(matched.map(|_| operands))
}

fn visit_named_arguments<'a>(
    description: &'a str,
    expected_name: &str,
    signature_regions: bool,
    mut visit: impl FnMut(&'a str),
) -> Result<Option<&'a str>, TypeIdentityVisitError> {
    use vocabulary::{Label, TypeForm};
    let mut reader = framing::Reader::new(description);
    let mut syntax = DeclarationIdentitySyntax {
        signature_regions,
        ..Default::default()
    };
    reader.expect_tag(TypeForm::Generic)?;
    let arguments = grammar::compound(&mut reader, &mut syntax, |reader, syntax| {
        let name = reader.atom(Label::Name, syntax)?;
        let start = reader.position();
        while reader.next(b',') {
            reader.expect(b',')?;
            let argument = reader.position();
            index::static_argument(reader, syntax)?;
            if name == expected_name {
                visit(reader.consumed_since(argument));
            }
        }
        Ok((name == expected_name && start != reader.position())
            .then(|| reader.consumed_since(start)))
    })?;
    reader.finish()?;
    Ok(arguments)
}

/// Walks a trait application identity and visits every package owner it names.
pub fn visit_trait_application_package_owners(
    identity: &str,
    visitor: &mut impl TypeIdentityPackageOwnerVisitor,
) -> Result<(), TypeIdentityVisitError> {
    let mut reader = framing::Reader::new(identity);
    trait_application(&mut reader, visitor)?;
    reader.finish()
}

pub fn validate_trait_application(identity: &str) -> Result<(), TypeIdentityVisitError> {
    visit_trait_application_package_owners(identity, &mut DeclarationIdentitySyntax::default())
}

/// Parses a static argument identity and visits every package owner it names.
pub fn visit_static_argument_package_owners(
    identity: &str,
    visitor: &mut impl TypeIdentityPackageOwnerVisitor,
) -> Result<(), TypeIdentityVisitError> {
    let mut reader = framing::Reader::new(identity);
    index::static_argument(&mut reader, visitor)?;
    reader.finish()
}

/// Only the runtime carrier production can represent a const in a type slot.
pub fn is_runtime_value_carrier(identity: &str) -> bool {
    framing::Reader::new(identity)
        .expect_tag(encoding::CoordinateTag::RuntimeValueCarrier)
        .is_ok()
        && validate_static_argument(identity).is_ok()
}

pub fn validate_static_argument(identity: &str) -> Result<(), TypeIdentityVisitError> {
    visit_static_argument_package_owners(identity, &mut DeclarationIdentitySyntax::default())
}

pub fn malformed_identity_offset(identity: &str) -> Option<usize> {
    struct Unbudgeted;
    impl TypeIdentityPackageOwnerVisitor for Unbudgeted {
        fn enter(&mut self) -> Result {
            Ok(())
        }
        fn leave(&mut self) {}
        fn reserve(&mut self, _: usize) -> Result {
            Ok(())
        }
        fn package_owner(&mut self, _: [u8; 32]) -> Result {
            Ok(())
        }
        fn embedded_name(&mut self, _: &str) -> Result {
            Ok(())
        }
    }
    let mut reader = framing::Reader::new(identity);
    match grammar::type_identity(&mut reader, &mut Unbudgeted).and_then(|()| reader.finish()) {
        Err(Error::MalformedIdentity | Error::Unadmitted(_)) => Some(reader.position()),
        _ => None,
    }
}

type Error = TypeIdentityVisitError;
type Result<T = (), E = Error> = std::result::Result<T, E>;

fn unadmitted(reason: vocabulary::Unadmitted) -> Error {
    Error::Unadmitted(reason)
}

fn scoped<V: TypeIdentityPackageOwnerVisitor + ?Sized, T>(
    visitor: &mut V,
    action: impl FnOnce(&mut V) -> Result<T>,
) -> Result<T> {
    visitor.enter()?;
    let result = action(visitor);
    visitor.leave();
    result
}

#[cfg(test)]
mod nominal_operand_tests;

#[cfg(test)]
mod signature_region_tests;
