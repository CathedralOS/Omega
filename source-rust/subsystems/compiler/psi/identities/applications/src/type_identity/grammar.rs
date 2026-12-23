// Recursive-descent grammar parser for canonical types, names, package/toolchain owners, regions, and constraints.

use super::vocabulary::{
    CallableForm, ConstraintForm, DomainFamily, IndexForm, Label, NameForm, OwnerForm, RegionForm,
    Spelled, TypeForm, Unadmitted, Vocabulary,
};
use super::{
    Error, Result, TypeIdentityPackageOwnerVisitor, framing::Reader, index, scoped, unadmitted,
};

pub(super) fn compound<'text, V: TypeIdentityPackageOwnerVisitor + ?Sized, T>(
    reader: &mut Reader<'text>,
    visitor: &mut V,
    children: impl FnOnce(&mut Reader<'text>, &mut V) -> Result<T>,
) -> Result<T> {
    scoped(visitor, |visitor| {
        reader.expect(b'(')?;
        let value = children(reader, visitor)?;
        reader.expect(b')')?;
        Ok(value)
    })
}

pub(super) fn type_identity<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    let type_start = reader.position();
    let form = reader.production::<TypeForm>()?;
    visitor.enter_type(form)?;
    let result = match form {
        TypeForm::Unit => scoped(visitor, |_| Ok(())),
        TypeForm::Nominal => compound(reader, visitor, nominal),
        TypeForm::CompilerType => compound(reader, visitor, compiler_type),
        TypeForm::Reference | TypeForm::MutableReference | TypeForm::WriteOnlyReference => {
            compound(reader, visitor, |reader, visitor| {
                type_identity(reader, visitor)?;
                if reader.next(b',') {
                    reader.expect(b',')?;
                    if reader.callable_regions {
                        region(reader, visitor)?;
                    } else {
                        declared_region(reader, visitor, type_start)?;
                    }
                }
                Ok(())
            })
        }
        TypeForm::Slice => compound(reader, visitor, type_identity),
        TypeForm::Array => compound(reader, visitor, |reader, visitor| {
            type_identity(reader, visitor)?;
            reader.expect(b',')?;
            visitor.enter_type_metadata();
            let result = index::array_length(reader, visitor);
            visitor.leave_type_metadata();
            result
        }),
        TypeForm::Constrained => compound(reader, visitor, |reader, visitor| {
            type_identity(reader, visitor)?;
            while reader.next(b',') {
                reader.expect(b',')?;
                visitor.enter_type_metadata();
                let result = constraint(reader, visitor);
                visitor.leave_type_metadata();
                result?;
            }
            Ok(())
        }),
        TypeForm::Generic => compound(reader, visitor, |reader, visitor| {
            name_atom(reader, Label::Name, visitor)?;
            let mut has_region = false;
            let mut has_other = false;
            while reader.next(b',') {
                reader.expect(b',')?;
                let region = reader.peek::<RegionForm>() == Some(RegionForm::Region);
                has_region |= region;
                has_other |= !region;
                index::static_argument(reader, visitor)?;
            }
            // If a generic application carries only schema regions, erasing
            // those regions leaves no static arguments, so its erased carrier
            // is `named(name(...))` rather than `generic(name(...))`.
            if has_region
                && !has_other
                && !reader.callable_regions
                && let Some(schema) = &mut reader.erased_schema
            {
                schema
                    .edits
                    .push((type_start, type_start + "generic".len(), "named"));
            }
            Ok(())
        }),
        TypeForm::Named => compound(reader, visitor, |reader, visitor| {
            match reader.peek::<IndexForm>() {
                Some(IndexForm::IntegerConst) => {
                    reader.production::<IndexForm>()?;
                    reader.leaf_opaque(visitor)
                }
                Some(IndexForm::CanonicalConst) => {
                    reader.production::<IndexForm>()?;
                    canonical_const(reader, visitor)
                }
                _ => name_atom(reader, Label::Name, visitor),
            }
        }),
        TypeForm::IndexExpression => compound(reader, visitor, index::expression),
        TypeForm::Callable => compound(reader, visitor, |reader, visitor| {
            let previous = reader.callable_regions;
            reader.callable_regions = true;
            let result = callable_child(reader, visitor);
            reader.callable_regions = previous;
            result
        }),
    };
    visitor.leave_type(form);
    result
}

// Schema regions describe a declaration's binder, never a live value's
// lifetime. Ordinary identity consumers still refuse them through the
// default visitor; a declaration reader must explicitly request them.
pub(super) fn declared_region<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
    owner_start: usize,
) -> Result {
    match reader.peek::<RegionForm>() {
        Some(RegionForm::Region) => {}
        Some(RegionForm::Elided | RegionForm::Unresolved) => {
            return Err(unadmitted(Unadmitted::ApplicationScope));
        }
        None => return Err(Error::MalformedIdentity),
    }
    let start = reader.position();
    reader.production::<RegionForm>()?;
    let ordinal = compound(reader, visitor, |reader, visitor| {
        if reader.atom(Label::Owner, visitor)?.as_ref() != "schema" {
            return Err(unadmitted(Unadmitted::ApplicationScope));
        }
        reader.expect(b',')?;
        let ordinal = reader.atom(Label::Ordinal, visitor)?;
        if ordinal.is_empty() || (ordinal.len() > 1 && ordinal.starts_with('0')) {
            return Err(Error::MalformedIdentity);
        }
        let ordinal = ordinal
            .bytes()
            .try_fold(0_u32, |value, byte| {
                if !byte.is_ascii_digit() {
                    return None;
                }
                value.checked_mul(10)?.checked_add(u32::from(byte - b'0'))
            })
            .ok_or(Error::MalformedIdentity)?;
        visitor.schema_region(ordinal)?;
        Ok(ordinal)
    })?;
    let end = reader.position();
    if let Some(schema) = &mut reader.erased_schema {
        schema.regions.push((owner_start, ordinal));
        schema.edits.push((
            start.checked_sub(1).ok_or(Error::MalformedIdentity)?,
            end,
            "",
        ));
    }
    Ok(())
}

pub(super) fn callable_child<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    let form = reader.production::<CallableForm>()?;
    compound(reader, visitor, |reader, visitor| {
        reader.opaque(Label::Kind, visitor)?;
        match form {
            CallableForm::Record => {
                while reader.next(b',') {
                    reader.expect(b',')?;
                    callable_child(reader, visitor)?;
                }
                Ok(())
            }
            CallableForm::Atom => {
                reader.expect(b',')?;
                reader.opaque(Label::Encoding, visitor)
            }
            CallableForm::Name => {
                reader.expect(b',')?;
                name_atom(reader, Label::Symbol, visitor)
            }
            CallableForm::Type => {
                reader.expect(b',')?;
                type_identity(reader, visitor)
            }
            CallableForm::Index => {
                reader.expect(b',')?;
                index::static_argument(reader, visitor)
            }
        }
    })
}

pub(super) fn canonical_const<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    compound(reader, visitor, |reader, visitor| {
        if reader.callable_regions {
            let encoded = reader.atom(Label::Type, visitor)?;
            let mut nested = Reader::new(&encoded);
            nested.callable_regions = true;
            type_identity(&mut nested, visitor)?;
            nested.finish()?;
        } else {
            reader.opaque(Label::Type, visitor)?;
        }
        reader.expect(b',')?;
        reader.opaque(Label::Encoding, visitor)
    })
}

pub(super) fn region<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    match reader.production::<RegionForm>()? {
        RegionForm::Region if reader.callable_regions => {
            compound(reader, visitor, |reader, visitor| {
                if reader.peek::<Label>() == Some(Label::Owner) {
                    if reader.atom(Label::Owner, visitor)?.as_ref() != "schema" {
                        return Err(unadmitted(Unadmitted::ApplicationScope));
                    }
                } else {
                    reader.opaque(Label::Kind, visitor)?;
                    reader.expect(b',')?;
                    name_atom(reader, Label::Declaration, visitor)?;
                }
                reader.expect(b',')?;
                let ordinal = reader.atom(Label::Ordinal, visitor)?;
                if ordinal.is_empty() || !ordinal.bytes().all(|byte| byte.is_ascii_digit()) {
                    return Err(Error::MalformedIdentity);
                }
                Ok(())
            })
        }
        RegionForm::Region | RegionForm::Elided | RegionForm::Unresolved => {
            Err(unadmitted(Unadmitted::ApplicationScope))
        }
    }
}

pub(super) fn name_atom<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    tag: impl Spelled,
    visitor: &mut V,
) -> Result {
    let start = reader.position();
    let name = reader.atom(tag, visitor)?;
    if let Some(projected) = project_name(
        &name,
        visitor,
        reader.callable_regions,
        reader.projects_owners(),
    )? {
        reader.replace_owner(start, super::encoding::atom(tag, &projected));
    }
    Ok(())
}

pub(super) fn name_value<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    let start = reader.position();
    let name = reader.leaf_atom(visitor)?;
    if let Some(projected) = project_name(
        &name,
        visitor,
        reader.callable_regions,
        reader.projects_owners(),
    )? {
        reader.replace_owner(start, super::encoding::framed_atom("", &projected));
    }
    visitor.static_name(&name)
}

pub(super) fn semantic_name<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    name: &str,
    visitor: &mut V,
    callable_regions: bool,
) -> Result {
    project_name(name, visitor, callable_regions, false).map(drop)
}

fn project_name<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    name: &str,
    visitor: &mut V,
    callable_regions: bool,
    project: bool,
) -> Result<Option<String>> {
    scoped(visitor, |visitor| {
        if !name.as_bytes().contains(&b'(') {
            return visitor.embedded_name(name).map(|()| None);
        }
        let mut reader = Reader::new(name);
        reader.callable_regions = callable_regions;
        reader.project_owners(project);
        let Some(form) = reader.peek_compound::<NameForm>() else {
            if reader.opens_vocabulary_compound() {
                return Err(Error::MalformedIdentity);
            }
            return visitor.embedded_name(name).map(|()| None);
        };
        reader.production::<NameForm>()?;
        match form {
            NameForm::Nominal => compound(&mut reader, visitor, nominal)?,
            NameForm::CompilerType => compound(&mut reader, visitor, compiler_type)?,
            NameForm::DerivedApplication => compound(&mut reader, visitor, type_identity)?,
            NameForm::PlacedField => compound(&mut reader, visitor, placed_field)?,
            NameForm::PlacedOperation => compound(&mut reader, visitor, |reader, visitor| {
                if reader.production::<NameForm>()? != NameForm::PlacedField {
                    return Err(Error::MalformedIdentity);
                }
                compound(reader, visitor, placed_field)?;
                reader.expect(b',')?;
                reader.opaque(Label::Operation, visitor)?;
                reader.expect(b',')?;
                reader.opaque(Label::Role, visitor)
            })?,
            NameForm::InvalidDerivedOrigin => {
                return Err(unadmitted(Unadmitted::InvalidIdentity));
            }
        }
        reader.finish()?;
        Ok(reader.projected())
    })
}

pub(super) fn nominal_coordinates<'text, V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'text>,
    visitor: &mut V,
) -> Result<(OwnerForm, Option<[u8; 32]>, std::borrow::Cow<'text, str>)> {
    let (owner, digest) = owner(reader, visitor)?;
    reader.expect(b',')?;
    let path = reader.atom(Label::Path, visitor)?;
    Ok((owner, digest, path))
}

fn nominal<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    let (owner, digest, path) = nominal_coordinates(reader, visitor)?;
    visitor.nominal_declaration(owner, digest, &path)
}

fn compiler_type<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    reader.opaque(Label::Atom, visitor)
}

fn placed_field<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    type_identity(reader, visitor)?;
    reader.expect(b',')?;
    match reader.peek::<Label>() {
        Some(Label::Member) => reader.opaque(Label::Member, visitor),
        _ => reader.opaque(Label::Field, visitor),
    }
}

fn owner_digest<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result<[u8; 32]> {
    let hexadecimal = reader.leaf_byte_atom(visitor)?;
    if hexadecimal.len() != 64 {
        return Err(Error::MalformedIdentity);
    }
    let mut digest = [0; 32];
    for (output, pair) in digest
        .iter_mut()
        .zip(hexadecimal.as_bytes().as_chunks::<2>().0)
    {
        let value = |byte| {
            if byte <= b'9' {
                byte - b'0'
            } else {
                byte - b'a' + 10
            }
        };
        *output = (value(pair[0]) << 4) | value(pair[1]);
    }
    Ok(digest)
}

fn owner<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result<(OwnerForm, Option<[u8; 32]>)> {
    let start = reader.position();
    let form = reader.production::<OwnerForm>()?;
    match form {
        OwnerForm::Package => {
            let digest = owner_digest(reader, visitor)?;
            // All-zero digest is the sentinel for an absent package key and is never valid on the wire.
            if digest == [0; 32] {
                return Err(Error::MalformedIdentity);
            }
            visitor.package_owner(digest)?;
            Ok((form, Some(digest)))
        }
        OwnerForm::ToolchainSource => {
            let digest = owner_digest(reader, visitor)?;
            if reader.projects_owners() {
                reader.replace_owner(start, super::encoding::bare(OwnerForm::Toolchain));
            }
            Ok((form, Some(digest)))
        }
        OwnerForm::Toolchain => {
            visitor.descriptive_toolchain_owner()?;
            Ok((form, None))
        }
        OwnerForm::Unresolved => Err(unadmitted(Unadmitted::InvalidIdentity)),
    }
}

pub(super) fn constraint<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    match reader.production::<ConstraintForm>()? {
        ConstraintForm::ArithmeticDomain => compound(reader, visitor, |reader, visitor| {
            reader.opaque(Label::Name, visitor)
        }),
        ConstraintForm::DeclaredDomain => compound(reader, visitor, declared_domain),
        ConstraintForm::CompilerDomain => compound(reader, visitor, compiler_domain),
    }
}

fn declared_domain<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    let start = reader.position();
    let name = reader.atom(Label::Name, visitor)?;
    let projected = if name.as_bytes().contains(&b'(') {
        let mut nested = Reader::new(&name);
        nested.project_owners(reader.projects_owners());
        if nested.peek_compound::<ConstraintForm>() == Some(ConstraintForm::DeclaredDomain) {
            constraint(&mut nested, visitor)?;
            nested.finish()?;
            nested.projected()
        } else {
            project_name(
                &name,
                visitor,
                reader.callable_regions,
                reader.projects_owners(),
            )?
        }
    } else {
        project_name(
            &name,
            visitor,
            reader.callable_regions,
            reader.projects_owners(),
        )?
    };
    if let Some(projected) = projected {
        reader.replace_owner(start, super::encoding::atom(Label::Name, &projected));
    }
    while reader.next(b',') {
        reader.expect(b',')?;
        index::static_argument(reader, visitor)?;
    }
    Ok(())
}

fn compiler_domain<V: TypeIdentityPackageOwnerVisitor + ?Sized>(
    reader: &mut Reader<'_>,
    visitor: &mut V,
) -> Result {
    let family = reader.atom(Label::Family, visitor)?;
    let family = DomainFamily::parse(&family).ok_or(Error::MalformedIdentity)?;
    reader.expect(b',')?;
    match family {
        DomainFamily::Value => reader.opaque(Label::Domain, visitor),
        DomainFamily::OmegaLayout => {
            reader.opaque(Label::Grammar, visitor)?;
            while reader.next(b',') {
                reader.expect(b',')?;
                reader.expect_tag(Label::Schema)?;
                compound(reader, visitor, type_identity)?;
            }
            Ok(())
        }
    }
}
