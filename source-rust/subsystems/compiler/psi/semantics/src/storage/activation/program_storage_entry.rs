// Recovers and verifies the bundled `Extent::Granted` linear domain and non-wrapping address-range predicate required by `ProgramStorageEntry::enter` without ever introducing a new grant.

use application_identity::type_identity::encoding::{
    CoordinateTag, atom, bare, byte_atom, compound,
};
use application_identity::type_identity::vocabulary::{
    ConstraintForm, Label, NameForm, OwnerForm, TypeForm,
};
use language_core::bundled_files::core_revision;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, IntegerMathLiteral, IntegerMathTerm,
    IntegerSign, IntegerType, IntegerValue, PlaceId, Proposition, ScalarTerm, ScalarType,
    StructuralDomainId, StructuralFieldId, StructuralTypeId,
};
use std::sync::OnceLock;
use terminal_psi::{
    NominalDeclarationIdentity, StructuralAccess, StructuralFieldDeclaration, StructuralFieldType,
    StructuralMultiplicity, StructuralParameterDeclaration, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalIdentityIndex, TerminalModule,
};

const GRANTED: &str = "Extent::Granted";
pub const SURFACE_GRANT: &str = "toolchain:product::Extent::Granted";

pub(crate) fn bundled_extent_declaration(path: &str) -> String {
    compound(
        NameForm::Nominal,
        [
            byte_atom(OwnerForm::ToolchainSource, &core_revision::EXTENT),
            atom(Label::Path, path),
        ],
    )
}

fn nominal(path: &str) -> String {
    compound(
        NameForm::Nominal,
        [bare(OwnerForm::Toolchain), atom(Label::Path, path)],
    )
}

fn carrier() -> String {
    compound(TypeForm::Named, [atom(Label::Name, &nominal("Extent"))])
}

fn domain(name: &str) -> String {
    compound(ConstraintForm::DeclaredDomain, [atom(Label::Name, name)])
}

pub(crate) fn surface_parameter() -> String {
    let ty = compound(TypeForm::Constrained, [carrier(), domain(SURFACE_GRANT)]);
    compound(
        CoordinateTag::Parameter,
        [
            atom(CoordinateTag::Mutable, "no"),
            atom(CoordinateTag::Const, "no"),
            ty,
        ],
    )
}

/// The source-owned address and length underlying the checked no-wrap predicate.
pub fn extent_fields<'m>(
    module: &TerminalModule,
    carrier: &'m StructuralTypeDeclaration,
) -> Result<
    (
        &'m StructuralFieldDeclaration,
        &'m StructuralFieldDeclaration,
    ),
    &'static str,
> {
    let StructuralTypeShape::Record { fields, .. } = &carrier.shape else {
        return Err("storage entry requires the checked Extent record");
    };
    let [base, length] = fields.as_slice() else {
        return Err("storage entry requires the Extent base and length fields");
    };
    for (field, name, ty) in [
        (base, "base", IntegerType::address(64).unwrap()),
        (
            length,
            "length",
            IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
        ),
    ] {
        if field.relevance.is_erased()
            || module.identities.text(field.identity) != Some(name)
            || field.field_type != StructuralFieldType::Scalar(ScalarType::Integer(ty))
        {
            return Err("the checked Extent layout lost its address base or unsigned length");
        }
    }
    Ok((base, length))
}

pub struct ProgramStorageGrant {
    pub declared_type: TerminalIdentityIndex, // Interned constrained `Extent` parameter type identity.
    carrier: StructuralTypeId, // Verified linear `toolchain::Extent` record declaration.
    domain: StructuralDomainId, // Unique bundled `Extent::Granted` domain authorizing the boundary.
    base: StructuralFieldId,   // 64-bit address `base` field of `Extent`.
    length: StructuralFieldId, // 64-bit unsigned `length` field of `Extent`.
}

struct ProgramStorageGrantKeys {
    carrier_key: String,
    domain_key: String,
    owner_key: String,
    checked_key: String,
}

fn program_storage_grant_keys() -> &'static ProgramStorageGrantKeys {
    static KEYS: OnceLock<ProgramStorageGrantKeys> = OnceLock::new();
    KEYS.get_or_init(|| {
        let carrier_key = carrier();
        let owned = compound(
            CoordinateTag::Declaration,
            [
                atom(CoordinateTag::Path, GRANTED),
                compound(CoordinateTag::Owner, [carrier_key.clone()]),
            ],
        );
        let domain_key = bundled_extent_declaration(&owned);
        let owner_key = bundled_extent_declaration("ProgramStorageEntry::enter");
        let checked_key = compound(
            TypeForm::Constrained,
            [
                carrier_key.clone(),
                self::domain(&self::domain(&nominal(GRANTED))),
            ],
        );
        ProgramStorageGrantKeys {
            carrier_key,
            domain_key,
            owner_key,
            checked_key,
        }
    })
}

impl ProgramStorageGrant {
    pub fn from_module(
        module: &TerminalModule,
        requirement: TerminalIdentityIndex,
    ) -> Result<Self, &'static str> {
        let identities = &module.identities;
        let keys = program_storage_grant_keys();
        let domain_identity = identities
            .index_of(&keys.domain_key)
            .ok_or("storage entry lost its bundled grant domain")?;
        let owner = identities
            .index_of(&keys.owner_key)
            .map(NominalDeclarationIdentity::new)
            .ok_or("storage entry lost the bundled requirement owner")?;
        let mut domains = module
            .types
            .structural_domains
            .iter()
            .filter(|d| d.identity == domain_identity);
        let (Some(domain), None) = (domains.next(), domains.next()) else {
            return Err("storage entry needs a unique granted domain declaration");
        };
        let carrier = module
            .structural_type(domain.carrier)
            .ok_or("storage entry lost the granted carrier")?;
        if !carrier.owns_linear_claim
            || carrier.multiplicity != StructuralMultiplicity::Linear
            || identities.text(carrier.declaration_identity) != Some("toolchain::Extent")
            || identities.text(carrier.identity) != Some(keys.carrier_key.as_str())
            || domain.subject_identity != carrier.identity
            || !domain.authorizes_boundary_requirement(requirement, Some(&owner))
        {
            return Err("storage entry grant has a substituted carrier or issuer");
        }
        let declared_type = identities
            .index_of(&keys.checked_key)
            .ok_or("storage entry lost its declared granted parameter type")?;
        let (base, length) = extent_fields(module, carrier)?;
        let grant = Self {
            declared_type,
            carrier: carrier.id,
            domain: domain.id,
            base: base.id,
            length: length.id,
        };
        if !domain.complete_predicate_theory
            || !domain
                .predicate
                .as_ref()
                .is_some_and(|predicate| predicate.proposition == grant.no_wrap(predicate.subject))
        {
            return Err("storage entry grant lost its declared non-wrapping address range");
        }
        Ok(grant)
    }

    pub(crate) fn no_wrap(&self, root: PlaceId) -> Proposition {
        let field = |field, scalar_type| {
            Box::new(IntegerMathTerm::Embed(Box::new(ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Current,
                root,
                path: vec![CanonicalStructuralPathSegment::Field(field)],
                scalar_type,
            })))
        };
        Proposition::IntegerMathLessOrEqual(
            IntegerMathTerm::Add(
                field(self.base, IntegerType::address(64).unwrap()),
                field(
                    self.length,
                    IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                ),
            ),
            IntegerMathTerm::IntegerLiteral(IntegerMathLiteral::from_integer_value(
                IntegerValue::Unsigned(1u128 << 64),
            )),
        )
    }

    pub fn accepts(&self, ordinal: usize, formal: &StructuralParameterDeclaration) -> bool {
        formal.position as usize == ordinal
            && formal.structural_type == self.carrier
            && formal.multiplicity == StructuralMultiplicity::Linear
            && formal.access == StructuralAccess::Owned
            && formal.qualifications == [self.domain]
            && formal.projected_qualifications.is_empty()
            && formal.additional_input_qualifications.is_empty()
    }
}
