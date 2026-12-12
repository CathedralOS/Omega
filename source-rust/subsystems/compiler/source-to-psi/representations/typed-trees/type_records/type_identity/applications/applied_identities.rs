use super::constraint_identity::{atom, compound};
use super::coordinates::CoordinateTag;
use super::identity_context::{
    self, TypeIdentityContext, TypeIdentityQualification, normalize_type_identity,
};
use super::lifetime_parameters::LifetimeParameterIdentity;
use super::normalized_identities::NormalizedTypeIdentity;
use super::typed_trees_methods::TypeIdentityRequest;
use super::{program_intern_type_identity, substitution};
use crate::source_state::TypedTrees;
use crate::source_state::types::TypeReferenceHandle;
use std::cell::Cell;
use symbols::SymbolHandle;

/// A domain's declaration determines whether an argument names a type or a
/// static value. Signatures and the published domain identity use the same role.
pub(crate) fn normalized_domain_index(
    program: &TypedTrees,
    parameter: &crate::source_state::data::TypeParameter,
    argument: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> String {
    use crate::source_state::data::TypeParameterKind;
    let argument = match parameter.kind {
        TypeParameterKind::Type => IndexIdentityArgument::TypeArgument(argument),
        TypeParameterKind::Const { .. } | TypeParameterKind::Value { .. } => {
            IndexIdentityArgument::TypeReference(argument)
        }
        _ => return substitution::rejected(context),
    };
    substitution::index_argument(program, argument, context)
}

#[derive(Clone, Copy)]
pub enum IndexIdentityArgument<'argument> {
    TypeArgument(TypeReferenceHandle),
    TypeReference(TypeReferenceHandle),
    Expression(crate::source_state::expression::ExpressionHandle),
    Subject(SymbolHandle),
    FieldProjection {
        receiver: crate::source_state::expression::ExpressionHandle,
        field: SymbolHandle,
    },
    StaticArgument(&'argument crate::source_state::expression::StaticMachineArgument),
}

#[derive(Clone, Copy)]
pub struct AppliedTypeIdentityScope<'argument> {
    pub declaration: SymbolHandle,
    /// The declaration where the supplied arguments were written.
    pub argument_owner: SymbolHandle,
    pub arguments: &'argument [(SymbolHandle, IndexIdentityArgument<'argument>)],
    pub lifetimes: &'argument [(String, String)],
}

pub fn applied_type_identity(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
) -> Option<NormalizedTypeIdentity> {
    qualified_applied_type_identity(
        program,
        reference,
        lexical_owner,
        lexical_owner,
        scopes,
        TypeIdentityQualification::Ordinary,
        &[],
        None,
    )
}

pub fn applied_type_identity_in_region_scope(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    receiving_owner: SymbolHandle,
    argument_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    resolved_lifetimes: &[(LifetimeParameterIdentity, LifetimeParameterIdentity)],
) -> Option<NormalizedTypeIdentity> {
    qualified_applied_type_identity(
        program,
        reference,
        receiving_owner,
        argument_owner,
        scopes,
        TypeIdentityQualification::Ordinary,
        resolved_lifetimes,
        None,
    )
}

pub fn applied_index_identity(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
) -> Option<NormalizedTypeIdentity> {
    applied_index_identity_with_records(program, argument, lexical_owner, scopes, None)
}

pub(crate) fn applied_index_identity_with_records(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    operation_records: Option<&super::OperationRecordTable>,
) -> Option<NormalizedTypeIdentity> {
    qualified_applied_index_identity(
        program,
        argument,
        lexical_owner,
        scopes,
        TypeIdentityQualification::Ordinary,
        &[],
        operation_records,
        None,
    )
}

use super::identity_context::SignatureRegion;

/// Canonicalize captured lifetimes encountered while encoding a boundary
/// service application to sequential schema binders (`region(owner(schema), ordinal(k))`)
/// in encounter order. Different callers supplying their own lifetime
/// parameters produce one canonical service identity while preserving
/// equality vs distinctness of region positions (`Pair<'a, 'a>` vs `Pair<'a, 'b>`).
pub(crate) struct CanonicalServiceRegions {
    captured: std::cell::RefCell<Vec<LifetimeParameterIdentity>>,
}

impl CanonicalServiceRegions {
    pub(crate) fn new() -> Self {
        Self {
            captured: std::cell::RefCell::new(Vec::new()),
        }
    }

    pub(crate) fn project_application(&self, region: SignatureRegion) -> SignatureRegion {
        match region {
            SignatureRegion::Captured(identity) => {
                let mut captured = self.captured.borrow_mut();
                let ordinal = match captured.iter().position(|existing| *existing == identity) {
                    Some(ordinal) => ordinal,
                    None => {
                        let ordinal = captured.len();
                        captured.push(identity);
                        ordinal
                    }
                };
                SignatureRegion::Bound(ordinal)
            }
            other => other,
        }
    }

    /// Project regions for a requirement signature inside a canonical service
    /// schema: captured service regions keep ordinals `0..K`, while the
    /// method's own lifetime binders and elided regions shift to `K..` so they
    /// never collide with captured service regions.
    pub(crate) fn project_method(&self, region: SignatureRegion) -> SignatureRegion {
        let captured = self.captured.borrow();
        let captured_count = captured.len();
        match region {
            SignatureRegion::Bound(ordinal) => SignatureRegion::Bound(ordinal + captured_count),
            SignatureRegion::Captured(identity) => {
                if let Some(ordinal) = captured.iter().position(|existing| *existing == identity) {
                    SignatureRegion::Bound(ordinal)
                } else {
                    SignatureRegion::Captured(identity)
                }
            }
            other => other,
        }
    }
}

pub fn portable_applied_index_identity(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
) -> Option<NormalizedTypeIdentity> {
    portable_applied_index_identity_with_region_projection(
        program,
        argument,
        lexical_owner,
        scopes,
        None,
    )
}

pub(crate) fn portable_applied_index_identity_with_region_projection(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    signature_region_projection: Option<&dyn Fn(SignatureRegion) -> SignatureRegion>,
) -> Option<NormalizedTypeIdentity> {
    qualified_applied_index_identity(
        program,
        argument,
        lexical_owner,
        scopes,
        TypeIdentityQualification::PackageQualified,
        &[],
        None,
        signature_region_projection,
    )
}

#[allow(clippy::too_many_arguments)]
fn qualified_applied_index_identity(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    qualification: TypeIdentityQualification,
    resolved_lifetimes: &[(LifetimeParameterIdentity, LifetimeParameterIdentity)],
    operation_records: Option<&super::OperationRecordTable>,
    signature_region_projection: Option<&dyn Fn(SignatureRegion) -> SignatureRegion>,
) -> Option<NormalizedTypeIdentity> {
    let invalid = Cell::new(false);
    let identity = substitution::index_argument(
        program,
        argument,
        &TypeIdentityContext {
            operation_records,
            application_scopes: scopes,
            resolved_lifetimes,
            signature_region_projection,
            application_owner: lexical_owner,
            qualification,
            invalid_application: Some(&invalid),
            encountered_elided_regions: Some(&invalid),
            invalid_index_argument: Some(&invalid),
            ..TypeIdentityContext::default()
        },
    );
    (!invalid.get()).then_some(program_intern_type_identity(program, identity))
}

pub fn portable_applied_type_identity(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
) -> Option<NormalizedTypeIdentity> {
    portable_applied_type_identity_with_region_projection(
        program,
        reference,
        lexical_owner,
        scopes,
        None,
    )
}

pub(crate) fn portable_applied_type_identity_with_region_projection(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    signature_region_projection: Option<&dyn Fn(SignatureRegion) -> SignatureRegion>,
) -> Option<NormalizedTypeIdentity> {
    qualified_applied_type_identity(
        program,
        reference,
        lexical_owner,
        lexical_owner,
        scopes,
        TypeIdentityQualification::PackageQualified,
        &[],
        signature_region_projection,
    )
}

/// The omitted input regions of a bound type belong to that parameter.
/// Keep the same binding and occurrence ordinals used when substituting it
/// into the callable signature. An application identity supplies no loan.
pub(crate) fn portable_bound_type_argument_identity(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    owner: SymbolHandle,
    binding: usize,
) -> Option<NormalizedTypeIdentity> {
    if let Some(identity) = portable_applied_type_identity(program, reference, owner, &[]) {
        return Some(identity);
    }
    let invalid = Cell::new(false);
    let elision = identity_context::SignatureElision::inputs(0);
    let identity = normalize_type_identity(
        program,
        reference,
        &TypeIdentityContext {
            application_owner: owner,
            application_argument_owner: owner,
            qualification: TypeIdentityQualification::PackageQualified,
            require_owned_substitution_regions: true,
            signature_elision: Some(&elision),
            signature_argument: Some(binding),
            invalid_application: Some(&invalid),
            encountered_elided_regions: Some(&invalid),
            invalid_index_argument: Some(&invalid),
            ..TypeIdentityContext::default()
        },
    );
    (!invalid.get()).then_some(identity)
}

/// Descriptions retain declared lifetime relationships, including elision,
/// with the actual supplying scope and requested nominal qualification.
/// This produces descriptive data; portable/static clients keep their own
/// concrete-region requirement through the same normalization owner.
pub fn descriptive_type_identity_in_region_scope(
    program: &TypedTrees,
    request: TypeIdentityRequest<'_>,
    receiving_owner: SymbolHandle,
    argument_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    resolved_lifetimes: &[(LifetimeParameterIdentity, LifetimeParameterIdentity)],
) -> Option<NormalizedTypeIdentity> {
    let invalid = Cell::new(false);
    let elided = Cell::new(false);
    let identity = normalize_type_identity(
        program,
        request.type_reference,
        &TypeIdentityContext {
            binders: request.binders,
            substitutions: request.substitutions,
            qualification: request.qualification,
            application_scopes: scopes,
            application_owner: receiving_owner,
            application_argument_owner: argument_owner,
            resolved_lifetimes,
            invalid_application: Some(&invalid),
            // Elision remains explicit descriptive information. Missing named
            // scopes and malformed applications still set `invalid`.
            encountered_elided_regions: Some(&elided),
            invalid_index_argument: Some(&invalid),
            ..TypeIdentityContext::default()
        },
    );
    (!invalid.get()).then_some(identity)
}

#[allow(clippy::too_many_arguments)]
fn qualified_applied_type_identity(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    lexical_owner: SymbolHandle,
    argument_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    qualification: TypeIdentityQualification,
    resolved_lifetimes: &[(LifetimeParameterIdentity, LifetimeParameterIdentity)],
    signature_region_projection: Option<&dyn Fn(SignatureRegion) -> SignatureRegion>,
) -> Option<NormalizedTypeIdentity> {
    let invalid = Cell::new(false);
    let identity = normalize_type_identity(
        program,
        reference,
        &TypeIdentityContext {
            application_scopes: scopes,
            resolved_lifetimes,
            signature_region_projection,
            application_owner: lexical_owner,
            application_argument_owner: argument_owner,
            qualification,
            invalid_application: Some(&invalid),
            encountered_elided_regions: Some(&invalid),
            invalid_index_argument: Some(&invalid),
            ..TypeIdentityContext::default()
        },
    );
    (!invalid.get()).then_some(identity)
}

pub fn applied_lifetime_identity(
    program: &TypedTrees,
    name: &str,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
) -> Option<NormalizedTypeIdentity> {
    qualified_applied_lifetime_identity(
        program,
        name,
        lexical_owner,
        scopes,
        TypeIdentityQualification::Ordinary,
        None,
    )
}

pub fn portable_applied_lifetime_identity(
    program: &TypedTrees,
    name: &str,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
) -> Option<NormalizedTypeIdentity> {
    portable_applied_lifetime_identity_with_region_projection(
        program,
        name,
        lexical_owner,
        scopes,
        None,
    )
}

pub(crate) fn portable_applied_lifetime_identity_with_region_projection(
    program: &TypedTrees,
    name: &str,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    signature_region_projection: Option<&dyn Fn(SignatureRegion) -> SignatureRegion>,
) -> Option<NormalizedTypeIdentity> {
    qualified_applied_lifetime_identity(
        program,
        name,
        lexical_owner,
        scopes,
        TypeIdentityQualification::PackageQualified,
        signature_region_projection,
    )
}

fn qualified_applied_lifetime_identity(
    program: &TypedTrees,
    name: &str,
    lexical_owner: SymbolHandle,
    scopes: &[AppliedTypeIdentityScope<'_>],
    qualification: TypeIdentityQualification,
    signature_region_projection: Option<&dyn Fn(SignatureRegion) -> SignatureRegion>,
) -> Option<NormalizedTypeIdentity> {
    let invalid = Cell::new(false);
    let identity = TypeIdentityContext {
        application_scopes: scopes,
        signature_region_projection,
        application_owner: lexical_owner,
        qualification,
        invalid_application: Some(&invalid),
        encountered_elided_regions: Some(&invalid),
        ..TypeIdentityContext::default()
    }
    .lifetime(program, name);
    (!invalid.get()).then_some(program_intern_type_identity(program, identity))
}

pub(crate) fn local_trait_application_identity(
    program: &TypedTrees,
    declaration: SymbolHandle,
    arguments: &[NormalizedTypeIdentity],
    lifetimes: &[NormalizedTypeIdentity],
) -> Option<NormalizedTypeIdentity> {
    let render = |identities: &[NormalizedTypeIdentity]| {
        identities
            .iter()
            .map(|identity| program.type_identity_text(*identity))
            .collect::<Option<Vec<_>>>()
    };
    let identity = compound(
        CoordinateTag::LocalTraitApplication,
        [
            atom(
                CoordinateTag::Declaration,
                &format!("{}:{}", declaration.arena_index(), declaration.generation()),
            ),
            compound(CoordinateTag::Arguments, render(arguments)?),
            compound(CoordinateTag::Lifetimes, render(lifetimes)?),
        ],
    );
    Some(program_intern_type_identity(program, identity))
}

pub(crate) fn local_trait_contract_identity(
    program: &TypedTrees,
    base: NormalizedTypeIdentity,
    refinements: &[NormalizedTypeIdentity],
) -> Option<NormalizedTypeIdentity> {
    if refinements.is_empty() {
        return Some(base);
    }
    let refinements =
        if refinements.len() == 1 || refinements.windows(2).all(|pair| pair[0] < pair[1]) {
            refinements
                .iter()
                .map(|identity| program.type_identity_text(*identity))
                .collect::<Option<Vec<_>>>()?
        } else {
            let mut sorted = refinements.to_vec();
            if !sorted.is_sorted() {
                sorted.sort_unstable();
            }
            sorted.dedup();
            sorted
                .iter()
                .map(|identity| program.type_identity_text(*identity))
                .collect::<Option<Vec<_>>>()?
        };
    Some(program_intern_type_identity(
        program,
        compound(
            CoordinateTag::LocalTraitContract,
            [
                program.type_identity_text(base)?,
                compound(CoordinateTag::Refinements, refinements),
            ],
        ),
    ))
}

pub(crate) fn portable_trait_application_identity(
    program: &TypedTrees,
    declaration: SymbolHandle,
    arguments: &[NormalizedTypeIdentity],
    lifetimes: &[NormalizedTypeIdentity],
) -> Option<NormalizedTypeIdentity> {
    let path = program.symbols.display_path(declaration, "::");
    if !declaration.is_valid() || path.is_empty() {
        return None;
    }
    let coordinate = TypeIdentityContext {
        qualification: TypeIdentityQualification::PackageQualified,
        ..TypeIdentityContext::default()
    }
    .qualify_non_binder_name(program, declaration, path);
    let render = |identities: &[NormalizedTypeIdentity]| {
        identities
            .iter()
            .map(|identity| program.type_identity_text(*identity))
            .collect::<Option<Vec<_>>>()
    };
    Some(program_intern_type_identity(
        program,
        compound(
            CoordinateTag::TraitApplication,
            [
                atom(CoordinateTag::Declaration, &coordinate),
                compound(CoordinateTag::Arguments, render(arguments)?),
                compound(CoordinateTag::Lifetimes, render(lifetimes)?),
            ],
        ),
    ))
}

pub fn normalized_index_identity(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    substitutions: &[(SymbolHandle, IndexIdentityArgument<'_>)],
) -> Option<String> {
    let invalid = Cell::new(false);
    let identity = substitution::index_argument(
        program,
        argument,
        &TypeIdentityContext {
            index_substitutions: substitutions,
            invalid_index_argument: Some(&invalid),
            ..TypeIdentityContext::default()
        },
    );
    (!invalid.get()).then_some(identity)
}

pub(crate) fn scoped_scalar_argument_matches(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    expected: crate::source_state::types::PrimitiveType,
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    scope_starts: &[usize],
) -> bool {
    substitution::scalar_argument_matches(
        program,
        IndexIdentityArgument::TypeReference(reference),
        &TypeIdentityContext {
            substitutions,
            substitution_scope_starts: scope_starts,
            ..TypeIdentityContext::default()
        },
        expected,
    )
}

pub(crate) fn scoped_index_identity(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    substitutions: &[(SymbolHandle, TypeReferenceHandle)],
    scope_starts: &[usize],
) -> Option<NormalizedTypeIdentity> {
    let invalid = Cell::new(false);
    let identity = substitution::index_argument(
        program,
        IndexIdentityArgument::TypeReference(reference),
        &TypeIdentityContext {
            substitutions,
            substitution_scope_starts: scope_starts,
            invalid_index_argument: Some(&invalid),
            ..TypeIdentityContext::default()
        },
    );
    (!invalid.get()).then(|| program_intern_type_identity(program, identity))
}

pub(crate) fn normalized_const_index_expression_identity(
    program: &TypedTrees,
    expression: crate::source_state::expression::ExpressionHandle,
) -> Option<String> {
    let invalid = Cell::new(false);
    let identity = identity_context::normalize_index_expression(
        program,
        expression,
        &identity_context::TypeIdentityContext {
            invalid_index_argument: Some(&invalid),
            ..identity_context::TypeIdentityContext::default()
        },
    );
    (!invalid.get()).then_some(identity)
}
