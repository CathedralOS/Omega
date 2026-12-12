use super::LifetimeParameterIdentity;
use crate::source_state::TypedTrees;
use crate::source_state::expression::{ExpressionHandle, ExpressionNode};
use crate::source_state::type_identity::substitution;
use crate::source_state::type_system::type_identity::constraint_identity::{
    atom, bare, byte_atom, compound, normalize_array_length, normalize_constrained_base,
    normalized_constraints,
};
use crate::source_state::type_system::type_identity::open_index_identity::{
    self, CanonicalIndex, CoreOperandCarrier,
};
use crate::source_state::types::{TypeReferenceHandle, TypeReferenceNode};
use crate::source_symbols::JoinedPath;
use application_identity::type_identity::vocabulary::IndexForm;
use application_identity::type_identity::vocabulary::Label;
use application_identity::type_identity::vocabulary::NameForm;
use application_identity::type_identity::vocabulary::OwnerForm;
use application_identity::type_identity::vocabulary::RegionForm;
use application_identity::type_identity::vocabulary::Spelled;
use application_identity::type_identity::vocabulary::TypeForm;
use std::cell::Cell;
use symbols::SymbolHandle;

use super::normalized_identities::{IdentityPart, IdentityPartRef, TypeIdentityId};

/// A compound identity whose parts are normalized, before the caller
/// chooses to intern it or only to read its text.
pub(crate) struct Composite {
    tag: &'static str,
    parts: Vec<IdentityPart>,
}

impl Composite {
    pub(crate) fn new(tag: impl Spelled, parts: impl IntoIterator<Item = IdentityPart>) -> Self {
        Self {
            tag: tag.spelling(),
            parts: parts.into_iter().collect(),
        }
    }

    pub(crate) fn intern(self, program: &TypedTrees) -> TypeIdentityId {
        program
            .type_identities
            .intern_composite(self.tag, self.parts)
    }

    pub(crate) fn text(self, program: &TypedTrees) -> String {
        program
            .type_identities
            .composite_text(self.tag, &self.parts)
    }
}

fn text_identity(program: &TypedTrees, text: String) -> TypeIdentityId {
    program.type_identities.intern(&text)
}

#[cfg(test)]
pub(crate) mod argument_roles_tests;
pub(crate) mod match_dispatch;

/// A callable's own regions are universally instantiated at each call.
/// Captured regions retain the exact declaration that supplied them.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum SignatureRegion {
    Bound(usize),
    Captured(LifetimeParameterIdentity),
    /// An omitted region of one fixed enclosing type argument. Its source
    /// application may choose any region; the callback must accept all of
    /// them while repeated uses of that type argument keep the same choice.
    Argument {
        binding: usize,
        ordinal: usize,
    },
}

pub(crate) struct SignatureTypeIdentityContext<'scope> {
    pub(crate) binders: Vec<(SymbolHandle, String)>,
    pub(crate) signature: (SymbolHandle, SymbolHandle),
    pub(crate) lifetime_owners: &'scope [(SymbolHandle, usize)],
    pub(crate) substitutions: &'scope [(SymbolHandle, TypeReferenceHandle)],
    pub(crate) region_projection: Option<&'scope dyn Fn(SignatureRegion) -> SignatureRegion>,
}

#[derive(Default)]
pub(crate) struct TypeIdentityContext<'binders> {
    pub(crate) portable_machine_applications:
        Option<&'binders super::portable_machine_applications::PortableMachineApplications>,
    pub(crate) operation_records:
        Option<&'binders super::portable_machine_applications::OperationRecordTable>,
    pub(crate) storage_value_indices: bool,
    // A formed member keeps the source computation that produced its settled argument.
    pub(crate) formation_source: bool,
    pub(crate) declared_carrier: bool,
    // Leave out the domains of every constrained type and keep everything
    // else, lifetimes included: the identity of the carrier a qualified
    // occurrence stores (`applied_carrier_identity_in_region_scope`).
    pub(crate) erase_constraints: bool,
    pub(crate) application_scopes: &'binders [super::AppliedTypeIdentityScope<'binders>],
    pub(crate) application_owner: SymbolHandle,
    pub(crate) application_argument_owner: SymbolHandle,
    pub(crate) resolved_lifetimes:
        &'binders [(LifetimeParameterIdentity, LifetimeParameterIdentity)],
    pub(crate) lifetime_binders: &'binders [(LifetimeParameterIdentity, usize)],
    pub(crate) active_runtime_call_expressions: &'binders [ExpressionHandle],
    pub(crate) active_callable_signatures:
        &'binders [&'binders crate::source_state::signature::StateSignature],
    pub(crate) callable_scope_owners: &'binders [(SymbolHandle, SymbolHandle)],
    pub(crate) callable_operand_shape: bool,
    pub(crate) structural_callable_identity: bool,
    // A complete declaration schema gives `result` one exact header owner.
    // Other identity requests keep their existing descriptive behavior.
    pub(crate) signature_owners: Option<(SymbolHandle, SymbolHandle)>,
    pub(crate) invalid_application: Option<&'binders Cell<bool>>,
    pub(crate) encountered_regions: Option<&'binders Cell<bool>>,
    // A description can retain elision without claiming a concrete region.
    // Existing checked identities point this observation at their error flag.
    pub(crate) encountered_elided_regions: Option<&'binders Cell<bool>>,
    // A requirement schema's declared types give each elided signature
    // position the lifetime stage 05 gives it, so a receiver can derive
    // the same loan groups from the schema alone.
    pub(crate) signature_elision: Option<&'binders SignatureElision>,
    pub(crate) signature_region_projection:
        Option<&'binders dyn Fn(SignatureRegion) -> SignatureRegion>,
    pub(crate) binders: &'binders [(SymbolHandle, String)],
    pub(crate) substitutions: &'binders [(SymbolHandle, TypeReferenceHandle)],
    // Caller type arguments retain their supplying regions. They must not
    // acquire a lifetime from the receiving signature's same-spelled tag.
    pub(crate) require_owned_substitution_regions: bool,
    pub(crate) signature_argument: Option<usize>,
    pub(crate) substitution_scope_starts: &'binders [usize],
    pub(crate) substitution_semantics: SubstitutionSemantics,
    pub(crate) active_const_substitutions: &'binders [SymbolHandle],
    pub(crate) index_substitutions:
        &'binders [(SymbolHandle, super::IndexIdentityArgument<'binders>)],
    pub(crate) invalid_index_argument: Option<&'binders Cell<bool>>,
    pub(crate) match_subjects:
        &'binders [arena::Handle<crate::source_state::expression::CompletedValueCapture>],
    pub(crate) exact_toolchain_sources: &'binders [(source_text::SourceId, [u8; 32])],
    pub(crate) missing_exact_nominal_owner: Option<&'binders Cell<bool>>,
    pub(crate) qualification: TypeIdentityQualification,
}

/// lifetimes.md, "Returned views": in a signature's inputs each elided
/// position is a fresh lifetime of the declaration; "For an elided
/// output, one unambiguous reference input supplies the relation", and
/// with none the result lifetime is chosen by the caller. Stage 05's
/// `Elision::Inputs` and `Elision::Result` read the same rule, counting
/// the distinct regions actually carried by the input types.
pub(crate) struct SignatureElision {
    /// The next schema ordinal a fresh lifetime takes.
    next: Cell<usize>,
    minted: Cell<usize>,
    position: Cell<ElidedPosition>,
}

#[derive(Clone, Copy)]
enum ElidedPosition {
    Inputs(InputRegions),
    Result(InputRegions),
}

#[derive(Clone, Copy)]
enum InputRegions {
    None,
    One(SignatureRegion),
    Several,
}

impl SignatureElision {
    /// Fresh lifetimes take ordinals from `first`, after every declared one.
    pub(crate) fn inputs(first: usize) -> Self {
        Self {
            next: Cell::new(first),
            minted: Cell::new(0),
            position: Cell::new(ElidedPosition::Inputs(InputRegions::None)),
        }
    }

    pub(crate) fn minted(&self) -> usize {
        self.minted.get()
    }

    fn observe_inputs(&self, regions: InputRegions) {
        if let ElidedPosition::Inputs(inputs) = self.position.get() {
            self.position
                .set(ElidedPosition::Inputs(match (inputs, regions) {
                    (InputRegions::None, regions) | (regions, InputRegions::None) => regions,
                    (InputRegions::One(left), InputRegions::One(right)) if left == right => inputs,
                    _ => InputRegions::Several,
                }));
        }
    }

    pub(crate) fn observe(&self, region: SignatureRegion) {
        self.observe_inputs(InputRegions::One(region));
    }

    pub(crate) fn enter_result(&self) {
        if let ElidedPosition::Inputs(regions) = self.position.get() {
            self.position.set(ElidedPosition::Result(regions));
        }
    }

    pub(crate) fn region(&self, argument: Option<usize>) -> Option<SignatureRegion> {
        match self.position.get() {
            ElidedPosition::Result(InputRegions::One(region)) => return Some(region),
            ElidedPosition::Result(InputRegions::Several) => return None,
            ElidedPosition::Inputs(_) | ElidedPosition::Result(InputRegions::None) => {}
        }
        let ordinal = self.next.get();
        self.next.set(ordinal + 1);
        self.minted.set(self.minted.get() + 1);
        let region = argument.map_or(SignatureRegion::Bound(ordinal), |binding| {
            SignatureRegion::Argument { binding, ordinal }
        });
        if matches!(self.position.get(), ElidedPosition::Result(_)) {
            self.position
                .set(ElidedPosition::Result(InputRegions::One(region)));
        }
        Some(region)
    }
}

use application_identity::type_identity::schema_region;

#[derive(Clone, Copy, Default)]
pub(crate) enum SubstitutionSemantics {
    #[default]
    Transitive,
    Simultaneous,
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub enum TypeIdentityQualification {
    #[default]
    Ordinary,
    PackageQualified,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum PackageQualifiedNominalOwner {
    Package([u8; 32]),
    ToolchainSource([u8; 32]),
    Toolchain,
    Unresolved,
}

impl PackageQualifiedNominalOwner {
    fn encode(self) -> String {
        match self {
            Self::Package(digest) => byte_atom(OwnerForm::Package, &digest),
            Self::ToolchainSource(digest) => byte_atom(OwnerForm::ToolchainSource, &digest),
            Self::Toolchain => bare(OwnerForm::Toolchain),
            Self::Unresolved => bare(OwnerForm::Unresolved),
        }
    }
}

impl TypeIdentityContext<'_> {
    pub(super) fn index_source(
        &self,
        program: &TypedTrees,
        expression: ExpressionHandle,
    ) -> Option<ExpressionHandle> {
        if !self.formation_source {
            return Some(expression);
        }
        let source = program.expression_table.materialization_source(expression);
        if source.is_valid() {
            program
                .expression_table
                .expression_is_valid(source)
                .then_some(source)
        } else {
            Some(expression)
        }
    }
    pub(crate) fn try_enter_type_operand(
        &self,
        program: &TypedTrees,
        reference: TypeReferenceHandle,
    ) -> Option<Self> {
        if self.invalid_application.is_none() || self.declared_carrier {
            return None;
        }
        let operand_owner = program
            .type_reference_table
            .operand_lifetime_owner(reference);
        if !operand_owner.is_valid()
            // An operand authored in the current declaration already has
            // its application frames, including applied enclosing traits.
            || operand_owner == self.application_owner
            || program
                .type_reference_table
                .has_resolved_operand_lifetimes(reference)
        {
            return None;
        }
        let application_scopes = if self.application_scopes.is_empty() {
            &[][..]
        } else {
            let target_owner = program.lifetime_declaration_owner(operand_owner);
            self.application_scopes
                .iter()
                .rposition(|scope| {
                    program.lifetime_declaration_owner(scope.declaration) == target_owner
                })
                .map_or(&[][..], |ordinal| &self.application_scopes[..=ordinal])
        };
        Some(Self {
            application_owner: operand_owner,
            application_scopes,
            ..*self
        })
    }

    /*
        Type equality names the value an implementation constructs, so two
        constructors of one value compare equal. A portable or
        package-qualified identity keeps the written constructor: it names
        the declaration an artifact depends on, and equal values must not
        lose the dependencies of the one actually used.
    */
    pub(crate) fn identifies_constructed_values(&self) -> bool {
        self.portable_machine_applications.is_none()
            && self.qualification == TypeIdentityQualification::Ordinary
    }

    pub(crate) fn applied_argument(
        &self,
        symbol: SymbolHandle,
    ) -> Option<(super::IndexIdentityArgument<'_>, Self)> {
        if !symbol.is_valid() {
            return None;
        }
        for (ordinal, scope) in self.application_scopes.iter().enumerate().rev() {
            if let Some((_, argument)) =
                scope.arguments.iter().find(|(binder, _)| *binder == symbol)
            {
                return Some((
                    *argument,
                    Self {
                        application_scopes: &self.application_scopes[..ordinal],
                        application_owner: scope.argument_owner,
                        application_argument_owner: scope.argument_owner,
                        ..*self
                    },
                ));
            }
        }
        None
    }

    pub(crate) fn lifetime(&self, program: &TypedTrees, name: &str) -> String {
        if self.structural_callable_identity {
            let mut owner = program.lifetime_declaration_owner(self.application_owner);
            let mut visited = Vec::new();
            while owner.is_valid() && !visited.contains(&owner) {
                visited.push(owner);
                let parameters = self
                    .active_callable_signatures
                    .iter()
                    .rev()
                    .find(|signature| signature.symbol == owner)
                    .map(|signature| signature.lifetime_parameters.as_slice())
                    .or_else(|| super::declaration_lifetime_parameters(program, owner));
                if let Some(ordinal) = parameters.and_then(|parameters| {
                    parameters
                        .iter()
                        .position(|parameter| parameter.as_str() == name)
                }) {
                    let region = LifetimeParameterIdentity {
                        declaration: owner,
                        ordinal,
                    };
                    if self
                        .lifetime_binders
                        .iter()
                        .any(|(bound, _)| *bound == region)
                    {
                        return self.encode_lifetime(program, region);
                    }
                    return self.resolved_lifetime(program, region);
                }
                let parent = self
                    .callable_scope_owners
                    .iter()
                    .rev()
                    .find(|(signature, _)| *signature == owner)
                    .map_or_else(
                        || program.declaration_scope_parent(owner),
                        |(_, lexical)| *lexical,
                    );
                owner = program.lifetime_declaration_owner(parent);
            }
        }
        if let Some((region, _)) = super::applied_lifetime_parameter_identity_with_supplier(
            program,
            self.application_owner,
            name,
            self.application_scopes,
        ) {
            return self.encode_lifetime(program, region);
        }
        if let Some(invalid) = self.invalid_application {
            invalid.set(true);
        }
        bare(RegionForm::Unresolved)
    }

    pub(crate) fn replacement_context(&self) -> Self {
        Self {
            substitutions: match self.substitution_semantics {
                SubstitutionSemantics::Transitive => self.substitutions,
                SubstitutionSemantics::Simultaneous => &[],
            },
            ..*self
        }
    }

    pub(crate) fn replacement_context_at(&self, replacement_ordinal: usize) -> Self {
        let Some((scope_ordinal, start)) = self
            .substitution_scope_starts
            .iter()
            .enumerate()
            .rev()
            .find(|(_, start)| **start <= replacement_ordinal)
        else {
            return self.replacement_context();
        };
        Self {
            substitutions: &self.substitutions[..*start],
            substitution_scope_starts: &self.substitution_scope_starts[..scope_ordinal],
            ..*self
        }
    }

    fn resolved_lifetime(&self, program: &TypedTrees, region: LifetimeParameterIdentity) -> String {
        let Some((region, _)) = super::apply_resolved_lifetime_parameter_identity(
            program,
            region,
            self.application_scopes,
        ) else {
            if let Some(invalid) = self.invalid_application {
                invalid.set(true);
            }
            return bare(RegionForm::Unresolved);
        };
        self.encode_lifetime(program, region)
    }

    pub(crate) fn encode_lifetime(
        &self,
        program: &TypedTrees,
        region: LifetimeParameterIdentity,
    ) -> String {
        let region = self
            .resolved_lifetimes
            .iter()
            .find(|(parameter, _)| *parameter == region)
            .map_or(region, |(_, argument)| *argument);
        // A stored callable's own binders are universal inside its type.
        // Callback comparison may instantiate the surrounding machine's
        // regions, but must not instantiate or exchange these inner binders
        // with captured outer regions. Keep their frame coordinates rigid.
        if self.require_owned_substitution_regions
            && let Some(depth) = self
                .active_callable_signatures
                .iter()
                .rposition(|signature| signature.symbol == region.declaration)
        {
            return compound(
                RegionForm::Region,
                [
                    atom(Label::Owner, &format!("callable:{depth}")),
                    atom(Label::Ordinal, &region.ordinal.to_string()),
                ],
            );
        }
        let region = self
            .lifetime_binders
            .iter()
            .find(|(parameter, _)| *parameter == region)
            .map_or(SignatureRegion::Captured(region), |(_, binder)| {
                SignatureRegion::Bound(*binder)
            });
        self.encode_signature_region(program, region)
    }

    pub(crate) fn encode_signature_region(
        &self,
        program: &TypedTrees,
        region: SignatureRegion,
    ) -> String {
        if let Some(elision) = self.signature_elision {
            elision.observe(region);
        }
        let region = self
            .signature_region_projection
            .map_or(region, |projection| projection(region));
        let region = match region {
            SignatureRegion::Bound(ordinal) => return schema_region(ordinal),
            SignatureRegion::Captured(region) => region,
            SignatureRegion::Argument { binding, ordinal } => {
                return compound(
                    RegionForm::Region,
                    [
                        atom(Label::Owner, &format!("argument:{binding}")),
                        atom(Label::Ordinal, &ordinal.to_string()),
                    ],
                );
            }
        };
        if self.qualification == TypeIdentityQualification::PackageQualified
            || self.structural_callable_identity
        {
            let identity = if self.portable_machine_applications.is_some()
                || self.structural_callable_identity
            {
                super::lifetime_parameters::portable_lifetime_parameter_identity_in_context(
                    program, region, self,
                )
            } else {
                super::lifetime_parameters::portable_lifetime_parameter_identity(program, region)
            };
            if let Some(identity) = identity {
                return identity;
            }
            if let Some(invalid) = self.invalid_application {
                invalid.set(true);
            }
            return bare(RegionForm::Unresolved);
        }
        compound(
            RegionForm::Region,
            [
                atom(
                    Label::Owner,
                    &format!(
                        "{}:{}",
                        region.declaration.arena_index(),
                        region.declaration.generation()
                    ),
                ),
                atom(Label::Ordinal, &region.ordinal.to_string()),
            ],
        )
    }

    fn elided_signature_region(&self, program: &TypedTrees) -> Option<String> {
        let region = self.signature_elision?.region(self.signature_argument)?;
        Some(self.encode_signature_region(program, region))
    }

    fn lifetime_slot(
        &self,
        program: &TypedTrees,
        name: &crate::source_state::name::Identifier,
        region: Option<LifetimeParameterIdentity>,
    ) -> String {
        if let Some(region) = region.filter(|region| region.declaration.is_valid()) {
            if self.structural_callable_identity
                && self
                    .lifetime_binders
                    .iter()
                    .any(|(bound, _)| *bound == region)
            {
                return self.encode_lifetime(program, region);
            }
            self.resolved_lifetime(program, region)
        } else {
            self.lifetime(program, name.as_str())
        }
    }

    pub(crate) fn name(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        fallback: &str,
    ) -> String {
        if (self.structural_callable_identity || self.signature_owners.is_some())
            && !symbol.is_valid()
        {
            return substitution::rejected(self);
        }
        if let Some((_, replacement)) = self
            .binders
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
        {
            return replacement.clone();
        }
        if !symbol.is_valid() && !fallback.contains("::") {
            let mut replacements = self.binders.iter().filter(|(candidate, _)| {
                candidate.is_valid() && program.symbols.name(*candidate) == fallback
            });
            if let Some((_, replacement)) = replacements.next() {
                if replacements.any(|(_, other)| other != replacement) {
                    return substitution::rejected(self);
                }
                return replacement.clone();
            }
        }
        self.qualify_non_binder_name_lazy(program, symbol, || {
            if symbol.is_valid() {
                let path = program.symbols.display_path(symbol, "::");
                if !path.is_empty() {
                    return path;
                }
            }
            fallback.to_owned()
        })
    }

    pub(crate) fn qualify_non_binder_name(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        path: String,
    ) -> String {
        self.qualify_non_binder_name_lazy(program, symbol, || path)
    }

    fn qualify_non_binder_name_lazy(
        &self,
        program: &TypedTrees,
        symbol: SymbolHandle,
        path: impl FnOnce() -> String,
    ) -> String {
        if let Some(projection) = self.portable_machine_applications
            && let Some(identity) = projection.nominal_name(program, symbol, self)
        {
            return identity;
        }
        match super::derived_declarations::nominal_name(program, symbol, self, false) {
            Ok(Some(identity)) => return identity,
            Err(reason) => {
                if let Some(missing) = self.missing_exact_nominal_owner {
                    missing.set(true);
                }
                return atom(NameForm::InvalidDerivedOrigin, reason);
            }
            Ok(None) => {}
        }
        if let Some(builtin_atom) = program.symbols.builtin_type_atom(symbol) {
            return if self.qualification == TypeIdentityQualification::Ordinary {
                path()
            } else {
                super::builtin_type_name(builtin_atom)
            };
        }
        let source_span = program.symbols.symbol_provenance_source_span(symbol);
        let source_file = source_span.and_then(|span| program.symbols.source_file(span));
        let package = source_file.and_then(|file| {
            (file.origin == source_admission::SourceOrigin::User)
                .then_some(file.package_identity)
                .flatten()
        });
        let is_toolchain = source_file.is_some_and(|file| file.origin.is_toolchain());
        if self.qualification == TypeIdentityQualification::Ordinary
            && package.is_none()
            && !is_toolchain
        {
            return path();
        }
        if let Some(foundation) = program.symbols.fixed_core_declaration_for_symbol(symbol) {
            return application_identity::type_identity::compiler_type_name(foundation.identity());
        }
        let owner = if let Some(package) = package {
            PackageQualifiedNominalOwner::Package(package.digest())
        } else if is_toolchain {
            source_span
                .and_then(|span| {
                    self.exact_toolchain_sources
                        .iter()
                        .find(|(source_id, _)| *source_id == span.source_id)
                        .map(|(_, digest)| *digest)
                })
                // A caller that requires an exact owner but did not pass this
                // source's digest gets the digest of the declaring file
                // itself: the same value a complete source list supplies.
                .or_else(|| {
                    self.missing_exact_nominal_owner?;
                    let file = source_file?;
                    program
                        .symbols
                        .toolchain_source_identity_digest(file.source_id)
                        .ok()
                })
                .map(PackageQualifiedNominalOwner::ToolchainSource)
                .unwrap_or_else(|| {
                    if let Some(missing) = self.missing_exact_nominal_owner {
                        missing.set(true);
                    }
                    PackageQualifiedNominalOwner::Toolchain
                })
        } else {
            if let Some(missing) = self.missing_exact_nominal_owner {
                missing.set(true);
            }
            PackageQualifiedNominalOwner::Unresolved
        };
        let path = match program.file_declaration_path_with_source(symbol, source_file, path()) {
            Ok(path) => path,
            Err(reason) => {
                if let Some(missing) = self.missing_exact_nominal_owner {
                    missing.set(true);
                }
                return atom(NameForm::InvalidDerivedOrigin, &reason);
            }
        };
        package_qualified_nominal_name(owner, &path)
    }
}

pub(crate) fn package_qualified_nominal_name(
    owner: PackageQualifiedNominalOwner,
    path: &str,
) -> String {
    compound(NameForm::Nominal, [owner.encode(), atom(Label::Path, path)])
}

fn elided_signature_lifetime_count(
    program: &TypedTrees,
    symbol: SymbolHandle,
    context: &TypeIdentityContext<'_>,
) -> usize {
    if context.signature_elision.is_none() {
        return 0;
    }
    if let Some(declaration) = program.unique_data_definition_by_symbol(symbol) {
        return declaration.lifetime_parameters.len();
    }
    if program.data_definition_by_symbol(symbol).is_some() {
        // An ambiguous declaration cannot supply a guessed empty arity.
        let _ = substitution::rejected(context);
    }
    0
}

fn generic_type_identity(
    program: &TypedTrees,
    symbol: SymbolHandle,
    name: &str,
    lifetimes: &[crate::source_state::name::Identifier],
    regions: &[LifetimeParameterIdentity],
    arguments: impl Iterator<Item = IdentityPart>,
    context: &TypeIdentityContext<'_>,
) -> Composite {
    let mut arguments = arguments.peekable();
    if context.declared_carrier && arguments.peek().is_none() {
        return Composite::new(
            TypeForm::Named,
            [IdentityPart::Text(normalize_const_or_nominal_name(
                program,
                symbol,
                name,
                Label::Name,
                context,
            ))],
        );
    }
    let include_regions = context.invalid_application.is_some()
        && !context.declared_carrier
        && !context.callable_operand_shape;
    let region_count = if !include_regions {
        0
    } else if lifetimes.is_empty() {
        elided_signature_lifetime_count(program, symbol, context)
    } else {
        lifetimes.len()
    };
    let mut parts = Vec::with_capacity(1 + region_count + arguments.size_hint().0);
    parts.push(IdentityPart::Text(atom(
        Label::Name,
        &context.name(program, symbol, name),
    )));
    if include_regions {
        if lifetimes.is_empty() {
            for _ in 0..region_count {
                parts.push(IdentityPart::Text(
                    context
                        .elided_signature_region(program)
                        .unwrap_or_else(|| substitution::rejected(context)),
                ));
            }
        } else {
            for (ordinal, lifetime) in lifetimes.iter().enumerate() {
                parts.push(IdentityPart::Text(context.lifetime_slot(
                    program,
                    lifetime,
                    regions.get(ordinal).copied(),
                )));
            }
        }
    }
    parts.extend(arguments);
    Composite {
        tag: TypeForm::Generic.spelling(),
        parts,
    }
}

fn generic_reference_identity<'program>(
    program: &'program TypedTrees,
    mut symbol: SymbolHandle,
    mut name: &'program crate::source_state::name::Identifier,
    lifetimes: &[crate::source_state::name::Identifier],
    regions: &[LifetimeParameterIdentity],
    mut arguments: arena::HandleSpan<TypeReferenceHandle>,
    context: &TypeIdentityContext<'_>,
) -> TypeIdentityId {
    if arguments.is_empty()
        && let Some(definition) = program.unique_data_definition_by_symbol(symbol)
        && program.data_type_parameters(definition).is_empty()
        && let Some(origin) = definition.generic_instance
        && program.type_reference_table.contains_type_reference(origin)
        && let TypeReferenceNode::Generic {
            base_symbol,
            base_name,
            arguments: origin_arguments,
            lifetime_arguments: origin_lifetimes,
        } = program.type_reference_table.type_reference(origin)
        && *base_symbol != symbol
    {
        if let Some(encountered) = context.encountered_regions
            && (!origin_lifetimes.is_empty()
                || program
                    .data_definition_by_symbol(*base_symbol)
                    .is_some_and(|declaration| !declaration.lifetime_parameters.is_empty()))
        {
            encountered.set(true);
        }
        symbol = *base_symbol;
        name = base_name;
        arguments = *origin_arguments;
    }
    let constructed = context.identifies_constructed_values();
    let owned_lifetimes: Option<Vec<_>>;
    let owned_regions: Option<Vec<_>>;
    let (lifetimes, regions) = if constructed && (!lifetimes.is_empty() || !regions.is_empty()) {
        if let Some(order) = program.implementation_canonical_lifetime_order(symbol) {
            owned_lifetimes = Some(
                order
                    .iter()
                    .filter_map(|&ordinal| lifetimes.get(ordinal as usize).cloned())
                    .collect(),
            );
            owned_regions = Some(
                order
                    .iter()
                    .filter_map(|&ordinal| regions.get(ordinal as usize).copied())
                    .collect(),
            );
        } else {
            owned_lifetimes = Some(
                lifetimes
                    .iter()
                    .enumerate()
                    .filter(|(ordinal, _)| {
                        program.application_lifetime_is_relevant(symbol, *ordinal)
                    })
                    .map(|(_, lifetime)| lifetime.clone())
                    .collect(),
            );
            owned_regions = Some(
                regions
                    .iter()
                    .enumerate()
                    .filter(|(ordinal, _)| {
                        program.application_lifetime_is_relevant(symbol, *ordinal)
                    })
                    .map(|(_, region)| *region)
                    .collect(),
            );
        }
        (
            owned_lifetimes.as_deref().unwrap_or(&[]),
            owned_regions.as_deref().unwrap_or(&[]),
        )
    } else {
        (lifetimes, regions)
    };
    let handles = program.type_reference_handles(arguments);
    let owned_arguments: Option<Vec<(usize, &TypeReferenceHandle)>> = if constructed {
        Some(
            if let Some(order) = program.implementation_canonical_parameter_order(symbol) {
                order
                    .iter()
                    .filter_map(|&ordinal| {
                        handles
                            .get(ordinal as usize)
                            .map(|argument| (ordinal as usize, argument))
                    })
                    .collect()
            } else {
                handles
                    .iter()
                    .enumerate()
                    .filter(|(ordinal, _)| {
                        program.application_argument_is_relevant(symbol, *ordinal)
                    })
                    .collect()
            },
        )
    } else {
        None
    };
    let arguments_empty = owned_arguments
        .as_ref()
        .map_or(handles.is_empty(), Vec::is_empty);
    let parameters = program.declaration_type_parameters(symbol);
    if constructed {
        symbol = program.implementation_value_head(symbol);
    }
    if arguments_empty
        && ((lifetimes.is_empty()
            && elided_signature_lifetime_count(program, symbol, context) == 0)
            || context.invalid_application.is_none()
            || context.declared_carrier)
    {
        let nominal =
            normalize_const_or_nominal_name(program, symbol, name.as_str(), Label::Name, context);
        return program.type_identities.intern_composite_parts(
            TypeForm::Named.spelling(),
            &[IdentityPartRef::Text(&nominal)],
        );
    }
    let normalize_argument = |(ordinal, argument): (usize, &TypeReferenceHandle)| {
        if context.storage_value_indices
            && parameters.get(ordinal).is_some_and(|parameter| {
                super::storage_identity::independent_value_index(program, symbol, parameter)
            })
        {
            return IdentityPart::Text(bare(TypeForm::Unit));
        }
        if context.invalid_application.is_some()
            && parameters.get(ordinal).is_some_and(|parameter| {
                matches!(
                    parameter.kind,
                    crate::source_state::data::TypeParameterKind::Machine { .. }
                ) && program.trait_argument_uses_index_value(&parameter.kind, *argument)
            })
        {
            return IdentityPart::Text(
                match program.static_operand_from_type_reference(*argument) {
                    Ok(selected) => substitution::index_argument(
                        program,
                        super::IndexIdentityArgument::StaticArgument(&selected),
                        context,
                    ),
                    Err(_) => substitution::rejected(context),
                },
            );
        }
        let is_index = parameters
            .get(ordinal)
            .is_some_and(|parameter| parameter.kind.is_const_or_value());
        if is_index {
            IdentityPart::Text(substitution::index_argument(
                program,
                super::IndexIdentityArgument::TypeReference(*argument),
                context,
            ))
        } else {
            IdentityPart::Identity(normalize_type_identity(program, *argument, context))
        }
    };
    if let Some(arguments) = owned_arguments {
        generic_type_identity(
            program,
            symbol,
            name.as_str(),
            lifetimes,
            regions,
            arguments.into_iter().map(normalize_argument),
            context,
        )
        .intern(program)
    } else {
        generic_type_identity(
            program,
            symbol,
            name.as_str(),
            lifetimes,
            regions,
            handles.iter().enumerate().map(normalize_argument),
            context,
        )
        .intern(program)
    }
}

pub(crate) fn static_nominal_argument_identity(
    program: &TypedTrees,
    argument: &crate::source_state::expression::StaticMachineArgument,
    context: &TypeIdentityContext<'_>,
) -> Option<String> {
    if argument
        .application
        .as_ref()
        .is_some_and(|application| application.member.is_valid())
    {
        return None;
    }
    if context.invalid_application.is_none()
        || !argument.symbol.is_valid()
        || !matches!(
            program.symbols.get(argument.symbol).kind,
            symbols::SymbolKind::Data
                | symbols::SymbolKind::BuiltinType
                | symbols::SymbolKind::TypeParameter
                | symbols::SymbolKind::ConformanceParameter
        )
    {
        return None;
    }
    if let Some((replacement, outer)) = context.applied_argument(argument.symbol) {
        return Some(substitution::index_argument(program, replacement, &outer));
    }
    if argument.application.is_none()
        && program
            .data_type_parameter_by_symbol(argument.symbol)
            .is_some_and(|binder| binder.kind.is_const_or_value())
    {
        return None;
    }
    let constructed = context.identifies_constructed_values();
    let head = if constructed {
        program.implementation_value_head(argument.symbol)
    } else {
        argument.symbol
    };
    if let Some(application) = &argument.application {
        let lifetimes = application
            .lifetime_arguments
            .iter()
            .enumerate()
            .filter(|(ordinal, _)| {
                !constructed || program.application_lifetime_is_relevant(argument.symbol, *ordinal)
            })
            .map(|(_, lifetime)| lifetime.clone())
            .collect::<Vec<_>>();
        let arguments = application
            .arguments
            .iter()
            .enumerate()
            .filter(|(ordinal, _)| {
                !constructed || program.application_argument_is_relevant(argument.symbol, *ordinal)
            })
            .map(|(_, argument)| {
                substitution::index_argument(
                    program,
                    super::IndexIdentityArgument::StaticArgument(argument),
                    context,
                )
            })
            .collect::<Vec<_>>();
        let binders_dropped = lifetimes.len() != application.lifetime_arguments.len()
            || arguments.len() != application.arguments.len();
        if (head != argument.symbol || binders_dropped)
            && lifetimes.is_empty()
            && arguments.is_empty()
        {
            return Some(compound(
                TypeForm::Named,
                [normalize_const_or_nominal_name(
                    program,
                    head,
                    "",
                    Label::Name,
                    context,
                )],
            ));
        }
        return Some(
            generic_type_identity(
                program,
                head,
                "",
                &lifetimes,
                &[],
                arguments.into_iter().map(IdentityPart::Text),
                context,
            )
            .text(program),
        );
    }
    if let Some(origin) = program
        .data_definition_by_symbol(argument.symbol)
        .and_then(|data| data.generic_instance)
    {
        return Some(normalize_type_reference(program, origin, context));
    }
    Some(compound(
        TypeForm::Named,
        [normalize_const_or_nominal_name(
            program,
            head,
            "",
            Label::Name,
            context,
        )],
    ))
}

/// The text of a type's identity, for a caller that spells it into
/// a larger text of its own.
pub(crate) fn normalize_type_reference(
    program: &TypedTrees,
    type_reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> String {
    let identity = normalize_type_identity(program, type_reference, context);
    program
        .type_identities
        .text(identity)
        .expect("a normalized identity was minted by the program's table")
        .to_owned()
}

/// The identity of a type under `context`. A compound type is composed
/// from its children's identities, so a type whose structure the program
/// has already met finds its identity without spelling its text again.
enum PendingIdentityFrame {
    Reference {
        form: TypeForm,
        region: Option<std::borrow::Cow<'static, str>>,
    },
    FixedArray {
        length: String,
    },
    Slice,
}

enum PendingFrames {
    Empty,
    One(PendingIdentityFrame),
    Two(PendingIdentityFrame, PendingIdentityFrame),
    Many(Vec<PendingIdentityFrame>),
}

impl PendingFrames {
    fn push(&mut self, frame: PendingIdentityFrame) {
        match std::mem::replace(self, Self::Empty) {
            Self::Empty => *self = Self::One(frame),
            Self::One(first) => *self = Self::Two(first, frame),
            Self::Two(first, second) => *self = Self::Many(vec![first, second, frame]),
            Self::Many(mut stack) => {
                stack.push(frame);
                *self = Self::Many(stack);
            }
        }
    }

    fn pop(&mut self) -> Option<PendingIdentityFrame> {
        match std::mem::replace(self, Self::Empty) {
            Self::Empty => None,
            Self::One(first) => Some(first),
            Self::Two(first, second) => {
                *self = Self::One(first);
                Some(second)
            }
            Self::Many(mut stack) => {
                let top = stack.pop();
                *self = Self::Many(stack);
                top
            }
        }
    }
}

pub(crate) fn normalize_type_identity(
    program: &TypedTrees,
    mut type_reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> TypeIdentityId {
    let mut frames = PendingFrames::Empty;
    let mut owned_context: Option<TypeIdentityContext<'_>> = None;
    let mut id = loop {
        let node = program.type_reference_table.type_reference(type_reference);
        let active = owned_context.as_ref().unwrap_or(context);
        let mut named_data: Option<Option<&crate::source_state::data::DataDefinition>> = None;
        if let Some(encountered) = active.encountered_regions
            && !encountered.get()
        {
            let has_regions = match node {
                TypeReferenceNode::Reference { .. } => true,
                TypeReferenceNode::Generic {
                    base_symbol,
                    lifetime_arguments,
                    ..
                } => {
                    !lifetime_arguments.is_empty()
                        || program
                            .data_definition_by_symbol(*base_symbol)
                            .is_some_and(|declaration| !declaration.lifetime_parameters.is_empty())
                        || program
                            .trait_definition_by_symbol(*base_symbol)
                            .is_some_and(|declaration| !declaration.lifetime_parameters.is_empty())
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    let data = program.data_definition_by_symbol(*symbol);
                    named_data = Some(data);
                    data.is_some_and(|declaration| !declaration.lifetime_parameters.is_empty())
                        || program
                            .trait_definition_by_symbol(*symbol)
                            .is_some_and(|declaration| !declaration.lifetime_parameters.is_empty())
                }
                _ => false,
            };
            if has_regions {
                encountered.set(true);
            }
        }
        if let Some(entered) = active.try_enter_type_operand(program, type_reference) {
            owned_context = Some(entered);
        }
        let context = owned_context.as_ref().unwrap_or(context);
        if let TypeReferenceNode::Named { symbol, .. } = node {
            if !context.application_scopes.is_empty()
                && let Some((argument, outer)) = context.applied_argument(*symbol)
            {
                break text_identity(
                    program,
                    substitution::index_argument(program, argument, &outer),
                );
            }
            if !context.index_substitutions.is_empty()
                && let Some((
                    _,
                    super::IndexIdentityArgument::TypeReference(reference)
                    | super::IndexIdentityArgument::TypeArgument(reference),
                )) = context
                    .index_substitutions
                    .iter()
                    .find(|(binder, _)| binder == symbol)
            {
                type_reference = *reference;
                let updated = TypeIdentityContext {
                    index_substitutions: &[],
                    ..*context
                };
                owned_context = Some(updated);
                continue;
            }
            let data = named_data.unwrap_or_else(|| program.data_definition_by_symbol(*symbol));
            if let Some(generic_instance) = data.and_then(|definition| definition.generic_instance)
                && generic_instance != type_reference
            {
                type_reference = generic_instance;
                continue;
            }
            if !context.substitutions.is_empty()
                && let Some((ordinal, (_, replacement))) = context
                    .substitutions
                    .iter()
                    .enumerate()
                    .rev()
                    .find(|(_, (candidate, _))| candidate == symbol)
                && *replacement != type_reference
            {
                let replacement_context = context.replacement_context_at(ordinal);
                // The actual type's omitted regions are universally arbitrary, but
                // fixed across every use of this binding, including the result.
                // They establish no storage or loan; owned named regions retain
                // their original declaration instead of entering this local scope.
                let argument_elision = SignatureElision::inputs(0);
                let replacement_context = if context.require_owned_substitution_regions {
                    let owner = program
                        .type_reference_table
                        .operand_lifetime_owner(*replacement);
                    TypeIdentityContext {
                        application_owner: owner,
                        application_argument_owner: owner,
                        application_scopes: &[],
                        signature_elision: Some(&argument_elision),
                        signature_argument: Some(ordinal),
                        ..replacement_context
                    }
                } else {
                    replacement_context
                };
                let identity = normalize_type_identity(program, *replacement, &replacement_context);
                if let Some(enclosing) = context.signature_elision
                    && let ElidedPosition::Inputs(inputs) = argument_elision.position.get()
                {
                    enclosing.observe_inputs(inputs);
                }
                break identity;
            }
        }
        match node {
            TypeReferenceNode::Reference {
                referee,
                access,
                lifetime,
            } => {
                // Reserve the outer reference binder before its referent.
                let region = context
                    .invalid_application
                    .filter(|_| !context.declared_carrier && !context.callable_operand_shape)
                    .and_then(|_| {
                        let first_operand_lifetime = || {
                            program
                                .type_reference_table
                                .operand_lifetimes(type_reference)
                                .first()
                                .copied()
                        };
                        let operand_lifetime = if !context.active_callable_signatures.is_empty()
                            && lifetime.is_none()
                        {
                            Some(first_operand_lifetime()?)
                        } else {
                            None
                        };
                        Some(lifetime.as_ref().map_or_else(
                            || {
                                if context.signature_elision.is_some() {
                                    if let Some(region) = context.elided_signature_region(program) {
                                        return std::borrow::Cow::Owned(region);
                                    }
                                } else if let Some(region) =
                                    operand_lifetime.or_else(first_operand_lifetime)
                                {
                                    return std::borrow::Cow::Owned(
                                        context.resolved_lifetime(program, region),
                                    );
                                }
                                if context.qualification
                                    == TypeIdentityQualification::PackageQualified
                                    && let Some(elided) = context.encountered_elided_regions
                                {
                                    elided.set(true);
                                }
                                std::borrow::Cow::Borrowed(RegionForm::Elided.spelling())
                            },
                            |lifetime| {
                                std::borrow::Cow::Owned(context.lifetime_slot(
                                    program,
                                    lifetime,
                                    first_operand_lifetime(),
                                ))
                            },
                        ))
                    });
                let form = match access {
                    language_core::ReferenceAccess::Shared => TypeForm::Reference,
                    language_core::ReferenceAccess::Mutable => TypeForm::MutableReference,
                    language_core::ReferenceAccess::WriteOnly => TypeForm::WriteOnlyReference,
                };
                frames.push(PendingIdentityFrame::Reference { form, region });
                type_reference = *referee;
                continue;
            }
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => {
                if context.declared_carrier || context.erase_constraints {
                    type_reference = *base_type;
                    continue;
                }
                let (base, mut all_constraints) =
                    normalize_constrained_base(program, *base_type, context);
                all_constraints.extend(normalized_constraints(program, *constraints, context));
                if all_constraints.len() > 1 {
                    if !all_constraints.is_sorted() {
                        all_constraints.sort_unstable();
                    }
                    all_constraints.dedup();
                }
                let mut parts = Vec::with_capacity(1 + all_constraints.len());
                parts.push(IdentityPart::Text(base));
                parts.extend(
                    all_constraints
                        .into_iter()
                        .map(|constraint| IdentityPart::Text(constraint.encode())),
                );
                break program
                    .type_identities
                    .intern_composite(TypeForm::Constrained.spelling(), parts);
            }
            TypeReferenceNode::FixedArray {
                element_type,
                length,
            } => {
                let length = normalize_array_length(program, type_reference, length, context);
                frames.push(PendingIdentityFrame::FixedArray { length });
                type_reference = *element_type;
                continue;
            }
            TypeReferenceNode::Slice { element_type } => {
                frames.push(PendingIdentityFrame::Slice);
                type_reference = *element_type;
                continue;
            }
            _ => break normalize_type_identity_other(program, type_reference, node, context),
        }
    };
    while let Some(frame) = frames.pop() {
        id = match frame {
            PendingIdentityFrame::Reference { form, region } => match region {
                Some(region) => program.type_identities.intern_composite_parts(
                    form.spelling(),
                    &[
                        IdentityPartRef::Identity(id),
                        IdentityPartRef::Text(&region),
                    ],
                ),
                None => program
                    .type_identities
                    .intern_composite_parts(form.spelling(), &[IdentityPartRef::Identity(id)]),
            },
            PendingIdentityFrame::FixedArray { length } => {
                program.type_identities.intern_composite_parts(
                    TypeForm::Array.spelling(),
                    &[
                        IdentityPartRef::Identity(id),
                        IdentityPartRef::Text(&length),
                    ],
                )
            }
            PendingIdentityFrame::Slice => program.type_identities.intern_composite_parts(
                TypeForm::Slice.spelling(),
                &[IdentityPartRef::Identity(id)],
            ),
        };
    }
    id
}

fn normalize_type_identity_other(
    program: &TypedTrees,
    type_reference: TypeReferenceHandle,
    node: &TypeReferenceNode,
    context: &TypeIdentityContext<'_>,
) -> TypeIdentityId {
    match node {
        TypeReferenceNode::Reference { .. }
        | TypeReferenceNode::Constrained { .. }
        | TypeReferenceNode::FixedArray { .. }
        | TypeReferenceNode::Slice { .. } => {
            unreachable!("handled iteratively by normalize_type_identity")
        }
        TypeReferenceNode::Generic {
            base_symbol,
            base_name,
            lifetime_arguments,
            arguments,
            ..
        } => generic_reference_identity(
            program,
            *base_symbol,
            base_name,
            lifetime_arguments,
            program
                .type_reference_table
                .operand_lifetimes(type_reference),
            *arguments,
            context,
        ),
        TypeReferenceNode::ConstExpression(expression) => {
            let expression = normalize_index_expression(program, *expression, context);
            program.type_identities.intern_composite_parts(
                TypeForm::IndexExpression.spelling(),
                &[IdentityPartRef::Text(&expression)],
            )
        }
        TypeReferenceNode::Callable { contract } => {
            // The callable type owns its invocation lifetimes; an outer
            // callback signature or type argument does not supply elision
            // for the callable's independent parameter/result contract.
            let nested = TypeIdentityContext {
                signature_elision: if context.require_owned_substitution_regions {
                    None
                } else {
                    context.signature_elision
                },
                signature_argument: if context.require_owned_substitution_regions {
                    None
                } else {
                    context.signature_argument
                },
                ..*context
            };
            text_identity(
                program,
                crate::source_state::runtime_callable_identity::normalize_contract(
                    program, *contract, &nested,
                )
                .unwrap_or_else(|_| substitution::rejected(context)),
            )
        }
        TypeReferenceNode::Named { symbol, name: _ }
            if (context.structural_callable_identity || context.signature_owners.is_some())
                && !symbol.is_valid() =>
        {
            text_identity(program, substitution::rejected(context))
        }
        TypeReferenceNode::Named { symbol, name }
            if elided_signature_lifetime_count(program, *symbol, context) != 0 =>
        {
            generic_reference_identity(
                program,
                *symbol,
                name,
                &[],
                &[],
                arena::HandleSpan::empty(),
                context,
            )
        }
        TypeReferenceNode::Named { symbol, name } => {
            if context.formation_source
                && let Some((family, argument)) = program
                    .type_reference_table
                    .integer_family_argument(type_reference)
            {
                return generic_type_identity(
                    program,
                    family,
                    program.symbols.name(family),
                    &[],
                    &[],
                    std::iter::once(IdentityPart::Identity(normalize_type_identity(
                        program, argument, context,
                    ))),
                    context,
                )
                .intern(program);
            }
            // A static machine argument in a call resolves to the machine's
            // entry state, while a type application names the machine itself;
            // both denote the same machine for type identity.
            let mut symbol = if context.identifies_constructed_values() {
                program.implementation_value_head(*symbol)
            } else {
                *symbol
            };
            if program.symbols.symbols().nodes().is_valid(symbol)
                && program.symbols.get(symbol).kind == symbols::SymbolKind::State
                && let Some((machine, _)) = program.unique_machine_by_entry_state_symbol(symbol)
            {
                symbol = machine.symbol;
            }
            let nominal = normalize_const_or_nominal_name(
                program,
                symbol,
                name.as_str(),
                Label::Name,
                context,
            );
            program.type_identities.intern_composite_parts(
                TypeForm::Named.spelling(),
                &[IdentityPartRef::Text(&nominal)],
            )
        }
        TypeReferenceNode::Unit => program.type_identities.intern(TypeForm::Unit.spelling()),
    }
}

fn formation_call_target(
    program: &TypedTrees,
    call: &crate::source_state::expression::TableCallExpression,
) -> SymbolHandle {
    // Preparation may replace the entry of a source application with a specialized
    // entry. Its original selection and explicit arguments still form the member.
    let Some(authored) = call.authored_call_binding else {
        return call.target_symbol;
    };
    let Some((machine, _)) = program.machine_by_entry_state_symbol(call.target_symbol) else {
        return call.target_symbol;
    };
    let Some(instance) = program.machine_specialization(machine.symbol) else {
        return call.target_symbol;
    };
    if let Some((selected, _)) = program.machine_by_entry_state_symbol(authored.selected)
        && instance.template == selected.symbol
        && program.specialization_binding_declaration(instance) == Ok(selected.symbol)
        && instance.conformance_arguments.is_empty()
        && instance.conformance_applications.is_empty()
        && program
            .expression_table
            .static_machine_application_is_valid(call.authored_machine_application)
        && program.static_machine_application_arguments(instance.binding_application)
            == program.static_machine_application_arguments(call.authored_machine_application)
    {
        authored.selected
    } else {
        call.target_symbol
    }
}

pub(crate) fn normalize_index_expression(
    program: &TypedTrees,
    expression: ExpressionHandle,
    context: &TypeIdentityContext<'_>,
) -> String {
    normalize_canonical_index(program, expression, context).identity
}

pub(crate) fn normalize_canonical_index(
    program: &TypedTrees,
    expression: ExpressionHandle,
    context: &TypeIdentityContext<'_>,
) -> CanonicalIndex {
    let Some(expression) = context.index_source(program, expression) else {
        return CanonicalIndex::rejected(context);
    };
    match program.expression_table.expression(expression) {
        ExpressionNode::Name(path) => {
            if context.structural_callable_identity
                && (path.reserved_result_of.is_valid()
                    || program.expression_table.names_reserved_result(expression))
            {
                if !program.expression_table.names_reserved_result(expression)
                    || !program
                        .symbols
                        .symbols()
                        .nodes()
                        .is_valid(path.reserved_result_of)
                {
                    return CanonicalIndex::rejected(context);
                }
                // A signature's reserved result uses its active frame
                // coordinate. Authenticate its owner and shape before
                // alpha-normalizing that declaration-owned binder.
                let Some(depth) = context
                    .active_callable_signatures
                    .iter()
                    .rposition(|signature| signature.symbol == path.reserved_result_of)
                else {
                    return CanonicalIndex::rejected(context);
                };
                return CanonicalIndex::opaque(
                    atom(IndexForm::ConstName, &format!("$C{depth}R")),
                    CoreOperandCarrier::Other,
                );
            }
            if let Some((machine, entry)) = context.signature_owners {
                if path.reserved_result_of.is_valid() {
                    return if path.reserved_result_of == machine || path.reserved_result_of == entry
                    {
                        CanonicalIndex::opaque(
                            atom(IndexForm::ConstName, "$result"),
                            CoreOperandCarrier::Other,
                        )
                    } else {
                        CanonicalIndex::rejected(context)
                    };
                }
                if program.expression_table.names_reserved_result(expression) {
                    return CanonicalIndex::rejected(context);
                }
            }
            if path.static_application.is_valid() {
                return match program
                    .expression_table
                    .static_member(path.static_application)
                {
                    Some(argument) => substitution::index_argument_canonical(
                        program,
                        crate::source_state::type_identity::IndexIdentityArgument::StaticArgument(
                            argument,
                        ),
                        context,
                    ),
                    None => CanonicalIndex::rejected(context),
                };
            }
            let members = program.expression_table.name_path_members(path.members);
            let fallback = members.joined_path();
            let symbol = if path.symbol.is_valid() {
                path.symbol
            } else if members.len() == 1 {
                path.head_symbol
            } else {
                SymbolHandle::invalid()
            };
            if (context.structural_callable_identity || context.signature_owners.is_some())
                && !symbol.is_valid()
            {
                return CanonicalIndex::rejected(context);
            }
            let canonical = substitution::index_canonical(program, symbol, &fallback, context)
                .unwrap_or_else(|| {
                    substitution::index_name_canonical(program, symbol, fallback.as_str(), context)
                });
            if program.pattern_component(expression) == Some(language_core::PatternComponent::Case)
            {
                CanonicalIndex::opaque(
                    compound(IndexForm::CaseComponent, [canonical.identity]),
                    CoreOperandCarrier::Other,
                )
            } else {
                canonical
            }
        }
        ExpressionNode::Binary(binary) => {
            let left = normalize_canonical_index(program, binary.left, context);
            let right = normalize_canonical_index(program, binary.right, context);
            open_index_identity::normalize_binary(
                program, expression, *binary, left, right, context,
            )
        }
        ExpressionNode::Integer(value) => CanonicalIndex::from_integer_literal(value, context),
        ExpressionNode::Unary(unary) => {
            let operand = normalize_canonical_index(program, unary.operand, context);
            open_index_identity::normalize_unary(unary.operator, operand)
        }
        ExpressionNode::Boolean(value) => CanonicalIndex::from_closed_boolean(*value),
        ExpressionNode::Float(value) => CanonicalIndex::opaque(
            atom(IndexForm::Float, &value.to_string()),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::UndeterminedNaN(format) => CanonicalIndex::opaque(
            atom(IndexForm::UndeterminedNan, format.name()),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::String(value) => CanonicalIndex::opaque(
            byte_atom(IndexForm::String, value),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::ArrayLiteral(elements) => CanonicalIndex::opaque(
            compound(
                IndexForm::ArrayLiteral,
                program
                    .expression_table
                    .expression_handles(*elements)
                    .iter()
                    .map(|element| normalize_index_expression(program, *element, context)),
            ),
            CoreOperandCarrier::Other,
        ),
        // A block value is no index term.
        ExpressionNode::Block(_) => CanonicalIndex::rejected(context),
        ExpressionNode::Match(dispatch) => CanonicalIndex::opaque(
            match_dispatch::normalize_match(program, expression, dispatch, context),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::SavedSubject(saved) => CanonicalIndex::opaque(
            match_dispatch::normalize_saved_subject(program, saved, context),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::Atomic(atomic) => {
            let mut parts = atomic
                .inputs()
                .chain(std::iter::once(atomic.result))
                .map(|input| normalize_index_expression(program, input, context))
                .collect::<Vec<_>>();
            parts.push(atom(Label::Ordering, &format!("{:?}", atomic.ordering)));
            parts.push(atom(
                Label::ResultCustody,
                &format!("{:?}", atomic.result_custody),
            ));
            CanonicalIndex::opaque(
                compound(IndexForm::Atomic, parts),
                CoreOperandCarrier::Other,
            )
        }
        ExpressionNode::Cast(cast) => CanonicalIndex::opaque(
            compound(
                IndexForm::Cast,
                [
                    normalize_index_expression(program, cast.value, context),
                    normalize_type_reference(program, cast.target_type, context),
                    atom(Label::Domain, cast.domain.name()),
                ],
            ),
            open_index_identity::carrier_for_type_reference(program, cast.target_type),
        ),
        ExpressionNode::Call(call) if call.runtime_call.is_some() => {
            let Some(binding) = call.runtime_call else {
                return CanonicalIndex::rejected(context);
            };
            if !program.expression_table.expression_is_valid(binding.callee)
                || context
                    .active_runtime_call_expressions
                    .contains(&expression)
            {
                return CanonicalIndex::rejected(context);
            }
            let mut active = context.active_runtime_call_expressions.to_vec();
            active.push(expression);
            let nested = TypeIdentityContext {
                active_runtime_call_expressions: &active,
                structural_callable_identity: true,
                ..*context
            };
            let Ok(contract) = crate::source_state::runtime_callable_identity::normalize_contract(
                program,
                binding.contract,
                &nested,
            ) else {
                return CanonicalIndex::rejected(context);
            };
            let arguments =
                crate::source_state::references::StaticArgumentCall::Expression(expression, call)
                    .arguments(program);
            CanonicalIndex::opaque(
                compound(
                    IndexForm::RuntimeCall,
                    [
                        normalize_index_expression(program, binding.callee, &nested),
                        contract,
                    ]
                    .into_iter()
                    .chain((!arguments.is_empty()).then(|| {
                        compound(
                            Label::StaticArguments,
                            arguments.iter().map(|argument| {
                                substitution::index_argument(
                                    program,
                                    super::IndexIdentityArgument::StaticArgument(argument),
                                    &nested,
                                )
                            }),
                        )
                    }))
                    .chain(
                        program
                            .expression_table
                            .expression_handles(call.arguments)
                            .iter()
                            .map(|argument| {
                                normalize_index_expression(program, *argument, &nested)
                            }),
                    ),
                ),
                CoreOperandCarrier::Other,
            )
        }
        ExpressionNode::Call(call) => {
            let constructed_type = program
                .expression_table
                .constructed_value_type_reference(expression);
            let carrier = if constructed_type.is_valid() {
                open_index_identity::carrier_for_type_reference(program, constructed_type)
            } else {
                CoreOperandCarrier::Other
            };
            CanonicalIndex::opaque(
                compound(
                    IndexForm::Call,
                    std::iter::once(atom(
                        Label::Target,
                        &context.name(
                            program,
                            if context.formation_source {
                                formation_call_target(program, call)
                            } else {
                                call.target_symbol
                            },
                            call.target.as_str(),
                        ),
                    ))
                    .chain({
                        let arguments =
                            crate::source_state::references::StaticArgumentCall::Expression(
                                expression, call,
                            )
                            .arguments(program);
                        (!arguments.is_empty()).then(|| {
                            compound(
                                Label::StaticArguments,
                                arguments.iter().map(|argument| {
                                    substitution::index_argument(
                                        program,
                                        super::IndexIdentityArgument::StaticArgument(argument),
                                        context,
                                    )
                                }),
                            )
                        })
                    })
                    .chain(
                        call.receiver
                            .is_valid()
                            .then(|| normalize_index_expression(program, call.receiver, context)),
                    )
                    .chain(
                        program
                            .expression_table
                            .expression_handles(call.arguments)
                            .iter()
                            .map(|argument| {
                                normalize_index_expression(program, *argument, context)
                            }),
                    ),
                ),
                carrier,
            )
        }
        ExpressionNode::Indexed(indexed) => CanonicalIndex::opaque(
            compound(
                IndexForm::Indexed,
                [
                    normalize_index_expression(program, indexed.collection, context),
                    normalize_index_expression(program, indexed.index, context),
                ],
            ),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::Member(member) => CanonicalIndex::opaque(
            compound(
                IndexForm::Member,
                std::iter::once(normalize_index_expression(
                    program,
                    member.receiver,
                    context,
                ))
                .chain(std::iter::once(
                    if context.structural_callable_identity || context.signature_owners.is_some() {
                        // A schema identifies the typed selection, including the
                        // distinction between a record field and a measurement.
                        use crate::source_state::expression::MemberSelection;
                        match member.selection {
                            MemberSelection::Field(symbol) if symbol.is_valid() => atom(
                                Label::Member,
                                &context.name(program, symbol, member.member.as_str()),
                            ),
                            MemberSelection::CollectionMeasure(measure) => {
                                atom(Label::Member, &format!("collection-measure:{measure:?}"))
                            }
                            MemberSelection::Field(_) | MemberSelection::Unresolved => {
                                substitution::rejected(context)
                            }
                        }
                    } else {
                        atom(Label::Member, member.member.as_str())
                    },
                ))
                .chain(
                    member
                        .case_variant
                        .iter()
                        .map(|variant| atom(Label::Case, variant.as_str())),
                ),
            ),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::Borrow(borrow) => CanonicalIndex::opaque(
            compound(
                match borrow.access {
                    language_core::ReferenceAccess::Shared => IndexForm::Borrow,
                    language_core::ReferenceAccess::Mutable => IndexForm::MutableBorrow,
                    language_core::ReferenceAccess::WriteOnly => IndexForm::WriteOnlyBorrow,
                },
                [normalize_index_expression(program, borrow.target, context)],
            ),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::Range(range) => CanonicalIndex::opaque(
            compound(
                if range.end_inclusive {
                    IndexForm::InclusiveRange
                } else {
                    IndexForm::ExclusiveRange
                },
                [
                    normalize_index_expression(program, range.start, context),
                    normalize_index_expression(program, range.end, context),
                ],
            ),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::StructLiteral(literal) => CanonicalIndex::opaque(
            compound(
                IndexForm::StructLiteral,
                std::iter::once(atom(
                    Label::Type,
                    &context.name(program, literal.type_symbol, literal.type_name.as_str()),
                ))
                .chain(
                    literal
                        .zero_omitted_fields
                        .then(|| atom(Label::Kind, "zero-omitted-fields")),
                )
                .chain(
                    literal
                        .case_name
                        .as_ref()
                        .map(|case| atom(Label::Case, case.as_str())),
                )
                .chain(
                    program
                        .expression_table
                        .struct_fields(literal.fields)
                        .iter()
                        .map(|field| {
                            compound(
                                Label::Field,
                                [
                                    atom(Label::Name, field.name.as_str()),
                                    normalize_index_expression(program, field.value, context),
                                ],
                            )
                        }),
                ),
            ),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::TypeExpression(type_reference) => CanonicalIndex::opaque(
            compound(
                IndexForm::TypeExpression,
                [normalize_type_reference(program, *type_reference, context)],
            ),
            CoreOperandCarrier::Other,
        ),
        ExpressionNode::ZeroValue(type_reference) => CanonicalIndex::opaque(
            compound(
                IndexForm::ZeroValue,
                [normalize_type_reference(program, *type_reference, context)],
            ),
            open_index_identity::carrier_for_type_reference(program, *type_reference),
        ),
        ExpressionNode::MachineValue(value) => {
            match crate::source_state::runtime_callable_identity::normalize_machine_value(
                program, value, context,
            ) {
                Ok(identity) => CanonicalIndex::opaque(identity, CoreOperandCarrier::Other),
                Err(_) => CanonicalIndex::rejected(context),
            }
        }
    }
}

pub(crate) fn normalize_const_or_nominal_name(
    program: &TypedTrees,
    symbol: SymbolHandle,
    spelling: &str,
    nominal_tag: impl Spelled,
    context: &TypeIdentityContext<'_>,
) -> String {
    if !symbol.is_valid() {
        if let Some(value) =
            application_identity::const_value::CanonicalConstValue::from_atom(spelling)
        {
            return compound(
                IndexForm::CanonicalConst,
                [
                    atom(Label::Type, &value.type_name),
                    atom(Label::Encoding, &value.encoding),
                ],
            );
        }
        if let Ok(value) = spelling.parse::<i128>() {
            return atom(IndexForm::IntegerConst, &value.to_string());
        }
    }
    atom(nominal_tag, &context.name(program, symbol, spelling))
}
