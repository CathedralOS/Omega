// Holds declaration identities for bodyless boundaries and computes the
// domain-separated contract commitments published on `CheckedMachineDeclaration`.

use crate::Signature;
use ::wire::digest_encoder::DomainDigestEncoder;
use std::hash::Hash;
use std::hash::Hasher;
use terminal_psi::{
    CheckedMachineDeclaration, MachineContract, NominalDeclarationIdentity,
    TerminalIdentityTableBuilder,
};

/// Overload lookup and primitive selection use the declaration's actual origin.
/// A synthesized float operator has no authored source location.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub(crate) enum BoundaryOrigin {
    Authored(source_text::SourceSpan),
    FloatOperator,
    #[default]
    Other,
}

// A bodyless requirement keeps the declaration identities and formal types the
// reader resolved; publication hashes them together with the lowered public contract.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub(crate) struct BoundaryDeclarationSource {
    pub callable: std::sync::Arc<str>,
    pub(crate) origin: BoundaryOrigin,
    pub(super) machine: std::sync::Arc<str>,
    pub(crate) state: std::sync::Arc<str>,
    pub(super) semantic: std::sync::Arc<str>,
    pub(super) parameter_types: Vec<std::sync::Arc<str>>, // Runtime parameters only (erased formals excluded).
    pub(super) parameter_modes: Vec<(bool, bool, language_core::BindingRelevance)>, // `(mutable, const, relevance)` parallel to `parameter_types`.
    pub(super) result_type: std::sync::Arc<str>,
    pub(super) may_suspend: bool,
    pub(super) may_block: bool,
}

impl BoundaryDeclarationSource {
    pub(crate) fn semantic_identity(&self) -> &str {
        &self.semantic
    }

    pub(crate) fn machine_identity(&self) -> &str {
        &self.machine
    }

    pub(crate) fn set_declared_types(&mut self, parameters: Vec<String>, result: String) {
        self.parameter_types = parameters.into_iter().map(std::sync::Arc::from).collect();
        self.result_type = std::sync::Arc::from(result);
    }

    pub(crate) fn empty() -> Self {
        Self::default()
    }

    /// Builds a valid, non-empty declaration identity record for a side-table-lowered
    /// boundary machine so canonical Psi roundtrip admission validates every coordinate.
    pub(crate) fn for_side_table_boundary(name: &str, signature: &Signature) -> Self {
        let machine: std::sync::Arc<str> = std::sync::Arc::from(name);
        let state = std::sync::Arc::from(format!("{name}::entry"));
        let semantic = std::sync::Arc::from(format!("side_table::boundary::{name}"));
        let parameter_types = signature
            .parameters
            .iter()
            .enumerate()
            .filter(|(position, _)| !signature.is_erased(*position))
            .enumerate()
            .map(|(index, (position, &ty))| {
                if signature.borrowed(position).is_none()
                    && let crate::body::ValueType::Scalar(scalar, _) = ty
                    && let Some(identity) =
                        terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                {
                    return std::sync::Arc::from(identity);
                }
                std::sync::Arc::from(format!("param_{index}"))
            })
            .collect();
        let result_type = match signature.result {
            None => std::sync::Arc::from("unit"),
            Some(crate::body::ValueType::Scalar(scalar, _)) => {
                terminal_semantics::calls::owned_activation::scalar_identity(scalar)
                    .map(std::sync::Arc::from)
                    .unwrap_or_else(|| std::sync::Arc::from("result"))
            }
            Some(_) => std::sync::Arc::from("result"),
        };
        Self {
            callable: std::sync::Arc::clone(&machine),
            origin: BoundaryOrigin::Other,
            machine,
            state,
            semantic,
            parameter_types,
            parameter_modes: Vec::new(),
            result_type,
            may_suspend: signature.operational.suspension.unwrap_or(false),
            may_block: signature.operational.blocking.unwrap_or(false),
        }
    }
}

// The authored path and parameter coordinates distinguish overloads. The
// proof itself uses compiler type identities, not callable spelling atoms.
impl BoundaryDeclarationSource {
    pub(crate) fn scalar_body(
        package: semantic_vocabulary::PackageKeyIdentity,
        path: &str,
        machine: String,
        state: String,
        modes: Vec<(bool, bool, language_core::BindingRelevance)>,
        signature: &Signature,
    ) -> Option<Self> {
        use application_identity::type_identity::{
            compiler_type_atom,
            encoding::{CoordinateTag as Tag, atom, callable_declaration_path, compound},
            package_declaration_identity,
            vocabulary::{Label, TypeForm},
        };
        if !signature.erased.is_empty()
            || !signature.borrowed.is_empty()
            || !signature.membership_requires.is_empty()
            || !signature.membership_ensures.is_empty()
            || !signature.content_ensures.is_empty()
            || modes.len() != signature.parameters.len()
        {
            return None;
        }
        let mut source = Self::for_side_table_boundary(&machine, signature);
        if signature.result.is_some() {
            compiler_type_atom(&source.result_type)?;
        }
        let flag = |value| if value { "yes" } else { "no" };
        let mut coordinates = Vec::with_capacity(modes.len());
        for (&(mutable, constant, _), ty) in modes.iter().zip(&source.parameter_types) {
            let name = compiler_type_atom(ty)?;
            coordinates.push(compound(
                Tag::Parameter,
                [
                    atom(Tag::Mutable, flag(mutable)),
                    atom(Tag::Const, flag(constant)),
                    compound(TypeForm::Named, [atom(Label::Name, &name)]),
                ],
            ));
        }
        source.callable = std::sync::Arc::from(compound(
            Tag::NamedCallable,
            [
                atom(Tag::Path, &machine),
                atom(Tag::Parameters, &coordinates.join(",")),
                atom(Tag::ResultDispatch, ""),
            ],
        ));
        source.state = std::sync::Arc::from(state);
        source.semantic = std::sync::Arc::from(package_declaration_identity(
            package,
            &callable_declaration_path(path, &source.callable),
        ));
        source.parameter_modes = modes;
        Some(source)
    }
}

pub(crate) fn boundary_declaration(
    _domain_sources: &arena::IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
    source: &BoundaryDeclarationSource,
    signature: &Signature,
    proof: &terminal_psi::MachineContract,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<CheckedMachineDeclaration, &'static str> {
    checked_declaration(
        source,
        signature,
        proof,
        structural_types,
        identities,
        false,
    )
}

pub(crate) fn checked_declaration(
    source: &BoundaryDeclarationSource,
    signature: &Signature,
    proof: &MachineContract,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
    body: bool,
) -> Result<CheckedMachineDeclaration, &'static str> {
    let mut commitment = Commitment(DomainDigestEncoder::new(COMMITMENT_DOMAIN));
    source.callable.hash(&mut commitment);
    for (mode, type_text) in source.parameter_modes.iter().zip(&source.parameter_types) {
        (mode.0, mode.1, mode.2, type_text).hash(&mut commitment);
    }
    source.result_type.hash(&mut commitment);
    proof.requires.len().hash(&mut commitment);
    for proposition in &proof.requires {
        let lookup = |index| identities.text(index);
        terminal_psi::types::hash_proposition_for_commitment(
            structural_types,
            &lookup,
            proposition,
            &mut commitment,
        );
    }
    let mut content_rows = 0;
    for clause in &proof.ensures {
        // The portable source commitment below resolves each domain and path by
        // identity; module-local projection ordinals may change on publication.
        if !signature.content_ensures.is_empty()
            && matches!(
                clause.proposition,
                semantic_vocabulary::Proposition::ContentConservation(_)
            )
        {
            content_rows += 1;
        } else {
            let lookup = |index| identities.text(index);
            terminal_psi::types::hash_proposition_for_commitment(
                structural_types,
                &lookup,
                &clause.proposition,
                &mut commitment,
            );
        }
    }
    if content_rows != signature.content_ensures.len() {
        return Err("boundary declaration lost an authored content guarantee");
    }
    proof.crash_routes.hash(&mut commitment);
    signature.termination.hash(&mut commitment);
    if body {
        // Provider declarations add their own envelope below. A closed
        // scalar body without services commits the public axes directly.
        (
            matches!(signature.reaches, crate::body::Ceiling::Authored(_)),
            matches!(signature.invokes, crate::body::Ceiling::Authored(_)),
            signature.declared_crash_routes().is_some(),
        )
            .hash(&mut commitment);
        [source.may_suspend, source.may_block].hash(&mut commitment);
    }
    let semantic_declaration = body.then(|| identities.intern(&source.semantic));
    let specialization = None;
    Ok(CheckedMachineDeclaration {
        crypto_round: None,
        machine: NominalDeclarationIdentity::new(identities.intern(&source.machine)),
        state: NominalDeclarationIdentity::new(identities.intern(&source.state)),
        semantic_declaration: semantic_declaration
            .unwrap_or_else(|| identities.intern(&source.semantic)),
        parameter_types: source
            .parameter_types
            .iter()
            .map(|identity| identities.intern(identity))
            .collect(),
        callable: identities.intern(&source.callable),
        result_type: identities.intern(&source.result_type),
        contract: commitment.0.finish(),
        published_may_suspend: source.may_suspend,
        published_may_block: source.may_block,
        specialization,
    })
}

/// A bodyless callable commits to its complete retained operational ceiling.
/// Service identities are portable declaration identities, never module slots.
pub(crate) fn provider_declaration(
    domain_sources: &arena::IdTable<
        semantic_vocabulary::DomainSemanticId,
        terminal_check_tables::program::DomainSource,
    >,
    source: &BoundaryDeclarationSource,
    signature: &Signature,
    proof: &terminal_psi::MachineContract,
    envelope: &terminal_psi::TerminalCallableEnvelope,
    structural_types: &[terminal_psi::StructuralTypeDeclaration],
    identities: &mut TerminalIdentityTableBuilder,
) -> Result<CheckedMachineDeclaration, &'static str> {
    let mut declaration = boundary_declaration(
        domain_sources,
        source,
        signature,
        proof,
        structural_types,
        identities,
    )?;
    declaration.published_may_suspend = envelope.suspends;
    declaration.published_may_block = envelope.blocks;
    let mut commitment = Commitment(DomainDigestEncoder::new(
        b"omega.lowered-boundary-contract.v1\0",
    ));
    declaration.contract.hash(&mut commitment);
    if !envelope.service_reach.is_empty() {
        return Err("native contract contains unresolved service reach");
    }
    0xffu8.hash(&mut commitment);
    for invocation in &envelope.invocations {
        match invocation {
            terminal_psi::TerminalCallableInvocation::ProjectedParameter { parameter, path } => {
                2u8.hash(&mut commitment);
                parameter.hash(&mut commitment);
                path.hash(&mut commitment);
            }
            terminal_psi::TerminalCallableInvocation::Parameter(position) => {
                0u8.hash(&mut commitment);
                position.hash(&mut commitment);
            }
            terminal_psi::TerminalCallableInvocation::Service(_) => {
                return Err("native contract contains an unresolved service invocation");
            }
        }
    }
    envelope.suspends.hash(&mut commitment);
    envelope.blocks.hash(&mut commitment);
    match &envelope.termination {
        terminal_psi::TerminalCallableTermination::NotGuaranteed => 0u8.hash(&mut commitment),
        terminal_psi::TerminalCallableTermination::Terminates { premises } => {
            1u8.hash(&mut commitment);
            premises.len().hash(&mut commitment);
            for premise in premises {
                premise.parameter.hash(&mut commitment);
                premise.path.hash(&mut commitment);
                premise.domain.hash(&mut commitment);
            }
        }
    }
    declaration.contract = commitment.0.finish();
    Ok(declaration)
}

// @Volatile: domain tags (`COMMITMENT_DOMAIN` and `"omega.lowered-boundary-contract.v1\0"`)
// must stay in sync with downstream contract-commitment verifiers in `terminal-psi` and Stage 06.
const COMMITMENT_DOMAIN: &[u8] = b"omega.lowered-machine-public-contract.v2\0";

/// Feeds the contract's structured fields into its domain-separated digest.
struct Commitment(DomainDigestEncoder);

impl Hasher for Commitment {
    fn finish(&self) -> u64 {
        0
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.raw(bytes);
    }
}
