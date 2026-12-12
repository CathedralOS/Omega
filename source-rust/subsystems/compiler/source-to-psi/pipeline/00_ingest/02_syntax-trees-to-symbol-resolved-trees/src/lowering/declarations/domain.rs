/*
    Domain definitions: index arguments, aliases, member operators, and the
    proof facts a domain body declares.
*/

use crate::lowering::data::lower_type_parameters;
use crate::lowering::expression::lower_expression_into_table;
use crate::lowering::expression::lower_static_machine_argument;
use crate::lowering::lowerer::Lowerer;
use crate::lowering::name::lower_name;
use crate::lowering::type_reference::lower_child_type_references;
use crate::lowering::type_reference::lower_type_reference_handle;
use crate::source_resolved::domain::{
    DomainAliasConstituent, DomainAliasDefinition, DomainDefinition, ProofFact, ProofMembershipFact,
};
use crate::tables::syntax_items;
use diagnostics::Diagnostic;
use symbols::SymbolHandle;
use syntax_trees::identifier::JoinedSyntaxPath;
use syntax_trees::{self as syntax, SyntaxTrees};

pub(crate) fn lower_domain_definition(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    domain: &syntax::item::DomainDefinition,
) -> Result<DomainDefinition, Diagnostic> {
    let type_parameters = lower_type_parameters(lowerer, syntax_trees, domain.type_parameters)?;
    let index_arguments =
        lower_child_type_references(lowerer, syntax_trees, domain.index_arguments)?;
    let alias = domain
        .alias
        .as_ref()
        .map(|alias| lower_domain_alias(lowerer, syntax_trees, alias));
    let facts = lower_proof_facts(lowerer, syntax_trees, domain.facts)?;

    let domain_name = domain.name.as_str(syntax_trees);
    let owner = lowerer
        .sources
        .as_deref()
        .map(|sources| {
            sources.file_at(domain.name.source_span()).ok_or_else(|| {
                Diagnostic::error("domain declaration is missing its checked source owner")
                    .with_source_span(domain.name.source_span())
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::ResolutionStateDefect)
            })
        })
        .transpose()?;
    let semantic_identity = if let Some(owner) = owner {
        let scope = match owner.dependency_scope {
            source_provenance::DependencyScope::Product => "product",
            source_provenance::DependencyScope::Build => "build",
        };
        if owner.package_identity.is_none()
            && owner.origin == source_admission::SourceOrigin::ToolchainLibrary
        {
            let filename = owner.logical_filename().map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidImport)
            })?;
            format!("toolchain-library:{scope}:{filename}::{domain_name}")
        } else {
            let uses_namespace = !(owner.origin == source_admission::SourceOrigin::Toolchain
                && owner.package_identity.is_none()
                && !source_admission::source_identity::is_build_prelude_path(&owner.path));
            let qualified = if uses_namespace {
                let parts = owner.directory_namespace().map_err(|reason| {
                    Diagnostic::error(reason)
                        .with_refusal_kind(diagnostics::ResolutionRefusalKind::InvalidImport)
                })?;
                if parts.is_empty() {
                    std::borrow::Cow::Borrowed(domain_name)
                } else {
                    std::borrow::Cow::Owned(format!("{}::{domain_name}", parts.join("::")))
                }
            } else {
                std::borrow::Cow::Borrowed(domain_name)
            };
            if let Some(package) = owner.package_identity {
                let hexadecimal = b"0123456789abcdef";
                let raw_digest = package.digest();
                let mut identity = String::with_capacity(
                    "package:".len() + raw_digest.len() * 2 + 1 + scope.len() + 2 + qualified.len(),
                );
                identity.push_str("package:");
                for byte in raw_digest {
                    identity.push(char::from(hexadecimal[usize::from(byte >> 4)]));
                    identity.push(char::from(hexadecimal[usize::from(byte & 15)]));
                }
                identity.push(':');
                identity.push_str(scope);
                identity.push_str("::");
                identity.push_str(&qualified);
                identity
            } else if owner.origin == source_admission::SourceOrigin::Toolchain {
                format!("toolchain:{scope}::{qualified}")
            } else if owner.origin == source_admission::SourceOrigin::ToolchainContract {
                format!("toolchain-contract:{scope}::{qualified}")
            } else {
                format!("unmanaged:{scope}::{qualified}")
            }
        }
    } else {
        domain_name.to_owned()
    };
    let semantic_id = lowerer
        .symbol_resolved_trees
        .semantic_domains
        .intern(&semantic_identity);
    let semantic_roles = source_declarations::DomainSemanticRoles {
        arithmetic_policy: None,
    };

    Ok(DomainDefinition {
        symbol: SymbolHandle::invalid(),
        name: lower_name(syntax_trees, &domain.name),
        subject_name: crate::source_resolved::name::DiagnosticName::generated_static("self"),
        subject_symbol: SymbolHandle::invalid(),
        type_parameters,
        target_type: lower_type_reference_handle(lowerer, syntax_trees, domain.target_type)?,
        index_arguments,
        is_public: domain.is_public,
        alias,
        cleanup_selection: domain
            .cleanup_selection
            .as_ref()
            .map(|selection| {
                lower_static_machine_argument(lowerer, syntax_trees, selection).map(Box::new)
            })
            .transpose()?,
        access_policy: domain
            .access_policy
            .as_ref()
            .map(|policy| {
                lower_static_machine_argument(lowerer, syntax_trees, policy).map(Box::new)
            })
            .transpose()?,
        classification: domain.classification,
        predicate_presence: domain.predicate_presence,
        facts,
        semantic_id,
        semantic_roles,
        content_projections: Vec::new(),
    })
}

fn lower_domain_alias(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    alias: &syntax::item::DomainAliasDefinition,
) -> DomainAliasDefinition {
    let constituents = alias
        .constituents
        .iter()
        .map(|constituent| {
            let mut domain = arena::HandleSpan::empty();
            for member in syntax_trees.items.identifier_path_members(*constituent) {
                lowerer
                    .symbol_resolved_trees
                    .tables
                    .declarations
                    .domain_path_members
                    .append_to_span(&mut domain, lower_name(syntax_trees, member));
            }
            DomainAliasConstituent {
                domain,
                domain_symbol: SymbolHandle::invalid(),
            }
        })
        .collect();
    DomainAliasDefinition { constituents }
}

pub(crate) fn lower_proof_facts(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    facts: arena::HandleSpan<syntax::item::ProofFact>,
) -> Result<arena::HandleSpan<ProofFact>, Diagnostic> {
    lower_proof_facts_excluding(lowerer, syntax_trees, facts, &[])
}

/*
    Lower runtime facts while leaving template instantiation obligations with
    their synthesis owner. Offsets refer to the original span, preserving source
    custody for every retained fact rather than copying/reindexing its syntax.
*/
pub(crate) fn lower_proof_facts_excluding(
    lowerer: &mut Lowerer,
    syntax_trees: &SyntaxTrees,
    facts: arena::HandleSpan<syntax::item::ProofFact>,
    instantiation_obligation_offsets: &[usize],
) -> Result<arena::HandleSpan<ProofFact>, Diagnostic> {
    if facts.is_empty() {
        return Ok(arena::HandleSpan::empty());
    }
    let mut lowered = arena::HandleSpan::empty();

    for (offset, fact) in syntax_trees.items.proof_facts(facts).iter().enumerate() {
        if instantiation_obligation_offsets.contains(&offset) {
            continue;
        }
        let source_fact = arena::Handle::from_parts(
            facts
                .start()
                .arena_index()
                .checked_add(u32::try_from(offset).expect("proof fact offset overflow"))
                .expect("proof fact source handle overflow"),
            facts.start().generation(),
        );
        let source_span = syntax_trees.items.proof_fact_source_span(source_fact);
        let fact = match fact {
            syntax::item::ProofFact::Expression(expression) => {
                let expression = lower_expression_into_table(lowerer, syntax_trees, *expression)?;
                ProofFact::Expression(expression)
            }
            syntax::item::ProofFact::Membership(membership) => {
                let value = lower_expression_into_table(lowerer, syntax_trees, membership.value)?;
                let members = syntax_items(syntax_trees).identifier_path_members(membership.domain);
                let mut domain = arena::HandleSpan::empty();
                for member in members {
                    lowerer
                        .symbol_resolved_trees
                        .tables
                        .declarations
                        .domain_path_members
                        .append_to_span(&mut domain, lower_name(syntax_trees, member));
                }
                let domain_name = crate::source_resolved::name::DiagnosticName::from_str(
                    &members.joined_path_in(syntax_trees),
                    source_span.unwrap_or_default(),
                );
                let (domain_arguments, receiving_application) =
                    crate::lowering::type_reference::lower_indexed_application_arguments(
                        lowerer,
                        syntax_trees,
                        domain_name,
                        membership.domain_arguments,
                    )?;
                ProofFact::Membership(ProofMembershipFact {
                    value,
                    domain,
                    domain_symbol: SymbolHandle::invalid(),
                    domain_arguments,
                    receiving_application,
                    authored_domain_selection: None,
                })
            }
        };

        let is_membership = matches!(fact, ProofFact::Membership(_));
        let fact = lowerer
            .symbol_resolved_trees
            .tables
            .declarations
            .proof_facts
            .append_to_span(&mut lowered, fact);
        if let Some(source_span) = source_span {
            lowerer
                .symbol_resolved_trees
                .set_proof_fact_source_span(fact, source_span);
        }
        if is_membership && let Some(exposure) = lowerer.current_authored_expression_exposure {
            lowerer
                .pending_authored_proof_memberships
                .push(crate::lowering::lowerer::PendingAuthoredProofMembership { fact, exposure });
        }
    }

    Ok(lowered)
}
