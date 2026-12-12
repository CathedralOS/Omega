//! Normalize declared callable shape and facts under the supplying binder scope.
//!
//! Callers supply the normalization callbacks because a type application must
//! retain its outer substitutions, while checking may replace a conservation
//! expression with its established plan. Reach, progress and the other signature
//! envelope fields remain with the complete signature that owns this projection.

use crate::source_state::TypedTrees;
use crate::source_state::domain::ProofFact;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::signature::{SignatureContract, SignatureContractKind};
use crate::source_state::type_identity::NormalizedTypeIdentity;
use crate::source_state::types::TypeReferenceHandle;
use symbols::SymbolHandle;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum DeclaredContractFact {
    Expression(String),
    Membership {
        value: String,
        domain: String,
        arguments: Vec<NormalizedTypeIdentity>,
    },
    Proposition(String),
    ContentConservation(Vec<u8>),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DeclaredContractKind<Cause = semantic_vocabulary::CrashCause> {
    Requires,
    Ensures,
    EnsuresForResultCase { data: String, case: String },
    Crashes(Cause),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct DeclaredContractClause<Cause = semantic_vocabulary::CrashCause> {
    pub kind: DeclaredContractKind<Cause>,
    pub fact: Option<DeclaredContractFact>,
}

/// The supplying operation owns the context captured by these callbacks.
pub struct ContractIdentityContext<Type, Fact, Symbol, Cause> {
    pub type_identity: Type,
    pub fact_identity: Fact,
    pub symbol_identity: Symbol,
    pub crash_cause: Cause,
}

pub fn generic_binders(
    parameters: &[crate::source_state::data::TypeParameter],
) -> Vec<(SymbolHandle, String)> {
    parameters
        .iter()
        .enumerate()
        .map(|(position, parameter)| (parameter.symbol, format!("$G{position}")))
        .collect()
}

pub fn declared_contracts_with<Cause, Error, Type, Fact, Symbol, CauseProjection>(
    program: &TypedTrees,
    contracts: arena::RootRows<'_, SignatureContract>,
    binders: &[(SymbolHandle, String)],
    include_crashes: bool,
    projection: &mut ContractIdentityContext<Type, Fact, Symbol, CauseProjection>,
) -> Result<Vec<DeclaredContractClause<Cause>>, Error>
where
    Cause: Clone + Ord,
    Fact: FnMut(&ProofFact, &[(SymbolHandle, String)]) -> Result<DeclaredContractFact, Error>,
    Symbol: FnMut(SymbolHandle, &[(SymbolHandle, String)]) -> String,
    CauseProjection: FnMut(crate::source_state::signature::CrashCause) -> Cause,
{
    let mut clauses = Vec::with_capacity(contracts.len());
    let mut crashes = Vec::<(Cause, bool, Vec<DeclaredContractFact>)>::new();
    for contract in contracts {
        let facts = program.proof_facts.span_or_empty(contract.facts);
        let kind = match contract.kind {
            SignatureContractKind::Requires => DeclaredContractKind::Requires,
            SignatureContractKind::Ensures => DeclaredContractKind::Ensures,
            SignatureContractKind::EnsuresForResultCase {
                result_data,
                result_case,
            } => DeclaredContractKind::EnsuresForResultCase {
                data: (projection.symbol_identity)(result_data, binders),
                case: (projection.symbol_identity)(result_case, binders),
            },
            SignatureContractKind::Crashes { cause, .. } => {
                if !include_crashes {
                    continue;
                }
                let cause = (projection.crash_cause)(cause);
                let position = crashes
                    .iter()
                    .position(|bucket| bucket.0 == cause)
                    .unwrap_or_else(|| {
                        crashes.push((cause, false, Vec::new()));
                        crashes.len() - 1
                    });
                let bucket = &mut crashes[position];
                let makes_unconditional =
                    facts.is_empty() || facts.iter().any(|fact| is_true_crash_route(program, fact));
                if makes_unconditional {
                    for fact in facts {
                        let _ = (projection.fact_identity)(fact, binders)?;
                    }
                    bucket.1 = true;
                    bucket.2.clear();
                } else if bucket.1 {
                    for fact in facts {
                        let _ = (projection.fact_identity)(fact, binders)?;
                    }
                } else {
                    bucket.2.reserve(facts.len());
                    for fact in facts {
                        bucket.2.push((projection.fact_identity)(fact, binders)?);
                    }
                }
                continue;
            }
        };
        clauses.reserve(facts.len());
        for fact in facts {
            let projected = (projection.fact_identity)(fact, binders)?;
            clauses.push(DeclaredContractClause {
                kind: kind.clone(),
                fact: Some(projected),
            });
        }
    }
    for (cause, unconditional, mut routes) in crashes {
        let kind = DeclaredContractKind::Crashes(cause);
        if unconditional {
            clauses.push(DeclaredContractClause { kind, fact: None });
        } else {
            if routes.len() > 1 && !routes.windows(2).all(|pair| pair[0] < pair[1]) {
                if !routes.is_sorted() {
                    routes.sort();
                }
                routes.dedup();
            }
            clauses.extend(routes.into_iter().map(|fact| DeclaredContractClause {
                kind: kind.clone(),
                fact: Some(fact),
            }));
        }
    }
    if clauses.len() > 1 && !clauses.is_sorted() {
        clauses.sort();
    }
    Ok(clauses)
}

/// Project one fact using the caller's current type and expression context.
pub fn project_declared_fact_with(
    program: &TypedTrees,
    fact: &ProofFact,
    mut expression_identity: impl FnMut(ExpressionHandle) -> Option<String>,
    mut type_identity: impl FnMut(TypeReferenceHandle) -> Option<NormalizedTypeIdentity>,
    mut symbol_identity: impl FnMut(SymbolHandle) -> String,
    mut content_conservation: impl FnMut(ExpressionHandle) -> Option<Vec<u8>>,
) -> Option<DeclaredContractFact> {
    Some(match fact {
        ProofFact::Expression(expression) => {
            if let Some(plan) = content_conservation(*expression) {
                return Some(DeclaredContractFact::ContentConservation(plan));
            }
            DeclaredContractFact::Expression(expression_identity(*expression)?)
        }
        ProofFact::Membership(membership) => DeclaredContractFact::Membership {
            value: expression_identity(membership.value)?,
            domain: symbol_identity(membership.domain_symbol),
            arguments: program
                .type_reference_table
                .type_reference_handles(membership.domain_arguments)
                .iter()
                .map(|argument| type_identity(*argument))
                .collect::<Option<Vec<_>>>()?,
        },
        ProofFact::Proposition(application) => {
            let binder_labels = application
                .binder_arguments
                .iter()
                .map(|argument| {
                    if let Some(literal) = &argument.const_literal {
                        return literal.value_bignum().map(|value| value.to_string());
                    }
                    let identity = symbol_identity(argument.symbol);
                    if let Some(projection) = &argument.evidence_projection {
                        Some(format!("{identity}.{}", projection.member))
                    } else {
                        Some(identity)
                    }
                })
                .collect::<Option<Vec<_>>>()?;
            let argument_labels = program
                .expression_table
                .expression_handles(application.arguments)
                .iter()
                .map(|argument| expression_identity(*argument))
                .collect::<Option<Vec<_>>>()?;
            let formula = program.normalize_proposition_application(
                application,
                Some(crate::source_state::proposition::PropositionLabels {
                    binder_labels: &binder_labels,
                    argument_labels: &argument_labels,
                }),
            )?;
            DeclaredContractFact::Proposition(formula.identity_label())
        }
    })
}

pub fn is_true_crash_route(program: &TypedTrees, fact: &ProofFact) -> bool {
    matches!(
        fact,
        ProofFact::Expression(expression)
            if matches!(
                program.expression_table.expression(*expression),
                crate::source_state::expression::ExpressionNode::Boolean(true)
            )
    )
}
