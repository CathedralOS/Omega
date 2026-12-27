// Entry-point payload qualification closure and bounded kernel proof search.
//
// `close` walks up to 4096 structural sub-paths of a payload root (depth <= 64,
// fixed arrays <= 4096) and discharges each domain's introduction predicate
// against `machine.payload_entry_predicates` via `proof_admission`, recording
// every proved membership on `contract`. `prove` searches within a 4096-step,
// depth-64 budget over primitive judgments, fixed/mathematical integer relation
// lifting and lowering, conjunction/disjunction introduction and elimination,
// and linear integer order rearrangements in `order.rs`.
//
// Scope boundary: this module proves only entry-level domain introductions and
// bounded structural/order consequences accepted by `proof_admission`; cut-by-cut
// flow propagation and retirement live in `payload/history/`.
//
// Provenance: unit tests live in `entry/tests.rs` and `entry/order/tests.rs`.

use super::*;
use semantic_vocabulary::{CanonicalStructuralPathSegment as Segment, Proposition};
use terminal_psi::{ProofNode, ProofRule, StructuralDomainDeclaration};

pub(crate) mod order;

fn canonicalize_entry_contract(contract: &mut PayloadMembershipContract) {
    if contract.qualifications.len() > 1
        && !contract
            .qualifications
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    {
        if !contract.qualifications.is_sorted() {
            contract.qualifications.sort_unstable();
        }
        contract.qualifications.dedup();
    }
    if contract.projected_qualifications.len() > 1
        && !contract
            .projected_qualifications
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    {
        if !contract.projected_qualifications.is_sorted() {
            contract.projected_qualifications.sort_unstable();
        }
        contract.projected_qualifications.dedup();
    }
}

pub(crate) fn close_with_domain_index(
    type_index: &crate::descriptors::descriptor_lifetimes::StructuralTypeIndex<'_>,
    domains: &[StructuralDomainDeclaration],
    domain_index: Option<&crate::module_analyses::StructuralDomainIndex<'_>>,
    closable_domains: &[(semantic_vocabulary::StructuralTypeId, usize)],
    machine: &DescriptorMachine,
    root: PlaceId,
    contract: &mut PayloadMembershipContract,
) {
    let Some((context, requirements)) = &machine.payload_entry_predicates else {
        return;
    };
    if closable_domains.is_empty() {
        canonicalize_entry_contract(contract);
        return;
    }
    let use_reach_table = domain_index
        .filter(|dom_idx| std::ptr::eq(dom_idx.closable_by_carrier(), closable_domains));
    if let Some(dom_idx) = use_reach_table
        && !dom_idx.type_reaches_closable(type_index, contract.carrier)
    {
        canonicalize_entry_contract(contract);
        return;
    }
    let mut pending = vec![(contract.carrier, Vec::new(), Vec::new(), 0usize)];
    let mut remaining = 4096usize;
    while let Some((carrier, path, storage, depth)) = pending.pop() {
        let Some(next) = remaining.checked_sub(1) else {
            break;
        };
        remaining = next;
        let start = closable_domains.partition_point(|&(candidate, _)| candidate < carrier);
        for &(candidate, domain_slot) in &closable_domains[start..] {
            if candidate != carrier {
                break;
            }
            let domain = &domains[domain_slot];
            let supplied = if contract.qualifications.is_empty()
                && contract.projected_qualifications.is_empty()
            {
                Vec::new()
            } else {
                terminal_psi::StructuralPathQualification::select(
                    &contract.qualifications,
                    &contract.projected_qualifications,
                    &storage,
                )
                .0
            };
            let Some(predicate) =
                super::payload_predicates::introduction_predicate_with_domain_index(
                    type_index,
                    domains,
                    domain_index,
                    domain,
                    &supplied,
                )
            else {
                continue;
            };
            let Ok(goal) = crate::substitution::substitute_proposition_structural_places(
                &predicate.proposition,
                &[(predicate.subject, (root, path.clone()))][..],
            ) else {
                continue;
            };
            let Ok(checked) = proof_admission::check_predicate_denotations_with_value_equalities(
                context,
                &goal,
                requirements,
                &[],
            ) else {
                continue;
            };
            let Some(proof) = prove(context, checked.goal(), checked.requirements(), 0) else {
                continue;
            };
            if checked.check_proof_evidence(context, &proof).is_err() {
                continue;
            }
            if storage.is_empty() {
                contract.qualifications.push(domain.id);
            } else {
                contract
                    .projected_qualifications
                    .push(terminal_psi::StructuralPathQualification {
                        path: storage.as_slice().into(),
                        domain: domain.id,
                    });
            }
        }
        if depth >= 64 {
            continue;
        }
        let Some(declaration) = type_index.find(carrier) else {
            continue;
        };
        if let Some(fields) = declaration.shape.direct_fields() {
            for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                if pending.len() >= remaining {
                    break;
                }
                if let terminal_psi::StructuralFieldType::Structural(child) = field.field_type {
                    if let Some(dom_idx) = use_reach_table
                        && !dom_idx.type_reaches_closable(type_index, child)
                    {
                        continue;
                    }
                    let mut child_path = path.clone();
                    child_path.push(Segment::Field(field.id));
                    let mut child_storage = storage.clone();
                    child_storage.push(StructuralPathSegment::Field(field.identity));
                    pending.push((child, child_path, child_storage, depth + 1));
                }
            }
        }
        if let StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } = declaration.shape
            && length <= 4096
            && !use_reach_table
                .is_some_and(|dom_idx| !dom_idx.type_reaches_closable(type_index, element))
        {
            for index in 0..length {
                if pending.len() >= remaining {
                    break;
                }
                let mut child_path = path.clone();
                child_path.push(Segment::FixedIndex(index));
                let mut child_storage = storage.clone();
                child_storage.push(StructuralPathSegment::FixedIndex(index));
                pending.push((element, child_path, child_storage, depth + 1));
            }
        }
    }
    if contract.qualifications.len() > 1
        && !contract
            .qualifications
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    {
        if !contract.qualifications.is_sorted() {
            contract.qualifications.sort_unstable();
        }
        contract.qualifications.dedup();
    }
    if contract.projected_qualifications.len() > 1
        && !contract
            .projected_qualifications
            .windows(2)
            .all(|pair| pair[0] < pair[1])
    {
        if !contract.projected_qualifications.is_sorted() {
            contract.projected_qualifications.sort_unstable();
        }
        contract.projected_qualifications.dedup();
    }
}

pub(crate) fn prove(
    context: &semantic_vocabulary::PropositionContext,
    goal: &Proposition,
    requirements: &[Proposition],
    depth: usize,
) -> Option<ProofNode> {
    prove_with_budget(context, goal, requirements, depth, &mut 4096)
}

fn prove_with_budget(
    context: &semantic_vocabulary::PropositionContext,
    goal: &Proposition,
    requirements: &[Proposition],
    depth: usize,
    remaining: &mut usize,
) -> Option<ProofNode> {
    *remaining = remaining.checked_sub(1)?;
    if depth > 64 {
        return None;
    }
    if let Some(judgment) = [
        terminal_psi::PrimitiveJudgment::Truth,
        terminal_psi::PrimitiveJudgment::ReflexiveEquality,
        terminal_psi::PrimitiveJudgment::ClosedIntegerRelation,
        terminal_psi::PrimitiveJudgment::IntegerCarrierBound,
    ]
    .into_iter()
    .find(|judgment| proof_admission::decide_primitive(context, goal, *judgment).is_ok())
    {
        return Some(ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::Primitive(judgment),
        });
    }
    if let Some(lowered) = proof_admission::lower_integer_math_relation(goal)
        && let Some(proof) =
            prove_with_budget(context, &lowered, requirements, depth + 1, remaining)
    {
        return Some(proof_admission::restate_integer_relation(
            goal.clone(),
            proof,
            requirements.len(),
        ));
    }
    for (index, requirement) in requirements.iter().enumerate() {
        let proof = ProofNode {
            conclusion: requirement.clone(),
            rule: ProofRule::Assumption { index },
        };
        if let Some(proof) = select(
            context,
            goal,
            proof,
            requirements.len(),
            depth + 1,
            remaining,
        ) {
            return Some(proof);
        }
    }
    if let Proposition::Conjunction(children) = goal {
        let proofs = children
            .iter()
            .map(|child| {
                prove_with_budget(context, child, requirements, depth + 1, remaining)
                    .map(std::sync::Arc::new)
            })
            .collect::<Option<Vec<_>>>()?;
        return Some(ProofNode {
            conclusion: goal.clone(),
            rule: ProofRule::ConjunctionIntroduction(proofs),
        });
    }
    if let Proposition::Disjunction(children) = goal {
        for (index, child) in children.iter().enumerate() {
            if let Some(disjunct) =
                prove_with_budget(context, child, requirements, depth + 1, remaining)
            {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::DisjunctionIntroduction {
                        disjunct: std::sync::Arc::new(disjunct),
                        index,
                    },
                });
            }
        }
    }
    None
}

fn select(
    context: &semantic_vocabulary::PropositionContext,
    goal: &Proposition,
    proof: ProofNode,
    assumptions: usize,
    depth: usize,
    remaining: &mut usize,
) -> Option<ProofNode> {
    *remaining = remaining.checked_sub(1)?;
    if proof.conclusion == *goal {
        return Some(proof);
    }
    if depth > 64 {
        return None;
    }
    if proof_admission::lift_fixed_integer_relation(&proof.conclusion).as_ref() == Some(goal)
        || proof_admission::lower_integer_math_relation(&proof.conclusion).as_ref() == Some(goal)
    {
        return Some(proof_admission::restate_integer_relation(
            goal.clone(),
            proof,
            assumptions,
        ));
    }
    if let Some(derived) = order::derive(context, goal, &proof, assumptions) {
        return Some(derived);
    }
    if let Proposition::Conjunction(children) = &proof.conclusion {
        let conjunction = std::sync::Arc::new(proof.clone());
        for (conjunct, child) in children.iter().enumerate() {
            let selected = ProofNode {
                conclusion: child.clone(),
                rule: ProofRule::ConjunctionElimination {
                    conjunction: conjunction.clone(),
                    conjunct,
                },
            };
            if let Some(selected) =
                select(context, goal, selected, assumptions, depth + 1, remaining)
            {
                return Some(selected);
            }
        }
    }
    if let Proposition::Disjunction(children) = &proof.conclusion {
        let branches = children
            .iter()
            .map(|child| {
                select(
                    context,
                    goal,
                    ProofNode {
                        conclusion: child.clone(),
                        rule: ProofRule::Assumption { index: assumptions },
                    },
                    assumptions + 1,
                    depth + 1,
                    remaining,
                )
                .map(std::sync::Arc::new)
            })
            .collect::<Option<Vec<_>>>();
        if let Some(branches) = branches {
            return Some(ProofNode {
                conclusion: goal.clone(),
                rule: ProofRule::DisjunctionElimination {
                    disjunction: std::sync::Arc::new(proof),
                    branches,
                },
            });
        }
    }
    if let Proposition::Disjunction(children) = goal {
        for (index, child) in children.iter().enumerate() {
            if let Some(disjunct) = select(
                context,
                child,
                proof.clone(),
                assumptions,
                depth + 1,
                remaining,
            ) {
                return Some(ProofNode {
                    conclusion: goal.clone(),
                    rule: ProofRule::DisjunctionIntroduction {
                        disjunct: std::sync::Arc::new(disjunct),
                        index,
                    },
                });
            }
        }
    }
    None
}

#[cfg(test)]
mod tests;
