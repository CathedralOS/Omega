// Encodes and decodes ProofEvidenceEnvelope and postorder ProofNode derivation
// trees using psi_declaration_encoding's iterative term-table codec.
use crate::CodecError;
use crate::wire::{Reader, Writer};
use psi_declaration_encoding::terms::{
    integer::encode_integer_math_term,
    proposition::{decode_proposition, encode_proposition},
    scalar::{decode_scalar_term, encode_scalar_term},
    table::{ChildSink, TableChildren, TermEncoding, decode_term_table, encode_term_table},
};
use terminal_psi::{
    CorrelatedAffineBranchWitness, PrimitiveJudgment, ProofEvidenceEnvelope, ProofNode, ProofRule,
};
/// The canonical bytes of one proof evidence.
pub fn canonical_proof_evidence_bytes(proof: &ProofNode) -> Result<Vec<u8>, CodecError> {
    let mut writer = Writer::default();
    encode_proof_node(&mut writer, proof)?;
    Ok(writer.finish())
}

fn index(writer: &mut Writer, value: usize) -> Result<(), CodecError> {
    writer.u64(u64::try_from(value).map_err(|_| CodecError::NonCanonicalEncoding)?);
    Ok(())
}

fn optional_index(writer: &mut Writer, value: Option<usize>) -> Result<(), CodecError> {
    match value {
        None => writer.u8(0),
        Some(value) => {
            writer.u8_and_u64(
                1,
                u64::try_from(value).map_err(|_| CodecError::NonCanonicalEncoding)?,
            );
        }
    }
    Ok(())
}

fn indices(writer: &mut Writer, values: &[usize]) -> Result<(), CodecError> {
    writer.reserve(4usize.saturating_add(values.len().saturating_mul(8)));
    writer.len("proof evidence indices", values.len())?;
    for value in values {
        index(writer, *value)?;
    }
    Ok(())
}

fn branch(writer: &mut Writer, branch: &CorrelatedAffineBranchWitness) -> Result<(), CodecError> {
    encode_scalar_term(writer, &branch.root)?;
    encode_scalar_term(writer, &branch.target)?;
    writer.reserve(4usize.saturating_add(branch.steps.len().saturating_mul(9)));
    writer.len("correlated branch steps", branch.steps.len())?;
    for step in &branch.steps {
        index(writer, step.definition_axiom)?;
        optional_index(writer, step.literal_axiom)?;
    }
    Ok(())
}

// Encodes a ProofNode as a flat postorder term table (each row stores its rule
// tag, non-premise fields in declaration order, conclusion, and premise
// handles). Using the iterative table codec avoids recursive call stacks on
// deep derivations — verified by the 32,768-deep test on a 1 MiB stack below.
/// Estimates encoded byte length of a proof-evidence tree by walking nodes
/// through `ProofEvidenceTable` (bounded at 4,096 nodes so chunk sizing stays
/// cheap even on very large derivations).
pub fn estimate_proof_evidence_bytes(evidence: &ProofEvidenceEnvelope) -> usize {
    const MAX_SAMPLED_NODES: usize = 4096;
    const BYTES_PER_NODE: usize = 104;
    let nodes = psi_declaration_encoding::terms::table::estimate_term_table_nodes::<
        ProofEvidenceTable,
    >(&evidence.proof, MAX_SAMPLED_NODES);
    nodes.saturating_mul(BYTES_PER_NODE)
}

fn encode_proof_node(writer: &mut Writer, node: &ProofNode) -> Result<(), CodecError> {
    encode_term_table::<ProofEvidenceTable>(writer, node)
}

struct ProofEvidenceTable;

impl TermEncoding for ProofEvidenceTable {
    type Term = ProofNode;
    const LABEL: &'static str = "proof evidence node";

    #[inline]
    fn is_leaf(term: &Self::Term) -> bool {
        matches!(
            &term.rule,
            ProofRule::IntegerFloatExact
                | ProofRule::StructuralCaseExhaustion
                | ProofRule::Primitive(_)
                | ProofRule::SemanticAxiom { .. }
                | ProofRule::Assumption { .. }
                | ProofRule::IntegerCorrelatedForbiddenRoots { .. }
        )
    }

    fn children<'term>(term: &'term Self::Term, premises: &mut ChildSink<'term, Self::Term>) {
        match &term.rule {
            ProofRule::FloatIntegerConversion { premise, computed } => {
                premises.push(premise);
                if let Some(computed) = computed {
                    premises.push(computed);
                }
            }
            ProofRule::ValueEqualityTransport {
                premise,
                equalities,
            } => {
                premises.push(premise.as_ref());
                premises.extend(equalities.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::PredicateDenotation { premise } => {
                premises.push(premise);
            }
            ProofRule::IeeeFloatOrderChain(children)
            | ProofRule::FloatMeaningNormalization(children)
            | ProofRule::IntegerMathRemainderZero(children)
            | ProofRule::ConjunctionIntroduction(children) => {
                premises.extend(children.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::ConjunctionElimination { conjunction, .. } => {
                premises.push(conjunction);
            }
            ProofRule::DisjunctionIntroduction { disjunct, .. } => {
                premises.push(disjunct);
            }
            ProofRule::DisjunctionElimination {
                disjunction,
                branches,
            } => {
                premises.push(disjunction);
                premises.extend(branches.iter().map(std::sync::Arc::as_ref));
            }
            ProofRule::ImplicationIntroduction { body } => {
                premises.push(body);
            }
            ProofRule::ImplicationElimination {
                implication,
                premise,
            } => {
                premises.push(implication);
                premises.push(premise);
            }
            ProofRule::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            } => {
                premises.push(left_equals_middle);
                premises.push(middle_equals_right);
            }
            ProofRule::EqualitySymmetry { equality } => {
                premises.push(equality);
            }
            ProofRule::IntegerOrderWeakening { relation } => {
                premises.push(relation);
            }
            ProofRule::IntegerOrderDiscreteness { relation } => {
                premises.push(relation);
            }
            ProofRule::IntegerPowerOfTwoOrder { order } => {
                premises.push(order);
            }
            ProofRule::IntegerMathOrderTranslation { relation, .. } => {
                premises.push(relation);
            }
            ProofRule::IntegerMultiplyOrder {
                nonnegative,
                relation,
            } => {
                premises.push(nonnegative);
                premises.push(relation);
            }
            ProofRule::IntegerOrderAntisymmetry { forward, backward } => {
                premises.push(forward);
                premises.push(backward);
            }
            ProofRule::IntegerSubtractOrder {
                difference,
                positive,
            } => {
                premises.push(difference);
                premises.push(positive);
            }
            ProofRule::IntegerAddOrder { sum, positive } => {
                premises.push(sum);
                premises.push(positive);
            }
            ProofRule::IntegerSubtractAntitone {
                smaller,
                larger,
                order,
            } => {
                premises.push(smaller);
                premises.push(larger);
                premises.push(order);
            }
            ProofRule::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle,
                middle_less_or_equal_right,
            } => {
                premises.push(left_less_or_equal_middle);
                premises.push(middle_less_or_equal_right);
            }
            ProofRule::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            } => {
                premises.push(left_to_middle);
                premises.push(middle_to_right);
            }
            ProofRule::IntegerOrderSubstitution {
                relation, equality, ..
            } => {
                premises.push(relation);
                premises.push(equality);
            }
            ProofRule::IntegerAffineBound { root_bound, .. } => {
                premises.push(root_bound);
            }
            ProofRule::IntegerExactAddDefinitionBound {
                left_bound,
                right_bound,
                ..
            } => {
                premises.push(left_bound);
                premises.push(right_bound);
            }
            ProofRule::IntegerExactSubtractDefinitionBound {
                left_bound,
                right_bound,
                ..
            } => {
                premises.push(left_bound);
                premises.push(right_bound);
            }
            ProofRule::IntegerCastBound { root_bound, .. } => {
                premises.push(root_bound);
            }
            ProofRule::IntegerFloatExact
            | ProofRule::StructuralCaseExhaustion
            | ProofRule::Primitive(_)
            | ProofRule::SemanticAxiom { .. }
            | ProofRule::Assumption { .. }
            | ProofRule::IntegerCorrelatedForbiddenRoots { .. } => {}
        }
    }

    fn write_row(term: &Self::Term, writer: &mut Writer) -> Result<(), CodecError> {
        write_proof_row(writer, term)
    }

    fn read_row(
        reader: &mut Reader<'_>,
        children: &mut TableChildren<'_, Self::Term>,
    ) -> Result<Self::Term, CodecError> {
        read_proof_row(reader, children)
    }
}

// @Volatile: rule tags 0..=35 and PrimitiveJudgment tags 0..=5 must stay in
// lockstep with read_proof_row and wire/encoding.md. The match is exhaustive
// so adding a new ProofRule forces an explicit wire-tag decision.
fn write_proof_row(writer: &mut Writer, node: &ProofNode) -> Result<(), CodecError> {
    match &node.rule {
        ProofRule::IntegerFloatExact => writer.u8(32),
        ProofRule::StructuralCaseExhaustion => writer.u8(33),
        ProofRule::IntegerMultiplyOrder { .. } => writer.u8(34),
        ProofRule::IntegerMathRemainderZero(premises) => {
            writer.u8(35);
            writer.len("proof evidence children", premises.len())?;
        }
        ProofRule::FloatIntegerConversion { computed, .. } => {
            writer.u8(31);
            writer.u8(u8::from(computed.is_some()));
        }
        ProofRule::ValueEqualityTransport { equalities, .. } => {
            writer.u8(0);
            writer.len("proof evidence children", equalities.len())?;
        }
        ProofRule::PredicateDenotation { .. } => {
            writer.u8(1);
        }
        ProofRule::Primitive(judgment) => {
            writer.u8(2);
            writer.u8(match judgment {
                PrimitiveJudgment::Truth => 0,
                PrimitiveJudgment::ReflexiveEquality => 1,
                PrimitiveJudgment::ClosedIntegerRelation => 2,
                PrimitiveJudgment::IntegerCarrierBound => 3,
                PrimitiveJudgment::ClosedIeeeFloatRelation => 4,
                PrimitiveJudgment::ClosedFloatIntegerRelation => 5,
            });
        }
        ProofRule::SemanticAxiom { index: cited } => {
            writer.u8(3);
            index(writer, *cited)?;
        }
        ProofRule::Assumption { index: cited } => {
            writer.u8(4);
            index(writer, *cited)?;
        }
        ProofRule::ConjunctionIntroduction(children) => {
            writer.u8(5);
            writer.len("proof evidence children", children.len())?;
        }
        ProofRule::ConjunctionElimination { conjunct, .. } => {
            writer.u8(6);
            index(writer, *conjunct)?;
        }
        ProofRule::DisjunctionIntroduction {
            index: position, ..
        } => {
            writer.u8(7);
            index(writer, *position)?;
        }
        ProofRule::DisjunctionElimination { branches, .. } => {
            writer.u8(8);
            writer.len("proof evidence children", branches.len())?;
        }
        ProofRule::ImplicationIntroduction { .. } => {
            writer.u8(9);
        }
        ProofRule::ImplicationElimination { .. } => {
            writer.u8(10);
        }
        ProofRule::EqualityTransitivity { .. } => {
            writer.u8(11);
        }
        ProofRule::EqualitySymmetry { .. } => {
            writer.u8(12);
        }
        ProofRule::IntegerOrderWeakening { .. } => {
            writer.u8(13);
        }
        ProofRule::IntegerOrderDiscreteness { .. } => {
            writer.u8(14);
        }
        ProofRule::IntegerMathOrderTranslation { addend, .. } => {
            writer.u8(15);
            encode_integer_math_term(writer, addend)?;
        }
        ProofRule::IntegerOrderAntisymmetry { .. } => {
            writer.u8(16);
        }
        ProofRule::IntegerSubtractOrder { .. } => {
            writer.u8(17);
        }
        ProofRule::IntegerAddOrder { .. } => {
            writer.u8(18);
        }
        ProofRule::IntegerSubtractAntitone { .. } => {
            writer.u8(19);
        }
        ProofRule::IntegerLessOrEqualTransitivity { .. } => {
            writer.u8(20);
        }
        ProofRule::IntegerStrictOrderTransitivity { .. } => {
            writer.u8(21);
        }
        ProofRule::IntegerOrderSubstitution { endpoint, .. } => {
            writer.u8(22);
            index(writer, *endpoint)?;
        }
        ProofRule::IntegerAffineBound { witness, .. } => {
            writer.u8(23);
            encode_scalar_term(writer, &witness.root)?;
            encode_scalar_term(writer, &witness.target)?;
            indices(writer, &witness.definition_axioms)?;
            writer.len("affine literal axioms", witness.literal_axioms.len())?;
            for literal in &witness.literal_axioms {
                optional_index(writer, *literal)?;
            }
        }
        ProofRule::IntegerExactAddDefinitionBound {
            definition_axiom, ..
        } => {
            writer.u8(24);
            index(writer, *definition_axiom)?;
        }
        ProofRule::IntegerExactSubtractDefinitionBound {
            definition_axiom, ..
        } => {
            writer.u8(25);
            index(writer, *definition_axiom)?;
        }
        ProofRule::IntegerCastBound { witness, .. } => {
            writer.u8(26);
            encode_scalar_term(writer, &witness.root)?;
            encode_scalar_term(writer, &witness.target)?;
            indices(writer, &witness.definition_axioms)?;
        }
        ProofRule::IntegerCorrelatedForbiddenRoots { witness } => {
            writer.u8(27);
            branch(writer, &witness.dividend)?;
            branch(writer, &witness.divisor)?;
            index(writer, witness.definition_axiom_count)?;
            index(writer, witness.lower_bound_axiom)?;
            index(writer, witness.upper_bound_axiom)?;
            encode_proposition(writer, &witness.conclusion)?;
        }
        ProofRule::IntegerPowerOfTwoOrder { .. } => {
            writer.u8(28);
        }
        ProofRule::IeeeFloatOrderChain(premises) => {
            writer.u8(29);
            writer.len("proof evidence children", premises.len())?;
        }
        ProofRule::FloatMeaningNormalization(premises) => {
            writer.u8(30);
            writer.len("proof evidence children", premises.len())?;
        }
    }
    encode_proposition(writer, &node.conclusion)
}

/// A complete ordinary proof evidence, including its current proof-system marker.
pub struct ProofEvidence;
impl crate::fields::Field<ProofEvidenceEnvelope> for ProofEvidence {
    fn write(
        writer: &mut Writer,
        proof_evidence: &ProofEvidenceEnvelope,
    ) -> Result<(), CodecError> {
        writer.id(proof_evidence.identity);
        writer.u16(proof_evidence.proof_system_marker.get());
        encode_proof_node(writer, &proof_evidence.proof)
    }
    fn read(reader: &mut Reader<'_>) -> Result<ProofEvidenceEnvelope, CodecError> {
        let identity = reader.id("proof evidence identity")?;
        let proof_system_marker = terminal_psi::ProofSystemMarker::new(reader.u16()?).ok_or(
            CodecError::MalformedStructuralFoundation("unsupported proof-system marker"),
        )?;
        Ok(ProofEvidenceEnvelope {
            identity,
            proof_system_marker,
            proof: decode_term_table::<ProofEvidenceTable>(reader)?,
        })
    }
}

fn read_index(reader: &mut Reader<'_>) -> Result<usize, CodecError> {
    usize::try_from(reader.u64()?).map_err(|_| CodecError::NonCanonicalEncoding)
}
fn read_optional_index(reader: &mut Reader<'_>) -> Result<Option<usize>, CodecError> {
    match reader.u8()? {
        0 => Ok(None),
        1 => read_index(reader).map(Some),
        _ => Err(CodecError::NonCanonicalEncoding),
    }
}
fn read_indices(reader: &mut Reader<'_>) -> Result<Vec<usize>, CodecError> {
    let count = crate::wire::bounded_count(reader, 8)?;
    let mut indices = Vec::with_capacity(count);
    for _ in 0..count {
        indices.push(read_index(reader)?);
    }
    Ok(indices)
}
fn read_branch(reader: &mut Reader<'_>) -> Result<CorrelatedAffineBranchWitness, CodecError> {
    let root = decode_scalar_term(reader)?;
    let target = decode_scalar_term(reader)?;
    let count = crate::wire::bounded_count(reader, 9)?;
    let mut steps = Vec::with_capacity(count);
    for _ in 0..count {
        steps.push(terminal_psi::CorrelatedAffineStepWitness {
            definition_axiom: read_index(reader)?,
            literal_axiom: read_optional_index(reader)?,
        });
    }
    Ok(CorrelatedAffineBranchWitness {
        root,
        target,
        steps,
    })
}
fn read_leaf(reader: &mut Reader<'_>, rule: ProofRule) -> Result<ProofNode, CodecError> {
    Ok(ProofNode {
        conclusion: decode_proposition(reader)?,
        rule,
    })
}
fn read_unary(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ProofNode>,
    rule: impl FnOnce(std::sync::Arc<ProofNode>) -> ProofRule,
) -> Result<ProofNode, CodecError> {
    let conclusion = decode_proposition(reader)?;
    let child = std::sync::Arc::new(children.take_one(reader)?);
    Ok(ProofNode {
        conclusion,
        rule: rule(child),
    })
}
fn read_binary(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ProofNode>,
    rule: impl FnOnce(std::sync::Arc<ProofNode>, std::sync::Arc<ProofNode>) -> ProofRule,
) -> Result<ProofNode, CodecError> {
    let conclusion = decode_proposition(reader)?;
    let (left, right) = children.take_two(reader)?;
    Ok(ProofNode {
        conclusion,
        rule: rule(std::sync::Arc::new(left), std::sync::Arc::new(right)),
    })
}
fn read_node(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ProofNode>,
    count: usize,
    rule: impl FnOnce(Vec<ProofNode>) -> ProofRule,
) -> Result<ProofNode, CodecError> {
    let conclusion = decode_proposition(reader)?;
    let children = children.take(reader, count)?;
    Ok(ProofNode {
        conclusion,
        rule: rule(children),
    })
}
fn read_proof_row(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ProofNode>,
) -> Result<ProofNode, CodecError> {
    use ProofRule as R;
    match reader.u8()? {
        // Wire count covers only the equalities tail; add 1 for the leading premise.
        0 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            let total = count
                .checked_add(1)
                .ok_or(CodecError::NonCanonicalEncoding)?;
            read_node(reader, children, total, |children| {
                let mut children = children.into_iter();
                R::ValueEqualityTransport {
                    premise: std::sync::Arc::new(children.next().expect("checked child count")),
                    equalities: children.map(std::sync::Arc::new).collect(),
                }
            })
        }
        1 => read_unary(reader, children, |premise| R::PredicateDenotation {
            premise,
        }),
        2 => {
            let judgment = match reader.u8()? {
                0 => PrimitiveJudgment::Truth,
                1 => PrimitiveJudgment::ReflexiveEquality,
                2 => PrimitiveJudgment::ClosedIntegerRelation,
                3 => PrimitiveJudgment::IntegerCarrierBound,
                4 => PrimitiveJudgment::ClosedIeeeFloatRelation,
                5 => PrimitiveJudgment::ClosedFloatIntegerRelation,
                _ => return Err(CodecError::NonCanonicalEncoding),
            };
            read_leaf(reader, R::Primitive(judgment))
        }
        3 => {
            let index = read_index(reader)?;
            read_leaf(reader, R::SemanticAxiom { index })
        }
        4 => {
            let index = read_index(reader)?;
            read_leaf(reader, R::Assumption { index })
        }
        5 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            read_node(reader, children, count, |children| {
                R::ConjunctionIntroduction(children.into_iter().map(std::sync::Arc::new).collect())
            })
        }
        6 => {
            let conjunct = read_index(reader)?;
            read_unary(reader, children, |conjunction| R::ConjunctionElimination {
                conjunction,
                conjunct,
            })
        }
        7 => {
            let index = read_index(reader)?;
            read_unary(reader, children, |disjunct| R::DisjunctionIntroduction {
                disjunct,
                index,
            })
        }
        // Wire count covers only the branch proofs; add 1 for the leading disjunction.
        8 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            let total = count
                .checked_add(1)
                .ok_or(CodecError::NonCanonicalEncoding)?;
            read_node(reader, children, total, |children| {
                let mut children = children.into_iter();
                R::DisjunctionElimination {
                    disjunction: std::sync::Arc::new(children.next().expect("checked child count")),
                    branches: children.map(std::sync::Arc::new).collect(),
                }
            })
        }
        9 => read_unary(reader, children, |body| R::ImplicationIntroduction { body }),
        10 => read_binary(reader, children, |implication, premise| {
            R::ImplicationElimination {
                implication,
                premise,
            }
        }),
        11 => read_binary(
            reader,
            children,
            |left_equals_middle, middle_equals_right| R::EqualityTransitivity {
                left_equals_middle,
                middle_equals_right,
            },
        ),
        12 => read_unary(reader, children, |equality| R::EqualitySymmetry {
            equality,
        }),
        13 => read_unary(reader, children, |relation| R::IntegerOrderWeakening {
            relation,
        }),
        14 => read_unary(reader, children, |relation| R::IntegerOrderDiscreteness {
            relation,
        }),
        15 => {
            let addend = std::sync::Arc::new(
                psi_declaration_encoding::terms::integer::decode_integer_math_term(reader)?,
            );
            read_unary(reader, children, |relation| {
                R::IntegerMathOrderTranslation { relation, addend }
            })
        }
        16 => read_binary(reader, children, |forward, backward| {
            R::IntegerOrderAntisymmetry { forward, backward }
        }),
        17 => read_binary(reader, children, |difference, positive| {
            R::IntegerSubtractOrder {
                difference,
                positive,
            }
        }),
        18 => read_binary(reader, children, |sum, positive| R::IntegerAddOrder {
            sum,
            positive,
        }),
        19 => read_node(reader, children, 3, |children| {
            let mut children = children.into_iter();
            R::IntegerSubtractAntitone {
                smaller: std::sync::Arc::new(children.next().expect("checked child count")),
                larger: std::sync::Arc::new(children.next().expect("checked child count")),
                order: std::sync::Arc::new(children.next().expect("checked child count")),
            }
        }),
        20 => read_binary(
            reader,
            children,
            |left_less_or_equal_middle, middle_less_or_equal_right| {
                R::IntegerLessOrEqualTransitivity {
                    left_less_or_equal_middle,
                    middle_less_or_equal_right,
                }
            },
        ),
        21 => read_binary(reader, children, |left_to_middle, middle_to_right| {
            R::IntegerStrictOrderTransitivity {
                left_to_middle,
                middle_to_right,
            }
        }),
        22 => {
            let endpoint = read_index(reader)?;
            read_binary(reader, children, |relation, equality| {
                R::IntegerOrderSubstitution {
                    relation,
                    equality,
                    endpoint,
                }
            })
        }
        23 => {
            let root = decode_scalar_term(reader)?;
            let target = decode_scalar_term(reader)?;
            let definition_axioms = read_indices(reader)?;
            let count = crate::wire::bounded_count(reader, 1)?;
            let mut literal_axioms = Vec::with_capacity(count);
            for _ in 0..count {
                literal_axioms.push(read_optional_index(reader)?);
            }
            let witness = std::sync::Arc::new(terminal_psi::IntegerAffineWitness {
                root,
                target,
                definition_axioms,
                literal_axioms,
            });
            read_unary(reader, children, |root_bound| R::IntegerAffineBound {
                root_bound,
                witness,
            })
        }
        24 => {
            let definition_axiom = read_index(reader)?;
            read_binary(reader, children, |left_bound, right_bound| {
                R::IntegerExactAddDefinitionBound {
                    left_bound,
                    right_bound,
                    definition_axiom,
                }
            })
        }
        25 => {
            let definition_axiom = read_index(reader)?;
            read_binary(reader, children, |left_bound, right_bound| {
                R::IntegerExactSubtractDefinitionBound {
                    left_bound,
                    right_bound,
                    definition_axiom,
                }
            })
        }
        26 => {
            let witness = std::sync::Arc::new(terminal_psi::IntegerCastChainWitness {
                root: decode_scalar_term(reader)?,
                target: decode_scalar_term(reader)?,
                definition_axioms: read_indices(reader)?,
            });
            read_unary(reader, children, |root_bound| R::IntegerCastBound {
                root_bound,
                witness,
            })
        }
        27 => {
            let witness =
                std::sync::Arc::new(terminal_psi::IntegerCorrelatedForbiddenRootWitness {
                    dividend: read_branch(reader)?,
                    divisor: read_branch(reader)?,
                    definition_axiom_count: read_index(reader)?,
                    lower_bound_axiom: read_index(reader)?,
                    upper_bound_axiom: read_index(reader)?,
                    conclusion: decode_proposition(reader)?,
                });
            read_leaf(reader, R::IntegerCorrelatedForbiddenRoots { witness })
        }
        28 => read_unary(reader, children, |order| R::IntegerPowerOfTwoOrder {
            order,
        }),
        29 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            read_node(reader, children, count, |children| {
                R::IeeeFloatOrderChain(children.into_iter().map(std::sync::Arc::new).collect())
            })
        }
        30 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            read_node(reader, children, count, |children| {
                R::FloatMeaningNormalization(
                    children.into_iter().map(std::sync::Arc::new).collect(),
                )
            })
        }
        // The flag selects the one-premise form or the form that also
        // transports a separately checked computed goal.
        31 => match reader.u8()? {
            0 => read_unary(reader, children, |premise| R::FloatIntegerConversion {
                premise,
                computed: None,
            }),
            1 => read_binary(reader, children, |premise, computed| {
                R::FloatIntegerConversion {
                    premise,
                    computed: Some(computed),
                }
            }),
            _ => Err(CodecError::NonCanonicalEncoding),
        },
        32 => read_leaf(reader, R::IntegerFloatExact),
        33 => read_leaf(reader, R::StructuralCaseExhaustion),
        34 => read_binary(reader, children, |nonnegative, relation| {
            R::IntegerMultiplyOrder {
                nonnegative,
                relation,
            }
        }),
        35 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            read_node(reader, children, count, |children| {
                R::IntegerMathRemainderZero(children.into_iter().map(std::sync::Arc::new).collect())
            })
        }
        _ => Err(CodecError::NonCanonicalEncoding),
    }
}

#[cfg(test)]
mod tests {
    use super::{ProofEvidenceTable, canonical_proof_evidence_bytes};
    use crate::wire::Reader;
    use psi_declaration_encoding::terms::table::decode_term_table;
    use semantic_vocabulary::Proposition;
    use std::sync::Arc;
    use terminal_psi::{PrimitiveJudgment, ProofNode, ProofRule};

    const ONE_MIB_STACK: usize = 1024 * 1024;
    const DEEP_CHAIN: usize = 32_768;

    #[test]
    fn deep_proof_node_proof_evidence_round_trips_on_one_mib_stack() {
        std::thread::Builder::new()
            .stack_size(ONE_MIB_STACK)
            .spawn(|| {
                let mut proof = ProofNode {
                    conclusion: Proposition::Truth,
                    rule: ProofRule::Primitive(PrimitiveJudgment::Truth),
                };
                for _ in 0..DEEP_CHAIN {
                    proof = ProofNode {
                        conclusion: Proposition::Truth,
                        rule: ProofRule::IntegerOrderWeakening {
                            relation: Arc::new(proof),
                        },
                    };
                }
                let encoded =
                    canonical_proof_evidence_bytes(&proof).expect("encode deep proof evidence");
                let mut reader = Reader::new(&encoded);
                let decoded = decode_term_table::<ProofEvidenceTable>(&mut reader)
                    .expect("decode deep proof evidence");
                assert_eq!(reader.remaining(), 0);
                assert_eq!(decoded, proof);
                assert_eq!(
                    canonical_proof_evidence_bytes(&decoded).expect("re-encode deep proof"),
                    encoded
                );
                drop(decoded);
                drop(proof);
            })
            .expect("spawn 1 MiB proof evidence test thread")
            .join()
            .expect("deep proof evidence round-trip must not overflow a 1 MiB stack");
    }
}
