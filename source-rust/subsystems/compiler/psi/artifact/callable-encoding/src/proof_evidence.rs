// Encodes and decodes ProofEvidenceEnvelope and postorder ProofNode derivation
// trees using psi_declaration_encoding's iterative term-table codec.
use crate::CodecError;
use crate::wire::{Reader, Writer};
use psi_declaration_encoding::terms::{
    integer::encode_integer_math_term,
    proposition::encode_proposition,
    scalar::encode_scalar_term,
    table::{ChildSink, TableChildren, TermEncoding, decode_term_table, encode_term_table},
};
use semantic_vocabulary::Proposition;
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

/// Reusable postorder scratch buffers holding interior `Arc<ProofNode>` entries
/// directly so parent rows move 8-byte handles without re-wrapping `ProofNode`.
pub struct ProofNodeScratch(
    psi_declaration_encoding::terms::table::TermTableScratch<std::sync::Arc<ProofNode>>,
);

impl Default for ProofNodeScratch {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl ProofNodeScratch {
    #[inline]
    pub fn new() -> Self {
        Self(psi_declaration_encoding::terms::table::TermTableScratch::new())
    }
}

trait ProofChild: Sized {
    fn into_arc(self) -> std::sync::Arc<ProofNode>;
    fn into_arc_vec(values: Vec<Self>) -> Vec<std::sync::Arc<ProofNode>>;
}

impl ProofChild for std::sync::Arc<ProofNode> {
    #[inline(always)]
    fn into_arc(self) -> std::sync::Arc<ProofNode> {
        self
    }

    #[inline(always)]
    fn into_arc_vec(values: Vec<Self>) -> Vec<std::sync::Arc<ProofNode>> {
        values
    }
}

impl ProofChild for ProofNode {
    #[inline(always)]
    fn into_arc(self) -> std::sync::Arc<ProofNode> {
        std::sync::Arc::new(self)
    }

    #[inline]
    fn into_arc_vec(values: Vec<Self>) -> Vec<std::sync::Arc<ProofNode>> {
        values.into_iter().map(std::sync::Arc::new).collect()
    }
}

/// Borrowed canonical wire spans for a seal's goal, assumptions, and axioms,
/// enabling exact byte-verified reuse of repeated `Proposition` conclusions
/// inside the same seal's proof tree without skipping validation.
pub struct SealPropositionSlices<'a> {
    pub bytes: &'a [u8],
    pub goal_span: (usize, usize),
    pub goal: &'a Proposition,
    pub assumption_spans: &'a [(usize, usize)],
    pub assumptions: &'a [Proposition],
    pub axiom_spans: &'a [(usize, usize)],
    pub axioms: &'a [Proposition],
}

#[inline(always)]
fn try_reuse_span(
    reader: &mut Reader<'_>,
    bytes: &[u8],
    span: (usize, usize),
    proposition: &Proposition,
) -> Option<Proposition> {
    if reader.tracks_integer_types() {
        return None;
    }
    let slice = bytes.get(span.0..span.1)?;
    if reader.remaining_slice().starts_with(slice) {
        reader.skip(slice.len());
        Some(proposition.clone())
    } else {
        None
    }
}

#[inline]
fn decode_conclusion_prop(
    reader: &mut Reader<'_>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    root_goal: Option<(&[u8], (usize, usize), &Proposition)>,
) -> Result<Proposition, CodecError> {
    if let Some((bytes, span, goal)) = root_goal
        && let Some(reused) = try_reuse_span(reader, bytes, span, goal)
    {
        return Ok(reused);
    }
    psi_declaration_encoding::terms::proposition::decode_proposition_with_scratch(
        reader,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
    )
}

impl ProofEvidence {
    pub fn read_in(
        reader: &mut Reader<'_>,
        proof_scratch: &mut ProofNodeScratch,
        prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
        scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
            semantic_vocabulary::ScalarTerm,
        >,
        integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
            semantic_vocabulary::IntegerMathTerm,
        >,
    ) -> Result<ProofEvidenceEnvelope, CodecError> {
        Self::read_in_with_seal_slices(
            reader,
            proof_scratch,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            None,
        )
    }

    pub fn read_in_with_seal_slices(
        reader: &mut Reader<'_>,
        proof_scratch: &mut ProofNodeScratch,
        prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
        scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
            semantic_vocabulary::ScalarTerm,
        >,
        integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
            semantic_vocabulary::IntegerMathTerm,
        >,
        seal_slices: Option<&SealPropositionSlices<'_>>,
    ) -> Result<ProofEvidenceEnvelope, CodecError> {
        let (identity, proof_system_marker) = if let Some(chunk) = reader.peek_chunk::<10>()
            && let Some(identity) =
                semantic_vocabulary::EvidenceIdentity::new(u64::from_le_bytes([
                    chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                ]))
            && let Some(marker) =
                terminal_psi::ProofSystemMarker::new(u16::from_le_bytes([chunk[8], chunk[9]]))
        {
            reader.skip(10);
            (identity, marker)
        } else {
            let identity = reader.id("proof evidence identity")?;
            let proof_system_marker = terminal_psi::ProofSystemMarker::new(reader.u16()?).ok_or(
                CodecError::MalformedStructuralFoundation("unsupported proof-system marker"),
            )?;
            (identity, proof_system_marker)
        };
        let proof =
            psi_declaration_encoding::terms::table::decode_term_table_arc_with_root_flag_and_scratch(
                reader,
                ProofEvidenceTable::LABEL,
                &mut proof_scratch.0,
                |reader, children, is_root| {
                    read_proof_row_in(
                        reader,
                        children,
                        prop_scratch,
                        scalar_scratch,
                        integer_scratch,
                        seal_slices,
                        is_root,
                    )
                },
            )?;
        Ok(ProofEvidenceEnvelope {
            identity,
            proof_system_marker,
            proof,
        })
    }
}

#[inline]
fn read_index(reader: &mut Reader<'_>) -> Result<usize, CodecError> {
    usize::try_from(reader.u64()?).map_err(|_| CodecError::NonCanonicalEncoding)
}
#[inline]
fn read_optional_index(reader: &mut Reader<'_>) -> Result<Option<usize>, CodecError> {
    match reader.u8()? {
        0 => Ok(None),
        1 => read_index(reader).map(Some),
        _ => Err(CodecError::NonCanonicalEncoding),
    }
}
#[inline]
fn read_indices(reader: &mut Reader<'_>) -> Result<Vec<usize>, CodecError> {
    let count = crate::wire::bounded_count(reader, 8)?;
    if count == 0 {
        return Ok(Vec::new());
    }
    let raw_bytes = reader.take(count * 8)?;
    let mut indices = Vec::with_capacity(count);
    for chunk in raw_bytes.as_chunks::<8>().0 {
        indices.push(
            usize::try_from(u64::from_le_bytes(*chunk))
                .map_err(|_| CodecError::NonCanonicalEncoding)?,
        );
    }
    Ok(indices)
}
fn read_branch(
    reader: &mut Reader<'_>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
) -> Result<CorrelatedAffineBranchWitness, CodecError> {
    let root =
        psi_declaration_encoding::terms::scalar::decode_scalar_term_in(reader, scalar_scratch)?;
    let target =
        psi_declaration_encoding::terms::scalar::decode_scalar_term_in(reader, scalar_scratch)?;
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
#[inline]
fn read_leaf(
    reader: &mut Reader<'_>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    root_goal: Option<(&[u8], (usize, usize), &Proposition)>,
    rule: ProofRule,
) -> Result<ProofNode, CodecError> {
    Ok(ProofNode {
        conclusion: decode_conclusion_prop(
            reader,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            root_goal,
        )?,
        rule,
    })
}
#[inline]
fn read_unary<Child: ProofChild>(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Child>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    root_goal: Option<(&[u8], (usize, usize), &Proposition)>,
    rule: impl FnOnce(std::sync::Arc<ProofNode>) -> ProofRule,
) -> Result<ProofNode, CodecError> {
    let conclusion = decode_conclusion_prop(
        reader,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
        root_goal,
    )?;
    let child = children.take_one(reader)?.into_arc();
    Ok(ProofNode {
        conclusion,
        rule: rule(child),
    })
}
#[inline]
fn read_binary<Child: ProofChild>(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Child>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    root_goal: Option<(&[u8], (usize, usize), &Proposition)>,
    rule: impl FnOnce(std::sync::Arc<ProofNode>, std::sync::Arc<ProofNode>) -> ProofRule,
) -> Result<ProofNode, CodecError> {
    let conclusion = decode_conclusion_prop(
        reader,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
        root_goal,
    )?;
    let (left, right) = children.take_two(reader)?;
    Ok(ProofNode {
        conclusion,
        rule: rule(left.into_arc(), right.into_arc()),
    })
}
fn read_node<Child: ProofChild>(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Child>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    root_goal: Option<(&[u8], (usize, usize), &Proposition)>,
    count: usize,
    rule: impl FnOnce(Vec<std::sync::Arc<ProofNode>>) -> ProofRule,
) -> Result<ProofNode, CodecError> {
    let conclusion = decode_conclusion_prop(
        reader,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
        root_goal,
    )?;
    let children = Child::into_arc_vec(children.take(reader, count)?);
    Ok(ProofNode {
        conclusion,
        rule: rule(children),
    })
}
fn read_proof_row(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, ProofNode>,
) -> Result<ProofNode, CodecError> {
    let mut prop_scratch = psi_declaration_encoding::terms::table::TermTableScratch::new();
    let mut scalar_scratch = psi_declaration_encoding::terms::table::TermTableScratch::new();
    let mut integer_scratch = psi_declaration_encoding::terms::table::TermTableScratch::new();
    read_proof_row_in(
        reader,
        children,
        &mut prop_scratch,
        &mut scalar_scratch,
        &mut integer_scratch,
        None,
        false,
    )
}
#[allow(clippy::too_many_arguments)]
fn read_proof_row_in<Child: ProofChild>(
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Child>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    seal_slices: Option<&SealPropositionSlices<'_>>,
    is_root: bool,
) -> Result<ProofNode, CodecError> {
    let tag = reader.u8()?;
    read_proof_row_in_tagged(
        tag,
        reader,
        children,
        prop_scratch,
        scalar_scratch,
        integer_scratch,
        seal_slices,
        is_root,
    )
}
#[inline(always)]
#[allow(clippy::too_many_arguments)]
fn read_proof_row_in_tagged<Child: ProofChild>(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Child>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    seal_slices: Option<&SealPropositionSlices<'_>>,
    is_root: bool,
) -> Result<ProofNode, CodecError> {
    use ProofRule as R;
    let root_goal = if is_root {
        seal_slices.map(|slices| (slices.bytes, slices.goal_span, slices.goal))
    } else {
        None
    };
    let (extra_index, judgment) = match tag {
        0 | 5 => (
            crate::wire::bounded_count(reader, 4)?,
            PrimitiveJudgment::Truth,
        ),
        1 | 9..=14 | 16..=18 | 20 | 21 => (0, PrimitiveJudgment::Truth),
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
            (0, judgment)
        }
        3 | 4 | 6 | 7 | 22 | 24 | 25 => (read_index(reader)?, PrimitiveJudgment::Truth),
        15 => {
            let addend = std::sync::Arc::new(
                psi_declaration_encoding::terms::integer::decode_integer_math_term_in(
                    reader,
                    integer_scratch,
                    scalar_scratch,
                )?,
            );
            return read_unary(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                |relation| R::IntegerMathOrderTranslation { relation, addend },
            );
        }
        23 | 26 => {
            return read_proof_row_witness(
                tag,
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
            );
        }
        _ => {
            return read_proof_row_cold(
                tag,
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
            );
        }
    };
    let conclusion = if let Some(slices) = seal_slices {
        if is_root
            && let Some(reused) =
                try_reuse_span(reader, slices.bytes, slices.goal_span, slices.goal)
        {
            reused
        } else if tag == 4
            && let Some(&span) = slices.assumption_spans.get(extra_index)
            && let Some(prop) = slices.assumptions.get(extra_index)
            && let Some(reused) = try_reuse_span(reader, slices.bytes, span, prop)
        {
            reused
        } else if tag == 3
            && let Some(&span) = slices.axiom_spans.get(extra_index)
            && let Some(prop) = slices.axioms.get(extra_index)
            && let Some(reused) = try_reuse_span(reader, slices.bytes, span, prop)
        {
            reused
        } else {
            decode_conclusion_prop(reader, prop_scratch, scalar_scratch, integer_scratch, None)?
        }
    } else {
        decode_conclusion_prop(reader, prop_scratch, scalar_scratch, integer_scratch, None)?
    };
    let rule = match tag {
        0 => {
            let (premise, equalities) = children.take_one_and_rest(reader, extra_index)?;
            R::ValueEqualityTransport {
                premise: premise.into_arc(),
                equalities: Child::into_arc_vec(equalities),
            }
        }
        1 => R::PredicateDenotation {
            premise: children.take_one(reader)?.into_arc(),
        },
        2 => R::Primitive(judgment),
        3 => R::SemanticAxiom { index: extra_index },
        4 => R::Assumption { index: extra_index },
        5 => R::ConjunctionIntroduction(Child::into_arc_vec(children.take(reader, extra_index)?)),
        6 => R::ConjunctionElimination {
            conjunction: children.take_one(reader)?.into_arc(),
            conjunct: extra_index,
        },
        7 => R::DisjunctionIntroduction {
            disjunct: children.take_one(reader)?.into_arc(),
            index: extra_index,
        },
        9 => R::ImplicationIntroduction {
            body: children.take_one(reader)?.into_arc(),
        },
        10 => {
            let (implication, premise) = children.take_two(reader)?;
            R::ImplicationElimination {
                implication: implication.into_arc(),
                premise: premise.into_arc(),
            }
        }
        11 => {
            let (left_equals_middle, middle_equals_right) = children.take_two(reader)?;
            R::EqualityTransitivity {
                left_equals_middle: left_equals_middle.into_arc(),
                middle_equals_right: middle_equals_right.into_arc(),
            }
        }
        12 => R::EqualitySymmetry {
            equality: children.take_one(reader)?.into_arc(),
        },
        13 => R::IntegerOrderWeakening {
            relation: children.take_one(reader)?.into_arc(),
        },
        14 => R::IntegerOrderDiscreteness {
            relation: children.take_one(reader)?.into_arc(),
        },
        16 => {
            let (forward, backward) = children.take_two(reader)?;
            R::IntegerOrderAntisymmetry {
                forward: forward.into_arc(),
                backward: backward.into_arc(),
            }
        }
        17 => {
            let (difference, positive) = children.take_two(reader)?;
            R::IntegerSubtractOrder {
                difference: difference.into_arc(),
                positive: positive.into_arc(),
            }
        }
        18 => {
            let (sum, positive) = children.take_two(reader)?;
            R::IntegerAddOrder {
                sum: sum.into_arc(),
                positive: positive.into_arc(),
            }
        }
        20 => {
            let (left_less_or_equal_middle, middle_less_or_equal_right) =
                children.take_two(reader)?;
            R::IntegerLessOrEqualTransitivity {
                left_less_or_equal_middle: left_less_or_equal_middle.into_arc(),
                middle_less_or_equal_right: middle_less_or_equal_right.into_arc(),
            }
        }
        21 => {
            let (left_to_middle, middle_to_right) = children.take_two(reader)?;
            R::IntegerStrictOrderTransitivity {
                left_to_middle: left_to_middle.into_arc(),
                middle_to_right: middle_to_right.into_arc(),
            }
        }
        22 => {
            let (relation, equality) = children.take_two(reader)?;
            R::IntegerOrderSubstitution {
                relation: relation.into_arc(),
                equality: equality.into_arc(),
                endpoint: extra_index,
            }
        }
        24 => {
            let (left_bound, right_bound) = children.take_two(reader)?;
            R::IntegerExactAddDefinitionBound {
                left_bound: left_bound.into_arc(),
                right_bound: right_bound.into_arc(),
                definition_axiom: extra_index,
            }
        }
        25 => {
            let (left_bound, right_bound) = children.take_two(reader)?;
            R::IntegerExactSubtractDefinitionBound {
                left_bound: left_bound.into_arc(),
                right_bound: right_bound.into_arc(),
                definition_axiom: extra_index,
            }
        }
        _ => unreachable!(),
    };
    Ok(ProofNode { conclusion, rule })
}

#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn read_proof_row_witness<Child: ProofChild>(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Child>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    root_goal: Option<(&[u8], (usize, usize), &Proposition)>,
) -> Result<ProofNode, CodecError> {
    use ProofRule as R;
    match tag {
        23 => {
            let root = psi_declaration_encoding::terms::scalar::decode_scalar_term_in(
                reader,
                scalar_scratch,
            )?;
            let target = psi_declaration_encoding::terms::scalar::decode_scalar_term_in(
                reader,
                scalar_scratch,
            )?;
            let definition_axioms = read_indices(reader)?;
            let count = crate::wire::bounded_count(reader, 1)?;
            let mut literal_axioms = Vec::new();
            literal_axioms
                .try_reserve_exact(count)
                .map_err(|_| CodecError::CollectionTooLong("affine literal axioms"))?;
            for _ in 0..count {
                let value = if let Some(&[0]) = reader.peek_chunk::<1>() {
                    reader.skip(1);
                    None
                } else if let Some(chunk) = reader.peek_chunk::<9>()
                    && chunk[0] == 1
                {
                    let index = usize::try_from(u64::from_le_bytes([
                        chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
                        chunk[8],
                    ]))
                    .map_err(|_| CodecError::NonCanonicalEncoding)?;
                    reader.skip(9);
                    Some(index)
                } else {
                    read_optional_index(reader)?
                };
                literal_axioms.push(value);
            }
            let witness = std::sync::Arc::new(terminal_psi::IntegerAffineWitness {
                root,
                target,
                definition_axioms,
                literal_axioms,
            });
            read_unary(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                |root_bound| R::IntegerAffineBound {
                    root_bound,
                    witness,
                },
            )
        }
        26 => {
            let witness = std::sync::Arc::new(terminal_psi::IntegerCastChainWitness {
                root: psi_declaration_encoding::terms::scalar::decode_scalar_term_in(
                    reader,
                    scalar_scratch,
                )?,
                target: psi_declaration_encoding::terms::scalar::decode_scalar_term_in(
                    reader,
                    scalar_scratch,
                )?,
                definition_axioms: read_indices(reader)?,
            });
            read_unary(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                |root_bound| R::IntegerCastBound {
                    root_bound,
                    witness,
                },
            )
        }
        _ => unreachable!(),
    }
}

#[cold]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
fn read_proof_row_cold<Child: ProofChild>(
    tag: u8,
    reader: &mut Reader<'_>,
    children: &mut TableChildren<'_, Child>,
    prop_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<Proposition>,
    scalar_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::ScalarTerm,
    >,
    integer_scratch: &mut psi_declaration_encoding::terms::table::TermTableScratch<
        semantic_vocabulary::IntegerMathTerm,
    >,
    root_goal: Option<(&[u8], (usize, usize), &Proposition)>,
) -> Result<ProofNode, CodecError> {
    use ProofRule as R;
    match tag {
        // Wire count covers only the branch proofs; add 1 for the leading disjunction.
        8 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            let total = count
                .checked_add(1)
                .ok_or(CodecError::NonCanonicalEncoding)?;
            read_node(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                total,
                |mut children| {
                    let branches = children.split_off(1);
                    let disjunction = children.pop().expect("checked child count");
                    R::DisjunctionElimination {
                        disjunction,
                        branches,
                    }
                },
            )
        }
        19 => read_node(
            reader,
            children,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            root_goal,
            3,
            |mut children| {
                let order = children.pop().expect("checked child count");
                let larger = children.pop().expect("checked child count");
                let smaller = children.pop().expect("checked child count");
                R::IntegerSubtractAntitone {
                    smaller,
                    larger,
                    order,
                }
            },
        ),
        27 => {
            let witness =
                std::sync::Arc::new(terminal_psi::IntegerCorrelatedForbiddenRootWitness {
                    dividend: read_branch(reader, scalar_scratch)?,
                    divisor: read_branch(reader, scalar_scratch)?,
                    definition_axiom_count: read_index(reader)?,
                    lower_bound_axiom: read_index(reader)?,
                    upper_bound_axiom: read_index(reader)?,
                    conclusion:
                        psi_declaration_encoding::terms::proposition::decode_proposition_with_scratch(
                            reader,
                            prop_scratch,
                            scalar_scratch,
                            integer_scratch,
                        )?,
                });
            read_leaf(
                reader,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                R::IntegerCorrelatedForbiddenRoots { witness },
            )
        }
        28 => read_unary(
            reader,
            children,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            root_goal,
            |order| R::IntegerPowerOfTwoOrder { order },
        ),
        29 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            read_node(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                count,
                R::IeeeFloatOrderChain,
            )
        }
        30 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            read_node(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                count,
                R::FloatMeaningNormalization,
            )
        }
        // The flag selects the one-premise form or the form that also
        // transports a separately checked computed goal.
        31 => match reader.u8()? {
            0 => read_unary(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                |premise| R::FloatIntegerConversion {
                    premise,
                    computed: None,
                },
            ),
            1 => read_binary(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                |premise, computed| R::FloatIntegerConversion {
                    premise,
                    computed: Some(computed),
                },
            ),
            _ => Err(CodecError::NonCanonicalEncoding),
        },
        32 => read_leaf(
            reader,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            root_goal,
            R::IntegerFloatExact,
        ),
        33 => read_leaf(
            reader,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            root_goal,
            R::StructuralCaseExhaustion,
        ),
        34 => read_binary(
            reader,
            children,
            prop_scratch,
            scalar_scratch,
            integer_scratch,
            root_goal,
            |nonnegative, relation| R::IntegerMultiplyOrder {
                nonnegative,
                relation,
            },
        ),
        35 => {
            let count = crate::wire::bounded_count(reader, 4)?;
            read_node(
                reader,
                children,
                prop_scratch,
                scalar_scratch,
                integer_scratch,
                root_goal,
                count,
                R::IntegerMathRemainderZero,
            )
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
