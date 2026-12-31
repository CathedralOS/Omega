// Finds the structural declarations one contract clause can name, so hashing a
// commitment does not scan every declaration in the module for each identity.

use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Segment, ClauseCarrier, ClauseOperand, Proposition,
    ScalarReadProjection, ScalarTerm,
};
use std::hash::Hasher;
use terminal_psi::{StructuralTypeDeclaration, TerminalIdentityIndex};

/// The declaring rows of every structural type, field and case identity.
///
/// The portable encoder spells an identity by its declaring row and falls back
/// to the raw number unless exactly one row declares it. A selection therefore
/// keeps *every* row declaring an identity, so a clause hashes to the same
/// bytes over its selection as over the whole catalogue.
pub(crate) struct CommitmentTypes<'types> {
    types: &'types [StructuralTypeDeclaration],
    /// `(identity, row)` in ascending order. Types, fields and cases share one
    /// lane: selecting a row through the wrong lane only widens a selection.
    owners: Box<[(u64, u32)]>,
}

impl<'types> CommitmentTypes<'types> {
    pub(crate) fn new(types: &'types [StructuralTypeDeclaration]) -> Result<Self, &'static str> {
        let mut owners = Vec::with_capacity(types.len());
        for (row, declaration) in types.iter().enumerate() {
            let row = u32::try_from(row).map_err(|_| "structural catalogue exceeds u32 rows")?;
            owners.push((declaration.id.get(), row));
            for case in declaration.shape.cases() {
                owners.push((case.id.get(), row));
            }
            for field in declaration.shape.fields() {
                owners.push((field.id.get(), row));
            }
        }
        owners.sort_unstable();
        owners.dedup();
        Ok(Self {
            types,
            owners: owners.into_boxed_slice(),
        })
    }

    /// Hashes each clause exactly as `hash_proposition_for_commitment` does
    /// over the whole catalogue.
    pub(super) fn hash_clauses<'text, 'clause>(
        &self,
        identity_text: &'text impl Fn(TerminalIdentityIndex) -> Option<&'text str>,
        clauses: impl Iterator<Item = &'clause Proposition> + Clone,
        hasher: &mut impl Hasher,
    ) {
        let selected = self.declaring(clauses.clone());
        for clause in clauses {
            terminal_psi::types::hash_proposition_for_commitment(
                &selected,
                identity_text,
                clause,
                hasher,
            );
        }
    }

    /// Every row declaring an identity that `clauses` mention, in catalogue order.
    fn declaring<'clause>(
        &self,
        clauses: impl Iterator<Item = &'clause Proposition>,
    ) -> Vec<StructuralTypeDeclaration> {
        let mut mentioned = Vec::new();
        for clause in clauses {
            collect_identities(clause, &mut mentioned);
        }
        mentioned.sort_unstable();
        mentioned.dedup();
        let mut rows = Vec::new();
        for identity in mentioned {
            let first = self.owners.partition_point(|&(owned, _)| owned < identity);
            rows.extend(
                self.owners[first..]
                    .iter()
                    .take_while(|&&(owned, _)| owned == identity)
                    .map(|&(_, row)| row),
            );
        }
        rows.sort_unstable();
        rows.dedup();
        rows.into_iter()
            .map(|row| self.types[row as usize].clone())
            .collect()
    }
}

fn segment_identity(segment: Segment) -> Option<u64> {
    match segment {
        Segment::Field(field) => Some(field.get()),
        Segment::Case(case) => Some(case.get()),
        Segment::Referent | Segment::FixedIndex(_) => None,
    }
}

fn path_identities(path: &[Segment], mentioned: &mut Vec<u64>) {
    mentioned.extend(path.iter().copied().filter_map(segment_identity));
}

fn projection_identities(path: &[ScalarReadProjection], mentioned: &mut Vec<u64>) {
    mentioned.extend(
        path.iter()
            .filter_map(ScalarReadProjection::static_segment)
            .filter_map(segment_identity),
    );
}

/// Scalar traversal also visits index expressions, conversion operands and
/// mathematical terms. The remaining structural references belong to
/// proposition subjects, binders and declaration identities.
fn collect_identities(clause: &Proposition, mentioned: &mut Vec<u64>) {
    clause.visit_scalar_terms(|term| match term {
        ScalarTerm::StructuralRead { path, .. } => projection_identities(path, mentioned),
        ScalarTerm::BooleanField { path, .. }
        | ScalarTerm::IntegerField { path, .. }
        | ScalarTerm::IeeeFloatField { path, .. }
        | ScalarTerm::ViewExtent { path, .. }
        | ScalarTerm::ByteSequencePredicate { path, .. } => path_identities(path, mentioned),
        ScalarTerm::DeclarationApplication { .. }
        | ScalarTerm::Application { .. }
        | ScalarTerm::IeeeFloatLiteral(_)
        | ScalarTerm::Value { .. }
        | ScalarTerm::Boolean(_)
        | semantic_vocabulary::scalar_integer_literal!()
        | semantic_vocabulary::scalar_term_unary_operand!()
        | semantic_vocabulary::scalar_term_binary_operands!() => (),
    });
    use Proposition::*;
    let mut pending = vec![clause];
    while let Some(item) = pending.pop() {
        match item {
            Universal { carrier, body, .. } => {
                mentioned.push(carrier.get());
                pending.push(body);
            }
            StructuralCaseMembership { subject, case } => {
                mentioned.push(case.get());
                path_identities(subject.path(), mentioned);
            }
            IeeeFloatComparison { left, right, .. } => {
                path_identities(left.path(), mentioned);
                path_identities(right.path(), mentioned);
            }
            DeclarationIdentity(identity) => {
                for value in &identity.values {
                    if let ClauseCarrier::Structural(carrier) = value.carrier {
                        mentioned.push(carrier.get());
                    }
                    match &value.operand {
                        ClauseOperand::Input(subject) => path_identities(subject.path(), mentioned),
                        ClauseOperand::ProjectedInput(subject) => {
                            projection_identities(&subject.path, mentioned)
                        }
                        ClauseOperand::Construction {
                            case: Some(case), ..
                        }
                        | ClauseOperand::CaseTest { case, .. } => mentioned.push(case.get()),
                        ClauseOperand::ByteContents(contents) => {
                            if let semantic_vocabulary::ByteContentsClauseValue::Observation {
                                path,
                                ..
                            } = contents
                            {
                                projection_identities(path, mentioned);
                            }
                        }
                        ClauseOperand::Scalar(_)
                        | ClauseOperand::Formal(_)
                        | ClauseOperand::Application { .. }
                        | ClauseOperand::MathematicalApplication { .. }
                        | ClauseOperand::FloatMeaning(_)
                        | ClauseOperand::Construction { case: None, .. } => continue,
                    }
                }
            }
            IsMere(inner) | Squash(inner) | Boxed(inner) => pending.push(inner),
            Conjunction(items) | Disjunction(items) => pending.extend(items),
            Implication {
                premise,
                conclusion,
            } => {
                pending.push(premise);
                pending.push(conclusion);
            }
            Truth
            | Falsehood
            | Atom(_)
            | CpuSupports(_)
            | Equal(..)
            | LessThan(..)
            | LessOrEqual(..)
            | IntegerMathEqual(..)
            | IntegerMathLessThan(..)
            | IntegerMathLessOrEqual(..)
            | ScalarIeeeFloatComparison { .. }
            | ContentConservation(_)
            | FloatIntegerConversion(_)
            | IeeeFloatIntegerExact { .. }
            | IntegerIeeeFloatExact { .. }
            | PortWritten { .. }
            | ModelSpecificWritten { .. } => continue,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ContentPlaceVersion, IntegerSign, IntegerType, PlaceId,
        ScalarTerm, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        StructuralMultiplicity, StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn sum(
        identities: &mut TerminalIdentityTableBuilder,
        raw: u64,
        case: u64,
        field: u64,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: StructuralTypeId::new(raw).unwrap(),
            identity: identities.intern(&format!("type_{raw}")),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Sum {
                cases: vec![StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(case).unwrap(),
                    identity: identities.intern(&format!("case_{case}")),
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: StructuralFieldId::new(field).unwrap(),
                        identity: identities.intern(&format!("field_{field}")),
                        relevance: language_core::BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(ScalarType::BooleanBits(
                            semantic_vocabulary::BooleanWidth::BYTE,
                        )),
                        storage: None,
                    }],
                }],
            },
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn fields_agree(case: u64, field: u64) -> Proposition {
        let field = CanonicalStructuralPathSegment::Field(StructuralFieldId::new(field).unwrap());
        Proposition::Equal(
            ScalarTerm::BooleanField {
                version: ContentPlaceVersion::Current,
                root: PlaceId::new(1).unwrap(),
                path: vec![
                    CanonicalStructuralPathSegment::Case(StructuralCaseId::new(case).unwrap()),
                    field,
                ],
                width: semantic_vocabulary::BooleanWidth::BYTE,
            },
            ScalarTerm::IntegerField {
                version: ContentPlaceVersion::Entry,
                root: PlaceId::new(2).unwrap(),
                path: vec![field],
                scalar_type: IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
            },
        )
    }

    #[test]
    fn a_selection_hashes_a_clause_like_the_whole_catalogue() {
        let mut identities = TerminalIdentityTableBuilder::default();
        // Rows 30 and 31 both declare field 7, so neither can spell it.
        let types = vec![
            sum(&mut identities, 10, 100, 1000),
            sum(&mut identities, 20, 200, 2000),
            sum(&mut identities, 30, 300, 7),
            sum(&mut identities, 31, 310, 7),
        ];
        let text = |identity| identities.text(identity);
        let index = CommitmentTypes::new(&types).unwrap();
        for (clause, rows) in [
            (fields_agree(100, 1000), 1),
            (fields_agree(200, 1000), 2),
            (fields_agree(300, 7), 2),
            (fields_agree(999, 9999), 0),
            (
                Proposition::Universal {
                    carrier: StructuralTypeId::new(10).unwrap(),
                    binder: PlaceId::new(1).unwrap(),
                    body: Box::new(Proposition::Conjunction(vec![fields_agree(200, 7)])),
                },
                4,
            ),
        ] {
            assert_eq!(index.declaring(std::iter::once(&clause)).len(), rows);
            let mut selected = std::collections::hash_map::DefaultHasher::new();
            index.hash_clauses(&text, std::iter::once(&clause), &mut selected);
            let mut whole = std::collections::hash_map::DefaultHasher::new();
            terminal_psi::types::hash_proposition_for_commitment(
                &types, &text, &clause, &mut whole,
            );
            assert_eq!(selected.finish(), whole.finish());
        }
    }
}
