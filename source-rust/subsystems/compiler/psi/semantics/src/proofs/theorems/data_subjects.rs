// Flattens plain record inputs (with their nested data invariants) into scalar subjects and maps sum inputs to inductive `DataSubjectShape`s for theorem contracts.

use crate::descriptor_lifetimes::StructuralTypeIndex;
use crate::substitution::clauses::{ClauseBindings, substitute_clause};
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, ContentPlaceVersion, PlaceId, Proposition, ScalarTerm,
    ScalarType, StructuralCaseId, StructuralTypeId, ValueId,
};
use terminal_psi::{
    BoundaryParameterKind, MachineContract, StructuralFieldType, StructuralTypeShape,
    TerminalModule, TheoremContract, TheoremDataSubject, ValueDeclaration,
};

/// One source input of a logical contract, in its header position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SourceSubject {
    /// A scalar formal, named in clauses by `id`.
    Scalar {
        id: ValueId,
        scalar_type: ScalarType,
    },
    /// A plain record formal, named in clauses by its fields of `place`.
    /// Each leaf is one field's path and its scalar carrier.
    Record {
        place: PlaceId,
        leaves: Vec<(Vec<CanonicalStructuralPathSegment>, ScalarType)>,
        /// The data invariants of the record and of each record nested in
        /// it: a clause over `self` (place 1) and the path of the record it
        /// constrains. Every value of the type holds them, so each is a
        /// premise of the contract over these subjects.
        invariants: Vec<(Vec<CanonicalStructuralPathSegment>, Proposition)>,
    },
    /// A sum formal, named in clauses by `place`: its case tests, payload
    /// reads and whole-value Identities.
    Sum {
        place: PlaceId,
        structural_type: StructuralTypeId,
    },
}

/// A plain record's scalar leaves and data invariants (`SourceSubject::Record`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordSubject {
    pub leaves: Vec<(Vec<CanonicalStructuralPathSegment>, ScalarType)>,
    pub invariants: Vec<(Vec<CanonicalStructuralPathSegment>, Proposition)>,
}

/// The place a data invariant names the value it constrains by.
pub fn invariant_self() -> PlaceId {
    PlaceId::new(1).expect("place one is a valid place")
}

/// The fixed subjects of `sources`, numbered from one, and each clause
/// restated over them. Each record's data invariants come first among the
/// premises, in header order.
/// The contract over the sources' subjects: each scalar formal and each
/// record leaf as a scalar subject, in header order, and each sum formal as
/// a sum subject, numbered from 1 in header order. Each record's data
/// invariants come first among the premises. The contract has no proof
/// parameters of its own.
pub fn flatten(
    sources: &[SourceSubject],
    requires: &[Proposition],
    ensures: &[Proposition],
) -> Result<TheoremContract, &'static str> {
    let mut parameters = Vec::new();
    let mut data_subjects = Vec::new();
    let mut scalar_bases = Vec::with_capacity(sources.len());
    let mut sum_places = Vec::new();
    fn push_scalar(
        parameters: &mut Vec<ValueDeclaration>,
        scalar_type: ScalarType,
    ) -> Result<(), &'static str> {
        let id =
            ValueId::new(parameters.len() as u64 + 1).ok_or("logical subject identity overflow")?;
        parameters.push(ValueDeclaration {
            id,
            scalar_type,
            qualifications: Default::default(),
            secrecy: Default::default(),
        });
        Ok(())
    }
    for source in sources {
        scalar_bases.push(parameters.len() as u64 + 1);
        match source {
            SourceSubject::Scalar { scalar_type, .. } => {
                push_scalar(&mut parameters, *scalar_type)?
            }
            SourceSubject::Record { leaves, .. } => {
                parameters.reserve(leaves.len());
                for (_, scalar) in leaves {
                    push_scalar(&mut parameters, *scalar)?;
                }
            }
            SourceSubject::Sum {
                place,
                structural_type,
            } => {
                let renamed = PlaceId::new(data_subjects.len() as u64 + 1)
                    .ok_or("logical subject identity overflow")?;
                data_subjects.push(TheoremDataSubject {
                    place: renamed,
                    structural_type: *structural_type,
                });
                sum_places.push((*place, renamed));
            }
        }
    }
    let mut bindings = Renamed {
        sources,
        scalar_bases,
        sum_places,
    };
    let mut premises = Vec::new();
    for source in sources {
        let SourceSubject::Record {
            place, invariants, ..
        } = source
        else {
            continue;
        };
        for (prefix, clause) in invariants {
            premises.push(substitute_clause(
                clause,
                &mut Invariant {
                    renamed: &bindings,
                    place: *place,
                    prefix,
                },
            )?);
        }
    }
    let mut restate = |clauses: &[Proposition]| {
        clauses
            .iter()
            .map(|clause| substitute_clause(clause, &mut bindings))
            .collect::<Result<Vec<_>, &'static str>>()
    };
    premises.extend(restate(requires)?);
    let ensures = restate(ensures)?;
    Ok(TheoremContract {
        parameters,
        data_subjects,
        requires: premises,
        ensures,
        proof_parameters: Vec::new(),
    })
}

/// The scalar fields of a plain record, in declared order, with the fields
/// of a nested plain record in its place, and the data invariants of the
/// record and of each nested record. A quotient or restricted scalar, a
/// field that is neither a plain relevant scalar nor a plain record, or any
/// other shape is refused by name.
pub fn record_subject(
    module: &TerminalModule,
    record: StructuralTypeId,
) -> Result<RecordSubject, &'static str> {
    let type_index = StructuralTypeIndex::new(&module.types.structural_types);
    record_subject_indexed(&type_index, record)
}

fn record_subject_indexed(
    type_index: &StructuralTypeIndex<'_>,
    record: StructuralTypeId,
) -> Result<RecordSubject, &'static str> {
    let mut subject = RecordSubject {
        leaves: Vec::new(),
        invariants: Vec::new(),
    };
    let mut prefix = Vec::new();
    let mut visiting = Vec::new();
    record_subject_into(type_index, record, &mut visiting, &mut prefix, &mut subject)?;
    Ok(subject)
}

fn record_subject_into(
    type_index: &StructuralTypeIndex<'_>,
    record: StructuralTypeId,
    visiting: &mut Vec<StructuralTypeId>,
    prefix: &mut Vec<CanonicalStructuralPathSegment>,
    subject: &mut RecordSubject,
) -> Result<(), &'static str> {
    if visiting.contains(&record) {
        return Err("logical data subject has a cyclic record declaration");
    }
    let declaration = type_index
        .find(record)
        .ok_or("logical data subject has no structural declaration")?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err("logical data subject is not a plain record");
    };
    if declaration.quotient_carrier.is_some() || declaration.scalar_restriction.is_some() {
        return Err("logical data subject is a quotient or a restricted scalar");
    }
    visiting.push(record);
    for clause in &declaration.requires {
        subject.invariants.push((prefix.clone(), clause.clone()));
    }
    for field in fields {
        if field.relevance.is_erased() {
            visiting.pop();
            return Err("logical data subject has a field that is not a plain scalar");
        }
        prefix.push(CanonicalStructuralPathSegment::Field(field.id));
        match field.field_type {
            StructuralFieldType::Scalar(scalar) => subject.leaves.push((prefix.clone(), scalar)),
            // A field that is itself a plain record contributes its own
            // scalar fields and invariants in place, under this field's path.
            StructuralFieldType::Structural(child) => {
                if let Err(error) =
                    record_subject_into(type_index, child, visiting, prefix, subject)
                {
                    prefix.pop();
                    visiting.pop();
                    return Err(error);
                }
            }
            _ => {
                prefix.pop();
                visiting.pop();
                return Err("logical data subject has a field that is not a plain scalar");
            }
        }
        prefix.pop();
    }
    visiting.pop();
    Ok(())
}

/// The declaration of a sum that a logical contract takes as one value
/// (mathematical_bindings.md, "A sum input in a logical contract denotes a
/// single mathematical value of that sum's checked inductive declaration"):
/// each case with its fields, each a relevant scalar payload or the sum
/// itself. A sum with an invariant, a quotient, a mixed record and sum, or any
/// other field is refused by name.
pub fn sum_shape(
    module: &TerminalModule,
    sum: StructuralTypeId,
) -> Result<proof_admission::DataSubjectShape, &'static str> {
    let declaration = module
        .structural_type(sum)
        .ok_or("logical sum subject has no structural declaration")?;
    let StructuralTypeShape::Sum { cases } = &declaration.shape else {
        return Err("logical sum subject is not a sum");
    };
    if declaration.quotient_carrier.is_some()
        || declaration.scalar_restriction.is_some()
        || !declaration.requires.is_empty()
    {
        return Err("logical sum subject has an invariant, a quotient or a restriction");
    }
    let mut shape = proof_admission::DataSubjectShape {
        structural_type: sum,
        cases: Vec::with_capacity(cases.len()),
    };
    for case in cases {
        let mut fields = Vec::with_capacity(case.fields.len());
        for field in &case.fields {
            if field.relevance.is_erased() {
                return Err("logical sum subject has an erased payload");
            }
            let kind = match field.field_type {
                StructuralFieldType::Scalar(scalar) => {
                    proof_admission::DataFieldShape::Scalar(scalar)
                }
                StructuralFieldType::Structural(child) if child == sum => {
                    proof_admission::DataFieldShape::Recursive
                }
                _ => {
                    return Err("logical sum subject has a payload that is not a scalar or itself");
                }
            };
            fields.push((field.id, kind));
        }
        shape.cases.push((case.id, fields));
    }
    Ok(shape)
}

/// The source inputs of a machine's contract, in header order.
pub(crate) fn machine_subjects(
    module: &TerminalModule,
    contract: &MachineContract,
) -> Result<Vec<SourceSubject>, &'static str> {
    contract.validate_parameter_order()?;
    let type_index = (!contract.structural_parameters.is_empty())
        .then(|| StructuralTypeIndex::new(&module.types.structural_types));
    let mut scalars = contract.parameters.iter();
    let mut records = contract.structural_parameters.iter();
    contract
        .parameter_order
        .iter()
        .map(|kind| match kind {
            BoundaryParameterKind::Scalar => {
                let formal = scalars
                    .next()
                    .ok_or("machine runtime parameter order does not cover its signature")?;
                if formal.qualifications != semantic_vocabulary::ScalarQualificationSetId::ZERO {
                    return Err("logical subject carries a qualification");
                }
                Ok(SourceSubject::Scalar {
                    id: formal.id,
                    scalar_type: formal.scalar_type,
                })
            }
            BoundaryParameterKind::Structural => {
                let formal = records
                    .next()
                    .ok_or("machine runtime parameter order does not cover its signature")?;
                if formal.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
                    return Err("logical data subject is write-only");
                }
                if !formal.qualifications.is_empty()
                    || !formal.projected_qualifications.is_empty()
                    || !formal.additional_input_qualifications.is_empty()
                {
                    return Err("logical data subject carries a qualification");
                }
                let type_index = type_index
                    .as_ref()
                    .ok_or("machine runtime parameter order does not cover its signature")?;
                if type_index
                    .find(formal.structural_type)
                    .is_some_and(|declaration| {
                        matches!(declaration.shape, StructuralTypeShape::Sum { .. })
                    })
                {
                    // Its declaration is checked as the contract's type is
                    // formed (`sum_shape`).
                    return Ok(SourceSubject::Sum {
                        place: formal.place,
                        structural_type: formal.structural_type,
                    });
                }
                let RecordSubject { leaves, invariants } =
                    record_subject_indexed(type_index, formal.structural_type)?;
                Ok(SourceSubject::Record {
                    place: formal.place,
                    leaves,
                    invariants,
                })
            }
        })
        .collect()
}

struct Renamed<'a> {
    sources: &'a [SourceSubject],
    scalar_bases: Vec<u64>, // Parallel to `sources`; 1-based starting `ValueId` for each source's flattened scalar(s).
    sum_places: Vec<(PlaceId, PlaceId)>, // Maps each original sum formal `PlaceId` to its 1-based `TheoremDataSubject` place.
}

impl Renamed<'_> {
    fn subject(&self, found: impl Fn(&SourceSubject) -> Option<usize>) -> Option<ValueId> {
        for (source, &base) in self.sources.iter().zip(&self.scalar_bases) {
            if let Some(offset) = found(source) {
                return ValueId::new(base + offset as u64);
            }
        }
        None
    }

    /// The sum subject a sum formal's place becomes: its position among the
    /// sum formals, from 1.
    fn sum(&self, root: PlaceId) -> Option<PlaceId> {
        self.sum_places
            .iter()
            .find_map(|&(formal, renamed)| (formal == root).then_some(renamed))
    }
}

/// A data invariant of the record at `prefix` beneath the subject `place`:
/// its `self` fields are that record's fields among the subject's leaves.
struct Invariant<'a> {
    renamed: &'a Renamed<'a>,
    place: PlaceId,
    prefix: &'a [CanonicalStructuralPathSegment],
}

impl ClauseBindings for Invariant<'_> {
    type Error = &'static str;

    fn value(&mut self, _: ValueId, _: ScalarType) -> Result<ScalarTerm, Self::Error> {
        Err("logical data subject's invariant names a value that is no field")
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != ContentPlaceVersion::Current || root != invariant_self() {
            return Err("logical data subject's invariant observes another place");
        }
        let renamed = self
            .renamed
            .subject(|source| match source {
                SourceSubject::Record { place, leaves, .. } if *place == self.place => {
                    leaves.iter().position(|(own, carrier)| {
                        own.len() == self.prefix.len() + path.len()
                            && *carrier == scalar
                            && own.starts_with(self.prefix)
                            && own.ends_with(path)
                    })
                }
                _ => None,
            })
            .ok_or("logical data subject's invariant names a field that is no scalar subject")?;
        Ok(ScalarTerm::Value {
            id: renamed,
            scalar_type: scalar,
        })
    }

    fn case(
        &mut self,
        _: ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("logical data subject's invariant tests a case")
    }
}

impl ClauseBindings for Renamed<'_> {
    type Error = &'static str;

    fn value(&mut self, id: ValueId, scalar: ScalarType) -> Result<ScalarTerm, Self::Error> {
        let renamed = self
            .subject(|source| {
                matches!(source, SourceSubject::Scalar { id: own, scalar_type }
                    if *own == id && *scalar_type == scalar)
                .then_some(0)
            })
            .ok_or("logical clause names another subject or carrier")?;
        Ok(ScalarTerm::Value {
            id: renamed,
            scalar_type: scalar,
        })
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != ContentPlaceVersion::Current {
            return Err("logical clause observes a data subject at another version");
        }
        // A sum's payload is read from the sum subject, under the case its
        // path names; the type's denotation checks the case and field.
        if let Some(sum) = self.sum(root) {
            return Ok(ScalarTerm::StructuralRead {
                version,
                root: sum,
                path: path
                    .iter()
                    .copied()
                    .map(semantic_vocabulary::ScalarReadProjection::Static)
                    .collect(),
                scalar_type: scalar,
            });
        }
        let renamed = self
            .subject(|source| match source {
                SourceSubject::Record { place, leaves, .. } if *place == root => leaves
                    .iter()
                    .position(|(own, carrier)| own.as_slice() == path && *carrier == scalar),
                _ => None,
            })
            .ok_or("logical clause names a field that is no scalar subject")?;
        Ok(ScalarTerm::Value {
            id: renamed,
            scalar_type: scalar,
        })
    }

    fn case(
        &mut self,
        _: ContentPlaceVersion,
        _: PlaceId,
        _: &[CanonicalStructuralPathSegment],
        _: StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("logical clause tests a case of a data subject that is not a sum")
    }

    fn case_predicate(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        if version != ContentPlaceVersion::Current {
            return Err("logical clause observes a data subject at another version");
        }
        let sum = self
            .sum(root)
            .ok_or("logical clause tests a case of a data subject that is not a sum")?;
        Ok(Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::with_version(
                version,
                sum,
                path.to_vec(),
            ),
            case,
        })
    }

    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        self.sum(root)
            .ok_or("logical clause names a whole data subject that is not a sum")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, StructuralFieldId};

    fn byte() -> IntegerType {
        IntegerType::new(IntegerSign::Unsigned, 8).unwrap()
    }

    fn field(place: u64, id: u64) -> ScalarTerm {
        ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(place).unwrap(),
            path: vec![CanonicalStructuralPathSegment::Field(
                StructuralFieldId::new(id).unwrap(),
            )],
            scalar_type: byte(),
        }
    }

    fn one() -> ScalarTerm {
        ScalarTerm::Integer {
            scalar_type: byte(),
            value: IntegerValue::Unsigned(1),
        }
    }

    /// `(n: u8, p: Pair)`: `n` is subject 1 and `p.x`, `p.y` are 2 and 3.
    fn sources() -> Vec<SourceSubject> {
        let leaf = |id| {
            (
                vec![CanonicalStructuralPathSegment::Field(
                    StructuralFieldId::new(id).unwrap(),
                )],
                ScalarType::Integer(byte()),
            )
        };
        vec![
            SourceSubject::Scalar {
                id: ValueId::new(1).unwrap(),
                scalar_type: ScalarType::Integer(byte()),
            },
            SourceSubject::Record {
                place: PlaceId::new(1).unwrap(),
                leaves: vec![leaf(1), leaf(2)],
                invariants: Vec::new(),
            },
        ]
    }

    #[test]
    fn a_record_field_names_its_own_subject() {
        let clause = Proposition::Equal(field(1, 2), one());
        let flat = flatten(&sources(), &[clause], &[]).unwrap();
        assert_eq!(flat.parameters.len(), 3);
        assert!(flat.data_subjects.is_empty());
        assert_eq!(
            flat.requires,
            [Proposition::Equal(
                ScalarTerm::Value {
                    id: ValueId::new(3).unwrap(),
                    scalar_type: ScalarType::Integer(byte()),
                },
                one(),
            )]
        );
    }

    #[test]
    fn a_field_of_another_place_names_no_subject() {
        let clause = Proposition::Equal(field(2, 1), one());
        assert_eq!(
            flatten(&sources(), &[clause], &[]).err(),
            Some("logical clause names a field that is no scalar subject")
        );
    }

    /// `(n: u8, p: Pair, c: Choice)`: `c` is formal place 2 and sum subject 1.
    fn with_sum() -> Vec<SourceSubject> {
        let mut sources = sources();
        sources.push(SourceSubject::Sum {
            place: PlaceId::new(2).unwrap(),
            structural_type: StructuralTypeId::new(9).unwrap(),
        });
        sources
    }

    fn payload(place: u64) -> ScalarTerm {
        ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root: PlaceId::new(place).unwrap(),
            path: vec![
                CanonicalStructuralPathSegment::Case(StructuralCaseId::new(1).unwrap()),
                CanonicalStructuralPathSegment::Field(StructuralFieldId::new(3).unwrap()),
            ],
            scalar_type: byte(),
        }
    }

    fn is_one(place: u64) -> Proposition {
        Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::new(
                PlaceId::new(place).unwrap(),
                Vec::new(),
            ),
            case: StructuralCaseId::new(1).unwrap(),
        }
    }

    #[test]
    fn a_sum_formal_is_one_subject_named_by_its_own_place() {
        let flat = flatten(
            &with_sum(),
            &[is_one(2)],
            &[Proposition::Equal(payload(2), one())],
        )
        .unwrap();
        assert_eq!(flat.parameters.len(), 3);
        assert_eq!(
            flat.data_subjects,
            [TheoremDataSubject {
                place: PlaceId::new(1).unwrap(),
                structural_type: StructuralTypeId::new(9).unwrap(),
            }]
        );
        assert_eq!(flat.requires, [is_one(1)]);
        let mut payload_term = payload(1);
        let ScalarTerm::IntegerField { path, .. } = &mut payload_term else {
            unreachable!()
        };
        let path = std::mem::take(path);
        assert_eq!(
            flat.ensures,
            [Proposition::Equal(
                ScalarTerm::StructuralRead {
                    version: semantic_vocabulary::ContentPlaceVersion::Current,
                    root: PlaceId::new(1).unwrap(),
                    path: path
                        .into_iter()
                        .map(semantic_vocabulary::ScalarReadProjection::Static)
                        .collect(),
                    scalar_type: ScalarType::Integer(byte()),
                },
                one(),
            )]
        );
    }

    #[test]
    fn a_case_test_of_a_record_names_no_sum_subject() {
        assert_eq!(
            flatten(&with_sum(), &[is_one(1)], &[]).err(),
            Some("logical clause tests a case of a data subject that is not a sum")
        );
    }

    fn test_record_declaration(
        record_id: StructuralTypeId,
        field_type: StructuralFieldType,
    ) -> terminal_psi::StructuralTypeDeclaration {
        use terminal_psi::{
            BindingRelevance, StructuralFieldDeclaration, StructuralMultiplicity,
            StructuralTypeDeclaration, TerminalIdentityIndex,
        };
        StructuralTypeDeclaration {
            id: record_id,
            identity: TerminalIdentityIndex(1),
            declaration_identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Record {
                fields: vec![StructuralFieldDeclaration {
                    id: StructuralFieldId::new(1).unwrap(),
                    identity: TerminalIdentityIndex(2),
                    declaration_identity: TerminalIdentityIndex(2),
                    inline_carrier: None,
                    field_type,
                    relevance: BindingRelevance::Relevant,
                    storage: None,
                }],
                storage: terminal_psi::StructuralRecordStorage::Packed,
            },
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    #[test]
    fn record_subject_rejects_cyclic_record_declarations() {
        let record_id = StructuralTypeId::new(1).unwrap();
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(test_record_declaration(
            record_id,
            StructuralFieldType::Structural(record_id),
        ));
        assert_eq!(
            record_subject(&module, record_id),
            Err("logical data subject has a cyclic record declaration")
        );
    }

    #[test]
    fn machine_subjects_rejects_write_only_borrow_structural_formal() {
        use semantic_vocabulary::ContractId;
        use terminal_psi::{
            StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
        };

        let record_id = StructuralTypeId::new(1).unwrap();
        let mut module = TerminalModule::declarations();
        module.types.structural_types.push(test_record_declaration(
            record_id,
            StructuralFieldType::Scalar(ScalarType::Integer(byte())),
        ));

        let mut contract = MachineContract::empty(ContractId::new(1).unwrap());
        contract.parameter_order = vec![BoundaryParameterKind::Structural];
        contract
            .structural_parameters
            .push(StructuralParameterDeclaration {
                position: 0,
                place: PlaceId::new(1).unwrap(),
                structural_type: record_id,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            });
        assert_eq!(machine_subjects(&module, &contract).unwrap().len(), 1);

        contract.structural_parameters[0].access = StructuralAccess::WriteOnlyBorrow;
        assert_eq!(
            machine_subjects(&module, &contract),
            Err("logical data subject is write-only")
        );
    }
}
