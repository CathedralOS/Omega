// Support file for `packages`: rebinds a record requirement's `self` field
// reads from one application's field IDs to another's while keeping nested
// storage types unchanged.
use crate::substitution::clauses::{CaseAnswer, ClauseBindings, substitute_clause};
use semantic_vocabulary::{
    ByteSequencePredicate, CanonicalStructuralPathSegment as Segment, ContentPlaceVersion,
    IntegerSign, IntegerType, IntegerValue, PlaceId, Proposition, ScalarApplicationId, ScalarTerm,
    ScalarType, StructuralCaseId, StructuralCaseSubject, StructuralTypeId, ValueId,
};
use terminal_psi::{
    LayoutMeasurement, ScalarApplication, StructuralFieldDeclaration, StructuralFieldType,
    StructuralRecordStorage, StructuralTypeShape, TerminalModule,
};

pub(super) fn same(
    module: &TerminalModule,
    public_witnesses: &[StructuralTypeId],
    actual_witnesses: &[StructuralTypeId],
    public: &[Proposition],
    actual: &[Proposition],
    fields: &[StructuralFieldDeclaration],
    supplied: &[StructuralFieldDeclaration],
) -> bool {
    if public.len() != actual.len() {
        return false;
    }
    if public.is_empty() {
        return true;
    }
    if fields.len() == supplied.len()
        && fields
            .iter()
            .zip(supplied)
            .all(|(field, supplied_field)| field.id == supplied_field.id)
        && public == actual
    {
        return true;
    }
    let mut bindings = MemberFields {
        module,
        public_witnesses,
        actual_witnesses,
        fields,
        supplied,
    };
    if public.len() == 1 {
        return substitute_clause(&public[0], &mut bindings)
            .is_ok_and(|mapped| mapped == actual[0]);
    }
    let mut remaining: Vec<_> = actual.iter().collect();
    for clause in public {
        let Ok(mapped) = substitute_clause(clause, &mut bindings) else {
            return false;
        };
        let Some(index) = remaining
            .iter()
            .position(|clause_entry| **clause_entry == mapped)
        else {
            return false;
        };
        remaining.swap_remove(index);
    }
    remaining.is_empty()
}

pub(super) fn remap_place_proposition(
    module: &TerminalModule,
    public_witnesses: &[StructuralTypeId],
    actual_witnesses: &[StructuralTypeId],
    places: &[(PlaceId, StructuralTypeId, StructuralTypeId)],
    clause: &Proposition,
) -> Option<Proposition> {
    let mut bindings = PlaceFields {
        module,
        public_witnesses,
        actual_witnesses,
        places,
    };
    substitute_clause(clause, &mut bindings).ok()
}

enum FieldCursor<'a> {
    Fields(
        &'a [StructuralFieldDeclaration],
        &'a [StructuralFieldDeclaration],
    ),
    Types(StructuralTypeId, StructuralTypeId),
}

fn remap_segments<'a>(
    module: &'a TerminalModule,
    mut cursor: FieldCursor<'a>,
    path: &[Segment],
) -> Result<(Vec<Segment>, Option<(StructuralTypeId, StructuralTypeId)>), &'static str> {
    let mut mapped = path.to_vec();
    let mapped_len = mapped.len();
    for (segment_index, segment) in mapped.iter_mut().enumerate() {
        match segment {
            Segment::Field(id) => {
                let (pub_fields, act_fields) = match cursor {
                    FieldCursor::Fields(pf, af) => (pf, af),
                    FieldCursor::Types(pt, at) => {
                        if pt == at {
                            return Ok((mapped, Some((pt, at))));
                        }
                        let (Some(pub_decl), Some(act_decl)) =
                            (module.structural_type(pt), module.structural_type(at))
                        else {
                            return Err("record requirement refers to an unknown nested type");
                        };
                        match (&pub_decl.shape, &act_decl.shape) {
                            (
                                StructuralTypeShape::Record { fields: pf, .. },
                                StructuralTypeShape::Record { fields: af, .. },
                            )
                            | (
                                StructuralTypeShape::Mixed { fields: pf, .. },
                                StructuralTypeShape::Mixed { fields: af, .. },
                            )
                            | (
                                StructuralTypeShape::TargetSum { fields: pf, .. },
                                StructuralTypeShape::TargetSum { fields: af, .. },
                            ) => (pf.as_slice(), af.as_slice()),
                            _ => {
                                return Err(
                                    "record requirement field path stepped into incompatible type",
                                );
                            }
                        }
                    }
                };
                let index = pub_fields
                    .iter()
                    .position(|field| field.id == *id)
                    .ok_or("record requirement refers to an absent field")?;
                let supplied_field = act_fields
                    .get(index)
                    .ok_or("record requirement lost its field")?;
                *id = supplied_field.id;
                match (&pub_fields[index].field_type, &supplied_field.field_type) {
                    (StructuralFieldType::Structural(pt), StructuralFieldType::Structural(at)) => {
                        cursor = FieldCursor::Types(*pt, *at);
                    }
                    (StructuralFieldType::Structural(_), _)
                    | (_, StructuralFieldType::Structural(_)) => {
                        return Err(
                            "record requirement field path stepped into incompatible field type",
                        );
                    }
                    (
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. },
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. },
                    ) => {
                        if segment_index + 1 < mapped_len {
                            return Err("record requirement field path stepped past leaf field");
                        }
                        return Ok((mapped, None));
                    }
                }
            }
            Segment::Case(case_id) => {
                let FieldCursor::Types(pt, at) = cursor else {
                    return Err("record requirement case path stepped into non-sum");
                };
                if pt == at {
                    return Ok((mapped, Some((pt, at))));
                }
                let (Some(pub_decl), Some(act_decl)) =
                    (module.structural_type(pt), module.structural_type(at))
                else {
                    return Err("record requirement refers to an unknown nested sum");
                };
                let (pub_cases, act_cases) = match (&pub_decl.shape, &act_decl.shape) {
                    (
                        StructuralTypeShape::Sum { cases: pc },
                        StructuralTypeShape::Sum { cases: ac },
                    )
                    | (
                        StructuralTypeShape::Mixed { cases: pc, .. },
                        StructuralTypeShape::Mixed { cases: ac, .. },
                    )
                    | (
                        StructuralTypeShape::TargetSum { cases: pc, .. },
                        StructuralTypeShape::TargetSum { cases: ac, .. },
                    ) => (pc.as_slice(), ac.as_slice()),
                    _ => {
                        return Err("record requirement case path stepped into incompatible sum");
                    }
                };
                let index = pub_cases
                    .iter()
                    .position(|case| case.id == *case_id)
                    .ok_or("record requirement refers to an absent case")?;
                let supplied_case = act_cases
                    .get(index)
                    .ok_or("record requirement lost its case")?;
                *case_id = supplied_case.id;
                cursor = FieldCursor::Fields(&pub_cases[index].fields, &supplied_case.fields);
            }
            Segment::FixedIndex(_) => {
                let FieldCursor::Types(pt, at) = cursor else {
                    return Err("record requirement index path stepped into non-array");
                };
                if pt == at {
                    return Ok((mapped, Some((pt, at))));
                }
                let (Some(pub_decl), Some(act_decl)) =
                    (module.structural_type(pt), module.structural_type(at))
                else {
                    return Err("record requirement refers to an unknown array type");
                };
                match (&pub_decl.shape, &act_decl.shape) {
                    (
                        StructuralTypeShape::FixedArray { element: pe, .. },
                        StructuralTypeShape::FixedArray { element: ae, .. },
                    ) => cursor = FieldCursor::Types(*pe, *ae),
                    _ => {
                        return Err(
                            "record requirement index path stepped into incompatible array",
                        );
                    }
                }
            }
            Segment::Referent => {
                let FieldCursor::Types(pt, at) = cursor else {
                    return Err("record requirement referent path stepped into non-reference");
                };
                if pt == at {
                    return Ok((mapped, Some((pt, at))));
                }
                let (Some(pub_decl), Some(act_decl)) =
                    (module.structural_type(pt), module.structural_type(at))
                else {
                    return Err("record requirement refers to an unknown reference type");
                };
                match (&pub_decl.shape, &act_decl.shape) {
                    (
                        StructuralTypeShape::Reference { referent: pr, .. },
                        StructuralTypeShape::Reference { referent: ar, .. },
                    ) => cursor = FieldCursor::Types(*pr, *ar),
                    _ => {
                        return Err(
                            "record requirement referent path stepped into incompatible reference",
                        );
                    }
                }
            }
        }
    }
    let trailing = match cursor {
        FieldCursor::Types(pt, at) => Some((pt, at)),
        FieldCursor::Fields(..) => None,
    };
    Ok((mapped, trailing))
}

fn remap_case_id(
    module: &TerminalModule,
    trailing: Option<(StructuralTypeId, StructuralTypeId)>,
    case: StructuralCaseId,
) -> Result<StructuralCaseId, &'static str> {
    let Some((pt, at)) = trailing else {
        return Ok(case);
    };
    if pt == at {
        return Ok(case);
    }
    let (Some(pub_decl), Some(act_decl)) = (module.structural_type(pt), module.structural_type(at))
    else {
        return Err("record requirement case predicate refers to an unknown sum");
    };
    let (pub_cases, act_cases) = match (&pub_decl.shape, &act_decl.shape) {
        (StructuralTypeShape::Sum { cases: pc }, StructuralTypeShape::Sum { cases: ac })
        | (
            StructuralTypeShape::Mixed { cases: pc, .. },
            StructuralTypeShape::Mixed { cases: ac, .. },
        )
        | (
            StructuralTypeShape::TargetSum { cases: pc, .. },
            StructuralTypeShape::TargetSum { cases: ac, .. },
        ) => (pc.as_slice(), ac.as_slice()),
        _ => return Err("record requirement case predicate stepped into incompatible sum"),
    };
    let index = pub_cases
        .iter()
        .position(|entry| entry.id == case)
        .ok_or("record requirement case predicate refers to an absent case")?;
    Ok(act_cases
        .get(index)
        .ok_or("record requirement case predicate lost its case")?
        .id)
}

fn remap_layout_application(
    module: &TerminalModule,
    public_witnesses: &[StructuralTypeId],
    actual_witnesses: &[StructuralTypeId],
    application: ScalarApplicationId,
    scalar_type: ScalarType,
) -> Result<ScalarTerm, &'static str> {
    let Some(ScalarApplication::LayoutObservation {
        subject,
        measurement,
        semantics_version,
        scalar_type: declared_scalar,
    }) = module
        .scalars
        .scalar_applications
        .declaration(application)
        .copied()
    else {
        return Ok(ScalarTerm::Application {
            application,
            scalar_type,
        });
    };
    let Some(position) = public_witnesses
        .iter()
        .position(|&witness| witness == subject)
    else {
        return Ok(ScalarTerm::Application {
            application,
            scalar_type,
        });
    };
    let Some(&actual_subject) = actual_witnesses.get(position) else {
        return Err("record requirement layout observation lacks a witness substitution");
    };
    let target = ScalarApplication::LayoutObservation {
        subject: actual_subject,
        measurement,
        semantics_version,
        scalar_type: declared_scalar,
    };
    if let Some(mapped_index) = module
        .scalars
        .scalar_applications
        .declarations()
        .iter()
        .position(|entry| *entry == target)
    {
        let mapped_id = ScalarApplicationId::new(mapped_index as u64 + 1)
            .ok_or("record requirement layout observation id overflow")?;
        return Ok(ScalarTerm::Application {
            application: mapped_id,
            scalar_type,
        });
    }
    if let Some(bytes) = closed_layout_query_bytes(module, actual_subject, measurement)
        && let ScalarType::Integer(int_type) = scalar_type
        && int_type == IntegerType::new(IntegerSign::Unsigned, 64).expect("u64")
        && let Ok(term) = ScalarTerm::integer(int_type, IntegerValue::Unsigned(u128::from(bytes)))
    {
        return Ok(term);
    }
    Err("record requirement layout observation has no matching concrete entry")
}

struct PlaceFields<'a> {
    module: &'a TerminalModule,
    public_witnesses: &'a [StructuralTypeId],
    actual_witnesses: &'a [StructuralTypeId],
    places: &'a [(PlaceId, StructuralTypeId, StructuralTypeId)],
}

impl PlaceFields<'_> {
    fn resolve_path(
        &self,
        root: PlaceId,
        path: &[Segment],
    ) -> Result<(Vec<Segment>, Option<(StructuralTypeId, StructuralTypeId)>), &'static str> {
        let Some(&(_, pt, at)) = self.places.iter().find(|&&(place, _, _)| place == root) else {
            return Ok((path.to_vec(), None));
        };
        if path.is_empty() || pt == at {
            return Ok((path.to_vec(), Some((pt, at))));
        }
        remap_segments(self.module, FieldCursor::Types(pt, at), path)
    }
}

impl ClauseBindings for PlaceFields<'_> {
    type Error = &'static str;

    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        Ok(root)
    }

    fn identity_input(
        &mut self,
        subject: &StructuralCaseSubject,
    ) -> Result<StructuralCaseSubject, Self::Error> {
        let (path, _) = self.resolve_path(subject.root(), subject.path())?;
        Ok(StructuralCaseSubject::new(subject.root(), path))
    }

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Self::Error> {
        Ok(ScalarTerm::Value { id, scalar_type })
    }

    fn application(
        &mut self,
        application: ScalarApplicationId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        remap_layout_application(
            self.module,
            self.public_witnesses,
            self.actual_witnesses,
            application,
            scalar_type,
        )
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[Segment],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let (path, _) = self.resolve_path(root, path)?;
        Ok(match value_type {
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version,
                root,
                path,
                width,
            },
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                format,
            },
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                return Err("callable contract has a nonnumeric structural read");
            }
        })
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[Segment],
        scalar_type: IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        let (path, _) = self.resolve_path(root, path)?;
        Ok(ScalarTerm::ViewExtent {
            root,
            path,
            scalar_type,
        })
    }

    fn byte_predicate(
        &mut self,
        predicate: ByteSequencePredicate,
        root: PlaceId,
        path: &[Segment],
    ) -> Result<ScalarTerm, Self::Error> {
        let (path, _) = self.resolve_path(root, path)?;
        Ok(ScalarTerm::ByteSequencePredicate {
            predicate,
            root,
            path,
        })
    }

    fn case(
        &mut self,
        _: ContentPlaceVersion,
        _: PlaceId,
        _: &[Segment],
        _: StructuralCaseId,
    ) -> Result<CaseAnswer, Self::Error> {
        Err("a place correspondence cannot select a case")
    }

    fn case_predicate(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[Segment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        let (mapped_path, trailing) = self.resolve_path(root, path)?;
        let mapped_case = remap_case_id(self.module, trailing, case)?;
        Ok(Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::with_version(version, root, mapped_path),
            case: mapped_case,
        })
    }

    fn validate_float_meaning_source(&mut self, _source: &ScalarTerm) -> Result<(), Self::Error> {
        Ok(())
    }
}

struct MemberFields<'a> {
    module: &'a TerminalModule,
    public_witnesses: &'a [StructuralTypeId],
    actual_witnesses: &'a [StructuralTypeId],
    fields: &'a [StructuralFieldDeclaration],
    supplied: &'a [StructuralFieldDeclaration],
}

impl MemberFields<'_> {
    fn resolve_path(
        &self,
        root: PlaceId,
        path: &[Segment],
    ) -> Result<(Vec<Segment>, Option<(StructuralTypeId, StructuralTypeId)>), &'static str> {
        // Place 1 is the record's `self` receiver in type requirements; walk
        // every field/case segment across differing nested structural types.
        if root.get() != 1 || path.is_empty() {
            return Ok((path.to_vec(), None));
        }
        remap_segments(
            self.module,
            FieldCursor::Fields(self.fields, self.supplied),
            path,
        )
    }

    fn path(&self, root: PlaceId, path: &[Segment]) -> Result<Vec<Segment>, &'static str> {
        self.resolve_path(root, path).map(|(mapped, _)| mapped)
    }
}

impl ClauseBindings for MemberFields<'_> {
    type Error = &'static str;

    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        Ok(root)
    }

    fn identity_input(
        &mut self,
        subject: &StructuralCaseSubject,
    ) -> Result<StructuralCaseSubject, Self::Error> {
        let path = self.path(subject.root(), subject.path())?;
        Ok(StructuralCaseSubject::new(subject.root(), path))
    }

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Self::Error> {
        Ok(ScalarTerm::Value { id, scalar_type })
    }

    fn application(
        &mut self,
        application: ScalarApplicationId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        remap_layout_application(
            self.module,
            self.public_witnesses,
            self.actual_witnesses,
            application,
            scalar_type,
        )
    }

    fn field(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[Segment],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let path = self.path(root, path)?;
        Ok(match value_type {
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version,
                root,
                path,
                width,
            },
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path,
                scalar_type,
            },
            ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path,
                format,
            },
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                return Err("record requirement has a nonnumeric structural read");
            }
        })
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[Segment],
        scalar_type: IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        let path = self.path(root, path)?;
        Ok(ScalarTerm::ViewExtent {
            root,
            path,
            scalar_type,
        })
    }

    fn byte_predicate(
        &mut self,
        predicate: ByteSequencePredicate,
        root: PlaceId,
        path: &[Segment],
    ) -> Result<ScalarTerm, Self::Error> {
        let path = self.path(root, path)?;
        Ok(ScalarTerm::ByteSequencePredicate {
            predicate,
            root,
            path,
        })
    }

    fn case(
        &mut self,
        _: ContentPlaceVersion,
        _: PlaceId,
        _: &[Segment],
        _: StructuralCaseId,
    ) -> Result<CaseAnswer, Self::Error> {
        Err("a field correspondence cannot select a case")
    }

    fn case_predicate(
        &mut self,
        version: ContentPlaceVersion,
        root: PlaceId,
        path: &[Segment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        let (mapped_path, trailing) = self.resolve_path(root, path)?;
        let mapped_case = remap_case_id(self.module, trailing, case)?;
        Ok(Proposition::StructuralCaseMembership {
            subject: StructuralCaseSubject::with_version(version, root, mapped_path),
            case: mapped_case,
        })
    }

    fn validate_float_meaning_source(&mut self, _source: &ScalarTerm) -> Result<(), Self::Error> {
        Ok(())
    }
}

fn closed_layout_query_bytes(
    module: &TerminalModule,
    subject: StructuralTypeId,
    measurement: LayoutMeasurement,
) -> Option<u64> {
    let (size, align) = closed_structural_geometry(module, subject, 0)?;
    Some(match measurement {
        LayoutMeasurement::Size => size,
        LayoutMeasurement::Alignment => align,
    })
}

fn closed_scalar_geometry(scalar: ScalarType) -> Option<(u64, u64)> {
    match scalar {
        ScalarType::BooleanBits(width) => {
            let bytes = u64::from(width.bytes());
            Some((bytes, bytes.next_power_of_two().min(16)))
        }
        ScalarType::UnsizedBoolean | ScalarType::Callable(_) => None,
        ScalarType::IeeeFloat(format) => {
            let bytes = match format {
                semantic_vocabulary::IeeeFloatFormat::Binary32 => 4,
                semantic_vocabulary::IeeeFloatFormat::Binary64 => 8,
            };
            Some((bytes, bytes))
        }
        ScalarType::Integer(int) => {
            if int.carrier() != semantic_vocabulary::IntegerCarrier::Fixed {
                return None;
            }
            let Some(semantic_vocabulary::IntegerWidth::Bits(bits)) = int.width() else {
                return None;
            };
            let bytes = match bits {
                1..=8 => 1,
                9..=16 => 2,
                17..=32 => 4,
                33..=64 => 8,
                65..=128 => 16,
                _ => return None,
            };
            Some((bytes, bytes))
        }
    }
}

fn closed_structural_geometry(
    module: &TerminalModule,
    subject: StructuralTypeId,
    depth: usize,
) -> Option<(u64, u64)> {
    if depth > 32 {
        return None;
    }
    let declaration = module.structural_type(subject)?;
    match &declaration.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => closed_scalar_geometry(*scalar),
        StructuralTypeShape::FixedArray {
            element,
            length: terminal_psi::ArrayExtent::Literal(count),
        } => {
            let (elem_size, elem_align) = closed_structural_geometry(module, *element, depth + 1)?;
            let stride = elem_size.checked_add(elem_align - 1)? / elem_align * elem_align;
            let total = stride.checked_mul(*count)?;
            Some((total, elem_align))
        }
        StructuralTypeShape::Record {
            fields,
            storage: StructuralRecordStorage::Packed,
        } => {
            let mut offset = 0u64;
            let mut max_align = 1u64;
            let mut saw_relevant = false;
            for field in fields {
                if field.relevance.is_erased() {
                    continue;
                }
                if field.storage.is_some() {
                    return None;
                }
                saw_relevant = true;
                let (f_size, f_align) = match &field.field_type {
                    StructuralFieldType::Scalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_) => {
                        closed_scalar_geometry(field.field_type.scalar_type()?)?
                    }
                    StructuralFieldType::Structural(nested) => {
                        closed_structural_geometry(module, *nested, depth + 1)?
                    }
                    StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => return None,
                };
                if f_align == 0 {
                    return None;
                }
                offset = offset.checked_add(f_align - 1)? / f_align * f_align;
                offset = offset.checked_add(f_size)?;
                if f_align > max_align {
                    max_align = f_align;
                }
            }
            if !saw_relevant {
                return None;
            }
            let size = offset.checked_add(max_align - 1)? / max_align * max_align;
            Some((size, max_align))
        }
        StructuralTypeShape::Record { .. }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::TypeParameter
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::AtomicCell(_) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::StructuralFieldId;
    use terminal_psi::{BindingRelevance, TerminalIdentityIndex};

    fn field(id: u64, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: TerminalIdentityIndex::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).expect("nonzero field id"),
            identity: TerminalIdentityIndex::default(),
            relevance: BindingRelevance::Relevant,
            field_type,
            storage: None,
        }
    }

    #[test]
    fn remap_segments_refuses_structural_scalar_mismatch_and_trailing_leaf_segments() {
        let module = TerminalModule::declarations();
        let pub_field_id = StructuralFieldId::new(1).expect("nonzero");
        let act_field_id = StructuralFieldId::new(2).expect("nonzero");
        let nested_type = StructuralTypeId::new(1).expect("nonzero");

        let pub_scalar = [field(
            1,
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        )];
        let act_scalar = [field(
            2,
            StructuralFieldType::Scalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        )];
        let act_structural = [field(2, StructuralFieldType::Structural(nested_type))];

        assert_eq!(
            remap_segments(
                &module,
                FieldCursor::Fields(&pub_scalar, &act_scalar),
                &[Segment::Field(pub_field_id)],
            ),
            Ok((vec![Segment::Field(act_field_id)], None))
        );
        assert!(
            remap_segments(
                &module,
                FieldCursor::Fields(&pub_scalar, &act_structural),
                &[Segment::Field(pub_field_id)],
            )
            .is_err()
        );
        assert!(
            remap_segments(
                &module,
                FieldCursor::Fields(&pub_scalar, &act_scalar),
                &[Segment::Field(pub_field_id), Segment::Referent],
            )
            .is_err()
        );
    }
}
