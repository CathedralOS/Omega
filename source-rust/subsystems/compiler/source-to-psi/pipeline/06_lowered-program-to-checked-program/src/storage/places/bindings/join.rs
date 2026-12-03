use super::super::*;
use super::call::AtCall;

/// Block contracts use the same captured storage reads as call contracts. Their
/// scalar names are canonical IDs in this machine, rather than a callee lane.
pub(crate) struct AtJoin<'s, 'a> {
    pub(in crate::storage::places) inputs: AtCall<'s, 'a>,
    pub(in crate::storage::places) renaming: &'s [(ValueId, ValueId)],
}

impl<'a> AtJoin<'_, 'a> {
    /// Rebind the root and each index of the destination snapshot together.
    pub(in crate::storage::places) fn incoming_snapshot(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
        path: &[Segment],
    ) -> Result<Lineage, crate::Unbound> {
        let mut leaf = self.inputs.readable_actual(formal)?.clone();
        for &step in path {
            let segment =
                if let Segment::RuntimeIndex { selector } = step {
                    let actual = self
                        .renaming
                        .iter()
                        .find(|(from, _)| *from == selector)
                        .map_or(selector, |(_, to)| *to);
                    let row = self.inputs.tables.values.get(actual).ok_or(
                        crate::Unbound::Unsupported("an incoming snapshot has no index value"),
                    )?;
                    index_segment(
                        self.inputs.storage,
                        self.inputs.tables,
                        &leaf,
                        &ScalarTerm::value(actual, row.scalar_type),
                        self.inputs
                            .storage
                            .block_point(self.inputs.block, self.inputs.up_to)
                            .map_err(crate::Unbound::Refused)?,
                    )?
                } else {
                    step
                };
            leaf.segments.push(segment);
        }
        Ok(leaf)
    }

    /// A direct arrival from machine entry may carry its original storage
    /// snapshots unchanged. Check the operations and cleanup on this actual
    /// edge before using an entry requirement as a current storage fact.
    pub(crate) fn preserves_entry_storage(&self, edge: EdgeId) -> Checked<bool> {
        let storage = self.inputs.storage;
        let block = self.inputs.block;
        if block != storage.lowered.entry
            || !storage.graph.predecessors(block)?.is_empty()
            || storage
                .cleanup_writes
                .iter()
                .any(|write| write.edge == edge)
        {
            return Ok(false);
        }
        let entry = storage.lowered.block(&block).ok_or_else(|| {
            storage.foreign(self.inputs.concerns, "the arrival has no entry block")
        })?;
        for operation in &entry.operations {
            if !storage.operation_changes(operation)?.is_empty() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(crate) fn observations(&mut self) -> CallObservations<'_, 'a> {
        self.inputs.observations()
    }
}

impl crate::Bindings for AtJoin<'_, '_> {
    type Error = crate::Unbound;

    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            crate::Bindings::whole_input(&mut self.inputs, root)
        } else {
            Ok(root)
        }
    }

    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == subject.root())
        {
            crate::Bindings::identity_input(&mut self.inputs, subject)
        } else {
            Ok(subject.clone())
        }
    }

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.inputs.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        let value = self
            .renaming
            .iter()
            .find(|(from, _)| *from == value)
            .map_or(value, |(_, to)| *to);
        let actual = self
            .inputs
            .tables
            .values
            .checked(value, self.inputs.storage.machine, self.inputs.concerns)
            .map_err(crate::Unbound::Refused)?;
        if actual.scalar_type != scalar_type {
            return Err(crate::Unbound::Unsupported(
                "join argument has another scalar carrier",
            ));
        }
        if let ValueOrigin::StorageContent { place, after: None } = actual.origin {
            let observed = lineage(
                self.inputs.storage.machine,
                &self.inputs.tables.places,
                place,
            )
            .map_err(crate::Unbound::Refused)?;
            if let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                self.inputs.callee_formals,
                observed.root,
            ) {
                // Each incoming edge proves the destination predicate about
                // its own actual. It may not use the destination's snapshot
                // as if that binding already existed on the edge.
                if let Some((Segment::Extent, parent)) = observed.segments.split_last()
                    && let ScalarType::Integer(integer) = scalar_type
                {
                    let leaf = self.incoming_snapshot(formal, parent)?;
                    return self.inputs.held_at(&leaf).extent_of(&leaf, integer);
                }
                let leaf = self.incoming_snapshot(formal, &observed.segments)?;
                return self.inputs.held_at(&leaf).observation(&leaf, scalar_type);
            }
        }
        Ok(ScalarTerm::value(value, scalar_type))
    }

    fn value_alternatives(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, Self::Error> {
        match self.value(value, scalar_type) {
            Ok(value) => return Ok(vec![value]),
            Err(crate::Unbound::Unproved(_)) => {}
            Err(error) => return Err(error),
        }
        let value = self
            .renaming
            .iter()
            .find(|(from, _)| *from == value)
            .map_or(value, |(_, to)| *to);
        let actual = self
            .inputs
            .tables
            .values
            .checked(value, self.inputs.storage.machine, self.inputs.concerns)
            .map_err(crate::Unbound::Refused)?;
        let ValueOrigin::StorageContent { place, after: None } = actual.origin else {
            return Err(crate::Unbound::Unproved(
                "the join has no saved input observation",
            ));
        };
        let observed = lineage(
            self.inputs.storage.machine,
            &self.inputs.tables.places,
            place,
        )
        .map_err(crate::Unbound::Refused)?;
        let formal = terminal_psi::StructuralParameterDeclaration::find_by_place(
            self.inputs.callee_formals,
            observed.root,
        )
        .ok_or(crate::Unbound::Unproved(
            "the join snapshot names no destination formal",
        ))?;
        let leaf = self.incoming_snapshot(formal, &observed.segments)?;
        self.inputs
            .held_at(&leaf)
            .observation_alternatives(&leaf, scalar_type)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            return crate::Bindings::field(&mut self.inputs, version, root, path, scalar_type);
        }
        // A subject outside the destination header keeps its existing
        // storage version. It is not a callee input to reread at this edge.
        Ok(match scalar_type {
            ScalarType::Integer(scalar_type) => ScalarTerm::IntegerField {
                version,
                root,
                path: path.to_vec(),
                scalar_type,
            },
            ScalarType::Boolean => ScalarTerm::BooleanField {
                version,
                root,
                path: path.to_vec(),
            },
            ScalarType::IeeeFloat(_) => {
                return Err(crate::Unbound::Unsupported(
                    "join field has no scalar observation",
                ));
            }
            ScalarType::Callable(_) => {
                return Err(crate::Unbound::Unsupported(
                    "an opaque callable value is not a mathematical clause term",
                ));
            }
        })
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if terminal_psi::StructuralParameterDeclaration::find_by_place(
            self.inputs.callee_formals,
            root,
        )
        .is_some()
        {
            self.inputs.structural_read(root, path, ty)
        } else {
            if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
                path.split_last()
            {
                let actual = Lineage {
                    root,
                    segments: Vec::new(),
                };
                return self.inputs.storage.bind_alignment(
                    self.inputs.tables,
                    &actual,
                    location,
                    ty,
                );
            }
            match terminal_semantics::substitution::clauses::bind_fixed_read(self, root, path, ty) {
                // A cell of this machine's shared input that no fixed
                // position names keeps its entry contents at every arrival,
                // so the join states it over that input as entry clauses do.
                Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_))
                    if let Some(read) = self.inputs.storage.entry_read(
                        self.inputs.tables,
                        &Lineage {
                            root,
                            segments: Vec::new(),
                        },
                        path,
                        ty,
                        EntryContents::MaybeWritten,
                    ) =>
                {
                    Ok(read)
                }
                other => other,
            }
        }
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<Vec<ScalarTerm>, crate::Unbound> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            self.inputs
                .field_alternatives(version, root, path, scalar_type)
        } else {
            self.field(version, root, path, scalar_type)
                .map(|value| vec![value])
        }
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            crate::Bindings::extent(&mut self.inputs, root, path, scalar_type)
        } else {
            Ok(ScalarTerm::ViewExtent {
                root,
                path: path.to_vec(),
                scalar_type,
            })
        }
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            crate::Bindings::byte_predicate(&mut self.inputs, predicate, root, path)
        } else {
            Ok(ScalarTerm::byte_sequence_predicate(
                predicate,
                root,
                path.to_vec(),
            ))
        }
    }

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Self::Error> {
        let actual = self.inputs.actual(root, path)?;
        crate::Bindings::case(
            &mut self.inputs.held_at(&actual),
            terminal_check_tables::program::self_place().ok_or(crate::Unbound::Unsupported(
                "data clause has no self coordinate",
            ))?,
            &[],
            case,
        )
    }

    fn case_predicate(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<Proposition, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            self.case(root, path, case)
                .map(crate::CaseAnswer::proposition)
        } else {
            Ok(Proposition::StructuralCaseMembership {
                subject: semantic_vocabulary::StructuralCaseSubject::new(root, path.to_vec()),
                case,
            })
        }
    }
}
