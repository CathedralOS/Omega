use super::super::*;
use super::call::AtCall;

/// Block contracts use the same captured storage reads as call contracts. Their
/// scalar names are canonical IDs in this machine, rather than a callee lane.
pub(crate) struct AtJoin<'s, 'a> {
    pub(in crate::storage::places) inputs: AtCall<'s, 'a>,
    pub(in crate::storage::places) renaming: &'s [(ValueId, ValueId)],
    /// The destination's entry reads, each standing on this edge for what
    /// its place holds here. Empty unless `reading` supplied them.
    pub(in crate::storage::places) entry_reads: &'s [EntryRead],
    /// False when cleanup on this edge writes storage after the edge's own
    /// point. What a place holds here is then not what the destination reads.
    pub(in crate::storage::places) entry_reads_observable: bool,
}

/// A scalar read at the top of a join block, before anything in the block
/// changes storage. Its result is what its place held when control arrived,
/// so each arrival can say which value that was: after
/// `let first = ready && bump(@mutable counter);` the read of `counter` is 0
/// on the arrival that skipped `bump` and unnamed on the arrival that ran it.
#[derive(Clone)]
pub(crate) struct EntryRead {
    pub(crate) value: ValueId,
    pub(crate) scalar_type: ScalarType,
    /// The read's position among its block's operations.
    pub(crate) position: usize,
    leaf: Lineage,
}

impl<'a> Storage<'a> {
    /// The reads of `join` that see storage exactly as each arrival left it.
    /// The scan stops at the first operation that changes any storage, so no
    /// write of this block separates a listed read from the block's entry.
    /// A formal of the join itself is rebound on arrival and keeps its own
    /// snapshot values (`ValueOrigin::StorageContent`). A read at a runtime
    /// index is left out.
    pub(crate) fn entry_reads(&self, join: &Block) -> Checked<Vec<EntryRead>> {
        let mut reads = Vec::new();
        for (position, operation) in join.operations.iter().enumerate() {
            if !self.operation_changes(operation)?.is_empty() {
                break;
            }
            if !matches!(operation.kind, OperationKind::PrimitiveScalarRead { .. }) {
                continue;
            }
            let Some(result) = operation.result.scalar_ref() else {
                continue;
            };
            if matches!(result.scalar_type, ScalarType::Callable(_)) {
                continue;
            }
            let Some(super::super::reads::read_observations::ReadSource::Place(leaf)) =
                self.read_source(operation)?
            else {
                continue;
            };
            if matches!(
                self.root_kind(leaf.root, Construct::Operation(operation.id))?,
                StructuralPlaceKind::BlockParameter { block, .. } if block == join.id
            ) {
                continue;
            }
            // An index value may be one of the join's own parameters, which
            // no arrival edge has bound yet.
            if leaf
                .segments
                .iter()
                .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
            {
                continue;
            }
            reads.push(EntryRead {
                value: result.id,
                scalar_type: result.scalar_type,
                position,
                leaf,
            });
        }
        Ok(reads)
    }

    /// Whether cleanup on `edge` writes storage after the edge's own point.
    pub(crate) fn edge_cleanup_writes(&self, edge: EdgeId) -> bool {
        self.cleanup_writes.iter().any(|write| write.edge == edge)
    }
}

impl<'s, 'a> AtJoin<'s, 'a> {
    /// State the destination's entry reads over what this edge leaves in
    /// their places.
    pub(crate) fn reading(mut self, entry_reads: &'s [EntryRead], observable: bool) -> Self {
        self.entry_reads = entry_reads;
        self.entry_reads_observable = observable;
        self
    }

    /// The one value `read`'s place holds on this edge, when the storage
    /// walk names one.
    pub(crate) fn entry_read(&mut self, read: &EntryRead) -> Result<ScalarTerm, crate::Unbound> {
        if !self.entry_reads_observable {
            return Err(crate::Unbound::Unproved(
                "cleanup on the arrival edge can write the place the join reads at entry",
            ));
        }
        self.inputs
            .held_at(&read.leaf)
            .observation(&read.leaf, read.scalar_type)
    }
}

impl<'a> AtJoin<'_, 'a> {
    /// Rebind the root and each index of the destination snapshot together.
    pub(in crate::storage::places) fn incoming_snapshot(
        &self,
        formal: &terminal_psi::StructuralParameterDeclaration,
        path: &[Segment],
    ) -> Result<Lineage, crate::Unbound> {
        let mut leaf = self.inputs.readable_actual(formal)?.clone();
        leaf.segments.reserve(path.len());
        let last_referent = path.iter().rposition(|step| *step == Segment::Referent);
        for (offset, &step) in path.iter().enumerate() {
            let segment = if let Segment::RuntimeIndex { selector } = step {
                let actual = self
                    .renaming
                    .iter()
                    .find(|(from, _)| *from == selector)
                    .map_or(selector, |(_, to)| *to);
                let row = self
                    .inputs
                    .tables
                    .values
                    .checked(actual, self.inputs.storage.machine, self.inputs.concerns)
                    .map_err(crate::Unbound::Refused)?;
                let crosses_referent = last_referent.is_some_and(|last| last > offset);
                index_segment(
                    self.inputs.storage,
                    self.inputs.tables,
                    &leaf,
                    &ScalarTerm::value(actual, row.scalar_type),
                    self.inputs
                        .storage
                        .block_point(self.inputs.block, self.inputs.up_to)
                        .map_err(crate::Unbound::Refused)?,
                    crosses_referent,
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
        let entry_reads = self.entry_reads;
        if let Some(read) = entry_reads.iter().find(|read| read.value == value) {
            if read.scalar_type != scalar_type {
                return Err(crate::Unbound::Refused(self.inputs.storage.foreign(
                    self.inputs.concerns,
                    "an entry read has another scalar carrier",
                )));
            }
            return self.entry_read(read);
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
        if actual.scalar_type != scalar_type {
            return Err(crate::Unbound::Refused(self.inputs.storage.foreign(
                self.inputs.concerns,
                "join argument has another scalar carrier",
            )));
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
            ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path: path.to_vec(),
                format,
            },
            ScalarType::Callable(_) => {
                return Err(crate::Unbound::Refused(self.inputs.storage.foreign(
                    self.inputs.concerns,
                    "an opaque callable value is not a mathematical clause term",
                )));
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
            if let Some(fixed) = super::fixed_read_segments(path) {
                return crate::Bindings::field(
                    self,
                    semantic_vocabulary::ContentPlaceVersion::Current,
                    root,
                    &fixed,
                    ty,
                );
            }
            // A cell of this machine's shared input that no fixed
            // position names keeps its entry contents at every arrival,
            // so the join states it over that input as entry clauses do.
            self.inputs
                .storage
                .entry_read(
                    self.inputs.tables,
                    &Lineage {
                        root,
                        segments: Vec::new(),
                    },
                    path,
                    ty,
                    EntryContents::MaybeWritten,
                )
                .ok_or(crate::Unbound::Unproved(
                    "indexed clause needs a current observation of its selected storage",
                ))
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
        self.inputs.held_at(&actual).case_of(&actual, case)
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

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        CanonicalStructuralPathSegment, ContentPlaceVersion, IeeeFloatFormat, ScalarTerm,
        ScalarType, StructuralFieldId,
    };

    #[test]
    fn join_field_binds_outer_ieee_float_and_refuses_callable_as_foreign() {
        let typed = crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(
            "data Sample { x: f64; }
             machine entry(sample: @Sample) -> f64 { sample.x }",
        ));
        let root_symbol = typed
            .trees()
            .machines()
            .iter()
            .find(|machine| machine.name.as_str() == "entry")
            .unwrap()
            .symbol;
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[root_symbol],
                subjects: &[],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("lower float join fixture")
        .program;
        let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) = prepared
        else {
            panic!("prepare float join fixture");
        };
        let input = prepared
            .closure
            .unwrap_or_else(|refusal| panic!("{}", refusal.detail));
        let module = &input.module;
        let machine = &module.machines[0];
        let tables = input.tables.machines.get(machine.id).unwrap();
        let graph = Graph::new(machine.id, machine, tables).unwrap();
        let types = tables.values.map(|_, row| row.scalar_type);
        let descriptors = reference_graph(module, machine.id).unwrap();
        let mut references = DescriptorAnalysis::with_borrowed_storage_slots(
            &module.types.structural_types,
            &descriptors,
        );
        let type_index = terminal_semantics::descriptor_lifetimes::StructuralTypeIndex::new(
            &module.types.structural_types,
        );
        let storage = Storage::new(
            machine.id,
            machine,
            module,
            &[],
            &graph,
            tables,
            &types,
            &type_index,
            &mut references,
        )
        .unwrap();

        let root = machine.structural_parameters[0].place;
        let path = [CanonicalStructuralPathSegment::Field(
            StructuralFieldId::new(1).unwrap(),
        )];
        let mut at_join = storage
            .at_join(
                &mut references,
                tables,
                &[],
                &[],
                &[],
                ProgramPoint::BlockEntry(machine.entry),
                Construct::Block(machine.entry),
            )
            .unwrap();

        let bound = match crate::Bindings::field(
            &mut at_join,
            ContentPlaceVersion::Entry,
            root,
            &path,
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ) {
            Ok(term) => term,
            Err(_) => panic!("outer IEEE float field must bind in AtJoin"),
        };
        assert_eq!(
            bound,
            ScalarTerm::IeeeFloatField {
                version: ContentPlaceVersion::Entry,
                root,
                path: path.to_vec(),
                format: IeeeFloatFormat::Binary64,
            }
        );

        let callable_refusal = match crate::Bindings::field(
            &mut at_join,
            ContentPlaceVersion::Current,
            root,
            &path,
            ScalarType::Callable(semantic_vocabulary::CallableContractId::new(1).unwrap()),
        ) {
            Ok(term) => panic!("callable field cannot form a mathematical clause term: {term:?}"),
            Err(error) => error,
        };
        assert!(
            matches!(
                callable_refusal,
                crate::Unbound::Refused(refusal)
                    if refusal.reason == RefusalReason::ForeignIdentity
            ),
            "callable field should refuse as ForeignIdentity"
        );

        let fixed_read = crate::Bindings::structural_read(
            &mut at_join,
            root,
            &[semantic_vocabulary::ScalarReadProjection::Static(path[0])],
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        );
        assert!(
            matches!(fixed_read, Ok(ScalarTerm::IeeeFloatField { .. })),
            "fixed outer structural_read must bind cleanly in AtJoin"
        );

        let runtime_index =
            semantic_vocabulary::ScalarReadProjection::Index(Box::new(ScalarTerm::value(
                ValueId::new(1).unwrap(),
                ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .unwrap(),
                ),
            )));
        let non_fixed = crate::Bindings::structural_read(
            &mut at_join,
            root,
            &[runtime_index],
            ScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        );
        assert!(
            matches!(non_fixed, Err(crate::Unbound::Unproved(_))),
            "unobserved runtime-indexed outer read in AtJoin must return Unproved, not Unsupported"
        );
    }
}
