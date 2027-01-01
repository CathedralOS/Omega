// Binds join-block arrival invariants and top-of-block entry reads (`AtJoin`, `EntryRead`) to the values and storage held on each incoming edge.

use super::super::*;
use super::call::AtCall;

/// Block contracts use the same captured storage reads as call contracts. Their
/// scalar names are canonical IDs in this machine, rather than a callee lane.
pub(crate) struct AtJoin<'s, 'a> {
    /// The transfer being proved. Diagnostics may refer to its obligation
    /// instead, and an observation at the header itself has no transfer.
    pub(in crate::storage::places) edge: Option<EdgeId>,
    pub(in crate::storage::places) inputs: AtCall<'s, 'a>, // Structural argument bindings for the destination block's header parameters.
    pub(in crate::storage::places) renaming: &'s [(ValueId, ValueId)], // `(destination_param, incoming_actual)` scalar edge renaming pairs.
    /// The destination's entry reads, each standing on this edge for what
    /// its place holds here. Empty unless `reading` supplied them.
    pub(in crate::storage::places) entry_reads: &'s [EntryRead],
    /// False when cleanup on this edge writes storage after the edge's own
    /// point. What a place holds here is then not what the destination reads.
    pub(in crate::storage::places) entry_reads_observable: bool,
    pub(in crate::storage::places) reaching_pool: Option<&'s mut ReachingPool>,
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
        !self.cleanup_writes_for_edge(edge).is_empty()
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

    pub(crate) fn with_reaching_pool(mut self, pool: &'s mut ReachingPool) -> Self {
        self.reaching_pool = Some(pool);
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
        self.inputs.held_at(&read.leaf).observation_with_pool(
            &read.leaf,
            read.scalar_type,
            self.reaching_pool.as_deref_mut(),
        )
    }
}

impl<'a> AtJoin<'_, 'a> {
    /// A snapshot can select a cell using a proof-only parameter. Erased
    /// arguments have their own telescope and may be literal terms, so the
    /// runtime argument renaming alone cannot name the incoming cell.
    fn incoming_selector(&self, selector: ValueId) -> Result<ScalarTerm, crate::Unbound> {
        let inputs = &self.inputs;
        let storage = inputs.storage;
        let actual = self
            .renaming
            .iter()
            .find(|(from, _)| *from == selector)
            .map_or(selector, |(_, to)| *to);
        let row = inputs
            .tables
            .values
            .checked(actual, storage.machine, inputs.concerns)
            .map_err(crate::Unbound::Refused)?;
        if actual == selector
            && let Some(edge) = self.edge
            && let ValueOrigin::BlockParameter { block, .. } = row.origin
            && let Some(position) = storage
                .block(block)
                .map_err(crate::Unbound::Refused)?
                .erased_scalar_formals
                .iter()
                .position(|formal| formal.id == selector)
        {
            let (target, _, _) = storage
                .arrival(edge, inputs.concerns)
                .map_err(crate::Unbound::Refused)?;
            if block == target {
                return storage
                    .arrival_erased(edge, inputs.concerns)
                    .map_err(crate::Unbound::Refused)?
                    .get(position)
                    .filter(|term| term.scalar_type() == row.scalar_type)
                    .cloned()
                    .ok_or_else(|| {
                        crate::Unbound::Refused(storage.foreign(
                            inputs.concerns,
                            "the erased snapshot selector lacks a matching arrival argument",
                        ))
                    });
            }
        }
        Ok(ScalarTerm::value(actual, row.scalar_type))
    }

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
                let crosses_referent = last_referent.is_some_and(|last| last > offset);
                index_segment(
                    self.inputs.storage,
                    self.inputs.tables,
                    &leaf,
                    &self.incoming_selector(selector)?,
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
            || storage.edge_cleanup_writes(edge)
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
                return self.inputs.held_at(&leaf).observation_with_pool(
                    &leaf,
                    scalar_type,
                    self.reaching_pool.as_deref_mut(),
                );
            }
        }
        Ok(ScalarTerm::value(value, scalar_type))
    }

    fn value_alternatives(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<GoalValues, Self::Error> {
        match self.value(value, scalar_type) {
            Ok(value) => return Ok(GoalValues::single(value)),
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
            ScalarType::BooleanBits(width) => ScalarTerm::BooleanField {
                version,
                root,
                path: path.to_vec(),
                width,
            },
            ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatField {
                version,
                root,
                path: path.to_vec(),
                format,
            },
            ScalarType::UnsizedBoolean | ScalarType::Callable(_) => {
                return Err(crate::Unbound::Refused(self.inputs.storage.foreign(
                    self.inputs.concerns,
                    "a non-storable scalar is not a mathematical field term",
                )));
            }
        })
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if terminal_psi::StructuralParameterDeclaration::find_by_place(
            self.inputs.callee_formals,
            root,
        )
        .is_some()
        {
            self.inputs.structural_read(version, root, path, value_type)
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
                    value_type,
                );
            }
            let has_index_segment = path
                .iter()
                .any(|step| matches!(step, semantic_vocabulary::ScalarReadProjection::Index(_)));
            if has_index_segment
                && version == semantic_vocabulary::ContentPlaceVersion::Current
                && let Some(entry_observation) = self.inputs.storage.entry_read(
                    self.inputs.tables,
                    &Lineage {
                        root,
                        segments: Vec::new(),
                    },
                    path,
                    value_type,
                    EntryContents::MaybeWritten,
                )
            {
                return Ok(entry_observation);
            }
            if let Some(fixed) = super::fixed_read_segments(path) {
                return crate::Bindings::field(self, version, root, &fixed, value_type);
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
                    value_type,
                    EntryContents::MaybeWritten,
                )
                .ok_or(crate::Unbound::Unproved(
                    "indexed clause needs a current observation of its selected storage",
                ))
        }
    }

    fn structural_read_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
        if terminal_psi::StructuralParameterDeclaration::find_by_place(
            self.inputs.callee_formals,
            root,
        )
        .is_some()
        {
            self.inputs
                .structural_read_alternatives(version, root, path, value_type)
        } else {
            self.structural_read(version, root, path, value_type)
                .map(GoalValues::single)
        }
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<GoalValues, crate::Unbound> {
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
                .map(GoalValues::single)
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

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        if self
            .inputs
            .callee_formals
            .iter()
            .any(|formal| formal.place == root)
        {
            crate::Bindings::byte_contents(&mut self.inputs, version, root, path)
        } else {
            Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
                version,
                root,
                path: path.to_vec(),
            })
        }
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Self::Error> {
        let actual = self.inputs.actual(root, path)?;
        self.inputs.held_at(&actual).case_of(&actual, case)
    }

    fn case_predicate(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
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
            self.case(version, root, path, case)
                .map(crate::CaseAnswer::proposition)
        } else {
            Ok(Proposition::StructuralCaseMembership {
                subject: semantic_vocabulary::StructuralCaseSubject::with_version(
                    version,
                    root,
                    path.to_vec(),
                ),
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
        let input = crate::test_pipeline::lower_entry_with_core(
            "data Sample { x: f64; }\n machine entry(sample: @Sample) -> f64 { sample.x }",
        );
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
            ContentPlaceVersion::Current,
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
            ContentPlaceVersion::Current,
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
