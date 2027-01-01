// Entry point for `storage::places::bindings`. We adapt storage place
// observations into the `crate::Bindings` views that substitute contract,
// theorem, join, return, and data-domain clauses over a checked machine:
//   - `AtEntry` (`entry.rs`) binds a machine's own entry `requires` clauses.
//   - `AtCall` and `TheoremSubjects` (`call.rs`) bind callee `requires` and
//     logical theorem applications at a call or edge.
//   - `AtJoin` (`join.rs`) binds block-arrival invariants and join entry reads.
//   - `Returned` (`returned.rs`) binds postconditions over returned storage and
//     borrowed inputs at completion.
//   - `Held`, `Named`, and `Observed` (`held.rs`) bind data-type `requires`
//     clauses at construction, mutation, and scalar reads.
//
// Scope boundary: this module resolves clause subjects onto SSA values, entry
// snapshots, or symbolic storage reads at a single program point and checks
// preservation (`untouched`, `entry_borrow_is_current`, `unmodified_since`). It
// does not build the write log, run proof search, or check loan conflicts; those
// live in `reads`, `discharge`, and `loans`.

use super::*;

mod call;
mod entry;
mod held;
pub(crate) mod join;
mod returned;

pub(crate) use call::AtCall;
pub(super) use call::TheoremSubjects;
pub(crate) use entry::AtEntry;
pub(crate) use held::clause_input;
pub(super) use held::{Held, Named, Observed, extended, position_of};
pub(crate) use join::AtJoin;
pub(crate) use returned::{InputPlaces, Returned};

pub(in crate::storage::places) fn canonical_segment(
    segment: &Segment,
) -> Option<CanonicalStructuralPathSegment> {
    match segment {
        Segment::Field(field) => Some(CanonicalStructuralPathSegment::Field(*field)),
        Segment::Case(case) => Some(CanonicalStructuralPathSegment::Case(*case)),
        Segment::FixedIndex(index) => Some(CanonicalStructuralPathSegment::FixedIndex(*index)),
        Segment::Referent => Some(CanonicalStructuralPathSegment::Referent),
        Segment::FixedRange { .. }
        | Segment::RuntimeIndex { .. }
        | Segment::Extent
        | Segment::RepresentationView { .. }
        | Segment::AnyElement
        | Segment::UnknownContents => None,
    }
}

/// Convert a structural read projection to static segments when every selector
/// is a concrete integer literal, returning `None` for runtime indices,
/// extents, or alignments.
pub(in crate::storage::places) fn fixed_read_segments(
    path: &[semantic_vocabulary::ScalarReadProjection],
) -> Option<Vec<CanonicalStructuralPathSegment>> {
    path.iter()
        .map(|step| match step {
            semantic_vocabulary::ScalarReadProjection::Referent => {
                Some(CanonicalStructuralPathSegment::Referent)
            }
            semantic_vocabulary::ScalarReadProjection::Static(step) => Some(*step),
            semantic_vocabulary::ScalarReadProjection::Index(index) => {
                let (_, literal) = index.integer_value()?;
                let index = match literal {
                    semantic_vocabulary::IntegerValue::Unsigned(value) => {
                        u64::try_from(value).ok()?
                    }
                    semantic_vocabulary::IntegerValue::Signed(value) => {
                        u64::try_from(value).ok()?
                    }
                };
                Some(CanonicalStructuralPathSegment::FixedIndex(index))
            }
            semantic_vocabulary::ScalarReadProjection::Extent
            | semantic_vocabulary::ScalarReadProjection::Alignment => None,
        })
        .collect()
}

impl<'a> Storage<'a> {
    /// A readable reborrow observes the same cells through the descriptor's
    /// canonical or access-qualified presentation. The invocation establishes
    /// its permission separately from this comparison of read projections.
    pub(super) fn reads_as_lent_view(
        &self,
        actual: StructuralTypeId,
        formal: StructuralTypeId,
    ) -> bool {
        terminal_semantics::descriptor_reborrow_matches(
            self.type_index,
            actual,
            StructuralAccess::SharedBorrow,
            Some(StructuralAccess::SharedBorrow),
            formal,
            StructuralAccess::SharedBorrow,
        )
    }

    /// The names of this machine's own entry clause: a scalar formal is its
    /// value, and a field of a record formal is the value that field held
    /// at entry. fact_validity.md: "a valid initialized ordinary storage
    /// place at entry may supply its exact reaching value version; it need
    /// not have a store inside the current body."
    pub(crate) fn at_entry<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
    ) -> AtEntry<'s, 'a> {
        AtEntry {
            storage: self,
            references,
            tables,
            over_shared_inputs: false,
        }
    }

    /// The same names as `at_entry`, except that a cell of a shared input is
    /// read over that input (`entry_read`) even when an operation
    /// captured it. A clause over `items[index]` is then stated in the form a
    /// call gives a cell it selects with another value: the caller's
    /// `requires items[index] == 7` and a call's route `items[selected] == 0`
    /// name the same storage term, and an equality `selected == index`
    /// relates them.
    pub(crate) fn at_entry_over_shared_inputs<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
    ) -> AtEntry<'s, 'a> {
        AtEntry {
            over_shared_inputs: true,
            ..self.at_entry(references, tables)
        }
    }

    /// The names of a callee's entry clause at one call: a scalar formal is
    /// the scalar actual in its lane, and a field of a record formal is
    /// the one value that field of the record actual holds on every path
    /// to the call. state_contracts.md: "Entry obligations established at
    /// every invocation under exact actual-argument substitution."
    pub(crate) fn at_call<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        actuals: &[Actual],
        (callee_formals, extent_owner): (
            &'s [terminal_psi::StructuralParameterDeclaration],
            Option<MachineId>,
        ),
        site: terminal_psi::CallSite,
        concerns: Construct,
    ) -> Checked<AtCall<'s, 'a>> {
        let (block, before) = match site {
            terminal_psi::CallSite::Operation(operation) => {
                let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
                let before = after
                    .checked_sub(1)
                    .ok_or_else(|| self.foreign(concerns, "a call has no point before it"))?;
                (block, before)
            }
            terminal_psi::CallSite::Edge(edge) => {
                let (block, _) = self.graph.locate(ProgramPoint::Edge(edge))?;
                (block, self.block(block)?.operations.len())
            }
        };
        let mut places = Vec::new();
        for actual in actuals {
            if let Actual::Place(place) = actual {
                places.push(lineage(self.machine, &tables.places, *place)?);
            }
        }
        Ok(AtCall {
            storage: self,
            references,
            tables,
            scalars: crate::scalar_actuals(actuals),
            places,
            callee_formals,
            extent_owner,
            site: Some(site),
            block,
            up_to: before,
            concerns,
        })
    }

    /// A logical application's clause where its edge leaves. Formal `i`
    /// is the application's `i`th subject. A subject that is a field of one
    /// of this machine's record formals is the one value that field holds
    /// on every path to the edge, as a call's record actual is read
    /// (`at_call`); only the subjects the clause names are read.
    pub(crate) fn theorem_clause(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        edge: EdgeId,
        subjects: &[ScalarTerm],
        sums: &[(PlaceId, PlaceId)],
        clause: &Proposition,
        concerns: Construct,
    ) -> Checked<Proposition> {
        let formals = &self.lowered.structural_parameters;
        let (block, _) = self.graph.locate(ProgramPoint::Edge(edge))?;
        let mut bindings = TheoremSubjects {
            subjects,
            sums,
            held: AtCall {
                storage: self,
                references,
                tables,
                scalars: Vec::new(),
                places: formals
                    .iter()
                    .map(|formal| Lineage {
                        root: formal.place,
                        segments: Vec::new(),
                    })
                    .collect(),
                callee_formals: formals,
                extent_owner: None,
                site: None,
                block,
                up_to: self.block(block)?.operations.len(),
                concerns,
            },
        };
        crate::substitute_goal(clause, &mut bindings)
            .map_err(|unbound| unbound.refusal(self.machine, concerns))
    }

    pub(crate) fn arrival(
        &self,
        edge: EdgeId,
        concerns: Construct,
    ) -> Checked<(BlockId, &'a [ValueId], &'a [StructuralArgument])> {
        let (source, _) = self.graph.locate(ProgramPoint::Edge(edge))?;
        let block = self.block(source)?;
        match &block.terminator {
            Terminator::Jump {
                edge: found,
                target,
                arguments,
                structural_arguments,
                ..
            } if *found == edge => Ok((*target, arguments, structural_arguments)),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                let successor = [when_true, when_false]
                    .into_iter()
                    .find(|successor| successor.edge == edge)
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "arrival edge is absent from its source terminator",
                        )
                    })?;
                Ok((
                    successor.target,
                    &successor.arguments,
                    &successor.structural_arguments,
                ))
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {
                Err(self.foreign(concerns, "arrival has no runtime argument telescope"))
            }
        }
    }

    pub(crate) fn arrival_erased(
        &self,
        edge: EdgeId,
        concerns: Construct,
    ) -> Checked<&'a [ScalarTerm]> {
        let (source, _) = self.graph.locate(ProgramPoint::Edge(edge))?;
        let block = self.block(source)?;
        match &block.terminator {
            Terminator::Jump {
                edge: found,
                erased_arguments,
                ..
            } if *found == edge => Ok(erased_arguments),
            Terminator::Conditional {
                when_true,
                when_false,
                ..
            } => {
                let successor = [when_true, when_false]
                    .into_iter()
                    .find(|successor| successor.edge == edge)
                    .ok_or_else(|| {
                        self.foreign(
                            concerns,
                            "arrival edge is absent from its source terminator",
                        )
                    })?;
                Ok(&successor.erased_arguments)
            }
            Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::Jump { .. }
            | Terminator::StructuralCase { .. }
            | Terminator::Return { .. }
            | Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::PrivilegeExit { .. } => {
                Err(self.foreign(concerns, "arrival has no runtime argument telescope"))
            }
        }
    }

    pub(crate) fn at_join<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        formals: &'s [terminal_psi::StructuralParameterDeclaration],
        arguments: &[StructuralArgument],
        renaming: &'s [(ValueId, ValueId)],
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<AtJoin<'s, 'a>> {
        if formals.len() != arguments.len() {
            return Err(self.foreign(concerns, "join structural arguments differ from its header"));
        }
        let (block, up_to) = self.graph.locate(point)?;
        let places = arguments
            .iter()
            .map(|argument| self.argument(argument, concerns))
            .collect::<Checked<Vec<_>>>()?;
        Ok(AtJoin {
            edge: if let ProgramPoint::Edge(edge) = point {
                Some(edge)
            } else {
                None
            },
            inputs: AtCall {
                storage: self,
                references,
                tables,
                scalars: Vec::new(),
                places,
                callee_formals: formals,
                extent_owner: None,
                site: None,
                block,
                up_to,
                concerns,
            },
            renaming,
            entry_reads: &[],
            entry_reads_observable: true,
            reaching_pool: None,
        })
    }

    pub(super) fn nominal_result_matches(
        &self,
        site: OperationId,
        callee: MachineId,
        actual: StructuralTypeId,
        expected: StructuralTypeId,
    ) -> bool {
        let key = (
            self.machine,
            terminal_psi::CallSite::Operation(site),
            terminal_psi::generic_calls::CallTypePosition::Result,
        );
        self.nominal_calls
            .binary_search_by_key(&key, |row| row.key())
            .ok()
            .and_then(|index| self.nominal_calls.get(index))
            .is_some_and(|row| {
                row.callee == callee && row.actual == actual && row.expected == expected
            })
    }

    /// Whether this invocation's checked nominal correspondence relates the
    /// actual's const-generic record type to the callee's own instance at
    /// that parameter position. Nested machines lower `Room<Rooms>` once per
    /// machine, so the two ids differ while naming the same application;
    /// `nominal_calls::validate` has already authenticated each row's const
    /// actuals against the emitted arguments.
    pub(super) fn nominal_parameter_matches(
        &self,
        site: terminal_psi::CallSite,
        callee: MachineId,
        position: u32,
        actual: StructuralTypeId,
        expected: StructuralTypeId,
    ) -> bool {
        let key = (
            self.machine,
            site,
            terminal_psi::generic_calls::CallTypePosition::Parameter(position),
        );
        self.nominal_calls
            .binary_search_by_key(&key, |row| row.key())
            .ok()
            .and_then(|index| self.nominal_calls.get(index))
            .is_some_and(|row| {
                row.callee == callee && row.actual == actual && row.expected == expected
            })
    }

    /// A normal call guarantee observes the actual returned root after its
    /// producer. Owned input names keep their before-call values; borrowed
    /// reads keep the captured actual place and observe it after this call.
    pub(crate) fn after_call<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        actuals: &[Actual],
        call: &crate::call_contracts::Invocation<'s>,
        site: OperationId,
        concerns: Construct,
    ) -> Checked<Returned<'s, 'a, AtCall<'s, 'a>>> {
        let inputs = self.at_call(
            references,
            tables,
            actuals,
            call.structural_inputs(),
            terminal_psi::CallSite::Operation(site),
            concerns,
        )?;
        let result = call.contract.result;
        let operation = self.operation(site, concerns)?;
        use crate::call_contracts::ResultFormal;
        let (structural, scalar) = match (result, &operation.result) {
            (ResultFormal::Unit, terminal_psi::OperationResult::Unit) => (None, None),
            (ResultFormal::Scalar(formal), terminal_psi::OperationResult::Scalar(actual)) => {
                (None, Some((formal, actual.id)))
            }
            (
                ResultFormal::Structural(formal, ty),
                terminal_psi::OperationResult::Structural(actual),
            ) if ty == actual.structural_type
                || call.structural_inputs().1.is_some_and(|callee| {
                    self.nominal_result_matches(site, callee, actual.structural_type, ty)
                }) =>
            {
                (
                    Some((
                        formal,
                        ty,
                        Lineage {
                            root: actual.place,
                            segments: Vec::new(),
                        },
                    )),
                    None,
                )
            }
            _ => return Err(self.foreign(concerns, "call result differs from its public contract")),
        };
        Ok(Returned {
            inputs,
            input_formals: call.contract.structural_parameters,
            storage: self,
            tables,
            structural,
            scalar,
            point: ProgramPoint::AfterOperation(site),
            concerns,
        })
    }

    /// A published guarantee must hold of the storage this exact exit returns,
    /// including all writes before the exit. Owned input names denote entry
    /// snapshots. Borrowed postconditions cannot use those stale snapshots.
    pub(crate) fn at_return<'s>(
        &'s self,
        references: &'s mut DescriptorAnalysis<'a>,
        tables: &'s MachineTables,
        exit: EdgeId,
        concerns: Construct,
    ) -> Checked<Returned<'s, 'a, AtEntry<'s, 'a>>> {
        let (block, _) = self.graph.locate(ProgramPoint::Edge(exit))?;
        let (structural, scalar) = match (&self.lowered.result, &self.block(block)?.terminator) {
            (
                TerminalMachineResult::Structural(declared),
                Terminator::ReturnStructural { edge, source, .. },
            ) if *edge == exit => {
                if self.root_type(*source, concerns)? != declared.structural_type {
                    return Err(self.foreign(
                        concerns,
                        "returned storage differs from the declared result type",
                    ));
                }
                (
                    Some((
                        declared.place,
                        declared.structural_type,
                        Lineage {
                            root: *source,
                            segments: Vec::new(),
                        },
                    )),
                    None,
                )
            }
            (
                TerminalMachineResult::Scalar(declared),
                Terminator::Return {
                    edge,
                    value: actual,
                    ..
                },
            ) if *edge == exit => (None, Some((declared.id, *actual))),
            (TerminalMachineResult::Unit, Terminator::ReturnUnit { edge, .. }) if *edge == exit => {
                (None, None)
            }
            _ => {
                return Err(self.foreign(
                    concerns,
                    "guarantee exit does not return the declared result",
                ));
            }
        };
        Ok(Returned {
            inputs: self.at_entry(references, tables),
            input_formals: &self.lowered.structural_parameters,
            storage: self,
            tables,
            structural,
            scalar,
            point: ProgramPoint::Edge(exit),
            concerns,
        })
    }

    /// The place and clause one `DataDomain` obligation is about: `clause`
    /// counts through the operation's whole list (`owed`).
    pub(crate) fn owner(
        &self,
        operation: OperationId,
        clause: u32,
        concerns: Construct,
    ) -> Checked<Owner> {
        let requirements = if self.default_operations.is_empty() {
            &[][..]
        } else {
            self.default_operations
                .get(operation)
                .ok_or_else(|| self.foreign(concerns, "default restoration has no operation row"))?
                .as_slice()
        };
        let requirement = usize::try_from(clause)
            .ok()
            .and_then(|position| requirements.get(position))
            .cloned()
            .ok_or_else(|| self.foreign(concerns, "an operation owes no such default clause"))?;
        let place = self.stored_at(requirement.root, &requirement.path, concerns)?;
        Ok(Owner { place, requirement })
    }

    /// A loop can retire a block parameter while its original storage still
    /// owes restoration. Retain that backing before leaving the operation.
    /// Local goal and write-dependency checks keep their original paths so a
    /// descriptor replacement still counts as changing what its clause reads.
    pub(crate) fn capture_owner(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        operation: OperationId,
        mut owner: Owner,
        concerns: Construct,
    ) -> Checked<Owner> {
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let backing = self.backing(references, &owner.place, block, after, concerns)?;
        owner.place = backing.place;
        Ok(owner)
    }

    pub(super) fn clause(&self, owner: &Owner, concerns: Construct) -> Checked<Proposition> {
        owner
            .requirement
            .clause(self.types, &self.module.types.structural_domains)
            .map_err(|detail| self.foreign(concerns, detail))
    }

    /// A clause with `self` replaced by what its place holds at the point
    /// `up_to` of `block`: each field the one value the write log says that
    /// leaf holds there, each case test whether the place is that case
    /// there by structure. A field with no value identity there, or a case
    /// no structure decides, leaves the clause unstated: the refusal is
    /// `Unproved`.
    pub(super) fn stated(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        owner: &Owner,
        block: BlockId,
        up_to: usize,
        point: ProgramPoint,
        concerns: Construct,
    ) -> Checked<Proposition> {
        let mut bindings = Held {
            point: Some(point),
            storage: self,
            references,
            tables,
            place: &owner.place,
            block,
            up_to,
            concerns,
            recast_bounds: Some(Vec::new()),
        };
        let proposition = terminal_semantics::substitution::clauses::substitute_sufficient_clause(
            &self.clause(owner, concerns)?,
            &mut bindings,
        )
        .map_err(|unbound| unbound.refusal(self.machine, concerns))?;
        let mut bounds = bindings.recast_bounds.unwrap_or_default();
        if bounds.is_empty() {
            Ok(proposition)
        } else {
            bounds.push(proposition);
            Ok(Proposition::Conjunction(bounds))
        }
    }

    /// The goal of one `DataDomain` obligation: the clause with `self`
    /// replaced by what the place holds once the operation completes.
    ///
    /// Each field the clause names becomes the one value the stores say
    /// that leaf holds at the operation's normal continuation: the operand
    /// of a construction, the stored value for the written field, and for
    /// every other field the value that reached the store. Each case test
    /// becomes whether the place is that case there, which a construction
    /// or zero establishment decides by structure. The goal names values
    /// only, and it is proved from the knowledge available before the
    /// operation: structural_access.md, "The obligation binds the
    /// initializer or replacement SSA value, never the old field contents."
    pub(crate) fn domain_goal(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: OperationId,
        clause: u32,
        concerns: Construct,
    ) -> Checked<Proposition> {
        let owner = self.owner(operation, clause, concerns)?;
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        self.stated(
            references,
            tables,
            &owner,
            block,
            after,
            ProgramPoint::AfterOperation(operation),
            concerns,
        )
    }

    /// Whether a store writes no storage that a clause reads, so that the
    /// clause is as true after the store as it was before it.
    /// dependent_values.md: "A write known to preserve the default domain
    /// keeps it established." The places a clause reads are the fields and
    /// the sums it names beneath its own value, found by the one
    /// substitution; a clause it cannot follow is not known to be kept.
    pub(crate) fn untouched(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        operation: OperationId,
        owner: &Owner,
        concerns: Construct,
        prove: &mut impl FnMut(
            ProgramPoint,
            loans::IndexRelation,
            terminal_semantics::plain_affine::IndexSelector,
            terminal_semantics::plain_affine::IndexSelector,
        ) -> Checked<bool>,
    ) -> Checked<bool> {
        let stored = self.operation_writes(operation)?;
        if stored.is_empty() {
            return Ok(false);
        }
        let mut names = Named {
            machine: self.machine,
            concerns,
            place: &owner.place,
            found: Vec::new(),
        };
        match crate::substitute(&self.clause(owner, concerns)?, &mut names) {
            Ok(_) | Err(crate::Unbound::Unproved(_)) => {}
            Err(crate::Unbound::Unsupported(_)) => return Ok(false),
            Err(crate::Unbound::Refused(refused)) => return Err(refused),
        }
        // Compare the complete captured storage versions. A descriptor-relative
        // write can change a clause on its original lender even when their
        // declared roots differ; replacing a pointer also retires its reads.
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a preserving write has no prestate"))?;
        for read in names.found {
            let access = self.backing_access(references, &read, block, before, concerns)?;
            for row in stored {
                for watched in std::iter::once(&access.storage).chain(&access.pointers) {
                    if !crate::places::overlap(&self.field_overlaps, &row.backing, watched) {
                        continue;
                    }
                    // These effects can reach more than the addressed cell.
                    // Its captured selectors cannot narrow the write.
                    if matches!(
                        row.stored,
                        Stored::MayChange(MutationSource::NativeAddress(_))
                            | Stored::UnknownPayloadWrite { .. }
                    ) {
                        return Ok(false);
                    }
                    let point = self.block_point(block, before)?;
                    if self.selected_cells_are_disjoint(
                        &row.backing,
                        watched,
                        point,
                        concerns,
                        prove,
                    )? {
                        continue;
                    }
                    return Ok(false);
                }
            }
        }
        Ok(true)
    }

    /// Pointwise single-byte element replacement in a fixed byte array preserves:
    /// - `AsciiOnly` when every written byte is proved `<= 127u8`;
    /// - `NoNul` when every written byte is proved `>= 1u8`;
    /// - `NonEmpty` unconditionally (element replacement preserves array length);
    /// - `ValidUtf8` ONLY when `allow_utf8_via_ascii` is true, the same operation
    ///   owes a sibling `AsciiOnly` default requirement on the same place, and every
    ///   written byte is proved `<= 127u8` (the caller guarantees no `AsciiOnly`
    ///   window is open anywhere in the machine on overlapping storage).
    ///
    /// Returned as `Discharged::Preserved`, so it neither opens a new invariant window
    /// nor closes any already-open window on the array (`dependent_values.md`).
    pub(crate) fn preserves_fixed_byte_array_domain(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: OperationId,
        owner: &Owner,
        allow_utf8_via_ascii: bool,
        concerns: Construct,
        prove: &mut impl FnMut(ProgramPoint, &Proposition) -> Checked<bool>,
    ) -> Checked<bool> {
        use semantic_vocabulary::{ByteSequencePredicate, IntegerSign, IntegerType, IntegerValue};

        fn collect_positive_byte_goals<'c>(
            proposition: &'c Proposition,
            out: &mut Vec<(
                ByteSequencePredicate,
                PlaceId,
                &'c [CanonicalStructuralPathSegment],
            )>,
        ) -> bool {
            match proposition {
                Proposition::Equal(
                    ScalarTerm::ByteSequencePredicate {
                        predicate,
                        root,
                        path,
                    },
                    ScalarTerm::Boolean(true),
                )
                | Proposition::Equal(
                    ScalarTerm::Boolean(true),
                    ScalarTerm::ByteSequencePredicate {
                        predicate,
                        root,
                        path,
                    },
                ) => {
                    let entry = (*predicate, *root, path.as_slice());
                    if !out.contains(&entry) {
                        out.push(entry);
                    }
                    true
                }
                Proposition::Conjunction(parts) if !parts.is_empty() => parts
                    .iter()
                    .all(|part| collect_positive_byte_goals(part, out)),
                Proposition::Conjunction(_)
                | Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Atom(_)
                | Proposition::CpuSupports(_)
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
                | Proposition::IeeeFloatComparison { .. }
                | Proposition::ScalarIeeeFloatComparison { .. }
                | Proposition::StructuralCaseMembership { .. }
                | Proposition::Disjunction(_)
                | Proposition::Implication { .. }
                | Proposition::ContentConservation(_)
                | Proposition::FloatIntegerConversion(_)
                | Proposition::IeeeFloatIntegerExact { .. }
                | Proposition::IntegerIeeeFloatExact { .. }
                | Proposition::DeclarationIdentity(_)
                | Proposition::IsMere(_)
                | Proposition::Squash(_)
                | Proposition::Boxed(_)
                | Proposition::Universal { .. }
                | Proposition::PortWritten { .. }
                | Proposition::ModelSpecificWritten { .. } => false,
            }
        }

        let stored = self.operation_writes(operation)?;
        if stored.is_empty() {
            return Ok(false);
        }
        if !matches!(
            self.operation(operation, concerns)?.kind,
            OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ElementViewWrite { .. }
        ) {
            return Ok(false);
        }
        let clause = self.clause(owner, concerns)?;
        let mut required_predicates = Vec::new();
        if !collect_positive_byte_goals(&clause, &mut required_predicates)
            || required_predicates.is_empty()
        {
            return Ok(false);
        }
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a preserving write has no prestate"))?;
        let point = self.block_point(block, before)?;
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid");
        let u8_scalar = ScalarType::Integer(u8_type);
        for (predicate, subject_root, subject_path) in required_predicates {
            if Some(subject_root) != terminal_check_tables::program::self_place() {
                return Ok(false);
            }
            let byte_bound = match predicate {
                ByteSequencePredicate::AsciiOnly => Some((127u8, false)),
                ByteSequencePredicate::NoNul => Some((1u8, true)),
                ByteSequencePredicate::NonEmpty => None,
                ByteSequencePredicate::ValidUtf8 => {
                    if !allow_utf8_via_ascii
                        || !self.operation_owes_sibling_ascii_only(
                            operation,
                            owner,
                            subject_path,
                            concerns,
                        )?
                    {
                        return Ok(false);
                    }
                    Some((127u8, false))
                }
            };
            let Ok(actual) = extended(owner.place.clone(), subject_path) else {
                return Ok(false);
            };
            let Shape::Typed(carrier) = self.shape(&actual, concerns)? else {
                return Ok(false);
            };
            if !terminal_semantics::byte_predicate_carrier(self.type_index, carrier)
                || !matches!(
                    self.declaration(carrier, concerns)?.shape,
                    terminal_psi::StructuralTypeShape::FixedArray { .. }
                )
            {
                return Ok(false);
            }
            let access = self.backing_access(references, &actual, block, before, concerns)?;
            for row in stored {
                if access.pointers.iter().any(|pointer| {
                    crate::places::overlap(&self.field_overlaps, &row.backing, pointer)
                }) {
                    return Ok(false);
                }
                if !crate::places::overlap(&self.field_overlaps, &row.backing, &access.storage) {
                    continue;
                }
                let Stored::Value(value_id) = row.stored else {
                    return Ok(false);
                };
                if !tables
                    .values
                    .get(value_id)
                    .is_some_and(|value| value.scalar_type == u8_scalar)
                {
                    return Ok(false);
                }
                if let Some((bound, is_lower)) = byte_bound {
                    let limit =
                        ScalarTerm::integer(u8_type, IntegerValue::Unsigned(u128::from(bound)))
                            .expect("u8 bound is representable");
                    let written = ScalarTerm::value(value_id, u8_scalar);
                    let obligation = if is_lower {
                        Proposition::LessOrEqual(limit, written)
                    } else {
                        Proposition::LessOrEqual(written, limit)
                    };
                    if !prove(point, &obligation)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    /// Whether `operation` owes a sibling `DefaultRequirement` on the exact same
    /// `(root, path)` whose clause establishes `AsciiOnly` at `subject_path`.
    fn operation_owes_sibling_ascii_only(
        &self,
        operation: OperationId,
        owner: &Owner,
        subject_path: &[CanonicalStructuralPathSegment],
        concerns: Construct,
    ) -> Checked<bool> {
        let Some(requirements) = self.default_operations.get(operation) else {
            return Ok(false);
        };
        for requirement in requirements {
            if requirement.root != owner.requirement.root
                || requirement.path != owner.requirement.path
            {
                continue;
            }
            let sibling_clause = requirement
                .clause(self.types, &self.module.types.structural_domains)
                .map_err(|detail| self.foreign(concerns, detail))?;
            if Self::clause_implies_ascii_only(&sibling_clause, subject_path) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn clause_implies_ascii_only(
        proposition: &Proposition,
        subject_path: &[CanonicalStructuralPathSegment],
    ) -> bool {
        match proposition {
            Proposition::Equal(
                ScalarTerm::ByteSequencePredicate {
                    predicate: semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
                    root,
                    path,
                },
                ScalarTerm::Boolean(true),
            )
            | Proposition::Equal(
                ScalarTerm::Boolean(true),
                ScalarTerm::ByteSequencePredicate {
                    predicate: semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
                    root,
                    path,
                },
            ) => {
                Some(*root) == terminal_check_tables::program::self_place() && path == subject_path
            }
            Proposition::Conjunction(parts) => parts
                .iter()
                .any(|part| Self::clause_implies_ascii_only(part, subject_path)),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => false,
        }
    }

    /// Whether any open window in `windows` has an `AsciiOnly` requirement on storage
    /// overlapping `target`. Used before discharging a `ValidUtf8` write via a sibling
    /// `AsciiOnly` invariant.
    pub(crate) fn has_open_ascii_window_for(
        &self,
        windows: &[crate::places::Window],
        target: &crate::places::Backing,
        concerns: Construct,
    ) -> Checked<bool> {
        for window in windows {
            if !crate::places::overlap(&self.field_overlaps, &window.backing, target) {
                continue;
            }
            let clause = self.clause(&window.owner, concerns)?;
            if Self::clause_mentions_ascii_only(&clause) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn clause_mentions_ascii_only(proposition: &Proposition) -> bool {
        match proposition {
            Proposition::Equal(
                ScalarTerm::ByteSequencePredicate {
                    predicate: semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
                    ..
                },
                ScalarTerm::Boolean(true),
            )
            | Proposition::Equal(
                ScalarTerm::Boolean(true),
                ScalarTerm::ByteSequencePredicate {
                    predicate: semantic_vocabulary::ByteSequencePredicate::AsciiOnly,
                    ..
                },
            ) => true,
            Proposition::Conjunction(parts) => parts.iter().any(Self::clause_mentions_ascii_only),
            Proposition::Truth
            | Proposition::Falsehood
            | Proposition::Atom(_)
            | Proposition::CpuSupports(_)
            | Proposition::Equal(..)
            | Proposition::LessThan(..)
            | Proposition::LessOrEqual(..)
            | Proposition::IntegerMathEqual(..)
            | Proposition::IntegerMathLessThan(..)
            | Proposition::IntegerMathLessOrEqual(..)
            | Proposition::IeeeFloatComparison { .. }
            | Proposition::ScalarIeeeFloatComparison { .. }
            | Proposition::StructuralCaseMembership { .. }
            | Proposition::Disjunction(_)
            | Proposition::Implication { .. }
            | Proposition::ContentConservation(_)
            | Proposition::FloatIntegerConversion(_)
            | Proposition::IeeeFloatIntegerExact { .. }
            | Proposition::IntegerIeeeFloatExact { .. }
            | Proposition::DeclarationIdentity(_)
            | Proposition::IsMere(_)
            | Proposition::Squash(_)
            | Proposition::Boxed(_)
            | Proposition::Universal { .. }
            | Proposition::PortWritten { .. }
            | Proposition::ModelSpecificWritten { .. } => false,
        }
    }

    /// A relation on an entry borrow describes the contents held at entry.
    /// Writes to an overlapping element retire it before a later use.
    pub(crate) fn entry_borrow_is_current(
        &self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
        point: ProgramPoint,
    ) -> Checked<bool> {
        let Some(formal) = self.lowered.structural_parameter(subject.root) else {
            return Ok(true);
        };
        if formal.access != StructuralAccess::MutableBorrow {
            return Ok(true);
        }
        self.borrowed_payload_is_current(subject, None, point)
    }

    /// A shared scalar argument denotes the storage the callback observed at
    /// this call. Later writes to the selected element invalidate that fact.
    pub(crate) fn borrowed_payload_is_current(
        &self,
        subject: &semantic_vocabulary::ProjectedClauseInput,
        observation: Option<OperationId>,
        point: ProgramPoint,
    ) -> Checked<bool> {
        let mut segments = Vec::with_capacity(subject.path.len());
        for part in &subject.path {
            use semantic_vocabulary::ScalarReadProjection as Projection;
            let segment = match part {
                Projection::Static(CanonicalStructuralPathSegment::Field(field)) => {
                    Segment::Field(*field)
                }
                Projection::Static(CanonicalStructuralPathSegment::Case(case)) => {
                    Segment::Case(*case)
                }
                Projection::Static(CanonicalStructuralPathSegment::FixedIndex(index)) => {
                    Segment::FixedIndex(*index)
                }
                Projection::Index(term) => match term.as_ref() {
                    ScalarTerm::Value { id, .. } => Segment::RuntimeIndex { selector: *id },
                    ScalarTerm::DeclarationApplication { .. }
                    | ScalarTerm::Application { .. }
                    | ScalarTerm::StructuralRead { .. }
                    | ScalarTerm::IeeeFloatLiteral(_)
                    | ScalarTerm::BooleanField { .. }
                    | ScalarTerm::IntegerField { .. }
                    | ScalarTerm::IeeeFloatField { .. }
                    | ScalarTerm::ViewExtent { .. }
                    | ScalarTerm::Boolean(_)
                    | ScalarTerm::BooleanNot { .. }
                    | ScalarTerm::BooleanEqual { .. }
                    | ScalarTerm::IntegerEqual { .. }
                    | ScalarTerm::IntegerLessThan { .. }
                    | ScalarTerm::IntegerLessOrEqual { .. }
                    | ScalarTerm::IntegerBitwiseAnd { .. }
                    | ScalarTerm::IntegerBitwiseNot { .. }
                    | ScalarTerm::IntegerWiden { .. }
                    | ScalarTerm::IntegerExactCast { .. }
                    | ScalarTerm::IntegerBitwiseOr { .. }
                    | ScalarTerm::IntegerBitwiseXor { .. }
                    | ScalarTerm::WrappingIntegerShiftLeft { .. }
                    | ScalarTerm::WrappingIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerShiftLeft { .. }
                    | ScalarTerm::ExactIntegerShiftRight { .. }
                    | ScalarTerm::ExactIntegerAdd { .. }
                    | ScalarTerm::ExactIntegerSubtract { .. }
                    | ScalarTerm::ExactIntegerMultiply { .. }
                    | ScalarTerm::ExactIntegerDivide { .. }
                    | ScalarTerm::ExactIntegerRemainder { .. }
                    | ScalarTerm::WrappingIntegerDivide { .. }
                    | ScalarTerm::WrappingIntegerRemainder { .. }
                    | ScalarTerm::SaturatingIntegerDivide { .. }
                    | ScalarTerm::SaturatingIntegerRemainder { .. }
                    | ScalarTerm::Integer { .. }
                    | ScalarTerm::WrappingIntegerAdd { .. }
                    | ScalarTerm::SaturatingIntegerAdd { .. }
                    | ScalarTerm::WrappingIntegerSubtract { .. }
                    | ScalarTerm::SaturatingIntegerSubtract { .. }
                    | ScalarTerm::WrappingIntegerMultiply { .. }
                    | ScalarTerm::SaturatingIntegerMultiply { .. }
                    | ScalarTerm::ByteSequencePredicate { .. }
                    | ScalarTerm::WideInteger { .. }
                    | ScalarTerm::IeeeFloatBits { .. } => break,
                },
                // A pointer may lead outside its container. An entry premise
                // cannot vouch for later observations through a changed backing.
                Projection::Referent
                | Projection::Extent
                | Projection::Alignment
                | Projection::Static(_) => return Ok(self.log.is_empty()),
            };
            segments.push(segment);
        }
        let watched = Backing::direct(Lineage {
            root: subject.root,
            segments,
        });
        let producer = observation
            .map(|operation| self.graph.locate(ProgramPoint::AfterOperation(operation)))
            .transpose()?;
        self.payloads_unchanged_at(&[watched], producer, point)
    }

    /// Whether no logged write other than `invocation` touches `root`, either
    /// directly or through a resolved backing overlap.
    pub(crate) fn unmodified_since(&self, root: PlaceId, invocation: OperationId) -> bool {
        let target = Lineage {
            root,
            segments: Vec::new(),
        };
        !self.log.iter().any(|row| {
            row.operation != invocation
                && (row.destination.root == root
                    || crate::places::overlap(&self.field_overlaps, &row.backing, &target))
        })
    }
}
