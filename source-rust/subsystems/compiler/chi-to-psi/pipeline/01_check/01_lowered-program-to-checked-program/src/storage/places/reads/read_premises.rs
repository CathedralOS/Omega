// Derives scalar read equations, sum membership/dispatch equations, type and
// domain read premises, representation-view read equations, and proof-gated
// boolean-view goals from reaching-walk results.

use super::super::*;

struct PayloadFieldPremiseContext<'a, 'd> {
    references: &'a mut DescriptorAnalysis<'d>,
    tables: &'a MachineTables,
    block_id: BlockId,
    edge_id: EdgeId,
    edge_concerns: Construct,
    has_projected_quals: bool,
}

struct PayloadFieldPremiseScratch<'a> {
    active_types: &'a mut Vec<StructuralTypeId>,
    clause_free_types: &'a mut InlineBitset,
    premises: &'a mut Vec<(EdgeId, Lineage, Proposition)>,
}

/// A dispatch observes the discriminator and the selected payload fields together.
struct DispatchPayloads<'a> {
    edge: &'a terminal_psi::StructuralCaseSuccessorEdge,
    parameters: &'a [ValueDeclaration],
}

impl crate::Bindings for DispatchPayloads<'_> {
    type Error = crate::Unbound;

    fn whole_input(&mut self, _root: PlaceId) -> Result<PlaceId, Self::Error> {
        Err(crate::Unbound::Unproved(
            "the dispatch does not bind whole-value identity",
        ))
    }

    fn projected_identity(
        &mut self,
        _subject: &semantic_vocabulary::ProjectedClauseInput,
    ) -> Result<semantic_vocabulary::ProjectedClauseInput, Self::Error> {
        Err(crate::Unbound::Unproved(
            "the dispatch does not bind projected identity",
        ))
    }

    fn validate_float_meaning_source(&mut self, _source: &ScalarTerm) -> Result<(), Self::Error> {
        Err(crate::Unbound::Unproved(
            "the dispatch does not bind float meaning sources",
        ))
    }

    fn value(&mut self, _: ValueId, _: ScalarType) -> Result<ScalarTerm, Self::Error> {
        Err(crate::Unbound::Unproved(
            "the dispatch does not observe this value",
        ))
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        use CanonicalStructuralPathSegment::{Case, Field};
        if version == semantic_vocabulary::ContentPlaceVersion::Current
            && Some(root) == terminal_check_tables::program::self_place()
            && let [Case(case), Field(field)] = path
            && *case == self.edge.case
            && let Some(position) = self
                .edge
                .payload_fields
                .iter()
                .position(|bound| bound == field)
            && let Some(parameter) = self.parameters.get(position)
            && parameter.scalar_type == scalar_type
        {
            return Ok(ScalarTerm::value(parameter.id, scalar_type));
        }
        Err(crate::Unbound::Unproved(
            "the dispatch does not bind this payload field",
        ))
    }

    fn extent(
        &mut self,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
        _scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        Err(crate::Unbound::Unproved(
            "the dispatch does not observe this descriptor extent",
        ))
    }

    fn byte_predicate(
        &mut self,
        _predicate: semantic_vocabulary::ByteSequencePredicate,
        _root: PlaceId,
        _path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        Err(crate::Unbound::Unproved(
            "the dispatch does not observe this byte predicate",
        ))
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Self::Error> {
        if Some(root) == terminal_check_tables::program::self_place() && path.is_empty() {
            Ok(crate::CaseAnswer::Holds(case == self.edge.case))
        } else {
            Err(crate::Unbound::Unproved(
                "the dispatch does not select this subject",
            ))
        }
    }
}

impl<'a> Storage<'a> {
    /// A locally constructed package can retain the original concrete callable
    /// SSA value. Its checked projection transports that exact initializer into
    /// the opening. This transport gives the proof solver no scalar equality.
    pub(in crate::storage::places) fn reads_constructed_package_descriptor(
        &self,
        references: &DescriptorAnalysis<'_>,
        read: &Operation,
        held: &ScalarTerm,
    ) -> bool {
        let ScalarTerm::Value {
            id,
            scalar_type: ScalarType::Callable(contract),
        } = held
        else {
            return false;
        };
        let Some(sites) = references.checked_package_sites(self.module) else {
            return false;
        };
        let Some(field) = sites.projected_field(self.machine, read.id) else {
            return false;
        };
        sites.admits_descriptor(self.module, self.machine, read.id, *contract)
            && self.lowered.operations().any(|operation| {
                let OperationKind::EstablishRecord { fields } = &operation.kind else {
                    return false;
                };
                sites
                    .field_type(self.machine, operation.id, field)
                    .and_then(terminal_psi::StructuralFieldType::scalar_type)
                    == Some(ScalarType::Callable(*contract))
                    && fields.iter().any(|member| {
                        member.field == field
                            && matches!(
                                member.value,
                                terminal_psi::RecordFieldValue::Scalar { value, .. } | terminal_psi::RecordFieldValue::PendingScalar { value } if value == *id
                            )
                    })
            })
    }

    /// The equation a read establishes on its normal successor:
    /// `read == v` when `v` is the one value its place holds on every path
    /// to it, else none.
    #[inline]
    pub(crate) fn has_type_clauses_or_domains(&self) -> bool {
        self.plan.has_type_clauses_or_domains
    }

    pub(crate) fn read_equation_and_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
        pool: &mut ReachingPool,
    ) -> Checked<(Option<Proposition>, Vec<Proposition>)> {
        if matches!(
            operation.kind,
            OperationKind::FixedArrayLength { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::StructuralCaseMembership { .. }
        ) {
            let equation = self.read_equation(references, tables, operation)?;
            let premises = self.read_premises(references, tables, operation)?;
            return Ok((equation, premises));
        }
        let concerns = Construct::Operation(operation.id);
        let Some(source) = self.read_source(operation)? else {
            let mut premises = if matches!(
                operation.kind,
                OperationKind::ByteSequenceRead { .. }
                    | OperationKind::StructuralByteSequenceFieldRead { .. }
            ) {
                self.byte_read_predicate_premises(references, tables, operation)?
            } else {
                Vec::new()
            };
            premises.extend(self.scalar_domain_read_premises(operation)?);
            return Ok((None, premises));
        };
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a read has no point before it"))?;
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a read has no scalar result"))?;
        let (leaf, is_direct_place) = match source {
            super::read_observations::ReadSource::Place(leaf) => {
                if self.interned(tables, &leaf, concerns)?.is_none() {
                    return Err(self.foreign(
                        concerns,
                        "a read names a projection the place table does not hold",
                    ));
                }
                (leaf, true)
            }
            super::read_observations::ReadSource::View(access) => {
                let Some(cell) =
                    self.captured_access_cell(references, tables, &access, (block, before))?
                else {
                    let equation = if self.interned(tables, &access.selected, concerns)?.is_some() {
                        let mut budget = pool
                            .checkout(self.graph.block_count(), self.boundaries.reaching_budget);
                        budget.observations = Observations::All;
                        let reached = self.reaching(
                            references,
                            tables,
                            Asked::Contents(&access.selected),
                            (block, before),
                            &mut budget,
                            concerns,
                        )?;
                        pool.recycle(budget);
                        if let Some((held, held_type)) =
                            self.reached_scalar_term(tables, reached, concerns)?
                            && held_type == result.scalar_type
                            && !matches!(held_type, ScalarType::Callable(_))
                        {
                            Some(Proposition::Equal(
                                ScalarTerm::value(result.id, result.scalar_type),
                                held,
                            ))
                        } else {
                            self.entry_input_read_equation(
                                references,
                                tables,
                                &access.selected,
                                result.id,
                                result.scalar_type,
                                (block, before),
                                concerns,
                            )?
                        }
                    } else {
                        self.entry_input_read_equation(
                            references,
                            tables,
                            &access.selected,
                            result.id,
                            result.scalar_type,
                            (block, before),
                            concerns,
                        )?
                    };
                    let mut premises = if matches!(
                        operation.kind,
                        OperationKind::ByteSequenceRead { .. }
                            | OperationKind::StructuralByteSequenceFieldRead { .. }
                    ) {
                        self.byte_read_predicate_premises(references, tables, operation)?
                    } else {
                        Vec::new()
                    };
                    premises.extend(self.scalar_domain_read_premises(operation)?);
                    return Ok((equation, premises));
                };
                (cell, false)
            }
        };
        let mut budget = pool.checkout(self.graph.block_count(), self.boundaries.reaching_budget);
        budget.observations = Observations::All;
        let reached = self.reaching(
            references,
            tables,
            Asked::Contents(&leaf),
            (block, before),
            &mut budget,
            concerns,
        )?;
        let snapshot_boundary = budget.boundary;
        let equation = if let Reached::Extent(producer) = reached {
            let eq = self.extent_equation(references, tables, operation, producer, &budget)?;
            pool.recycle(budget);
            eq
        } else if let Reached::PackedLane { producer, lane } = reached {
            let eq =
                self.packed_lane_equation(references, tables, operation, producer, lane, &budget)?;
            pool.recycle(budget);
            eq
        } else {
            pool.recycle(budget);
            self.finish_read_equation(
                references,
                tables,
                operation,
                &leaf,
                (result.id, result.scalar_type),
                (block, before),
                reached,
                concerns,
            )?
        };
        let mut premises = if matches!(
            operation.kind,
            OperationKind::ByteSequenceRead { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
        ) {
            self.byte_read_predicate_premises(references, tables, operation)?
        } else {
            Vec::new()
        };
        premises.extend(self.scalar_domain_read_premises(operation)?);
        if is_direct_place {
            premises.extend(self.premises_with_snapshot(
                references,
                tables,
                &leaf,
                (result.id, result.scalar_type, None),
                (block, before),
                Some((reached, snapshot_boundary)),
                Some(pool),
                concerns,
            )?);
            if let Some(cases) = self.fixed_array_runtime_index_cases(
                references,
                tables,
                &leaf,
                result.id,
                result.scalar_type,
                (block, before),
                concerns,
            )? {
                premises.push(cases);
            }
        }
        Ok((equation, premises))
    }

    pub(crate) fn read_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Option<Proposition>> {
        if matches!(operation.kind, OperationKind::FixedArrayLength { .. }) {
            return self
                .fixed_array_length_equation(tables, operation)
                .map(Some);
        }
        if let OperationKind::StorageAlignment { source } = &operation.kind {
            let concerns = Construct::Operation(operation.id);
            let result = operation
                .result
                .scalar_ref()
                .ok_or_else(|| self.foreign(concerns, "storage alignment has no scalar result"))?;
            let read = if let Some(value) =
                self.known_alignment_term(source.place, &source.path, result.scalar_type)
            {
                Some(value)
            } else {
                let place = self.argument(source, concerns)?;
                self.alignment_term(tables, &place, &[], result.scalar_type)?
            };
            return Ok(read.map(|term| {
                Proposition::Equal(ScalarTerm::value(result.id, result.scalar_type), term)
            }));
        }
        if matches!(operation.kind, OperationKind::ByteSequencePredicate { .. }) {
            return self.stable_byte_predicate_equation(references, tables, operation);
        }
        if let OperationKind::StructuralCaseMembership { source, path, case } = &operation.kind {
            return self.membership_equation(references, tables, operation, *source, path, *case);
        }
        let concerns = Construct::Operation(operation.id);
        let Some(source) = self.read_source(operation)? else {
            return Ok(None);
        };
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a read has no point before it"))?;
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a read has no scalar result"))?;
        let leaf = match source {
            super::read_observations::ReadSource::Place(leaf) => {
                if self.interned(tables, &leaf, concerns)?.is_none() {
                    return Err(self.foreign(
                        concerns,
                        "a read names a projection the place table does not hold",
                    ));
                }
                leaf
            }
            super::read_observations::ReadSource::View(access) => {
                let Some(cell) =
                    self.captured_access_cell(references, tables, &access, (block, before))?
                else {
                    // A runtime selector names no fixed cell, but the walk
                    // over reaching writes still finds what the selected
                    // cell holds: a value written or read earlier in this
                    // body, or the name a state's entry gives it. In a
                    // looping machine, `boxes[s].count` read in a state
                    // whose `requires` bounds it is that state's entry name.
                    if self.interned(tables, &access.selected, concerns)?.is_some() {
                        let mut budget = self.snapshot_budget();
                        let reached = self.reaching(
                            references,
                            tables,
                            Asked::Contents(&access.selected),
                            (block, before),
                            &mut budget,
                            concerns,
                        )?;
                        if let Some((held, held_type)) =
                            self.reached_scalar_term(tables, reached, concerns)?
                            && held_type == result.scalar_type
                            && !matches!(held_type, ScalarType::Callable(_))
                        {
                            return Ok(Some(Proposition::Equal(
                                ScalarTerm::value(result.id, result.scalar_type),
                                held,
                            )));
                        }
                    }
                    return self.entry_input_read_equation(
                        references,
                        tables,
                        &access.selected,
                        result.id,
                        result.scalar_type,
                        (block, before),
                        concerns,
                    );
                };
                cell
            }
        };
        let mut budget = self.snapshot_budget();
        let reached = self.reaching(
            references,
            tables,
            Asked::Contents(&leaf),
            (block, before),
            &mut budget,
            concerns,
        )?;
        if let Reached::Extent(producer) = reached {
            return self.extent_equation(references, tables, operation, producer, &budget);
        }
        if let Reached::PackedLane { producer, lane } = reached {
            return self
                .packed_lane_equation(references, tables, operation, producer, lane, &budget);
        }
        self.finish_read_equation(
            references,
            tables,
            operation,
            &leaf,
            (result.id, result.scalar_type),
            (block, before),
            reached,
            concerns,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn finish_read_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
        leaf: &Lineage,
        (result_id, result_type): (ValueId, ScalarType),
        (block, before): (BlockId, usize),
        reached: Reached,
        concerns: Construct,
    ) -> Checked<Option<Proposition>> {
        let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)? else {
            if let Some(equation) = self.scalar_representation_view_read_equation(
                references,
                tables,
                leaf,
                result_id,
                result_type,
                (block, before),
                concerns,
            )? {
                return Ok(Some(equation));
            }
            return self.entry_input_read_equation(
                references,
                tables,
                leaf,
                result_id,
                result_type,
                (block, before),
                concerns,
            );
        };
        if held_type != result_type {
            if let Some(equation) = self.scalar_representation_view_read_equation(
                references,
                tables,
                leaf,
                result_id,
                result_type,
                (block, before),
                concerns,
            )? {
                return Ok(Some(equation));
            }
            if matches!(
                (result_type, held_type),
                (ScalarType::Callable(dst), ScalarType::Callable(src))
                    if self
                        .module
                        .execution
                        .callables
                        .structural_widens_from(dst, src)
            ) || terminal_semantics::packages::projects_stored_callable(
                self.module,
                self.lowered,
                operation,
                held_type,
            ) || self.reads_constructed_package_descriptor(references, operation, &held)
            {
                return Ok(None);
            }
            return Err(self.foreign(
                concerns,
                "a place holds a value of another type than its read",
            ));
        }
        // Opaque code is transported by the typed storage operation, not
        // by mathematical equality or a proof address literal.
        if matches!(held_type, ScalarType::Callable(_)) {
            return Ok(None);
        }
        Ok(Some(Proposition::Equal(
            ScalarTerm::value(result_id, result_type),
            held,
        )))
    }

    /// The storage a view established over a whole collection, such as
    /// `@mutable partitions[..]`, selects with the same indices, followed
    /// through each such view to the place it was formed from.
    fn whole_view_source(&self, mut root: PlaceId, concerns: Construct) -> Checked<PlaceId> {
        for _ in 0..8 {
            let StructuralPlaceKind::OperationResult { producer, .. } =
                self.root_kind(root, concerns)?
            else {
                break;
            };
            let next = match &self.operation(producer, concerns)?.kind {
                OperationKind::EstablishElementView {
                    source,
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                }
                | OperationKind::EstablishMutableElementView {
                    source,
                    region: terminal_psi::ElementViewRegion::WholeCollection,
                    ..
                }
                | OperationKind::ReclassifyStorage { source }
                    if source.path.is_empty() =>
                {
                    source.place
                }
                OperationKind::CpuSupports { .. }
                | OperationKind::ActivateTaskRegister { .. }
                | OperationKind::PackedIntegerUnary { .. }
                | OperationKind::PackedIntegerBinary { .. }
                | OperationKind::PackedIntegerTernary { .. }
                | OperationKind::PackedFloatUnary { .. }
                | OperationKind::PackedFloatBinary { .. }
                | OperationKind::PackedFloatTernary { .. }
                | OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReloadSegmentDescriptors { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::MachineAddress { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::StorageAddress { .. }
                | OperationKind::StorageAlignment { .. }
                | OperationKind::FixedArrayLength { .. }
                | OperationKind::GlobalDescriptorTable { .. }
                | OperationKind::FxState { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishReference { .. }
                | OperationKind::ReleaseReference { .. }
                | OperationKind::EstablishScalarArray { .. }
                | OperationKind::EstablishActivationClaim { .. }
                | OperationKind::ReleaseActivationClaim { .. }
                | OperationKind::SplitActivationClaim { .. }
                | OperationKind::MergeActivationClaim { .. }
                | OperationKind::EstablishStructuralArray { .. }
                | OperationKind::EstablishZeroedStructural { .. }
                | OperationKind::EstablishStructuralLocal { .. }
                | OperationKind::EstablishPrimitiveLocal { .. }
                | OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralByteSequenceFieldLength { .. }
                | OperationKind::StructuralByteSequenceFieldByteStore { .. }
                | OperationKind::WriteOnlyPrimitiveStore { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::StructuralByteSequenceFieldStore { .. }
                | OperationKind::StructuralByteViewFieldStore { .. }
                | OperationKind::StructuralByteSequenceFieldRead { .. }
                | OperationKind::StructuralScalarFieldStore { .. }
                | OperationKind::MoveStructuralField { .. }
                | OperationKind::StoreStructuralField { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
                | OperationKind::StructuralCaseMembership { .. }
                | OperationKind::MoveStructuralValue { .. }
                | OperationKind::DecomposeStructuralValue { .. }
                | OperationKind::TransformContent { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::ByteSequenceLength { .. }
                | OperationKind::ByteSequenceRead { .. }
                | OperationKind::ByteSequenceWrite { .. }
                | OperationKind::ByteSequenceSubslice { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
                | OperationKind::ElementViewLength { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ElementViewSubslice { .. }
                | OperationKind::ElementViewFixedArray { .. }
                | OperationKind::ElementViewWrite { .. }
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishRecord { .. }
                | OperationKind::SelectMachine { .. }
                | OperationKind::CallMachine { .. }
                | OperationKind::Call { .. }
                | OperationKind::CallUnit { .. }
                | OperationKind::CallStructuralScalar { .. }
                | OperationKind::CallStructural { .. }
                | OperationKind::CallStructuralWithScalarArguments { .. }
                | OperationKind::BoundaryCall { .. }
                | OperationKind::PortWrite { .. }
                | OperationKind::RegisterAccess { .. }
                | OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::FloatResultPolicy { .. }
                | OperationKind::IeeeFloatCompare { .. }
                | OperationKind::ScalarRepresentationView { .. }
                | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::BooleanNot { .. }
                | OperationKind::BooleanEqual { .. }
                | OperationKind::IntegerEqual { .. }
                | OperationKind::IntegerLessThan { .. }
                | OperationKind::IntegerLessOrEqual { .. }
                | OperationKind::IntegerBitwiseNot { .. }
                | OperationKind::IntegerBitOp { .. }
                | OperationKind::IntegerWiden { .. }
                | OperationKind::IntegerExactCast { .. }
                | OperationKind::IntegerBitwiseAnd { .. }
                | OperationKind::IntegerBitwiseOr { .. }
                | OperationKind::IntegerBitwiseXor { .. }
                | OperationKind::WrappingIntegerShiftLeft { .. }
                | OperationKind::WrappingIntegerShiftRight { .. }
                | OperationKind::ExactIntegerShiftLeft { .. }
                | OperationKind::ExactIntegerShiftRight { .. }
                | OperationKind::ExactIntegerAdd { .. }
                | OperationKind::ExactIntegerSubtract { .. }
                | OperationKind::ExactIntegerMultiply { .. }
                | OperationKind::ExactIntegerDivide { .. }
                | OperationKind::ExactIntegerRemainder { .. }
                | OperationKind::WrappingIntegerDivide { .. }
                | OperationKind::WrappingIntegerRemainder { .. }
                | OperationKind::SaturatingIntegerDivide { .. }
                | OperationKind::SaturatingIntegerRemainder { .. }
                | OperationKind::WrappingIntegerAdd { .. }
                | OperationKind::SaturatingIntegerAdd { .. }
                | OperationKind::WrappingIntegerSubtract { .. }
                | OperationKind::SaturatingIntegerSubtract { .. }
                | OperationKind::WrappingIntegerMultiply { .. }
                | OperationKind::SaturatingIntegerMultiply { .. }
                | OperationKind::TrappingInteger { .. }
                | OperationKind::AtomicAccess { .. }
                | OperationKind::ScalarSelect { .. }
                | OperationKind::ScalarClassify { .. }
                | OperationKind::ScalarDeclassify { .. }
                | OperationKind::ReclassifyStorage { .. }
                | OperationKind::AtomicFence { .. } => break,
            };
            root = next;
        }
        Ok(root)
    }

    /// Relate an executed runtime-indexed read of an unchanged input (directly
    /// or through a copied/reborrowed local projection) to the logical
    /// `StructuralRead` observation over that input. This runs after the read's
    /// own bounds and readable-access obligations, and yields `None` once any
    /// write can reach the observed place, a `@mutable` input, or storage
    /// behind a provider referent.
    pub(in crate::storage::places) fn entry_input_read_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        result_id: ValueId,
        result_type: ScalarType,
        point: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Option<Proposition>> {
        if matches!(result_type, ScalarType::Callable(_)) {
            return Ok(None);
        }
        if let Some(at) = self.descriptor_position(point)
            && self
                .provider_referent(references, leaf, at, concerns)?
                .is_some()
        {
            return Ok(None);
        }
        let whole_root = |root: PlaceId, references: &mut DescriptorAnalysis<'a>| {
            let mut trace = self.budget();
            trace.observations = Observations::WholeInput;
            self.reaching(
                references,
                tables,
                Asked::Contents(&Lineage {
                    root,
                    segments: Vec::new(),
                }),
                point,
                &mut trace,
                concerns,
            )
        };
        let has_runtime_index = |place: &Lineage| {
            place
                .segments
                .iter()
                .any(|step| matches!(step, Segment::RuntimeIndex { .. }))
        };
        let resolve_rebased = |mut rebased: Lineage,
                               references: &mut DescriptorAnalysis<'a>|
         -> Checked<Option<Proposition>> {
            let source_reached = whole_root(rebased.root, references)?;
            let source_contents = if source_reached == Reached::Input(rebased.root) {
                EntryContents::Unwritten
            } else {
                EntryContents::MaybeWritten
            };
            if let Some(term) = self.entry_read(tables, &rebased, &[], result_type, source_contents)
            {
                return Ok(Some(Proposition::Equal(
                    ScalarTerm::value(result_id, result_type),
                    term,
                )));
            }
            // A local reborrow, as `output = @mutable partitions[..]`, reads the
            // input's own cells: `output[selected].count` is
            // `partitions[selected].count` while no write can reach that cell.
            // Only a view of the whole collection keeps each element's index.
            let view_source = self.whole_view_source(rebased.root, concerns)?;
            if view_source != rebased.root {
                rebased.root = view_source;
                let view_reached = whole_root(rebased.root, references)?;
                let view_contents = if view_reached == Reached::Input(rebased.root) {
                    EntryContents::Unwritten
                } else {
                    EntryContents::MaybeWritten
                };
                if let Some(term) =
                    self.entry_read(tables, &rebased, &[], result_type, view_contents)
                {
                    return Ok(Some(Proposition::Equal(
                        ScalarTerm::value(result_id, result_type),
                        term,
                    )));
                }
            }
            Ok(self
                .unwritten_entry_observation(tables, &rebased, result_type, point, concerns)?
                .map(|term| Proposition::Equal(ScalarTerm::value(result_id, result_type), term)))
        };
        if has_runtime_index(leaf) {
            let reached = whole_root(leaf.root, references)?;
            let contents = if reached == Reached::Input(leaf.root) {
                EntryContents::Unwritten
            } else {
                EntryContents::MaybeWritten
            };
            if let Some(term) = self.entry_read(tables, leaf, &[], result_type, contents) {
                return Ok(Some(Proposition::Equal(
                    ScalarTerm::value(result_id, result_type),
                    term,
                )));
            }
            if let Some(term) =
                self.unwritten_entry_observation(tables, leaf, result_type, point, concerns)?
            {
                return Ok(Some(Proposition::Equal(
                    ScalarTerm::value(result_id, result_type),
                    term,
                )));
            }
            match reached {
                Reached::Input(source) if source != leaf.root => {
                    return resolve_rebased(
                        Lineage {
                            root: source,
                            segments: leaf.segments.clone(),
                        },
                        references,
                    );
                }
                Reached::InputProjection(exact) => {
                    let origin = lineage(self.machine, &tables.places, exact)?;
                    return resolve_rebased(origin.beneath(&leaf.segments), references);
                }
                Reached::Input(_)
                | Reached::Cycle
                | Reached::Value(_)
                | Reached::ErasedTerm(_)
                | Reached::Zero(_)
                | Reached::Extent(_)
                | Reached::PackedLane { .. }
                | Reached::BytePredicate(_)
                | Reached::Case(_)
                | Reached::ExcludedCase
                | Reached::Established(_)
                | Reached::NamedCase { .. }
                | Reached::Unknown
                | Reached::Unestablished
                | Reached::Open
                | Reached::PossiblyOpen
                | Reached::Closed => {}
            }
        }
        // A field read of a local copy of an indexed input element (for example
        // `let item = items[pos.index]; item.stop`) carries the runtime index on
        // the copied source rather than on `leaf` itself. Trace `leaf` with
        // `Observations::WholeInput` so any intervening write to `leaf` (or its
        // source) invalidates identity while disjoint sibling writes stay sound.
        let mut trace = self.budget();
        trace.observations = Observations::WholeInput;
        let Reached::InputProjection(exact) = self.reaching(
            references,
            tables,
            Asked::Contents(leaf),
            point,
            &mut trace,
            concerns,
        )?
        else {
            return Ok(None);
        };
        let origin = lineage(self.machine, &tables.places, exact)?;
        if !has_runtime_index(&origin) {
            return Ok(None);
        }
        resolve_rebased(origin, references)
    }

    /// A sum holds exactly one of its declared cases, so of the names one
    /// boundary gives the cases of one sum, exactly one is true: one of them
    /// holds, and each excludes the others. Each premise is available where
    /// its names are bound: at entry, by the formal's declared type, and on a
    /// call's normal continuation, by what the call establishes.
    pub(crate) fn case_name_premises<'s>(
        &'s self,
        tables: &MachineTables,
    ) -> Checked<impl Iterator<Item = (ProgramPoint, Option<OperationId>, Proposition)> + use<'s>>
    {
        let mut validated = Vec::new();
        let boundaries = std::iter::once((None, self.boundaries.entry_cases.as_slice())).chain(
            self.boundaries
                .call_case_boundaries()
                .map(|(position, names)| (Some(position), names)),
        );
        for (call, names) in boundaries.filter(|(_, names)| !names.is_empty()) {
            let after = call
                .map(|position| {
                    u64::try_from(position + 1)
                        .ok()
                        .and_then(OperationId::new)
                        .ok_or_else(|| {
                            self.foreign(Construct::Machine, "a case name's call has no identity")
                        })
                })
                .transpose()?;
            let point = match after {
                None => ProgramPoint::BlockEntry(self.graph.entry()),
                Some(call) => ProgramPoint::AfterOperation(call),
            };
            for sum in names.chunk_by(|left, right| left.place == right.place) {
                let concerns = Construct::Value(sum[0].value);
                let place = lineage(self.machine, &tables.places, sum[0].place)?;
                let Shape::Typed(sum_type) = self.shape(&place, concerns)? else {
                    return Err(self.foreign(concerns, "a case name of storage that is no sum"));
                };
                let Some(cases) = self.declaration(sum_type, concerns)?.shape.sum_cases() else {
                    return Err(self.foreign(concerns, "a case name of storage that is no sum"));
                };
                // Stage 05 names every declared case or none.
                if cases.len() != sum.len() {
                    return Err(self.foreign(concerns, "a sum's case names omit a declared case"));
                }
            }
            validated.push((point, after, names));
        }
        // Validate all boundaries before publishing knowledge. Borrow their names
        // so the proposition table can take each tree as soon as it is built.
        Ok(validated.into_iter().flat_map(|(point, after, names)| {
            names
                .chunk_by(|left, right| left.place == right.place)
                .flat_map(sum_case_premises)
                .map(move |premise| (point, after, premise))
        }))
    }

    /// Relate a membership result to the case held at the point of the
    /// observation. A known case determines a Boolean even when the caller
    /// returns the result directly. A boundary name tracks an unknown case.
    pub(in crate::storage::places) fn membership_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
        source: PlaceId,
        path: &[StructuralPathSegment],
        case: StructuralCaseId,
    ) -> Checked<Option<Proposition>> {
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a membership test has no scalar result"))?;
        let sum = self.stored_at(source, path, concerns)?;
        if sum
            .segments
            .iter()
            .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }))
        {
            return Ok(None);
        }
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let up_to = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a membership test has no point before it"))?;
        let mut held = Held {
            point: None,
            storage: self,
            references,
            tables,
            place: &sum,
            block,
            up_to,
            concerns,
            recast_bounds: None,
        };
        let Some(answer) = held.case_at(&sum, case)? else {
            return Ok(None);
        };
        let observed = match answer {
            CaseAnswer::Named(name) => {
                let name_type = tables
                    .values
                    .get(name)
                    .map(|row| row.scalar_type)
                    .unwrap_or(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ));
                let named = ScalarTerm::value(name, name_type);
                if result.scalar_type == name_type {
                    named
                } else {
                    ScalarTerm::BooleanEqual {
                        left: Box::new(named),
                        right: Box::new(ScalarTerm::Boolean(true)),
                    }
                }
            }
            CaseAnswer::Holds(truth) => ScalarTerm::Boolean(truth),
        };
        Ok(Some(Proposition::Equal(
            ScalarTerm::value(result.id, result.scalar_type),
            observed,
        )))
    }

    /// What a read learns from the type of the storage it reads: each
    /// `requires` clause of a data type the leaf lies in, stated on the
    /// read's fresh value (`Storage::premises`).
    pub(crate) fn read_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        let mut premises = self.byte_read_predicate_premises(references, tables, operation)?;
        premises.extend(self.scalar_domain_read_premises(operation)?);
        let Some(leaf) = self.read_leaf(operation)? else {
            return Ok(premises);
        };
        let concerns = Construct::Operation(operation.id);
        let result = operation
            .result
            .scalar_ref()
            .ok_or_else(|| self.foreign(concerns, "a read has no scalar result"))?;
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let before = after
            .checked_sub(1)
            .ok_or_else(|| self.foreign(concerns, "a read has no point before it"))?;
        premises.extend(self.premises(
            references,
            tables,
            &leaf,
            (result.id, result.scalar_type, None),
            (block, before),
            concerns,
        )?);
        if let Some(cases) = self.fixed_array_runtime_index_cases(
            references,
            tables,
            &leaf,
            result.id,
            result.scalar_type,
            (block, before),
            concerns,
        )? {
            premises.push(cases);
        }
        Ok(premises)
    }

    /// A runtime-indexed read of a small fixed-length array selects one of its
    /// `0..length` elements, since the read's own bounds obligation requires
    /// `0 <= index < length`. Relating `result` to each element's known value
    /// or unchanged entry observation lets per-element contracts (such as
    /// fixed-index `requires` clauses on a data declaration) discharge goals
    /// on the runtime-indexed result.
    fn fixed_array_runtime_index_cases(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        result_id: ValueId,
        result_type: ScalarType,
        point: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Option<Proposition>> {
        const MAX_FIXED_ARRAY_SPLIT: u64 = 32;
        if matches!(result_type, ScalarType::Callable(_)) {
            return Ok(None);
        }
        let mut runtime_indices =
            leaf.segments
                .iter()
                .enumerate()
                .filter_map(|(position, segment)| match segment {
                    Segment::RuntimeIndex { selector } => Some((position, *selector)),
                    Segment::Field(_)
                    | Segment::Case(_)
                    | Segment::FixedIndex(_)
                    | Segment::FixedRange { .. }
                    | Segment::Extent
                    | Segment::RepresentationView { .. }
                    | Segment::Referent
                    | Segment::AnyElement
                    | Segment::UnknownContents => None,
                });
        let Some((position, selector)) = runtime_indices.next() else {
            return Ok(None);
        };
        if runtime_indices.next().is_some() {
            return Ok(None);
        }
        let prefix = Lineage {
            root: leaf.root,
            segments: leaf.segments[..position].to_vec(),
        };
        let Shape::Typed(array_type) = self.shape(&prefix, concerns)? else {
            return Ok(None);
        };
        let StructuralTypeShape::FixedArray {
            length: terminal_psi::ArrayExtent::Literal(length),
            ..
        } = self.declaration(array_type, concerns)?.shape
        else {
            return Ok(None);
        };
        if length == 0 || length > MAX_FIXED_ARRAY_SPLIT {
            return Ok(None);
        }
        let Some(ScalarType::Integer(selector_int)) =
            tables.values.get(selector).map(|row| row.scalar_type)
        else {
            return Ok(None);
        };
        if selector_int.bits().is_some_and(|bits| bits < 8) {
            return Ok(None);
        }
        if let Some(at) = self.descriptor_position(point)
            && self
                .provider_referent(references, leaf, at, concerns)?
                .is_some()
        {
            return Ok(None);
        }
        let mut trace = self.budget();
        let mut whole_root = |root: PlaceId, references: &mut DescriptorAnalysis<'a>| {
            trace.reset_dirty(self.graph.block_count(), self.boundaries.reaching_budget);
            trace.observations = Observations::WholeInput;
            self.reaching(
                references,
                tables,
                Asked::Contents(&Lineage {
                    root,
                    segments: Vec::new(),
                }),
                point,
                &mut trace,
                concerns,
            )
        };
        let reached = whole_root(leaf.root, references)?;
        let contents = if reached == Reached::Input(leaf.root) {
            EntryContents::Unwritten
        } else {
            EntryContents::MaybeWritten
        };
        let rebased_source = match reached {
            Reached::Input(source) if source != leaf.root => {
                let source_reached = whole_root(source, references)?;
                let source_contents = if source_reached == Reached::Input(source) {
                    EntryContents::Unwritten
                } else {
                    EntryContents::MaybeWritten
                };
                Some((source, source_contents))
            }
            Reached::Input(_)
            | Reached::InputProjection(_)
            | Reached::Cycle
            | Reached::Value(_)
            | Reached::ErasedTerm(_)
            | Reached::Zero(_)
            | Reached::Extent(_)
            | Reached::PackedLane { .. }
            | Reached::BytePredicate(_)
            | Reached::Case(_)
            | Reached::ExcludedCase
            | Reached::Established(_)
            | Reached::NamedCase { .. }
            | Reached::Unknown
            | Reached::Unestablished
            | Reached::Open
            | Reached::PossiblyOpen
            | Reached::Closed => None,
        };
        let mut arms = Vec::with_capacity(usize::try_from(length).unwrap_or(0));
        let mut any_element_resolved = false;
        let result_term = ScalarTerm::value(result_id, result_type);
        let selector_term = ScalarTerm::value(selector, ScalarType::Integer(selector_int));
        for index in 0..length {
            let Ok(index_value) =
                semantic_vocabulary::IntegerValue::for_sign(selector_int.sign(), i128::from(index))
            else {
                return Ok(None);
            };
            let selector_eq = Proposition::Equal(
                selector_term.clone(),
                ScalarTerm::Integer {
                    scalar_type: selector_int,
                    value: index_value,
                },
            );
            let mut fixed_leaf = leaf.clone();
            fixed_leaf.segments[position] = Segment::FixedIndex(index);
            let mut element = None;
            let mut budget = self.snapshot_budget();
            let slot_reached = self.reaching(
                references,
                tables,
                Asked::Contents(&fixed_leaf),
                point,
                &mut budget,
                concerns,
            )?;
            if let Reached::PackedLane { producer, lane } = slot_reached {
                let at = self.block_point(point.0, point.1)?;
                if let Some(term) = self.packed_lane_contents(
                    references,
                    tables,
                    producer,
                    lane,
                    at,
                    result_type,
                    &budget,
                )? {
                    element = Some(term);
                }
            } else if let Some((held, held_type)) =
                self.reached_scalar_term(tables, slot_reached, concerns)?
                && held_type == result_type
            {
                element = Some(held);
            } else if let Some(term) =
                self.entry_read(tables, &fixed_leaf, &[], result_type, contents)
            {
                element = Some(term);
            } else if let Some((source, source_contents)) = rebased_source {
                let rebased = Lineage {
                    root: source,
                    segments: fixed_leaf.segments,
                };
                element = self.entry_read(tables, &rebased, &[], result_type, source_contents);
            }
            if let Some(element_term) = element {
                any_element_resolved = true;
                arms.push(Proposition::Conjunction(vec![
                    selector_eq,
                    Proposition::Equal(result_term.clone(), element_term),
                ]));
            } else {
                arms.push(selector_eq);
            }
        }
        if !any_element_resolved {
            return Ok(None);
        }
        Ok(Some(Proposition::Disjunction(arms)))
    }

    /// A read of scalar storage declared in a domain, such as an element of
    /// `[u8 in Mark; 4]`, yields a member of that domain, so the domain's
    /// predicate holds of the value read, whichever element a runtime index
    /// selects. structural_access.md: "A validated field read or
    /// selected-case payload copy instantiates that invariant on its fresh
    /// scalar snapshot".
    ///
    /// Formation's qualification check (`scalar_qualifications`) has already
    /// held each of these reads to its storage's declared domains and every
    /// write of that storage to the same domains, and a value enters a
    /// predicate domain only where its predicate was proved. A domain
    /// without a predicate adds nothing.
    pub(in crate::storage::places) fn scalar_domain_read_premises(
        &self,
        operation: &Operation,
    ) -> Checked<Vec<Proposition>> {
        use terminal_semantics::scalar_qualifications::{qualification_domains, scalar_domain};
        if !matches!(
            operation.kind,
            OperationKind::PrimitiveScalarRead { .. }
                | OperationKind::StructuralLeafCopy { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::ElementViewRead { .. }
                | OperationKind::ScalarStructuralField { .. }
                | OperationKind::AtomicAccess { .. }
        ) {
            return Ok(Vec::new());
        }
        let Some(result) = operation.result.scalar_ref() else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Operation(operation.id);
        let domains = qualification_domains(self.module, result.qualifications)
            .ok_or_else(|| self.foreign(concerns, "a read names an absent qualification set"))?;
        let all = &self.module.types.scalar_qualifications.domains;
        let mut premises = Vec::new();
        for id in domains {
            let closure = scalar_domain(self.module, *id)
                .and_then(|domain| domain.required_domain_closure(all))
                .ok_or_else(|| self.foreign(concerns, "a read names an absent domain"))?;
            for domain in closure {
                let Some(predicate) = &domain.predicate else {
                    continue;
                };
                let proposition = predicate
                    .proposition
                    .clone()
                    .remapped_value_ids(|_| result.id)
                    .map_err(|detail| self.foreign(concerns, detail))?;
                if !premises.contains(&proposition) {
                    premises.push(proposition);
                }
            }
        }
        Ok(premises)
    }

    /// Where the value `leaf` holds at `at` arrived from another machine:
    /// the place it arrived in, the length of the path above which that
    /// value began, and how far beneath it the current path is shared.
    /// `None` when this machine built what `leaf` holds, or the walk
    /// cannot tell.
    fn established_arrival(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        at: (BlockId, usize),
        selected_case: Option<StructuralCaseId>,
        concerns: Construct,
    ) -> Checked<Option<(Lineage, usize, usize)>> {
        self.established_arrival_with_snapshot(
            references,
            tables,
            leaf,
            at,
            selected_case,
            None,
            None,
            concerns,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn established_arrival_with_snapshot(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        (block, before): (BlockId, usize),
        selected_case: Option<StructuralCaseId>,
        snapshot: Option<(Reached, BoundaryDepth)>,
        pool: Option<&mut ReachingPool>,
        concerns: Construct,
    ) -> Checked<Option<(Lineage, usize, usize)>> {
        // Follow the storage to the value that was established. Named
        // contents retain their original path. With no single name, the
        // trace retains only the part of the current path established on
        // every arrival, inside the value supplied by another machine.
        // A dispatch copies the payload on its outgoing edge. The arm keeps
        // the scalar even when the local reference used to read it expires
        // on that edge. Trace its storage while the loan is still live.
        let (block, before) = if selected_case.is_some()
            && let Construct::Edge(edge) = concerns
        {
            self.graph.locate(ProgramPoint::Edge(edge))?
        } else {
            (block, before)
        };
        // `Observations::All` only differs from `Observations::Boundary` by
        // stopping at earlier read observations. When the snapshot walk already
        // returned a non-`Unknown` value that is NOT a read observation (e.g.
        // `StorageContent`, `Established`, `Zero`, `Extent`, or a non-read op
        // written by a store), `Observations::Boundary` produces the exact same
        // `(Reached, BoundaryDepth)` without a second reaching walk.
        let reused_snapshot = if selected_case.is_none()
            && let Some((snap_reached, snap_boundary)) = snapshot
        {
            match snap_reached {
                Reached::Unknown => None,
                Reached::Value(held) => {
                    let is_storage_content = matches!(
                        tables.values.get(held).map(|row| row.origin),
                        Some(ValueOrigin::StorageContent { .. })
                    );
                    if is_storage_content
                        || self.observation_block(tables, held, concerns)?.is_none()
                    {
                        Some((snap_reached, snap_boundary))
                    } else {
                        None
                    }
                }
                other @ (Reached::Established(_)
                | Reached::Case(_)
                | Reached::NamedCase { .. }
                | Reached::Input(_)
                | Reached::InputProjection(_)
                | Reached::ExcludedCase
                | Reached::Zero(_)
                | Reached::ErasedTerm(_)
                | Reached::Extent(_)
                | Reached::PackedLane { .. }
                | Reached::BytePredicate(_)
                | Reached::Unestablished
                | Reached::Cycle
                | Reached::PossiblyOpen
                | Reached::Open
                | Reached::Closed) => Some((other, snap_boundary)),
            }
        } else {
            None
        };
        let (reached, boundary) = if let Some(reused) = reused_snapshot {
            reused
        } else if let Some(pool) = pool {
            let mut budget =
                pool.checkout(self.graph.block_count(), self.boundaries.reaching_budget);
            budget.observations = Observations::Boundary;
            budget.selected_payload_case = selected_case;
            let reached = self.reaching(
                references,
                tables,
                Asked::Contents(leaf),
                (block, before),
                &mut budget,
                concerns,
            )?;
            let boundary = budget.boundary;
            pool.recycle(budget);
            (reached, boundary)
        } else {
            let mut budget = self.provenance_budget();
            budget.selected_payload_case = selected_case;
            let reached = self.reaching(
                references,
                tables,
                Asked::Contents(leaf),
                (block, before),
                &mut budget,
                concerns,
            )?;
            (reached, budget.boundary)
        };
        let shared = match boundary {
            BoundaryDepth::Established(depth) => Some(depth),
            BoundaryDepth::Cycle | BoundaryDepth::Local => None,
        };
        Ok(match reached {
            Reached::Established(depth) => leaf
                .segments
                .len()
                .checked_sub(depth)
                .map(|start| (leaf.clone(), start, depth)),
            Reached::Unknown => shared.and_then(|depth| {
                leaf.segments
                    .len()
                    .checked_sub(depth)
                    .map(|start| (leaf.clone(), start, depth))
            }),
            Reached::Value(held) => {
                match tables.values.checked(held, self.machine, concerns)?.origin {
                    ValueOrigin::StorageContent { place, after } => {
                        let arrived = lineage(self.machine, &tables.places, place)?;
                        let start = match after {
                            None if matches!(
                                self.root_kind(arrived.root, concerns)?,
                                StructuralPlaceKind::Parameter { .. }
                            ) =>
                            {
                                Some(0)
                            }
                            None => None,
                            Some(call) => Some(
                                self.call_content_boundary(tables, call, &arrived, concerns)?
                                    .segments
                                    .len(),
                            ),
                        };
                        start
                            .zip(shared)
                            .map(|(start, shared)| (arrived, start, shared))
                    }
                    ValueOrigin::MachineParameter { .. }
                    | ValueOrigin::MachineResult
                    | ValueOrigin::BlockParameter { .. }
                    | ValueOrigin::Operation(_)
                    | ValueOrigin::StorageCase { .. } => None,
                }
            }
            Reached::Case(_)
            | Reached::NamedCase { .. }
            | Reached::Input(_)
            | Reached::InputProjection(_)
            | Reached::ExcludedCase
            | Reached::Zero(_)
            | Reached::ErasedTerm(_)
            | Reached::Extent(_)
            | Reached::PackedLane { .. }
            | Reached::BytePredicate(_)
            | Reached::Unestablished
            | Reached::Cycle
            | Reached::PossiblyOpen
            | Reached::Open
            | Reached::Closed => None,
        })
    }

    /// What one scalar observation of `leaf` learns from the types of the
    /// storage it lies in: each `requires` clause of a data type the leaf
    /// lies in, stated on the observed value `observed`, with every name of
    /// the clause read at the point `at` (a block and a position in it, as
    /// `Graph::locate` orders points). structural_access.md: "A validated
    /// field read or selected-case payload copy instantiates that invariant
    /// on its fresh scalar snapshot; other fields and unselected cases
    /// provide no premise. The snapshot survives later writes".
    ///
    /// A clause is stated only when both hold.
    ///
    /// - What the leaf holds arrived, on every path, inside a value another
    ///   machine established: a formal's entry content, however it was
    ///   copied since, or a leaf of the root a call returned. The clause
    ///   must belong to a type inside that value, on the path from its
    ///   root to the leaf. dependent_values.md: "no
    ///   consumption sees the value outside its required domain", and a
    ///   call and a return each consume the value they pass. A leaf this
    ///   machine wrote gets no premise here: its `DataDomain` obligation
    ///   proved the clause of the written value where it was written, and
    ///   the read equation names that value, so a store that broke the
    ///   clause can never lend it to a later read.
    /// - The clause names that one leaf and no other. A clause that relates
    ///   it to a sibling cannot be stated on one read's value; it is known
    ///   instead of the values the record arrived with
    ///   (`Storage::entry_type_premises`), which the read equation reaches
    ///   while no store intervenes. A case
    ///   the clause tests must be established at `at` by structure, on the
    ///   place the observation goes through (a copy of what arrived, or
    ///   the place it arrived in): by a construction, a dominating true
    ///   edge of a membership test, or the dispatch edge that entered the
    ///   block.
    ///
    /// A clause that cannot be stated is no premise; nothing is assumed in
    /// its place. A clause that structure alone decides adds nothing and is
    /// left out.
    pub(in crate::storage::places) fn premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        observed: (ValueId, ScalarType, Option<StructuralCaseId>),
        at: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Vec<Proposition>> {
        self.premises_with_snapshot(references, tables, leaf, observed, at, None, None, concerns)
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::storage::places) fn premises_with_snapshot(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        observed: (ValueId, ScalarType, Option<StructuralCaseId>),
        at: (BlockId, usize),
        snapshot: Option<(Reached, BoundaryDepth)>,
        pool: Option<&mut ReachingPool>,
        concerns: Construct,
    ) -> Checked<Vec<Proposition>> {
        let (block, before) = at;
        let (observed, scalar_type, selected_case) = observed;
        if !self.plan.has_type_clauses_or_domains && selected_case.is_none() {
            return Ok(Vec::new());
        }
        let Some((arrived, start, shared)) = self.established_arrival_with_snapshot(
            references,
            tables,
            leaf,
            at,
            selected_case,
            snapshot,
            pool,
            concerns,
        )?
        else {
            return Ok(Vec::new());
        };
        let (has_whole_quals, has_projected_quals, has_subtree_clauses) =
            self.root_may_have_clauses_or_domains(arrived.root, concerns)?;
        if !has_whole_quals && !has_projected_quals && !has_subtree_clauses {
            return Ok(Vec::new());
        }
        let mut premises = Vec::new();
        for length in (start..arrived.segments.len()).rev() {
            let owner = Lineage {
                root: arrived.root,
                segments: arrived.segments[..length].to_vec(),
            };
            let Shape::Typed(structural_type) = self.shape(&owner, concerns)? else {
                continue;
            };
            let check_direct = self.plan.type_clauses.has_direct(structural_type);
            let check_domain =
                (has_whole_quals && length == 0) || (has_projected_quals && length > 0);
            if !check_direct && !check_domain {
                continue;
            }
            // The same value of that type as the observation reaches it: the
            // prefix of `leaf` as far above it as `owner` is above `arrived`
            // (a copy keeps the path beneath the place it copies). Which
            // case it holds is asked of this place, because a dispatch or a
            // test on the copy establishes it there, and the root the value
            // arrived in may have been written since. A type above the
            // observed storage has no such place.
            let beneath = arrived.segments.len() - length;
            let selected = (beneath <= shared)
                .then(|| leaf.segments.len().checked_sub(beneath))
                .flatten()
                .map(|kept| Lineage {
                    root: leaf.root,
                    segments: leaf.segments[..kept].to_vec(),
                });
            for clause in if check_direct {
                self.clauses_of(structural_type, concerns)?
            } else {
                &[][..]
            } {
                let mut bindings = Observed {
                    held: Held {
                        point: None,
                        storage: self,
                        references,
                        tables,
                        place: &owner,
                        block,
                        up_to: before,
                        concerns,
                        recast_bounds: None,
                    },
                    selected: selected.as_ref(),
                    leaf: &arrived,
                    result: ScalarTerm::value(observed, scalar_type),
                    scalar_type,
                };
                match crate::substitute_observed_premise(clause, &mut bindings) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push(premise),
                    Err(crate::Unbound::Unproved(_)) => {}
                    Err(unbound) => return Err(unbound.refusal(self.machine, concerns)),
                }
            }
            for predicate in if check_domain {
                self.declared_domain_predicates(&owner, structural_type, concerns)?
            } else {
                Vec::new()
            } {
                let mut bindings = Observed {
                    held: Held {
                        point: None,
                        storage: self,
                        references,
                        tables,
                        place: &owner,
                        block,
                        up_to: before,
                        concerns,
                        recast_bounds: None,
                    },
                    selected: selected.as_ref(),
                    leaf: &arrived,
                    result: ScalarTerm::value(observed, scalar_type),
                    scalar_type,
                };
                let mut adapted = super::super::establishment::SubjectBindings {
                    subject: predicate.subject,
                    inner: &mut bindings,
                };
                match crate::substitute_observed_premise(&predicate.proposition, &mut adapted) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push(premise),
                    Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                    Err(crate::Unbound::Refused(refused)) => return Err(refused),
                }
            }
        }
        Ok(premises)
    }

    /// The payload parameters a dispatch binds, one per payload field of
    /// each edge: the edge, the parameter of its arm's block and the
    /// payload leaf it is bound from. Empty for any other terminator.
    pub(crate) fn bound_payloads(&self, block: &Block) -> Checked<Vec<BoundPayload<'a>>> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = &block.terminator
        else {
            return Ok(Vec::new());
        };
        let concerns = Construct::Block(block.id);
        let subject = self.stored_at(*source, path, concerns)?;
        let mut bound = Vec::new();
        for edge in cases {
            let target = self.block(edge.target)?;
            for (position, field) in edge.payload_fields.iter().enumerate() {
                let parameter = target.parameters.get(position).ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "a payload field has no parameter in its arm's block",
                    )
                })?;
                let mut leaf = subject.clone();
                leaf.segments.push(Segment::Case(edge.case));
                leaf.segments.push(Segment::Field(*field));
                bound.push(BoundPayload {
                    edge: edge.edge,
                    case: edge.case,
                    target: edge.target,
                    leaf,
                    parameter,
                });
            }
        }
        Ok(bound)
    }

    /// Combines excluded dispatch cases (`Reached::Case`) and boundary case-name
    /// bindings (`Reached::NamedCase`) in a single `Asked::Case` reaching walk.
    pub(crate) fn dispatch_case_facts_reusing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
        pool: &mut ReachingPool,
    ) -> Checked<(Vec<(EdgeId, StructuralCaseId)>, Vec<(EdgeId, Proposition)>)> {
        let Terminator::StructuralCase {
            source,
            path,
            cases,
        } = &block.terminator
        else {
            return Ok((Vec::new(), Vec::new()));
        };
        let concerns = Construct::Block(block.id);
        let subject = self.stored_at(*source, path, concerns)?;
        if subject
            .segments
            .iter()
            .any(|part| matches!(part, Segment::RuntimeIndex { .. }))
        {
            return Ok((Vec::new(), Vec::new()));
        }
        let mut budget = pool.checkout(self.graph.block_count(), self.boundaries.reaching_budget);
        let reached = self.reaching(
            references,
            tables,
            Asked::Case(&subject, None),
            (block.id, usize::MAX),
            &mut budget,
            concerns,
        )?;
        pool.recycle(budget);
        match reached {
            Reached::Case(selected) => {
                let excluded = cases
                    .iter()
                    .filter(|edge| edge.case != selected)
                    .map(|edge| (edge.edge, selected))
                    .collect();
                Ok((excluded, Vec::new()))
            }
            Reached::NamedCase { place, after } => {
                let names = match after {
                    None => self.boundaries.entry_cases.as_slice(),
                    Some(call) => self.boundaries.call_case_values(index(call.get())),
                };
                let case_names = cases
                    .iter()
                    .filter_map(|edge| {
                        case_name(names, place, edge.case).map(|name| {
                            (
                                edge.edge,
                                Proposition::Equal(
                                    ScalarTerm::value(
                                        name,
                                        ScalarType::BooleanBits(
                                            semantic_vocabulary::BooleanWidth::BYTE,
                                        ),
                                    ),
                                    ScalarTerm::Boolean(true),
                                ),
                            )
                        })
                    })
                    .collect();
                Ok((Vec::new(), case_names))
            }
            Reached::Input(_)
            | Reached::InputProjection(_)
            | Reached::Cycle
            | Reached::Value(_)
            | Reached::ErasedTerm(_)
            | Reached::Zero(_)
            | Reached::Extent(_)
            | Reached::PackedLane { .. }
            | Reached::BytePredicate(_)
            | Reached::ExcludedCase
            | Reached::Established(_)
            | Reached::Unknown
            | Reached::Unestablished
            | Reached::Open
            | Reached::PossiblyOpen
            | Reached::Closed => Ok((Vec::new(), Vec::new())),
        }
    }

    pub(crate) fn payload_equations_for_reusing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
        bound_payloads: &[BoundPayload<'a>],
        pool: &mut ReachingPool,
    ) -> Checked<Vec<(EdgeId, Proposition)>> {
        let concerns = Construct::Block(block.id);
        let mut equations = Vec::new();
        for bound in bound_payloads {
            let mut budget =
                pool.checkout(self.graph.block_count(), self.boundaries.reaching_budget);
            budget.observations = Observations::All;
            let reached = self.reaching(
                references,
                tables,
                Asked::Contents(&bound.leaf),
                (block.id, usize::MAX),
                &mut budget,
                concerns,
            )?;
            pool.recycle(budget);
            let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)?
            else {
                continue;
            };
            if held_type != bound.parameter.scalar_type {
                return Err(self.foreign(
                    concerns,
                    "a payload holds a value of another type than its parameter",
                ));
            }
            if matches!(held_type, ScalarType::Callable(_)) {
                continue;
            }
            equations.push((
                bound.edge,
                Proposition::Equal(
                    ScalarTerm::value(bound.parameter.id, bound.parameter.scalar_type),
                    held,
                ),
            ));
        }
        Ok(equations)
    }

    /// What a dispatch's payload parameters learn from the types of the
    /// storage they are bound from: the clauses a payload read at the head
    /// of the arm's block would take (`Storage::premises`), stated on the
    /// parameter. structural_access.md: "A validated field read or
    /// selected-case payload copy instantiates that invariant on its fresh
    /// scalar snapshot". Trace the storage at dispatch, before edge cleanup.
    /// Test clauses at the arm entry, where all incoming edges must agree
    /// on the selected case.
    pub(crate) fn payload_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
    ) -> Checked<Vec<(EdgeId, Lineage, Proposition)>> {
        let bound_payloads = self.bound_payloads(block)?;
        self.payload_premises_for(references, tables, block, &bound_payloads)
    }

    pub(crate) fn payload_premises_for(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        block: &Block,
        bound_payloads: &[BoundPayload<'a>],
    ) -> Checked<Vec<(EdgeId, Lineage, Proposition)>> {
        let mut premises = Vec::new();
        for bound in bound_payloads {
            for premise in self.premises(
                references,
                tables,
                &bound.leaf,
                (
                    bound.parameter.id,
                    bound.parameter.scalar_type,
                    Some(bound.case),
                ),
                (bound.target, 0),
                Construct::Edge(bound.edge),
            )? {
                premises.push((bound.edge, bound.leaf.clone(), premise));
            }
        }
        // Selecting a sum case makes its structural payload fields active on
        // that edge, so their standing data-type and declared domain clauses
        // hold of the storage reached at the dispatch.
        if self.plan.has_type_clauses_or_domains
            && let Terminator::StructuralCase {
                source,
                path,
                cases,
            } = &block.terminator
        {
            let block_concerns = Construct::Block(block.id);
            let subject = self.stored_at(*source, path, block_concerns)?;
            if let Shape::Typed(sum_type) = self.shape(&subject, block_concerns)?
                && let Some(decl_cases) = self
                    .declaration(sum_type, block_concerns)?
                    .shape
                    .sum_cases()
            {
                let sum_clauses = if self.plan.type_clauses.has_direct(sum_type) {
                    self.clauses_of(sum_type, block_concerns)?
                } else {
                    &[][..]
                };
                let (_, has_projected_quals) =
                    self.root_qualifications_presence(subject.root, block_concerns)?;
                let mut clause_free_types = InlineBitset::new();
                let mut active_types: Vec<StructuralTypeId> = Vec::new();
                for edge in cases {
                    let Some(case_decl) = decl_cases.iter().find(|decl| decl.id == edge.case)
                    else {
                        continue;
                    };
                    let edge_concerns = Construct::Edge(edge.edge);
                    let mut payload_may_have_clauses =
                        has_projected_quals || !sum_clauses.is_empty();
                    if !payload_may_have_clauses {
                        for field in &case_decl.fields {
                            if field.relevance.is_erased() {
                                continue;
                            }
                            let has_field_clauses = match field.field_type {
                                StructuralFieldType::Structural(field_ty) => {
                                    if !self.plan.type_clauses.has_subtree(field_ty) {
                                        false
                                    } else {
                                        self.direct_fields_may_have_clauses(
                                            field_ty,
                                            edge_concerns,
                                            &mut active_types,
                                            &mut clause_free_types,
                                        )?
                                    }
                                }
                                StructuralFieldType::Scalar(_)
                                | StructuralFieldType::Atomic(_)
                                | StructuralFieldType::AtomicBoundedInteger(_)
                                | StructuralFieldType::BoundedInteger(_)
                                | StructuralFieldType::RefinedScalar(_)
                                | StructuralFieldType::IeeeFloat(_)
                                | StructuralFieldType::ByteSequence(_)
                                | StructuralFieldType::PredicateByteSequence { .. }
                                | StructuralFieldType::Erased { .. } => false,
                            };
                            if has_field_clauses {
                                payload_may_have_clauses = true;
                                break;
                            }
                        }
                    }
                    if !payload_may_have_clauses {
                        continue;
                    }
                    // These clauses hold of the payload only when the subject
                    // arrived established from another machine. A value this
                    // machine built proved them where it was built, and the
                    // payload's read equation already names those values.
                    if self
                        .established_arrival(
                            references,
                            tables,
                            &subject,
                            (edge.target, 0),
                            Some(edge.case),
                            edge_concerns,
                        )?
                        .is_none()
                    {
                        continue;
                    }
                    // Bind couplings to the arm's simultaneous observations. Recording the
                    // subject makes this dispatch consume any open invariant window
                    // before its edge can use the resulting premise.
                    let mut bindings = DispatchPayloads {
                        edge,
                        parameters: &self.block(edge.target)?.parameters,
                    };
                    for clause in sum_clauses {
                        match crate::substitute_observed_premise(clause, &mut bindings) {
                            Ok(Proposition::Truth | Proposition::Falsehood) => {}
                            Ok(premise) => premises.push((edge.edge, subject.clone(), premise)),
                            Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                            Err(crate::Unbound::Refused(refused)) => return Err(refused),
                        }
                    }
                    let mut field_place = subject.clone();
                    field_place.segments.push(Segment::Case(edge.case));
                    let mut field_ctx = PayloadFieldPremiseContext {
                        references,
                        tables,
                        block_id: block.id,
                        edge_id: edge.edge,
                        edge_concerns,
                        has_projected_quals,
                    };
                    let mut field_scratch = PayloadFieldPremiseScratch {
                        active_types: &mut active_types,
                        clause_free_types: &mut clause_free_types,
                        premises: &mut premises,
                    };
                    for field in &case_decl.fields {
                        if field.relevance.is_erased() {
                            continue;
                        }
                        if let StructuralFieldType::Structural(field_ty) = field.field_type
                            && (has_projected_quals || self.plan.type_clauses.has_subtree(field_ty))
                        {
                            field_place.segments.push(Segment::Field(field.id));
                            self.collect_payload_field_premises(
                                &mut field_ctx,
                                &mut field_place,
                                field_ty,
                                &mut field_scratch,
                            )?;
                            field_place.segments.pop();
                        }
                    }
                }
            }
        }
        // A one-field clause of the sum reaches the payload both ways.
        if premises.len() <= 8 {
            let mut unique: Vec<(EdgeId, Lineage, Proposition)> =
                Vec::with_capacity(premises.len());
            for row in premises {
                if !unique
                    .iter()
                    .any(|(edge, _, premise)| *edge == row.0 && *premise == row.2)
                {
                    unique.push(row);
                }
            }
            Ok(unique)
        } else {
            let mut order: Vec<usize> = (0..premises.len()).collect();
            order.sort_by(|&left, &right| {
                (premises[left].0, &premises[left].2)
                    .cmp(&(premises[right].0, &premises[right].2))
                    .then_with(|| left.cmp(&right))
            });
            let mut keep = vec![true; premises.len()];
            for pair in order.windows(2) {
                let first = pair[0];
                let second = pair[1];
                if premises[first].0 == premises[second].0
                    && premises[first].2 == premises[second].2
                {
                    keep[second] = false;
                }
            }
            let mut unique = Vec::with_capacity(premises.len());
            for (row_index, row) in premises.into_iter().enumerate() {
                if keep[row_index] {
                    unique.push(row);
                }
            }
            Ok(unique)
        }
    }

    fn direct_fields_may_have_clauses(
        &self,
        structural_type: StructuralTypeId,
        concerns: Construct,
        active_types: &mut Vec<StructuralTypeId>,
        clause_free_types: &mut InlineBitset,
    ) -> Checked<bool> {
        let type_slot = usize::try_from(structural_type.get() - 1).unwrap_or(usize::MAX);
        if clause_free_types.contains(type_slot) || active_types.contains(&structural_type) {
            return Ok(false);
        }
        if !self.clauses_of(structural_type, concerns)?.is_empty() {
            return Ok(true);
        }
        active_types.push(structural_type);
        let mut found = false;
        let mut hit_cycle = false;
        if let Some(fields) = self
            .declaration(structural_type, concerns)?
            .shape
            .direct_fields()
        {
            for field in fields {
                if field.relevance.is_erased() {
                    continue;
                }
                if let StructuralFieldType::Structural(nested) = field.field_type {
                    if active_types.contains(&nested) {
                        hit_cycle = true;
                        continue;
                    }
                    if self.direct_fields_may_have_clauses(
                        nested,
                        concerns,
                        active_types,
                        clause_free_types,
                    )? {
                        found = true;
                        break;
                    }
                }
            }
        }
        active_types.pop();
        if !found && !hit_cycle && type_slot != usize::MAX {
            clause_free_types.insert(type_slot);
        }
        Ok(found)
    }

    fn collect_payload_field_premises(
        &self,
        context: &mut PayloadFieldPremiseContext<'_, 'a>,
        owner: &mut Lineage,
        data: StructuralTypeId,
        scratch: &mut PayloadFieldPremiseScratch<'_>,
    ) -> Checked<()> {
        let type_slot = usize::try_from(data.get() - 1).unwrap_or(usize::MAX);
        if scratch.active_types.contains(&data)
            || (!context.has_projected_quals && scratch.clause_free_types.contains(type_slot))
        {
            return Ok(());
        }
        scratch.active_types.push(data);
        if self.plan.type_clauses.has_direct(data) {
            for clause in self.clauses_of(data, context.edge_concerns)? {
                let mut held = Held {
                    point: None,
                    storage: self,
                    references: context.references,
                    tables: context.tables,
                    place: owner,
                    block: context.block_id,
                    up_to: usize::MAX,
                    concerns: context.edge_concerns,
                    recast_bounds: None,
                };
                match crate::substitute(clause, &mut held) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => scratch
                        .premises
                        .push((context.edge_id, owner.clone(), premise)),
                    Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                    Err(crate::Unbound::Refused(refused)) => {
                        scratch.active_types.pop();
                        return Err(refused);
                    }
                }
            }
        }
        if context.has_projected_quals {
            for predicate in self.declared_domain_predicates(owner, data, context.edge_concerns)? {
                let mut held = Held {
                    point: None,
                    storage: self,
                    references: context.references,
                    tables: context.tables,
                    place: owner,
                    block: context.block_id,
                    up_to: usize::MAX,
                    concerns: context.edge_concerns,
                    recast_bounds: None,
                };
                let mut adapted = super::super::establishment::SubjectBindings {
                    subject: predicate.subject,
                    inner: &mut held,
                };
                match crate::substitute(&predicate.proposition, &mut adapted) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => scratch
                        .premises
                        .push((context.edge_id, owner.clone(), premise)),
                    Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                    Err(crate::Unbound::Refused(refused)) => {
                        scratch.active_types.pop();
                        return Err(refused);
                    }
                }
            }
        }
        if let Some(fields) = self
            .declaration(data, context.edge_concerns)?
            .shape
            .direct_fields()
        {
            for field in fields {
                if field.relevance.is_erased() {
                    continue;
                }
                if let StructuralFieldType::Structural(nested) = field.field_type
                    && (context.has_projected_quals || self.plan.type_clauses.has_subtree(nested))
                {
                    owner.segments.push(Segment::Field(field.id));
                    let result =
                        self.collect_payload_field_premises(context, owner, nested, scratch);
                    owner.segments.pop();
                    result?;
                }
            }
        }
        scratch.active_types.pop();
        Ok(())
    }

    fn scalar_representation_view_read_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        leaf: &Lineage,
        result_id: ValueId,
        result_type: ScalarType,
        point: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Option<Proposition>> {
        if let Some(at) = self.descriptor_position(point)
            && self
                .provider_referent(references, leaf, at, concerns)?
                .is_some()
        {
            return Ok(None);
        }
        let backing = self.backing(references, leaf, point.0, point.1, concerns)?;
        let Some(single) = backing.single_place() else {
            return Ok(None);
        };
        let Some((
            Segment::RepresentationView {
                stored_scalar: Some(stored_scalar),
                ..
            },
            prefix,
        )) = single.segments.split_last()
        else {
            // Symmetrically, when reading the underlying 8-bit integer leaf
            // after a write or mutable call through a `@mutable bool` view,
            // relate the read byte to the written Boolean (or `{0, 1}`).
            let begin = self.log.partition_point(|row| row.block < point.0);
            let end = self.log.partition_point(|row| row.block <= point.0);
            let Some(row) = self.log[begin..end].iter().rev().find(|row| {
                row.position <= point.1
                    && crate::places::overlap(&self.field_overlaps, &row.backing, &backing)
            }) else {
                return Ok(None);
            };
            let Some(written) = row.backing.single_place() else {
                return Ok(None);
            };
            let Some((
                Segment::RepresentationView {
                    structural_type,
                    stored_scalar: Some(stored_scalar),
                },
                prefix,
            )) = written.segments.split_last()
            else {
                return Ok(None);
            };
            if written.root != single.root
                || prefix != single.segments.as_slice()
                || *stored_scalar != result_type
                || self.declaration(*structural_type, concerns)?.shape
                    != StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ))
            {
                return Ok(None);
            }
            let Some(terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { integer }) =
                terminal_semantics::ScalarRepresentationViewPair::classify(
                    *stored_scalar,
                    ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                )
            else {
                return Ok(None);
            };
            let zero = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 0)
                .map_err(|_| self.foreign(concerns, "boolean byte view has no zero carrier"))?;
            let one = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 1)
                .map_err(|_| self.foreign(concerns, "boolean byte view has no unit carrier"))?;
            let int_term = ScalarTerm::value(result_id, result_type);
            let zero_term = ScalarTerm::Integer {
                scalar_type: integer,
                value: zero,
            };
            let one_term = ScalarTerm::Integer {
                scalar_type: integer,
                value: one,
            };
            return match row.stored {
                Stored::Value(value) => {
                    let stored_type = tables
                        .values
                        .checked(value, self.machine, concerns)?
                        .scalar_type;
                    if stored_type
                        != ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                    {
                        return Ok(None);
                    }
                    let bool_term = ScalarTerm::value(
                        value,
                        ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                    );
                    let is_zero = Proposition::Equal(int_term.clone(), zero_term.clone());
                    let is_one = Proposition::Equal(int_term.clone(), one_term.clone());
                    let is_false =
                        Proposition::Equal(bool_term.clone(), ScalarTerm::Boolean(false));
                    let is_true = Proposition::Equal(bool_term, ScalarTerm::Boolean(true));
                    Ok(Some(Proposition::Conjunction(vec![
                        Proposition::LessOrEqual(zero_term, int_term.clone()),
                        Proposition::LessOrEqual(int_term, one_term),
                        Proposition::Implication {
                            premise: Box::new(is_one.clone()),
                            conclusion: Box::new(is_true.clone()),
                        },
                        Proposition::Implication {
                            premise: Box::new(is_zero.clone()),
                            conclusion: Box::new(is_false.clone()),
                        },
                        Proposition::Implication {
                            premise: Box::new(is_true),
                            conclusion: Box::new(is_one),
                        },
                        Proposition::Implication {
                            premise: Box::new(is_false),
                            conclusion: Box::new(is_zero),
                        },
                    ])))
                }
                Stored::MayChange(_) | Stored::Established | Stored::IdentityTransfer(_) => {
                    Ok(Some(Proposition::Conjunction(vec![
                        Proposition::LessOrEqual(zero_term, int_term.clone()),
                        Proposition::LessOrEqual(int_term, one_term),
                    ])))
                }
                Stored::Vacated
                | Stored::ErasedScalar(_)
                | Stored::Moved(_)
                | Stored::Case(_)
                | Stored::Zeroed
                | Stored::ViewPayload
                | Stored::UnknownPayloadWrite { .. } => Ok(None),
            };
        };
        if let (ScalarType::Integer(from), ScalarType::Integer(to)) = (*stored_scalar, result_type)
            && from != to
            && !from.is_address()
            && !to.is_address()
            && from.bits().is_some()
            && from.bits() == to.bits()
        {
            // An equal-width integer view reads the held value itself
            // whenever that value fits the view's carrier.
            let underlying = Lineage {
                root: single.root,
                segments: prefix.to_vec(),
            };
            let mut budget = self.snapshot_budget();
            let reached = self.reaching(
                references,
                tables,
                Asked::Contents(&underlying),
                point,
                &mut budget,
                concerns,
            )?;
            let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)?
            else {
                return Ok(None);
            };
            if held_type != *stored_scalar {
                return Ok(None);
            }
            let cast = ScalarTerm::IntegerExactCast {
                source_type: from,
                target_type: to,
                operand: Box::new(held),
            };
            let Ok(Some(goal)) = terminal_semantics::CanonicalScalarGoal::for_term(&cast) else {
                return Ok(None);
            };
            let Ok(fits) = goal.kernel_proposition() else {
                return Ok(None);
            };
            let equal = Proposition::Equal(ScalarTerm::value(result_id, result_type), cast);
            return Ok(Some(Proposition::Disjunction(vec![
                Proposition::Conjunction(vec![fits.clone(), equal]),
                Proposition::Implication {
                    premise: Box::new(fits),
                    conclusion: Box::new(Proposition::Falsehood),
                },
            ])));
        }
        let Some(pair) =
            terminal_semantics::ScalarRepresentationViewPair::classify(*stored_scalar, result_type)
        else {
            return Ok(None);
        };
        let integer = match pair {
            terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { integer }
            | terminal_semantics::ScalarRepresentationViewPair::BooleanByte { integer } => integer,
            terminal_semantics::ScalarRepresentationViewPair::FloatBits { format, integer }
            | terminal_semantics::ScalarRepresentationViewPair::BitsFloat { integer, format } => {
                return self.float_bits_view_read_equation(
                    references,
                    tables,
                    single.root,
                    prefix,
                    *stored_scalar,
                    (format, integer),
                    ScalarTerm::value(result_id, result_type),
                    point,
                    concerns,
                );
            }
        };
        let underlying = Lineage {
            root: single.root,
            segments: prefix.to_vec(),
        };
        let mut budget = self.snapshot_budget();
        let reached = self.reaching(
            references,
            tables,
            Asked::Contents(&underlying),
            point,
            &mut budget,
            concerns,
        )?;
        let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)? else {
            return Ok(None);
        };
        if held_type != *stored_scalar {
            return Ok(None);
        }
        let observed = ScalarTerm::value(result_id, result_type);
        let (bool_term, int_term, reads_byte) = match pair {
            terminal_semantics::ScalarRepresentationViewPair::ByteBoolean { .. } => {
                (observed, held, true)
            }
            terminal_semantics::ScalarRepresentationViewPair::BooleanByte { .. } => {
                (held, observed, false)
            }
            terminal_semantics::ScalarRepresentationViewPair::FloatBits { .. }
            | terminal_semantics::ScalarRepresentationViewPair::BitsFloat { .. } => {
                return Ok(None);
            }
        };
        let zero = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 0)
            .map_err(|_| self.foreign(concerns, "boolean byte view has no zero carrier"))?;
        let is_zero = Proposition::Equal(
            int_term.clone(),
            ScalarTerm::Integer {
                scalar_type: integer,
                value: zero,
            },
        );
        // Observing a byte tests all its bits. Only the opposite direction
        // encodes a logical Boolean as exactly 0 or 1.
        let true_bits = if reads_byte {
            Proposition::Implication {
                premise: Box::new(is_zero.clone()),
                conclusion: Box::new(Proposition::Falsehood),
            }
        } else {
            let one = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 1)
                .map_err(|_| self.foreign(concerns, "boolean byte view has no unit carrier"))?;
            Proposition::Equal(
                int_term,
                ScalarTerm::Integer {
                    scalar_type: integer,
                    value: one,
                },
            )
        };
        let is_false = Proposition::Equal(bool_term.clone(), ScalarTerm::Boolean(false));
        let is_true = Proposition::Equal(bool_term, ScalarTerm::Boolean(true));
        Ok(Some(Proposition::Conjunction(vec![
            Proposition::Implication {
                premise: Box::new(true_bits.clone()),
                conclusion: Box::new(is_true.clone()),
            },
            Proposition::Implication {
                premise: Box::new(is_zero.clone()),
                conclusion: Box::new(is_false.clone()),
            },
            Proposition::Implication {
                premise: Box::new(is_true),
                conclusion: Box::new(true_bits),
            },
            Proposition::Implication {
                premise: Box::new(is_false),
                conclusion: Box::new(is_zero),
            },
        ])))
    }

    /// A same-width view between a float and an unsigned integer reads the
    /// stored representation unchanged (recasts.md): the bits the float
    /// presents are the integer. Reading `@value as @u32` over a stored
    /// `f32` gives `read == bits(stored)`; reading `@bits as @f32` over a
    /// stored `u32` gives `bits(read) == stored`. A signed integer view
    /// reads the same bits as a two's complement value, which this
    /// equation does not state, so it gets none.
    fn float_bits_view_read_equation(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        root: PlaceId,
        prefix: &[Segment],
        stored_scalar: ScalarType,
        (format, integer): (
            semantic_vocabulary::IeeeFloatFormat,
            semantic_vocabulary::IntegerType,
        ),
        observed: ScalarTerm,
        point: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Option<Proposition>> {
        if integer != format.bits_type() {
            return Ok(None);
        }
        let underlying = Lineage {
            root,
            segments: prefix.to_vec(),
        };
        let mut budget = self.snapshot_budget();
        let reached = self.reaching(
            references,
            tables,
            Asked::Contents(&underlying),
            point,
            &mut budget,
            concerns,
        )?;
        let Some((held, held_type)) = self.reached_scalar_term(tables, reached, concerns)? else {
            return Ok(None);
        };
        if held_type != stored_scalar {
            return Ok(None);
        }
        let (float, bits) = if stored_scalar == ScalarType::IeeeFloat(format) {
            (held, observed)
        } else {
            (observed, held)
        };
        let presented = ScalarTerm::ieee_float_bits(format, float)
            .map_err(|_| self.foreign(concerns, "a float bits view reads another format"))?;
        Ok(Some(Proposition::Equal(bits, presented)))
    }

    /// An unrestricted shared Boolean view can observe any byte. Mutable
    /// loans still need the canonical range because a call can leave its
    /// backing unchanged and the handback rules assume a canonical byte.
    pub(crate) fn proof_gated_boolean_view_goals(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<
        Vec<(
            ProgramPoint,
            terminal_check_tables::ExactPlaceId,
            OperationId,
            Option<Proposition>,
        )>,
    > {
        let mut goals = Vec::new();
        for block in &self.lowered.blocks {
            for (before, operation) in block.operations.iter().enumerate() {
                let OperationKind::EstablishReference {
                    source,
                    storage: Some(storage),
                } = &operation.kind
                else {
                    continue;
                };
                let Some(result) = operation.result.structural() else {
                    continue;
                };
                let Some(stored_scalar) = terminal_semantics::is_proof_gated_boolean_view(
                    self.module,
                    result.structural_type,
                    storage.stored_scalar,
                ) else {
                    continue;
                };
                let concerns = Construct::Operation(operation.id);
                if matches!(
                    self.declaration(result.structural_type, concerns)?.shape,
                    StructuralTypeShape::Reference {
                        access: StructuralAccess::SharedBorrow,
                        ..
                    }
                ) {
                    continue;
                }
                let created_at = match before.checked_sub(1) {
                    Some(previous) => ProgramPoint::AfterOperation(block.operations[previous].id),
                    None => ProgramPoint::BlockEntry(block.id),
                };
                let leaf = self.argument(source, concerns)?;
                let captured = self.interned(tables, &leaf, concerns)?.ok_or_else(|| {
                    self.foreign(concerns, "reference formation has no captured place row")
                })?;
                let ScalarType::Integer(integer) = stored_scalar else {
                    goals.push((created_at, captured, operation.id, None));
                    continue;
                };
                let mut budget = self.snapshot_budget();
                let reached = self.reaching(
                    references,
                    tables,
                    Asked::Contents(&leaf),
                    (block.id, before),
                    &mut budget,
                    concerns,
                )?;
                let Some((held, held_type)) =
                    self.reached_scalar_term(tables, reached, concerns)?
                else {
                    goals.push((created_at, captured, operation.id, None));
                    continue;
                };
                if held_type != stored_scalar {
                    goals.push((created_at, captured, operation.id, None));
                    continue;
                }
                let zero = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 0)
                    .map_err(|_| self.foreign(concerns, "boolean byte view has no zero carrier"))?;
                let one = semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 1)
                    .map_err(|_| self.foreign(concerns, "boolean byte view has no unit carrier"))?;
                let goal = Proposition::Conjunction(vec![
                    Proposition::LessOrEqual(
                        ScalarTerm::Integer {
                            scalar_type: integer,
                            value: zero,
                        },
                        held.clone(),
                    ),
                    Proposition::LessOrEqual(
                        held,
                        ScalarTerm::Integer {
                            scalar_type: integer,
                            value: one,
                        },
                    ),
                ]);
                goals.push((created_at, captured, operation.id, Some(goal)));
            }
        }
        Ok(goals)
    }
}
