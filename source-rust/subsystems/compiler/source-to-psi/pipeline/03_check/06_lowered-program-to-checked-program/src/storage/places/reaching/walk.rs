// Backward CFG reaching-walk driver: builds the equation graph over stores,
// observations, block-parameter transfers, and cleanup arrivals, then solves
// the fixpoint and applies entry fallbacks.

use super::super::*;

impl<'a> Storage<'a> {
    pub(in crate::storage::places) fn reaching(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        (block, up_to): (BlockId, usize),
        trace: &mut Reaching,
        concerns: Construct,
    ) -> Checked<Reached> {
        self.reaching_with_solved(
            references,
            tables,
            asked,
            (block, up_to),
            trace,
            None,
            concerns,
        )
    }

    pub(in crate::storage::places) fn reaching_with_solved(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        (block, up_to): (BlockId, usize),
        trace: &mut Reaching,
        mut solved_init: Option<&mut SolvedInitialization>,
        concerns: Construct,
    ) -> Checked<Reached> {
        if let Asked::Window { backing, by, .. } = asked
            && self.window_handed_off(&backing.place, by, (block, up_to), trace.used, concerns)?
        {
            return Ok(Reached::Closed);
        }
        let start_remaining = trace.remaining;
        trace.min_remaining = start_remaining;
        if !self.cleanup_writes.is_empty()
            || matches!(trace.used, Some(ProgramPoint::BeforeCleanup { .. }))
            || trace.observations != Observations::None
            || trace.partial_write_depth > 0
            || !matches!(asked, Asked::Contents(_))
        {
            trace.context_dependent = true;
        }
        let root = self.reaching_supply_with_solved(
            references,
            tables,
            asked,
            block,
            up_to,
            trace,
            solved_init.as_deref_mut(),
            concerns,
        )?;
        let (source, depth) = match root {
            Supply::Direct(reached) => {
                trace.boundary = match reached {
                    Reached::Cycle => BoundaryDepth::Cycle,
                    Reached::Established(depth)
                        if trace.initialization == Initialization::NotAsked =>
                    {
                        BoundaryDepth::Established(depth)
                    }
                    Reached::Input(_)
                    | Reached::InputProjection(_)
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
                    | Reached::Closed => BoundaryDepth::Local,
                };
                let normalized = if trace.initialization != Initialization::NotAsked {
                    reached.without_identity()
                } else {
                    reached
                };
                return Ok(match normalized {
                    Reached::Cycle if matches!(asked, Asked::Window { .. }) => Reached::Unknown,
                    Reached::Cycle => Reached::Unestablished,
                    reached @ Reached::Input(_)
                    | reached @ Reached::InputProjection(_)
                    | reached @ Reached::Value(_)
                    | reached @ Reached::ErasedTerm(_)
                    | reached @ Reached::Zero(_)
                    | reached @ Reached::Extent(_)
                    | reached @ Reached::PackedLane { .. }
                    | reached @ Reached::BytePredicate(_)
                    | reached @ Reached::Case(_)
                    | reached @ Reached::ExcludedCase
                    | reached @ Reached::Established(_)
                    | reached @ Reached::NamedCase { .. }
                    | reached @ Reached::Unknown
                    | reached @ Reached::Unestablished
                    | reached @ Reached::Open
                    | reached @ Reached::PossiblyOpen
                    | reached @ Reached::Closed => reached,
                });
            }
            Supply::Boundary { value, depth } => {
                if trace.initialization != Initialization::NotAsked {
                    trace.boundary = BoundaryDepth::Local;
                    return Ok(Reached::Unknown);
                }
                trace.boundary = BoundaryDepth::Established(depth);
                return Ok(Reached::Value(value));
            }
            Supply::Transfer { source, depth, .. } => (source, depth),
        };
        for equation in &mut trace.equations {
            // Entry crossings discovered anywhere in the query retire reads
            // from an earlier iteration, even if we saw the read first.
            if let Reached::Value(value) = equation.seed
                && let Some(owner) = self.observation_block(tables, value, concerns)?
                && trace.crossed_entries.is_crossed(index(owner.get()))
            {
                equation.seed = Reached::Unknown;
                equation.seed_boundary = BoundaryDepth::Local;
            }
        }
        let mut solved = trace.solve(source);
        for position in (0..trace.fallbacks.len()).rev() {
            let fallback = trace.fallbacks[position];
            let arrival = match trace.equations[fallback.upstream].direct {
                Reached::Unknown | Reached::Established(_) => Reached::Value(fallback.value),
                Reached::Extent(producer) | Reached::PackedLane { producer, .. }
                    if !self.current_extent(producer, trace)? =>
                {
                    Reached::Value(fallback.value)
                }
                other @ Reached::Input(_)
                | other @ Reached::InputProjection(_)
                | other @ Reached::Cycle
                | other @ Reached::Value(_)
                | other @ Reached::ErasedTerm(_)
                | other @ Reached::Zero(_)
                | other @ Reached::Extent(_)
                | other @ Reached::PackedLane { .. }
                | other @ Reached::BytePredicate(_)
                | other @ Reached::Case(_)
                | other @ Reached::ExcludedCase
                | other @ Reached::NamedCase { .. }
                | other @ Reached::Unestablished
                | other @ Reached::Open
                | other @ Reached::PossiblyOpen
                | other @ Reached::Closed => other,
            };
            trace.equations[fallback.destination].seed =
                trace.equations[fallback.destination].seed.merge(arrival);
            trace.equations[fallback.destination].seed_boundary = trace.equations
                [fallback.destination]
                .seed_boundary
                .merge(trace.equations[fallback.upstream].boundary);
            solved = trace.solve(source);
        }
        if let Some(solved_table) = solved_init
            && trace.initialization != Initialization::NotAsked
            && !trace.context_dependent
            && trace.fallbacks.is_empty()
            && trace.selector_entries.is_empty()
        {
            let max_depth = start_remaining.saturating_sub(trace.min_remaining);
            for &(_, ref key, address) in trace.keys.entries() {
                if key.window.is_none() {
                    solved_table.record(
                        trace.initialization,
                        key.point,
                        &key.place,
                        key.query,
                        trace.equations[address].direct,
                        max_depth,
                    );
                }
            }
        }
        trace.boundary = trace.equations[source].boundary.within(depth);
        // A branch may discover a selector's re-entry after another branch
        // already used its store. Retire that query's identity after the
        // complete walk, rather than depending on predecessor visit order.
        if trace
            .selector_entries
            .iter()
            .any(|owner| !trace.crossed_entries.is_uncrossed(index(owner.get())))
        {
            solved = solved.without_identity();
            trace.boundary = BoundaryDepth::Local;
        }
        Ok(match solved.within(depth) {
            Reached::Cycle if matches!(asked, Asked::Window { .. }) => Reached::Unknown,
            Reached::Cycle => Reached::Unestablished,
            reached @ Reached::Input(_)
            | reached @ Reached::InputProjection(_)
            | reached @ Reached::Value(_)
            | reached @ Reached::ErasedTerm(_)
            | reached @ Reached::Zero(_)
            | reached @ Reached::Extent(_)
            | reached @ Reached::PackedLane { .. }
            | reached @ Reached::BytePredicate(_)
            | reached @ Reached::Case(_)
            | reached @ Reached::ExcludedCase
            | reached @ Reached::Established(_)
            | reached @ Reached::NamedCase { .. }
            | reached @ Reached::Unknown
            | reached @ Reached::Unestablished
            | reached @ Reached::Open
            | reached @ Reached::PossiblyOpen
            | reached @ Reached::Closed => reached,
        })
    }

    fn entry_parameter_supply(
        &self,
        tables: &MachineTables,
        leaf: &Lineage,
        budget: &Reaching,
        concerns: Construct,
    ) -> Checked<Supply> {
        let depth = leaf.segments.len();
        if budget.observations == Observations::WholeInput && depth == 0 {
            Ok(Supply::Direct(Reached::Input(leaf.root)))
        } else if budget.observations == Observations::WholeInput
            && let Some(exact) = self.interned(tables, leaf, concerns)?
        {
            Ok(Supply::Direct(Reached::InputProjection(exact)))
        } else if budget.observations == Observations::None {
            Ok(Supply::Direct(Reached::Established(depth)))
        } else {
            Ok(self
                .interned(tables, leaf, concerns)?
                .and_then(|place| self.boundaries.entry.get(index(place.get())).copied())
                .flatten()
                .map_or(Supply::Direct(Reached::Established(depth)), |value| {
                    Supply::Boundary { value, depth }
                }))
        }
    }

    // The caller has authenticated the provider reference. A scalar write or
    // read names one leaf. A mutable call argument may cover a whole ordinary
    // record if every leaf is an independent provider scalar cell.
    pub(in crate::storage::places) fn provider_scalar_contents(
        &self,
        place: &Lineage,
        concerns: Construct,
        whole_record: bool,
    ) -> Checked<bool> {
        let mut in_referent = !place.segments.contains(&Segment::Referent)
            && self.is_borrowed_arrival(place.root, concerns)?;
        let shape = self.shape_with(place.root, &place.segments, concerns, |shape, segment| {
            if *segment == Segment::Referent {
                in_referent = true;
                return Ok(true);
            }
            if !in_referent {
                return Ok(true);
            }
            let Shape::Typed(owner) = shape else {
                return Ok(false);
            };
            let declaration = self.declaration(*owner, concerns)?;
            if declaration.quotient_carrier.is_some() {
                return Ok(false);
            }
            Ok(matches!(
                (&declaration.shape, segment),
                (StructuralTypeShape::Record { .. }, Segment::Field(_))
                    | (
                        StructuralTypeShape::FixedArray { .. },
                        Segment::FixedIndex(_) | Segment::RuntimeIndex { .. },
                    )
            ))
        })?;
        let Some(shape) = shape else {
            return Ok(false);
        };
        match shape {
            Shape::Scalar(scalar) => Ok(provider_value_scalar(scalar)),
            Shape::Atomic(cell) => Ok(cell.is_supported()
                && cell.bounds().is_none()
                && provider_value_scalar(cell.scalar_type())),
            Shape::Typed(owner) => {
                let mut visited = InlineBitset::new();
                let mut plain = InlineBitset::new();
                self.provider_value_type(owner, concerns, whole_record, &mut visited, &mut plain)
            }
            Shape::ArrayWindow { .. } | Shape::View | Shape::Payload(_) => Ok(false),
        }
    }

    pub(in crate::storage::places) fn provider_value_type(
        &self,
        owner: StructuralTypeId,
        concerns: Construct,
        whole_record: bool,
        visited: &mut InlineBitset,
        plain: &mut InlineBitset,
    ) -> Checked<bool> {
        let declaration = self.declaration(owner, concerns)?;
        if declaration.quotient_carrier.is_some() {
            return Ok(false);
        }
        if let StructuralTypeShape::PrimitiveScalar(scalar) = declaration.shape {
            return Ok(provider_value_scalar(scalar));
        }
        if let StructuralTypeShape::AtomicCell(cell) = declaration.shape {
            return Ok(cell.is_supported()
                && cell.bounds().is_none()
                && provider_value_scalar(cell.scalar_type()));
        }
        if !matches!(
            declaration.shape,
            StructuralTypeShape::Record { .. } | StructuralTypeShape::FixedArray { .. }
        ) {
            return Ok(false);
        }
        // Lending plain affine data never copies its owner. A linear claim
        // or executable cleanup still needs the ordinary storage account.
        if !whole_record
            || declaration.multiplicity == terminal_psi::StructuralMultiplicity::Linear
            || declaration.owns_linear_claim
            || declaration.nominal_cleanup.is_some()
            || !declaration.requires.is_empty()
        {
            return Ok(false);
        }
        let slot = index(owner.get());
        if !visited.insert(slot) {
            return Ok(plain.contains(slot));
        }
        // An inline cycle has no finite set of scalar fields (plain bit stays 0).
        match &declaration.shape {
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    if field.relevance.is_erased() {
                        return Ok(false);
                    }
                    match field.field_type {
                        StructuralFieldType::Scalar(scalar) if provider_value_scalar(scalar) => {}
                        StructuralFieldType::Atomic(scalar)
                            if semantic_vocabulary::AtomicCellType::from_scalar(scalar)
                                .is_some_and(|cell| {
                                    cell.is_supported() && cell.bounds().is_none()
                                })
                                && provider_value_scalar(scalar) => {}
                        StructuralFieldType::IeeeFloat(format)
                            if provider_value_scalar(ScalarType::IeeeFloat(format)) => {}
                        StructuralFieldType::Structural(nested)
                            if self
                                .provider_value_type(nested, concerns, true, visited, plain)? => {}
                        StructuralFieldType::Scalar(_)
                        | StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::IeeeFloat(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Structural(_)
                        | StructuralFieldType::Erased { .. } => return Ok(false),
                    }
                }
            }
            StructuralTypeShape::FixedArray { element, .. } => {
                if !self.provider_value_type(*element, concerns, true, visited, plain)? {
                    return Ok(false);
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Ok(false),
        }
        plain.insert(slot);
        Ok(true)
    }

    pub(in crate::storage::places) fn initialized_native_contents(
        &self,
        mut owner: StructuralTypeId,
        tail: &[Segment],
        concerns: Construct,
        stored_reference: impl FnOnce() -> bool,
    ) -> Checked<bool> {
        for (position, step) in tail.iter().enumerate() {
            let declaration = self.declaration(owner, concerns)?;
            if declaration.quotient_carrier.is_some() {
                return Ok(false);
            }
            let Some(next_owner) = (match (&declaration.shape, step) {
                (StructuralTypeShape::Record { fields, .. }, Segment::Field(id)) => {
                    let Some(field) = fields
                        .iter()
                        .find(|field| field.id == *id && !field.relevance.is_erased())
                    else {
                        return Ok(false);
                    };
                    match field.field_type {
                        StructuralFieldType::Scalar(_) | StructuralFieldType::IeeeFloat(_) => {
                            return Ok(position + 1 == tail.len());
                        }
                        StructuralFieldType::Structural(nested) => Some(nested),
                        StructuralFieldType::Atomic(_)
                        | StructuralFieldType::AtomicBoundedInteger(_)
                        | StructuralFieldType::BoundedInteger(_)
                        | StructuralFieldType::RefinedScalar(_)
                        | StructuralFieldType::ByteSequence(_)
                        | StructuralFieldType::PredicateByteSequence { .. }
                        | StructuralFieldType::Erased { .. } => return Ok(false),
                    }
                }
                (
                    StructuralTypeShape::FixedArray { element, .. },
                    Segment::FixedIndex(_) | Segment::RuntimeIndex { .. },
                ) => Some(*element),
                _ => None,
            }) else {
                return Ok(false);
            };
            owner = next_owner;
        }
        let declaration = self.declaration(owner, concerns)?;
        Ok(declaration.quotient_carrier.is_none()
            && match declaration.shape {
                StructuralTypeShape::PrimitiveScalar(_) => true,
                StructuralTypeShape::Reference {
                    access: StructuralAccess::SharedBorrow,
                    ..
                } => stored_reference(),
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => false,
            })
    }

    fn has_provider_call_boundary(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        original: &Lineage,
        at: (BlockId, u32),
        budget: &Reaching,
        concerns: Construct,
    ) -> Checked<bool> {
        if budget.observations == Observations::None {
            return Ok(false);
        }
        Ok(self
            .native_referent_backing(references, original, at, concerns)?
            .and_then(|backed| {
                let (formation_machine, producer_op, formation_place) =
                    backed.single_exact_access_formation()?;
                if formation_machine != self.machine {
                    return None;
                }
                let exact = self.interned(tables, formation_place, concerns).ok()??;
                let values = self.boundaries.call_values(index(producer_op.get()));
                values
                    .binary_search_by_key(&exact, |(place, _)| *place)
                    .ok()
            })
            .is_some())
    }

    pub(in crate::storage::places) fn reaching_supply_with_solved(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        block: BlockId,
        up_to: usize,
        budget: &mut Reaching,
        solved_init: Option<&mut SolvedInitialization>,
        concerns: Construct,
    ) -> Checked<Supply> {
        let original = asked.place();
        // Formation supplies the initialized scalar leaves of T. A stored
        // reference also requires its own current backing at this read.
        let external_split = if let Some(crossing) = original
            .segments
            .iter()
            .rposition(|step| *step == Segment::Referent)
        {
            Some((Some(crossing), &original.segments[crossing + 1..]))
        } else if self.is_borrowed_arrival(original.root, concerns)? {
            Some((None, original.segments.as_slice()))
        } else {
            None
        };
        if matches!(asked, Asked::Contents(_))
            && let Some((crossing, tail)) = external_split
            && matches!(
                budget.used,
                None | Some(ProgramPoint::BlockEntry(_) | ProgramPoint::AfterOperation(_))
            )
            && (up_to != usize::MAX || budget.used.is_some())
            && let Some(at) = self.descriptor_position((block, up_to))
            && let Some((referent, terminal_psi::reading_borrow_pair_pattern!(), source)) =
                self.external_referent(references, original, at, concerns)?
        {
            let established = match source {
                loans::ExternalReferent::Native => {
                    self.initialized_native_contents(referent, tail, concerns, || {
                        original
                            .descriptor_location()
                            .and_then(|cell| {
                                references.symbolic_source_origins(self.machine, at, &cell)
                            })
                            .is_some_and(|origins| !origins.is_empty())
                    })?
                }
                loans::ExternalReferent::Provider if tail.is_empty() => {
                    let declaration = self.declaration(referent, concerns)?;
                    declaration.quotient_carrier.is_none()
                        && match declaration.shape {
                            StructuralTypeShape::PrimitiveScalar(scalar) => {
                                provider_value_scalar(scalar)
                                    || terminal_semantics::reference_storage_byte_width(scalar)
                                        .is_some()
                            }
                            StructuralTypeShape::AtomicCell(cell) => {
                                cell.is_supported()
                                    && cell.bounds().is_none()
                                    && (provider_value_scalar(cell.scalar_type())
                                        || terminal_semantics::reference_storage_byte_width(
                                            cell.scalar_type(),
                                        )
                                        .is_some())
                            }
                            StructuralTypeShape::FixedArray { .. }
                                if matches!(budget.initialization, Initialization::WholeArray) =>
                            {
                                let mut visited = InlineBitset::new();
                                let mut plain = InlineBitset::new();
                                self.provider_value_type(
                                    referent,
                                    concerns,
                                    true,
                                    &mut visited,
                                    &mut plain,
                                )?
                            }
                            StructuralTypeShape::Opaque
                            | StructuralTypeShape::BorrowingOpaque { .. }
                            | StructuralTypeShape::Reference { .. }
                            | StructuralTypeShape::ByteSequence(_)
                            | StructuralTypeShape::ElementView { .. }
                            | StructuralTypeShape::Record { .. }
                            | StructuralTypeShape::FixedArray { .. }
                            | StructuralTypeShape::Sum { .. }
                            | StructuralTypeShape::Mixed { .. }
                            | StructuralTypeShape::TargetSum { .. }
                            | StructuralTypeShape::TypeParameter => false,
                        }
                }
                loans::ExternalReferent::Provider => {
                    !crossing.is_some_and(|crossing| {
                        original.segments[..crossing]
                            .iter()
                            .any(|step| !matches!(step, Segment::Field(_)))
                    }) && tail.iter().all(|step| {
                        matches!(
                            step,
                            Segment::Field(_)
                                | Segment::FixedIndex(_)
                                | Segment::RuntimeIndex { .. }
                        )
                    }) && self.provider_scalar_contents(
                        original,
                        concerns,
                        matches!(budget.initialization, Initialization::WholeArray),
                    )?
                }
            };
            if established
                && !(budget.initialization == Initialization::NotAsked
                    && matches!(source, loans::ExternalReferent::Provider)
                    && self.has_provider_call_boundary(
                        references, tables, original, at, budget, concerns,
                    )?)
            {
                let address = budget.add_equation();
                budget.add_supply(
                    address,
                    Supply::Direct(Reached::Established(tail.len() + 1)),
                );
                return Ok(Supply::transfer(address));
            }
        }
        // A provider permission names no caller address, so a value observed
        // through it is fresh: no earlier write reaches it. When the provider
        // boundary explicitly published a postcondition snapshot (`call_values`)
        // for this exact leaf (such as an `[erased]` value-index field on an
        // `Each::borrow_one*` referent), let the ordinary walk supply that
        // boundary value while still respecting any intervening writes.
        if matches!(asked, Asked::Contents(_))
            && external_split.is_some()
            && let Some(at) = self.descriptor_position((block, up_to))
            && matches!(
                self.external_referent(references, original, at, concerns)?,
                Some((
                    _,
                    terminal_psi::reading_borrow_pair_pattern!(),
                    loans::ExternalReferent::Provider
                ))
            )
            && !self
                .has_provider_call_boundary(references, tables, original, at, budget, concerns)?
        {
            let address = budget.add_equation();
            budget.add_supply(address, Supply::Direct(Reached::Unknown));
            return Ok(Supply::transfer(address));
        }
        if matches!(external_split, Some((Some(_), _))) {
            budget.context_dependent = true;
        }
        let resolved = match asked {
            // Windows follow their captured storage, even after the original
            // descriptor has expired. Looking up that name again can either
            // lose the debt or redirect it to a different referent.
            Asked::Window { backing, .. } => {
                budget.context_dependent = true;
                return self.reaching_backing_supply_with_solved(
                    references,
                    tables,
                    asked,
                    backing,
                    (block, up_to),
                    0,
                    budget,
                    solved_init,
                    concerns,
                );
            }
            Asked::Contents(_) | Asked::Case(..) => {
                let cleanup = budget.used.and_then(|point| match point {
                    ProgramPoint::BeforeCleanup {
                        edge,
                        action_ordinal,
                    } => Some((point, edge, action_ordinal)),
                    ProgramPoint::BlockEntry(_)
                    | ProgramPoint::AfterOperation(_)
                    | ProgramPoint::Edge(_)
                    | ProgramPoint::AfterCleanup { .. } => None,
                });
                let forwarded_view_element = matches!(
                    original.segments.first(),
                    Some(Segment::FixedIndex(_) | Segment::RuntimeIndex { .. })
                ) && matches!(
                    self.root_kind(original.root, concerns)?,
                    StructuralPlaceKind::BlockParameter { .. }
                );
                if let Some((point, edge, ordinal)) = cleanup
                    && self.graph.locate(point)? == (block, up_to)
                {
                    budget.context_dependent = true;
                    self.cleanup_backing(references, original, edge, ordinal, concerns)?
                } else if external_split.is_none() && !forwarded_view_element {
                    let query = match asked {
                        Asked::Contents(_) => QueryKind::Contents,
                        Asked::Case(_, excluded) => QueryKind::Case(excluded),
                        Asked::Window { .. } => unreachable!(),
                    };
                    let key_hash = match budget.keys.lookup((block, up_to), original, query, None) {
                        Ok(address) => return Ok(Supply::transfer(address)),
                        Err(key_hash) => key_hash,
                    };
                    let has_runtime_index = original
                        .segments
                        .iter()
                        .any(|segment| matches!(segment, Segment::RuntimeIndex { .. }));
                    if has_runtime_index {
                        budget.context_dependent = true;
                    } else if let Some(solved_table) = solved_init.as_deref()
                        && budget.initialization != Initialization::NotAsked
                        && self.cleanup_writes.is_empty()
                        && budget.partial_write_depth == 0
                        && !matches!(budget.used, Some(ProgramPoint::BeforeCleanup { .. }))
                        && matches!(asked, Asked::Contents(_))
                        && let Ok((reached, recorded_depth)) = solved_table.lookup(
                            budget.initialization,
                            (block, up_to),
                            original,
                            query,
                        )
                        && recorded_depth < budget.remaining
                    {
                        budget.record_remaining(budget.remaining - recorded_depth);
                        return Ok(Supply::Direct(reached));
                    }
                    if let Asked::Contents(leaf) = asked
                        && !self.cleanup_written_roots.contains(index(leaf.root.get()))
                        && budget.observations != Observations::All
                        && !matches!(budget.used, Some(ProgramPoint::BeforeCleanup { .. }))
                        && !self.written_roots.contains(index(leaf.root.get()))
                        && matches!(
                            self.root_kind(leaf.root, concerns)?,
                            StructuralPlaceKind::Parameter { .. }
                        )
                        && self.graph.dominated_by_entry(block)?
                        && (budget.initialization != Initialization::NotAsked
                            || self.graph.predecessors(self.graph.entry())?.is_empty())
                    {
                        let remaining_after = budget.remaining.checked_sub(1).ok_or_else(|| {
                            self.unsupported(concerns, "a chain of copies does not end")
                        })?;
                        budget.record_remaining(remaining_after);
                        return self.entry_parameter_supply(tables, leaf, budget, concerns);
                    }
                    // A direct place resolves to itself without a window. The
                    // lookup above is already for the exact equation we need.
                    return budget.with_walk(|budget, scratch| {
                        self.walk_new_supply(
                            references,
                            tables,
                            asked,
                            scratch.direct.for_place(original),
                            (block, up_to),
                            usize::MAX,
                            Some((query, key_hash)),
                            budget,
                            solved_init,
                            concerns,
                            &mut scratch.walked,
                        )
                    });
                } else {
                    budget.context_dependent = true;
                    self.backing(references, original, block, up_to, concerns)?
                }
            }
        };
        // An incoming view's lender supplies its payload. An inline window
        // reads the captured array, which must still be initialized here.
        if matches!(asked, Asked::Contents(_))
            && resolved.place == *original
            && let Some(crossing) = original
                .segments
                .iter()
                .position(|segment| *segment == Segment::Referent)
            && let Some(sources) = resolved.captured_arguments()
        {
            let mut all_initialized = true;
            for (source, projection) in sources {
                if matches!(
                    self.root_kind(source, concerns)?,
                    StructuralPlaceKind::Parameter { .. }
                ) && matches!(
                    self.byte_shape(source, &[], concerns)?,
                    StructuralTypeShape::ElementView { .. }
                        | StructuralTypeShape::ByteSequence(
                            terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                        )
                ) {
                    continue;
                }
                let root = self.root_type(source, concerns)?;
                let Some(window) =
                    projection.captured_array_window(self.type_index, root, |(block, index)| {
                        self.block(block)
                            .is_ok_and(|block| (index as usize) < block.operations.len())
                    })
                else {
                    all_initialized = false;
                    break;
                };
                let array = self.stored_at(source, window.backing(), concerns)?;
                let mut contents = self.initialization_budget();
                contents.initialization = Initialization::WholeArray;
                contents.used = budget.used;
                contents.partial_write_depth = budget.partial_write_depth;
                if self.reaching(
                    references,
                    tables,
                    Asked::Contents(&array),
                    (block, up_to),
                    &mut contents,
                    concerns,
                )? == Reached::Unestablished
                {
                    all_initialized = false;
                    break;
                }
            }
            if all_initialized {
                let address = budget.add_equation();
                budget.add_supply(
                    address,
                    Supply::Direct(Reached::Established(original.segments.len() - crossing)),
                );
                return Ok(Supply::transfer(address));
            }
        }
        self.reaching_backing_supply_with_solved(
            references,
            tables,
            asked,
            &resolved,
            (block, up_to),
            0,
            budget,
            solved_init,
            concerns,
        )
    }

    /// A partial replacement can preserve an existing whole-array proof. It
    /// cannot establish the other elements. A transfer preserves availability
    /// only if every leaf it supplies was available immediately before it.
    pub(in crate::storage::places) fn partial_write_preserves_initialization(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        log_index: usize,
        trace: &mut Reaching,
        concerns: Construct,
    ) -> Checked<bool> {
        let row = &self.log[log_index];
        match &row.stored {
            Stored::Value(_)
            | Stored::ErasedScalar(_)
            | Stored::Zeroed
            | Stored::Established
            | Stored::IdentityTransfer(_)
            | Stored::Case(_) => Ok(true),
            Stored::Moved(source) => {
                let key = (log_index, trace.partial_write_depth);
                if let Some(&(_, preserved)) = trace
                    .partial_writes
                    .iter()
                    .find(|(existing, _)| *existing == key)
                {
                    return Ok(preserved);
                }
                let before = (row.block, row.position - 1);
                let missing = self.any_leaf(
                    source,
                    concerns,
                    references,
                    |references, whole| {
                        if trace.partial_write_depth >= 8 || !self.cleanup_writes.is_empty() {
                            return false;
                        }
                        let mut budget = self.initialization_budget();
                        budget.initialization = Initialization::WholeArray;
                        budget.partial_write_depth = trace.partial_write_depth + 1;
                        // Each subquery needs its own equations and selector history.
                        // Only the source checks at fixed log positions are shared.
                        budget.partial_writes = std::mem::take(&mut trace.partial_writes);
                        let result = self.reaching(
                            references,
                            tables,
                            Asked::Contents(whole),
                            before,
                            &mut budget,
                            concerns,
                        );
                        trace.partial_writes = budget.partial_writes;
                        result.is_ok_and(|reached| reached != Reached::Unestablished)
                    },
                    |references, leaf| {
                        let mut budget = self.initialization_budget();
                        Ok(self.reaching(
                            references,
                            tables,
                            Asked::Contents(leaf),
                            before,
                            &mut budget,
                            concerns,
                        )? == Reached::Unestablished)
                    },
                )?;
                if let Some((_, existing)) = trace
                    .partial_writes
                    .iter_mut()
                    .find(|(existing_key, _)| *existing_key == key)
                {
                    *existing = !missing;
                } else {
                    trace.partial_writes.push((key, !missing));
                }
                Ok(!missing)
            }
            Stored::Vacated
            | Stored::MayChange(_)
            | Stored::ViewPayload
            | Stored::UnknownPayloadWrite { .. } => Ok(false),
        }
    }

    pub(in crate::storage::places) fn reaching_backing_supply_with_solved(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        resolved: &Backing,
        (block, up_to): (BlockId, usize),
        rebase_depth: usize,
        budget: &mut Reaching,
        solved_init: Option<&mut SolvedInitialization>,
        concerns: Construct,
    ) -> Checked<Supply> {
        let original = asked.place();
        if resolved.single_place().is_none()
            || resolved.single_window().is_some()
            || resolved.captured_arguments().is_some()
            || resolved.place != *original
            || resolved
                .place
                .segments
                .iter()
                .any(|segment| matches!(segment, Segment::Referent | Segment::RuntimeIndex { .. }))
        {
            budget.context_dependent = true;
        }
        let asked = asked.at(&resolved.place);
        let query = match asked {
            Asked::Contents(_) => Some(QueryKind::Contents),
            Asked::Case(_, excluded) => Some(QueryKind::Case(excluded)),
            Asked::Window { .. } => None,
        };
        let projection = if original == &resolved.place {
            usize::MAX
        } else {
            rebase_depth
        };
        let key_miss = match query {
            Some(query) => match budget.keys.lookup(
                (block, up_to),
                &resolved.place,
                query,
                resolved.single_window(),
            ) {
                Ok(address) => return Ok(Supply::transfer(address).within(projection)),
                Err(key_hash) => Some((query, key_hash)),
            },
            None => None,
        };
        budget.with_walk(|budget, scratch| {
            self.walk_new_supply(
                references,
                tables,
                asked,
                resolved,
                (block, up_to),
                projection,
                key_miss,
                budget,
                solved_init,
                concerns,
                &mut scratch.walked,
            )
        })
    }

    fn walk_new_supply(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        asked: Asked<'_>,
        resolved: &Backing,
        (block, up_to): (BlockId, usize),
        projection: usize,
        key_miss: Option<(QueryKind, u64)>,
        budget: &mut Reaching,
        mut solved_init: Option<&mut SolvedInitialization>,
        concerns: Construct,
        walked: &mut InlineBitset,
    ) -> Checked<Supply> {
        let address = budget.add_equation();
        if budget.initialization == Initialization::WholeArray
            && resolved.single_place().is_none()
            && !resolved.supports_whole_storage_walk()
        {
            budget.add_supply(address, Supply::Direct(Reached::Unestablished));
            return Ok(Supply::transfer(address));
        }
        if let Some((query, key_hash)) = key_miss {
            budget.keys.insert_with_hash(
                key_hash,
                ReachingKey {
                    point: (block, up_to),
                    place: resolved.place.clone(),
                    query,
                    window: resolved.single_window().cloned().map(std::sync::Arc::new),
                },
                address,
            );
        }
        // A real cleanup epoch can end this observation before operation
        // stores do. Feed that result into the same equation graph so shared
        // copy traces and initialization still use the ordinary solver.
        if up_to >= self.block(block)?.operations.len()
            && let Some(point) = budget.used
            && let Some(changed) = self.cleanup_at_point(
                asked.observed_storage(budget.initialization),
                resolved,
                block,
                point,
            )?
        {
            budget.add_supply(address, Supply::Direct(changed));
            return Ok(Supply::transfer(address).within(projection));
        }
        // The limit still bounds walks whose projected source keeps changing.
        // Alternative arrivals start with the same remaining depth.
        let remaining = budget.remaining;
        let pending_mark = budget.pending_mark();
        let discovered = (|| {
            budget.remaining = budget
                .remaining
                .checked_sub(1)
                .ok_or_else(|| self.unsupported(concerns, "a chain of copies does not end"))?;
            budget.record_remaining(budget.remaining);
            if budget.used.is_none() {
                budget.used = Some(self.block_point(block, up_to)?);
            }
            if budget.origin_point.is_none() {
                budget.origin_point = Some((block, up_to));
            }
            // Each block is walked whole at most once, so a cycle ends the walk.
            // Pooled buffers avoid repeated spill/Vec allocations on deep chains.
            let block_count = self.graph.block_count();
            let use_block = block;
            // The queried leaf and its scalar selector definitions are fixed across
            // predecessors. Each block still checks its own reads and writes.
            let mut observation_key = None;
            let mut next = Some((block, address, up_to));
            while let Some((block, mut destination, up_to)) =
                next.take().or_else(|| budget.pop_pending(pending_mark))
            {
                // The last row in this block, at or before the point, that ends
                // the path: the latest position, and in one position the later
                // log entry. Scanning in reverse hits it first and stops.
                let mut last: Option<(usize, &Logged)> = None;
                let mut payload_call = None;
                for (index, row) in self.reaching_writes_rev(block, up_to, resolved) {
                    #[cfg(test)]
                    {
                        budget.scanned_rows += 1;
                    }
                    if row.backing.has_runtime_index() || row.backing.single_place().is_none() {
                        budget.context_dependent = true;
                    }
                    let effective = asked.observed_storage(budget.initialization);
                    let ended = effective.ended_by(self, resolved, row, &budget.crossed_entries)
                        || matches!(
                            effective,
                            Asked::Window { by, .. }
                                if !matches!(
                                    row.stored,
                                    Stored::Vacated
                                        | Stored::MayChange(_)
                                        | Stored::ViewPayload
                                        | Stored::UnknownPayloadWrite { .. }
                                ) && self.row_covers_window_at(
                                    row,
                                    resolved,
                                    by,
                                    &budget.crossed_entries,
                                )
                        );
                    // All inline leaves below this index see the same incoming
                    // view mutation. It invalidates values, but preserves an
                    // existing initialization proof. Look past both the payload
                    // effect and the call's matching descriptor establishment.
                    // Neither can fill a vacancy. Keep checking other writes,
                    // including any at this same operation.
                    // Apply this to the leaf fallback too. An unknown value
                    // from the call is not evidence of prior initialization.
                    if ended && budget.initialization != Initialization::NotAsked {
                        if matches!(row.stored, Stored::ViewPayload)
                            && row.backing.covers_whole_storage(resolved)
                            && let Some(view) = row.backing.single_place()
                        {
                            payload_call = Some((row.operation, view));
                            continue;
                        }
                        if matches!(row.stored, Stored::Established)
                            && let Some(view) = row.backing.single_place()
                            && payload_call == Some((row.operation, view))
                        {
                            continue;
                        }
                    }
                    if !ended
                        || budget.initialization == Initialization::WholeArray
                            && !row.backing.covers_whole_storage(resolved)
                            && {
                                if matches!(row.stored, Stored::Moved(_)) {
                                    budget.context_dependent = true;
                                }
                                self.partial_write_preserves_initialization(
                                    references, tables, index, budget, concerns,
                                )?
                            }
                        || self.call_preserves_extent(references, asked, row, concerns)?
                    {
                        continue;
                    }
                    last = Some((index, row));
                    break;
                }
                if budget.initialization == Initialization::NotAsked
                    && budget.observations == Observations::All
                    && let Asked::Contents(leaf) = asked
                    && let Some(observations) =
                        self.observations_of(block, tables, leaf, &mut observation_key)
                {
                    let end =
                        observations.partition_point(|observation| observation.position <= up_to);
                    if let Some(observation) = end.checked_sub(1).map(|last| &observations[last])
                        && !last.is_some_and(|(_, row)| row.position >= observation.position)
                        && !budget.crossed_entries.is_crossed(index(block.get()))
                        && self.read_is_current(observation, block, budget.used, concerns)?
                    {
                        budget.add_supply(
                            destination,
                            Supply::Direct(Reached::Value(observation.value)),
                        );
                        continue;
                    }
                }
                // A whole typed use ends initial establishment, even when it
                // only reads. A later write then owes restoration as a mutation.
                if let Asked::Window {
                    established_uses, ..
                } = asked
                {
                    let end = established_uses.partition_point(|point| *point <= (block, up_to));
                    if let Some(&(owner, position)) = established_uses[..end].last()
                        && owner == block
                        && !last.is_some_and(|(_, row)| row.position > position)
                    {
                        budget.add_supply(destination, Supply::Direct(Reached::Closed));
                        continue;
                    }
                }
                if budget.observations != Observations::None
                    && let Asked::Contents(leaf) = asked
                    && let Some((formation_machine, producer_op, formation_place)) =
                        resolved.single_exact_access_formation()
                    && formation_machine == self.machine
                    && let Ok((producer_block, producer_position)) =
                        self.graph.locate(ProgramPoint::AfterOperation(producer_op))
                    && producer_block == block
                    && producer_position <= up_to
                    && !matches!(
                        last,
                        Some((_, row))
                            if row.position > producer_position
                                || (row.position == producer_position
                                    && row.operation != producer_op)
                    )
                    && let Some(exact) = self.interned(tables, formation_place, concerns)?
                {
                    let values = self.boundaries.call_values(index(producer_op.get()));
                    if let Ok(found) = values.binary_search_by_key(&exact, |(place, _)| *place) {
                        budget.add_supply(
                            destination,
                            Supply::Boundary {
                                value: values[found].1,
                                depth: leaf.segments.len(),
                            },
                        );
                        continue;
                    }
                }
                if let Some((index, _)) = last {
                    let supply = self.supplied(
                        references,
                        tables,
                        index,
                        asked,
                        resolved,
                        budget,
                        solved_init.as_deref_mut(),
                        concerns,
                    )?;
                    budget.add_supply(destination, supply);
                    continue;
                }
                if budget.initialization == Initialization::NotAsked
                    && budget.observations == Observations::All
                    && let Asked::Contents(leaf) = asked
                    && !budget.crossed_entries.is_crossed(index(block.get()))
                    && let Some(entry) = self.observed_at_header(block, leaf, budget)
                    && self.graph.dominates(
                        ProgramPoint::BlockEntry(block),
                        budget.used.ok_or_else(|| {
                            self.foreign(concerns, "a storage trace has no use point")
                        })?,
                    )?
                {
                    // A header with a head contract or cycle cuts incoming
                    // facts except its head contract, which names the entry
                    // snapshot, so the snapshot is the value later proofs use.
                    if self.cuts_incoming_facts(block)? {
                        budget.add_supply(destination, Supply::Direct(Reached::Value(entry)));
                        continue;
                    }
                    // Elsewhere, walk incoming arrivals first so uninitialized
                    // paths, single upstream values and current slice
                    // endpoints survive; name the entry snapshot only when
                    // initialized arrivals share no upstream identity.
                    let upstream = budget.add_equation();
                    budget.fallbacks.push(EntryFallback {
                        upstream,
                        destination,
                        value: entry,
                    });
                    destination = upstream;
                }
                // An inexact returned reference keeps the carrier as its
                // query root. At entry that local has no value, but each
                // possible referent may come from a readable parameter.
                // Only check availability here, never a selected identity.
                let borrowed_leaf_at_entry = budget.initialization == Initialization::Leaf
                    && block == self.graph.entry()
                    && resolved.single_place().is_none()
                    && resolved.captured_arguments().is_some();
                if borrowed_leaf_at_entry
                    || (budget.initialization == Initialization::WholeArray
                        && resolved.single_place().is_none())
                {
                    let mut enters_block_parameter = false;
                    for root in resolved.region_roots() {
                        if let StructuralPlaceKind::BlockParameter { block: owner, .. } =
                            self.root_kind(root, concerns)?
                            && owner == block
                        {
                            enters_block_parameter = true;
                            break;
                        }
                    }
                    if enters_block_parameter {
                        budget.add_supply(destination, Supply::Direct(Reached::Unestablished));
                        continue;
                    }
                    if block == self.graph.entry() {
                        let mut any_root = false;
                        let mut all_readable_parameters = true;
                        for root in resolved.region_roots() {
                            any_root = true;
                            let readable_parameter =
                                matches!(
                                    self.root_kind(root, concerns)?,
                                    StructuralPlaceKind::Parameter { .. }
                                ) && !self.lowered.structural_parameters.iter().any(|parameter| {
                                    parameter.place == root
                                        && parameter.access
                                            == terminal_psi::StructuralAccess::WriteOnlyBorrow
                                });
                            if !readable_parameter {
                                all_readable_parameters = false;
                                break;
                            }
                        }
                        let supply = if any_root && all_readable_parameters {
                            Supply::Direct(Reached::Established(resolved.place.segments.len()))
                        } else {
                            Supply::Direct(Reached::Unestablished)
                        };
                        budget.add_supply(destination, supply);
                    }
                } else {
                    // A block formal is a new owner of the selected edge's actual
                    // value. Follow that exact region before the edge consumes it;
                    // do not invent initial contents or pick one predecessor's value.
                    if let StructuralPlaceKind::BlockParameter {
                        block: owner,
                        position,
                    } = self.root_kind(asked_root(asked), concerns)?
                        && owner == block
                    {
                        let target = self.block(block)?;
                        let position = usize::try_from(position).map_err(|_| {
                            self.foreign(concerns, "a block formal position exceeds usize")
                        })?;
                        let parameter =
                            target.structural_parameters.get(position).ok_or_else(|| {
                                self.foreign(concerns, "a block formal is outside its telescope")
                            })?;
                        if parameter.place != asked_root(asked)
                            || usize::try_from(parameter.position).ok() != Some(position)
                        {
                            return Err(self.foreign(concerns, "a block formal has another owner"));
                        }
                        // A transfer establishes a whole value, as a whole store
                        // closes any window on the destination. A window on its
                        // source is owed at the edge's ordinary consumption point.
                        if matches!(asked, Asked::Window { .. }) {
                            budget.add_supply(destination, Supply::Direct(Reached::Closed));
                            continue;
                        }
                        budget.crossed_entries.mark_crossed(index(block.get()));
                        self.visit_incoming_storage(
                            target,
                            position,
                            concerns,
                            |predecessor, actual| {
                                let beneath = &asked.place().segments;
                                let projected;
                                let source = if beneath.is_empty() {
                                    actual
                                } else {
                                    projected = actual.beneath(beneath);
                                    &projected
                                };
                                let asked = match asked {
                                    Asked::Contents(_) => Asked::Contents(source),
                                    Asked::Case(_, excluded) => Asked::Case(source, excluded),
                                    Asked::Window { .. } => {
                                        unreachable!("windows close at the binding")
                                    }
                                };
                                let supply = self
                                    .reaching_supply_with_solved(
                                        references,
                                        tables,
                                        asked,
                                        predecessor,
                                        usize::MAX,
                                        budget,
                                        solved_init.as_deref_mut(),
                                        concerns,
                                    )?
                                    .within(beneath.len());
                                budget.add_supply(destination, supply);
                                Ok(())
                            },
                        )?;
                        continue;
                    }
                    if block == self.graph.entry() {
                        let supply = match (asked, self.root_kind(asked_root(asked), concerns)?) {
                            // A path that never passed the opening write.
                            (Asked::Window { .. }, _) => Supply::Direct(Reached::Closed),
                            // A formal arrives with its declared type established.
                            // A selected field need not name one entry value,
                            // especially when its index changes in a ranked loop.
                            (Asked::Contents(leaf), StructuralPlaceKind::Parameter { .. }) => {
                                self.entry_parameter_supply(tables, leaf, budget, concerns)?
                            }
                            // A formal holds at entry the case its entry names
                            // stand for, and what the machine's own `requires`
                            // says of them is assumed there. Other storage
                            // holds nothing at entry; that it holds nothing is
                            // the contents question's answer to give.
                            (Asked::Case(sum, _), _) => Supply::Direct(self.named_case(
                                tables,
                                sum,
                                None,
                                &self.boundaries.entry_cases,
                                concerns,
                            )?),
                            (
                                Asked::Contents(_),
                                StructuralPlaceKind::BlockParameter { .. }
                                | StructuralPlaceKind::Result
                                | StructuralPlaceKind::OperationResult { .. }
                                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                                | StructuralPlaceKind::ProviderAttachment { .. }
                                | StructuralPlaceKind::TrivialAffineLocal { .. },
                            ) => Supply::Direct(Reached::Unestablished),
                        };
                        budget.add_supply(destination, supply);
                    }
                }
                budget.crossed_entries.mark_crossed(index(block.get()));
                let predecessors = self.graph.predecessors(block)?;
                for (position, predecessor) in predecessors.iter().enumerate() {
                    // A block that enters by two edges is listed twice; ask
                    // it once, at its first listing.
                    if predecessors[..position].contains(predecessor) {
                        continue;
                    }
                    if let Some(changed) = self.cleanup_arrival(
                        asked.observed_storage(budget.initialization),
                        resolved,
                        *predecessor,
                        block,
                    )? {
                        budget.add_supply(destination, Supply::Direct(changed));
                        continue;
                    }
                    if budget.use_case_edges
                        && let Asked::Case(_, excluded) = asked
                        && let Some(selected) = self.case_on_edge(
                            references,
                            tables,
                            resolved,
                            excluded,
                            (*predecessor, block),
                            use_block,
                            &budget.crossed_entries,
                            concerns,
                        )?
                    {
                        budget.add_supply(destination, Supply::Direct(selected));
                        continue;
                    }
                    let pred_slot = index(predecessor.get());
                    if pred_slot >= block_count {
                        return Err(self.foreign(
                            Construct::Block(*predecessor),
                            "an edge leaves a block past the end",
                        ));
                    }
                    if walked.insert(pred_slot) {
                        budget.push_pending((*predecessor, destination, usize::MAX));
                    }
                }
            }
            Ok(())
        })();
        budget.restore_pending(pending_mark);
        budget.remaining = remaining;
        discovered?;
        Ok(Supply::transfer(address).within(projection))
    }
}
