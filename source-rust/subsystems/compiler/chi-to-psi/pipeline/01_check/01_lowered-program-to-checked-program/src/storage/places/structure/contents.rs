// Authenticates logical entry and post-call storage snapshots and emits the data-clause and domain-predicate premises they establish.

use terminal_check_tables::values::ValueOrigin;

use super::super::*;

#[derive(Clone, Copy)]
struct FormalClauseOwnerScope {
    block: BlockId,
    has_whole_qualifications: bool,
    has_projected_qualifications: bool,
    concerns: Construct,
}

impl<'a> Storage<'a> {
    /// A byte formal's declared qualifications nominate destination facts.
    /// They become knowledge only through the join's ordinary checked
    /// arrivals, where the subject is replaced by each incoming actual.
    pub(crate) fn byte_arrival_predicates(
        &self,
        block: &terminal_psi::Block,
    ) -> Checked<Vec<Proposition>> {
        let mut predicates = Vec::new();
        let concerns = Construct::Block(block.id);
        for (position, formal) in block.structural_parameters.iter().enumerate() {
            if !terminal_psi::structural_access_covers(
                formal.access,
                terminal_psi::StructuralAccess::SharedBorrow,
            ) || !self
                .declaration(formal.structural_type, concerns)?
                .shape
                .is_shared_readable_byte_view()
            {
                continue;
            }
            if usize::try_from(formal.position).ok() != Some(position)
                || self.root_kind(formal.place, concerns)?
                    != (StructuralPlaceKind::BlockParameter {
                        block: block.id,
                        position: formal.position,
                    })
            {
                return Err(self.foreign(concerns, "a byte arrival has another structural owner"));
            }
            let Some(required) = terminal_semantics::byte_parameter_predicates(self.module, formal)
            else {
                // A non-primitive domain has no template in this theory.
                // Its ordinary contract obligations remain unchanged.
                continue;
            };
            let predicate = terminal_semantics::byte_predicate_requirement(
                required,
                terminal_psi::ByteSequencePredicateSet::EMPTY,
                formal.place,
                &[],
            );
            if predicate != Proposition::Truth {
                predicates.push(predicate);
            }
        }
        Ok(predicates)
    }

    /// The callee establishes only its result and the exact subtrees borrowed
    /// exclusively. A caller's enclosing record is outside that guarantee.
    pub(in crate::storage::places) fn call_content_boundary(
        &self,
        tables: &MachineTables,
        call: OperationId,
        leaf: &Lineage,
        concerns: Construct,
    ) -> Checked<Lineage> {
        let operation = self.operation(call, concerns)?;
        let inputs = crate::call_contracts::operation_inputs(operation)
            .ok_or_else(|| self.foreign(concerns, "a storage snapshot is not after a call"))?;
        let formals = match inputs.callee {
            terminal_check_tables::edges::Callee::Declared(callee) => self
                .module
                .invocation_structural_parameters(callee, inputs.required_contract)
                .ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "a storage snapshot's callee has no structural telescope",
                    )
                })?,
            terminal_check_tables::edges::Callee::Selected { callable } => {
                &inputs
                    .selected_contract(self.module, tables, callable)
                    .map_err(|detail| self.foreign(concerns, detail))?
                    .structural_parameters
            }
        };
        let arguments = inputs.structural_arguments;
        if formals.len() != arguments.len() {
            return Err(self.foreign(
                concerns,
                "a storage snapshot's call has another structural arity",
            ));
        }
        if let Some(result) = operation.result.as_structural()
            && result.place == leaf.root
            && matches!(self.root_kind(leaf.root, concerns)?, StructuralPlaceKind::OperationResult { producer, structural_type }
                if producer == call && structural_type == result.structural_type)
        {
            return Ok(Lineage {
                root: leaf.root,
                segments: Vec::new(),
            });
        }
        let mut found = None;
        for (formal, actual) in formals.iter().zip(arguments) {
            if !matches!(
                actual.access,
                terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow
            ) {
                continue;
            }
            let captured = self.argument(actual, concerns)?;
            if captured.root != leaf.root || !leaf.segments.starts_with(&captured.segments) {
                continue;
            }
            if actual.access != formal.access {
                return Err(self.foreign(
                    concerns,
                    "a returned storage snapshot has another formal access",
                ));
            }
            let matches_type = match self.shape(&captured, concerns)? {
                Shape::Typed(actual_type) => {
                    terminal_semantics::borrowed_referent_presentation(
                        self.type_index,
                        actual_type,
                        formal.structural_type,
                    ) == Some(terminal_semantics::BorrowedReferentPresentation::Unchanged)
                        || self.byte_array_presentation(actual, formal, concerns)?
                        || self.nominal_calls.iter().any(|row| {
                            row.caller == self.machine
                                && row.site == terminal_psi::CallSite::Operation(call)
                                && row.actual == actual_type
                                && row.expected == formal.structural_type
                        })
                }
                Shape::Scalar(actual) => {
                    matches!(self.declaration(formal.structural_type, concerns)?.shape,
                    StructuralTypeShape::PrimitiveScalar(declared) if declared == actual)
                }
                Shape::Atomic(actual) => {
                    self.declaration(formal.structural_type, concerns)?.shape
                        == StructuralTypeShape::AtomicCell(actual)
                }
                Shape::View | Shape::ArrayWindow { .. } | Shape::Payload(_) => false,
            };
            if !matches_type {
                return Err(self.foreign(
                    concerns,
                    "a returned storage snapshot has another formal type",
                ));
            }
            if found.replace(captured).is_some() {
                return Err(self.foreign(
                    concerns,
                    "a returned storage snapshot has overlapping call owners",
                ));
            }
        }
        found.ok_or_else(|| {
            self.foreign(
                concerns,
                "a returned storage snapshot is outside the call's established storage",
            )
        })
    }

    #[inline]
    pub(in crate::storage::places) fn root_may_have_clauses_or_domains(
        &self,
        root: PlaceId,
        concerns: Construct,
    ) -> Checked<(bool, bool, bool)> {
        let (has_whole, has_projected) = self.root_qualifications_presence(root, concerns)?;
        let has_subtree = match self.root_type(root, concerns) {
            Ok(root_type) => self.plan.type_clauses.has_subtree(root_type),
            Err(_) => true,
        };
        Ok((has_whole, has_projected, has_subtree))
    }

    pub(in crate::storage::places) fn initial_contents_are_declared(
        &mut self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<()> {
        let mut last_direct_call_root: Option<(OperationId, PlaceId)> = None;
        let mut last_call_captured: Option<(OperationId, Lineage)> = None;
        let mut last_block_root_provider: Option<(BlockId, PlaceId, bool)> = None;
        let mut place_shapes = PlaceShapeTable::default();
        // Record `entry_snapshot_segment` validity along parent chains:
        // 0 = unvisited, 1 = valid for owner, 2 = invalid for owner.
        // Because every ExactPlaceId has a unique root (hence unique owner),
        // the validity depends solely on the place chain itself.
        let mut entry_valid: Vec<u8> = Vec::new();
        for (value, row) in tables.values.iter() {
            if let ValueOrigin::StorageCase { place, case, after } = row.origin {
                self.case_name_is_declared_indexed(
                    tables,
                    value,
                    row.scalar_type,
                    place,
                    case,
                    after,
                    &mut place_shapes,
                )?;
                continue;
            }
            let ValueOrigin::StorageContent { place, after } = row.origin else {
                continue;
            };
            let concerns = Construct::Value(value);
            let (resolved_shape, root) =
                self.shape_of_place_indexed(tables, place, concerns, &mut place_shapes)?;
            if !matches!(resolved_shape, Shape::Scalar(declared) if declared == row.scalar_type) {
                return Err(self.foreign(
                    concerns,
                    "an initial content value of storage that is no scalar leaf of a formal or declared call result",
                ));
            }
            let owner = self.root_kind(root, concerns)?;
            let mut bound_at_entry = || -> Checked<bool> {
                if entry_valid.len() < tables.places.len() {
                    entry_valid.resize(tables.places.len(), 0);
                }
                let mut chain: [ExactPlaceId; 16] = [place; 16];
                let mut chain_len = 0usize;
                let mut overflow: Vec<ExactPlaceId> = Vec::new();
                let mut cursor = place;
                let mut result = true;
                loop {
                    let slot = index(cursor.get());
                    let state = entry_valid.get(slot).copied().unwrap_or(0);
                    if state != 0 {
                        result = state == 1;
                        break;
                    }
                    let place_row = tables.places.checked(cursor, self.machine, concerns)?;
                    match place_row.origin {
                        terminal_check_tables::bindings::PlaceOrigin::Root(_) => {
                            if slot < entry_valid.len() {
                                entry_valid[slot] = 1;
                            }
                            break;
                        }
                        terminal_check_tables::bindings::PlaceOrigin::Projection {
                            parent,
                            segment,
                        } => {
                            if !terminal_check_tables::bindings::entry_snapshot_segment(
                                segment,
                                owner,
                                &tables.values,
                            ) {
                                result = false;
                                if slot < entry_valid.len() {
                                    entry_valid[slot] = 2;
                                }
                                break;
                            }
                            if chain_len < chain.len() {
                                chain[chain_len] = cursor;
                                chain_len += 1;
                            } else {
                                overflow.push(cursor);
                            }
                            cursor = parent;
                        }
                    }
                }
                let tag = if result { 1u8 } else { 2u8 };
                for &visited in &chain[..chain_len] {
                    let slot = index(visited.get());
                    if slot < entry_valid.len() {
                        entry_valid[slot] = tag;
                    }
                }
                for visited in overflow {
                    let slot = index(visited.get());
                    if slot < entry_valid.len() {
                        entry_valid[slot] = tag;
                    }
                }
                Ok(result)
            };
            let (supported, block_entry) = match after {
                None => match owner {
                    StructuralPlaceKind::Parameter { .. } => (bound_at_entry()?, None),
                    StructuralPlaceKind::BlockParameter { block, .. } => (
                        terminal_psi::StructuralParameterDeclaration::find_by_place(
                            &self.block(block)?.structural_parameters,
                            root,
                        )
                        .is_some_and(|formal| {
                            terminal_psi::structural_access_covers(
                                formal.access,
                                terminal_psi::StructuralAccess::SharedBorrow,
                            )
                        }) && bound_at_entry()?,
                        Some(block),
                    ),
                    StructuralPlaceKind::Result
                    | StructuralPlaceKind::OperationResult { .. }
                    | StructuralPlaceKind::ByteSequenceLiteral { .. }
                    | StructuralPlaceKind::ProviderAttachment { .. }
                    | StructuralPlaceKind::TrivialAffineLocal { .. } => (false, None),
                },
                Some(call) => {
                    if last_direct_call_root != Some((call, root)) {
                        let leaf = lineage(self.machine, &tables.places, place)?;
                        let already_checked =
                            last_call_captured
                                .as_ref()
                                .is_some_and(|(prev_call, prev)| {
                                    *prev_call == call
                                        && prev.root == leaf.root
                                        && leaf.segments.starts_with(&prev.segments)
                                });
                        if !already_checked {
                            let captured =
                                self.call_content_boundary(tables, call, &leaf, concerns)?;
                            if captured.segments.is_empty()
                                && matches!(
                                    owner,
                                    StructuralPlaceKind::OperationResult { producer, .. }
                                        if producer == call
                                )
                            {
                                last_direct_call_root = Some((call, root));
                            } else {
                                last_call_captured = Some((call, captured));
                            }
                        }
                    }
                    (true, None)
                }
            };
            if !supported {
                return Err(self.foreign(
                    concerns,
                    "an initial content value of storage that is no scalar leaf of a formal or declared call result",
                ));
            }
            if let Some(block) = block_entry {
                let leaf = lineage(self.machine, &tables.places, place)?;
                // A scalar behind a provider reference is fresh on every read:
                // its permission names no address a later read could observe.
                let has_referent = leaf
                    .segments
                    .contains(&terminal_check_tables::bindings::Segment::Referent);
                let is_provider = if !has_referent
                    && let Some((prev_block, prev_root, prev_provider)) = last_block_root_provider
                    && prev_block == block
                    && prev_root == leaf.root
                {
                    prev_provider
                } else {
                    let provider = if let Some(at) = self.descriptor_position((block, 0)) {
                        self.provider_referent(references, &leaf, at, concerns)?
                            .is_some()
                    } else {
                        false
                    };
                    if !has_referent {
                        last_block_root_provider = Some((block, leaf.root, provider));
                    }
                    provider
                };
                if !is_provider {
                    // A borrowed formal has the same backing as its incoming
                    // loan. Use that backing for reads and overlapping writes.
                    let backed = self.backing(references, &leaf, block, 0, concerns)?;
                    self.forming().observations[index(block.get())]
                        .record_entry_raw(backed.place, value);
                }
            }
        }
        for block_observations in &mut self.forming().observations {
            block_observations.finalize_entries();
        }
        Ok(())
    }

    /// A case name stands for one declared case of a sum an invocation formal
    /// supplies at entry, or a call establishes at its normal return. A block
    /// formal is bound anew on each arrival, and nothing names its case yet.
    fn case_name_is_declared_indexed(
        &self,
        tables: &MachineTables,
        value: ValueId,
        scalar_type: ScalarType,
        place: ExactPlaceId,
        case: StructuralCaseId,
        after: Option<OperationId>,
        place_shapes: &mut PlaceShapeTable<'a>,
    ) -> Checked<()> {
        let concerns = Construct::Value(value);
        let (resolved_shape, root) =
            self.shape_of_place_indexed(tables, place, concerns, place_shapes)?;
        let declared = match resolved_shape {
            Shape::Typed(sum_type) => matches!(
                &self.declaration(sum_type, concerns)?.shape,
                terminal_psi::sum_or_mixed_shape_pattern!(cases)
                    if cases.iter().any(|declared| declared.id == case)
            ),
            Shape::ArrayWindow { .. }
            | Shape::Scalar(_)
            | Shape::Atomic(_)
            | Shape::View
            | Shape::Payload(_) => false,
        };
        if !declared || !scalar_type.is_boolean() {
            return Err(self.foreign(
                concerns,
                "a case name of storage that is no sum of a formal or declared call result, or of a case it does not declare",
            ));
        }
        let supported = match after {
            None => {
                let owner = self.root_kind(root, concerns)?;
                if !matches!(owner, StructuralPlaceKind::Parameter { .. }) {
                    false
                } else {
                    let mut cursor = place;
                    let mut valid = true;
                    loop {
                        let place_row = tables.places.checked(cursor, self.machine, concerns)?;
                        match place_row.origin {
                            terminal_check_tables::bindings::PlaceOrigin::Root(_) => break,
                            terminal_check_tables::bindings::PlaceOrigin::Projection {
                                parent,
                                segment,
                            } => {
                                if !terminal_check_tables::bindings::entry_snapshot_segment(
                                    segment,
                                    owner,
                                    &tables.values,
                                ) {
                                    valid = false;
                                    break;
                                }
                                cursor = parent;
                            }
                        }
                    }
                    valid
                }
            }
            Some(call) => {
                let sum = lineage(self.machine, &tables.places, place)?;
                self.call_content_boundary(tables, call, &sum, concerns)?;
                true
            }
        };
        if !supported {
            return Err(self.foreign(
                concerns,
                "a case name of storage that is no sum of a formal or declared call result, or of a case it does not declare",
            ));
        }
        Ok(())
    }

    /// Identify snapshots that are rebound if a trace crosses their block's
    /// entry. Invocation contents remain fixed across the whole invocation.
    pub(in crate::storage::places) fn observation_block(
        &self,
        tables: &MachineTables,
        value: ValueId,
        concerns: Construct,
    ) -> Checked<Option<BlockId>> {
        let Some(origin) = tables.values.get(value).map(|row| row.origin) else {
            return Ok(None);
        };
        match origin {
            ValueOrigin::Operation(id) => {
                let operation = self.operation(id, concerns)?;
                if self.read_source(operation)?.is_none() {
                    return Ok(None);
                }
                let (owner, _) = self.graph.locate(ProgramPoint::AfterOperation(id))?;
                Ok(Some(owner))
            }
            ValueOrigin::StorageContent { place, after: None } => {
                let root = lineage::root_of_place(self.machine, &tables.places, place)?;
                match self.root_kind(root, concerns)? {
                    StructuralPlaceKind::BlockParameter { block, .. } => Ok(Some(block)),
                    StructuralPlaceKind::Parameter { .. }
                    | StructuralPlaceKind::Result
                    | StructuralPlaceKind::OperationResult { .. }
                    | StructuralPlaceKind::ByteSequenceLiteral { .. }
                    | StructuralPlaceKind::ProviderAttachment { .. }
                    | StructuralPlaceKind::TrivialAffineLocal { .. } => Ok(None),
                }
            }
            ValueOrigin::MachineParameter { .. }
            | ValueOrigin::MachineResult
            | ValueOrigin::BlockParameter { .. }
            | ValueOrigin::StorageContent { after: Some(_), .. }
            | ValueOrigin::StorageCase { .. } => Ok(None),
        }
    }

    /// Type validity is a call guarantee even without an authored `ensures`.
    /// Substitute only types inside each authenticated returned subtree, and
    /// use its post-call versions, never the caller's earlier observations.
    pub(crate) fn returned_type_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: &Operation,
        place_shapes: &mut PlaceShapeTable<'a>,
    ) -> Checked<Vec<Proposition>> {
        if !self.plan.has_type_clauses_or_domains {
            return Ok(Vec::new());
        }
        let slot = index(operation.id.get());
        let values = self.boundaries.call_values(slot);
        let cases = self.boundaries.call_case_values(slot);
        if values.is_empty() && cases.is_empty() {
            return Ok(Vec::new());
        }
        let concerns = Construct::Operation(operation.id);
        let direct_result_root = operation.result.as_structural().and_then(|result| {
            matches!(
                self.root_kind(result.place, concerns),
                Ok(StructuralPlaceKind::OperationResult {
                    producer,
                    structural_type,
                }) if producer == operation.id && structural_type == result.structural_type
            )
            .then_some(result.place)
        });
        let mut last_captured: Option<Lineage> = None;
        let mut last_root_info: Option<(PlaceId, bool, bool, bool)> = None;
        let mut root_may_emit = |root: PlaceId| -> Checked<bool> {
            let (has_whole, has_projected, has_subtree) = match last_root_info {
                Some((prev, whole, projected, subtree)) if prev == root => {
                    (whole, projected, subtree)
                }
                _ => {
                    let info = self.root_may_have_clauses_or_domains(root, concerns)?;
                    last_root_info = Some((root, info.0, info.1, info.2));
                    info
                }
            };
            Ok(has_whole || has_projected || has_subtree)
        };
        let mut seen_places = InlineBitset::new();
        let mut owner_places: Vec<ExactPlaceId> = Vec::new();
        let mut ancestors: Vec<ExactPlaceId> = Vec::new();
        fn captured_prefix_len(
            prev: Option<&Lineage>,
            places: &terminal_check_tables::PlaceRows,
            ancestors: &mut Vec<ExactPlaceId>,
            place: ExactPlaceId,
        ) -> Option<usize> {
            let prev = prev?;
            let mut depth = 0usize;
            let mut at = place;
            ancestors.clear();
            for _ in 0..places.len() {
                let row = places.get(at)?;
                match row.origin {
                    terminal_check_tables::bindings::PlaceOrigin::Root(root) => {
                        if root != prev.root || depth < prev.segments.len() {
                            return None;
                        }
                        let skip = depth - prev.segments.len();
                        for (&seg, &anc) in prev.segments.iter().rev().zip(&ancestors[skip..]) {
                            let Some(terminal_check_tables::bindings::PlaceOrigin::Projection {
                                segment,
                                ..
                            }) = places.get(anc).map(|row| row.origin)
                            else {
                                return None;
                            };
                            if segment != seg {
                                return None;
                            }
                        }
                        return Some(prev.segments.len());
                    }
                    terminal_check_tables::bindings::PlaceOrigin::Projection { parent, .. } => {
                        ancestors.push(at);
                        at = parent;
                        depth += 1;
                    }
                }
            }
            None
        }
        for &(place, _) in values {
            let root = super::super::lineage::root_of_place(self.machine, &tables.places, place)?;
            if !root_may_emit(root)? {
                continue;
            }
            let row = tables.places.checked(place, self.machine, concerns)?;
            let terminal_check_tables::bindings::PlaceOrigin::Projection { mut parent, .. } =
                row.origin
            else {
                continue;
            };
            if direct_result_root == Some(root) {
                // Direct result roots have `captured_len == 0`; stop on first seen ancestor.
                for _ in 0..tables.places.len() {
                    let parent_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
                    if !seen_places.insert(parent_slot) {
                        break;
                    }
                    owner_places.push(parent);
                    let parent_row = tables.places.checked(parent, self.machine, concerns)?;
                    match parent_row.origin {
                        terminal_check_tables::bindings::PlaceOrigin::Root(_) => break,
                        terminal_check_tables::bindings::PlaceOrigin::Projection {
                            parent: next,
                            ..
                        } => parent = next,
                    }
                }
                continue;
            }
            // Fast path: if `parent` is already seen (and at depth >= captured_len), skip!
            let captured_len = if let Some(len) = captured_prefix_len(
                last_captured.as_ref(),
                &tables.places,
                &mut ancestors,
                place,
            ) {
                len
            } else {
                let leaf = lineage(self.machine, &tables.places, place)?;
                let captured = self.call_content_boundary(tables, operation.id, &leaf, concerns)?;
                let len = captured.segments.len();
                last_captured = Some(captured);
                len
            };
            ancestors.clear();
            let mut at = parent;
            for _ in 0..tables.places.len() {
                ancestors.push(at);
                let at_row = tables.places.checked(at, self.machine, concerns)?;
                match at_row.origin {
                    terminal_check_tables::bindings::PlaceOrigin::Root(_) => break,
                    terminal_check_tables::bindings::PlaceOrigin::Projection {
                        parent: next,
                        ..
                    } => at = next,
                }
            }
            let keep = ancestors.len().saturating_sub(captured_len);
            for &anc in &ancestors[..keep] {
                let anc_slot = usize::try_from(anc.get() - 1).unwrap_or(usize::MAX);
                if !seen_places.insert(anc_slot) {
                    break;
                }
                owner_places.push(anc);
            }
        }
        for case in cases {
            let root =
                super::super::lineage::root_of_place(self.machine, &tables.places, case.place)?;
            if !root_may_emit(root)? {
                continue;
            }
            let captured_len = if direct_result_root == Some(root) {
                0
            } else if let Some(len) = captured_prefix_len(
                last_captured.as_ref(),
                &tables.places,
                &mut ancestors,
                case.place,
            ) {
                len
            } else {
                let sum = lineage(self.machine, &tables.places, case.place)?;
                let captured = self.call_content_boundary(tables, operation.id, &sum, concerns)?;
                let len = captured.segments.len();
                last_captured = Some(captured);
                len
            };
            ancestors.clear();
            let mut at = case.place;
            for _ in 0..tables.places.len() {
                ancestors.push(at);
                let at_row = tables.places.checked(at, self.machine, concerns)?;
                match at_row.origin {
                    terminal_check_tables::bindings::PlaceOrigin::Root(_) => break,
                    terminal_check_tables::bindings::PlaceOrigin::Projection {
                        parent: next,
                        ..
                    } => at = next,
                }
            }
            for (depth, &anc) in ancestors.iter().rev().enumerate() {
                if depth > 0 {
                    let row = tables.places.checked(anc, self.machine, concerns)?;
                    if matches!(
                        row.origin,
                        terminal_check_tables::bindings::PlaceOrigin::Projection {
                            segment: Segment::Case(_),
                            ..
                        }
                    ) {
                        break;
                    }
                }
                if depth >= captured_len {
                    let anc_slot = usize::try_from(anc.get() - 1).unwrap_or(usize::MAX);
                    if seen_places.insert(anc_slot) {
                        owner_places.push(anc);
                    }
                }
            }
        }
        if owner_places.is_empty() {
            return Ok(Vec::new());
        }
        if owner_places.len() > 1 && !owner_places.is_sorted() {
            owner_places.sort_unstable();
        }
        let (block, up_to) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let mut premises = Vec::new();
        let mut last_root_quals: Option<(PlaceId, bool, bool)> = None;
        let mut established_places = InlineBitset::new();
        let mut non_referent_direct_places = InlineBitset::new();
        let mut last_root_borrowed_arrival: Option<(PlaceId, bool)> = None;
        for owner_place in owner_places {
            let (Shape::Typed(data), root) =
                self.shape_of_place_indexed(tables, owner_place, concerns, place_shapes)?
            else {
                continue;
            };
            let has_direct_clauses = self.plan.type_clauses.has_direct(data);
            let (has_whole, has_projected) = match last_root_quals {
                Some((prev_root, whole, projected)) if prev_root == root => (whole, projected),
                _ => {
                    let (whole, projected) = self.root_qualifications_presence(root, concerns)?;
                    last_root_quals = Some((root, whole, projected));
                    (whole, projected)
                }
            };
            let owner_row = tables.places.checked(owner_place, self.machine, concerns)?;
            let is_root = matches!(
                owner_row.origin,
                terminal_check_tables::bindings::PlaceOrigin::Root(_)
            );
            let may_have_domain = (has_whole && is_root) || (has_projected && !is_root);
            if !has_direct_clauses && !may_have_domain {
                continue;
            }
            let clauses = if has_direct_clauses {
                self.clauses_of(data, concerns)?
            } else {
                &[][..]
            };
            let owner_slot = usize::try_from(owner_place.get() - 1).unwrap_or(usize::MAX);
            // Fast scan of ancestor flags without allocating `Lineage`.
            let (has_case_segment, has_referent_segment, owner_depth, parent_established) =
                match owner_row.origin {
                    terminal_check_tables::bindings::PlaceOrigin::Root(_) => {
                        (false, false, 0, false)
                    }
                    terminal_check_tables::bindings::PlaceOrigin::Projection {
                        parent,
                        segment,
                    } => {
                        let parent_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
                        let parent_est = !matches!(segment, Segment::Referent)
                            && established_places.contains(parent_slot);
                        if !may_have_domain
                            && parent_est
                            && non_referent_direct_places.contains(parent_slot)
                        {
                            (false, false, 0, true)
                        } else {
                            let mut has_case = matches!(segment, Segment::Case(_));
                            let mut has_ref = matches!(segment, Segment::Referent);
                            let mut depth = 1usize;
                            let mut at = parent;
                            for _ in 0..tables.places.len() {
                                let row = tables.places.checked(at, self.machine, concerns)?;
                                match row.origin {
                                    terminal_check_tables::bindings::PlaceOrigin::Root(_) => break,
                                    terminal_check_tables::bindings::PlaceOrigin::Projection {
                                        parent: next,
                                        segment: seg,
                                    } => {
                                        if matches!(seg, Segment::Case(_)) {
                                            has_case = true;
                                        }
                                        if matches!(seg, Segment::Referent) {
                                            has_ref = true;
                                        }
                                        depth += 1;
                                        at = next;
                                    }
                                }
                            }
                            (has_case, has_ref, depth, parent_est)
                        }
                    }
                };
            let mut owner_lineage: Option<Lineage> = None;
            let domain_predicates = if !has_case_segment && may_have_domain {
                let owner = owner_lineage.get_or_insert(lineage(
                    self.machine,
                    &tables.places,
                    owner_place,
                )?);
                self.declared_domain_predicates(owner, data, concerns)?
            } else {
                Vec::new()
            };
            if clauses.is_empty() && domain_predicates.is_empty() {
                continue;
            }
            let direct_result_owner = direct_result_root == Some(root);
            let is_borrowed_arrival = match last_root_borrowed_arrival {
                Some((prev_root, borrowed)) if prev_root == root => borrowed,
                _ => {
                    let borrowed = self.is_borrowed_arrival(root, concerns)?;
                    last_root_borrowed_arrival = Some((root, borrowed));
                    borrowed
                }
            };
            let owner_established_by_call = if direct_result_owner || parent_established {
                true
            } else if !has_referent_segment {
                let owner = owner_lineage.get_or_insert(lineage(
                    self.machine,
                    &tables.places,
                    owner_place,
                )?);
                let owner_backing = if !is_borrowed_arrival {
                    Some(Backing::direct(owner.clone()))
                } else {
                    let resolved = self.backing(references, owner, block, up_to, concerns)?;
                    resolved.single_place().is_some().then_some(resolved)
                };
                owner_backing.is_some_and(|backing| {
                    let crossed =
                        super::super::bitset::CrossedEntries::new(self.graph.block_count());
                    let asked_owner = Asked::Contents(owner);
                    self.reaching_writes_rev(block, up_to, &backing)
                        .find(|(_, row)| asked_owner.ended_by(self, &backing, row, &crossed))
                        .is_some_and(|(_, row)| {
                            row.operation == operation.id
                                && matches!(row.stored, Stored::Established)
                                && row.backing.covers_whole_storage(&backing)
                        })
                })
            } else {
                false
            };
            let owner_is_direct_established =
                owner_established_by_call && !has_referent_segment && !is_borrowed_arrival;
            if owner_established_by_call {
                established_places.insert(owner_slot);
            }
            if !has_referent_segment {
                non_referent_direct_places.insert(owner_slot);
            }
            let mut returned = ReturnedOwner {
                storage: self,
                references,
                tables,
                block,
                up_to,
                concerns,
                operation: operation.id,
                owner_root: root,
                owner_place,
                owner_type: data,
                owner_has_referent: has_referent_segment,
                owner_depth,
                owner_lineage: &mut owner_lineage,
                call_values: values,
                call_cases: cases,
                owner_established_by_call,
                owner_is_direct_established,
            };
            for clause in clauses {
                match crate::substitute(clause, &mut returned) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push(premise),
                    Err(crate::Unbound::Unproved(_)) => {}
                    Err(unbound) => return Err(unbound.refusal(self.machine, concerns)),
                }
            }
            for predicate in domain_predicates {
                let mut adapted = super::super::establishment::SubjectBindings {
                    subject: predicate.subject,
                    inner: &mut returned,
                };
                match crate::substitute(&predicate.proposition, &mut adapted) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push(premise),
                    Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                    Err(crate::Unbound::Refused(refused)) => return Err(refused),
                }
            }
        }
        if premises.len() > 1 {
            if !premises.is_sorted() {
                premises.sort();
            }
            premises.dedup();
        }
        Ok(premises)
    }
}

impl<'a> Storage<'a> {
    /// What a machine and each block that binds record formals knows at
    /// its entry about the values those formals hold there, returned with
    /// the block it holds at. A formal arrives as a valid value of its
    /// declared type: a machine formal from a call, a loop head's formal (a
    /// nested machine's) from an edge, and each consumes the value under
    /// its domain (dependent_values.md: "no consumption sees the value
    /// outside its required domain"; "Invariant windows": "Transfer ...
    /// supplying a value under that domain"). A write-only formal arrives
    /// holding nothing its caller established, so it learns nothing.
    ///
    /// Two passes state the clauses of the data types a formal's leaves lie
    /// in.
    ///
    /// - Each entry value of a machine formal's leaf gets the clauses a
    ///   read of it would (`Storage::premises`), stated at the machine's
    ///   entry. The body then knows them wherever that value goes: copied
    ///   into the result or passed to a call, not only where a scalar read
    ///   of the formal's field observes it.
    /// - A clause that relates several fields, such as
    ///   `self.i <= 5 && self.j <= 4`, cannot be stated on one leaf's
    ///   value. It is stated over the entry values of every leaf it names,
    ///   for each data type on the path from a formal down to a leaf with
    ///   an entry value, at the machine's entry and at each block whose
    ///   formal takes a snapshot on arrival. That is how it reaches a
    ///   write of one of the fields: the write's goal names the written
    ///   value and, for each unwritten field, the value that field holds
    ///   there. When that is still the arrival value the premise speaks
    ///   for it; when the field was written since, the goal names another
    ///   value and the premise says nothing about it. Nothing assumes a
    ///   field is unchanged. A type reached through a case payload stays out
    ///   of this pass; a case test on a readable invocation formal binds to
    ///   its entry case name (`boundaries.entry_cases`), while block formals
    ///   and write-only formals leave case tests unstated.
    ///
    /// The passes can state one clause twice; the copy is dropped.
    pub(crate) fn entry_type_premises_reusing(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        pool: &mut ReachingPool,
        place_shapes: &mut PlaceShapeTable<'a>,
    ) -> Checked<Vec<(BlockId, Proposition)>> {
        if !self.plan.has_type_clauses_or_domains {
            return Ok(Vec::new());
        }
        let entry = self.graph.entry();
        let concerns = Construct::Machine;
        let mut premises = Vec::new();
        let mut owners = Vec::new();
        // Per-place state: 0 = unseen, 1 = inserted (above any Case), 2 = under a Case segment.
        let mut entry_anc_state: Vec<u8> = vec![0u8; tables.places.len()];
        let mut owner_places: Vec<(BlockId, ExactPlaceId)> = Vec::new();
        let mut ancestors: Vec<(ExactPlaceId, bool)> = Vec::new();
        let mut last_root_info: Option<(PlaceId, bool, bool, bool)> = None;
        let mut root_may_emit = |root: PlaceId| -> Checked<bool> {
            let (has_whole, has_projected, has_subtree) = match last_root_info {
                Some((prev, whole, projected, subtree)) if prev == root => {
                    (whole, projected, subtree)
                }
                _ => {
                    let info = self.root_may_have_clauses_or_domains(root, concerns)?;
                    last_root_info = Some((root, info.0, info.1, info.2));
                    info
                }
            };
            Ok(has_whole || has_projected || has_subtree)
        };
        let mut collect_ancestors_above_case = |start_place: ExactPlaceId,
                                                block: BlockId,
                                                is_readable_entry_param: bool,
                                                entry_anc_state: &mut [u8],
                                                owner_places: &mut Vec<(BlockId, ExactPlaceId)>|
         -> Checked<()> {
            let start_slot = usize::try_from(start_place.get() - 1).unwrap_or(usize::MAX);
            if entry_anc_state.get(start_slot).copied().unwrap_or(0) != 0 {
                return Ok(());
            }
            ancestors.clear();
            let mut at = start_place;
            let mut parent_blocked = false;
            for _ in 0..tables.places.len() {
                let at_slot = usize::try_from(at.get() - 1).unwrap_or(usize::MAX);
                let state = entry_anc_state.get(at_slot).copied().unwrap_or(0);
                if state != 0 {
                    parent_blocked = state == 2;
                    break;
                }
                let row = tables.places.checked(at, self.machine, concerns)?;
                match row.origin {
                    terminal_check_tables::bindings::PlaceOrigin::Root(_) => {
                        ancestors.push((at, false));
                        break;
                    }
                    terminal_check_tables::bindings::PlaceOrigin::Projection {
                        parent: next,
                        segment,
                    } => {
                        ancestors.push((at, matches!(segment, Segment::Case(_))));
                        at = next;
                    }
                }
            }
            let ok_tag = if is_readable_entry_param { 1u8 } else { 3u8 };
            let mut blocked = parent_blocked;
            for &(anc, is_case) in ancestors.iter().rev() {
                if is_case {
                    blocked = true;
                }
                let anc_slot = usize::try_from(anc.get() - 1).unwrap_or(usize::MAX);
                if anc_slot < entry_anc_state.len() {
                    entry_anc_state[anc_slot] = if blocked { 2 } else { ok_tag };
                }
                if !blocked {
                    owner_places.push((block, anc));
                }
            }
            Ok(())
        };
        for &(place, _) in &self.boundaries.entry_values {
            let leaf_row = tables.places.checked(place, self.machine, concerns)?;
            let terminal_check_tables::bindings::PlaceOrigin::Projection { parent, .. } =
                leaf_row.origin
            else {
                continue;
            };
            let parent_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
            if entry_anc_state.get(parent_slot).copied().unwrap_or(0) != 0 {
                continue;
            }
            let root = super::super::lineage::root_of_place(self.machine, &tables.places, place)?;
            if !root_may_emit(root)? {
                continue;
            }
            let (block, formals, is_entry_param) = match self.root_kind(root, concerns)? {
                StructuralPlaceKind::Parameter { .. } => (
                    self.lowered.entry,
                    self.lowered.structural_parameters.as_slice(),
                    true,
                ),
                StructuralPlaceKind::BlockParameter { block, .. } => (
                    block,
                    self.block(block)?.structural_parameters.as_slice(),
                    false,
                ),
                StructuralPlaceKind::Result
                | StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
                | StructuralPlaceKind::ProviderAttachment { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. } => continue,
            };
            let Some(formal) =
                terminal_psi::StructuralParameterDeclaration::find_by_place(formals, root)
            else {
                continue;
            };
            let is_readable_entry_param = is_entry_param
                && terminal_psi::structural_access_covers(
                    formal.access,
                    terminal_psi::StructuralAccess::SharedBorrow,
                );
            collect_ancestors_above_case(
                parent,
                block,
                is_readable_entry_param,
                &mut entry_anc_state,
                &mut owner_places,
            )?;
        }
        for case in &self.boundaries.entry_cases {
            let case_slot = usize::try_from(case.place.get() - 1).unwrap_or(usize::MAX);
            if entry_anc_state.get(case_slot).copied().unwrap_or(0) != 0 {
                continue;
            }
            let root =
                super::super::lineage::root_of_place(self.machine, &tables.places, case.place)?;
            if !root_may_emit(root)? {
                continue;
            }
            if !matches!(
                self.root_kind(root, concerns)?,
                StructuralPlaceKind::Parameter { .. }
            ) {
                continue;
            }
            if !terminal_psi::StructuralParameterDeclaration::find_by_place(
                &self.lowered.structural_parameters,
                root,
            )
            .is_some_and(|formal| {
                terminal_psi::structural_access_covers(
                    formal.access,
                    terminal_psi::StructuralAccess::SharedBorrow,
                )
            }) {
                continue;
            }
            collect_ancestors_above_case(
                case.place,
                self.lowered.entry,
                true,
                &mut entry_anc_state,
                &mut owner_places,
            )?;
        }
        // A formal whose clauses observe non-scalar properties such as
        // `align_of(self.cell)` or byte predicates has no entry scalar leaf in
        // `boundaries.entry`. Every formal with any entry scalar leaf or entry
        // case was already collected into `owner_places` above, so only walk
        // formals carrying domain qualifications or non-scalar clauses.
        let mut visited = Vec::new();
        for formal in &self.lowered.structural_parameters {
            if !terminal_psi::structural_access_covers(
                formal.access,
                terminal_psi::StructuralAccess::SharedBorrow,
            ) {
                continue;
            }
            let has_whole = !formal.qualifications.is_empty();
            let has_projected = !formal.projected_qualifications.is_empty();
            if !has_whole
                && !has_projected
                && !self.plan.type_clauses.has_subtree(formal.structural_type)
            {
                continue;
            }
            let mut place = Lineage {
                root: formal.place,
                segments: Vec::new(),
            };
            self.push_formal_clause_owners(
                FormalClauseOwnerScope {
                    block: self.lowered.entry,
                    has_whole_qualifications: has_whole,
                    has_projected_qualifications: has_projected,
                    concerns,
                },
                &mut place,
                formal.structural_type,
                &mut owners,
                &mut visited,
            )?;
        }
        for block in &self.lowered.blocks {
            for formal in &block.structural_parameters {
                if !terminal_psi::structural_access_covers(
                    formal.access,
                    terminal_psi::StructuralAccess::SharedBorrow,
                ) {
                    continue;
                }
                let has_whole = !formal.qualifications.is_empty();
                let has_projected = !formal.projected_qualifications.is_empty();
                if !has_whole
                    && !has_projected
                    && !self.plan.type_clauses.has_subtree(formal.structural_type)
                {
                    continue;
                }
                let mut place = Lineage {
                    root: formal.place,
                    segments: Vec::new(),
                };
                self.push_formal_clause_owners(
                    FormalClauseOwnerScope {
                        block: block.id,
                        has_whole_qualifications: has_whole,
                        has_projected_qualifications: has_projected,
                        concerns,
                    },
                    &mut place,
                    formal.structural_type,
                    &mut owners,
                    &mut visited,
                )?;
            }
        }
        if !owners.is_empty() {
            if owners.len() > 1 {
                if !owners.is_sorted_by(|(_, left), (_, right)| {
                    (left.root, &left.segments) <= (right.root, &right.segments)
                }) {
                    owners.sort_by(|(_, left), (_, right)| {
                        (left.root, &left.segments).cmp(&(right.root, &right.segments))
                    });
                }
                owners.dedup();
            }
            // Drop any `owner_places` entry already pushed by `push_formal_clause_owners`.
            if owners.iter().any(|(block, _)| *block != entry) {
                let mut formal_non_entry: Vec<(BlockId, ExactPlaceId)> = owners
                    .iter()
                    .filter(|(block, _)| *block != entry)
                    .filter_map(|(block, owner)| {
                        self.interned(tables, owner, concerns)
                            .ok()
                            .flatten()
                            .map(|exact| (*block, exact))
                    })
                    .collect();
                if !formal_non_entry.is_empty() {
                    if formal_non_entry.len() > 1 && !formal_non_entry.is_sorted() {
                        formal_non_entry.sort_unstable();
                    }
                    owner_places.retain(|&(block, place)| {
                        block == entry || formal_non_entry.binary_search(&(block, place)).is_err()
                    });
                }
            }
        }
        if owner_places.len() > 1 {
            if !owner_places.is_sorted() {
                owner_places.sort_unstable();
            }
            owner_places.dedup();
        }
        if !owners.is_empty() && owner_places.iter().any(|(block, _)| *block == entry) {
            let mut formal_entry_places = InlineBitset::new();
            for (block, owner) in &owners {
                if *block == entry
                    && let Ok(Some(exact)) = self.interned(tables, owner, concerns)
                {
                    formal_entry_places
                        .insert(usize::try_from(exact.get() - 1).unwrap_or(usize::MAX));
                }
            }
            owner_places.retain(|(block, place)| {
                *block != entry
                    || !formal_entry_places
                        .contains(usize::try_from(place.get() - 1).unwrap_or(usize::MAX))
            });
        }
        let direct_entry_eligible =
            self.plan.has_type_clauses_or_domains && self.graph.predecessors(entry)?.is_empty();
        let mut last_entry_quals: Option<(PlaceId, bool, bool)> = None;
        let formal_owners = owners;
        let mut owners: Vec<(
            BlockId,
            PlaceId,
            Option<Lineage>,
            Option<ExactPlaceId>,
            StructuralTypeId,
            bool,
        )> = Vec::with_capacity(formal_owners.len() + owner_places.len());
        for (block, owner) in formal_owners {
            let Shape::Typed(data) = self.shape(&owner, concerns)? else {
                continue;
            };
            let (has_whole, has_projected) = match last_entry_quals {
                Some((root, whole, projected)) if root == owner.root => (whole, projected),
                _ => {
                    let (whole, projected) =
                        self.root_qualifications_presence(owner.root, concerns)?;
                    last_entry_quals = Some((owner.root, whole, projected));
                    (whole, projected)
                }
            };
            let check_domain = (has_whole && owner.segments.is_empty())
                || (has_projected && !owner.segments.is_empty());
            if !self.plan.type_clauses.has_direct(data) && !check_domain {
                continue;
            }
            let root = owner.root;
            owners.push((block, root, Some(owner), None, data, check_domain));
        }
        for (block, owner_place) in owner_places {
            let (Shape::Typed(data), root) =
                self.shape_of_place_indexed(tables, owner_place, concerns, place_shapes)?
            else {
                continue;
            };
            let has_direct = self.plan.type_clauses.has_direct(data);
            let (has_whole, has_projected) = match last_entry_quals {
                Some((prev_root, whole, projected)) if prev_root == root => (whole, projected),
                _ => {
                    let (whole, projected) = self.root_qualifications_presence(root, concerns)?;
                    last_entry_quals = Some((root, whole, projected));
                    (whole, projected)
                }
            };
            let is_root = matches!(
                tables
                    .places
                    .checked(owner_place, self.machine, concerns)?
                    .origin,
                terminal_check_tables::bindings::PlaceOrigin::Root(_)
            );
            let check_domain = (has_whole && is_root) || (has_projected && !is_root);
            if !has_direct && !check_domain {
                continue;
            }
            owners.push((block, root, None, Some(owner_place), data, check_domain));
        }
        // Track only entry-block owners that hit an unbound case (or unresolved
        // non-direct binding) during `EntryOwner` substitution. When
        // `direct_entry_eligible` holds, `EntryOwner` with
        // `substitute_observed_premise` already emits a superset of every
        // premise `Observed` could derive for any non-Case, non-Referent,
        // `SharedBorrow` leaf in `boundaries.entry` unless `case()` returned
        // `Unproved` (where `Held::case_at` may still close a 1-case sum).
        let mut uncovered_entry_owners: Vec<Lineage> = Vec::new();
        let mut uncovered_roots = InlineBitset::new();
        for (block, owner_root, mut owner_lineage, owner_place, data, check_domain) in owners {
            let clauses = if self.plan.type_clauses.has_direct(data) {
                self.clauses_of(data, concerns)?
            } else {
                &[][..]
            };
            if clauses.is_empty() && !check_domain {
                continue;
            }
            let use_observed_premise = block == entry && direct_entry_eligible;
            let mut needs_leaf_walk = false;
            for clause in clauses {
                let mut entry_owner = EntryOwner {
                    storage: self,
                    tables,
                    owner_root,
                    place: &mut owner_lineage,
                    owner_place,
                    owner_type: data,
                    had_unbound_case: false,
                };
                let substituted = if use_observed_premise {
                    crate::substitute_observed_premise(clause, &mut entry_owner)
                } else {
                    crate::substitute(clause, &mut entry_owner)
                };
                match substituted {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {
                        if use_observed_premise && entry_owner.had_unbound_case {
                            needs_leaf_walk = true;
                        }
                    }
                    Ok(premise) => {
                        if use_observed_premise {
                            if entry_owner.had_unbound_case {
                                needs_leaf_walk = true;
                            }
                        } else if block == entry
                            && matches!(premise, Proposition::Implication { .. })
                        {
                            needs_leaf_walk = true;
                        }
                        premises.push((block, premise));
                    }
                    // A name with no entry value, or a form this binding
                    // does not serve, leaves the clause unstated: no
                    // premise, and nothing assumed in its place.
                    Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {
                        if use_observed_premise {
                            if entry_owner.had_unbound_case {
                                needs_leaf_walk = true;
                            }
                        } else if block == entry {
                            needs_leaf_walk = true;
                        }
                    }
                    Err(crate::Unbound::Refused(refused)) => return Err(refused),
                }
            }
            let domain_predicates = if check_domain {
                let owner = match owner_lineage.as_ref() {
                    Some(existing) => existing,
                    None => owner_lineage.insert(lineage(
                        self.machine,
                        &tables.places,
                        owner_place.expect("lazy owner has exact place"),
                    )?),
                };
                self.declared_domain_predicates(owner, data, concerns)?
            } else {
                Vec::new()
            };
            for predicate in domain_predicates {
                let mut entry_owner = EntryOwner {
                    storage: self,
                    tables,
                    owner_root,
                    place: &mut owner_lineage,
                    owner_place,
                    owner_type: data,
                    had_unbound_case: false,
                };
                let mut adapted = super::super::establishment::SubjectBindings {
                    subject: predicate.subject,
                    inner: &mut entry_owner,
                };
                let substituted = if use_observed_premise {
                    crate::substitute_observed_premise(&predicate.proposition, &mut adapted)
                } else {
                    crate::substitute(&predicate.proposition, &mut adapted)
                };
                match substituted {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {
                        if use_observed_premise && entry_owner.had_unbound_case {
                            needs_leaf_walk = true;
                        }
                    }
                    Ok(premise) => {
                        if use_observed_premise {
                            if entry_owner.had_unbound_case {
                                needs_leaf_walk = true;
                            }
                        } else if block == entry
                            && matches!(premise, Proposition::Implication { .. })
                        {
                            needs_leaf_walk = true;
                        }
                        premises.push((block, premise));
                    }
                    Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {
                        if use_observed_premise {
                            if entry_owner.had_unbound_case {
                                needs_leaf_walk = true;
                            }
                        } else if block == entry {
                            needs_leaf_walk = true;
                        }
                    }
                    Err(crate::Unbound::Refused(refused)) => return Err(refused),
                }
            }
            if needs_leaf_walk {
                uncovered_roots.insert(index(owner_root.get()));
                let owner = match owner_lineage {
                    Some(existing) => existing,
                    None => lineage(
                        self.machine,
                        &tables.places,
                        owner_place.expect("lazy owner has exact place"),
                    )?,
                };
                uncovered_entry_owners.push(owner);
            }
        }
        let mut seen_l2_parents = InlineBitset::new();
        let mut last_l2_root_provider: Option<(PlaceId, bool)> = None;
        for &(place, value) in &self.boundaries.entry_values {
            let first_row = tables.places.checked(place, self.machine, concerns)?;
            if let terminal_check_tables::bindings::PlaceOrigin::Projection { parent, segment } =
                first_row.origin
            {
                let parent_slot = usize::try_from(parent.get() - 1).unwrap_or(usize::MAX);
                if direct_entry_eligible
                    && uncovered_roots.is_empty()
                    && !matches!(segment, Segment::Case(_))
                    && entry_anc_state.get(parent_slot).copied().unwrap_or(0) == 1
                {
                    continue;
                }
                if !matches!(segment, Segment::Case(_) | Segment::Referent)
                    && seen_l2_parents.contains(parent_slot)
                {
                    continue;
                }
            }
            let mut cursor = place;
            let mut depth = 0usize;
            let mut has_case = false;
            let mut found_root: Option<PlaceId> = None;
            let mut direct_parent: Option<ExactPlaceId> = None;
            for _ in 0..tables.places.len() {
                let place_row = tables.places.checked(cursor, self.machine, concerns)?;
                match place_row.origin {
                    terminal_check_tables::bindings::PlaceOrigin::Root(root) => {
                        found_root = Some(root);
                        break;
                    }
                    terminal_check_tables::bindings::PlaceOrigin::Projection {
                        parent,
                        segment,
                    } => {
                        if depth == 0 {
                            direct_parent = Some(parent);
                        }
                        if matches!(segment, Segment::Case(_)) {
                            has_case = true;
                        }
                        depth += 1;
                        cursor = parent;
                    }
                }
            }
            let Some(root) = found_root else {
                return Err(self.foreign(concerns, "a storage place cycle has no root"));
            };
            // Every formal arrives with an established value. Its standing
            // predicates apply to those entry versions, including the untouched
            // siblings of a write-only replacement. Observing storage requires
            // separate executable read permission.
            let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                &self.lowered.structural_parameters,
                root,
            ) else {
                continue;
            };
            if formal.qualifications.is_empty()
                && formal.projected_qualifications.is_empty()
                && !self.plan.type_clauses.has_subtree(formal.structural_type)
            {
                continue;
            }
            let formal_is_readable = terminal_psi::structural_access_covers(
                formal.access,
                terminal_psi::StructuralAccess::SharedBorrow,
            );
            if direct_entry_eligible
                && depth > 0
                && !has_case
                && !uncovered_roots.contains(index(root.get()))
                && formal_is_readable
            {
                continue;
            }
            let leaf = lineage(self.machine, &tables.places, place)?;
            let has_referent = leaf.segments.contains(&Segment::Referent);
            if direct_entry_eligible
                && depth > 0
                && !has_case
                && formal_is_readable
                && !uncovered_entry_owners.iter().any(|candidate| {
                    candidate.root == leaf.root
                        && candidate.segments.len() < leaf.segments.len()
                        && leaf.segments.starts_with(&candidate.segments)
                })
            {
                continue;
            }
            if direct_entry_eligible
                && formal.qualifications.is_empty()
                && formal.projected_qualifications.is_empty()
                && !self.path_has_any_direct_clause(&leaf, Construct::Value(value))?
            {
                continue;
            }
            if direct_entry_eligible
                && !has_referent
                && formal_is_readable
                && let Some(parent_exact) = direct_parent
            {
                let is_provider = match last_l2_root_provider {
                    Some((prev_root, prev_provider)) if prev_root == root => prev_provider,
                    _ => {
                        let provider = if let Some(at) = self.descriptor_position((entry, 0)) {
                            self.provider_referent(references, &leaf, at, Construct::Value(value))?
                                .is_some()
                        } else {
                            false
                        };
                        last_l2_root_provider = Some((root, provider));
                        provider
                    }
                };
                if !is_provider {
                    let parent_slot = usize::try_from(parent_exact.get() - 1).unwrap_or(usize::MAX);
                    if !seen_l2_parents.insert(parent_slot) {
                        continue;
                    }
                }
            }
            let scalar_type = tables
                .values
                .checked(value, self.machine, Construct::Value(value))?
                .scalar_type;
            // At `(entry, 0)` with no predecessors, a non-referent formal leaf
            // has zero intervening stores, so its reaching arrival is directly
            // `StorageContent(value)` at depth `leaf.segments.len()`.
            let direct_snapshot = (direct_entry_eligible && !has_referent).then_some((
                Reached::Value(value),
                BoundaryDepth::Established(leaf.segments.len()),
            ));
            for premise in self.premises_with_snapshot(
                references,
                tables,
                &leaf,
                (value, scalar_type, None),
                (entry, 0),
                direct_snapshot,
                Some(pool),
                Construct::Value(value),
            )? {
                premises.push((entry, premise));
            }
        }
        if premises.len() > 1 {
            if !premises.is_sorted() {
                premises.sort();
            }
            premises.dedup();
        }
        Ok(premises)
    }

    /// True when any `Shape::Typed(ty)` strictly above `leaf`'s scalar slot
    /// carries direct `requires` clauses (fails closed to `true` on error).
    fn path_has_any_direct_clause(&self, leaf: &Lineage, concerns: Construct) -> Checked<bool> {
        let mut found = false;
        let ancestors = &leaf.segments[..leaf.segments.len().saturating_sub(1)];
        let result = self.shape_with(leaf.root, ancestors, concerns, |shape, _| {
            if let Shape::Typed(structural_type) = *shape
                && self.plan.type_clauses.has_direct(structural_type)
            {
                found = true;
            }
            Ok(true)
        });
        match result {
            Ok(Some(Shape::Typed(structural_type))) => {
                Ok(found || self.plan.type_clauses.has_direct(structural_type))
            }
            Ok(Some(_)) => Ok(found),
            Ok(None) | Err(_) => Ok(true),
        }
    }

    fn push_formal_clause_owners(
        &self,
        scope: FormalClauseOwnerScope,
        place: &mut Lineage,
        structural_type: StructuralTypeId,
        owners: &mut Vec<(BlockId, Lineage)>,
        visited: &mut Vec<StructuralTypeId>,
    ) -> Checked<()> {
        let FormalClauseOwnerScope {
            block,
            has_whole_qualifications,
            has_projected_qualifications,
            concerns,
        } = scope;
        if visited.contains(&structural_type) {
            return Ok(());
        }
        let check_domain = (has_whole_qualifications && place.segments.is_empty())
            || (has_projected_qualifications && !place.segments.is_empty());
        let subtree_has_clauses = self.plan.type_clauses.has_subtree(structural_type);
        if !check_domain && !has_projected_qualifications && !subtree_has_clauses {
            return Ok(());
        }
        visited.push(structural_type);
        let has_clauses = self.plan.type_clauses.has_direct(structural_type);
        let has_domains = check_domain
            && !self
                .declared_domain_predicates(place, structural_type, concerns)?
                .is_empty();
        if has_clauses || has_domains {
            owners.push((block, place.clone()));
        }
        let skip_children = !has_projected_qualifications && !subtree_has_clauses;
        if !skip_children {
            match &self.declaration(structural_type, concerns)?.shape {
                StructuralTypeShape::Record { fields, .. } => {
                    for field in fields {
                        if field.relevance.is_erased() {
                            continue;
                        }
                        if let StructuralFieldType::Structural(nested) = field.field_type {
                            place.segments.push(Segment::Field(field.id));
                            self.push_formal_clause_owners(scope, place, nested, owners, visited)?;
                            place.segments.pop();
                        }
                    }
                }
                StructuralTypeShape::Reference { referent, access }
                    if terminal_psi::structural_access_covers(
                        *access,
                        terminal_psi::StructuralAccess::SharedBorrow,
                    ) =>
                {
                    place.segments.push(Segment::Referent);
                    self.push_formal_clause_owners(scope, place, *referent, owners, visited)?;
                    place.segments.pop();
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {}
            }
        }
        visited.pop();
        Ok(())
    }
}

/// Post-call snapshot bindings for `returned_type_premises`: resolves direct
/// post-call scalar and case snapshots from `boundaries.call_values` /
/// `boundaries.call_case_values` in O(log N) without allocating a `Reaching`
/// walk or `Lineage`, and delegates non-snapshot observations to `Held`.
struct ReturnedOwner<'s, 'a> {
    storage: &'s Storage<'a>,
    references: &'s mut DescriptorAnalysis<'a>,
    tables: &'s MachineTables,
    block: BlockId,
    up_to: usize,
    concerns: Construct,
    operation: OperationId,
    owner_root: PlaceId,
    owner_place: ExactPlaceId,
    owner_type: StructuralTypeId,
    owner_has_referent: bool,
    owner_depth: usize,
    owner_lineage: &'s mut Option<Lineage>,
    call_values: &'s [(ExactPlaceId, ValueId)],
    call_cases: &'s [CaseName],
    owner_established_by_call: bool,
    owner_is_direct_established: bool,
}

impl<'s, 'a> ReturnedOwner<'s, 'a> {
    fn ensure_lineage(&mut self) -> Result<&Lineage, crate::Unbound> {
        if self.owner_lineage.is_none() {
            let computed = lineage(self.storage.machine, &self.tables.places, self.owner_place)
                .map_err(crate::Unbound::Refused)?;
            *self.owner_lineage = Some(computed);
        }
        Ok(self.owner_lineage.as_ref().expect("initialized lineage"))
    }

    fn with_held<R>(
        &mut self,
        run: impl FnOnce(&mut Held<'_, 'a>) -> Result<R, crate::Unbound>,
    ) -> Result<R, crate::Unbound> {
        if self.owner_lineage.is_none() {
            let computed = lineage(self.storage.machine, &self.tables.places, self.owner_place)
                .map_err(crate::Unbound::Refused)?;
            *self.owner_lineage = Some(computed);
        }
        let place = self.owner_lineage.as_ref().expect("initialized lineage");
        let mut held = Held {
            point: Some(ProgramPoint::AfterOperation(self.operation)),
            storage: self.storage,
            references: self.references,
            tables: self.tables,
            place,
            block: self.block,
            up_to: self.up_to,
            concerns: self.concerns,
            recast_bounds: None,
        };
        run(&mut held)
    }

    fn direct_call_snapshot_value(
        &mut self,
        leaf: &Lineage,
        scalar_type: ScalarType,
    ) -> Result<Option<ScalarTerm>, crate::Unbound> {
        let storage = self.storage;
        let concerns = self.concerns;
        if leaf.segments.contains(&Segment::Referent)
            || !self.owner_established_by_call
            || leaf.root != self.owner_root
        {
            return Ok(None);
        }
        let owner_segments_match = {
            let owner = self.ensure_lineage()?;
            leaf.segments.len() >= owner.segments.len()
                && leaf.segments.starts_with(&owner.segments)
        };
        let exact = if owner_segments_match {
            let owner_len = self
                .owner_lineage
                .as_ref()
                .expect("initialized lineage")
                .segments
                .len();
            let mut at = self.owner_place;
            let mut resolved = Some(at);
            for segment in &leaf.segments[owner_len..] {
                let row = self
                    .tables
                    .places
                    .checked(at, storage.machine, concerns)
                    .map_err(crate::Unbound::Refused)?;
                let Some(child) = row.child(&self.tables.places, *segment) else {
                    resolved = None;
                    break;
                };
                at = child;
                resolved = Some(at);
            }
            resolved
        } else {
            storage
                .interned(self.tables, leaf, concerns)
                .map_err(crate::Unbound::Refused)?
        };
        if let Some(exact) = exact
            && let Ok(position) = self
                .call_values
                .binary_search_by_key(&exact, |(place, _)| *place)
        {
            let value = self.call_values[position].1;
            let held_type = self
                .tables
                .values
                .checked(value, storage.machine, concerns)
                .map_err(crate::Unbound::Refused)?
                .scalar_type;
            if held_type == scalar_type {
                // `initial_contents_are_declared` already validated every
                // `call_values` leaf's exact scalar shape against its row type.
                return Ok(Some(ScalarTerm::value(value, scalar_type)));
            }
        }
        if !matches!(
            storage.shape(leaf, concerns).map_err(crate::Unbound::Refused)?,
            Shape::Scalar(declared) if declared == scalar_type
        ) {
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "a clause names storage with another scalar type",
            )));
        }
        Ok(None)
    }

    fn direct_call_observation(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        append_extent: bool,
        scalar_type: ScalarType,
    ) -> Result<Option<ScalarTerm>, crate::Unbound> {
        let storage = self.storage;
        let concerns = self.concerns;
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "a data clause names storage other than its own value",
            )));
        }
        if !self.owner_established_by_call || self.owner_has_referent {
            return Ok(None);
        }
        let mut at = self.owner_place;
        for segment in path {
            let step = match segment {
                CanonicalStructuralPathSegment::Field(field) => Segment::Field(*field),
                CanonicalStructuralPathSegment::Case(case) => Segment::Case(*case),
                CanonicalStructuralPathSegment::FixedIndex(position) => {
                    Segment::FixedIndex(*position)
                }
                CanonicalStructuralPathSegment::Referent => return Ok(None),
            };
            let row = self
                .tables
                .places
                .checked(at, storage.machine, concerns)
                .map_err(crate::Unbound::Refused)?;
            let Some(child) = row.child(&self.tables.places, step) else {
                return Ok(None);
            };
            at = child;
        }
        if append_extent {
            let row = self
                .tables
                .places
                .checked(at, storage.machine, concerns)
                .map_err(crate::Unbound::Refused)?;
            let Some(child) = row.child(&self.tables.places, Segment::Extent) else {
                return Ok(None);
            };
            at = child;
        }
        if let Ok(position) = self
            .call_values
            .binary_search_by_key(&at, |(place, _)| *place)
        {
            let value = self.call_values[position].1;
            let held_type = self
                .tables
                .values
                .checked(value, storage.machine, concerns)
                .map_err(crate::Unbound::Refused)?
                .scalar_type;
            if held_type == scalar_type {
                return Ok(Some(ScalarTerm::value(value, scalar_type)));
            }
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "a clause names storage with another scalar type",
            )));
        }
        Ok(None)
    }

    fn observation(
        &mut self,
        leaf: &Lineage,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if let Some(term) = self.direct_call_snapshot_value(leaf, scalar_type)? {
            return Ok(term);
        }
        if self.owner_is_direct_established
            && leaf.root == self.owner_root
            && !leaf.segments.contains(&Segment::Referent)
            && !matches!(leaf.segments.last(), Some(Segment::Extent))
        {
            let starts_with_owner = {
                let owner = self.ensure_lineage()?;
                leaf.segments.starts_with(&owner.segments)
            };
            if starts_with_owner {
                return Err(crate::Unbound::Unproved(
                    "the clause's observation has no reaching value identity",
                ));
            }
        }
        let _ = (self.operation, self.owner_depth);
        self.with_held(|held| held.observation(leaf, scalar_type))
    }
}

impl crate::Bindings for ReturnedOwner<'_, '_> {
    type Error = crate::Unbound;

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        super::super::clause_input(
            self.storage.machine,
            self.concerns,
            self.tables,
            value,
            scalar_type,
        )
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data predicate has no invocation-entry contents",
            )));
        }
        if let Some(term) = self.direct_call_observation(root, path, false, scalar_type)? {
            return Ok(term);
        }
        if self.owner_is_direct_established
            && !path.contains(&CanonicalStructuralPathSegment::Referent)
        {
            if !matches!(
                self.storage
                    .shape_from_typed(self.owner_type, path, false, self.concerns)
                    .map_err(crate::Unbound::Refused)?,
                Shape::Scalar(declared) if declared == scalar_type
            ) {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    self.concerns,
                    "a clause names storage with another scalar type",
                )));
            }
            return Err(crate::Unbound::Unproved(
                "the clause's observation has no reaching value identity",
            ));
        }
        let leaf = self.with_held(|held| held.beneath(root, path))?;
        self.observation(&leaf, scalar_type)
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        if path
            .iter()
            .all(|step| matches!(step, semantic_vocabulary::ScalarReadProjection::Static(_)))
        {
            let mut canonical = Vec::with_capacity(path.len());
            for step in path {
                if let semantic_vocabulary::ScalarReadProjection::Static(segment) = step {
                    canonical.push(*segment);
                }
            }
            return self.field(version, root, &canonical, value_type);
        }
        self.with_held(|held| held.structural_read(version, root, path, value_type))
    }

    fn field_alternatives(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<GoalValues, Self::Error> {
        self.with_held(|held| held.field_alternatives(version, root, path, scalar_type))
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        let target_type = ScalarType::Integer(scalar_type);
        if let Some(term) = self.direct_call_observation(root, path, true, target_type)? {
            return Ok(term);
        }
        if self.owner_is_direct_established
            && !path.contains(&CanonicalStructuralPathSegment::Referent)
        {
            let is_fixed_array = matches!(
                self.storage
                    .shape_from_typed(self.owner_type, path, false, self.concerns)
                    .map_err(crate::Unbound::Refused)?,
                Shape::Typed(ty)
                    if matches!(
                        self.storage
                            .declaration(ty, self.concerns)
                            .map_err(crate::Unbound::Refused)?
                            .shape,
                        StructuralTypeShape::FixedArray { .. }
                    )
            );
            if !is_fixed_array {
                if !matches!(
                    self.storage
                        .shape_from_typed(self.owner_type, path, true, self.concerns)
                        .map_err(crate::Unbound::Refused)?,
                    Shape::Scalar(declared) if declared == target_type
                ) {
                    return Err(crate::Unbound::Refused(self.storage.foreign(
                        self.concerns,
                        "a clause names storage with another scalar type",
                    )));
                }
                return Err(crate::Unbound::Unproved(
                    "the clause's observation has no reaching value identity",
                ));
            }
        }
        let mut leaf = self.with_held(|held| held.beneath(root, path))?;
        leaf.segments.push(Segment::Extent);
        if let Some(term) = self.direct_call_snapshot_value(&leaf, target_type)? {
            return Ok(term);
        }
        leaf.segments.pop();
        self.with_held(|held| held.extent_of(&leaf, scalar_type))
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        self.with_held(|held| held.byte_predicate(predicate, root, path))
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        self.with_held(|held| held.byte_contents(version, root, path))
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Self::Error> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                self.concerns,
                "a data clause names storage other than its own value",
            )));
        }
        if self.owner_established_by_call
            && !self.owner_has_referent
            && !path.contains(&CanonicalStructuralPathSegment::Referent)
        {
            if !self.call_cases.is_empty() {
                let mut at = Some(self.owner_place);
                for segment in path {
                    let step = match segment {
                        CanonicalStructuralPathSegment::Field(field) => Segment::Field(*field),
                        CanonicalStructuralPathSegment::Case(case_id) => Segment::Case(*case_id),
                        CanonicalStructuralPathSegment::FixedIndex(position) => {
                            Segment::FixedIndex(*position)
                        }
                        CanonicalStructuralPathSegment::Referent => {
                            at = None;
                            break;
                        }
                    };
                    let current = at.expect("checked Some");
                    let row = self
                        .tables
                        .places
                        .checked(current, self.storage.machine, self.concerns)
                        .map_err(crate::Unbound::Refused)?;
                    at = row.child(&self.tables.places, step);
                    if at.is_none() {
                        break;
                    }
                }
                if let Some(exact) = at
                    && let Some(name) = case_name(self.call_cases, exact, case)
                {
                    return Ok(crate::CaseAnswer::Named(name));
                }
            }
            if self.owner_is_direct_established
                && !path
                    .iter()
                    .any(|segment| matches!(segment, CanonicalStructuralPathSegment::Case(_)))
                && let Ok(Shape::Typed(sum_type)) =
                    self.storage
                        .shape_from_typed(self.owner_type, path, false, self.concerns)
                && let Ok(decl) = self.storage.declaration(sum_type, self.concerns)
                && let Some(cases) = decl.shape.sum_cases()
            {
                if cases.len() == 1 && cases[0].id == case {
                    return Ok(crate::CaseAnswer::Holds(true));
                }
                if cases.len() > 1 && cases.iter().any(|declared| declared.id == case) {
                    return Err(crate::Unbound::Unproved(
                        "which case a returned value holds is not established by structure",
                    ));
                }
            }
        }
        let sum = self.with_held(|held| held.beneath(root, path))?;
        self.with_held(|held| held.case_of(&sum, case))
    }
}

/// The names of a data type's `requires` clause or declared domain predicate
/// for the value the formal place `place` held where its owner was entered:
/// each field its entry content value, and each readable invocation-formal sum
/// its entry case name.
struct EntryOwner<'s, 'a> {
    storage: &'s Storage<'a>,
    tables: &'s MachineTables,
    owner_root: PlaceId,
    place: &'s mut Option<Lineage>,
    owner_place: Option<ExactPlaceId>,
    owner_type: StructuralTypeId,
    had_unbound_case: bool,
}

impl EntryOwner<'_, '_> {
    fn ensure_lineage(&mut self) -> Result<&Lineage, crate::Unbound> {
        if self.place.is_none() {
            let exact = self.owner_place.expect("lazy entry owner has exact place");
            let computed = lineage(self.storage.machine, &self.tables.places, exact)
                .map_err(crate::Unbound::Refused)?;
            *self.place = Some(computed);
        }
        Ok(self.place.as_ref().expect("initialized entry lineage"))
    }

    fn beneath(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a data clause names storage other than its own value",
            )));
        }
        let base = self.ensure_lineage()?.clone();
        extended(base, path)
    }

    fn direct_entry_observation(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        append_extent: bool,
        scalar_type: ScalarType,
    ) -> Result<Option<ScalarTerm>, crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a data clause names storage other than its own value",
            )));
        }
        let Some(mut at) = self.owner_place else {
            return Ok(None);
        };
        for segment in path {
            let step = match segment {
                CanonicalStructuralPathSegment::Field(field) => Segment::Field(*field),
                CanonicalStructuralPathSegment::Case(case) => Segment::Case(*case),
                CanonicalStructuralPathSegment::FixedIndex(position) => {
                    Segment::FixedIndex(*position)
                }
                CanonicalStructuralPathSegment::Referent => Segment::Referent,
            };
            let row = self
                .tables
                .places
                .checked(at, self.storage.machine, Construct::Machine)
                .map_err(crate::Unbound::Refused)?;
            let Some(child) = row.child(&self.tables.places, step) else {
                return Ok(None);
            };
            at = child;
        }
        if append_extent {
            let row = self
                .tables
                .places
                .checked(at, self.storage.machine, Construct::Machine)
                .map_err(crate::Unbound::Refused)?;
            let Some(child) = row.child(&self.tables.places, Segment::Extent) else {
                return Ok(None);
            };
            at = child;
        }
        let Some(held) = self
            .storage
            .boundaries
            .entry
            .get(index(at.get()))
            .copied()
            .flatten()
        else {
            return Ok(None);
        };
        let held_type = self
            .tables
            .values
            .checked(held, self.storage.machine, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
            .scalar_type;
        if held_type != scalar_type {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a formal's field holds a value of another type than its clause term",
            )));
        }
        Ok(Some(ScalarTerm::value(held, scalar_type)))
    }

    fn observation(
        &self,
        leaf: &Lineage,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let storage = self.storage;
        let concerns = Construct::Machine;
        if !matches!(
            storage
                .shape(leaf, concerns)
                .map_err(crate::Unbound::Refused)?,
            Shape::Scalar(declared) if declared == scalar_type
        ) {
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "a clause names storage with another scalar type",
            )));
        }
        let held = storage
            .interned(self.tables, leaf, concerns)
            .map_err(crate::Unbound::Refused)?
            .and_then(|place| storage.boundaries.entry.get(index(place.get())).copied())
            .flatten()
            .ok_or(crate::Unbound::Unproved(
                "no operation names the field, so its entry content has no value identity",
            ))?;
        let held_type = self
            .tables
            .values
            .checked(held, storage.machine, concerns)
            .map_err(crate::Unbound::Refused)?
            .scalar_type;
        if held_type != scalar_type {
            return Err(crate::Unbound::Refused(storage.foreign(
                concerns,
                "a formal's field holds a value of another type than its clause term",
            )));
        }
        Ok(ScalarTerm::value(held, scalar_type))
    }
}

impl crate::Bindings for EntryOwner<'_, '_> {
    type Error = crate::Unbound;
    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.storage.validate_float_meaning_source(source)
    }

    fn value(
        &mut self,
        value: ValueId,
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        super::super::clause_input(
            self.storage.machine,
            Construct::Machine,
            self.tables,
            value,
            scalar_type,
        )
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a data predicate has no invocation-entry contents",
            )));
        }
        if let Some(term) = self.direct_entry_observation(root, path, false, scalar_type)? {
            return Ok(term);
        }
        if self.owner_place.is_some() {
            if !matches!(
                self.storage
                    .shape_from_typed(self.owner_type, path, false, Construct::Machine)
                    .map_err(crate::Unbound::Refused)?,
                Shape::Scalar(declared) if declared == scalar_type
            ) {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    Construct::Machine,
                    "a clause names storage with another scalar type",
                )));
            }
            return Err(crate::Unbound::Unproved(
                "no operation names the field, so its entry content has no value identity",
            ));
        }
        let leaf = self.beneath(root, path)?;
        self.observation(&leaf, scalar_type)
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if version != semantic_vocabulary::ContentPlaceVersion::Current {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a data predicate has no invocation-entry contents",
            )));
        }
        if self.owner_place.is_some()
            && path.iter().all(|step| {
                matches!(
                    step,
                    semantic_vocabulary::ScalarReadProjection::Static(_)
                        | semantic_vocabulary::ScalarReadProjection::Referent
                )
            })
        {
            let mut canonical = Vec::with_capacity(path.len());
            for step in path {
                match step {
                    semantic_vocabulary::ScalarReadProjection::Static(segment) => {
                        canonical.push(*segment);
                    }
                    semantic_vocabulary::ScalarReadProjection::Referent => {
                        canonical.push(CanonicalStructuralPathSegment::Referent);
                    }
                    semantic_vocabulary::ScalarReadProjection::Extent
                    | semantic_vocabulary::ScalarReadProjection::Alignment
                    | semantic_vocabulary::ScalarReadProjection::Index(_) => unreachable!(),
                }
            }
            return self.field(version, root, &canonical, value_type);
        }
        let mut actual = self.beneath(root, &[])?;
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self
                .storage
                .bind_alignment(self.tables, &actual, location, value_type);
        }
        let entry = ProgramPoint::BlockEntry(self.storage.lowered.entry);
        for (offset, step) in path.iter().enumerate() {
            let segment = match step {
                semantic_vocabulary::ScalarReadProjection::Static(segment) => {
                    actual = extended(actual, std::slice::from_ref(segment))?;
                    continue;
                }
                semantic_vocabulary::ScalarReadProjection::Referent => Segment::Referent,
                semantic_vocabulary::ScalarReadProjection::Extent => Segment::Extent,
                semantic_vocabulary::ScalarReadProjection::Alignment => {
                    return Err(crate::Unbound::Refused(self.storage.foreign(
                        Construct::Machine,
                        "location alignment must terminate a storage read",
                    )));
                }
                semantic_vocabulary::ScalarReadProjection::Index(term) => {
                    let crosses_referent = path[offset + 1..]
                        .contains(&semantic_vocabulary::ScalarReadProjection::Referent);
                    super::super::reads::read_selectors::index_segment(
                        self.storage,
                        self.tables,
                        &actual,
                        term,
                        entry,
                        crosses_referent,
                    )?
                }
            };
            actual.segments.push(segment);
        }
        self.observation(&actual, value_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let target_type = ScalarType::Integer(scalar_type);
        if let Some(term) = self.direct_entry_observation(root, path, true, target_type)? {
            return Ok(term);
        }
        if self.owner_place.is_some() {
            if !matches!(
                self.storage
                    .shape_from_typed(self.owner_type, path, true, Construct::Machine)
                    .map_err(crate::Unbound::Refused)?,
                Shape::Scalar(declared) if declared == target_type
            ) {
                return Err(crate::Unbound::Refused(self.storage.foreign(
                    Construct::Machine,
                    "a clause names storage with another scalar type",
                )));
            }
            return Err(crate::Unbound::Unproved(
                "no operation names the field, so its entry content has no value identity",
            ));
        }
        let mut leaf = self.beneath(root, path)?;
        leaf.segments.push(Segment::Extent);
        self.observation(&leaf, target_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, crate::Unbound> {
        let actual = self.beneath(root, path)?;
        let readable = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            actual.root,
        )
        .is_some_and(|formal| {
            terminal_psi::structural_access_covers(
                formal.access,
                terminal_psi::StructuralAccess::SharedBorrow,
            )
        });
        let shared_view = match self
            .storage
            .shape(&actual, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
        {
            Shape::View => true,
            Shape::Typed(ty) => self
                .storage
                .module
                .structural_type(ty)
                .is_some_and(|ty| ty.shape.is_shared_readable_byte_view()),
            Shape::ArrayWindow { .. } | Shape::Scalar(_) | Shape::Atomic(_) | Shape::Payload(_) => {
                false
            }
        };
        if !readable || !shared_view {
            return Err(crate::Unbound::Unproved(
                "a byte predicate at entry requires a readable formal's shared byte view",
            ));
        }
        let Some(canonical) = actual
            .segments
            .iter()
            .map(super::super::bindings::canonical_segment)
            .collect::<Option<Vec<_>>>()
        else {
            return Err(crate::Unbound::Unproved(
                "a byte predicate at entry requires a canonical storage path",
            ));
        };
        Ok(ScalarTerm::byte_sequence_predicate(
            predicate,
            actual.root,
            canonical,
        ))
    }

    fn byte_contents(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, crate::Unbound> {
        let Some(fixed) = super::super::bindings::fixed_read_segments(path) else {
            return Err(crate::Unbound::Unproved(
                "a byte-contents observation at entry requires a canonical storage path",
            ));
        };
        let actual = self.beneath(root, &fixed)?;
        let readable = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            actual.root,
        )
        .is_some_and(|formal| formal.access != terminal_psi::StructuralAccess::WriteOnlyBorrow);
        if !readable {
            return Err(crate::Unbound::Unproved(
                "a byte-contents observation at entry requires a readable formal",
            ));
        }
        let Some(canonical) = actual
            .segments
            .iter()
            .map(|segment| {
                super::super::bindings::canonical_segment(segment)
                    .map(semantic_vocabulary::ScalarReadProjection::Static)
            })
            .collect::<Option<Vec<_>>>()
        else {
            return Err(crate::Unbound::Unproved(
                "a byte-contents observation at entry requires a canonical storage path",
            ));
        };
        Ok(semantic_vocabulary::ByteContentsClauseValue::Observation {
            version: semantic_vocabulary::ContentPlaceVersion::Entry,
            root: actual.root,
            path: canonical,
        })
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a data clause names storage other than its own value",
            )));
        }
        let readable = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            self.owner_root,
        )
        .is_some_and(|formal| {
            terminal_psi::structural_access_covers(
                formal.access,
                terminal_psi::StructuralAccess::SharedBorrow,
            )
        });
        if !readable {
            self.had_unbound_case = true;
            return Err(crate::Unbound::Unproved(
                "which case a write-only or non-entry formal holds is not established at entry",
            ));
        }
        if let Some(mut at) = self.owner_place {
            let mut resolved = Some(at);
            for segment in path {
                let step = match segment {
                    CanonicalStructuralPathSegment::Field(field) => Segment::Field(*field),
                    CanonicalStructuralPathSegment::Case(case_id) => Segment::Case(*case_id),
                    CanonicalStructuralPathSegment::FixedIndex(position) => {
                        Segment::FixedIndex(*position)
                    }
                    CanonicalStructuralPathSegment::Referent => Segment::Referent,
                };
                let row = self
                    .tables
                    .places
                    .checked(at, self.storage.machine, Construct::Machine)
                    .map_err(crate::Unbound::Refused)?;
                let Some(child) = row.child(&self.tables.places, step) else {
                    resolved = None;
                    break;
                };
                at = child;
                resolved = Some(at);
            }
            if let Some(exact) = resolved
                && let Some(name) = case_name(&self.storage.boundaries.entry_cases, exact, case)
            {
                return Ok(crate::CaseAnswer::Named(name));
            }
        }
        let place = self.beneath(root, path)?;
        match self
            .storage
            .interned(self.tables, &place, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
            .and_then(|exact| case_name(&self.storage.boundaries.entry_cases, exact, case))
            .map(crate::CaseAnswer::Named)
        {
            Some(answer) => Ok(answer),
            None => {
                if !place.segments.contains(&Segment::Referent)
                    && !place
                        .segments
                        .iter()
                        .any(|segment| matches!(segment, Segment::Case(_)))
                    && let Ok(Shape::Typed(sum_type)) =
                        self.storage.shape(&place, Construct::Machine)
                    && let Ok(decl) = self.storage.declaration(sum_type, Construct::Machine)
                    && let Some(cases) = decl.shape.sum_cases()
                {
                    if cases.len() == 1 && cases[0].id == case {
                        return Ok(crate::CaseAnswer::Holds(true));
                    }
                    if cases.len() > 1 && cases.iter().any(|declared| declared.id == case) {
                        return Err(crate::Unbound::Unproved(
                            "which case a formal holds at entry is not established by structure",
                        ));
                    }
                }
                self.had_unbound_case = true;
                Err(crate::Unbound::Unproved(
                    "which case a formal holds at entry is not established by structure",
                ))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use terminal_check_tables::obligations::ObligationKind;

    fn judge(source: &str) -> Vec<crate::RouteVerdict> {
        crate::test_pipeline::judge_compilation_source(source, None)
    }

    #[test]
    fn data_requires_alignment_supplies_entry_premise_for_shared_owned_and_nested_formals() {
        let shared = r#"
            public data Aligned<'s> requires align_of(self.cell) >= 4u64 {
                cell: @'s u64;
            }
            public machine forward<'s>(a: @Aligned<'s>) -> u64
            ensures result >= BOUND {
                align_of(a.cell)
            }
        "#;
        let owned = r#"
            public data Aligned<'s> requires align_of(self.cell) >= 4u64 {
                cell: @'s u64;
            }
            public machine forward<'s>(a: Aligned<'s>) -> u64
            ensures result >= BOUND {
                align_of(a.cell)
            }
        "#;
        let nested = r#"
            public data Aligned<'s> requires align_of(self.cell) >= 4u64 {
                cell: @'s u64;
            }
            public data Wrapper<'s> {
                inner: Aligned<'s>;
            }
            public machine forward<'s>(w: @Wrapper<'s>) -> u64
            ensures result >= BOUND {
                align_of(w.inner.cell)
            }
        "#;
        for (label, template) in [("shared", shared), ("owned", owned), ("nested", nested)] {
            let positive = judge(&template.replace("BOUND", "4u64"));
            assert!(
                positive
                    .iter()
                    .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
                "{label} positive must accept: {positive:?}"
            );
            let negative = judge(&template.replace("BOUND", "8u64"));
            assert!(
                negative.iter().any(|verdict| matches!(
                    verdict,
                    crate::RouteVerdict::Rejected { unproved, .. }
                        if unproved
                            .iter()
                            .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
                )),
                "{label} negative must reject at NormalGuarantee: {negative:?}"
            );
        }

        // Writing a mutable parameter invalidates crossing its descriptors for
        // alignment observations, so the entry alignment premise is not kept.
        let mutated = r#"
            public data Aligned<'s> requires align_of(self.cell) >= 4u64 {
                cell: @'s u64;
            }
            public data Wrapper<'s> {
                inner: Aligned<'s>;
                count: u64;
            }
            public machine mutated<'s>(w: @mutable Wrapper<'s>) -> u64
            ensures result >= 4u64 {
                w.count = 1u64;
                align_of(w.inner.cell)
            }
        "#;
        let mutated_verdict = judge(mutated);
        assert!(
            mutated_verdict.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            )),
            "writing a mutable parameter must not preserve its entry alignment premise: {mutated_verdict:?}"
        );
    }

    fn judge_with_byte_observation(source: &str) -> Vec<crate::RouteVerdict> {
        crate::test_pipeline::judge_compilation_with_byte_observation(source)
    }

    #[test]
    fn data_requires_byte_predicate_supplies_entry_premise_and_rejects_unconstrained_twin() {
        let constrained = r#"
            public data AsciiWrap<'a>
            requires |byte_observation|::ascii_only(self.bytes) {
                bytes: @'a [u8];
                count: u64;
            }
            public machine preserve<'a>(w: @AsciiWrap<'a>) -> u64
            ensures |byte_observation|::ascii_only(w.bytes) {
                w.count
            }
        "#;
        let positive = judge_with_byte_observation(constrained);
        assert!(
            positive
                .iter()
                .all(|verdict| matches!(verdict, crate::RouteVerdict::Accepted(_))),
            "data requires byte predicate must supply entry premise on shared formal: {positive:?}"
        );

        let unconstrained =
            constrained.replace("requires |byte_observation|::ascii_only(self.bytes)", "");
        let negative = judge_with_byte_observation(&unconstrained);
        assert!(
            negative.iter().any(|verdict| matches!(
                verdict,
                crate::RouteVerdict::Rejected { unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            )),
            "unconstrained wrapper must reject at NormalGuarantee: {negative:?}"
        );
    }

    #[test]
    fn returned_and_mutable_argument_type_premises_preserve_post_call_invariants() {
        let valid = r#"
            data Range [copy]
            requires self.lo <= self.hi {
                lo: u64;
                hi: u64;
            }
            machine make_range(x: u64) -> Range {
                Range { lo: x, hi: x }
            }
            machine bump_range(target: @mutable Range) -> u64 {
                target.lo = 2u64;
                target.hi = 5u64;
                target.hi
            }
            machine entry(x: u64) -> u64
            ensures result == 1u64 {
                let current: Range = make_range(x);
                let _hi: u64 = bump_range(@mutable current);
                transition current.lo <= current.hi {
                    true -> 1u64,
                    false -> 0u64
                }
            }
        "#;
        let positive =
            crate::judge(Ok(crate::test_pipeline::lower_entry_with_core(valid))).unwrap();
        assert!(
            matches!(positive, crate::RouteVerdict::Accepted(_)),
            "returned and mutable-argument data requires invariants must hold after call: {positive:?}"
        );

        let unconstrained = valid.replace("requires self.lo <= self.hi ", "");
        let negative = crate::judge(Ok(crate::test_pipeline::lower_entry_with_core(
            &unconstrained,
        )))
        .unwrap();
        assert!(
            matches!(
                negative,
                crate::RouteVerdict::Rejected { ref unproved, .. }
                    if unproved
                        .iter()
                        .any(|row| matches!(row.kind, ObligationKind::NormalGuarantee { .. }))
            ),
            "unconstrained return/mutable-argument twin must reject at NormalGuarantee: {negative:?}"
        );
    }
}
