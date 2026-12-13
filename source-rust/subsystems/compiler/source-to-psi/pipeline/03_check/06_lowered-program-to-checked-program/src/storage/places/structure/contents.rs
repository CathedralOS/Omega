//! Authenticate logical storage snapshots at their owner's entry or an exact
//! call's normal return. Names alone establish no value or type guarantee.

use terminal_check_tables::values::ValueOrigin;

use super::super::*;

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

    pub(in crate::storage::places) fn initial_contents_are_declared(
        &mut self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<()> {
        for (value, row) in tables.values.iter() {
            if let ValueOrigin::StorageCase { place, case, after } = row.origin {
                self.case_name_is_declared(tables, value, row.scalar_type, place, case, after)?;
                continue;
            }
            let ValueOrigin::StorageContent { place, after } = row.origin else {
                continue;
            };
            let concerns = Construct::Value(value);
            let leaf = lineage(self.machine, &tables.places, place)?;
            let owner = self.root_kind(leaf.root, concerns)?;
            let bound_at_entry = || {
                leaf.segments.iter().all(|&segment| {
                    terminal_check_tables::bindings::entry_snapshot_segment(
                        segment,
                        owner,
                        &tables.values,
                    )
                })
            };
            let (supported, block_entry) = match after {
                None => match owner {
                    StructuralPlaceKind::Parameter { .. } => (bound_at_entry(), None),
                    StructuralPlaceKind::BlockParameter { block, .. } => (
                        terminal_psi::StructuralParameterDeclaration::find_by_place(
                            &self.block(block)?.structural_parameters,
                            leaf.root,
                        )
                        .is_some_and(|formal| {
                            terminal_psi::structural_access_covers(
                                formal.access,
                                terminal_psi::StructuralAccess::SharedBorrow,
                            )
                        }) && bound_at_entry(),
                        Some(block),
                    ),
                    _ => (false, None),
                },
                Some(call) => {
                    self.call_content_boundary(tables, call, &leaf, concerns)?;
                    (true, None)
                }
            };
            if !supported
                || !matches!(self.shape(&leaf, concerns)?, Shape::Scalar(declared) if declared == row.scalar_type)
            {
                return Err(self.foreign(concerns,
                    "an initial content value of storage that is no scalar leaf of a formal or declared call result"));
            }
            if let Some(block) = block_entry {
                // A scalar behind a provider reference is fresh on every read:
                // its permission names no address a later read could observe.
                if let Some(at) = self.descriptor_position((block, 0))
                    && self
                        .provider_referent(references, &leaf, at, concerns)?
                        .is_some()
                {
                    continue;
                }
                // A borrowed formal has the same backing as its incoming
                // loan. Use that backing for reads and overlapping writes.
                let backed = self.backing(references, &leaf, block, 0, concerns)?;
                self.forming().observations[index(block.get())]
                    .record_entry_raw(backed.place, value);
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
    fn case_name_is_declared(
        &self,
        tables: &MachineTables,
        value: ValueId,
        scalar_type: ScalarType,
        place: ExactPlaceId,
        case: StructuralCaseId,
        after: Option<OperationId>,
    ) -> Checked<()> {
        let concerns = Construct::Value(value);
        let sum = lineage(self.machine, &tables.places, place)?;
        let supported = match after {
            None => {
                let owner = self.root_kind(sum.root, concerns)?;
                matches!(owner, StructuralPlaceKind::Parameter { .. })
                    && sum.segments.iter().all(|&segment| {
                        terminal_check_tables::bindings::entry_snapshot_segment(
                            segment,
                            owner,
                            &tables.values,
                        )
                    })
            }
            Some(call) => {
                self.call_content_boundary(tables, call, &sum, concerns)?;
                true
            }
        };
        let declared = match self.shape(&sum, concerns)? {
            Shape::Typed(sum_type) => matches!(
                &self.declaration(sum_type, concerns)?.shape,
                terminal_psi::sum_or_mixed_shape_pattern!(cases)
                    if cases.iter().any(|declared| declared.id == case)
            ),
            _ => false,
        };
        if !supported || !declared || scalar_type != ScalarType::Boolean {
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
        match tables.values.get(value).map(|row| row.origin) {
            Some(ValueOrigin::Operation(id)) => {
                let operation = self.operation(id, concerns)?;
                if self.read_source(operation)?.is_none() {
                    return Ok(None);
                }
                let (owner, _) = self.graph.locate(ProgramPoint::AfterOperation(id))?;
                Ok(Some(owner))
            }
            Some(ValueOrigin::StorageContent { place, after: None }) => {
                let leaf = lineage(self.machine, &tables.places, place)?;
                match self.root_kind(leaf.root, concerns)? {
                    StructuralPlaceKind::BlockParameter { block, .. } => Ok(Some(block)),
                    _ => Ok(None),
                }
            }
            _ => Ok(None),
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
    ) -> Checked<Vec<Proposition>> {
        let slot = index(operation.id.get());
        let values = self
            .boundaries
            .calls
            .get(slot)
            .map(Vec::as_slice)
            .unwrap_or_default();
        let cases = self
            .boundaries
            .call_cases
            .get(slot)
            .map(Vec::as_slice)
            .unwrap_or_default();
        if values.is_empty() && cases.is_empty() {
            return Ok(Vec::new());
        }
        let concerns = Construct::Operation(operation.id);
        let mut owners = Vec::new();
        for (place, _) in values {
            let leaf = lineage(self.machine, &tables.places, *place)?;
            let captured = self.call_content_boundary(tables, operation.id, &leaf, concerns)?;
            for length in captured.segments.len()..leaf.segments.len() {
                owners.push(Lineage {
                    root: leaf.root,
                    segments: leaf.segments[..length].to_vec(),
                });
            }
        }
        for case in cases {
            let sum = lineage(self.machine, &tables.places, case.place)?;
            let captured = self.call_content_boundary(tables, operation.id, &sum, concerns)?;
            for length in captured.segments.len()..=sum.segments.len() {
                if sum.segments[..length]
                    .iter()
                    .any(|segment| matches!(segment, Segment::Case(_)))
                {
                    break;
                }
                owners.push(Lineage {
                    root: sum.root,
                    segments: sum.segments[..length].to_vec(),
                });
            }
        }
        if owners.len() > 1 {
            if !owners.is_sorted_by(|left, right| {
                (left.root, &left.segments) <= (right.root, &right.segments)
            }) {
                owners.sort_by(|left, right| {
                    (left.root, &left.segments).cmp(&(right.root, &right.segments))
                });
            }
            owners.dedup();
        }
        let (block, up_to) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let mut premises = Vec::new();
        for owner in owners {
            let Shape::Typed(data) = self.shape(&owner, concerns)? else {
                continue;
            };
            for clause in self.clauses_of(data, concerns)? {
                let mut held = Held {
                    point: Some(ProgramPoint::AfterOperation(operation.id)),
                    storage: self,
                    references,
                    tables,
                    place: &owner,
                    block,
                    up_to,
                    concerns,
                    recast_bounds: None,
                };
                match crate::substitute(clause, &mut held) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push(premise),
                    Err(crate::Unbound::Unproved(_)) => {}
                    Err(unbound) => return Err(unbound.refusal(self.machine, concerns)),
                }
            }
            if !owner
                .segments
                .iter()
                .any(|segment| matches!(segment, Segment::Case(_)))
            {
                for predicate in self.declared_domain_predicates(&owner, data, concerns)? {
                    let mut held = Held {
                        point: Some(ProgramPoint::AfterOperation(operation.id)),
                        storage: self,
                        references,
                        tables,
                        place: &owner,
                        block,
                        up_to,
                        concerns,
                        recast_bounds: None,
                    };
                    let mut adapted = super::super::establishment::SubjectBindings {
                        subject: predicate.subject,
                        inner: &mut held,
                    };
                    match crate::substitute(&predicate.proposition, &mut adapted) {
                        Ok(Proposition::Truth | Proposition::Falsehood) => {}
                        Ok(premise) => premises.push(premise),
                        Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                        Err(crate::Unbound::Refused(refused)) => return Err(refused),
                    }
                }
            }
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
    pub(crate) fn entry_type_premises(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
    ) -> Checked<Vec<(BlockId, Proposition)>> {
        let entry = self.graph.entry();
        let mut premises = Vec::new();
        for (value, row) in tables.values.iter() {
            let ValueOrigin::StorageContent { place, after: None } = row.origin else {
                continue;
            };
            let leaf = lineage(self.machine, &tables.places, place)?;
            // Every formal arrives with an established value. Its standing
            // predicates apply to those entry versions, including the untouched
            // siblings of a write-only replacement. Observing storage requires
            // separate executable read permission.
            if terminal_psi::StructuralParameterDeclaration::find_by_place(
                &self.lowered.structural_parameters,
                leaf.root,
            )
            .is_none()
            {
                continue;
            }
            for premise in self.premises(
                references,
                tables,
                &leaf,
                (value, row.scalar_type, None),
                (entry, 0),
                Construct::Value(value),
            )? {
                premises.push((entry, premise));
            }
        }
        let concerns = Construct::Machine;
        let mut owners = Vec::new();
        for (slot, held) in self.boundaries.entry.iter().enumerate() {
            if held.is_none() {
                continue;
            }
            let place = ExactPlaceId::new(slot as u64 + 1)
                .ok_or_else(|| self.foreign(concerns, "a storage content identity overflow"))?;
            let leaf = lineage(self.machine, &tables.places, place)?;
            let (block, formals) = match self.root_kind(leaf.root, concerns)? {
                StructuralPlaceKind::Parameter { .. } => (
                    self.lowered.entry,
                    self.lowered.structural_parameters.as_slice(),
                ),
                StructuralPlaceKind::BlockParameter { block, .. } => {
                    (block, self.block(block)?.structural_parameters.as_slice())
                }
                _ => continue,
            };
            if terminal_psi::StructuralParameterDeclaration::find_by_place(formals, leaf.root)
                .is_none()
            {
                continue;
            }
            for length in 0..leaf.segments.len() {
                if leaf.segments[..length]
                    .iter()
                    .any(|segment| matches!(segment, Segment::Case(_)))
                {
                    break;
                }
                owners.push((
                    block,
                    Lineage {
                        root: leaf.root,
                        segments: leaf.segments[..length].to_vec(),
                    },
                ));
            }
        }
        for case in &self.boundaries.entry_cases {
            let sum = lineage(self.machine, &tables.places, case.place)?;
            if !matches!(
                self.root_kind(sum.root, concerns)?,
                StructuralPlaceKind::Parameter { .. }
            ) {
                continue;
            }
            if !terminal_psi::StructuralParameterDeclaration::find_by_place(
                &self.lowered.structural_parameters,
                sum.root,
            )
            .is_some_and(|formal| {
                terminal_psi::structural_access_covers(
                    formal.access,
                    terminal_psi::StructuralAccess::SharedBorrow,
                )
            }) {
                continue;
            }
            for length in 0..=sum.segments.len() {
                if sum.segments[..length]
                    .iter()
                    .any(|segment| matches!(segment, Segment::Case(_)))
                {
                    break;
                }
                owners.push((
                    self.lowered.entry,
                    Lineage {
                        root: sum.root,
                        segments: sum.segments[..length].to_vec(),
                    },
                ));
            }
        }
        // A formal whose clauses observe non-scalar properties such as
        // `align_of(self.cell)` has no entry scalar leaf in `boundaries.entry`.
        // Seed every readable formal (and nested records or shared references)
        // that declares a data clause or domain predicate.
        let mut visited = Vec::new();
        for formal in &self.lowered.structural_parameters {
            if !terminal_psi::structural_access_covers(
                formal.access,
                terminal_psi::StructuralAccess::SharedBorrow,
            ) {
                continue;
            }
            let mut place = Lineage {
                root: formal.place,
                segments: Vec::new(),
            };
            self.push_formal_clause_owners(
                self.lowered.entry,
                &mut place,
                formal.structural_type,
                concerns,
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
                let mut place = Lineage {
                    root: formal.place,
                    segments: Vec::new(),
                };
                self.push_formal_clause_owners(
                    block.id,
                    &mut place,
                    formal.structural_type,
                    concerns,
                    &mut owners,
                    &mut visited,
                )?;
            }
        }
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
        for (block, owner) in owners {
            let Shape::Typed(data) = self.shape(&owner, concerns)? else {
                continue;
            };
            for clause in self.clauses_of(data, concerns)? {
                let mut entry = EntryOwner {
                    storage: self,
                    tables,
                    place: &owner,
                };
                match crate::substitute(clause, &mut entry) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push((block, premise)),
                    // A name with no entry value, or a form this binding
                    // does not serve, leaves the clause unstated: no
                    // premise, and nothing assumed in its place.
                    Err(crate::Unbound::Unproved(_) | crate::Unbound::Unsupported(_)) => {}
                    Err(crate::Unbound::Refused(refused)) => return Err(refused),
                }
            }
            for predicate in self.declared_domain_predicates(&owner, data, concerns)? {
                let mut entry = EntryOwner {
                    storage: self,
                    tables,
                    place: &owner,
                };
                let mut adapted = super::super::establishment::SubjectBindings {
                    subject: predicate.subject,
                    inner: &mut entry,
                };
                match crate::substitute(&predicate.proposition, &mut adapted) {
                    Ok(Proposition::Truth | Proposition::Falsehood) => {}
                    Ok(premise) => premises.push((block, premise)),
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

    fn push_formal_clause_owners(
        &self,
        block: BlockId,
        place: &mut Lineage,
        structural_type: StructuralTypeId,
        concerns: Construct,
        owners: &mut Vec<(BlockId, Lineage)>,
        visited: &mut Vec<StructuralTypeId>,
    ) -> Checked<()> {
        if visited.contains(&structural_type) {
            return Ok(());
        }
        visited.push(structural_type);
        if !self.clauses_of(structural_type, concerns)?.is_empty()
            || !self
                .declared_domain_predicates(place, structural_type, concerns)?
                .is_empty()
        {
            owners.push((block, place.clone()));
        }
        match &self.declaration(structural_type, concerns)?.shape {
            StructuralTypeShape::Record { fields, .. } => {
                for field in fields {
                    if field.relevance.is_erased() {
                        continue;
                    }
                    if let StructuralFieldType::Structural(nested) = field.field_type {
                        place.segments.push(Segment::Field(field.id));
                        self.push_formal_clause_owners(
                            block, place, nested, concerns, owners, visited,
                        )?;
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
                self.push_formal_clause_owners(block, place, *referent, concerns, owners, visited)?;
                place.segments.pop();
            }
            _ => {}
        }
        visited.pop();
        Ok(())
    }
}

/// The names of a data type's `requires` clause or declared domain predicate
/// for the value the formal place `place` held where its owner was entered:
/// each field its entry content value, and each readable invocation-formal sum
/// its entry case name.
struct EntryOwner<'s, 'a> {
    storage: &'s Storage<'a>,
    tables: &'s MachineTables,
    place: &'s Lineage,
}

impl EntryOwner<'_, '_> {
    fn beneath(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<Lineage, crate::Unbound> {
        if Some(root) != terminal_check_tables::program::self_place() {
            return Err(crate::Unbound::Refused(self.storage.foreign(
                Construct::Machine,
                "a data clause names storage other than its own value",
            )));
        }
        extended(self.place.clone(), path)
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
        self.observation(&self.beneath(root, path)?, scalar_type)
    }

    fn structural_read(
        &mut self,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        ty: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let mut actual = self.beneath(root, &[])?;
        if let Some((semantic_vocabulary::ScalarReadProjection::Alignment, location)) =
            path.split_last()
        {
            return self
                .storage
                .bind_alignment(self.tables, &actual, location, ty);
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
        self.observation(&actual, ty)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        let mut leaf = self.beneath(root, path)?;
        leaf.segments.push(Segment::Extent);
        self.observation(&leaf, ScalarType::Integer(scalar_type))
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
            _ => false,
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

    fn case(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, crate::Unbound> {
        let place = self.beneath(root, path)?;
        let readable = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.storage.lowered.structural_parameters,
            place.root,
        )
        .is_some_and(|formal| {
            terminal_psi::structural_access_covers(
                formal.access,
                terminal_psi::StructuralAccess::SharedBorrow,
            )
        });
        if !readable {
            return Err(crate::Unbound::Unproved(
                "which case a write-only or non-entry formal holds is not established at entry",
            ));
        }
        self.storage
            .interned(self.tables, &place, Construct::Machine)
            .map_err(crate::Unbound::Refused)?
            .and_then(|exact| case_name(&self.storage.boundaries.entry_cases, exact, case))
            .map(crate::CaseAnswer::Named)
            .ok_or(crate::Unbound::Unproved(
                "which case a formal holds at entry is not established by structure",
            ))
    }
}

#[cfg(test)]
mod tests {
    use terminal_check_tables::obligations::ObligationKind;

    fn judge(source: &str) -> Vec<crate::RouteVerdict> {
        let typed =
            crate::prepare_fixture(crate::tests::rankings::typed_with_ranking_catalog(source));
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("lower alignment fixture")
        .program;
        crate::judge_compilation(prepared)
            .into_iter()
            .map(|result| result.expect("judge alignment fixture"))
            .collect()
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
        use std::sync::Arc;
        let core_root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../../../../../../source/library/core");
        let full =
            format!("use {{omega}}/language/core/collections/byte_observation.omg;\n{source}");
        let mut sources = crate::source_inputs::SourceMap::default();
        let user = sources
            .add_checked_instance(
                "contents/source.omg".into(),
                full.as_str(),
                "contents".into(),
                Some(semantic_vocabulary::PackageKeyIdentity::from_digest([0x75; 32]).unwrap()),
                source_admission::SourceOrigin::User,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let byte_obs_text = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/core/collections/byte_observation.omg"
        ));
        let byte_obs = sources
            .add_checked_instance(
                core_root.join("collections/byte_observation.omg"),
                byte_obs_text,
                core_root.clone(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let indexing_text = include_str!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../../../../../../../source/library/core/collections/indexing.omg"
        ));
        let indexing = sources
            .add_checked_instance(
                core_root.join("collections/indexing.omg"),
                indexing_text,
                core_root.clone(),
                None,
                source_admission::SourceOrigin::Toolchain,
                source_admission::SourceResolutionStratum::Base,
                source_provenance::DependencyScope::Product,
            )
            .source_id;
        let tokens = crate::frontend_fixture::Lexer::new(&full)
            .tokenize()
            .unwrap();
        let mut syntax =
            crate::frontend_fixture::parse_syntax_trees_with_id(user, &tokens).unwrap();
        for (id, text) in [(byte_obs, byte_obs_text), (indexing, indexing_text)] {
            let tokens = crate::frontend_fixture::Lexer::new(text)
                .tokenize()
                .unwrap();
            crate::frontend_fixture::parse(&mut syntax, id, &tokens).unwrap();
        }
        let bindings = crate::resolution::test_support::fixture_local_and_core_imports(
            &syntax, &sources, &core_root,
        );
        let resolved = crate::resolution::test_support::resolve_complete(
            crate::resolution::ResolutionRequest {
                syntax,
                sources: Some(Arc::new(sources)),
                top_level_bindings: bindings,
                retained_base: None,
            },
        )
        .expect("resolve contents byte observation fixture");
        let typed = crate::typing::lower_symbol_resolved_trees(&resolved)
            .expect("type contents byte observation fixture");
        let typed = crate::prepare_fixture(typed);
        let prepared = crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                calling: None,
                providers: None,
                declaration_metadata: &[],
                entries: &[],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("lower contents byte observation fixture")
        .program;
        crate::judge_compilation(prepared)
            .into_iter()
            .map(|result| result.expect("judge contents byte observation fixture"))
            .collect()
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
}
