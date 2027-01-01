// Resolves storage initialization, zero-establishment values, minted `DataDomain` obligation coverage, and symbolic entry reads.

use super::*;

#[derive(Clone, Copy)]
enum StepMatch {
    Field(terminal_psi::TerminalIdentityIndex),
    Case(StructuralCaseId),
    FixedIndex(u64),
    AnyIndex,
    Referent,
}

/// Adapts a domain predicate whose subject is `subject` to bindings that expect
/// `terminal_check_tables::program::self_place()`.
pub(super) struct SubjectBindings<'b, B> {
    pub(super) subject: PlaceId, // Predicate's declared subject place, remapped to `self_place()` for `inner`.
    pub(super) inner: &'b mut B,
}

impl<B: crate::Bindings<Error = crate::Unbound>> SubjectBindings<'_, B> {
    fn remap(&self, root: PlaceId) -> PlaceId {
        if root == self.subject {
            terminal_check_tables::program::self_place().expect("self place coordinate is non-zero")
        } else {
            // Pass a place distinct from `self_place()` so the inner binding
            // reports `ForeignIdentity` on its exact machine and construct.
            PlaceId::new(u64::MAX).expect("non-zero place")
        }
    }
}

impl<B: crate::Bindings<Error = crate::Unbound>> crate::Bindings for SubjectBindings<'_, B> {
    type Error = crate::Unbound;

    fn whole_input(&mut self, root: PlaceId) -> Result<PlaceId, Self::Error> {
        self.inner.whole_input(self.remap(root))
    }

    fn identity_input(
        &mut self,
        subject: &semantic_vocabulary::StructuralCaseSubject,
    ) -> Result<semantic_vocabulary::StructuralCaseSubject, Self::Error> {
        let root = self.remap(subject.root());
        self.inner
            .identity_input(&semantic_vocabulary::StructuralCaseSubject::new(
                root,
                subject.path().to_vec(),
            ))
    }

    fn value(&mut self, id: ValueId, scalar_type: ScalarType) -> Result<ScalarTerm, Self::Error> {
        self.inner.value(id, scalar_type)
    }

    fn field(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        self.inner
            .field(version, self.remap(root), path, scalar_type)
    }

    fn structural_read(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        self.inner
            .structural_read(version, self.remap(root), path, value_type)
    }

    fn extent(
        &mut self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        scalar_type: semantic_vocabulary::IntegerType,
    ) -> Result<ScalarTerm, Self::Error> {
        self.inner.extent(self.remap(root), path, scalar_type)
    }

    fn byte_predicate(
        &mut self,
        predicate: semantic_vocabulary::ByteSequencePredicate,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<ScalarTerm, Self::Error> {
        self.inner.byte_predicate(predicate, self.remap(root), path)
    }

    fn byte_contents(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[semantic_vocabulary::ScalarReadProjection],
    ) -> Result<semantic_vocabulary::ByteContentsClauseValue, Self::Error> {
        self.inner.byte_contents(version, self.remap(root), path)
    }

    fn case(
        &mut self,
        version: semantic_vocabulary::ContentPlaceVersion,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        case: StructuralCaseId,
    ) -> Result<crate::CaseAnswer, Self::Error> {
        self.inner.case(version, self.remap(root), path, case)
    }

    fn validate_float_meaning_source(&mut self, source: &ScalarTerm) -> Result<(), Self::Error> {
        self.inner.validate_float_meaning_source(source)
    }
}

/// An input's cell under the name `Storage::entry_read` gives it.
struct EntryCell {
    path: Vec<semantic_vocabulary::ScalarReadProjection>, // Rebased projection from the formal root to this scalar cell.
    ty: ScalarType,                                       // Scalar type at the tip of `path`.
    /// No write in the machine can change the cell: the input is shared, or
    /// each runtime extent on the path lies behind a shared stored reference.
    frozen: bool,
}

impl<'a> Storage<'a> {
    /// Whether `operation` writes into storage that already holds a value: a
    /// scalar field store or a replacement of a field. A construction and a
    /// zero establishment make a value; they do not write into one.
    /// A call that borrows a place exclusively writes into the value above
    /// that place the same way.
    pub(crate) fn store(&self, operation: OperationId) -> Checked<bool> {
        let kind = &self
            .operation(operation, Construct::Operation(operation))?
            .kind;
        Ok(terminal_semantics::structural_qualifications::operation_writes_default_storage(kind))
    }

    pub(crate) fn zero_establishment(&self, operation: OperationId) -> Checked<bool> {
        Ok(matches!(
            self.operation(operation, Construct::Operation(operation))?
                .kind,
            OperationKind::EstablishZeroedStructural {}
        ))
    }

    pub(crate) fn deferred_recast_establishment(&self, operation: OperationId) -> Checked<bool> {
        let operation_row = self.operation(operation, Construct::Operation(operation))?;
        let OperationKind::EstablishReference {
            storage: Some(_), ..
        } = &operation_row.kind
        else {
            return Ok(false);
        };
        let Some(produced) = operation_row.result.structural() else {
            return Ok(false);
        };
        Ok(matches!(
            self.declaration(produced.structural_type, Construct::Operation(operation))?
                .shape,
            StructuralTypeShape::Reference {
                access: terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow,
                ..
            }
        ))
    }

    /// The `requires` clauses a structural type's declaration states, in
    /// authored order. These are the goals of every `DataDomain` obligation,
    /// read from the module itself rather than from a table beside it.
    pub(super) fn clauses_of(
        &self,
        structural_type: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<&'a [Proposition]> {
        Ok(self
            .declaration(structural_type, concerns)?
            .requires
            .as_slice())
    }

    /// The declared structural-domain predicates attached to `owner` on its
    /// root parameter or producer result (matching `AllElements` against any
    /// concrete or runtime array index step).
    pub(in crate::storage::places) fn root_qualifications_presence(
        &self,
        root: PlaceId,
        concerns: Construct,
    ) -> Checked<(bool, bool)> {
        let (whole, projected) = match self.root_kind(root, concerns)? {
            StructuralPlaceKind::Parameter { .. } => {
                let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &self.lowered.structural_parameters,
                    root,
                ) else {
                    return Ok((false, false));
                };
                (&formal.qualifications, &formal.projected_qualifications)
            }
            StructuralPlaceKind::BlockParameter { block, .. } => {
                let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &self.block(block)?.structural_parameters,
                    root,
                ) else {
                    return Ok((false, false));
                };
                (&formal.qualifications, &formal.projected_qualifications)
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let Some(result) = self.operation(producer, concerns)?.result.as_structural()
                else {
                    return Ok((false, false));
                };
                (&result.qualifications, &result.projected_qualifications)
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => return Ok((false, false)),
        };
        Ok((!whole.is_empty(), !projected.is_empty()))
    }

    pub(super) fn declared_domain_predicates(
        &self,
        owner: &Lineage,
        carrier: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<Vec<&'a terminal_psi::StructuralDomainPredicate>> {
        let (whole, projected): (
            &[semantic_vocabulary::StructuralDomainId],
            &[terminal_psi::StructuralPathQualification],
        ) = match self.root_kind(owner.root, concerns)? {
            StructuralPlaceKind::Parameter { .. } => {
                let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &self.lowered.structural_parameters,
                    owner.root,
                ) else {
                    return Ok(Vec::new());
                };
                (&formal.qualifications, &formal.projected_qualifications)
            }
            StructuralPlaceKind::BlockParameter { block, .. } => {
                let Some(formal) = terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &self.block(block)?.structural_parameters,
                    owner.root,
                ) else {
                    return Ok(Vec::new());
                };
                (&formal.qualifications, &formal.projected_qualifications)
            }
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let Some(result) = self.operation(producer, concerns)?.result.as_structural()
                else {
                    return Ok(Vec::new());
                };
                (&result.qualifications, &result.projected_qualifications)
            }
            StructuralPlaceKind::Result
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => return Ok(Vec::new()),
        };
        let has_matching_predicate = |domain_id: semantic_vocabulary::StructuralDomainId| -> bool {
            self.module
                .structural_domain(domain_id)
                .is_some_and(|decl| {
                    decl.carrier == carrier
                        && decl
                            .predicate
                            .as_ref()
                            .is_some_and(|predicate| predicate.proposition != Proposition::Truth)
                })
        };
        if owner.segments.is_empty() {
            if whole.is_empty() {
                return Ok(Vec::new());
            }
            if whole.len() == 1 {
                let mut predicates = Vec::new();
                if let Some(decl) = self.module.structural_domain(whole[0])
                    && decl.carrier == carrier
                    && let Some(predicate) = &decl.predicate
                    && predicate.proposition != Proposition::Truth
                {
                    predicates.push(predicate);
                }
                return Ok(predicates);
            }
            if !whole.iter().copied().any(has_matching_predicate) {
                return Ok(Vec::new());
            }
        } else if projected.is_empty()
            || !projected.iter().any(|row| {
                row.path.len() == owner.segments.len() && has_matching_predicate(row.domain)
            })
        {
            return Ok(Vec::new());
        }
        let mut domains = Vec::new();
        if owner.segments.is_empty() {
            domains.extend_from_slice(whole);
        } else if !projected.is_empty() {
            let mut steps = Vec::with_capacity(owner.segments.len());
            let mut current = self.root_type(owner.root, concerns)?;
            let mut active_case: Option<StructuralCaseId> = None;
            for segment in &owner.segments {
                let decl = self.declaration(current, concerns)?;
                let Some((step, next_current, next_case)) = (match (segment, &decl.shape) {
                    (Segment::Case(case_id), shape) => {
                        if !shape.cases().iter().any(|case| case.id == *case_id) {
                            return Ok(Vec::new());
                        }
                        Some((StepMatch::Case(*case_id), current, Some(*case_id)))
                    }
                    (Segment::Field(field_id), shape) => {
                        let fields = match active_case {
                            Some(case_id) => shape
                                .cases()
                                .iter()
                                .find(|case| case.id == case_id)
                                .map(|case| case.fields.as_slice()),
                            None => shape.direct_fields(),
                        };
                        let Some(field) = fields
                            .and_then(|fields| fields.iter().find(|field| field.id == *field_id))
                        else {
                            return Ok(Vec::new());
                        };
                        let StructuralFieldType::Structural(next) = field.field_type else {
                            return Ok(Vec::new());
                        };
                        Some((StepMatch::Field(field.identity), next, None))
                    }
                    (
                        Segment::FixedIndex(index),
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. },
                    ) => Some((StepMatch::FixedIndex(*index), *element, None)),
                    (
                        Segment::RuntimeIndex { .. },
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. },
                    ) => Some((StepMatch::AnyIndex, *element, None)),
                    (Segment::Referent, StructuralTypeShape::Reference { referent, .. }) => {
                        Some((StepMatch::Referent, *referent, None))
                    }
                    _ => None,
                }) else {
                    return Ok(Vec::new());
                };
                steps.push(step);
                current = next_current;
                active_case = next_case;
            }
            for row in projected {
                if row.path.len() != steps.len() {
                    continue;
                }
                let matches = steps.iter().zip(row.path.iter()).all(|(step, declared)| {
                    match (step, declared) {
                        (
                            StepMatch::Field(step_field),
                            StructuralPathSegment::Field(declared_field),
                        ) => step_field == declared_field,
                        (
                            StepMatch::Case(step_case),
                            StructuralPathSegment::Case(declared_case),
                        ) => step_case == declared_case,
                        (
                            StepMatch::FixedIndex(step_index),
                            StructuralPathSegment::FixedIndex(declared_index),
                        ) => step_index == declared_index,
                        (
                            StepMatch::FixedIndex(_) | StepMatch::AnyIndex,
                            StructuralPathSegment::AllElements,
                        ) => true,
                        (StepMatch::Referent, StructuralPathSegment::Referent) => true,
                        _ => false,
                    }
                });
                if matches {
                    domains.push(row.domain);
                }
            }
        }
        if domains.is_empty() {
            return Ok(Vec::new());
        }
        if domains.len() > 1 {
            if !domains.is_sorted() {
                domains.sort_unstable();
            }
            domains.dedup();
        }
        let mut predicates = Vec::new();
        for id in domains {
            let Some(decl) = self.module.structural_domain(id) else {
                continue;
            };
            if decl.carrier != carrier {
                continue;
            }
            if let Some(predicate) = &decl.predicate
                && predicate.proposition != Proposition::Truth
            {
                predicates.push(predicate);
            }
        }
        Ok(predicates)
    }

    /// The `requires` clauses of a declared structural type, or `None` when
    /// the module declares no such type.
    pub(super) fn declared_requires(
        &self,
        structural_type: StructuralTypeId,
    ) -> Option<&'a [Proposition]> {
        self.types
            .get(index(structural_type.get()))
            .filter(|declaration| declaration.id == structural_type)
            .map(|declaration| declaration.requires.as_slice())
    }

    /// Every case crossed by a zeroed value must be the one its representation
    /// assigns to zero. An unresolved target layout supplies no such evidence.
    pub(super) fn zero_case(
        &self,
        root: PlaceId,
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Option<StructuralCaseId>> {
        let selected = |storage: &Self, length: usize| -> Checked<Option<StructuralCaseId>> {
            let prefix = Lineage {
                root,
                segments: beneath[..length].to_vec(),
            };
            let Shape::Typed(sum) = storage.shape(&prefix, concerns)? else {
                return Ok(None);
            };
            Ok(storage
                .declaration(sum, concerns)?
                .shape
                .zero_case()
                .map(|(case, _)| case.id))
        };
        for (length, segment) in beneath.iter().enumerate() {
            if let Segment::Case(case) = segment
                && selected(self, length)? != Some(*case)
            {
                return Ok(None);
            }
        }
        selected(self, beneath.len())
    }

    /// Only runtime scalar storage is zero. Extents, reference crossings and
    /// representation views have their own meanings, even when shape() gives
    /// them a scalar type. Every sum prefix must select its zero case.
    pub(super) fn zero_scalar(
        &self,
        root: PlaceId,
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Option<ScalarType>> {
        let shape = self.zero_shape(root, beneath, concerns)?;
        Ok(match shape {
            Some(Shape::Scalar(scalar_type)) if !matches!(scalar_type, ScalarType::Callable(_)) => {
                Some(scalar_type)
            }
            _ => None,
        })
    }

    pub(super) fn zero_shape(
        &self,
        root: PlaceId,
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Option<Shape<'a>>> {
        self.shape_with(root, beneath, concerns, |at, segment| {
            Ok(match (at, segment) {
                (_, Segment::Field(_)) => true,
                (Shape::Typed(owner), Segment::Case(case)) => self
                    .declaration(*owner, concerns)?
                    .shape
                    .zero_case()
                    .is_some_and(|(selected, _)| selected.id == *case),
                (Shape::Typed(owner), Segment::FixedIndex(_) | Segment::RuntimeIndex { .. }) => {
                    matches!(
                        self.declaration(*owner, concerns)?.shape,
                        StructuralTypeShape::FixedArray { .. }
                    )
                }
                _ => false,
            })
        })
    }

    /// Translate only an already established scalar result. This supplies
    /// literal facts, never a made-up ValueId for custody or backing queries.
    pub(super) fn reached_scalar_term(
        &self,
        tables: &MachineTables,
        reached: Reached,
        concerns: Construct,
    ) -> Checked<Option<(ScalarTerm, ScalarType)>> {
        Ok(match reached {
            Reached::Value(value) => {
                let scalar_type = tables
                    .values
                    .checked(value, self.machine, concerns)?
                    .scalar_type;
                Some((ScalarTerm::value(value, scalar_type), scalar_type))
            }
            Reached::ErasedTerm(index) => {
                let term = tables
                    .erased_field_terms
                    .get(index)
                    .ok_or_else(|| self.foreign(concerns, "erased field term out of range"))?
                    .term
                    .clone();
                let scalar_type = term.scalar_type();
                Some((term, scalar_type))
            }
            Reached::Zero(scalar_type) => {
                let term = match scalar_type {
                    ScalarType::BooleanBits(_) => ScalarTerm::Boolean(false),
                    ScalarType::Integer(integer) => ScalarTerm::Integer {
                        scalar_type: integer,
                        value: semantic_vocabulary::IntegerValue::for_sign(integer.sign(), 0)
                            .map_err(|_| self.foreign(concerns, "zero has no integer carrier"))?,
                    },
                    ScalarType::IeeeFloat(format) => ScalarTerm::IeeeFloatLiteral(match format {
                        semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                            semantic_vocabulary::IeeeFloatValue::Binary32(0)
                        }
                        semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                            semantic_vocabulary::IeeeFloatValue::Binary64(0)
                        }
                    }),
                    ScalarType::UnsizedBoolean | ScalarType::Callable(_) => return Ok(None),
                };
                Some((term, scalar_type))
            }
            Reached::Input(_)
            | Reached::InputProjection(_)
            | Reached::Cycle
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
        })
    }

    /// Checks that every operation's owed clauses each have exactly one
    /// `DataDomain` row: a clause no row names would be dropped in silence.
    pub(crate) fn owed_are_minted(&self, tables: &MachineTables) -> Checked<()> {
        let mut data_domain: Vec<(OperationId, ObligationId, u32)> = tables
            .obligations
            .iter()
            .filter_map(|(id, row)| match row.kind {
                ObligationKind::DataDomain { operation, clause } => Some((operation, id, clause)),
                ObligationKind::Claim { .. }
                | ObligationKind::Loan { .. }
                | ObligationKind::RestorationWindow { .. }
                | ObligationKind::DomainDebt { .. }
                | ObligationKind::EstablishmentDebt { .. }
                | ObligationKind::ExecutableMembership { .. }
                | ObligationKind::IrrefutableCase { .. }
                | ObligationKind::IntegerWidthPositive { .. }
                | ObligationKind::RecordIndexCompatibility { .. }
                | ObligationKind::TheoremRequirement { .. }
                | ObligationKind::CallRequirement { .. }
                | ObligationKind::CollectionRequirement { .. }
                | ObligationKind::OperationSafety { .. }
                | ObligationKind::AssemblyInstructionContract { .. }
                | ObligationKind::ArrivalInvariant { .. }
                | ObligationKind::NormalGuarantee { .. }
                | ObligationKind::PublishedGuarantee { .. }
                | ObligationKind::CrashCoverage { .. }
                | ObligationKind::WellFoundedness { .. }
                | ObligationKind::RankComparison { .. } => None,
            })
            .collect();
        if data_domain.len() > 1
            && !data_domain.is_sorted_by_key(|&(operation, id, _)| (operation, id))
        {
            data_domain.sort_unstable_by_key(|&(operation, id, _)| (operation, id));
        }
        let mut named = Vec::new();
        for block in &self.lowered.blocks {
            for operation in &block.operations {
                let concerns = Construct::Operation(operation.id);
                let owed = if self.default_operations.is_empty() {
                    0
                } else {
                    self.default_operations
                        .get(operation.id)
                        .ok_or_else(|| {
                            self.foreign(concerns, "default restoration has no operation row")
                        })?
                        .len()
                };
                let start = if data_domain.is_empty() {
                    0
                } else {
                    data_domain.partition_point(|&(owner, _, _)| owner < operation.id)
                };
                if !data_domain
                    .get(start)
                    .is_some_and(|&(owner, _, _)| owner == operation.id)
                {
                    if owed > 0 {
                        return Err(self.foreign(
                            concerns,
                            "an operation owes a data requires clause no obligation names",
                        ));
                    }
                    continue;
                }
                named.clear();
                named.resize(owed, false);
                let end = start
                    + 1
                    + data_domain[start + 1..]
                        .partition_point(|&(owner, _, _)| owner == operation.id);
                for &(_, _, clause) in &data_domain[start..end] {
                    let slot = usize::try_from(clause)
                        .ok()
                        .and_then(|clause| named.get_mut(clause))
                        .ok_or_else(|| {
                            self.foreign(
                                concerns,
                                "a data requires obligation names no owed clause",
                            )
                        })?;
                    if std::mem::replace(slot, true) {
                        return Err(
                            self.foreign(concerns, "two obligations name one data requires clause")
                        );
                    }
                }
                if named.contains(&false) {
                    return Err(self.foreign(
                        concerns,
                        "an operation owes a data requires clause no obligation names",
                    ));
                }
            }
        }
        Ok(())
    }

    /// The read of an input's cell stated over that input as it arrived:
    /// `items[i]` for the cell `i` of a formal `items: @[u64; 2]`.
    /// The machine cannot write through a shared loan, so the cell holds its
    /// entry contents throughout the body, and a clause may name it even if
    /// no operation captures its index. A cell of a `@mutable` input holds
    /// its entry contents too wherever no write has reached the input
    /// (`EntryContents::Unwritten`): a forwarder that only passes the loan
    /// on reads at the call what its own entry clause named. `actual` is
    /// the input itself or a static or selected path below it; `path`
    /// continues from there.
    pub(crate) fn entry_read(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        path: &[semantic_vocabulary::ScalarReadProjection],
        value_type: ScalarType,
        contents: EntryContents,
    ) -> Option<ScalarTerm> {
        let cell = self.entry_cell(tables, actual, path, contents)?;
        // Storage of a runtime extent, such as a slice's elements, is named
        // here behind a shared loan. Behind a `@mutable` one, a callee lent
        // the view may write its elements without writing the descriptor
        // this input holds, so `held` cannot vouch for them: they are named
        // only when no write anywhere in the machine may reach the input's
        // storage, directly or through any captured backing.
        // Past a shared stored reference, the referent is held by that
        // reference's own loan: neither the body nor a callee can write it
        // while the carrier stands, so only the carrier's storage, before
        // that crossing, needs the input's stability. Whether the element
        // exists is the clause's own formation obligation, not something
        // this name asserts.
        let stable = cell.frozen || !self.storage_ever_written(actual.root);
        if cell.ty != value_type || !stable {
            return None;
        }
        ScalarTerm::structural_read(actual.root, cell.path, value_type).ok()
    }

    /// The value that stands for the entry contents of the input cell
    /// `leaf`, for a read at `point` that no write to the cell can precede.
    /// `entry_read` refuses a cell of a `@mutable` input once the machine
    /// writes the input anywhere. In
    /// `let position = partitions[selected].count;
    /// partitions[selected].records[position] = record;
    /// partitions[selected].count = partitions[selected].count + 1`
    /// both reads of `count` still see what the entry clause named: the
    /// store into `records` is a different field, and the store into `count`
    /// comes later. A write counts unless its addresses cannot overlap the
    /// cell or the read dominates it; the read's block must not repeat, so
    /// the read cannot follow a dominated write on a later visit.
    pub(crate) fn unwritten_entry_observation(
        &self,
        tables: &MachineTables,
        leaf: &Lineage,
        value_type: ScalarType,
        point: (BlockId, usize),
        concerns: Construct,
    ) -> Checked<Option<ScalarTerm>> {
        let Some(cell) = self.entry_cell(tables, leaf, &[], EntryContents::Unwritten) else {
            return Ok(None);
        };
        if cell.ty != value_type || self.graph.in_cycle(point.0)? {
            return Ok(None);
        }
        let read = self.graph.dominance_of(point.0)?;
        for write in &self.log {
            // A call that writes through contents nobody can enumerate may
            // reach any cell, so only its position can clear it.
            let reaches = matches!(write.stored, Stored::UnknownPayloadWrite { .. })
                || std::iter::once(&write.destination)
                    .chain(std::iter::once(&write.backing.place))
                    .chain(write.backing.possible_regions())
                    .any(|address| {
                        address.root == leaf.root
                            && crate::places::overlap(&self.field_overlaps, address, leaf)
                    });
            if !reaches {
                continue;
            }
            let later = if write.block == point.0 {
                write.position > point.1
            } else {
                read.dominates(self.graph.dominance_of(write.block)?)
            };
            if !later {
                return Ok(None);
            }
        }
        let Some(held) = self
            .interned(tables, leaf, concerns)?
            .and_then(|place| self.boundaries.entry.get(index(place.get())).copied())
            .flatten()
        else {
            return Ok(None);
        };
        if tables
            .values
            .checked(held, self.machine, concerns)?
            .scalar_type
            != value_type
        {
            return Ok(None);
        }
        Ok(Some(ScalarTerm::value(held, value_type)))
    }

    /// The path and type of an input's cell as `entry_read` names it, when
    /// the input's access and `contents` let the cell hold what arrived.
    fn entry_cell(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        path: &[semantic_vocabulary::ScalarReadProjection],
        contents: EntryContents,
    ) -> Option<EntryCell> {
        use semantic_vocabulary::ScalarReadProjection as Projection;
        let input = terminal_psi::StructuralParameterDeclaration::find_by_place(
            &self.lowered.structural_parameters,
            actual.root,
        )?;
        let shared_view = self
            .declaration(input.structural_type, Construct::Machine)
            .ok()
            .is_some_and(|declared| {
                matches!(
                    declared.shape,
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: Some(StructuralAccess::SharedBorrow),
                        }
                    ) | StructuralTypeShape::ElementView {
                        access: Some(StructuralAccess::SharedBorrow),
                        ..
                    }
                )
            });
        let held = match input.access {
            StructuralAccess::SharedBorrow => true,
            StructuralAccess::MutableBorrow => contents == EntryContents::Unwritten,
            // A value the machine received and never writes keeps what it
            // held at entry.
            StructuralAccess::Owned => !self.storage_ever_written(actual.root),
            StructuralAccess::WriteOnlyBorrow => false,
        };
        if !held || path.contains(&Projection::Extent) {
            return None;
        }
        let mut rebased = Vec::with_capacity(actual.segments.len() + path.len());
        for segment in &actual.segments {
            rebased.push(match *segment {
                Segment::Field(field) => {
                    Projection::from(CanonicalStructuralPathSegment::Field(field))
                }
                Segment::Case(case) => Projection::from(CanonicalStructuralPathSegment::Case(case)),
                Segment::FixedIndex(index) => {
                    Projection::from(CanonicalStructuralPathSegment::FixedIndex(index))
                }
                Segment::RuntimeIndex { selector } => {
                    let scalar_type = tables.values.get(selector)?.scalar_type;
                    let selector = self
                        .entry_value_of_selector(tables, selector)
                        .unwrap_or(selector);
                    Projection::Index(Box::new(ScalarTerm::value(selector, scalar_type)))
                }
                Segment::FixedRange { .. }
                | Segment::Extent
                | Segment::RepresentationView { .. }
                | Segment::Referent
                | Segment::AnyElement
                | Segment::UnknownContents => return None,
            });
        }
        rebased.extend_from_slice(path);
        let mut min_runtime_extent = usize::MAX;
        let mut exclusive_crossing = false;
        let mut frozen_from = usize::MAX;
        let ty = terminal_semantics::structural_read_type_with_crossings(
            self.type_index,
            input.structural_type,
            &rebased,
            |position, extent| {
                if extent.is_none() {
                    min_runtime_extent = min_runtime_extent.min(position);
                }
            },
            |position, access| {
                if access == StructuralAccess::SharedBorrow {
                    frozen_from = frozen_from.min(position);
                } else {
                    exclusive_crossing = true;
                }
            },
        )?;
        let shared_input = input.access == StructuralAccess::SharedBorrow
            || (shared_view && !self.storage_ever_written(actual.root));
        // A referent behind an exclusive stored reference may be written
        // through that reference without writing the input's own storage,
        // so it holds its entry contents only behind a shared input loan.
        if exclusive_crossing && !shared_input {
            return None;
        }
        Some(EntryCell {
            path: rebased,
            ty,
            frozen: shared_input
                || min_runtime_extent == usize::MAX
                || min_runtime_extent > frozen_from,
        })
    }

    /// Whether any logged write in this machine, a call's write through a
    /// lent view included, may reach storage of `root`: its destination or
    /// any address its backing may select.
    pub(super) fn storage_ever_written(&self, root: PlaceId) -> bool {
        self.writes_reaching_root(root).next().is_some()
    }

    pub(super) fn writes_reaching_root(&self, root: PlaceId) -> impl Iterator<Item = &Logged> {
        self.log.iter().filter(move |row| {
            row.destination.root == root
                || row.backing.place.root == root
                || row
                    .backing
                    .possible_regions()
                    .any(|region| region.root == root)
        })
    }
}
