// Proves conservative emptiness of declared value domains across records, sums, and owned fields using reverse-dependency propagation from false clauses.

use semantic_vocabulary::{
    IntegerValue, PlaceId, Proposition, ScalarTerm, ScalarType, StructuralCaseId, StructuralTypeId,
    ValueId,
};
use terminal_psi::{
    StructuralAccess, StructuralFieldDeclaration, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape,
};

/// A borrowed view of one completed type family. Rows have strictly increasing
/// actual IDs; appending rows must not change an already prepared contract.
///
/// Field visits describe required *owned values*, not referenced storage. `None`
/// denotes a common field; `Some(case)` denotes that case's payload field. A
/// reference/view emits no referent edge; a zero-length array emits no element
/// edge. Implementations borrow their existing contracts, never clone shapes.
pub trait TypeContracts {
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
    fn type_id(&self, index: usize) -> StructuralTypeId;
    fn requires(&self, index: usize) -> &[Proposition];
    /// `None` for ordinary carriers/records, `Some(n)` for a sum or mixed type.
    /// Zero cases supplies no exclusion evidence; a missing/unfinished shape
    /// must never become a vacuous proof of emptiness.
    fn cases(&self, index: usize) -> Option<usize>;
    /// Declared case identity for a sum's `case`-th variant, when unique and
    /// retained. Used to prove a sum case empty from the type's own `requires`.
    fn case_id(&self, index: usize, case: usize) -> Option<StructuralCaseId> {
        let _ = (index, case);
        None
    }
    fn visit_owned_fields(&self, index: usize, visit: impl FnMut(Option<usize>, StructuralTypeId));
}

/// The actual stored value observed by an empty-domain terminal. A final
/// `Case` selects a payload namespace, so availability and read footprints
/// observe its containing sum; all earlier projections remain exact. The full
/// semantic path still names the selected namespace for emptiness and case
/// evidence. This projection alone grants neither case selection nor emptiness.
pub(crate) fn observed_storage_path(path: &[StructuralPathSegment]) -> &[StructuralPathSegment] {
    match path.split_last() {
        Some((StructuralPathSegment::Case(_), carrier)) => carrier,
        _ => path,
    }
}

/// Whether retained clauses exclude every value using closed Boolean and
/// integer computations. An unavailable atom, observation or actual is unknown.
/// This is also usable for a named domain's already-instantiated predicates.
pub fn predicates_are_false(predicates: &[Proposition]) -> bool {
    predicates_are_false_with(predicates, |_| None)
}

/// Whether retained clauses exclude a sum's `selected_case` at `subject_root`
/// (`self_place()` / `invariant_self()`). Each `self in case` leaf at that exact
/// root decides true for `selected_case` and false for any other case; every
/// runtime or open atom stays unknown so only proved contradictions exclude.
pub fn predicates_exclude_case(
    predicates: &[Proposition],
    subject_root: PlaceId,
    selected_case: StructuralCaseId,
) -> bool {
    if predicates.is_empty() {
        return false;
    }
    let mut bindings = KnownLiterals(|_| None);
    let mut integers = closed_predicates::ClosedIntegerEvaluator::default();
    predicates.iter().any(|predicate| {
        literal_predicate(
            predicate,
            Some((subject_root, selected_case)),
            &mut bindings,
            &mut integers,
        ) == Some(false)
    })
}

/// Bind the visible contract's exact formal IDs to known typed literals. The
/// resolver must expose only actual parameters, including real erased scalar
/// formals; result and foreign IDs remain unknown despite numeric collisions.
/// No body, storage observation or execution authority enters this query.
pub fn predicates_are_false_with(
    predicates: &[Proposition],
    mut scalar_value: impl FnMut(ValueId) -> Option<(ScalarType, semantic_vocabulary::IntegerValue)>,
) -> bool {
    if predicates.is_empty() {
        return false;
    }
    let mut bindings = KnownLiterals(|id| compact_literal(scalar_value(id)?));
    let mut integers = closed_predicates::ClosedIntegerEvaluator::default();
    predicates.iter().any(|predicate| {
        literal_predicate(predicate, None, &mut bindings, &mut integers) == Some(false)
    })
}

/// The truth of a checked scalar predicate under one concrete assignment.
/// An unavailable input or unsupported observation supplies no decision.
pub fn known_predicate_with(
    predicate: &Proposition,
    mut scalar_value: impl FnMut(ValueId) -> Option<(ScalarType, IntegerValue)>,
) -> Option<bool> {
    known_predicate_with_literals(predicate, |id| compact_literal(scalar_value(id)?))
}

/// Replay a checked predicate with boolean and integer literals of their declared types.
pub fn known_predicate_with_literals(
    predicate: &Proposition,
    scalar_value: impl FnMut(ValueId) -> Option<ScalarTerm>,
) -> Option<bool> {
    literal_predicate(
        predicate,
        None,
        &mut KnownLiterals(scalar_value),
        &mut closed_predicates::ClosedIntegerEvaluator::default(),
    )
}

fn literal_predicate<F>(
    predicate: &Proposition,
    selected_case: Option<(PlaceId, StructuralCaseId)>,
    bindings: &mut KnownLiterals<F>,
    integers: &mut closed_predicates::ClosedIntegerEvaluator,
) -> Option<bool>
where
    F: FnMut(ValueId) -> Option<ScalarTerm>,
{
    closed_predicates::closed_guard_with(predicate, |leaf| {
        if let Some((subject_root, selected_case)) = selected_case
            && let Proposition::StructuralCaseMembership { subject, case } = leaf
            && subject.root() == subject_root
            && subject.path().is_empty()
        {
            return Ok::<_, std::convert::Infallible>(Some(*case == selected_case));
        }
        // The general crash-guard evaluator also decides IEEE relations.
        // This query admits only the Boolean/integer part of that owner.
        let allowed = matches!(
            leaf,
            Proposition::Truth
                | Proposition::Falsehood
                | Proposition::Equal(..)
                | Proposition::LessThan(..)
                | Proposition::LessOrEqual(..)
                | Proposition::IntegerMathEqual(..)
                | Proposition::IntegerMathLessThan(..)
                | Proposition::IntegerMathLessOrEqual(..)
        );
        let value = if allowed && leaf.validate().is_ok() {
            // Substitute each comparison once. An unresolved sibling must
            // not hide another child's independently false condition.
            crate::substitution::clauses::substitute_clause(leaf, bindings)
                .ok()
                .filter(|closed| closed.validate().is_ok())
                .and_then(|closed| {
                    closed_predicates::closed_guard(&closed, integers)
                        .ok()
                        .flatten()
                })
        } else {
            None
        };
        Ok::<_, std::convert::Infallible>(value)
    })
    .ok()
    .flatten()
}

/// Resolve a caller-owned erased actual before binding it to a genuine formal.
/// Known values keep their declared carrier; unavailable or malformed terms,
/// unresolved widths and guarded arithmetic failures supply no constant.
pub fn known_scalar_value_with(
    term: &ScalarTerm,
    mut scalar_value: impl FnMut(ValueId) -> Option<(ScalarType, semantic_vocabulary::IntegerValue)>,
) -> Option<(ScalarType, semantic_vocabulary::IntegerValue)> {
    let literal = known_scalar_literal_with(term, |id| compact_literal(scalar_value(id)?))?;
    match literal {
        ScalarTerm::Boolean(value) => Some((
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            IntegerValue::Unsigned(u128::from(value)),
        )),
        _ => Some((literal.scalar_type(), literal.integer_value()?.1)),
    }
}

/// Evaluate a scalar at its declared width under a concrete assignment.
pub fn known_scalar_literal_with(
    term: &ScalarTerm,
    scalar_value: impl FnMut(ValueId) -> Option<ScalarTerm>,
) -> Option<ScalarTerm> {
    term.validate().ok()?;
    let closed = crate::substitution::clauses::substitute_clause_term(
        term,
        &mut KnownLiterals(scalar_value),
    )
    .ok()?;
    closed.validate().ok()?;
    match closed.scalar_type() {
        ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_) => {
            Some(ScalarTerm::Boolean(closed.boolean_value()?))
        }
        ScalarType::Integer(integer) if integer.bits().is_some() => {
            if matches!(closed, semantic_vocabulary::scalar_integer_literal!()) {
                return Some(closed);
            }
            let (actual, value) = closed.integer_big()?;
            if actual != integer {
                return None;
            }
            ScalarTerm::integer_literal(integer, value).ok()
        }
        _ => None,
    }
}

fn compact_literal((ty, value): (ScalarType, IntegerValue)) -> Option<ScalarTerm> {
    match (ty, value) {
        (
            ScalarType::UnsizedBoolean | ScalarType::BooleanBits(_),
            IntegerValue::Unsigned(value @ 0..=1),
        ) => Some(ScalarTerm::Boolean(value != 0)),
        (ScalarType::Integer(integer), value) => ScalarTerm::integer(integer, value).ok(),
        _ => None,
    }
}

struct KnownLiterals<F>(F);

impl<F> crate::substitution::clauses::ClauseBindings for KnownLiterals<F>
where
    F: FnMut(ValueId) -> Option<ScalarTerm>,
{
    type Error = &'static str;

    fn value(&mut self, id: ValueId, expected: ScalarType) -> Result<ScalarTerm, Self::Error> {
        let literal = (self.0)(id).ok_or("scalar value is unavailable")?;
        if literal.scalar_type() != expected {
            return Err("scalar actual has another carrier");
        }
        match literal {
            ScalarTerm::Boolean(_) => Ok(literal),
            semantic_vocabulary::scalar_integer_literal!()
                if expected.as_integer().is_some_and(|ty| ty.bits().is_some())
                    && literal.validate().is_ok() =>
            {
                Ok(literal)
            }
            _ => Err("scalar actual has no valid closed literal"),
        }
    }

    fn field(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: semantic_vocabulary::PlaceId,
        _path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _scalar_type: ScalarType,
    ) -> Result<ScalarTerm, Self::Error> {
        Err("scalar predicate has no storage observation")
    }

    fn case(
        &mut self,
        _version: semantic_vocabulary::ContentPlaceVersion,
        _root: semantic_vocabulary::PlaceId,
        _path: &[semantic_vocabulary::CanonicalStructuralPathSegment],
        _case: semantic_vocabulary::StructuralCaseId,
    ) -> Result<crate::substitution::clauses::CaseAnswer, Self::Error> {
        Err("scalar predicate has no case observation")
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Status {
    ProvedEmpty,
    Unknown,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    ChangedFamily,
    UnorderedIdentity(StructuralTypeId),
    MissingType(StructuralTypeId),
    InvalidCase {
        owner: StructuralTypeId,
        case: usize,
    },
}

#[derive(Clone, Copy, Debug)]
enum Dependent {
    Type(usize),
    Case(usize),
}

/// One-based position in the append-only reverse edge table. Zero ends a chain.
#[derive(Clone, Copy, Debug, Default)]
struct LinkId(usize);

impl LinkId {
    fn index(self) -> Option<usize> {
        self.0.checked_sub(1)
    }
}

#[derive(Debug)]
struct Link {
    target: usize, // Low bits hold row index; high bit (`CASE_BIT`) distinguishes `Dependent::Case` from `Dependent::Type`.
    next: LinkId,  // Next reverse edge in the child's singly-linked chain (`0` terminates).
}

impl Link {
    // Both tables have nonzero-sized rows. Their Vec allocations are bounded
    // by isize::MAX bytes, so the high bit of every row index is free.
    const CASE_BIT: usize = 1 << (usize::BITS - 1);

    fn new(dependent: Dependent, next: LinkId) -> Self {
        let (index, tag) = match dependent {
            Dependent::Type(index) => (index, 0),
            Dependent::Case(index) => (index, Self::CASE_BIT),
        };
        debug_assert!(index < Self::CASE_BIT);
        Self {
            target: index | tag,
            next,
        }
    }

    fn dependent(&self) -> Dependent {
        if self.target & Self::CASE_BIT == 0 {
            Dependent::Type(self.target)
        } else {
            Dependent::Case(self.target & !Self::CASE_BIT)
        }
    }
}

/// One-based position of the type whose remaining case count includes this case.
/// The first exclusion consumes the handle. Further proofs have no effect.
#[derive(Clone, Copy, Debug, Default)]
struct PendingCaseOwner(usize);

impl PendingCaseOwner {
    fn new(owner: usize) -> Self {
        Self(owner + 1)
    }

    fn is_excluded(self) -> bool {
        self.0 == 0
    }

    fn take(&mut self) -> Option<usize> {
        std::mem::take(self).0.checked_sub(1)
    }
}

#[derive(Debug)]
struct Type {
    empty: bool,       // Monotone once true; never cleared after an extension succeeds.
    cases_left: usize, // Remaining live variants for a sum/mixed type; `0` for records and exhausted sums.
    first_case: usize, // Start offset into `Inhabitation::cases`; end offset is the next type's `first_case`.
}

// Reverse links and the work queue belong only to the current extension.
// Every earlier child has a final status and cannot trigger another visit.
#[derive(Debug, Default)]
struct Propagation {
    heads: Vec<LinkId>, // Indexed by `child - start` for the current extension suffix only.
    links: Vec<Link>,
    queue: Vec<LinkId>, // Chain heads of newly excluded types waiting to notify their dependents.
}

impl Propagation {
    fn attach(&mut self, child: usize, type_count: usize, dependent: Dependent) {
        if self.heads.is_empty() {
            self.heads.resize(type_count, LinkId::default());
        }
        let head = &mut self.heads[child];
        self.links.push(Link::new(dependent, *head));
        *head = LinkId(self.links.len());
    }

    fn clear(&mut self) {
        self.heads.clear();
        self.links.clear();
        self.queue.clear();
    }
}

/// Prepared stage-local scratch, not a proof receipt or an inter-stage product.
/// Only positive exclusions are cached; an unknown cyclic node can become empty
/// when another node supplies a false requirement. Queries do no catalog scans.
#[derive(Debug, Default)]
pub struct Inhabitation {
    // Strictly increasing IDs cannot return to the dense sequence after a gap.
    // The first types.len() - sparse_ids.len() rows have implicit IDs 1..=N.
    sparse_ids: Vec<StructuralTypeId>, // Strictly increasing IDs after the first gap.
    types: Vec<Type>,                  // Parallel to the appended `TypeContracts` prefix.
    cases: Vec<PendingCaseOwner>, // Flat storage of sum cases, sliced by adjacent `Type::first_case`.
    propagation: Propagation,     // Transient reverse-edge scratch; cleared after every `extend`.
}

impl Inhabitation {
    pub fn prepare(contracts: &impl TypeContracts) -> Result<Self, Error> {
        let mut result = Self::default();
        result.extend(contracts)?;
        // A one-shot query only retains the settled rows.
        result.propagation = Propagation::default();
        Ok(result)
    }

    #[inline]
    fn find_index(&self, id: StructuralTypeId) -> Option<usize> {
        let dense_count = self.types.len() - self.sparse_ids.len();
        if id.get() <= dense_count as u64 {
            return (id.get() as usize).checked_sub(1);
        }
        self.sparse_ids
            .binary_search(&id)
            .ok()
            .map(|index| dense_count + index)
    }

    /// Append completed contracts. The stage owner guarantees the old prefix is
    /// immutable. Only new rows and their fields are visited, so constructing a
    /// source family incrementally does not repeatedly traverse the whole arena.
    /// A failed extension leaves this cache unchanged.
    pub fn extend(&mut self, contracts: &impl TypeContracts) -> Result<(), Error> {
        let start = self.types.len();
        let total = contracts.len();
        if total < start {
            return Err(Error::ChangedFamily);
        }
        if total == start {
            return Ok(());
        }
        let previous_sparse_count = self.sparse_ids.len();
        let first_case = self.cases.len();
        let result = self.append(contracts, start, total);
        self.propagation.clear();
        if result.is_err() {
            // A completed prefix cannot depend on a later declaration. All
            // writes, including any immediate exclusions, are in the suffix.
            self.sparse_ids.truncate(previous_sparse_count);
            self.types.truncate(start);
            self.cases.truncate(first_case);
        }
        result
    }

    fn append(
        &mut self,
        contracts: &impl TypeContracts,
        start: usize,
        total: usize,
    ) -> Result<(), Error> {
        let mut previous_id = self.sparse_ids.last().map_or(start as u64, |id| id.get());
        for index in start..total {
            let id = contracts.type_id(index);
            if id.get() <= previous_id {
                return Err(Error::UnorderedIdentity(id));
            }
            if id.get() != index as u64 + 1 {
                if index == start || self.sparse_ids.is_empty() {
                    self.sparse_ids.reserve(total - index);
                }
                self.sparse_ids.push(id);
            }
            previous_id = id.get();
        }

        self.types.reserve(total - start);
        for index in start..total {
            let count = contracts.cases(index).unwrap_or_default();
            let first_case = self.cases.len();
            let owner = PendingCaseOwner::new(index);
            let requires = contracts.requires(index);
            let excluded = !requires.is_empty() && predicates_are_false(requires);
            let mut cases_left = count;
            // No reverse links exist yet. Record the initial proof as we
            // append each case and leave the work queue for later fields.
            if requires.is_empty() || excluded || count == 0 {
                self.cases.extend(std::iter::repeat_n(owner, count));
            } else {
                let subject_root = crate::theorems::data_subjects::invariant_self();
                self.cases.extend((0..count).map(|case| {
                    if let Some(case_id) = contracts.case_id(index, case)
                        && predicates_exclude_case(requires, subject_root, case_id)
                    {
                        cases_left -= 1;
                        PendingCaseOwner::default()
                    } else {
                        owner
                    }
                }));
            }
            self.types.push(Type {
                empty: excluded || (count != 0 && cases_left == 0),
                cases_left,
                first_case,
            });
        }

        for index in start..total {
            let cases = self.case_range(index);
            let mut error = None;
            contracts.visit_owned_fields(index, |case, child| {
                let dependent = match case {
                    None => Dependent::Type(index),
                    Some(case) if case < cases.len() => Dependent::Case(cases.start + case),
                    Some(case) => {
                        error = Some(Error::InvalidCase {
                            owner: contracts.type_id(index),
                            case,
                        });
                        return;
                    }
                };
                let Some(child) = self.find_index(child) else {
                    error = Some(Error::MissingType(child));
                    return;
                };
                // Validate every child first. A later field cannot change
                // an exclusion already proved for the owner or this case.
                if self.types[index].empty
                    || matches!(dependent, Dependent::Case(slot) if self.cases[slot].is_excluded())
                {
                    return;
                }
                if self.types[child].empty {
                    self.notify(dependent, start);
                } else if child >= start {
                    self.propagation
                        .attach(child - start, total - start, dependent);
                }
            });
            if let Some(error) = error {
                return Err(error);
            }
        }

        let mut cursor = 0;
        while cursor < self.propagation.queue.len() {
            let mut link = self.propagation.queue[cursor];
            cursor += 1;
            while let Some(index) = link.index() {
                let edge = &self.propagation.links[index];
                link = edge.next;
                self.notify(edge.dependent(), start);
            }
        }
        Ok(())
    }

    /// A foreign/missing ID has no emptiness proof in this family.
    pub fn status(&self, id: StructuralTypeId) -> Status {
        if self
            .find_index(id)
            .is_some_and(|index| self.types[index].empty)
        {
            Status::ProvedEmpty
        } else {
            Status::Unknown
        }
    }

    // The adjacent offsets delimit the declared roster even when the last
    // case has been excluded. Records and zero-case sums both own empty ranges.
    fn case_range(&self, owner: usize) -> std::ops::Range<usize> {
        let end = self
            .types
            .get(owner + 1)
            .map_or(self.cases.len(), |next| next.first_case);
        self.types[owner].first_case..end
    }

    /// Validate the owner's declared range before using its emptiness proof.
    pub fn case_status(&self, owner: StructuralTypeId, case: usize) -> Status {
        let Some(index) = self.find_index(owner) else {
            return Status::Unknown;
        };
        let cases = self.case_range(index);
        if case >= cases.len() {
            return Status::Unknown;
        }
        if self.types[index].empty || self.cases[cases.start + case].is_excluded() {
            Status::ProvedEmpty
        } else {
            Status::Unknown
        }
    }

    /// Positive declared-domain emptiness at one exact observation path.
    /// Source availability, active-case evidence and loans are separate
    /// judgments. A final case denotes its payload namespace, not a value
    /// fabricated in a new home. No unknown or malformed path proves empty.
    ///
    /// The borrowed catalog is prepared once with this query. Each step uses
    /// its binary declaration lookup; no per-observation arena scan occurs.
    /// Static fields, cases, fixed indices and readable referents are served;
    /// ranges, representation views and dynamic selectors remain unknown.
    pub fn declared_path_status(
        &self,
        contracts: &TerminalContracts<'_>,
        root: StructuralTypeId,
        path: &[StructuralPathSegment],
    ) -> Status {
        let Some(mut declaration) = contracts.declaration(root) else {
            return Status::Unknown;
        };
        let mut payload = None;
        for segment in path {
            match segment {
                StructuralPathSegment::Case(case_id) if payload.is_none() => {
                    let (StructuralTypeShape::Sum { cases }
                    | StructuralTypeShape::Mixed { cases, .. }
                    | StructuralTypeShape::TargetSum { cases, .. }) = &declaration.shape
                    else {
                        return Status::Unknown;
                    };
                    let mut matching = cases
                        .iter()
                        .enumerate()
                        .filter(|(_, case)| case.id == *case_id);
                    let Some((position, case)) = matching.next() else {
                        return Status::Unknown;
                    };
                    if matching.next().is_some() {
                        return Status::Unknown;
                    }
                    payload = Some((position, case));
                }
                StructuralPathSegment::Field(identity) => {
                    if identity.is_absent() {
                        return Status::Unknown;
                    }
                    let fields = match payload.take() {
                        Some((_, case)) => &case.fields,
                        None => match &declaration.shape {
                            StructuralTypeShape::Record { fields, .. }
                            | StructuralTypeShape::Mixed { fields, .. }
                            | StructuralTypeShape::TargetSum { fields, .. } => fields,
                            _ => return Status::Unknown,
                        },
                    };
                    let mut matching = fields.iter().filter(|field| field.identity == *identity);
                    let Some(field) = matching.next() else {
                        return Status::Unknown;
                    };
                    if matching.next().is_some() || field.relevance.is_erased() {
                        return Status::Unknown;
                    }
                    let Some(child) = field
                        .field_type
                        .as_structural()
                        .and_then(|id| contracts.declaration(id))
                    else {
                        return Status::Unknown;
                    };
                    declaration = child;
                }
                StructuralPathSegment::FixedIndex(index) if payload.is_none() => {
                    let StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } = declaration.shape
                    else {
                        return Status::Unknown;
                    };
                    if *index >= length {
                        return Status::Unknown;
                    }
                    let Some(child) = contracts.declaration(element) else {
                        return Status::Unknown;
                    };
                    declaration = child;
                }
                StructuralPathSegment::Referent if payload.is_none() => {
                    let StructuralTypeShape::Reference {
                        referent, access, ..
                    } = declaration.shape
                    else {
                        return Status::Unknown;
                    };
                    if access == StructuralAccess::WriteOnlyBorrow {
                        return Status::Unknown;
                    }
                    let Some(child) = contracts.declaration(referent) else {
                        return Status::Unknown;
                    };
                    declaration = child;
                }
                _ => return Status::Unknown,
            }
        }
        match payload {
            Some((position, _)) => self.case_status(declaration.id, position),
            None => self.status(declaration.id),
        }
    }

    fn exclude(&mut self, index: usize, start: usize) {
        if !self.types[index].empty {
            self.types[index].empty = true;
            // Later fields see the proof directly, so this chain is complete.
            if let Some(&head) = self.propagation.heads.get(index - start)
                && head.index().is_some()
            {
                self.propagation.queue.push(head);
            }
        }
    }

    fn notify(&mut self, dependent: Dependent, start: usize) {
        match dependent {
            Dependent::Type(owner) => self.exclude(owner, start),
            Dependent::Case(index) => {
                let Some(owner) = self.cases[index].take() else {
                    return;
                };
                self.types[owner].cases_left -= 1;
                if self.types[owner].cases_left == 0 {
                    self.exclude(owner, start);
                }
            }
        }
    }
}

/// An external completion produces no return value. Erasing its physical result
/// still requires proof that the exact declared result has no possible value;
/// an empty storage layout alone does not establish that fact.
pub fn external_result_is_erased(
    completion: semantic_vocabulary::BoundaryCompletion,
    result: Option<StructuralTypeId>,
    declarations: &[StructuralTypeDeclaration],
) -> Result<bool, String> {
    if !matches!(
        completion,
        semantic_vocabulary::BoundaryCompletion::External(_)
    ) {
        return Ok(false);
    }
    let result = result.ok_or("external completion lost its logical result type")?;
    let query = Inhabitation::prepare(&TerminalContracts::from_slice(declarations))
        .map_err(|error| format!("external result type contracts: {error:?}"))?;
    if query.status(result) != Status::ProvedEmpty {
        return Err("external completion result is not proved uninhabited".into());
    }
    Ok(true)
}

/// A catalog in type ID order. An ordered module lends its rows directly.
/// The fallback sorts references and leaves the declarations untouched.
pub struct TerminalContracts<'a> {
    rows: DeclarationRows<'a>,
}

enum DeclarationRows<'a> {
    Ordered(&'a [StructuralTypeDeclaration]),
    Indexed(std::sync::Arc<[&'a StructuralTypeDeclaration]>),
}

impl<'a> TerminalContracts<'a> {
    pub fn from_slice(declarations: &'a [StructuralTypeDeclaration]) -> Self {
        if declarations.windows(2).all(|pair| pair[0].id < pair[1].id) {
            Self {
                rows: DeclarationRows::Ordered(declarations),
            }
        } else {
            Self::new(declarations)
        }
    }

    /// Use for noncontiguous inputs. Prefer `from_slice` for module tables.
    pub fn new(declarations: impl IntoIterator<Item = &'a StructuralTypeDeclaration>) -> Self {
        let mut rows: Vec<&'a StructuralTypeDeclaration> = declarations.into_iter().collect();
        if !rows.is_sorted_by_key(|row| row.id) {
            rows.sort_unstable_by_key(|row| row.id);
        }
        Self {
            rows: DeclarationRows::Indexed(std::sync::Arc::from(rows)),
        }
    }

    fn row(&self, index: usize) -> &'a StructuralTypeDeclaration {
        match &self.rows {
            DeclarationRows::Ordered(rows) => &rows[index],
            DeclarationRows::Indexed(rows) => rows[index],
        }
    }

    fn declaration(&self, id: StructuralTypeId) -> Option<&'a StructuralTypeDeclaration> {
        let slot = usize::try_from(id.get())
            .ok()
            .and_then(|raw| raw.checked_sub(1));
        match &self.rows {
            DeclarationRows::Ordered(rows) => {
                // In a strictly increasing sequence of positive IDs, gaps
                // can move a declaration only to an earlier position.
                let earlier = match slot.filter(|&index| index < rows.len()) {
                    Some(index) if rows[index].id == id => return Some(&rows[index]),
                    Some(index) => &rows[..index],
                    None => *rows,
                };
                if id > earlier.last()?.id {
                    return None;
                }
                let index = earlier.binary_search_by_key(&id, |row| row.id).ok()?;
                Some(&earlier[index])
            }
            DeclarationRows::Indexed(rows) => {
                let index = slot
                    .filter(|&index| rows.get(index).is_some_and(|row| row.id == id))
                    .or_else(|| rows.binary_search_by_key(&id, |row| row.id).ok())?;
                // Duplicate IDs cannot choose one contract as authority.
                if index > 0 && rows[index - 1].id == id
                    || rows.get(index + 1).is_some_and(|next| next.id == id)
                {
                    return None;
                }
                Some(rows[index])
            }
        }
    }
}

impl TypeContracts for TerminalContracts<'_> {
    fn len(&self) -> usize {
        match &self.rows {
            DeclarationRows::Ordered(rows) => rows.len(),
            DeclarationRows::Indexed(rows) => rows.len(),
        }
    }
    fn type_id(&self, index: usize) -> StructuralTypeId {
        self.row(index).id
    }
    fn requires(&self, index: usize) -> &[Proposition] {
        &self.row(index).requires
    }
    fn cases(&self, index: usize) -> Option<usize> {
        match &self.row(index).shape {
            StructuralTypeShape::Sum { cases }
            | StructuralTypeShape::Mixed { cases, .. }
            | StructuralTypeShape::TargetSum { cases, .. } => Some(cases.len()),
            _ => None,
        }
    }
    fn case_id(&self, index: usize, case: usize) -> Option<StructuralCaseId> {
        let cases = match &self.row(index).shape {
            StructuralTypeShape::Sum { cases }
            | StructuralTypeShape::Mixed { cases, .. }
            | StructuralTypeShape::TargetSum { cases, .. } => cases.as_slice(),
            _ => return None,
        };
        let id = cases.get(case)?.id;
        (cases.iter().filter(|variant| variant.id == id).count() == 1).then_some(id)
    }
    fn visit_owned_fields(
        &self,
        index: usize,
        mut visit: impl FnMut(Option<usize>, StructuralTypeId),
    ) {
        let mut fields = |case, fields: &[StructuralFieldDeclaration]| {
            for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                if let Some(child) = field.field_type.as_structural() {
                    visit(case, child);
                }
            }
        };
        match &self.row(index).shape {
            StructuralTypeShape::Record { fields: common, .. } => fields(None, common),
            StructuralTypeShape::Sum { cases } => {
                for (index, case) in cases.iter().enumerate() {
                    fields(Some(index), &case.fields);
                }
            }
            StructuralTypeShape::Mixed {
                fields: common,
                cases,
            }
            | StructuralTypeShape::TargetSum {
                fields: common,
                cases,
                ..
            } => {
                fields(None, common);
                for (index, case) in cases.iter().enumerate() {
                    fields(Some(index), &case.fields);
                }
            }
            StructuralTypeShape::FixedArray { element, length }
                if length.literal().is_some_and(|length| length > 0) =>
            {
                visit(None, *element)
            }
            StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::TypeParameter
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_) => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{
        PropositionId, ScalarApplicationId, StructuralCaseId, StructuralFieldId,
    };
    use terminal_psi::{
        ArrayExtent, StructuralAccess, StructuralCaseDeclaration, StructuralFieldType,
        StructuralRecordStorage, TerminalIdentityIndex,
    };

    fn id(raw: u64) -> StructuralTypeId {
        StructuralTypeId::new(raw).unwrap()
    }

    fn field(raw: u64) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(raw).unwrap(),
            identity: TerminalIdentityIndex::ABSENT,
            relevance: Default::default(),
            field_type: StructuralFieldType::Structural(id(raw)),
            inline_carrier: None,
            storage: None,
        }
    }

    fn record(children: &[u64]) -> StructuralTypeShape {
        StructuralTypeShape::Record {
            fields: children.iter().map(|child| field(*child)).collect(),
            storage: StructuralRecordStorage::Packed,
        }
    }

    fn sum(cases: &[&[u64]]) -> StructuralTypeShape {
        StructuralTypeShape::Sum {
            cases: cases
                .iter()
                .enumerate()
                .map(|(index, children)| StructuralCaseDeclaration {
                    declaration_identity: Default::default(),
                    id: StructuralCaseId::new(index as u64 + 1).unwrap(),
                    identity: TerminalIdentityIndex::ABSENT,
                    fields: children.iter().map(|child| field(*child)).collect(),
                })
                .collect(),
        }
    }

    fn declaration(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: id(raw),
            identity: TerminalIdentityIndex::ABSENT,
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: false,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn empty(raw: u64) -> StructuralTypeDeclaration {
        let mut declaration = declaration(raw, record(&[]));
        declaration.requires.push(Proposition::Falsehood);
        declaration
    }

    fn prepare(declarations: &[StructuralTypeDeclaration]) -> Inhabitation {
        Inhabitation::prepare(&TerminalContracts::from_slice(declarations)).unwrap()
    }

    #[test]
    fn external_results_erase_only_the_exact_proved_empty_type() {
        let completion = semantic_vocabulary::BoundaryCompletion::External(
            semantic_vocabulary::ExternalCompletionKind::ProcessExit,
        );
        let declarations = [empty(1), declaration(2, record(&[]))];
        assert_eq!(
            external_result_is_erased(completion, Some(id(1)), &declarations),
            Ok(true)
        );
        assert!(
            external_result_is_erased(completion, Some(id(2)), &declarations)
                .unwrap_err()
                .contains("not proved uninhabited")
        );
        assert!(
            external_result_is_erased(completion, None, &declarations)
                .unwrap_err()
                .contains("logical result")
        );
        assert_eq!(
            external_result_is_erased(
                semantic_vocabulary::BoundaryCompletion::NormalReturn,
                Some(id(1)),
                &declarations
            ),
            Ok(false)
        );
    }

    #[test]
    fn repeated_fields_exclude_a_case_once() {
        assert_eq!(size_of::<PendingCaseOwner>(), size_of::<usize>());
        let declarations = [
            declaration(1, sum(&[&[3, 3], &[]])),
            declaration(2, sum(&[&[3]])),
            declaration(3, record(&[4])),
            empty(4),
        ];
        let query = prepare(&declarations);
        assert_eq!(query.status(id(1)), Status::Unknown);
        assert_eq!(query.case_status(id(1), 0), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(1), 1), Status::Unknown);
        assert_eq!(query.status(id(2)), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(2), 0), Status::ProvedEmpty);
        assert_eq!(query.status(id(3)), Status::ProvedEmpty);
    }

    #[test]
    fn excluded_cases_skip_links_and_validate_children() {
        let subject = crate::theorems::data_subjects::invariant_self();
        let in_case = |raw| Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::new(subject, Vec::new()),
            case: StructuralCaseId::new(raw).unwrap(),
        };
        // The requirement excludes case 0. The first field of case 1
        // excludes it immediately. Case 2 is still live.
        let mut owner = declaration(1, sum(&[&[3], &[2, 3], &[]]));
        owner
            .requires
            .push(Proposition::Disjunction(vec![in_case(2), in_case(3)]));
        let mut declarations = [owner, empty(2), declaration(3, record(&[]))];
        let mut query = Inhabitation::default();
        query
            .extend(&TerminalContracts::from_slice(&declarations))
            .unwrap();
        assert_eq!(query.status(id(1)), Status::Unknown);
        assert_eq!(query.case_status(id(1), 0), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(1), 1), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(1), 2), Status::Unknown);
        assert_eq!(query.propagation.links.capacity(), 0);
        assert_eq!(query.propagation.heads.capacity(), 0);

        declarations[0].shape = sum(&[&[4], &[2, 3], &[]]);
        assert!(matches!(
            Inhabitation::prepare(&TerminalContracts::from_slice(&declarations)),
            Err(Error::MissingType(missing)) if missing == id(4)
        ));
    }

    #[test]
    fn excluded_owner_validates_children_without_storing_reverse_links() {
        let mut excluded = declaration(2, sum(&[&[3], &[1]]));
        excluded.requires.push(Proposition::Falsehood);
        let mut declarations = [declaration(1, sum(&[&[]])), excluded, empty(3)];
        let mut query = Inhabitation::default();
        query
            .extend(&TerminalContracts::new(&declarations))
            .unwrap();
        assert_eq!(query.status(id(1)), Status::Unknown);
        assert_eq!(query.case_status(id(1), 0), Status::Unknown);
        assert_eq!(query.case_status(id(2), 0), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(2), 1), Status::ProvedEmpty);
        assert_eq!(query.propagation.links.capacity(), 0);

        declarations[1].shape = sum(&[&[4]]);
        assert!(matches!(
            Inhabitation::prepare(&TerminalContracts::new(&declarations)),
            Err(Error::MissingType(missing)) if missing == id(4)
        ));
    }

    #[test]
    fn large_case_ranges_do_not_alias_the_next_owner() {
        let mut cases: [&[u64]; 129] = [&[]; 129];
        cases[0] = &[3];
        let declarations = [
            declaration(1, sum(&cases)),
            declaration(2, sum(&[&[]])),
            empty(3),
        ];
        let query = prepare(&declarations);
        assert_eq!(query.case_status(id(1), 0), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(1), 128), Status::Unknown);
        assert_eq!(query.case_status(id(2), 0), Status::Unknown);
        assert_eq!(query.status(id(2)), Status::Unknown);
    }

    #[test]
    fn exhausted_cases_stay_distinct_from_adjacent_empty_ranges() {
        let declarations = [
            empty(1),
            declaration(2, sum(&[&[1]])),
            declaration(3, sum(&[])),
            declaration(4, sum(&[&[1], &[]])),
        ];
        let mut query = Inhabitation::default();
        query
            .extend(&TerminalContracts::new(&declarations[..2]))
            .unwrap();
        assert_eq!(query.case_status(id(2), 0), Status::ProvedEmpty);
        query
            .extend(&TerminalContracts::new(&declarations))
            .unwrap();
        assert_eq!(query.case_status(id(1), 0), Status::Unknown);
        assert_eq!(query.case_status(id(2), 0), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(2), usize::MAX), Status::Unknown);
        assert_eq!(query.case_status(id(3), 0), Status::Unknown);
        assert_eq!(query.case_status(id(4), 0), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(4), 1), Status::Unknown);
    }

    #[test]
    fn case_emptiness_is_local_to_the_exact_declared_roster() {
        let mut sum_type = declaration(2, sum(&[&[], &[1]]));
        let declarations = [empty(1), sum_type.clone()];
        let query = prepare(&declarations);
        let contracts = TerminalContracts::from_slice(&declarations);
        assert_eq!(query.case_status(id(2), 0), Status::Unknown);
        assert_eq!(query.case_status(id(2), 1), Status::ProvedEmpty);
        assert_eq!(query.status(id(2)), Status::Unknown);
        assert_eq!(
            query.declared_path_status(
                &contracts,
                id(2),
                &[StructuralPathSegment::Case(
                    StructuralCaseId::new(2).unwrap()
                )]
            ),
            Status::ProvedEmpty
        );
        assert_eq!(
            query.declared_path_status(
                &contracts,
                id(2),
                &[StructuralPathSegment::Case(
                    StructuralCaseId::new(3).unwrap()
                )]
            ),
            Status::Unknown
        );
        sum_type.requires.push(Proposition::Falsehood);
        let declarations = [empty(1), sum_type];
        let query = prepare(&declarations);
        assert_eq!(query.case_status(id(2), 2), Status::Unknown);
        assert_eq!(query.case_status(id(1), 0), Status::Unknown);
        assert_eq!(query.case_status(id(99), 0), Status::Unknown);
    }

    #[test]
    fn observing_an_empty_referent_needs_an_explicit_readable_crossing() {
        let declarations = [
            empty(1),
            declaration(
                2,
                StructuralTypeShape::Reference {
                    referent: id(1),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            declaration(
                3,
                StructuralTypeShape::Reference {
                    referent: id(1),
                    access: StructuralAccess::WriteOnlyBorrow,
                },
            ),
        ];
        let query = prepare(&declarations);
        let contracts = TerminalContracts::from_slice(&declarations);
        assert_eq!(
            query.declared_path_status(&contracts, id(2), &[]),
            Status::Unknown
        );
        assert_eq!(
            query.declared_path_status(&contracts, id(2), &[StructuralPathSegment::Referent]),
            Status::ProvedEmpty
        );
        assert_eq!(
            query.declared_path_status(&contracts, id(3), &[StructuralPathSegment::Referent]),
            Status::Unknown
        );
        assert_eq!(
            query.declared_path_status(&contracts, id(1), &[StructuralPathSegment::Referent]),
            Status::Unknown
        );
    }

    #[test]
    fn empty_owner_never_authorizes_a_malformed_or_vacant_path() {
        let declarations = [
            empty(1),
            declaration(
                2,
                StructuralTypeShape::FixedArray {
                    element: id(1),
                    length: ArrayExtent::Literal(0),
                },
            ),
        ];
        let query = prepare(&declarations);
        let contracts = TerminalContracts::from_slice(&declarations);
        assert_eq!(
            query.declared_path_status(
                &contracts,
                id(1),
                &[StructuralPathSegment::Field(TerminalIdentityIndex(9))]
            ),
            Status::Unknown
        );
        assert_eq!(
            query.declared_path_status(&contracts, id(2), &[StructuralPathSegment::FixedIndex(0)]),
            Status::Unknown
        );
        assert_eq!(
            query.declared_path_status(&contracts, id(99), &[]),
            Status::Unknown
        );
    }

    #[test]
    fn declared_false_is_evidence_but_empty_storage_or_missing_shape_is_not() {
        let declarations = [
            declaration(9, sum(&[])),
            empty(4),
            declaration(1, record(&[])),
        ];
        let query = prepare(&declarations);
        assert_eq!(query.status(id(4)), Status::ProvedEmpty);
        assert_eq!(query.status(id(1)), Status::Unknown);
        assert_eq!(query.status(id(9)), Status::Unknown);
        assert_eq!(query.status(id(u64::MAX)), Status::Unknown);
    }

    #[test]
    fn every_sum_case_must_have_an_empty_owned_field() {
        let mut mixed = declaration(7, sum(&[&[], &[]]));
        let StructuralTypeShape::Sum { cases } = mixed.shape else {
            unreachable!()
        };
        mixed.shape = StructuralTypeShape::Mixed {
            fields: vec![field(1)],
            cases,
        };
        let declarations = [
            empty(1),
            declaration(2, record(&[])),
            declaration(3, record(&[2, 1])),
            declaration(4, sum(&[&[3], &[1, 2]])),
            declaration(5, sum(&[&[1], &[2]])),
            declaration(6, sum(&[&[1], &[]])),
            mixed,
        ];
        let query = prepare(&declarations);
        for raw in [1, 3, 4, 7] {
            assert_eq!(query.status(id(raw)), Status::ProvedEmpty);
        }
        for raw in [2, 5, 6] {
            assert_eq!(query.status(id(raw)), Status::Unknown);
        }
    }

    #[test]
    fn only_waiting_dependents_need_a_queue_entry() {
        let declarations = [
            empty(1),
            declaration(2, record(&[1])),
            declaration(3, sum(&[&[2]])),
            declaration(4, record(&[4])),
            declaration(5, record(&[3])),
            declaration(6, record(&[7])),
            declaration(7, record(&[5])),
        ];
        let mut query = Inhabitation::default();
        query
            .extend(&TerminalContracts::from_slice(&declarations[..5]))
            .unwrap();
        assert_eq!(query.status(id(4)), Status::Unknown);
        assert_eq!(query.status(id(5)), Status::ProvedEmpty);
        assert_eq!(query.propagation.queue.capacity(), 0);

        // Type 6 already waits on type 7 when the latter becomes empty.
        query
            .extend(&TerminalContracts::from_slice(&declarations))
            .unwrap();
        assert_eq!(query.status(id(6)), Status::ProvedEmpty);
        assert_eq!(query.status(id(7)), Status::ProvedEmpty);
    }

    #[test]
    fn packed_links_propagate_from_both_ends_of_a_long_chain() {
        assert_eq!(size_of::<Link>(), 2 * size_of::<usize>());
        // Type 1 is the first link. Its exclusion releases case 0 on
        // the last link after the repeated fields of type 2 are visited.
        let declarations = [
            declaration(1, record(&[4])),
            declaration(2, record(&[4; 254])),
            declaration(3, sum(&[&[1]])),
            declaration(4, record(&[5])),
            empty(5),
        ];
        let query = prepare(&declarations);
        for identity in 1..=5 {
            assert_eq!(query.status(id(identity)), Status::ProvedEmpty);
        }
        assert_eq!(query.case_status(id(3), 0), Status::ProvedEmpty);
    }

    #[test]
    fn the_first_reverse_link_and_its_siblings_propagate_exclusions() {
        assert_eq!(size_of::<LinkId>(), size_of::<usize>());
        assert_eq!(LinkId::default().index(), None);
        let declarations = [
            declaration(1, record(&[4])),
            declaration(2, sum(&[&[4]])),
            declaration(
                3,
                StructuralTypeShape::FixedArray {
                    element: id(4),
                    length: ArrayExtent::Literal(1),
                },
            ),
            declaration(4, record(&[5])),
            empty(5),
            declaration(6, record(&[6])),
        ];
        let query = prepare(&declarations);
        for raw in 1..=5 {
            assert_eq!(query.status(id(raw)), Status::ProvedEmpty);
        }
        assert_eq!(query.case_status(id(2), 0), Status::ProvedEmpty);
        assert_eq!(query.status(id(6)), Status::Unknown);
    }

    #[test]
    fn cycles_need_a_real_seed_and_propagate_it_in_either_order() {
        let declarations = [
            declaration(1, record(&[2])),
            declaration(2, record(&[1])),
            declaration(3, record(&[4])),
            declaration(4, record(&[3, 5])),
            empty(5),
            declaration(6, sum(&[&[7], &[5]])),
            declaration(7, record(&[6])),
        ];
        let query = prepare(&declarations);
        for raw in [1, 2, 6, 7] {
            assert_eq!(query.status(id(raw)), Status::Unknown);
        }
        for raw in [3, 4, 5] {
            assert_eq!(query.status(id(raw)), Status::ProvedEmpty);
        }
    }

    #[test]
    fn descriptors_and_zero_or_unknown_extents_do_not_own_an_element() {
        let declarations = [
            empty(1),
            declaration(
                2,
                StructuralTypeShape::Reference {
                    referent: id(1),
                    access: StructuralAccess::SharedBorrow,
                },
            ),
            declaration(
                3,
                StructuralTypeShape::ElementView {
                    element: id(1),
                    access: None,
                },
            ),
            declaration(
                4,
                StructuralTypeShape::FixedArray {
                    element: id(1),
                    length: ArrayExtent::Literal(0),
                },
            ),
            declaration(
                5,
                StructuralTypeShape::FixedArray {
                    element: id(1),
                    length: ArrayExtent::Application(ScalarApplicationId::new(1).unwrap()),
                },
            ),
            declaration(
                6,
                StructuralTypeShape::FixedArray {
                    element: id(1),
                    length: ArrayExtent::Literal(2),
                },
            ),
            declaration(7, StructuralTypeShape::Opaque),
            declaration(
                8,
                StructuralTypeShape::Reference {
                    referent: id(1),
                    access: StructuralAccess::WriteOnlyBorrow,
                },
            ),
        ];
        let query = prepare(&declarations);
        assert_eq!(query.status(id(6)), Status::ProvedEmpty);
        for raw in [2, 3, 4, 5, 7, 8] {
            assert_eq!(query.status(id(raw)), Status::Unknown);
        }
    }

    #[test]
    fn missing_or_duplicate_identity_is_an_error_not_an_emptiness_proof() {
        let mut broken = empty(1);
        broken.shape = record(&[u64::MAX]);
        assert!(matches!(
            Inhabitation::prepare(&TerminalContracts::new([&broken])),
            Err(Error::MissingType(missing)) if missing == id(u64::MAX)
        ));
        assert!(matches!(
            Inhabitation::prepare(&TerminalContracts::new([&broken, &broken])),
            Err(Error::UnorderedIdentity(duplicate)) if duplicate == id(1)
        ));
    }

    #[test]
    fn ordered_contracts_borrow_rows_and_preserve_sparse_lookup() {
        let declarations = [
            empty(1),
            declaration(3, record(&[1])),
            declaration(5, record(&[3])),
            declaration(u64::MAX, record(&[5])),
        ];
        let contracts = TerminalContracts::from_slice(&declarations);
        assert!(matches!(contracts.rows, DeclarationRows::Ordered(_)));
        for declaration in &declarations {
            assert!(std::ptr::eq(
                contracts.declaration(declaration.id).unwrap(),
                declaration
            ));
        }
        assert!(contracts.declaration(id(2)).is_none());
        let query = Inhabitation::prepare(&contracts).unwrap();
        assert_eq!(
            query.declared_path_status(&contracts, id(3), &[]),
            Status::ProvedEmpty
        );
        assert!(contracts.declaration(id(6)).is_none());
        assert_eq!(query.status(id(u64::MAX)), Status::ProvedEmpty);

        let unordered = [declaration(3, record(&[1])), empty(1)];
        let contracts = TerminalContracts::from_slice(&unordered);
        assert_eq!(contracts.type_id(0), id(1));
        assert_eq!(unordered[0].id, id(3));
        assert_eq!(
            Inhabitation::prepare(&contracts).unwrap().status(id(3)),
            Status::ProvedEmpty
        );

        let repeated = [empty(1), empty(1), empty(3)];
        let contracts = TerminalContracts::from_slice(&repeated);
        assert!(contracts.declaration(id(1)).is_none());
        assert!(matches!(
            Inhabitation::prepare(&contracts),
            Err(Error::UnorderedIdentity(_))
        ));
    }

    #[test]
    fn only_identities_after_the_first_gap_need_storage() {
        let declarations = [
            empty(1),
            declaration(2, record(&[1])),
            declaration(10, record(&[2])),
            declaration(u64::MAX, record(&[10])),
        ];
        let mut query = Inhabitation::default();
        query
            .extend(&TerminalContracts::new(&declarations[..2]))
            .unwrap();
        assert_eq!(query.sparse_ids.capacity(), 0);
        query
            .extend(&TerminalContracts::new(&declarations[..3]))
            .unwrap();
        let duplicate = TerminalContracts::new(declarations[..3].iter().chain([&declarations[2]]));
        assert_eq!(
            query.extend(&duplicate),
            Err(Error::UnorderedIdentity(id(10)))
        );
        assert_eq!(query.status(id(10)), Status::ProvedEmpty);
        query
            .extend(&TerminalContracts::new(&declarations))
            .unwrap();
        assert_eq!(query.sparse_ids, [id(10), id(u64::MAX)]);
        assert_eq!(query.status(id(2)), Status::ProvedEmpty);
        assert_eq!(query.status(id(3)), Status::Unknown);
        assert_eq!(query.status(id(10)), Status::ProvedEmpty);
        assert_eq!(query.status(id(11)), Status::Unknown);
        assert_eq!(query.status(id(u64::MAX)), Status::ProvedEmpty);
    }

    #[test]
    fn completed_batches_release_dependencies_and_reject_partial_extensions() {
        let prefix = [
            declaration(1, record(&[2])),
            declaration(2, record(&[1])),
            empty(3),
        ];
        let mut query = Inhabitation::default();
        query.extend(&TerminalContracts::new(&prefix)).unwrap();
        assert!(query.propagation.links.is_empty());
        let link_capacity = query.propagation.links.capacity();
        let broken = [
            declaration(8, sum(&[&[3], &[9]])),
            declaration(9, record(&[88])),
            empty(10),
        ];
        let invalid = TerminalContracts::new(prefix.iter().chain(&broken));
        assert_eq!(query.extend(&invalid), Err(Error::MissingType(id(88))));
        assert_eq!(query.status(id(8)), Status::Unknown);
        assert_eq!(query.status(id(3)), Status::ProvedEmpty);
        assert_eq!(query.status(id(1)), Status::Unknown);
        assert!(query.sparse_ids.is_empty());
        assert!(query.cases.is_empty());
        assert!(query.propagation.queue.is_empty());
        assert!(query.propagation.links.is_empty());

        let suffix = [
            declaration(4, record(&[1])),
            declaration(5, record(&[6])),
            declaration(6, record(&[3])),
        ];
        query
            .extend(&TerminalContracts::new(prefix.iter().chain(&suffix)))
            .unwrap();
        assert_eq!(query.status(id(4)), Status::Unknown);
        assert_eq!(query.status(id(5)), Status::ProvedEmpty);
        assert_eq!(query.status(id(6)), Status::ProvedEmpty);
        assert!(query.propagation.links.is_empty());
        assert_eq!(query.propagation.links.capacity(), link_capacity);
    }

    #[test]
    fn appending_completed_contracts_only_visits_the_new_family_rows() {
        struct Counted<'a> {
            inner: TerminalContracts<'a>,
            case_reads: std::cell::Cell<usize>,
            field_visits: std::cell::Cell<usize>,
        }
        impl TypeContracts for Counted<'_> {
            fn len(&self) -> usize {
                self.inner.len()
            }
            fn type_id(&self, index: usize) -> StructuralTypeId {
                self.inner.type_id(index)
            }
            fn requires(&self, index: usize) -> &[Proposition] {
                self.inner.requires(index)
            }
            fn cases(&self, index: usize) -> Option<usize> {
                self.case_reads.set(self.case_reads.get() + 1);
                self.inner.cases(index)
            }
            fn visit_owned_fields(
                &self,
                index: usize,
                visit: impl FnMut(Option<usize>, StructuralTypeId),
            ) {
                self.field_visits.set(self.field_visits.get() + 1);
                self.inner.visit_owned_fields(index, visit);
            }
        }
        let declarations = [
            empty(1),
            declaration(2, record(&[1])),
            declaration(3, sum(&[&[2]])),
        ];
        let first = TerminalContracts::new(&declarations[..1]);
        let mut query = Inhabitation::prepare(&first).unwrap();
        let rest = Counted {
            inner: TerminalContracts::new(&declarations),
            case_reads: Default::default(),
            field_visits: Default::default(),
        };
        query.extend(&rest).unwrap();
        query.extend(&rest).unwrap();
        assert_eq!(rest.case_reads.get(), 2);
        assert_eq!(rest.field_visits.get(), 2);
        assert_eq!(query.status(id(3)), Status::ProvedEmpty);
        assert_eq!(query.extend(&first), Err(Error::ChangedFamily));
        assert_eq!(query.status(id(3)), Status::ProvedEmpty);
    }

    #[test]
    fn only_retained_boolean_consequences_seed_a_named_domain() {
        let unknown = Proposition::Atom(PropositionId::new(1).unwrap());
        assert!(!predicates_are_false(std::slice::from_ref(&unknown)));
        assert!(!predicates_are_false(&[Proposition::Implication {
            premise: Box::new(unknown.clone()),
            conclusion: Box::new(Proposition::Falsehood),
        }]));
        assert!(predicates_are_false(&[Proposition::Conjunction(vec![
            unknown.clone(),
            Proposition::Falsehood
        ])]));
        assert!(!predicates_are_false(&[Proposition::Disjunction(vec![
            unknown,
            Proposition::Falsehood
        ])]));
        assert!(predicates_are_false(&[Proposition::Implication {
            premise: Box::new(Proposition::Truth),
            conclusion: Box::new(Proposition::Falsehood),
        }]));
    }

    fn known_boolean(value: bool) -> (ScalarType, semantic_vocabulary::IntegerValue) {
        (
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(u8::from(value))),
        )
    }

    fn boolean_value(raw: u64) -> ScalarTerm {
        ScalarTerm::Value {
            id: ValueId::new(raw).unwrap(),
            scalar_type: ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        }
    }

    #[test]
    fn a_visible_boolean_postcondition_uses_only_scoped_known_actuals() {
        let formal = ValueId::new(1).unwrap();
        let clause = Proposition::Equal(
            ScalarTerm::BooleanNot {
                operand: Box::new(boolean_value(1)),
            },
            ScalarTerm::Boolean(true),
        );
        assert!(predicates_are_false_with(
            std::slice::from_ref(&clause),
            |id| (id == formal).then_some(known_boolean(true))
        ));
        assert!(!predicates_are_false_with(
            std::slice::from_ref(&clause),
            |id| (id == formal).then_some(known_boolean(false))
        ));
        assert!(!predicates_are_false_with(
            std::slice::from_ref(&clause),
            |_| None
        ));
        assert!(!predicates_are_false(std::slice::from_ref(&clause)));
        assert!(predicates_are_false(&[Proposition::Equal(
            ScalarTerm::Boolean(true),
            ScalarTerm::Boolean(false)
        )]));
    }

    #[test]
    fn result_or_foreign_ids_do_not_become_actuals_by_numeric_collision() {
        let formal = ValueId::new(1).unwrap();
        let caller_constant = ValueId::new(2).unwrap();
        // Caller value2 is true, but contract value2 is its RESULT, not a
        // formal. Only the actual parameter mapping may consult that constant.
        let formal_actual = [(formal, caller_constant)];
        let resolve = |id| {
            let (_, actual) = formal_actual.iter().find(|(formal, _)| *formal == id)?;
            (*actual == caller_constant).then_some(known_boolean(true))
        };
        for raw in [2, 99] {
            assert!(!predicates_are_false_with(
                &[Proposition::Equal(
                    boolean_value(raw),
                    ScalarTerm::Boolean(false)
                )],
                resolve
            ));
        }
        assert!(predicates_are_false_with(
            &[Proposition::Equal(
                boolean_value(1),
                ScalarTerm::Boolean(false)
            )],
            resolve
        ));
    }

    #[test]
    fn boolean_equal_and_connectives_preserve_unknown_alternatives() {
        let equal = ScalarTerm::BooleanEqual {
            left: Box::new(boolean_value(1)),
            right: Box::new(ScalarTerm::Boolean(true)),
        };
        let condition = Proposition::Equal(equal, ScalarTerm::Boolean(false));
        assert!(predicates_are_false_with(
            std::slice::from_ref(&condition),
            |_| Some(known_boolean(true))
        ));
        assert!(!predicates_are_false_with(
            std::slice::from_ref(&condition),
            |_| Some(known_boolean(false))
        ));
        let unknown = Proposition::Atom(PropositionId::new(1).unwrap());
        assert!(!predicates_are_false_with(
            &[Proposition::Disjunction(vec![
                condition.clone(),
                unknown.clone()
            ])],
            |_| Some(known_boolean(true))
        ));
        assert!(predicates_are_false_with(
            &[Proposition::Conjunction(vec![condition, unknown])],
            |_| Some(known_boolean(true))
        ));
    }

    #[test]
    fn ill_typed_integer_relationships_do_not_resolve_actuals() {
        use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, WidthParameter};
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let unresolved = IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(2).unwrap(),
            },
        );
        for integer in [integer, unresolved] {
            let clause = Proposition::Equal(
                ScalarTerm::Value {
                    id: ValueId::new(1).unwrap(),
                    scalar_type: ScalarType::Integer(integer),
                },
                ScalarTerm::Boolean(false),
            );
            assert!(!predicates_are_false_with(&[clause], |_| panic!(
                "ill-typed comparison operands cannot acquire actual values"
            )));
        }
    }

    #[test]
    fn typed_integer_actuals_decide_closed_scalar_and_mathematical_comparisons() {
        use semantic_vocabulary::{IntegerMathTerm, IntegerSign, IntegerType, IntegerValue};
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let formal = ValueId::new(1).unwrap();
        let value = ScalarTerm::Value {
            id: formal,
            scalar_type: ScalarType::Integer(integer),
        };
        let zero = ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(0),
        };
        let clauses = [
            Proposition::Equal(value.clone(), zero.clone()),
            Proposition::LessOrEqual(value.clone(), zero.clone()),
            Proposition::IntegerMathEqual(
                IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
                IntegerMathTerm::Add(
                    Box::new(IntegerMathTerm::MathValue {
                        source_type: integer,
                        value: formal,
                    }),
                    Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                ),
            ),
            Proposition::Equal(
                ScalarTerm::IntegerEqual {
                    scalar_type: integer,
                    left: Box::new(value),
                    right: Box::new(zero),
                },
                ScalarTerm::Boolean(true),
            ),
        ];
        for clause in clauses {
            clause.validate().unwrap();
            for actual in [0, 1] {
                assert_eq!(
                    predicates_are_false_with(std::slice::from_ref(&clause), |id| {
                        (id == formal).then_some((
                            ScalarType::Integer(integer),
                            IntegerValue::Unsigned(actual),
                        ))
                    }),
                    actual != 0,
                    "{clause:?}, actual={actual}"
                );
            }
        }
        // Binding zero reverses the original symbolic equality's operand
        // order. The substituted relation must remain canonical and false.
        let reverses = Proposition::IntegerMathEqual(
            IntegerMathTerm::literal(IntegerValue::Unsigned(1)),
            IntegerMathTerm::MathValue {
                source_type: integer,
                value: formal,
            },
        );
        reverses.validate().unwrap();
        assert!(predicates_are_false_with(&[reverses], |_| {
            Some((ScalarType::Integer(integer), IntegerValue::Unsigned(0)))
        }));
    }

    #[test]
    fn scalar_actuals_cannot_reinterpret_carriers_or_capture_result_ids() {
        use semantic_vocabulary::{
            IntegerSign, IntegerType, IntegerValue, MachineId, WidthParameter,
        };
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let signed = IntegerType::new(IntegerSign::Signed, 8).unwrap();
        let formal = ValueId::new(1).unwrap();
        let clause = |id| {
            Proposition::Equal(
                ScalarTerm::Value {
                    id,
                    scalar_type: ScalarType::Integer(integer),
                },
                ScalarTerm::Integer {
                    scalar_type: integer,
                    value: IntegerValue::Unsigned(0),
                },
            )
        };
        for actual in [
            (ScalarType::Integer(signed), IntegerValue::Signed(1)),
            (ScalarType::Integer(integer), IntegerValue::Signed(1)),
            (ScalarType::Integer(integer), IntegerValue::Unsigned(256)),
            known_boolean(true),
        ] {
            assert!(!predicates_are_false_with(&[clause(formal)], |_| Some(
                actual
            )));
        }
        for foreign in [2, 99] {
            assert!(!predicates_are_false_with(
                &[clause(ValueId::new(foreign).unwrap())],
                |id| {
                    (id == formal)
                        .then_some((ScalarType::Integer(integer), IntegerValue::Unsigned(1)))
                }
            ));
        }
        let unresolved = IntegerType::parameterized(
            IntegerSign::Unsigned,
            WidthParameter {
                owner: MachineId::new(1).unwrap(),
                value: ValueId::new(2).unwrap(),
            },
        );
        let condition = Proposition::Equal(
            ScalarTerm::Value {
                id: formal,
                scalar_type: ScalarType::Integer(unresolved),
            },
            ScalarTerm::Value {
                id: ValueId::new(2).unwrap(),
                scalar_type: ScalarType::Integer(unresolved),
            },
        );
        assert!(!predicates_are_false_with(&[condition], |id| {
            Some((
                ScalarType::Integer(unresolved),
                IntegerValue::Unsigned(u128::from(id == formal)),
            ))
        }));
    }

    #[test]
    fn closed_scalar_evaluation_keeps_arithmetic_policies_and_guard_failures() {
        use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue};
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let literal = |value| ScalarTerm::Integer {
            scalar_type: integer,
            value: IntegerValue::Unsigned(value),
        };
        let exact = ScalarTerm::ExactIntegerAdd {
            scalar_type: integer,
            left: Box::new(literal(255)),
            right: Box::new(literal(1)),
        };
        let wrapping = ScalarTerm::WrappingIntegerAdd {
            scalar_type: integer,
            left: Box::new(literal(255)),
            right: Box::new(literal(1)),
        };
        let saturating = ScalarTerm::SaturatingIntegerAdd {
            scalar_type: integer,
            left: Box::new(literal(255)),
            right: Box::new(literal(1)),
        };
        assert!(!predicates_are_false(&[Proposition::Equal(
            exact.clone(),
            literal(0)
        )]));
        assert!(!predicates_are_false(&[Proposition::Equal(
            wrapping.clone(),
            literal(0)
        )]));
        assert!(predicates_are_false(&[Proposition::Equal(
            saturating,
            literal(0)
        )]));
        assert_eq!(known_scalar_value_with(&exact, |_| None), None);
        assert_eq!(
            known_scalar_value_with(&wrapping, |_| None),
            Some((ScalarType::Integer(integer), IntegerValue::Unsigned(0)))
        );
    }

    #[test]
    fn scalar_predicates_keep_unknown_alternatives_and_opaque_meanings() {
        use semantic_vocabulary::{
            IeeeFloatComparisonKind, IeeeFloatFormat, IeeeFloatValue, IntegerSign, IntegerType,
            IntegerValue,
        };
        let integer = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let falsehood = Proposition::Equal(
            ScalarTerm::Integer {
                scalar_type: integer,
                value: IntegerValue::Unsigned(1),
            },
            ScalarTerm::Integer {
                scalar_type: integer,
                value: IntegerValue::Unsigned(0),
            },
        );
        let unknown = Proposition::Atom(PropositionId::new(1).unwrap());
        assert!(predicates_are_false(&[Proposition::Conjunction(vec![
            unknown.clone(),
            falsehood.clone()
        ])]));
        assert!(!predicates_are_false(&[Proposition::Disjunction(vec![
            unknown, falsehood
        ])]));
        assert!(!predicates_are_false(&[
            Proposition::ScalarIeeeFloatComparison {
                kind: IeeeFloatComparisonKind::Equal,
                format: IeeeFloatFormat::Binary32,
                left: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0x3f80_0000)),
                right: ScalarTerm::IeeeFloatLiteral(IeeeFloatValue::Binary32(0x4000_0000)),
            }
        ]));
    }

    #[test]
    fn a_closed_integer_resource_limit_does_not_prove_a_predicate_false() {
        use semantic_vocabulary::{IntegerMathTerm, IntegerValue};
        let condition = Proposition::IntegerMathEqual(
            IntegerMathTerm::literal(IntegerValue::Unsigned(0)),
            IntegerMathTerm::ShiftLeft {
                value: Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1))),
                count: Box::new(IntegerMathTerm::literal(IntegerValue::Unsigned(1_000_000))),
            },
        );
        condition.validate().unwrap();
        assert!(!predicates_are_false(&[condition]));
    }

    #[test]
    fn initial_exclusions_leave_the_sixty_fifth_case_live() {
        let subject = crate::theorems::data_subjects::invariant_self();
        let cases: [&[u64]; 65] = [&[]; 65];
        let mut wide = declaration(1, sum(&cases));
        wide.requires.push(Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::new(subject, Vec::new()),
            case: StructuralCaseId::new(65).unwrap(),
        });
        let mut adjacent = declaration(2, sum(&[&[]]));
        adjacent.requires.push(Proposition::Falsehood);
        let query = prepare(&[wide, adjacent, declaration(3, sum(&[]))]);
        assert_eq!(query.status(id(1)), Status::Unknown);
        assert_eq!(query.case_status(id(1), 0), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(1), 63), Status::ProvedEmpty);
        assert_eq!(query.case_status(id(1), 64), Status::Unknown);
        assert_eq!(query.status(id(2)), Status::ProvedEmpty);
        assert_eq!(query.status(id(3)), Status::Unknown);
    }

    #[test]
    fn case_exclusion_from_requires_proves_unreachable_cases_and_empty_sums() {
        let subject = crate::theorems::data_subjects::invariant_self();
        let case_1 = StructuralCaseId::new(1).unwrap();
        let case_2 = StructuralCaseId::new(2).unwrap();
        let in_case = |case| Proposition::StructuralCaseMembership {
            subject: semantic_vocabulary::StructuralCaseSubject::new(subject, Vec::new()),
            case,
        };

        // Positive: `((self in Integer) && true) || ((self in Boolean) && false)`
        // leaves case 0 live and proves case 1 uninhabited.
        let mut partial = declaration(1, sum(&[&[], &[]]));
        partial.requires.push(Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![in_case(case_1), Proposition::Truth]),
            Proposition::Conjunction(vec![in_case(case_2), Proposition::Falsehood]),
        ]));

        // Positive (whole-type empty): both cases excluded by false conjuncts.
        let mut all_excluded = declaration(2, sum(&[&[], &[]]));
        all_excluded.requires.push(Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![in_case(case_1), Proposition::Falsehood]),
            Proposition::Conjunction(vec![in_case(case_2), Proposition::Falsehood]),
        ]));

        // Negative twin: omitting the false conjunct on case 2 keeps both cases live.
        let mut unexcluded = declaration(3, sum(&[&[], &[]]));
        unexcluded.requires.push(Proposition::Disjunction(vec![
            Proposition::Conjunction(vec![in_case(case_1), Proposition::Truth]),
            in_case(case_2),
        ]));

        let inhabitation = prepare(&[partial, all_excluded, unexcluded]);
        assert_eq!(inhabitation.status(id(1)), Status::Unknown);
        assert_eq!(inhabitation.case_status(id(1), 0), Status::Unknown);
        assert_eq!(inhabitation.case_status(id(1), 1), Status::ProvedEmpty);

        assert_eq!(inhabitation.status(id(2)), Status::ProvedEmpty);
        assert_eq!(inhabitation.case_status(id(2), 0), Status::ProvedEmpty);
        assert_eq!(inhabitation.case_status(id(2), 1), Status::ProvedEmpty);

        assert_eq!(inhabitation.status(id(3)), Status::Unknown);
        assert_eq!(inhabitation.case_status(id(3), 0), Status::Unknown);
        assert_eq!(inhabitation.case_status(id(3), 1), Status::Unknown);
    }

    #[test]
    fn declared_path_status_traverses_target_sum_common_fields_and_cases() {
        let mut empty = declaration(1, record(&[]));
        empty.requires.push(Proposition::Falsehood);
        let live = declaration(2, record(&[]));

        let common_field_identity = terminal_psi::TerminalIdentityIndex(101);
        let payload_field_identity = terminal_psi::TerminalIdentityIndex(102);
        let mut common_field = field(2);
        common_field.id = StructuralFieldId::new(1).unwrap();
        common_field.identity = common_field_identity;
        let mut empty_payload = field(1);
        empty_payload.id = StructuralFieldId::new(2).unwrap();
        empty_payload.identity = payload_field_identity;
        let mut live_payload = field(2);
        live_payload.id = StructuralFieldId::new(3).unwrap();
        live_payload.identity = payload_field_identity;

        let target_sum = declaration(
            3,
            StructuralTypeShape::TargetSum {
                storage: terminal_psi::StructuralSumStorage::Target(
                    terminal_psi::LayoutApplicationId(1),
                ),
                fields: vec![common_field],
                cases: vec![
                    terminal_psi::StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: terminal_psi::TerminalIdentityIndex(201),
                        fields: vec![empty_payload],
                    },
                    terminal_psi::StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(2).unwrap(),
                        identity: terminal_psi::TerminalIdentityIndex(202),
                        fields: vec![live_payload],
                    },
                ],
            },
        );

        let mut target_sum_empty_common = target_sum.clone();
        target_sum_empty_common.id = id(4);
        if let StructuralTypeShape::TargetSum { fields, .. } = &mut target_sum_empty_common.shape {
            fields[0].field_type = terminal_psi::StructuralFieldType::Structural(id(1));
        }

        let types = [empty, live, target_sum, target_sum_empty_common];
        let contracts = TerminalContracts::new(&types);
        let inhabitation = Inhabitation::prepare(&contracts).unwrap();

        // Case 1 payload is proved empty; Case 2 payload and live common field remain unknown.
        assert_eq!(
            inhabitation.declared_path_status(
                &contracts,
                id(3),
                &[StructuralPathSegment::Case(
                    StructuralCaseId::new(1).unwrap()
                )],
            ),
            Status::ProvedEmpty
        );
        assert_eq!(
            inhabitation.declared_path_status(
                &contracts,
                id(3),
                &[
                    StructuralPathSegment::Case(StructuralCaseId::new(1).unwrap()),
                    StructuralPathSegment::Field(payload_field_identity),
                ],
            ),
            Status::ProvedEmpty
        );
        assert_eq!(
            inhabitation.declared_path_status(
                &contracts,
                id(3),
                &[
                    StructuralPathSegment::Case(StructuralCaseId::new(2).unwrap()),
                    StructuralPathSegment::Field(payload_field_identity),
                ],
            ),
            Status::Unknown
        );
        assert_eq!(
            inhabitation.declared_path_status(
                &contracts,
                id(3),
                &[StructuralPathSegment::Field(common_field_identity)],
            ),
            Status::Unknown
        );
        // TargetSum with an empty common field proves both the common field and whole type empty.
        assert_eq!(
            inhabitation.declared_path_status(
                &contracts,
                id(4),
                &[StructuralPathSegment::Field(common_field_identity)],
            ),
            Status::ProvedEmpty
        );
        // Unknown case stays Unknown.
        assert_eq!(
            inhabitation.declared_path_status(
                &contracts,
                id(3),
                &[StructuralPathSegment::Case(
                    StructuralCaseId::new(99).unwrap()
                )],
            ),
            Status::Unknown
        );
    }
}
