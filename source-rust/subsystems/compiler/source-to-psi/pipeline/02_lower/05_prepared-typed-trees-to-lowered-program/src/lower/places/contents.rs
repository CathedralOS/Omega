// Tracks sparse logical storage observations and emits canonical StorageContent
// and StorageCase snapshot value rows after lowering so exact-place order is
// independent of when a body or callee clause first demands a leaf.

use std::hash::BuildHasher;

use arena::NumericId;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment, MachineId, OperationId, PlaceId, Proposition, ScalarTerm,
    ScalarType, StructuralPlaceKind, StructuralTypeId,
};
use terminal_check_tables::bindings::{
    Content, PlaceOrigin, PlaceRow, Segment, compact_projection_storage, intern_projection,
};
use terminal_check_tables::values::{ValueOrigin, ValueRow};
use terminal_check_tables::{
    Checked, CheckingRows, Construct, ExactPlaceId, MachineTables, MachineValues, ProgramPoint,
};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralFieldType, StructuralPathSegment,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalMachine, TerminalModule,
};

use super::Lowering;
use crate::lower::index_slots::{IndexSlots, Probe};

pub(in crate::lower) struct Observation {
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    extent: bool, // True when the term observes a collection's extent rather than an element leaf.
    has_fixed_index: bool,
    scalar_type: ScalarType,
}

/// Module-wide flat CSR table of pre-extracted default-clause observations
/// per structural type and structural domain, avoiding repeated `Proposition`
/// cloning, hashing, and AST walks inside `name_default_contents`.
pub(crate) struct DefaultObservationTable {
    dense_types: bool,
    type_obs_offsets: std::sync::Arc<[u32]>,
    type_obs: std::sync::Arc<[Observation]>,
    dense_domains: bool,
    domain_obs_offsets: std::sync::Arc<[u32]>,
    domain_obs_valid: std::sync::Arc<[bool]>,
    domain_obs: std::sync::Arc<[Observation]>,
}

impl DefaultObservationTable {
    pub(crate) fn new(
        types: &[StructuralTypeDeclaration],
        type_index: Option<&terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>>,
        domains: &[terminal_psi::StructuralDomainDeclaration],
    ) -> Self {
        let dense_types = types
            .iter()
            .enumerate()
            .all(|(slot, decl)| decl.id.get() as usize == slot + 1);
        let mut type_obs_offsets = Vec::with_capacity(types.len() + 1);
        let mut type_obs: Vec<Observation> = Vec::new();
        if dense_types {
            type_obs_offsets.push(0);
            for decl in types {
                let start = type_obs.len();
                for clause in &decl.requires {
                    for obs in Observation::in_clause(clause) {
                        if !type_obs[start..].iter().any(|existing| {
                            existing.root == obs.root
                                && existing.extent == obs.extent
                                && existing.scalar_type == obs.scalar_type
                                && existing.path == obs.path
                        }) {
                            type_obs.push(obs);
                        }
                    }
                }
                type_obs_offsets
                    .push(u32::try_from(type_obs.len()).expect("default type obs offset overflow"));
            }
        }
        let dense_domains = domains
            .iter()
            .enumerate()
            .all(|(slot, decl)| decl.id.get() as usize == slot + 1);
        let mut domain_obs_offsets = Vec::with_capacity(domains.len() + 1);
        let mut domain_obs_valid = Vec::with_capacity(domains.len());
        let mut domain_obs: Vec<Observation> = Vec::new();
        if dense_domains {
            domain_obs_offsets.push(0);
            for domain in domains {
                let start = domain_obs.len();
                let valid = if domain.predicate.is_some() || domain.byte_predicate.is_some() {
                    match terminal_semantics::structural_qualifications::default_domain_clause_with_index(
                        types, type_index, domain,
                    ) {
                        Ok(clause) => {
                            for obs in Observation::in_clause(&clause) {
                                if !domain_obs[start..].iter().any(|existing| {
                                    existing.root == obs.root
                                        && existing.extent == obs.extent
                                        && existing.scalar_type == obs.scalar_type
                                        && existing.path == obs.path
                                }) {
                                    domain_obs.push(obs);
                                }
                            }
                            true
                        }
                        Err(_) => false,
                    }
                } else {
                    true
                };
                domain_obs_valid.push(valid);
                domain_obs_offsets.push(
                    u32::try_from(domain_obs.len()).expect("default domain obs offset overflow"),
                );
            }
        }
        Self {
            dense_types,
            type_obs_offsets: type_obs_offsets.into(),
            type_obs: type_obs.into(),
            dense_domains,
            domain_obs_offsets: domain_obs_offsets.into(),
            domain_obs_valid: domain_obs_valid.into(),
            domain_obs: domain_obs.into(),
        }
    }

    #[inline]
    pub(in crate::lower) fn type_observations(
        &self,
        carrier: StructuralTypeId,
    ) -> Option<&[Observation]> {
        if !self.dense_types {
            return None;
        }
        let slot = usize::try_from(carrier.get() - 1).ok()?;
        let start = *self.type_obs_offsets.get(slot)? as usize;
        let end = *self.type_obs_offsets.get(slot + 1)? as usize;
        Some(&self.type_obs[start..end])
    }

    #[inline]
    fn domain_observations(
        &self,
        domain: semantic_vocabulary::StructuralDomainId,
    ) -> Option<&[Observation]> {
        if !self.dense_domains {
            return None;
        }
        let slot = usize::try_from(domain.get() - 1).ok()?;
        if !*self.domain_obs_valid.get(slot)? {
            return None;
        }
        let start = *self.domain_obs_offsets.get(slot)? as usize;
        let end = *self.domain_obs_offsets.get(slot + 1)? as usize;
        Some(&self.domain_obs[start..end])
    }
}

const EMPTY_SLOT: u32 = u32::MAX;

// The root is payload. Repeated demands keep the first root and path order
// so exact-place IDs remain deterministic across callers.
type ElementDemand = (StructuralTypeId, PlaceId, Vec<Segment>, ScalarType);

#[derive(Default)]
struct ElementDemands {
    slots: IndexSlots,
    ordered: Vec<ElementDemand>,
}

impl ElementDemands {
    fn hash_key((record, _, segments, scalar_type): &ElementDemand) -> usize {
        arena::BuildIndexHasher.hash_one((record, segments.as_slice(), scalar_type)) as usize
    }

    fn retain(
        &mut self,
        record: StructuralTypeId,
        root: PlaceId,
        segments: Vec<Segment>,
        scalar_type: ScalarType,
    ) {
        let incoming = (record, root, segments, scalar_type);
        let location = self.slots.find(
            &self.ordered,
            || Self::hash_key(&incoming),
            |entry| entry.0 == record && entry.2 == incoming.2 && entry.3 == scalar_type,
        );
        if matches!(location, Probe::Found(_)) {
            return;
        }
        self.ordered.push(incoming);
        self.slots
            .index_append(&self.ordered, location, Self::hash_key);
    }

    fn into_ordered(self) -> Vec<ElementDemand> {
        self.ordered
    }
}

#[derive(Default)]
struct ClauseObservations {
    spans: Vec<(usize, usize)>, // (start, end) slice bounds into `items` per interned clause.
    items: Vec<Observation>,
}

impl ClauseObservations {
    fn get(&self, clause_index: usize) -> &[Observation] {
        let (start, end) = self.spans[clause_index];
        &self.items[start..end]
    }
}

#[derive(Default)]
struct ClauseIndex {
    keys: Vec<(StructuralTypeId, Proposition)>,
    slots: Vec<u32>, // Open-addressed indices into `keys`; EMPTY_SLOT marks an empty bucket.
}

impl ClauseIndex {
    fn hash_key(key: &(StructuralTypeId, Proposition)) -> usize {
        arena::BuildIndexHasher.hash_one(key) as usize
    }

    fn grow(&mut self) {
        let target = if self.slots.is_empty() {
            8
        } else {
            self.slots.len() * 2
        };
        let mut next = vec![EMPTY_SLOT; target];
        let mask = target - 1;
        for (index, key) in self.keys.iter().enumerate() {
            let entry_slot = u32::try_from(index).expect("clause index exceeded u32 limit");
            assert!(entry_slot != EMPTY_SLOT, "clause index exceeded u32 limit");
            let mut slot = Self::hash_key(key) & mask;
            while next[slot] != EMPTY_SLOT {
                slot = (slot + 1) & mask;
            }
            next[slot] = entry_slot;
        }
        self.slots = next;
    }

    fn intern(
        &mut self,
        carrier: StructuralTypeId,
        clause: Proposition,
        clauses: &mut ClauseObservations,
    ) -> usize {
        if self.slots.is_empty() || (self.keys.len() + 1) * 10 >= self.slots.len() * 7 {
            self.grow();
        }
        let key = (carrier, clause);
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash_key(&key) & mask;
        loop {
            let entry_slot = self.slots[slot];
            if entry_slot == EMPTY_SLOT {
                let index = clauses.spans.len();
                let next_slot = u32::try_from(index).expect("clause index exceeded u32 limit");
                assert!(next_slot != EMPTY_SLOT, "clause index exceeded u32 limit");
                let start = clauses.items.len();
                clauses.items.extend(Observation::in_clause(&key.1));
                clauses.spans.push((start, clauses.items.len()));
                self.keys.push(key);
                self.slots[slot] = next_slot;
                return index;
            }
            let index = entry_slot as usize;
            if self.keys[index] == key {
                return index;
            }
            slot = (slot + 1) & mask;
        }
    }
}

fn projection(segment: CanonicalStructuralPathSegment) -> Segment {
    match segment {
        CanonicalStructuralPathSegment::Field(field) => Segment::Field(field),
        CanonicalStructuralPathSegment::Case(case) => Segment::Case(case),
        CanonicalStructuralPathSegment::FixedIndex(index) => Segment::FixedIndex(index),
        CanonicalStructuralPathSegment::Referent => Segment::Referent,
    }
}

impl Observation {
    /// Collect every scalar leaf demanded by the declaration. This inventory
    /// needs neither substitutions nor evidence about the current owner.
    fn in_clause(clause: &Proposition) -> Vec<Self> {
        Self::in_call_clause(clause, &[])
    }

    /// The leaves a callee's clause demands at one call. `row.cells[index]`
    /// names a fixed element there when the call passes a literal for
    /// `index`: `literal_scalars` lists each scalar formal that receives one.
    fn in_call_clause(
        clause: &Proposition,
        literal_scalars: &[(
            semantic_vocabulary::ValueId,
            semantic_vocabulary::IntegerValue,
        )],
    ) -> Vec<Self> {
        let mut leaves = Vec::new();
        clause.visit_scalar_terms(|term| match term {
            ScalarTerm::BooleanField { root, path, .. }
            | ScalarTerm::IntegerField { root, path, .. }
            | ScalarTerm::IeeeFloatField { root, path, .. }
            | ScalarTerm::ViewExtent { root, path, .. } => {
                leaves.push(Self {
                    root: *root,
                    has_fixed_index: path.iter().any(|segment| {
                        matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_))
                    }),
                    path: path.clone(),
                    extent: matches!(term, ScalarTerm::ViewExtent { .. }),
                    scalar_type: term.scalar_type(),
                });
            }
            ScalarTerm::StructuralRead {
                root,
                path,
                scalar_type,
            } => {
                use semantic_vocabulary::{IntegerValue, ScalarReadProjection as Read};
                let mut canonical = Vec::with_capacity(path.len());
                let mut extent = false;
                for (position, step) in path.iter().enumerate() {
                    match step {
                        Read::Static(segment) => canonical.push(*segment),
                        Read::Referent => {
                            canonical.push(CanonicalStructuralPathSegment::Referent);
                        }
                        Read::Index(index) => {
                            let literal = match index.as_ref() {
                                ScalarTerm::Value { id, .. } => literal_scalars
                                    .iter()
                                    .find(|(formal, _)| formal == id)
                                    .map(|(_, value)| *value),
                                index => index.integer_value().map(|(_, value)| value),
                            };
                            let Some(fixed_index) = literal.and_then(|value| match value {
                                IntegerValue::Unsigned(unsigned_value) => {
                                    u64::try_from(unsigned_value).ok()
                                }
                                IntegerValue::Signed(signed_value) => {
                                    u64::try_from(signed_value).ok()
                                }
                            }) else {
                                return;
                            };
                            canonical.push(CanonicalStructuralPathSegment::FixedIndex(fixed_index));
                        }
                        Read::Extent if position + 1 == path.len() => extent = true,
                        Read::Extent | Read::Alignment => return,
                    }
                }
                leaves.push(Self {
                    root: *root,
                    has_fixed_index: canonical.iter().any(|segment| {
                        matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_))
                    }),
                    path: canonical,
                    extent,
                    scalar_type: *scalar_type,
                });
            }
            _ => {}
        });
        leaves
    }
}

impl Lowering<'_> {
    /// Name the caller's storage at the proof argument. This path walk cannot
    /// emit an operation or turn an unevaluated index or temporary into a value.
    pub(in crate::lower) fn erased_referent(
        &mut self,
        argument: &crate::body::Expression,
        field: Option<semantic_vocabulary::StructuralFieldId>,
        scalar: ScalarType,
    ) -> Checked<ScalarTerm> {
        use super::{Bound, Step};
        use crate::body::{ExpressionKind, ValueType};
        let ExpressionKind::Borrow { place, .. } = &argument.kind else {
            return Err(self.internal("erased reference argument lost its shared borrow"));
        };
        let mut prefix: Vec<_> = field
            .map(CanonicalStructuralPathSegment::Field)
            .into_iter()
            .collect();
        let mut current = place.as_ref();
        let slot = loop {
            match &current.kind {
                ExpressionKind::Slot(slot) => break *slot,
                ExpressionKind::Referent(descriptor) => {
                    prefix.push(CanonicalStructuralPathSegment::Referent);
                    current = descriptor;
                }
                ExpressionKind::Field { base, field } => {
                    let Some(ValueType::Record(owner, ..)) = base.result else {
                        return Err(self.internal("erased projection has no owner"));
                    };
                    let field = self
                        .declared(Step::Field {
                            owner,
                            field: *field,
                        })?
                        .id;
                    prefix.push(CanonicalStructuralPathSegment::Field(field));
                    current = base;
                }
                _ => {
                    return Err(crate::refuse(
                        self.id,
                        Construct::Machine,
                        crate::Unserved::Expression(
                            "erased reference needs a statically named place",
                        ),
                    ));
                }
            }
        };
        let bound = *self.slot_mut(slot)?;
        if prefix.is_empty() && matches!(bound, Some(Bound::Scalar(_) | Bound::Erased(_))) {
            return Ok(self.witness(current)?.term(&self.erased_applications));
        }
        if let Some(Bound::ErasedRecord(first)) = bound
            && let [CanonicalStructuralPathSegment::Field(field)] = prefix.as_slice()
            && let ValueType::Record(owner, ..) = self.slot_type(slot)?
            && let crate::StorageShape::Record(fields) = &self.record_type(owner)?.shape
            && let Some(offset) = fields.iter().position(|declared| declared.id == *field)
        {
            let id = semantic_vocabulary::ValueId::new(first.get() + offset as u64)
                .ok_or_else(|| self.internal("erased referent field identity overflow"))?;
            return Ok(ScalarTerm::Value {
                id,
                scalar_type: scalar,
            });
        }
        let (mut root, mut path) = match bound {
            Some(Bound::Home(root) | Bound::Record(root)) => (root, Vec::new()),
            Some(Bound::Observed(index)) => {
                let (root, segments) = self.lineage(self.observed[index].place())?;
                let mut path = Vec::with_capacity(segments.len());
                for segment in segments {
                    path.push(match segment {
                        Segment::Field(field) => CanonicalStructuralPathSegment::Field(field),
                        Segment::Case(case) => CanonicalStructuralPathSegment::Case(case),
                        Segment::FixedIndex(index) => {
                            CanonicalStructuralPathSegment::FixedIndex(index)
                        }
                        Segment::Referent => CanonicalStructuralPathSegment::Referent,
                        _ => {
                            return Err(crate::refuse(
                                self.id,
                                Construct::Machine,
                                crate::Unserved::Expression(
                                    "erased reference with a dynamic projection",
                                ),
                            ));
                        }
                    });
                }
                (root, path)
            }
            _ => {
                return Err(crate::refuse(
                    self.id,
                    Construct::Machine,
                    crate::Unserved::Expression("erased reference has no established backing"),
                ));
            }
        };
        path.extend(prefix.into_iter().rev());
        // Last-use planning can release a named descriptor immediately when
        // the only remaining use is in a proof. The logical observation names
        // the place lent, whose value and availability are checked at the call.
        if path.first() == Some(&CanonicalStructuralPathSegment::Referent)
            && let Some(lender) = self.direct_shared_lender(root)
        {
            root = lender;
            path.remove(0);
        }
        let mut exact = self.exact_root(root)?;
        for segment in &path {
            exact = self.project(exact, projection(*segment))?;
        }
        self.name_contents(exact, ValueType::plain(scalar))?;
        match scalar {
            ScalarType::BooleanBits(_) => Ok(ScalarTerm::boolean_field_path(root, path)),
            ScalarType::Integer(integer) => Ok(ScalarTerm::integer_field_path(root, path, integer)),
            ScalarType::IeeeFloat(format) => {
                Ok(ScalarTerm::ieee_float_field_path(root, path, format))
            }
            ScalarType::Callable(_) => Err(crate::refuse(
                self.id,
                Construct::Machine,
                crate::Unserved::Expression("erased reference to a callable value"),
            )),
        }
    }

    /// The direct shared borrow still has its original lender in this block
    /// when nothing since formation has read, exposed, or written storage.
    /// Other descriptor flows keep their ordinary place and lifetime checks.
    fn direct_shared_lender(&self, descriptor: PlaceId) -> Option<PlaceId> {
        let (kind, _) = self.roots.get(descriptor)?;
        let (producer, _) = kind.as_operation_result()?;
        let operations = &self.blocks.get(self.current?)?.operations;
        // Structural producers are emitted directly into their draft block.
        let mut after = operations.iter().rev();
        let formation = after.find(|operation| {
            operation.id == producer || !operation.kind.storage_uses().is_empty()
        })?;
        if formation.id != producer {
            return None;
        }
        let OperationKind::EstablishReference {
            source,
            storage: None,
        } = &formation.kind
        else {
            return None;
        };
        (source.access == StructuralAccess::SharedBorrow && source.path.is_empty())
            .then_some(source.place)
    }

    pub(in crate::lower) fn name_clause_contents(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
    ) -> Checked<()> {
        self.name_call_clause_contents(clause, bindings, result, &[], &[])
    }

    pub(in crate::lower) fn name_call_clause_contents(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
        literal_scalars: &[(
            semantic_vocabulary::ValueId,
            semantic_vocabulary::IntegerValue,
        )],
    ) -> Checked<()> {
        self.name_observations(
            &Observation::in_call_clause(clause, literal_scalars),
            bindings,
            result,
            argument_types,
        )?;
        self.name_tested_cases(clause, bindings, result, argument_types)?;
        self.name_identity_subjects(clause, bindings, result, argument_types)
    }

    /// Name any scalar leaves (including fixed-index array elements) and
    /// tested sum cases of a structural call result observed by the callee's
    /// postconditions.
    pub(in crate::lower) fn name_result_clause_contents(
        &mut self,
        clause: &Proposition,
        result_place: PlaceId,
        actual: ExactPlaceId,
        result_types: Option<(StructuralTypeId, StructuralTypeId)>,
    ) -> Checked<()> {
        let observations: Vec<Observation> = Observation::in_clause(clause)
            .into_iter()
            .filter(|observation| observation.root == result_place)
            .collect();
        if !observations.is_empty() {
            self.name_observations(
                &observations,
                &[(result_place, actual)],
                None,
                &[result_types],
            )?;
        }
        self.name_tested_cases(clause, &[(result_place, actual)], None, &[result_types])?;
        self.name_identity_subjects(clause, &[(result_place, actual)], None, &[result_types])
    }

    /// Intern projected subjects named by typed `DeclarationIdentity` clauses
    /// so storage whole-input tracing can name those exact call projections
    /// through subsequent copies and identity-preserving calls.
    fn name_identity_subjects(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
    ) -> Checked<()> {
        if self.structural_types.is_empty() {
            return Ok(());
        }
        let mut pending = vec![clause];
        while let Some(clause) = pending.pop() {
            match clause {
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    pending.extend(parts.iter().rev());
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(conclusion);
                    pending.push(premise);
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner)
                | Proposition::Universal { body: inner, .. } => pending.push(inner),
                Proposition::DeclarationIdentity(identity) => {
                    for value in &identity.values {
                        let semantic_vocabulary::ClauseOperand::Input(subject) = &value.operand
                        else {
                            continue;
                        };
                        if Some(subject.root()) == result || subject.path().is_empty() {
                            continue;
                        }
                        let Some((position, &(_, mut leaf))) = bindings
                            .iter()
                            .enumerate()
                            .find(|(_, (formal, _))| *formal == subject.root())
                        else {
                            continue;
                        };
                        let mut path = subject.path().to_vec();
                        if let Some(&Some((formal, actual))) = argument_types.get(position)
                            && formal != actual
                        {
                            let Some(translated) = terminal_semantics::call_projection::translate(
                                self.structural_types,
                                formal,
                                actual,
                                &path,
                            ) else {
                                continue;
                            };
                            path = translated;
                        }
                        for segment in path {
                            leaf = self.project(leaf, projection(segment))?;
                        }
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }

    /// A clause observes the tag at its exact projected place, including when
    /// the body never reads that field.
    fn name_tested_cases(
        &mut self,
        clause: &Proposition,
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
    ) -> Checked<()> {
        // A callable header has no body storage or snapshot names to publish.
        if self.structural_types.is_empty() {
            return Ok(());
        }
        let mut pending = vec![clause];
        while let Some(clause) = pending.pop() {
            match clause {
                Proposition::Conjunction(parts) | Proposition::Disjunction(parts) => {
                    pending.extend(parts.iter().rev())
                }
                Proposition::Implication {
                    premise,
                    conclusion,
                } => {
                    pending.push(conclusion);
                    pending.push(premise);
                }
                Proposition::IsMere(inner)
                | Proposition::Squash(inner)
                | Proposition::Boxed(inner)
                | Proposition::Universal { body: inner, .. } => pending.push(inner),
                Proposition::StructuralCaseMembership { subject, .. }
                    if Some(subject.root()) != result =>
                {
                    let Some((position, &(_, mut leaf))) = bindings
                        .iter()
                        .enumerate()
                        .find(|(_, (formal, _))| *formal == subject.root())
                    else {
                        continue;
                    };
                    let mut path = subject.path().to_vec();
                    let sum = if let Some(&Some((formal, actual))) = argument_types.get(position) {
                        if formal != actual {
                            path = terminal_semantics::call_projection::translate(
                                self.structural_types,
                                formal,
                                actual,
                                &path,
                            )
                            .ok_or_else(|| {
                                self.internal("case test has no corresponding actual field")
                            })?;
                        }
                        match self.structural_type_index {
                            Some(type_index) => terminal_semantics::canonical_structural_path_tip(
                                type_index, actual, &path,
                            ),
                            None => terminal_semantics::canonical_structural_path_tip(
                                self.structural_types.iter(),
                                actual,
                                &path,
                            ),
                        }
                    } else {
                        let (root, segments) = self.lineage(leaf)?;
                        let Some(&(_, carrier)) = self.roots.get(root) else {
                            continue;
                        };
                        let prefix = segments
                            .into_iter()
                            .map(|segment| match segment {
                                Segment::Field(field_id) => {
                                    Some(CanonicalStructuralPathSegment::Field(field_id))
                                }
                                Segment::Case(case_id) => {
                                    Some(CanonicalStructuralPathSegment::Case(case_id))
                                }
                                Segment::FixedIndex(fixed_index) => {
                                    Some(CanonicalStructuralPathSegment::FixedIndex(fixed_index))
                                }
                                Segment::Referent => Some(CanonicalStructuralPathSegment::Referent),
                                _ => None,
                            })
                            .collect::<Option<Vec<_>>>();
                        let Some(mut exact) = prefix else { continue };
                        exact.extend_from_slice(&path);
                        match self.structural_type_index {
                            Some(type_index) => terminal_semantics::canonical_structural_path_tip(
                                type_index, carrier, &exact,
                            ),
                            None => terminal_semantics::canonical_structural_path_tip(
                                self.structural_types.iter(),
                                carrier,
                                &exact,
                            ),
                        }
                    }
                    .ok_or_else(|| self.internal("a tested case has no declared sum type"))?
                    .id;
                    for segment in path {
                        leaf = self.project(leaf, projection(segment))?;
                    }
                    self.initial_case(leaf, sum)?;
                }
                _ => {}
            }
        }
        Ok(())
    }

    pub(super) fn name_observations(
        &mut self,
        observations: &[Observation],
        bindings: &[(PlaceId, ExactPlaceId)],
        result: Option<PlaceId>,
        argument_types: &[Option<(StructuralTypeId, StructuralTypeId)>],
    ) -> Checked<()> {
        for observation in observations {
            let root = observation.root;
            // The declared output is not an invocation input. Its actual
            // returned storage is observed at the exit, not named as an
            // entry snapshot of an unavailable result.
            if Some(root) == result {
                continue;
            }
            let Some((position, &(_, mut leaf))) = bindings
                .iter()
                .enumerate()
                .find(|(_, (formal, _))| *formal == root)
            else {
                return Err(self.internal("a contract observation has no structural subject"));
            };
            let translated;
            let path = if let Some(Some((formal_type, actual_type))) = argument_types.get(position)
                && formal_type != actual_type
            {
                translated = terminal_semantics::call_projection::translate(
                    self.structural_types,
                    *formal_type,
                    *actual_type,
                    &observation.path,
                )
                .ok_or_else(|| {
                    self.internal(
                        "a call contract projection is absent from the actual storage type",
                    )
                })?;
                &translated
            } else {
                &observation.path
            };
            if !self.path_has_valid_fixed_indices(leaf, path)? {
                continue;
            }
            for &segment in path {
                leaf = self.project(leaf, projection(segment))?;
            }
            if observation.extent {
                leaf = self.project(leaf, Segment::Extent)?;
            }
            self.initial_content(leaf, observation.scalar_type)?;
        }
        Ok(())
    }

    fn path_has_valid_fixed_indices(
        &self,
        leaf: ExactPlaceId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Checked<bool> {
        if !path
            .iter()
            .any(|segment| matches!(segment, CanonicalStructuralPathSegment::FixedIndex(_)))
        {
            return Ok(true);
        }
        let (root, base_segments) = self.lineage(leaf)?;
        let Some(&(_, root_type)) = self.roots.get(root) else {
            return Ok(false);
        };
        let mut full = Vec::with_capacity(base_segments.len() + path.len());
        for segment in base_segments {
            let Some(canonical) = (match segment {
                Segment::Field(id) => Some(CanonicalStructuralPathSegment::Field(id)),
                Segment::Case(id) => Some(CanonicalStructuralPathSegment::Case(id)),
                Segment::FixedIndex(index) => {
                    Some(CanonicalStructuralPathSegment::FixedIndex(index))
                }
                Segment::Referent => Some(CanonicalStructuralPathSegment::Referent),
                Segment::Extent
                | Segment::RuntimeIndex { .. }
                | Segment::AnyElement
                | Segment::RepresentationView { .. }
                | Segment::FixedRange { .. }
                | Segment::UnknownContents => None,
            }) else {
                return Ok(false);
            };
            full.push(canonical);
        }
        let prefix_len = full.len();
        full.extend_from_slice(path);
        for (offset, segment) in path.iter().enumerate() {
            let CanonicalStructuralPathSegment::FixedIndex(index) = *segment else {
                continue;
            };
            let Some(container) = (match self.structural_type_index {
                Some(type_index) => terminal_semantics::canonical_structural_path_tip(
                    type_index,
                    root_type,
                    &full[..prefix_len + offset],
                ),
                None => terminal_semantics::canonical_structural_path_tip(
                    self.structural_types.iter(),
                    root_type,
                    &full[..prefix_len + offset],
                ),
            }) else {
                return Ok(false);
            };
            let within = match container.shape {
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(length),
                    ..
                } => index < length,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. },
                ) => index < capacity,
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. },
                )
                | StructuralTypeShape::ElementView { .. } => {
                    // Dynamic views have no per-index descriptor slots in
                    // `terminal-semantics`, so a fixed-index path over a view
                    // cannot resolve through `Storage::backing` when it also
                    // crosses a `Referent`. Leave such observations out of
                    // `StorageContent` so Stage 06 binds them via `entry_read`.
                    !full.contains(&CanonicalStructuralPathSegment::Referent)
                }
                _ => false,
            };
            if !within {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(in crate::lower) fn name_clause_structural_reads(
        &mut self,
        machine: &TerminalMachine,
    ) -> Checked<()> {
        // Each predicate is already in its owner's scope. A call-site clause
        // still uses the caller's substitutions and is never imported here.
        let mut indexed = Vec::new();
        for clause in machine
            .contract
            .requires
            .iter()
            .chain(self.invariants.iter().map(|row| &row.predicate))
        {
            clause.visit_scalar_terms(|term| {
                let ScalarTerm::StructuralRead {
                    root,
                    path,
                    scalar_type,
                } = term
                else {
                    return;
                };
                use semantic_vocabulary::ScalarReadProjection as Read;
                let segments: Option<Vec<_>> = path
                    .iter()
                    .map(|step| {
                        Some(match step {
                            Read::Referent => Segment::Referent,
                            Read::Extent => Segment::Extent,
                            // A location's geometry does not have a writable content version.
                            Read::Alignment => return None,
                            Read::Static(step) => projection(*step),
                            Read::Index(term) => match term.as_ref() {
                                ScalarTerm::Value { id, .. } => {
                                    Segment::RuntimeIndex { selector: *id }
                                }
                                _ => return None,
                            },
                        })
                    })
                    .collect();
                if let Some(segments) = segments {
                    indexed.push((*root, segments, *scalar_type));
                }
            });
        }
        for (root, segments, scalar_type) in indexed {
            let mut leaf = self.exact_root(root)?;
            for step in segments {
                leaf = self.project(leaf, step)?;
            }
            self.initial_content(leaf, scalar_type)?;
        }
        Ok(())
    }

    /// Named qualifications and type defaults name the same current storage
    /// that restoration and entry-premise checks inspect. Drive this inventory
    /// from the places and explicit qualifications this machine actually
    /// observes, instead of expanding unreferenced fixed arrays or sum cases.
    fn name_default_observations(
        &mut self,
        subject: PlaceId,
        exact: ExactPlaceId,
        observations: &[Observation],
        prev_segments: &mut Vec<CanonicalStructuralPathSegment>,
        prev_leaves: &mut Vec<ExactPlaceId>,
    ) -> Checked<()> {
        prev_segments.clear();
        prev_leaves.clear();
        for observation in observations {
            if observation.root != subject {
                return Err(self.internal("a contract observation has no structural subject"));
            }
            if observation.has_fixed_index
                && !self.path_has_valid_fixed_indices(exact, &observation.path)?
            {
                continue;
            }
            let shared = prev_segments
                .iter()
                .zip(observation.path.iter())
                .take_while(|(left, right)| left == right)
                .count();
            prev_segments.truncate(shared);
            prev_leaves.truncate(shared);
            let mut leaf = prev_leaves.last().copied().unwrap_or(exact);
            for &segment in &observation.path[shared..] {
                leaf = self.project(leaf, projection(segment))?;
                prev_segments.push(segment);
                prev_leaves.push(leaf);
            }
            if observation.extent {
                leaf = self.project(leaf, Segment::Extent)?;
            }
            self.initial_content(leaf, observation.scalar_type)?;
        }
        Ok(())
    }

    pub(in crate::lower) fn name_default_contents(
        &mut self,
        machine: &TerminalMachine,
        types: &[StructuralTypeDeclaration],
        type_index: Option<&terminal_semantics::descriptor_lifetimes::StructuralTypeIndex<'_>>,
        type_tree_has_requires: &[bool],
        default_observations: &DefaultObservationTable,
    ) -> Checked<()> {
        use terminal_semantics::structural_qualifications::DefaultRequirements;

        let subject = terminal_check_tables::program::self_place()
            .ok_or_else(|| self.internal("default clause subject identity"))?;
        let requirements = match type_index {
            Some(index) => DefaultRequirements::with_type_index(
                index,
                &self.qualifications.structural,
                machine,
            ),
            None => DefaultRequirements::new(types, &self.qualifications.structural, machine),
        }
        .map_err(|error| self.internal(error.detail))?;
        let seeds = requirements
            .declared_snapshot_seeds()
            .map_err(|error| self.internal(error.detail))?;
        let mut clauses = ClauseObservations::default();
        let mut by_clause = ClauseIndex::default();
        let mut seed_clauses = Vec::new();
        let mut seed_done = Vec::new();
        let mut prev_segments: Vec<CanonicalStructuralPathSegment> = Vec::new();
        let mut prev_leaves: Vec<ExactPlaceId> = Vec::new();
        for (root, path, carrier) in seeds {
            let Some((_, root_type)) = self.roots.get(root) else {
                continue;
            };
            let has_memberships = requirements.root_has_declared_memberships(root)
                && requirements.has_declared_memberships(root, &path);
            if !has_memberships && let Some(obs) = default_observations.type_observations(carrier) {
                if obs.is_empty() {
                    continue;
                }
                let exact = if path.is_empty() {
                    if *root_type != carrier {
                        return Err(self.internal("a default clause changed its actual carrier"));
                    }
                    self.exact_root(root)?
                } else {
                    let (selected, resolved) = (match type_index {
                        Some(index) => terminal_semantics::canonical_static_projection(
                            index, *root_type, &path,
                        ),
                        None => terminal_semantics::canonical_static_projection(
                            types.iter(),
                            *root_type,
                            &path,
                        ),
                    })
                    .ok_or_else(|| {
                        self.internal("a default clause has no exact canonical storage path")
                    })?;
                    if resolved.id != carrier {
                        return Err(self.internal("a default clause changed its actual carrier"));
                    }
                    let mut exact = self.exact_root(root)?;
                    for segment in selected {
                        exact = self.project(exact, projection(segment))?;
                    }
                    exact
                };
                let slot = (exact.get() - 1) as usize;
                if slot >= seed_done.len() {
                    seed_done.resize(slot + 1, false);
                }
                if !seed_done[slot] {
                    seed_done[slot] = true;
                    self.name_default_observations(
                        subject,
                        exact,
                        obs,
                        &mut prev_segments,
                        &mut prev_leaves,
                    )?;
                }
                continue;
            }
            let mut indices = Vec::new();
            let mut domain_ids = Vec::new();
            let mut all_fast = default_observations.type_observations(carrier).is_some();
            if all_fast {
                domain_ids = requirements
                    .snapshot_domains_at(root, &path, carrier)
                    .map_err(|error| self.internal(error.detail))?;
                for &id in &domain_ids {
                    if default_observations.domain_observations(id).is_none() {
                        all_fast = false;
                        break;
                    }
                }
            }
            if !all_fast {
                let required = requirements
                    .snapshot_at(root, &path, carrier)
                    .map_err(|error| self.internal(error.detail))?;
                if required.is_empty() {
                    continue;
                }
                indices.reserve(required.len());
                for item in required {
                    let clause = requirements
                        .clause(&item)
                        .map_err(|error| self.internal(error.detail))?;
                    let index = by_clause.intern(item.carrier, clause, &mut clauses);
                    if !clauses.get(index).is_empty() {
                        indices.push(index);
                    }
                }
                if indices.is_empty() {
                    continue;
                }
            } else if default_observations
                .type_observations(carrier)
                .is_none_or(<[_]>::is_empty)
                && domain_ids.iter().all(|&id| {
                    default_observations
                        .domain_observations(id)
                        .is_none_or(<[_]>::is_empty)
                })
            {
                continue;
            }
            let exact = if path.is_empty() {
                if *root_type != carrier {
                    return Err(self.internal("a default clause changed its actual carrier"));
                }
                self.exact_root(root)?
            } else {
                let (selected, resolved) = (match type_index {
                    Some(index) => {
                        terminal_semantics::canonical_static_projection(index, *root_type, &path)
                    }
                    None => terminal_semantics::canonical_static_projection(
                        types.iter(),
                        *root_type,
                        &path,
                    ),
                })
                .ok_or_else(|| {
                    self.internal("a default clause has no exact canonical storage path")
                })?;
                if resolved.id != carrier {
                    return Err(self.internal("a default clause changed its actual carrier"));
                }
                let mut exact = self.exact_root(root)?;
                for segment in selected {
                    exact = self.project(exact, projection(segment))?;
                }
                exact
            };
            if all_fast {
                let slot = (exact.get() - 1) as usize;
                if slot >= seed_done.len() {
                    seed_done.resize(slot + 1, false);
                }
                if !seed_done[slot] {
                    seed_done[slot] = true;
                    if let Some(obs) = default_observations.type_observations(carrier)
                        && !obs.is_empty()
                    {
                        self.name_default_observations(
                            subject,
                            exact,
                            obs,
                            &mut prev_segments,
                            &mut prev_leaves,
                        )?;
                    }
                }
                for id in domain_ids {
                    if let Some(obs) = default_observations.domain_observations(id)
                        && !obs.is_empty()
                    {
                        self.name_default_observations(
                            subject,
                            exact,
                            obs,
                            &mut prev_segments,
                            &mut prev_leaves,
                        )?;
                    }
                }
            } else {
                for index in indices {
                    seed_clauses.push((exact, index));
                }
            }
        }
        for (exact, index) in seed_clauses {
            self.name_observations(clauses.get(index), &[(subject, exact)], None, &[])?;
        }

        let aliases = collect_alias_edges(machine, types, |place| {
            self.roots.get(place).map(|(_, ty)| *ty)
        });
        let result_root = machine.result.structural().map(|result| result.place);
        let root_may_have_defaults =
            collect_roots_with_possible_defaults(machine, types, type_tree_has_requires);
        #[derive(Clone, Copy)]
        enum CarrierStep {
            None,
            Structural(StructuralTypeId),
            Case {
                sum_type: StructuralTypeId,
                case_id: semantic_vocabulary::StructuralCaseId,
            },
        }
        let mut place_roots: Vec<Option<PlaceId>> = Vec::new();
        let mut place_carriers: Vec<CarrierStep> = Vec::new();
        let mut segments_buf: Vec<Segment> = Vec::new();
        let mut structural_path_buf: Vec<StructuralPathSegment> = Vec::new();
        // Lazy per-edge base `project_chain(exact_root(edge.target_root), &edge.target_prefix)`
        // and flat per-place mapped-target table so descendant projections step in O(1)
        // (`self.project(parent_mapped, segment)`) instead of re-walking `lineage_into` + prefix.
        let mut edge_bases: Vec<Option<ExactPlaceId>> = vec![None; aliases.edges.len()];
        let mut place_alias_offsets: Vec<u32> = Vec::new();
        let mut place_alias_targets: Vec<Option<ExactPlaceId>> = Vec::new();
        let has_any_aliases = !aliases.is_empty();
        let type_subtree_needs_walk = |ty: StructuralTypeId, root: PlaceId| -> bool {
            type_tree_has_requires.get((ty.get() - 1) as usize).copied() != Some(false)
                || requirements.root_has_wildcard_memberships(root)
        };
        let mut next_place = 1usize;
        let mut saw_fixed_index_segment = false;
        let mut propagated_demands: Vec<Option<ScalarType>> = Vec::new();
        let mut pending_demand_slots: Vec<usize> = Vec::new();
        loop {
            let mut progressed = false;
            while next_place <= self.tables.places.len() {
                let exact = ExactPlaceId::new(next_place as u64)
                    .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
                let place_slot = next_place - 1;
                next_place += 1;
                if place_roots.len() <= place_slot {
                    place_roots.resize(place_slot + 1, None);
                    place_carriers.resize(place_slot + 1, CarrierStep::None);
                    if has_any_aliases {
                        place_alias_offsets.resize(place_slot + 1, u32::MAX);
                    }
                }
                let origin = self
                    .tables
                    .places
                    .get(exact)
                    .ok_or_else(|| self.internal("an exact place has no row"))?
                    .origin;
                let (root, carrier_step) = match origin {
                    PlaceOrigin::Root(root) => {
                        let step = match self.roots.get(root) {
                            Some(&(_, ty)) if type_subtree_needs_walk(ty, root) => {
                                CarrierStep::Structural(ty)
                            }
                            Some(_) | None => CarrierStep::None,
                        };
                        (root, step)
                    }
                    PlaceOrigin::Projection { parent, segment } => {
                        if matches!(segment, Segment::FixedIndex(_)) {
                            saw_fixed_index_segment = true;
                        }
                        let parent_slot = (parent.get() - 1) as usize;
                        if parent_slot < place_slot
                            && let Some(root) = place_roots[parent_slot]
                        {
                            let may_default_root = root_may_have_defaults
                                .get((root.get() - 1) as usize)
                                != Some(&false);
                            let step = if may_default_root {
                                match place_carriers[parent_slot] {
                                    CarrierStep::None => CarrierStep::None,
                                    CarrierStep::Structural(current) => {
                                        let shape = match type_index {
                                            Some(index) => index
                                                .find(current)
                                                .map(|type_entry| &type_entry.shape),
                                            None => find_type(types, current)
                                                .map(|type_entry| &type_entry.shape),
                                        };
                                        match segment {
                                            Segment::Field(field_id) => {
                                                if let Some(StructuralTypeShape::Record {
                                                    fields,
                                                    ..
                                                }) = shape
                                                    && let Some(field) =
                                                        fields.iter().find(|candidate| {
                                                            candidate.id == field_id
                                                                && !candidate.relevance.is_erased()
                                                        })
                                                    && let StructuralFieldType::Structural(nested) =
                                                        field.field_type
                                                    && type_subtree_needs_walk(nested, root)
                                                {
                                                    CarrierStep::Structural(nested)
                                                } else {
                                                    CarrierStep::None
                                                }
                                            }
                                            Segment::Case(case_id) => {
                                                if let Some(StructuralTypeShape::Sum { cases }) =
                                                    shape
                                                    && cases
                                                        .iter()
                                                        .any(|candidate| candidate.id == case_id)
                                                {
                                                    CarrierStep::Case {
                                                        sum_type: current,
                                                        case_id,
                                                    }
                                                } else {
                                                    CarrierStep::None
                                                }
                                            }
                                            Segment::FixedIndex(_)
                                            | Segment::RuntimeIndex { .. }
                                            | Segment::AnyElement => {
                                                if let Some(
                                                    StructuralTypeShape::FixedArray {
                                                        element, ..
                                                    }
                                                    | StructuralTypeShape::ElementView {
                                                        element,
                                                        ..
                                                    },
                                                ) = shape
                                                    && type_subtree_needs_walk(*element, root)
                                                {
                                                    CarrierStep::Structural(*element)
                                                } else {
                                                    CarrierStep::None
                                                }
                                            }
                                            Segment::Referent
                                            | Segment::Extent
                                            | Segment::RepresentationView { .. }
                                            | Segment::FixedRange { .. }
                                            | Segment::UnknownContents => CarrierStep::None,
                                        }
                                    }
                                    CarrierStep::Case { sum_type, case_id } => {
                                        let shape = match type_index {
                                            Some(index) => index
                                                .find(sum_type)
                                                .map(|type_entry| &type_entry.shape),
                                            None => find_type(types, sum_type)
                                                .map(|type_entry| &type_entry.shape),
                                        };
                                        if let Segment::Field(field_id) = segment
                                            && let Some(StructuralTypeShape::Sum { cases }) = shape
                                            && let Some(case) = cases
                                                .iter()
                                                .find(|candidate| candidate.id == case_id)
                                            && let Some(field) =
                                                case.fields.iter().find(|candidate| {
                                                    candidate.id == field_id
                                                        && !candidate.relevance.is_erased()
                                                })
                                            && let StructuralFieldType::Structural(nested) =
                                                field.field_type
                                            && type_subtree_needs_walk(nested, root)
                                        {
                                            CarrierStep::Structural(nested)
                                        } else {
                                            CarrierStep::None
                                        }
                                    }
                                }
                            } else {
                                CarrierStep::None
                            };
                            (root, step)
                        } else {
                            let root = self.root_of(exact)?;
                            let step = match self.roots.get(root) {
                                Some(&(_, root_type)) => {
                                    let _ = self.lineage_into(exact, &mut segments_buf)?;
                                    segment_path_to_structural_carrier_into(
                                        types,
                                        root_type,
                                        &segments_buf,
                                        &mut structural_path_buf,
                                    )
                                    .map_or(CarrierStep::None, CarrierStep::Structural)
                                }
                                None => CarrierStep::None,
                            };
                            (root, step)
                        }
                    }
                };
                place_roots[place_slot] = Some(root);
                place_carriers[place_slot] = carrier_step;
                if Some(root) == result_root {
                    continue;
                }
                let root_edge_range = aliases.edge_range(root);
                let has_root_edges = !root_edge_range.is_empty();
                let may_default =
                    root_may_have_defaults.get((root.get() - 1) as usize) != Some(&false);
                if !has_root_edges && !may_default {
                    continue;
                }
                let root_has_wildcard = may_default
                    && matches!(carrier_step, CarrierStep::Structural(_))
                    && requirements.root_has_wildcard_memberships(root);
                if root_has_wildcard {
                    let _ = self.lineage_into(exact, &mut segments_buf)?;
                }
                if has_root_edges {
                    let demanded = self
                        .demanded_contents
                        .get((exact.get() - 1) as usize)
                        .copied()
                        .flatten();
                    let target_start = place_alias_targets.len();
                    let edge_count = root_edge_range.len();
                    let incremental_parent = match origin {
                        PlaceOrigin::Root(_) => Some(None),
                        PlaceOrigin::Projection { parent, segment } => {
                            let parent_slot = (parent.get() - 1) as usize;
                            let parent_offset = place_alias_offsets
                                .get(parent_slot)
                                .copied()
                                .unwrap_or(u32::MAX);
                            if parent_slot < place_slot && parent_offset != u32::MAX {
                                let parent_is_root = matches!(
                                    self.tables.places.get(parent).map(|row| row.origin),
                                    Some(PlaceOrigin::Root(_))
                                );
                                Some(Some((parent_offset as usize, parent_is_root, segment)))
                            } else {
                                None
                            }
                        }
                    };
                    if incremental_parent.is_none() && !root_has_wildcard {
                        let _ = self.lineage_into(exact, &mut segments_buf)?;
                    }
                    if let Ok(offset_u32) = u32::try_from(target_start)
                        && offset_u32 != u32::MAX
                    {
                        place_alias_offsets[place_slot] = offset_u32;
                    }
                    place_alias_targets.reserve(edge_count);
                    for (local_index, edge_index) in root_edge_range.enumerate() {
                        let edge = &aliases.edges[edge_index];
                        if self.roots.get(edge.target_root).is_none() {
                            place_alias_targets.push(None);
                            continue;
                        }
                        let mapped = match incremental_parent {
                            Some(None) => {
                                // `exact` is `PlaceOrigin::Root(root)`: empty segment path.
                                if edge.strip_referent {
                                    None
                                } else {
                                    let base = match edge_bases[edge_index] {
                                        Some(existing_base) => existing_base,
                                        None => {
                                            let mut place = self.exact_root(edge.target_root)?;
                                            for &segment in &edge.target_prefix {
                                                place = self.project(place, segment)?;
                                            }
                                            edge_bases[edge_index] = Some(place);
                                            place
                                        }
                                    };
                                    Some(base)
                                }
                            }
                            Some(Some((parent_offset, parent_is_root, segment))) => {
                                if edge.strip_referent && parent_is_root {
                                    if segment == Segment::Referent {
                                        let base = match edge_bases[edge_index] {
                                            Some(existing_base) => existing_base,
                                            None => {
                                                let mut place =
                                                    self.exact_root(edge.target_root)?;
                                                for &prefix_segment in &edge.target_prefix {
                                                    place = self.project(place, prefix_segment)?;
                                                }
                                                edge_bases[edge_index] = Some(place);
                                                place
                                            }
                                        };
                                        Some(base)
                                    } else {
                                        None
                                    }
                                } else if let Some(parent_mapped) =
                                    place_alias_targets[parent_offset + local_index]
                                {
                                    Some(self.project(parent_mapped, segment)?)
                                } else {
                                    None
                                }
                            }
                            None => {
                                let tail = if edge.strip_referent {
                                    segments_buf.split_first().and_then(|(first, rest)| {
                                        (*first == Segment::Referent).then_some(rest)
                                    })
                                } else {
                                    Some(&segments_buf[..])
                                };
                                match tail {
                                    Some(tail) => {
                                        let mut mapped = match edge_bases[edge_index] {
                                            Some(existing_base) => existing_base,
                                            None => {
                                                let mut place =
                                                    self.exact_root(edge.target_root)?;
                                                for &prefix_segment in &edge.target_prefix {
                                                    place = self.project(place, prefix_segment)?;
                                                }
                                                edge_bases[edge_index] = Some(place);
                                                place
                                            }
                                        };
                                        for &segment in tail {
                                            mapped = self.project(mapped, segment)?;
                                        }
                                        Some(mapped)
                                    }
                                    None => None,
                                }
                            }
                        };
                        place_alias_targets.push(mapped);
                        if let (Some(mapped), Some(scalar_type)) = (mapped, demanded) {
                            self.initial_content(mapped, scalar_type)?;
                        }
                    }
                }
                if !may_default {
                    continue;
                }
                let CarrierStep::Structural(carrier) = carrier_step else {
                    continue;
                };
                let has_memberships = if root_has_wildcard {
                    let Some(&(_, root_type)) = self.roots.get(root) else {
                        continue;
                    };
                    if segment_path_to_structural_carrier_into(
                        types,
                        root_type,
                        &segments_buf,
                        &mut structural_path_buf,
                    )
                    .is_none()
                    {
                        continue;
                    }
                    requirements.has_declared_memberships(root, &structural_path_buf)
                } else {
                    false
                };
                if !has_memberships
                    && let Some(obs) = default_observations.type_observations(carrier)
                {
                    if !obs.is_empty() {
                        let slot = (exact.get() - 1) as usize;
                        if !seed_done.get(slot).copied().unwrap_or(false) {
                            self.name_default_observations(
                                subject,
                                exact,
                                obs,
                                &mut prev_segments,
                                &mut prev_leaves,
                            )?;
                        }
                    }
                    continue;
                }
                let required = requirements
                    .snapshot_at(root, &structural_path_buf, carrier)
                    .map_err(|error| self.internal(error.detail))?;
                if required.is_empty() {
                    continue;
                }
                let mut all_fast = default_observations.type_observations(carrier).is_some();
                let mut domain_ids = Vec::new();
                for item in &required {
                    match item.domain() {
                        None => {
                            if item.carrier != carrier {
                                all_fast = false;
                            }
                        }
                        Some(id) => {
                            if default_observations.domain_observations(id).is_some() {
                                domain_ids.push(id);
                            } else {
                                all_fast = false;
                            }
                        }
                    }
                }
                if all_fast {
                    if let Some(obs) = default_observations.type_observations(carrier)
                        && !obs.is_empty()
                    {
                        self.name_default_observations(
                            subject,
                            exact,
                            obs,
                            &mut prev_segments,
                            &mut prev_leaves,
                        )?;
                    }
                    for id in domain_ids {
                        if let Some(obs) = default_observations.domain_observations(id)
                            && !obs.is_empty()
                        {
                            self.name_default_observations(
                                subject,
                                exact,
                                obs,
                                &mut prev_segments,
                                &mut prev_leaves,
                            )?;
                        }
                    }
                } else {
                    let mut indices = Vec::with_capacity(required.len());
                    for item in required {
                        let clause = requirements
                            .clause(&item)
                            .map_err(|error| self.internal(error.detail))?;
                        indices.push(by_clause.intern(item.carrier, clause, &mut clauses));
                    }
                    for index in indices {
                        self.name_observations(clauses.get(index), &[(subject, exact)], None, &[])?;
                    }
                }
            }
            // A place interned before its scalar leaf was demanded may later gain
            // an `initial_content` from an ancestor clause; forward newly demanded
            // scalar leaves across aliases too using the precomputed mapped targets.
            if !aliases.is_empty() {
                if propagated_demands.len() < self.demanded_contents.len() {
                    propagated_demands.resize(self.demanded_contents.len(), None);
                }
                // Check newly appended demand slots plus any earlier slots that
                // gained a demand since the last round.
                let scan_end = self.demanded_contents.len();
                for slot in 0..scan_end {
                    if let Some(scalar_type) = self.demanded_contents[slot]
                        && propagated_demands[slot] != Some(scalar_type)
                    {
                        pending_demand_slots.push(slot);
                    }
                }
                while let Some(slot) = pending_demand_slots.pop() {
                    let Some(scalar_type) = self.demanded_contents.get(slot).copied().flatten()
                    else {
                        continue;
                    };
                    if propagated_demands.len() <= slot {
                        propagated_demands.resize(slot + 1, None);
                    }
                    if propagated_demands[slot] == Some(scalar_type) {
                        continue;
                    }
                    propagated_demands[slot] = Some(scalar_type);
                    let alias_offset = place_alias_offsets.get(slot).copied().unwrap_or(u32::MAX);
                    if alias_offset != u32::MAX
                        && let Some(root) = place_roots.get(slot).copied().flatten()
                    {
                        let edge_count = aliases.edge_range(root).len();
                        let start = alias_offset as usize;
                        for target in &place_alias_targets[start..start + edge_count] {
                            let Some(mapped) = *target else {
                                continue;
                            };
                            let mapped_slot = (mapped.get() - 1) as usize;
                            if self.demanded_contents.get(mapped_slot).copied().flatten()
                                != Some(scalar_type)
                            {
                                self.initial_content(mapped, scalar_type)?;
                                if propagated_demands.len() <= mapped_slot {
                                    propagated_demands.resize(mapped_slot + 1, None);
                                }
                                if propagated_demands[mapped_slot] != Some(scalar_type) {
                                    pending_demand_slots.push(mapped_slot);
                                }
                                progressed = true;
                            }
                        }
                    } else if let Some(root) = place_roots.get(slot).copied().flatten() {
                        let root_edges = aliases.edges_for(root);
                        if !root_edges.is_empty() {
                            let exact = ExactPlaceId::new(slot as u64 + 1).ok_or_else(|| {
                                self.internal("a storage observation identity overflow")
                            })?;
                            let _ = self.lineage_into(exact, &mut segments_buf)?;
                            for edge in root_edges {
                                let tail = if edge.strip_referent {
                                    let Some((Segment::Referent, rest)) =
                                        segments_buf.split_first()
                                    else {
                                        continue;
                                    };
                                    rest
                                } else {
                                    &segments_buf[..]
                                };
                                if self.roots.get(edge.target_root).is_none() {
                                    continue;
                                }
                                let mut mapped = self.exact_root(edge.target_root)?;
                                for &segment in edge.target_prefix.iter().chain(tail) {
                                    mapped = self.project(mapped, segment)?;
                                }
                                let mapped_slot = (mapped.get() - 1) as usize;
                                if self.demanded_contents.get(mapped_slot).copied().flatten()
                                    != Some(scalar_type)
                                {
                                    self.initial_content(mapped, scalar_type)?;
                                    if propagated_demands.len() <= mapped_slot {
                                        propagated_demands.resize(mapped_slot + 1, None);
                                    }
                                    if propagated_demands[mapped_slot] != Some(scalar_type) {
                                        pending_demand_slots.push(mapped_slot);
                                    }
                                    progressed = true;
                                }
                            }
                        }
                    }
                }
            }
            if saw_fixed_index_segment {
                let before_places = self.tables.places.len();
                self.name_elements_beneath_formals()?;
                if self.tables.places.len() > before_places {
                    progressed = true;
                }
            }
            if !progressed && next_place > self.tables.places.len() {
                break;
            }
        }
        Ok(())
    }

    /// A record formal names every scalar field at entry (`name_contents`),
    /// but array elements only where something reads them. Inference states
    /// a helper's condition after lowering, and a cycle copies that helper's
    /// head into each member: `sc_verdict` reads `main.wires[4]`, and the
    /// copied head of `sc_stop` must name what its own formal holds there.
    /// Demand each element path read beneath one structural formal beneath
    /// every other formal of the same type.
    fn name_elements_beneath_formals(&mut self) -> Checked<()> {
        if !self.demanded_contents.iter().any(Option::is_some) {
            return Ok(());
        }
        let mut formals: Vec<(StructuralTypeId, PlaceId)> = self
            .roots
            .iter()
            .filter(|(_, (kind, _))| {
                matches!(
                    kind,
                    StructuralPlaceKind::Parameter { .. }
                        | StructuralPlaceKind::BlockParameter { .. }
                )
            })
            .map(|(root, (_, record))| (*record, root))
            .collect();
        if formals.len() <= 1 {
            return Ok(());
        }
        if !formals.is_sorted() {
            formals.sort_unstable();
        }
        let mut elements = ElementDemands::default();
        for slot in 0..self.demanded_contents.len() {
            let Some(scalar_type) = self.demanded_contents[slot] else {
                continue;
            };
            let leaf = ExactPlaceId::new(slot as u64 + 1)
                .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
            let (root, segments) = self.lineage(leaf)?;
            if !segments
                .iter()
                .any(|segment| matches!(segment, Segment::FixedIndex(_)))
                || !segments.iter().all(|segment| {
                    matches!(
                        segment,
                        Segment::Field(_) | Segment::FixedIndex(_) | Segment::Referent
                    )
                })
            {
                continue;
            }
            let Some((_, record)) = self.roots.get(root) else {
                continue;
            };
            // The first demand already names its own root; propagating it
            // below names every other formal of this type. Later roots with
            // the same path and scalar type only repeat that work. Retain
            // first-encounter order so exact-place identities stay unchanged,
            // and keep differing scalar types for initial_content to refuse.
            elements.retain(*record, root, segments, scalar_type);
        }
        for (record, root, segments, scalar_type) in elements.into_ordered() {
            let first = formals.partition_point(|(held, _)| *held < record);
            for &(held, other) in &formals[first..] {
                if held != record {
                    break;
                }
                if other == root {
                    continue;
                }
                let mut leaf = self.exact_root(other)?;
                for segment in &segments {
                    leaf = self.project(leaf, *segment)?;
                }
                self.initial_content(leaf, scalar_type)?;
            }
        }
        Ok(())
    }

    pub(in crate::lower) fn name_storage_contents(
        &mut self,
        machine: &TerminalMachine,
    ) -> Checked<()> {
        let has_contents = self.demanded_contents.iter().any(Option::is_some);
        let has_cases = self.demanded_cases.iter().any(Option::is_some);
        if !has_contents && !has_cases {
            return Ok(());
        }
        let overwrites: Vec<_> = if self.writes.is_empty() {
            Vec::new()
        } else {
            let mut call_operations: Vec<_> = machine
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .filter(|operation| {
                    operation.kind.declared_invocation().is_some()
                        || operation.kind.callable_invocation().is_some()
                })
                .map(|operation| operation.id)
                .collect();
            if call_operations.is_empty() {
                Vec::new()
            } else {
                if call_operations.len() > 1 && !call_operations.is_sorted() {
                    call_operations.sort_unstable();
                }
                let mut overwrites: Vec<_> = self
                    .writes
                    .iter()
                    .filter_map(|write| {
                        let (Content::Overwritten, ProgramPoint::AfterOperation(call)) =
                            (write.content, write.at)
                        else {
                            return None;
                        };
                        call_operations
                            .binary_search(&call)
                            .is_ok()
                            .then_some((write.place, call))
                    })
                    .collect();
                if overwrites.len() > 1 && !overwrites.is_sorted() {
                    overwrites.sort_unstable();
                }
                overwrites
            }
        };
        // Precompute top-down `(place_root, entry_state, overwrite_range, has_overwrite_above)`
        // in O(places + overwrites) so each demanded leaf resolves its entry status and
        // call overwrites in O(1) without per-leaf parent walks or binary searches.
        let place_count = self.tables.places.len();
        let mut overwrite_ranges: Vec<(u32, u32)> = if overwrites.is_empty() {
            Vec::new()
        } else {
            let mut ranges = vec![(0u32, 0u32); place_count];
            let mut cursor = 0usize;
            while cursor < overwrites.len() {
                let place_id = overwrites[cursor].0;
                let start = cursor;
                while cursor < overwrites.len() && overwrites[cursor].0 == place_id {
                    cursor += 1;
                }
                let slot = (place_id.get() - 1) as usize;
                if slot < place_count {
                    ranges[slot] = (start as u32, cursor as u32);
                }
            }
            ranges
        };
        let mut place_roots_fast: Vec<Option<PlaceId>> = Vec::with_capacity(place_count);
        let mut root_kind_fast: Vec<Option<StructuralPlaceKind>> = Vec::with_capacity(place_count);
        // 0 = invalid for entry snapshot, 1 = valid (no dynamic segment crossed), 2 = valid (dynamic crossed).
        let mut entry_state_fast: Vec<u8> = Vec::with_capacity(place_count);
        let mut has_overwrite_above: Vec<bool> = if overwrites.is_empty() {
            Vec::new()
        } else {
            Vec::with_capacity(place_count)
        };
        let mut topological = true;
        for slot in 0..place_count {
            let exact = ExactPlaceId::new(slot as u64 + 1)
                .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
            let row = self
                .tables
                .places
                .get(exact)
                .ok_or_else(|| self.internal("a demanded storage leaf has no place row"))?;
            match row.origin {
                PlaceOrigin::Root(root) => {
                    let kind = self.roots.get(root).map(|(kind, _)| *kind);
                    let root_valid = match kind {
                        Some(StructuralPlaceKind::Parameter { .. }) => true,
                        Some(StructuralPlaceKind::BlockParameter { block, position }) => {
                            let formal = machine
                                .blocks
                                .get(block.get() as usize - 1)
                                .filter(|body| body.id == block)
                                .and_then(|body| body.structural_parameters.get(position as usize))
                                .filter(|formal| formal.place == root)
                                .ok_or_else(|| {
                                    self.internal("a block content has no structural formal")
                                })?;
                            terminal_psi::structural_access_covers(
                                formal.access,
                                StructuralAccess::SharedBorrow,
                            )
                        }
                        Some(
                            StructuralPlaceKind::Result
                            | StructuralPlaceKind::OperationResult { .. }
                            | StructuralPlaceKind::ByteSequenceLiteral { .. }
                            | StructuralPlaceKind::ProviderAttachment { .. }
                            | StructuralPlaceKind::TrivialAffineLocal { .. },
                        )
                        | None => false,
                    };
                    place_roots_fast.push(Some(root));
                    root_kind_fast.push(kind);
                    entry_state_fast.push(u8::from(root_valid));
                    if let Some(&(start, end)) = overwrite_ranges.get(slot) {
                        has_overwrite_above.push(start < end);
                    }
                }
                PlaceOrigin::Projection { parent, segment } => {
                    let parent_slot = (parent.get() - 1) as usize;
                    if parent_slot >= slot {
                        topological = false;
                        break;
                    }
                    let root = place_roots_fast[parent_slot];
                    let kind = root_kind_fast[parent_slot];
                    let parent_state = entry_state_fast[parent_slot];
                    let next_state = if parent_state == 0 {
                        0
                    } else if let Some(kind) = kind {
                        if (parent_state == 2 && segment == Segment::Referent)
                            || !terminal_check_tables::bindings::entry_snapshot_segment(
                                segment,
                                kind,
                                &self.tables.values,
                            )
                        {
                            0
                        } else if matches!(segment, Segment::RuntimeIndex { .. } | Segment::Extent)
                        {
                            2
                        } else {
                            parent_state
                        }
                    } else {
                        0
                    };
                    place_roots_fast.push(root);
                    root_kind_fast.push(kind);
                    entry_state_fast.push(next_state);
                    if let Some(&(start, end)) = overwrite_ranges.get(slot) {
                        has_overwrite_above.push(start < end || has_overwrite_above[parent_slot]);
                    }
                }
            }
        }
        let mut calls_scratch: Vec<OperationId> = Vec::new();
        let collect_calls_fast = |places: &CheckingRows<ExactPlaceId, PlaceRow>,
                                  overwrite_ranges: &[(u32, u32)],
                                  has_overwrite_above: &[bool],
                                  overwrites: &[(ExactPlaceId, OperationId)],
                                  leaf: ExactPlaceId,
                                  out: &mut Vec<OperationId>| {
            out.clear();
            if overwrites.is_empty() {
                return;
            }
            let mut at = leaf;
            loop {
                let slot = (at.get() - 1) as usize;
                if !has_overwrite_above[slot] {
                    break;
                }
                let (start, end) = overwrite_ranges[slot];
                if start < end {
                    for &(_, call) in &overwrites[start as usize..end as usize] {
                        out.push(call);
                    }
                }
                match places.get(at).map(|row| row.origin) {
                    Some(PlaceOrigin::Projection { parent, .. }) => at = parent,
                    Some(PlaceOrigin::Root(_)) | None => break,
                }
            }
            retain_unique_snapshot_calls(out);
        };
        let _ = &mut overwrite_ranges;
        if has_contents {
            for slot in 0..self.demanded_contents.len() {
                let Some(scalar_type) = self.demanded_contents[slot] else {
                    continue;
                };
                let leaf = ExactPlaceId::new(slot as u64 + 1)
                    .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
                let named_entry = if topological && slot < place_count {
                    collect_calls_fast(
                        &self.tables.places,
                        &overwrite_ranges,
                        &has_overwrite_above,
                        &overwrites,
                        leaf,
                        &mut calls_scratch,
                    );
                    entry_state_fast[slot] != 0
                } else {
                    let (entry, calls) = snapshot_boundaries_in(
                        machine,
                        &self.tables.places,
                        &self.tables.values,
                        |root| self.roots.get(root).map(|(kind, _)| *kind),
                        leaf,
                        &overwrites,
                        |detail| self.internal(detail),
                    )?;
                    calls_scratch = calls;
                    entry
                };
                if named_entry {
                    self.value(
                        scalar_type,
                        ValueOrigin::StorageContent {
                            place: leaf,
                            after: None,
                        },
                    );
                }
                for &call in &calls_scratch {
                    self.value(
                        scalar_type,
                        ValueOrigin::StorageContent {
                            place: leaf,
                            after: Some(call),
                        },
                    );
                }
            }
        }
        // A sum's case is named at the same boundaries as a leaf's contents,
        // one Boolean per declared case, in place, boundary and case order.
        if has_cases {
            for slot in 0..self.demanded_cases.len() {
                let Some(sum_type) = self.demanded_cases[slot] else {
                    continue;
                };
                let sum = ExactPlaceId::new(slot as u64 + 1)
                    .ok_or_else(|| self.internal("a storage observation identity overflow"))?;
                let named_entry = if topological && slot < place_count {
                    collect_calls_fast(
                        &self.tables.places,
                        &overwrite_ranges,
                        &has_overwrite_above,
                        &overwrites,
                        sum,
                        &mut calls_scratch,
                    );
                    entry_state_fast[slot] != 0
                } else {
                    let (entry, calls) = snapshot_boundaries_in(
                        machine,
                        &self.tables.places,
                        &self.tables.values,
                        |root| self.roots.get(root).map(|(kind, _)| *kind),
                        sum,
                        &overwrites,
                        |detail| self.internal(detail),
                    )?;
                    calls_scratch = calls;
                    entry
                };
                let mut cases: Vec<_> = self
                    .record_type(sum_type)?
                    .cases()
                    .iter()
                    .map(|case| case.id)
                    .collect();
                if cases.len() > 1 && !cases.is_sorted() {
                    cases.sort_unstable();
                }
                // A block formal is bound anew on each arrival, and the checker
                // names no case of it yet: only an invocation formal's entry.
                let invocation_formal = if topological && slot < place_count {
                    matches!(
                        root_kind_fast[slot],
                        Some(StructuralPlaceKind::Parameter { .. })
                    )
                } else {
                    let root = self.root_of(sum)?;
                    matches!(
                        self.roots.get(root),
                        Some((StructuralPlaceKind::Parameter { .. }, _))
                    )
                };
                if named_entry && invocation_formal {
                    for &case in &cases {
                        self.value(
                            ScalarType::Boolean,
                            ValueOrigin::StorageCase {
                                place: sum,
                                case,
                                after: None,
                            },
                        );
                    }
                }
                for &call in &calls_scratch {
                    for &case in &cases {
                        self.value(
                            ScalarType::Boolean,
                            ValueOrigin::StorageCase {
                                place: sum,
                                case,
                                after: Some(call),
                            },
                        );
                    }
                }
            }
        }
        Ok(())
    }
}

struct AliasEdge {
    strip_referent: bool, // True for EstablishReference edges where target_prefix already names the referent.
    target_root: PlaceId,
    target_prefix: Vec<Segment>,
}

fn find_type(
    types: &[StructuralTypeDeclaration],
    id: StructuralTypeId,
) -> Option<&StructuralTypeDeclaration> {
    if let Some(index) = usize::try_from(id.get() - 1).ok()
        && let Some(ty) = types.get(index)
        && ty.id == id
    {
        return Some(ty);
    }
    types
        .binary_search_by_key(&id, |ty| ty.id)
        .ok()
        .map(|position| &types[position])
}

fn is_reference_type(types: &[StructuralTypeDeclaration], id: StructuralTypeId) -> bool {
    find_type(types, id).is_some_and(|ty| matches!(ty.shape, StructuralTypeShape::Reference { .. }))
}

/// Precomputes once per module whether each structural type (indexed by
/// `id.get() - 1` when dense) or any transitively nested field/case/element
/// declaration carries a non-empty `requires` clause.
pub(crate) fn compute_type_tree_has_requires(types: &[StructuralTypeDeclaration]) -> Vec<bool> {
    let dense = types
        .iter()
        .enumerate()
        .all(|(index, declaration)| declaration.id.get() == index as u64 + 1);
    if !dense {
        return Vec::new();
    }
    let count = types.len();
    let mut visit_state = vec![0u8; count];
    let mut has_requires = vec![false; count];
    enum Step {
        Visit(usize),
        Finish(usize, Vec<usize>),
    }
    for root in 0..count {
        if visit_state[root] == 2 {
            continue;
        }
        let mut pending = vec![Step::Visit(root)];
        while let Some(step) = pending.pop() {
            match step {
                Step::Visit(slot) => {
                    match visit_state[slot] {
                        2 => continue,
                        1 => {
                            has_requires[slot] = true;
                            visit_state[slot] = 2;
                            continue;
                        }
                        _ => {}
                    }
                    let declaration = &types[slot];
                    if !declaration.requires.is_empty() {
                        has_requires[slot] = true;
                        visit_state[slot] = 2;
                        continue;
                    }
                    let mut children = Vec::new();
                    match &declaration.shape {
                        StructuralTypeShape::Record { fields, .. } => {
                            for field in fields {
                                if !field.relevance.is_erased()
                                    && let StructuralFieldType::Structural(nested) =
                                        field.field_type
                                {
                                    let child_slot = (nested.get() - 1) as usize;
                                    if child_slot < count {
                                        children.push(child_slot);
                                    }
                                }
                            }
                        }
                        StructuralTypeShape::Sum { cases }
                        | StructuralTypeShape::Mixed { cases, .. }
                        | StructuralTypeShape::TargetSum { cases, .. } => {
                            if let StructuralTypeShape::Mixed { fields, .. }
                            | StructuralTypeShape::TargetSum { fields, .. } = &declaration.shape
                            {
                                for field in fields {
                                    if !field.relevance.is_erased()
                                        && let StructuralFieldType::Structural(nested) =
                                            field.field_type
                                    {
                                        let child_slot = (nested.get() - 1) as usize;
                                        if child_slot < count {
                                            children.push(child_slot);
                                        }
                                    }
                                }
                            }
                            for case in cases {
                                for field in &case.fields {
                                    if !field.relevance.is_erased()
                                        && let StructuralFieldType::Structural(nested) =
                                            field.field_type
                                    {
                                        let child_slot = (nested.get() - 1) as usize;
                                        if child_slot < count {
                                            children.push(child_slot);
                                        }
                                    }
                                }
                            }
                        }
                        StructuralTypeShape::FixedArray { element, .. }
                        | StructuralTypeShape::ElementView { element, .. } => {
                            let child_slot = (element.get() - 1) as usize;
                            if child_slot < count {
                                children.push(child_slot);
                            }
                        }
                        _ => {}
                    }
                    if children.is_empty() {
                        visit_state[slot] = 2;
                    } else {
                        visit_state[slot] = 1;
                        pending.push(Step::Finish(slot, children.clone()));
                        pending.extend(children.into_iter().rev().map(Step::Visit));
                    }
                }
                Step::Finish(slot, children) => {
                    if visit_state[slot] == 2 {
                        continue;
                    }
                    has_requires[slot] = children.into_iter().any(|child| has_requires[child]);
                    visit_state[slot] = 2;
                }
            }
        }
    }
    has_requires
}

fn collect_roots_with_possible_defaults(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    type_tree_has_requires: &[bool],
) -> Vec<bool> {
    let place_count = machine
        .structural_places
        .iter()
        .map(|place| place.id.get() as usize)
        .max()
        .unwrap_or(0);
    if type_tree_has_requires.len() != types.len() {
        return vec![true; place_count];
    }
    let mut may_default = vec![false; place_count];
    let mut mark_place = |place: PlaceId, structural_type: StructuralTypeId, has_quals: bool| {
        let slot = (place.get() - 1) as usize;
        if slot >= may_default.len() {
            may_default.resize(slot + 1, false);
        }
        if has_quals {
            may_default[slot] = true;
            return;
        }
        let type_slot = (structural_type.get() - 1) as usize;
        if type_tree_has_requires.get(type_slot) != Some(&false) {
            may_default[slot] = true;
        }
    };
    for parameter in &machine.structural_parameters {
        mark_place(
            parameter.place,
            parameter.structural_type,
            !parameter.qualifications.is_empty() || !parameter.projected_qualifications.is_empty(),
        );
    }
    for block in &machine.blocks {
        for parameter in &block.structural_parameters {
            mark_place(
                parameter.place,
                parameter.structural_type,
                !parameter.qualifications.is_empty()
                    || !parameter.projected_qualifications.is_empty(),
            );
        }
        for operation in &block.operations {
            if let Some(result) = operation.result.structural() {
                mark_place(
                    result.place,
                    result.structural_type,
                    !result.qualifications.is_empty()
                        || !result.projected_qualifications.is_empty(),
                );
            }
        }
    }
    if let Some(result) = machine.result.structural() {
        mark_place(
            result.place,
            result.structural_type,
            !result.qualifications.is_empty() || !result.projected_qualifications.is_empty(),
        );
    }
    may_default
}

fn segment_path_to_structural_carrier_into(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    segments: &[Segment],
    path: &mut Vec<StructuralPathSegment>,
) -> Option<StructuralTypeId> {
    path.clear();
    let mut current = root_type;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for &segment in segments {
        match segment {
            Segment::Field(field_id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &find_type(types, current)?.shape {
                        StructuralTypeShape::Record { fields, .. } => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = fields.iter().find(|candidate| {
                    candidate.id == field_id && !candidate.relevance.is_erased()
                })?;
                path.push(StructuralPathSegment::Field(field.identity));
                match field.field_type {
                    StructuralFieldType::Structural(nested) => current = nested,
                    _ => return None,
                }
            }
            Segment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Sum { cases } = &find_type(types, current)?.shape else {
                    return None;
                };
                let case = cases.iter().find(|candidate| candidate.id == case_id)?;
                path.push(StructuralPathSegment::Case(case_id));
                case_fields = Some(&case.fields);
            }
            Segment::FixedIndex(index) => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::FixedIndex(index));
                current = element;
            }
            Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::AllElements);
                current = element;
            }
            Segment::Referent
            | Segment::Extent
            | Segment::RepresentationView { .. }
            | Segment::FixedRange { .. }
            | Segment::UnknownContents => return None,
        }
    }
    if case_fields.is_some() {
        return None;
    }
    Some(current)
}

fn segment_path_to_structural_carrier(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    segments: &[Segment],
) -> Option<(Vec<StructuralPathSegment>, StructuralTypeId)> {
    let mut path = Vec::with_capacity(segments.len());
    let mut current = root_type;
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for &segment in segments {
        match segment {
            Segment::Field(field_id) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &find_type(types, current)?.shape {
                        StructuralTypeShape::Record { fields, .. } => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = fields.iter().find(|candidate| {
                    candidate.id == field_id && !candidate.relevance.is_erased()
                })?;
                path.push(StructuralPathSegment::Field(field.identity));
                match field.field_type {
                    StructuralFieldType::Structural(nested) => current = nested,
                    _ => return None,
                }
            }
            Segment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Sum { cases } = &find_type(types, current)?.shape else {
                    return None;
                };
                let case = cases.iter().find(|candidate| candidate.id == case_id)?;
                path.push(StructuralPathSegment::Case(case_id));
                case_fields = Some(&case.fields);
            }
            Segment::FixedIndex(index) => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::FixedIndex(index));
                current = element;
            }
            Segment::RuntimeIndex { .. } | Segment::AnyElement => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                path.push(StructuralPathSegment::AllElements);
                current = element;
            }
            Segment::Referent
            | Segment::Extent
            | Segment::RepresentationView { .. }
            | Segment::FixedRange { .. }
            | Segment::UnknownContents => return None,
        }
    }
    if case_fields.is_some() {
        return None;
    }
    Some((path, current))
}

pub(crate) fn structural_path_to_segments(
    types: &[StructuralTypeDeclaration],
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<Vec<Segment>> {
    let mut segments = Vec::with_capacity(path.len());
    let mut current = Some(root_type);
    let mut case_fields: Option<&[terminal_psi::StructuralFieldDeclaration]> = None;
    for step in path {
        match step {
            StructuralPathSegment::Field(identity) => {
                let fields = match case_fields.take() {
                    Some(fields) => fields,
                    None => match &find_type(types, current?)?.shape {
                        StructuralTypeShape::Record { fields, .. } => fields.as_slice(),
                        _ => return None,
                    },
                };
                let field = fields.iter().find(|candidate| {
                    candidate.identity == *identity && !candidate.relevance.is_erased()
                })?;
                segments.push(Segment::Field(field.id));
                current = match field.field_type {
                    StructuralFieldType::Structural(nested) => Some(nested),
                    _ => None,
                };
            }
            StructuralPathSegment::Case(case_id) => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Sum { cases } = &find_type(types, current?)?.shape else {
                    return None;
                };
                let case = cases.iter().find(|candidate| candidate.id == *case_id)?;
                segments.push(Segment::Case(*case_id));
                case_fields = Some(&case.fields);
            }
            StructuralPathSegment::FixedIndex(index) => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current?)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                segments.push(Segment::FixedIndex(*index));
                current = Some(element);
            }
            StructuralPathSegment::RuntimeIndex { index, .. } => {
                if case_fields.is_some() {
                    return None;
                }
                let element = match find_type(types, current?)?.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    _ => return None,
                };
                segments.push(Segment::RuntimeIndex { selector: *index });
                current = Some(element);
            }
            StructuralPathSegment::Referent => {
                if case_fields.is_some() {
                    return None;
                }
                let StructuralTypeShape::Reference { referent, .. } =
                    find_type(types, current?)?.shape
                else {
                    return None;
                };
                segments.push(Segment::Referent);
                current = Some(referent);
            }
            StructuralPathSegment::AllElements
            | StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => return None,
        }
    }
    Some(segments)
}

#[derive(Default)]
struct AliasEdgeTable {
    edge_offsets: Vec<usize>, // CSR prefix sums indexed by `(root.get() - 1)`.
    edges: Vec<AliasEdge>,
}

impl AliasEdgeTable {
    fn is_empty(&self) -> bool {
        self.edges.is_empty()
    }

    fn edge_range(&self, root: PlaceId) -> std::ops::Range<usize> {
        let slot = (root.get() - 1) as usize;
        if slot + 1 >= self.edge_offsets.len() {
            return 0..0;
        }
        self.edge_offsets[slot]..self.edge_offsets[slot + 1]
    }

    fn edges_for(&self, root: PlaceId) -> &[AliasEdge] {
        let range = self.edge_range(root);
        &self.edges[range]
    }
}

fn collect_alias_edges(
    machine: &TerminalMachine,
    types: &[StructuralTypeDeclaration],
    root_type_of: impl Fn(PlaceId) -> Option<StructuralTypeId>,
) -> AliasEdgeTable {
    let mut raw_edges: Vec<(usize, AliasEdge)> = Vec::new();
    let mut max_slot = 0usize;
    let mut push_edge = |place: PlaceId, edge: AliasEdge| {
        let slot = (place.get() - 1) as usize;
        if slot > max_slot {
            max_slot = slot;
        }
        raw_edges.push((slot, edge));
    };
    for operation in machine.operations() {
        let Some(result) = operation.result.structural() else {
            continue;
        };
        match &operation.kind {
            OperationKind::EstablishReference {
                source,
                storage: None,
            }
            | OperationKind::EstablishAccessReference { source, .. } => {
                if let Some(root_ty) = root_type_of(source.place)
                    && let Some(target_prefix) =
                        structural_path_to_segments(types, root_ty, &source.path)
                {
                    push_edge(
                        result.place,
                        AliasEdge {
                            strip_referent: true,
                            target_root: source.place,
                            target_prefix,
                        },
                    );
                }
            }
            OperationKind::UpgradeMutability { source }
                if is_reference_type(types, result.structural_type) =>
            {
                if let Some(root_ty) = root_type_of(source.place)
                    && let Some(target_prefix) =
                        structural_path_to_segments(types, root_ty, &source.path)
                {
                    push_edge(
                        result.place,
                        AliasEdge {
                            strip_referent: false,
                            target_root: source.place,
                            target_prefix,
                        },
                    );
                }
            }
            OperationKind::MoveStructuralValue { source }
                if is_reference_type(types, result.structural_type) =>
            {
                if let Some(root_ty) = root_type_of(source.place)
                    && let Some(target_prefix) =
                        structural_path_to_segments(types, root_ty, &source.path)
                {
                    push_edge(
                        result.place,
                        AliasEdge {
                            strip_referent: false,
                            target_root: source.place,
                            target_prefix,
                        },
                    );
                }
            }
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } if is_reference_type(types, result.structural_type) => {
                if let Some(root_ty) = root_type_of(*source)
                    && let Some(mut target_prefix) =
                        structural_path_to_segments(types, root_ty, path)
                {
                    if let Some(field) = *field {
                        target_prefix.push(Segment::Field(field));
                    }
                    push_edge(
                        result.place,
                        AliasEdge {
                            strip_referent: false,
                            target_root: *source,
                            target_prefix,
                        },
                    );
                }
            }
            _ => {}
        }
    }
    for block in &machine.blocks {
        for ((_, destination), arguments) in block
            .terminator
            .successor_edges()
            .into_iter()
            .zip(block.terminator.successor_block_arguments())
        {
            let Some(target) = machine
                .blocks
                .get((destination.get() - 1) as usize)
                .filter(|candidate| candidate.id == destination)
            else {
                continue;
            };
            for (argument, formal) in arguments.iter().zip(&target.structural_parameters) {
                if formal.access == StructuralAccess::Owned
                    && !is_reference_type(types, formal.structural_type)
                {
                    continue;
                }
                let Some(root_ty) = root_type_of(argument.place) else {
                    continue;
                };
                let Some(target_prefix) =
                    structural_path_to_segments(types, root_ty, &argument.path)
                else {
                    continue;
                };
                if argument.place == formal.place && target_prefix.is_empty() {
                    continue;
                }
                push_edge(
                    formal.place,
                    AliasEdge {
                        strip_referent: false,
                        target_root: argument.place,
                        target_prefix,
                    },
                );
            }
        }
    }
    if raw_edges.is_empty() {
        return AliasEdgeTable::default();
    }
    if raw_edges.len() > 1 && !raw_edges.is_sorted_by_key(|(slot, _)| *slot) {
        raw_edges.sort_by_key(|(slot, _)| *slot);
    }
    let slot_count = max_slot + 1;
    let mut edge_offsets = vec![0usize; slot_count + 1];
    for &(slot, _) in &raw_edges {
        edge_offsets[slot + 1] += 1;
    }
    let mut running_total = 0usize;
    for offset in edge_offsets.iter_mut().skip(1) {
        running_total += *offset;
        *offset = running_total;
    }
    let edges = raw_edges.into_iter().map(|(_, edge)| edge).collect();
    AliasEdgeTable {
        edge_offsets,
        edges,
    }
}

/// Where the storage at `place` has a snapshot a logical name can stand
/// for: at entry, when its root is a readable formal, and at the normal
/// return of each call that alone overwrites it or a place above it, in
/// call order.
fn snapshot_boundaries_in(
    machine: &TerminalMachine,
    places: &CheckingRows<ExactPlaceId, PlaceRow>,
    values: &MachineValues,
    root_kind_of: impl Fn(PlaceId) -> Option<StructuralPlaceKind>,
    place: ExactPlaceId,
    overwrites: &[(ExactPlaceId, OperationId)],
    internal: impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<(bool, Vec<OperationId>)> {
    let mut at = place;
    let mut calls = Vec::<OperationId>::new();
    let mut segments = Vec::new();
    let root = loop {
        let row = places
            .get(at)
            .ok_or_else(|| internal("a demanded storage leaf has no place row"))?;
        let start = overwrites.partition_point(|(place, _)| *place < at);
        calls.extend(
            overwrites[start..]
                .iter()
                .take_while(|(place, _)| *place == at)
                .map(|(_, call)| *call),
        );
        match row.origin {
            PlaceOrigin::Root(root) => break root,
            PlaceOrigin::Projection { parent, segment } => {
                segments.push(segment);
                at = parent;
            }
        }
    };
    // Inference discovers a helper's condition after lowering. Every
    // demanded, readable field therefore needs its entry name, even
    // when no authored header clause named it. A selector must already
    // be available when the formal receives its incoming storage, and a
    // referent crossing beneath a dynamic selector has no statically fixed
    // entry descriptor coordinate.
    let mut crossed_dynamic = false;
    let mut referent_after_dynamic = false;
    for &step in segments.iter().rev() {
        if matches!(step, Segment::RuntimeIndex { .. } | Segment::Extent) {
            crossed_dynamic = true;
        } else if crossed_dynamic && step == Segment::Referent {
            referent_after_dynamic = true;
            break;
        }
    }
    let owner = root_kind_of(root);
    let named_entry = match owner.filter(|kind| {
        !referent_after_dynamic
            && segments.iter().all(|&step| {
                terminal_check_tables::bindings::entry_snapshot_segment(step, *kind, values)
            })
    }) {
        Some(StructuralPlaceKind::Parameter { .. }) => true,
        Some(StructuralPlaceKind::BlockParameter { block, position }) => {
            let formal = machine
                .blocks
                .get(block.get() as usize - 1)
                .filter(|body| body.id == block)
                .and_then(|body| body.structural_parameters.get(position as usize))
                .filter(|formal| formal.place == root)
                .ok_or_else(|| internal("a block content has no structural formal"))?;
            terminal_psi::structural_access_covers(formal.access, StructuralAccess::SharedBorrow)
        }
        _ => false,
    };
    retain_unique_snapshot_calls(&mut calls);
    Ok((named_entry, calls))
}

// A call that overwrites the same place through several exclusive
// arguments has no unique owner. Leave it unnamed for the loan checker.
fn retain_unique_snapshot_calls(calls: &mut Vec<OperationId>) {
    if calls.len() <= 1 {
        return;
    }
    if !calls.is_sorted() {
        calls.sort_unstable();
    }
    let mut read = 0;
    let mut write = 0;
    while read < calls.len() {
        let call = calls[read];
        let mut end = read + 1;
        while end < calls.len() && calls[end] == call {
            end += 1;
        }
        if end == read + 1 {
            calls[write] = call;
            write += 1;
        }
        read = end;
    }
    calls.truncate(write);
}

pub(crate) fn interned_place(
    places: &CheckingRows<ExactPlaceId, PlaceRow>,
    mut place: ExactPlaceId,
    segments: &[Segment],
) -> Option<ExactPlaceId> {
    for &segment in segments {
        place = places.get(place)?.child(places, segment)?;
    }
    Some(place)
}

fn lineage_in(
    places: &CheckingRows<ExactPlaceId, PlaceRow>,
    mut place: ExactPlaceId,
    internal: impl Fn(&'static str) -> terminal_check_tables::Refusal,
) -> Checked<(PlaceId, Vec<Segment>)> {
    let mut segments = Vec::new();
    let root = loop {
        let row = places
            .get(place)
            .ok_or_else(|| internal("a storage place is missing from the place table"))?;
        match row.origin {
            PlaceOrigin::Root(root) => break root,
            PlaceOrigin::Projection { parent, segment } => {
                segments.push(segment);
                place = parent;
            }
        }
    };
    segments.reverse();
    Ok((root, segments))
}

/// Name additional storage snapshots discovered through interprocedural
/// `DescriptorAnalysis` (for example, reads or writes through a reference
/// returned by a callee) and rebuild the `StorageContent` / `StorageCase` tail
/// of `tables.values` in canonical order.
pub(crate) fn append_resolved_storage_contents(
    module: &TerminalModule,
    machine: &TerminalMachine,
    requirements: &terminal_semantics::structural_qualifications::DefaultRequirements<'_>,
    tables: &mut MachineTables,
    extra_demands: &[(PlaceId, Vec<Segment>, ScalarType)],
    extra_clauses: &[(PlaceId, Vec<Segment>, StructuralTypeId, Proposition)],
) -> Checked<()> {
    let id: MachineId = machine.id;
    let internal = |detail: &'static str| super::declaration::foreign_identity(id, detail);
    let types = &module.types.structural_types;
    let subject = terminal_check_tables::program::self_place()
        .ok_or_else(|| internal("default clause subject identity"))?;

    // Separate the non-storage prefix from the StorageContent / StorageCase tail.
    let mut demanded_contents: Vec<Option<ScalarType>> = vec![None; tables.places.len()];
    let mut saved_cases: Vec<ValueRow> = Vec::new();
    let mut tail_start = None;
    for (value, row) in tables.values.iter() {
        match row.origin {
            ValueOrigin::StorageContent { place, .. } => {
                if tail_start.is_none() {
                    tail_start = Some((value.get() - 1) as usize);
                }
                let slot = (place.get() - 1) as usize;
                if demanded_contents.len() <= slot {
                    demanded_contents.resize(slot + 1, None);
                }
                demanded_contents[slot] = Some(row.scalar_type);
            }
            ValueOrigin::StorageCase { .. } => {
                if tail_start.is_none() {
                    tail_start = Some((value.get() - 1) as usize);
                }
                saved_cases.push(*row);
            }
            _ => {
                if tail_start.is_some() {
                    return Err(internal(
                        "a non-storage value follows storage snapshots in machine tables",
                    ));
                }
            }
        }
    }

    let demand_leaf = |demanded: &mut Vec<Option<ScalarType>>,
                       leaf: ExactPlaceId,
                       scalar_type: ScalarType|
     -> Checked<()> {
        let slot = (leaf.get() - 1) as usize;
        if demanded.len() <= slot {
            demanded.resize(slot + 1, None);
        }
        if demanded[slot].is_some_and(|previous| previous != scalar_type) {
            return Err(internal("a demanded storage leaf has two scalar types"));
        }
        demanded[slot] = Some(scalar_type);
        Ok(())
    };

    let mut next_place = tables.places.len() + 1;
    let mut clauses = ClauseObservations::default();
    let mut by_clause = ClauseIndex::default();

    for (root, segments, scalar_type) in extra_demands {
        let Some(&exact_root) = tables.roots.get(*root) else {
            continue;
        };
        let mut leaf = exact_root;
        for &segment in segments {
            leaf = intern_projection(id, &mut tables.places, leaf, segment)?;
        }
        demand_leaf(&mut demanded_contents, leaf, *scalar_type)?;
    }

    for (root, segments, carrier, clause) in extra_clauses {
        let Some(&exact_root) = tables.roots.get(*root) else {
            continue;
        };
        let mut exact = exact_root;
        for &segment in segments {
            exact = intern_projection(id, &mut tables.places, exact, segment)?;
        }
        let index = by_clause.intern(*carrier, clause.clone(), &mut clauses);
        for observation in clauses.get(index) {
            if observation.root != subject {
                continue;
            }
            let mut leaf = exact;
            for &segment in &observation.path {
                leaf = intern_projection(id, &mut tables.places, leaf, projection(segment))?;
            }
            if observation.extent {
                leaf = intern_projection(id, &mut tables.places, leaf, Segment::Extent)?;
            }
            demand_leaf(&mut demanded_contents, leaf, observation.scalar_type)?;
        }
    }

    // Close default clauses over all newly interned places and their ancestors.
    let result_root = machine.result.structural().map(|result| result.place);
    let mut checked: Vec<bool> = Vec::new();
    while next_place <= tables.places.len() {
        let exact = ExactPlaceId::new(next_place as u64)
            .ok_or_else(|| internal("a storage observation identity overflow"))?;
        next_place += 1;
        let mut ancestor = exact;
        loop {
            let slot = (ancestor.get() - 1) as usize;
            if slot >= checked.len() {
                checked.resize(slot + 1, false);
            }
            if checked[slot] {
                break;
            }
            checked[slot] = true;
            let (root, segments) = lineage_in(&tables.places, ancestor, internal)?;
            if Some(root) != result_root
                && let Some(root_type) = machine.structural_place_type(root)
                && let Some((structural_path, carrier)) =
                    segment_path_to_structural_carrier(types, root_type, &segments)
            {
                let required = requirements
                    .snapshot_at(root, &structural_path, carrier)
                    .map_err(|error| internal(error.detail))?;
                for item in required {
                    let clause = requirements
                        .clause(&item)
                        .map_err(|error| internal(error.detail))?;
                    let index = by_clause.intern(item.carrier, clause, &mut clauses);
                    for observation in clauses.get(index) {
                        if observation.root != subject {
                            continue;
                        }
                        let mut leaf = ancestor;
                        for &segment in &observation.path {
                            leaf = intern_projection(
                                id,
                                &mut tables.places,
                                leaf,
                                projection(segment),
                            )?;
                        }
                        if observation.extent {
                            leaf =
                                intern_projection(id, &mut tables.places, leaf, Segment::Extent)?;
                        }
                        demand_leaf(&mut demanded_contents, leaf, observation.scalar_type)?;
                    }
                }
            }
            match tables.places.get(ancestor).map(|row| row.origin) {
                Some(PlaceOrigin::Projection { parent, .. }) => ancestor = parent,
                _ => break,
            }
        }
    }

    // Reconstruct call overwrites from the machine's call operations.
    let mut overwrites: Vec<(ExactPlaceId, OperationId)> = Vec::new();
    for operation in machine.operations() {
        if operation.kind.declared_invocation().is_none()
            && operation.kind.callable_invocation().is_none()
        {
            continue;
        }
        if let Some(result) = operation.result.structural()
            && let Some(&exact_root) = tables.roots.get(result.place)
        {
            overwrites.push((exact_root, operation.id));
        }
        for argument in operation.kind.structural_arguments() {
            if !matches!(
                argument.access,
                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
            ) {
                continue;
            }
            if let Some(&exact_root) = tables.roots.get(argument.place)
                && let Some(root_type) = machine.structural_place_type(argument.place)
                && let Some(segments) =
                    structural_path_to_segments(types, root_type, &argument.path)
                && let Some(exact) = interned_place(&tables.places, exact_root, &segments)
            {
                overwrites.push((exact, operation.id));
            }
        }
    }
    if overwrites.len() > 1 && !overwrites.is_sorted() {
        overwrites.sort_unstable();
    }

    // Rebuild the StorageContent + StorageCase tail in exact canonical order.
    let keep = tail_start.unwrap_or(tables.values.len());
    let mut rebuilt = MachineValues::default();
    for row in tables.values.values().take(keep) {
        rebuilt.push(*row);
    }
    for (slot, scalar_type) in demanded_contents.iter().enumerate() {
        let Some(scalar_type) = *scalar_type else {
            continue;
        };
        let leaf = ExactPlaceId::new(slot as u64 + 1)
            .ok_or_else(|| internal("a storage observation identity overflow"))?;
        let (named_entry, calls) = snapshot_boundaries_in(
            machine,
            &tables.places,
            &tables.values,
            |root| machine.structural_place(root).map(|place| place.kind),
            leaf,
            &overwrites,
            internal,
        )?;
        if named_entry {
            rebuilt.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::StorageContent {
                    place: leaf,
                    after: None,
                },
                rigid: None,
            });
        }
        for call in calls {
            rebuilt.push(ValueRow {
                scalar_type,
                origin: ValueOrigin::StorageContent {
                    place: leaf,
                    after: Some(call),
                },
                rigid: None,
            });
        }
    }
    for row in saved_cases {
        rebuilt.push(row);
    }
    tables.values = rebuilt;
    compact_projection_storage(&mut tables.places);
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType};

    fn integer(bits: u16) -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap())
    }

    #[test]
    fn snapshot_calls_discard_entire_duplicate_runs_in_place() {
        let call = |number| OperationId::new(number).unwrap();
        let mut calls = vec![
            call(9),
            call(3),
            call(5),
            call(3),
            call(7),
            call(9),
            call(3),
        ];
        let storage = calls.as_ptr();
        retain_unique_snapshot_calls(&mut calls);
        assert_eq!(calls, [call(5), call(7)]);
        assert_eq!(calls.as_ptr(), storage);
        retain_unique_snapshot_calls(&mut calls);
        assert_eq!(calls, [call(5), call(7)]);
    }

    #[test]
    fn a_meaning_equation_names_both_of_its_structural_sources() {
        use numerics::float_projection::FloatProjectionOperation;
        use semantic_vocabulary::{ClauseIdentity, FloatMeaningClauseValue, IeeeFloatFormat};

        let roots = [PlaceId::new(2).unwrap(), PlaceId::new(9).unwrap()];
        let format = IeeeFloatFormat::Binary32;
        let values = roots
            .into_iter()
            .map(|root| FloatMeaningClauseValue::Projection {
                source: ScalarTerm::ieee_float_field_path(root, Vec::new(), format),
                contract: FloatProjectionOperation::Meaning32.contract_identity(),
            })
            .collect();
        let clause = Proposition::DeclarationIdentity(ClauseIdentity::float_meaning(values, 0, 1));
        let found: Vec<_> = Observation::in_clause(&clause)
            .into_iter()
            .map(|field| (field.root, field.extent, field.scalar_type))
            .collect();
        assert_eq!(
            found,
            roots.map(|root| (root, false, ScalarType::IeeeFloat(format)))
        );
    }

    #[test]
    fn repeated_roots_keep_the_first_demand_and_path_order() {
        let record = StructuralTypeId::new(1).unwrap();
        let first_root = PlaceId::new(7).unwrap();
        let other_root = PlaceId::new(2).unwrap();
        let first_path = vec![Segment::FixedIndex(4)];
        let second_path = vec![Segment::FixedIndex(1)];
        let mut demands = ElementDemands::default();
        demands.retain(record, first_root, first_path.clone(), integer(32));
        demands.retain(record, other_root, second_path.clone(), integer(32));
        demands.retain(record, other_root, first_path.clone(), integer(32));
        demands.retain(record, first_root, second_path.clone(), integer(32));
        assert_eq!(
            demands.ordered,
            vec![
                (record, first_root, first_path, integer(32)),
                (record, other_root, second_path, integer(32)),
            ]
        );
    }

    #[test]
    fn repeated_element_requests_do_not_repeat_formal_propagation() {
        let record = StructuralTypeId::new(1).unwrap();
        let mut demands = ElementDemands::default();
        let mut requests = 0;
        for root in 1..=128 {
            for index in [3, 1, 5, 0] {
                requests += 1;
                demands.retain(
                    record,
                    PlaceId::new(root).unwrap(),
                    vec![Segment::Referent, Segment::FixedIndex(index)],
                    integer(32),
                );
            }
        }
        assert_eq!(requests, 512);
        assert_eq!(demands.ordered.len(), 4);
        assert!(
            demands
                .ordered
                .iter()
                .all(|(_, root, _, _)| *root == PlaceId::new(1).unwrap())
        );
        eprintln!(
            "element demands: {requests} requests, {} propagation paths",
            demands.ordered.len()
        );
    }

    #[test]
    fn distinct_carriers_and_conflicting_scalar_types_remain_separate() {
        let record = StructuralTypeId::new(1).unwrap();
        let other_record = StructuralTypeId::new(2).unwrap();
        let root = PlaceId::new(1).unwrap();
        let other_root = PlaceId::new(2).unwrap();
        let path = vec![Segment::FixedIndex(4)];
        let mut demands = ElementDemands::default();
        demands.retain(record, root, path.clone(), integer(32));
        demands.retain(record, other_root, path.clone(), integer(64));
        demands.retain(other_record, other_root, path.clone(), integer(32));
        assert_eq!(
            demands.ordered,
            vec![
                (record, root, path.clone(), integer(32)),
                (record, other_root, path.clone(), integer(64)),
                (other_record, other_root, path, integer(32)),
            ]
        );
    }

    #[test]
    fn element_demands_spill_to_open_table_preserving_order_and_first_root() {
        let record = StructuralTypeId::new(1).unwrap();
        let mut demands = ElementDemands::default();
        for element_index in (0u64..80u64).rev() {
            let root = PlaceId::new(element_index + 1).unwrap();
            demands.retain(
                record,
                root,
                vec![Segment::Referent, Segment::FixedIndex(element_index)],
                integer(32),
            );
        }
        assert!(demands.slots.len() > 0);
        assert_eq!(demands.ordered.len(), 80);

        // Re-requesting existing paths with different roots keeps the first root and count.
        for element_index in 0u64..80u64 {
            demands.retain(
                record,
                PlaceId::new(500 + element_index).unwrap(),
                vec![Segment::Referent, Segment::FixedIndex(element_index)],
                integer(32),
            );
        }
        assert_eq!(demands.ordered.len(), 80);
        // Insertion order is strictly preserved (descending 79..=0) with original roots.
        for (position, (stored_record, stored_root, stored_segments, stored_scalar)) in
            demands.into_ordered().into_iter().enumerate()
        {
            let expected_index = 79u64 - position as u64;
            assert_eq!(stored_record, record);
            assert_eq!(stored_root, PlaceId::new(expected_index + 1).unwrap());
            assert_eq!(
                stored_segments,
                vec![Segment::Referent, Segment::FixedIndex(expected_index)]
            );
            assert_eq!(stored_scalar, integer(32));
        }
    }
}
