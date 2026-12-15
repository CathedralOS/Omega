use arena::{Handle, HandleSpan, RetainedArena as Arena};
use language_core::ReferenceAccess;
use numerics::arithmetic::ArithmeticDomain;
use std::fmt;
use symbols::SymbolHandle;

use crate::source_state::name::Identifier;
use crate::source_state::remapped;
use crate::source_state::type_identity::LifetimeParameterIdentity;

pub(crate) mod copies;

use crate::source_state::expression::ExpressionHandle;
use crate::storage::declaration_tables_and_index::flat_handle_index::FlatKeyMap;
pub use copies::TypeExpressionCopy;
#[cfg(test)]
pub(crate) mod alias_tests;
pub(crate) mod display;
#[cfg(test)]
pub(crate) mod extent_custody_tests;
#[cfg(test)]
mod operand_lifetime_tests;
pub(crate) mod substitution;

pub type TypeReferenceHandle = Handle<TypeReferenceNode>;

#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, record_storage::Record)]
pub struct TypeConstantOrigin {
    pub declaration: SymbolHandle,
    pub reference: source_text::SourceSpan,
}

/// A declaration named by the type of one checked Build Product operand.
/// Copies of the resulting type retain its original selection.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub struct ProductTypeInput {
    pub operand: source_text::SourceSpan,
    pub occurrence: source_text::SourceSpan,
    pub declaration: SymbolHandle,
}

#[derive(Debug, Clone, Default, PartialEq, Eq, record_storage::Record)]
pub enum TypeOperandOrigin {
    #[default]
    Lexical,
    MachineParameter {
        instance: SymbolHandle,
        parameter: SymbolHandle,
    },
    /// Most types have lexical origin. Keep the larger selection evidence
    /// only once, shared by the types formed from that Product input.
    ProductInput(std::sync::Arc<ProductTypeInput>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default, record_storage::Record)]
pub struct IntegerFamilyOrigin {
    pub family: SymbolHandle,
    pub argument: TypeReferenceHandle,
}

/// Copy-on-write sparse side-table keyed by `TypeReferenceHandle`.
/// Most type references carry default metadata (empty constant origins, no array
/// extent argument, no integer family origin, no operand lifetime overrides, and
/// lexical origin), so storing only non-default entries in an `Option<Arc<FlatKeyMap>>`
/// performs zero heap allocations when empty and avoids 6 parallel dense arenas.
#[derive(Debug, Clone)]
struct SparseHandleMap<V>(Option<std::sync::Arc<FlatKeyMap<TypeReferenceHandle, V>>>);

impl<V> Default for SparseHandleMap<V> {
    fn default() -> Self {
        Self(None)
    }
}

impl<V: PartialEq> PartialEq for SparseHandleMap<V> {
    fn eq(&self, other: &Self) -> bool {
        match (&self.0, &other.0) {
            (None, None) => true,
            (None, Some(map)) | (Some(map), None) => map.is_empty(),
            (Some(left), Some(right)) => left == right,
        }
    }
}

impl<V: Eq> Eq for SparseHandleMap<V> {}

impl<V> SparseHandleMap<V> {
    fn get(&self, key: TypeReferenceHandle) -> Option<&V> {
        self.0.as_ref()?.get(&key)
    }
}

impl<V: Clone> SparseHandleMap<V> {
    fn insert(&mut self, key: TypeReferenceHandle, value: V) {
        let arc = self
            .0
            .get_or_insert_with(|| std::sync::Arc::new(FlatKeyMap::new()));
        std::sync::Arc::make_mut(arc).insert(key, value);
    }

    fn remove(&mut self, key: TypeReferenceHandle) {
        if let Some(arc) = self.0.as_mut()
            && arc.get(&key).is_some()
        {
            let map = std::sync::Arc::make_mut(arc);
            map.remove(&key);
            if map.is_empty() {
                self.0 = None;
            }
        }
    }
}

impl<V: record_storage::Record + Clone> record_storage::Record for SparseHandleMap<V> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        let Some(map) = self.0.as_ref() else {
            return output.record(|output| 0usize.write(output));
        };
        let mut entries: Vec<(TypeReferenceHandle, &V)> =
            map.iter().map(|(&k, v)| (k, v)).collect();
        if entries.len() > 1
            && !entries.is_sorted_by_key(|(k, _)| (k.arena_index(), k.generation()))
        {
            entries.sort_unstable_by_key(|(k, _)| (k.arena_index(), k.generation()));
        }
        output.record(|output| {
            entries.len().write(output)?;
            for (k, v) in entries {
                k.write(output)?;
                v.write(output)?;
            }
            Ok(())
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let len = usize::read(input)?;
            if len == 0 {
                return Ok(Self(None));
            }
            let mut map = FlatKeyMap::new();
            map.reserve(len);
            for _ in 0..len {
                let k = TypeReferenceHandle::read(input)?;
                let v = V::read(input)?;
                map.insert(k, v);
            }
            Ok(Self(Some(std::sync::Arc::new(map))))
        })
    }
}

#[derive(Clone, PartialEq, Eq, record_storage::Record)]
// Type occurrences retain one absolute slot numbering across continuations.
// Appending a new body must not copy the types already available to it; sparse
// metadata is stored in copy-on-write maps keyed by `TypeReferenceHandle`.
pub struct TypeReferenceTable {
    type_references: Arena<TypeReferenceNode>,
    type_reference_handles: Arena<TypeReferenceHandle>,
    constraints: Arena<TypeConstraintNode>,
    constant_origin_spans: SparseHandleMap<HandleSpan<TypeConstantOrigin>>,
    constant_origins: Arena<TypeConstantOrigin>,
    array_extent_arguments: SparseHandleMap<TypeReferenceHandle>,
    integer_family_arguments: SparseHandleMap<IntegerFamilyOrigin>,
    operand_lifetime_owners: SparseHandleMap<SymbolHandle>,
    operand_lifetime_spans: SparseHandleMap<HandleSpan<LifetimeParameterIdentity>>,
    operand_lifetimes: Arena<LifetimeParameterIdentity>,
    operand_origins: SparseHandleMap<TypeOperandOrigin>,
    named_rows: NamedRowIndex,
    arithmetic_rows: ArithmeticRowIndex,
    slice_views: SliceViewIndex,
    policy_shells: PolicyShellIndex,
    type_alias_applications: Arena<crate::source_state::type_aliases::TypeAliasApplication>,
    alias_applications_by_instance: AliasApplicationIndex,
}

impl std::fmt::Debug for TypeReferenceTable {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("TypeReferenceTable")
            .field("type_references", &self.type_references)
            .field("type_reference_handles", &self.type_reference_handles)
            .field("constraints", &self.constraints)
            .field("constant_origin_spans", &self.constant_origin_spans)
            .field("constant_origins", &self.constant_origins)
            .field("array_extent_arguments", &self.array_extent_arguments)
            .field("integer_family_arguments", &self.integer_family_arguments)
            .field("operand_lifetime_owners", &self.operand_lifetime_owners)
            .field("operand_lifetime_spans", &self.operand_lifetime_spans)
            .field("operand_lifetimes", &self.operand_lifetimes)
            .field("operand_origins", &self.operand_origins)
            .field("type_alias_applications", &self.type_alias_applications)
            .finish()
    }
}

#[derive(Clone, Default)]
struct NamedRowIndex(std::sync::OnceLock<FlatKeyMap<SymbolHandle, TypeReferenceHandle>>);

impl PartialEq for NamedRowIndex {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for NamedRowIndex {}

#[derive(Clone)]
enum ArithmeticPolicyBucket {
    Single((numerics::arithmetic::ArithmeticDomain, TypeReferenceHandle)),
    // Boxed so the dominant single-policy-per-carrier case avoids a heap Vec.
    #[allow(clippy::box_collection)]
    Multiple(Box<Vec<(numerics::arithmetic::ArithmeticDomain, TypeReferenceHandle)>>),
}

impl ArithmeticPolicyBucket {
    fn find(&self, domain: numerics::arithmetic::ArithmeticDomain) -> Option<TypeReferenceHandle> {
        match self {
            Self::Single((policy, handle)) => (*policy == domain).then_some(*handle),
            Self::Multiple(policies) => policies
                .iter()
                .find_map(|(policy, handle)| (*policy == domain).then_some(*handle)),
        }
    }

    fn insert_if_absent(
        &mut self,
        domain: numerics::arithmetic::ArithmeticDomain,
        handle: TypeReferenceHandle,
    ) {
        match self {
            Self::Single(existing) => {
                if existing.0 != domain {
                    *self = Self::Multiple(Box::new(vec![*existing, (domain, handle)]));
                }
            }
            Self::Multiple(policies) => {
                if !policies.iter().any(|(policy, _)| *policy == domain) {
                    policies.push((domain, handle));
                }
            }
        }
    }
}

#[derive(Clone, Default)]
struct ArithmeticRowIndex(std::sync::OnceLock<FlatKeyMap<SymbolHandle, ArithmeticPolicyBucket>>);

impl PartialEq for ArithmeticRowIndex {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for ArithmeticRowIndex {}

#[derive(Clone, Default)]
struct SliceViewIndex {
    covered: Option<(u64, usize)>,
    // Indexed by `element.arena_index()`. Stores `(generation, mask)` where bit 0 is
    // Shared and bit 1 is Mutable; `mask == 0` marks an empty slot.
    slots: Vec<(u32, u8)>,
    overflow: Vec<(TypeReferenceHandle, u8)>,
}

impl SliceViewIndex {
    const MAX_SPARSE_SLOT: usize = 1 << 24;

    fn clear(&mut self) {
        self.slots.clear();
        self.overflow.clear();
    }

    fn record(&mut self, element: TypeReferenceHandle, slot: usize) {
        let bit = 1u8 << slot;
        let index = element.arena_index() as usize;
        if index < Self::MAX_SPARSE_SLOT {
            if self.slots.len() <= index {
                self.slots.resize(index + 1, (0, 0));
            }
            let (generation, mask) = &mut self.slots[index];
            if *mask == 0 {
                *generation = element.generation();
                *mask = bit;
                return;
            }
            if *generation == element.generation() {
                *mask |= bit;
                return;
            }
        }
        if let Some((_, mask)) = self
            .overflow
            .iter_mut()
            .find(|(existing, _)| *existing == element)
        {
            *mask |= bit;
        } else {
            self.overflow.push((element, bit));
        }
    }

    fn get(&self, element: TypeReferenceHandle) -> [bool; 2] {
        let index = element.arena_index() as usize;
        if let Some(&(generation, mask)) = self.slots.get(index)
            && mask != 0
            && generation == element.generation()
        {
            return [mask & 1 != 0, mask & 2 != 0];
        }
        if let Some(&(_, mask)) = self
            .overflow
            .iter()
            .find(|(existing, _)| *existing == element)
        {
            return [mask & 1 != 0, mask & 2 != 0];
        }
        [false, false]
    }
}

impl PartialEq for SliceViewIndex {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for SliceViewIndex {}

type AliasApplicationHandle = Handle<crate::source_state::type_aliases::TypeAliasApplication>;

/// Alias applications ordered by the exact instance they describe, then by
/// slot. Every visited type asks for its own applications, so scanning the
/// whole arena for each question made every program walk quadratic. The
/// index answers only for the arena revision it was built from; any other
/// revision falls back to that scan, so a missed invalidation can cost
/// time but never change an answer.
#[derive(Clone, Default)]
struct AliasApplicationIndex(std::sync::OnceLock<AliasApplicationRows>);

#[derive(Clone)]
struct AliasApplicationRows {
    revision: u64,
    rows: Vec<(u64, AliasApplicationHandle)>,
}

fn alias_instance_key(instance: TypeReferenceHandle) -> u64 {
    (u64::from(instance.arena_index()) << 32) | u64::from(instance.generation())
}

impl AliasApplicationRows {
    fn build(
        applications: &Arena<crate::source_state::type_aliases::TypeAliasApplication>,
    ) -> Self {
        let revision = applications.revision();
        let mut rows = applications
            .iter()
            .map(|(handle, application)| (alias_instance_key(application.instance), handle))
            .collect::<Vec<_>>();
        // Arena iteration is in ascending slot order; the stable sort keeps
        // that order among the applications of one instance.
        if rows.len() > 1 && !rows.is_sorted_by_key(|(key, _)| *key) {
            rows.sort_by_key(|(key, _)| *key);
        }
        Self { revision, rows }
    }

    fn for_instance(&self, instance: TypeReferenceHandle) -> &[(u64, AliasApplicationHandle)] {
        let key = alias_instance_key(instance);
        let start = self.rows.partition_point(|(candidate, _)| *candidate < key);
        if self
            .rows
            .get(start)
            .is_none_or(|(candidate, _)| *candidate != key)
        {
            return &[];
        }
        if self
            .rows
            .get(start + 1)
            .is_none_or(|(candidate, _)| *candidate != key)
        {
            return &self.rows[start..start + 1];
        }
        let end =
            start + 2 + self.rows[start + 2..].partition_point(|(candidate, _)| *candidate == key);
        &self.rows[start..end]
    }
}

impl PartialEq for AliasApplicationIndex {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for AliasApplicationIndex {}

#[derive(Default)]
struct PolicyShellIndex(std::sync::Mutex<PolicyShells>);

#[derive(Default)]
struct PolicyShells {
    covered: Option<((u64, usize), (u64, usize))>,
    unresolved: bool,
    shells: Vec<Vec<(TypeReferenceHandle, ArithmeticDomain, TypeReferenceHandle)>>,
}

impl Clone for PolicyShellIndex {
    fn clone(&self) -> Self {
        Self::default()
    }
}

impl PartialEq for PolicyShellIndex {
    fn eq(&self, _: &Self) -> bool {
        true
    }
}

impl Eq for PolicyShellIndex {}

impl TypeReferenceTable {
    pub fn new() -> Self {
        Self {
            type_references: Arena::new(),
            type_reference_handles: Arena::new(),
            constraints: Arena::new(),
            constant_origin_spans: SparseHandleMap::default(),
            constant_origins: Arena::new(),
            array_extent_arguments: SparseHandleMap::default(),
            integer_family_arguments: SparseHandleMap::default(),
            operand_lifetime_owners: SparseHandleMap::default(),
            operand_lifetime_spans: SparseHandleMap::default(),
            operand_lifetimes: Arena::new(),
            operand_origins: SparseHandleMap::default(),
            named_rows: NamedRowIndex::default(),
            arithmetic_rows: ArithmeticRowIndex::default(),
            slice_views: SliceViewIndex::default(),
            policy_shells: PolicyShellIndex::default(),
            type_alias_applications: Arena::new(),
            alias_applications_by_instance: AliasApplicationIndex::default(),
        }
    }

    pub fn insert(&mut self, type_reference: TypeReferenceNode) -> TypeReferenceHandle {
        self.arithmetic_rows.0.take();
        let named = match &type_reference {
            TypeReferenceNode::Named { symbol, .. } => Some(*symbol),
            _ => None,
        };
        let handle = self.type_references.insert(type_reference);
        if let Some(symbol) = named {
            self.note_named_row(symbol, handle);
        }
        handle
    }

    pub fn type_alias_applications(
        &self,
        reference: TypeReferenceHandle,
    ) -> impl Iterator<Item = &crate::source_state::type_aliases::TypeAliasApplication> {
        let (indexed, scanned) = if self.type_alias_applications.is_empty() {
            (&[][..], None)
        } else {
            let index = self
                .alias_applications_by_instance
                .0
                .get_or_init(|| AliasApplicationRows::build(&self.type_alias_applications));
            let current = index.revision == self.type_alias_applications.revision();
            let indexed = if current {
                index.for_instance(reference)
            } else {
                &[]
            };
            let scanned = (!current).then(|| {
                self.type_alias_applications
                    .iter()
                    .filter_map(move |(_, application)| {
                        (application.instance == reference).then_some(application)
                    })
            });
            (indexed, scanned)
        };
        indexed
            .iter()
            .map(|(_, handle)| self.type_alias_applications.get(*handle))
            .chain(scanned.into_iter().flatten())
    }

    /// Applications created while typing a source suffix. Older occurrences
    /// have already been checked against the same declaration headers.
    pub fn type_alias_applications_after(
        &self,
        completed_references: usize,
    ) -> impl Iterator<Item = &crate::source_state::type_aliases::TypeAliasApplication> {
        self.type_alias_applications
            .iter()
            .filter_map(move |(_, application)| {
                (application.instance.arena_index() as usize > completed_references)
                    .then_some(application)
            })
    }

    pub fn retain_type_alias_application(
        &mut self,
        application: crate::source_state::type_aliases::TypeAliasApplication,
    ) {
        // Equal rows describe the same instance, so that instance's own
        // applications are the only possible duplicates.
        if self
            .type_alias_applications(application.instance)
            .any(|row| row == &application)
        {
            return;
        }
        let key = alias_instance_key(application.instance);
        let current = self
            .alias_applications_by_instance
            .0
            .get()
            .is_some_and(|index| index.revision == self.type_alias_applications.revision());
        let handle = self.type_alias_applications.insert(application);
        match self.alias_applications_by_instance.0.get_mut() {
            // Retained arenas append and never reuse a slot, so the new row
            // is the last application of its instance.
            Some(index) if current => {
                if index.rows.last().is_none_or(|(last, _)| *last <= key) {
                    index.rows.push((key, handle));
                } else {
                    let position = index
                        .rows
                        .partition_point(|(candidate, _)| *candidate <= key);
                    index.rows.insert(position, (key, handle));
                }
                index.revision = self.type_alias_applications.revision();
            }
            _ => {
                self.alias_applications_by_instance.0.take();
            }
        }
    }

    pub fn fresh_occurrence(&mut self, reference: TypeReferenceHandle) -> TypeReferenceHandle {
        let fresh = self.insert(self.type_reference(reference).clone());
        if let Some(&constant_origin_span) = self.constant_origin_spans.get(reference)
            && !constant_origin_span.is_empty()
        {
            self.constant_origin_spans
                .insert(fresh, constant_origin_span);
        }
        let extent_argument = self.array_extent_argument(reference);
        if extent_argument.is_valid() {
            self.array_extent_arguments.insert(fresh, extent_argument);
        }
        let family_origin = self.raw_integer_family_origin(reference);
        if family_origin != IntegerFamilyOrigin::default() {
            self.integer_family_arguments.insert(fresh, family_origin);
        }
        let lifetime_owner = self.operand_lifetime_owner(reference);
        if lifetime_owner.is_valid() {
            self.operand_lifetime_owners.insert(fresh, lifetime_owner);
        }
        if let Some(&lifetime_span) = self.operand_lifetime_spans.get(reference)
            && !lifetime_span.is_empty()
        {
            self.operand_lifetime_spans.insert(fresh, lifetime_span);
        }
        let operand_origin = self.operand_origin(reference);
        if operand_origin != TypeOperandOrigin::Lexical {
            self.operand_origins.insert(fresh, operand_origin);
        }
        if !self.type_alias_applications.is_empty() {
            let applications = self
                .type_alias_applications(reference)
                .cloned()
                .collect::<Vec<_>>();
            for application in applications {
                self.retain_type_alias_application(
                    crate::source_state::type_aliases::TypeAliasApplication {
                        instance: fresh,
                        ..application
                    },
                );
            }
        }
        fresh
    }

    pub fn operand_origin(&self, reference: TypeReferenceHandle) -> TypeOperandOrigin {
        self.operand_origins
            .get(reference)
            .cloned()
            .unwrap_or(TypeOperandOrigin::Lexical)
    }

    pub fn set_operand_origin(
        &mut self,
        reference: TypeReferenceHandle,
        origin: TypeOperandOrigin,
    ) {
        if origin == TypeOperandOrigin::Lexical {
            self.operand_origins.remove(reference);
        } else if self.operand_origins.get(reference) != Some(&origin) {
            self.operand_origins.insert(reference, origin);
        }
    }

    pub fn retain_operand_lifetime_owner(
        &mut self,
        reference: TypeReferenceHandle,
        owner: SymbolHandle,
    ) -> Result<(), &'static str> {
        if !self.contains_type_reference(reference) {
            return Err("substituted operand has no registered type row");
        }
        if !owner.is_valid() {
            return Ok(());
        }
        if !self
            .operand_lifetime_owners
            .get(reference)
            .copied()
            .unwrap_or_else(SymbolHandle::invalid)
            .is_valid()
        {
            self.operand_lifetime_owners.insert(reference, owner);
        }
        Ok(())
    }

    pub fn operand_lifetime_owner(&self, reference: TypeReferenceHandle) -> SymbolHandle {
        if !self.contains_type_reference(reference) {
            return SymbolHandle::invalid();
        }
        self.operand_lifetime_owners
            .get(reference)
            .copied()
            .unwrap_or_else(SymbolHandle::invalid)
    }

    pub fn operand_lifetimes(
        &self,
        reference: TypeReferenceHandle,
    ) -> &[LifetimeParameterIdentity] {
        if !self.contains_type_reference(reference) {
            return &[];
        }
        let Some(&span) = self.operand_lifetime_spans.get(reference) else {
            return &[];
        };
        if span.is_empty() {
            return &[];
        }
        self.operand_lifetimes.span_or_empty(span)
    }

    /// Bind unclaimed slots in newly lowered type occurrences. Fresh occurrences
    /// can share a span with an earlier reference, so append a replacement only
    /// when the first slot binds. Never rewrite a captured region in place.
    pub fn bind_operand_lifetimes_from(
        &mut self,
        first_reference: usize,
        declaration: SymbolHandle,
        parameters: &[Identifier],
    ) {
        if !declaration.is_valid() || parameters.is_empty() {
            return;
        }
        for (reference, node) in self.type_references.iter_from(first_reference) {
            let tags = node.lifetime_tags();
            if tags.is_empty() {
                continue;
            }
            let retained = self
                .operand_lifetime_spans
                .get(reference)
                .copied()
                .unwrap_or_default();
            let retained_identity = |arena: &Arena<LifetimeParameterIdentity>, slot: usize| {
                arena
                    .span_or_empty(retained)
                    .get(slot)
                    .copied()
                    .unwrap_or_default()
            };
            let mut replacement = HandleSpan::empty();
            for (slot, tag) in tags.iter().enumerate() {
                let mut identity = retained_identity(&self.operand_lifetimes, slot);
                if !identity.declaration.is_valid()
                    && let Some(ordinal) = parameters.iter().position(|parameter| parameter == tag)
                {
                    if replacement.is_empty() {
                        self.operand_lifetimes.reserve(tags.len());
                        for earlier_slot in 0..slot {
                            let original = retained_identity(&self.operand_lifetimes, earlier_slot);
                            self.operand_lifetimes
                                .append_to_span(&mut replacement, original);
                        }
                    }
                    identity = LifetimeParameterIdentity {
                        declaration,
                        ordinal,
                    };
                } else if replacement.is_empty() {
                    continue;
                }
                self.operand_lifetimes
                    .append_to_span(&mut replacement, identity);
            }
            if !replacement.is_empty() {
                self.operand_lifetime_spans.insert(reference, replacement);
            }
        }
    }

    pub fn has_resolved_operand_lifetimes(&self, reference: TypeReferenceHandle) -> bool {
        let lifetimes = self.operand_lifetimes(reference);
        if lifetimes.is_empty() {
            return false;
        }
        let expected = self.type_reference(reference).lifetime_tags().len();
        lifetimes.len() == expected && lifetimes.iter().all(|region| region.declaration.is_valid())
    }

    pub fn retain_operand_lifetimes(
        &mut self,
        reference: TypeReferenceHandle,
        lifetimes: impl IntoIterator<Item = LifetimeParameterIdentity>,
    ) -> Result<(), &'static str> {
        if !self.contains_type_reference(reference) {
            return Err("resolved regions have no registered type row");
        }
        let mut lifetimes = lifetimes.into_iter().peekable();
        if lifetimes.peek().is_none() {
            self.operand_lifetime_spans.remove(reference);
            return Ok(());
        }
        let lifetimes = lifetimes.collect::<Vec<_>>();
        let expected = self.type_reference(reference).lifetime_tags().len();
        if lifetimes.len() != expected {
            return Err("resolved regions do not match the complete type lifetime roster");
        }
        let span = self.operand_lifetimes.insert_many(lifetimes);
        self.operand_lifetime_spans.insert(reference, span);
        Ok(())
    }

    pub fn attach_constant_origins(
        &mut self,
        reference: TypeReferenceHandle,
        origins: impl IntoIterator<Item = TypeConstantOrigin>,
    ) -> Result<(), &'static str> {
        let mut origins = origins.into_iter().peekable();
        if origins.peek().is_none() {
            return Ok(());
        }
        let existing = self.constant_origins(reference)?;
        let mut combined: Option<Vec<TypeConstantOrigin>> = None;
        for origin in origins {
            if let Some(combined) = combined.as_mut() {
                if !combined.contains(&origin) {
                    combined.push(origin);
                }
            } else if !existing.contains(&origin) {
                let mut next = Vec::with_capacity(existing.len() + 1);
                next.extend_from_slice(existing);
                next.push(origin);
                combined = Some(next);
            }
        }
        if let Some(combined) = combined {
            let span = self.constant_origins.insert_many(combined);
            self.constant_origin_spans.insert(reference, span);
        }
        Ok(())
    }

    pub fn constant_origins(
        &self,
        reference: TypeReferenceHandle,
    ) -> Result<&[TypeConstantOrigin], &'static str> {
        if !self.type_references.is_valid(reference) {
            return Err("constant type origin has a stale receiving type");
        }
        let Some(&span) = self.constant_origin_spans.get(reference) else {
            return Ok(&[]);
        };
        if span.is_empty() {
            return Ok(&[]);
        }
        let origins = self.constant_origins.span_or_empty(span);
        if origins.len() != span.len() {
            return Err("constant type origin has a stale occurrence span");
        }
        Ok(origins)
    }

    fn note_named_row(&mut self, symbol: SymbolHandle, handle: TypeReferenceHandle) {
        if let Some(rows) = self.named_rows.0.get_mut() {
            if let Some(first) = rows.get_mut(&symbol) {
                if handle.arena_index() < first.arena_index() {
                    *first = handle;
                }
            } else {
                rows.insert(symbol, handle);
            }
        }
    }

    fn rescan_named_row(&mut self, symbol: SymbolHandle) {
        let Some(rows) = self.named_rows.0.get_mut() else {
            return;
        };
        let first = self
            .type_references
            .iter()
            .find_map(|(handle, node)| match node {
                TypeReferenceNode::Named {
                    symbol: candidate, ..
                } if *candidate == symbol => Some(handle),
                _ => None,
            });
        match first {
            Some(handle) => {
                rows.insert(symbol, handle);
            }
            None => {
                rows.remove(&symbol);
            }
        }
    }

    pub fn reserve(&mut self, type_references: usize, constraints: usize) {
        self.type_references.reserve(type_references);
        self.type_reference_handles.reserve(type_references / 2);
        self.constraints.reserve(constraints);
    }

    pub fn insert_type_reference_handles(
        &mut self,
        type_references: impl IntoIterator<Item = TypeReferenceHandle>,
    ) -> HandleSpan<TypeReferenceHandle> {
        self.type_reference_handles.insert_many(type_references)
    }

    crate::source_state::span_columns! {
        type_reference_handles(TypeReferenceHandle)
            reserve reserve_type_reference_handles("type reference handle span count overflow")
            set set_type_reference_handle_at_offset
            push push_type_reference_handle;
    }

    pub fn insert_constraints(
        &mut self,
        constraints: impl IntoIterator<Item = TypeConstraintNode>,
    ) -> HandleSpan<TypeConstraintNode> {
        self.arithmetic_rows.0.take();
        self.constraints.insert_many(constraints)
    }

    pub fn reserve_constraints(&mut self, count: u32) -> HandleSpan<TypeConstraintNode> {
        self.arithmetic_rows.0.take();
        self.constraints.insert_many(
            std::iter::repeat_with(TypeConstraintNode::default)
                .take(usize::try_from(count).expect("type constraint span count overflow")),
        )
    }

    pub fn set_constraint_at_offset(
        &mut self,
        constraints: HandleSpan<TypeConstraintNode>,
        offset: u32,
        constraint: TypeConstraintNode,
    ) {
        self.arithmetic_rows.0.take();
        *self.constraints.get_mut(constraints.handle_at(offset)) = constraint;
    }

    pub fn push_constraint(
        &mut self,
        span: &mut HandleSpan<TypeConstraintNode>,
        constraint: TypeConstraintNode,
    ) {
        self.arithmetic_rows.0.take();
        self.constraints.append_to_span(span, constraint);
    }

    #[inline]
    pub fn type_reference(&self, handle: TypeReferenceHandle) -> &TypeReferenceNode {
        self.type_references.get(handle)
    }

    pub fn replace_type_reference(&mut self, handle: TypeReferenceHandle, node: TypeReferenceNode) {
        self.arithmetic_rows.0.take();
        *self.type_references.get_mut(handle) = node;
    }

    pub fn peeled_type_reference(&self, mut handle: TypeReferenceHandle) -> TypeReferenceHandle {
        while let TypeReferenceNode::Reference { referee, .. }
        | TypeReferenceNode::Constrained {
            base_type: referee, ..
        } = self.type_reference(handle)
        {
            handle = *referee;
        }
        handle
    }

    pub fn anonymous_numeric_literal_value(&self, handle: TypeReferenceHandle) -> Option<usize> {
        let TypeReferenceNode::Named { symbol, name } = self.type_reference(handle) else {
            return None;
        };
        if symbol.is_valid() {
            return None;
        }
        name.as_str().parse::<usize>().ok()
    }

    pub fn unconstrained_type_reference(
        &self,
        mut handle: TypeReferenceHandle,
    ) -> TypeReferenceHandle {
        while let TypeReferenceNode::Constrained { base_type, .. } = self.type_reference(handle) {
            handle = *base_type;
        }
        handle
    }

    pub fn unconstrained_named_symbol(&self, handle: TypeReferenceHandle) -> Option<SymbolHandle> {
        match self.type_reference(self.unconstrained_type_reference(handle)) {
            TypeReferenceNode::Named { symbol, .. } => Some(*symbol),
            _ => None,
        }
    }

    pub fn type_head_symbol(&self, handle: TypeReferenceHandle) -> Option<SymbolHandle> {
        match self.type_reference(handle) {
            TypeReferenceNode::Named { symbol, .. } => Some(*symbol),
            TypeReferenceNode::Generic { base_symbol, .. } => Some(*base_symbol),
            _ => None,
        }
    }

    pub fn contains_type_reference(&self, handle: TypeReferenceHandle) -> bool {
        self.type_references.is_valid(handle)
    }

    pub fn references(
        &self,
    ) -> impl Iterator<Item = (TypeReferenceHandle, &TypeReferenceNode)> + '_ {
        self.type_references.iter()
    }

    pub fn references_from(
        &self,
        start_arena_index: usize,
    ) -> impl Iterator<Item = (TypeReferenceHandle, &TypeReferenceNode)> + '_ {
        self.type_references
            .iter_from(start_arena_index.saturating_sub(1))
            .filter(move |(handle, _)| handle.arena_index() as usize >= start_arena_index)
    }

    pub fn named_references(
        &self,
    ) -> impl Iterator<Item = (TypeReferenceHandle, SymbolHandle, &str)> + '_ {
        self.type_references
            .iter()
            .filter_map(|(handle, node)| match node {
                TypeReferenceNode::Named { symbol, name } => Some((handle, *symbol, name.as_str())),
                _ => None,
            })
    }

    pub fn array_extent_argument(&self, reference: TypeReferenceHandle) -> TypeReferenceHandle {
        if !self.contains_type_reference(reference) {
            return TypeReferenceHandle::invalid();
        }
        self.array_extent_arguments
            .get(reference)
            .copied()
            .unwrap_or_else(TypeReferenceHandle::invalid)
    }

    pub fn retain_array_extent_argument(
        &mut self,
        reference: TypeReferenceHandle,
        argument: TypeReferenceHandle,
    ) -> Result<(), &'static str> {
        if !self.contains_type_reference(reference)
            || !self.contains_type_reference(argument)
            || reference == argument
            || !matches!(
                self.type_reference(reference),
                TypeReferenceNode::FixedArray { .. }
            )
        {
            return Err("array extent custody has no exact array and argument rows");
        }
        self.array_extent_arguments.insert(reference, argument);
        Ok(())
    }

    pub(crate) fn raw_integer_family_origin(
        &self,
        reference: TypeReferenceHandle,
    ) -> IntegerFamilyOrigin {
        if !self.contains_type_reference(reference) {
            return IntegerFamilyOrigin::default();
        }
        self.integer_family_arguments
            .get(reference)
            .copied()
            .unwrap_or_default()
    }

    pub fn integer_family_argument(
        &self,
        reference: TypeReferenceHandle,
    ) -> Option<(SymbolHandle, TypeReferenceHandle)> {
        let origin = self.raw_integer_family_origin(reference);
        (origin.family.is_valid() && origin.argument.is_valid())
            .then_some((origin.family, origin.argument))
    }

    pub fn retain_integer_family_argument(
        &mut self,
        reference: TypeReferenceHandle,
        family: SymbolHandle,
        argument: TypeReferenceHandle,
    ) -> Result<(), &'static str> {
        if !self.contains_type_reference(reference)
            || !family.is_valid()
            || !self.contains_type_reference(argument)
            || reference == argument
            || !matches!(
                self.type_reference(reference),
                TypeReferenceNode::Named { .. }
            )
        {
            return Err("integer family custody has no exact carrier and width rows");
        }
        self.integer_family_arguments
            .insert(reference, IntegerFamilyOrigin { family, argument });
        Ok(())
    }

    pub fn set_fixed_array_length(&mut self, handle: TypeReferenceHandle, value: usize) {
        if let TypeReferenceNode::FixedArray {
            length: FixedArrayLength::Expression(argument),
            ..
        } = self.type_reference(handle)
        {
            let argument = *argument;
            self.retain_array_extent_argument(handle, argument)
                .expect("existing array extent child");
        }
        let TypeReferenceNode::FixedArray { length, .. } = self.type_references.get_mut(handle)
        else {
            panic!("set_fixed_array_length called on a non-fixed-array type reference");
        };
        *length = FixedArrayLength::Literal(value);
    }

    pub fn type_reference_handles(
        &self,
        span: HandleSpan<TypeReferenceHandle>,
    ) -> &[TypeReferenceHandle] {
        self.type_reference_handles.span_or_empty(span)
    }

    pub fn constraints(&self, span: HandleSpan<TypeConstraintNode>) -> &[TypeConstraintNode] {
        self.constraints.span_or_empty(span)
    }

    pub fn constrained_type_reference_sites(
        &self,
    ) -> Vec<(
        TypeReferenceHandle,
        TypeReferenceHandle,
        HandleSpan<TypeConstraintNode>,
    )> {
        self.type_references
            .iter()
            .filter_map(|(handle, node)| match node {
                TypeReferenceNode::Constrained {
                    base_type,
                    constraints,
                } => Some((handle, *base_type, *constraints)),
                _ => None,
            })
            .collect()
    }

    pub fn set_constraint_span(
        &mut self,
        handle: TypeReferenceHandle,
        constraints: HandleSpan<TypeConstraintNode>,
    ) {
        self.arithmetic_rows.0.take();
        let TypeReferenceNode::Constrained {
            constraints: current,
            ..
        } = self.type_references.get_mut(handle)
        else {
            panic!("set_constraint_span called on a non-constrained type reference");
        };
        *current = constraints;
    }

    pub fn constraints_mut(
        &mut self,
        span: HandleSpan<TypeConstraintNode>,
    ) -> &mut [TypeConstraintNode] {
        self.arithmetic_rows.0.take();
        self.constraints.span_mut_or_empty(span)
    }

    pub fn constraint_span(
        &self,
        span: HandleSpan<TypeConstraintNode>,
    ) -> Option<&[TypeConstraintNode]> {
        self.constraints.span(span)
    }

    pub fn slice_view_references(
        &self,
    ) -> impl Iterator<
        Item = (
            TypeReferenceHandle,
            language_core::ReferenceAccess,
            TypeReferenceHandle,
        ),
    > + '_ {
        self.type_references.iter().filter_map(|(handle, node)| {
            let TypeReferenceNode::Reference {
                referee, access, ..
            } = node
            else {
                return None;
            };
            let TypeReferenceNode::Slice { element_type } = self.type_reference(*referee) else {
                return None;
            };
            Some((handle, *access, *element_type))
        })
    }

    fn slice_view_accesses(&mut self, element: TypeReferenceHandle) -> [bool; 2] {
        let epoch = self.type_references.append_epoch();
        let start = match (epoch, self.slice_views.covered) {
            (Some((revision, length)), Some((covered_revision, covered)))
                if revision == covered_revision && covered <= length =>
            {
                covered
            }
            _ => {
                self.slice_views.clear();
                0
            }
        };
        for (_, node) in self.type_references.iter_from(start) {
            let TypeReferenceNode::Reference {
                referee, access, ..
            } = node
            else {
                continue;
            };
            let slot = match access {
                ReferenceAccess::Shared => 0,
                ReferenceAccess::Mutable => 1,
                ReferenceAccess::WriteOnly => continue,
            };
            if let TypeReferenceNode::Slice { element_type } = self.type_references.get(*referee) {
                self.slice_views.record(*element_type, slot);
            }
        }
        self.slice_views.covered = epoch;
        self.slice_views.get(element)
    }

    pub fn type_reference_count(&self) -> usize {
        self.type_references.len()
    }

    pub fn type_reference_rows(
        &self,
    ) -> impl Iterator<Item = (TypeReferenceHandle, &TypeReferenceNode)> + '_ {
        self.type_references.iter()
    }

    pub fn type_reference_rows_from(
        &self,
        start: usize,
    ) -> impl Iterator<Item = (TypeReferenceHandle, &TypeReferenceNode)> + '_ {
        self.type_references.iter_from(start)
    }

    pub fn retain_collection_result_types(
        &mut self,
        symbols: &crate::source_symbols::SymbolTable,
        reference: TypeReferenceHandle,
    ) {
        let mut current = reference;
        let mut element = loop {
            match self.type_reference(current) {
                TypeReferenceNode::Reference { referee, .. }
                | TypeReferenceNode::Constrained {
                    base_type: referee, ..
                } => current = *referee,
                TypeReferenceNode::Slice { element_type }
                | TypeReferenceNode::FixedArray { element_type, .. } => break *element_type,
                _ => return,
            }
        };
        let policy = self.arithmetic_domain(reference);
        if self.element_inherits_collection_arithmetic_policy(element, symbols)
            && policy != ArithmeticDomain::Exact
            && self.arithmetic_domain(element) == ArithmeticDomain::Exact
        {
            element = match self.find_policy_qualified_type_reference(element, policy) {
                Some(retained) => retained,
                None => {
                    let constraints =
                        self.insert_constraints([TypeConstraintNode::ArithmeticDomain(policy)]);
                    self.insert(TypeReferenceNode::Constrained {
                        base_type: element,
                        constraints,
                    })
                }
            };
            self.retain_collection_result_types(symbols, element);
        }
        let present = self.slice_view_accesses(element);
        for (access, exists) in [
            (ReferenceAccess::Shared, present[0]),
            (ReferenceAccess::Mutable, present[1]),
        ] {
            if exists {
                continue;
            }
            let slice = self.insert(TypeReferenceNode::Slice {
                element_type: element,
            });
            self.insert(TypeReferenceNode::Reference {
                referee: slice,
                access,
                lifetime: None,
            });
        }
    }

    pub fn find_named_type_reference(&self, symbol: SymbolHandle) -> Option<TypeReferenceHandle> {
        self.named_rows
            .0
            .get_or_init(|| {
                let mut rows = FlatKeyMap::new();
                for (handle, node) in self.type_references.iter() {
                    if let Some(symbol) = node.as_named_symbol() {
                        rows.get_or_insert_with(symbol, || handle);
                    }
                }
                rows
            })
            .get(&symbol)
            .copied()
    }

    pub fn find_arithmetic_result_type_reference(
        &self,
        carrier: SymbolHandle,
        domain: numerics::arithmetic::ArithmeticDomain,
    ) -> Option<TypeReferenceHandle> {
        use numerics::arithmetic::ArithmeticDomain;
        if !carrier.is_valid() {
            return None;
        }
        if domain == ArithmeticDomain::Exact {
            return self.find_named_type_reference(carrier);
        }
        self.arithmetic_rows
            .0
            .get_or_init(|| {
                let mut rows = FlatKeyMap::<SymbolHandle, ArithmeticPolicyBucket>::new();
                for (handle, node) in self.type_references.iter() {
                    let TypeReferenceNode::Constrained {
                        base_type,
                        constraints,
                    } = node
                    else {
                        continue;
                    };
                    if !self.contains_type_reference(*base_type) {
                        continue;
                    }
                    let Some(symbol) = self.type_reference(*base_type).as_named_symbol() else {
                        continue;
                    };
                    let Some([TypeConstraintNode::ArithmeticDomain(retained)]) =
                        self.constraint_span(*constraints)
                    else {
                        continue;
                    };
                    if let Some(policies) = rows.get_mut(&symbol) {
                        policies.insert_if_absent(*retained, handle);
                    } else {
                        rows.insert(symbol, ArithmeticPolicyBucket::Single((*retained, handle)));
                    }
                }
                rows
            })
            .get(&carrier)?
            .find(domain)
    }

    pub fn constraint_count(&self) -> usize {
        self.constraints.len()
    }

    pub fn find_policy_qualified_type_reference(
        &self,
        target: TypeReferenceHandle,
        domain: numerics::arithmetic::ArithmeticDomain,
    ) -> Option<TypeReferenceHandle> {
        if !self.contains_type_reference(target) {
            return None;
        }
        let mut index = self
            .policy_shells
            .0
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner);
        let rows = self.type_references.append_epoch();
        let constraints = self.constraints.append_epoch();
        let start = match (rows, constraints, index.covered) {
            (
                Some((revision, length)),
                Some((constraint_revision, constraint_length)),
                Some((
                    (covered_revision, covered),
                    (covered_constraint_revision, covered_constraints),
                )),
            ) if revision == covered_revision
                && covered <= length
                && constraint_revision == covered_constraint_revision
                && (!index.unresolved || constraint_length == covered_constraints) =>
            {
                covered
            }
            _ => {
                index.shells.clear();
                index.unresolved = false;
                0
            }
        };
        for (handle, node) in self.type_references.iter_from(start) {
            let TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } = node
            else {
                continue;
            };
            let Some(span) = self.constraint_span(*constraints) else {
                index.unresolved = true;
                continue;
            };
            let [TypeConstraintNode::ArithmeticDomain(retained)] = span else {
                continue;
            };
            let slot = base_type.arena_index() as usize;
            if index.shells.len() <= slot {
                index.shells.resize_with(slot + 1, Vec::new);
            }
            let shells = &mut index.shells[slot];
            if !shells
                .iter()
                .any(|(base, policy, _)| base == base_type && policy == retained)
            {
                shells.push((*base_type, *retained, handle));
            }
        }
        index.covered = rows.zip(constraints);
        index
            .shells
            .get(target.arena_index() as usize)?
            .iter()
            .find_map(|(base, policy, handle)| {
                (*base == target && *policy == domain).then_some(*handle)
            })
    }

    pub fn element_inherits_collection_arithmetic_policy(
        &self,
        mut element: TypeReferenceHandle,
        symbols: &crate::source_symbols::SymbolTable,
    ) -> bool {
        let mut first_visited = None;
        let mut visited = Vec::new();
        while self.contains_type_reference(element) {
            match self.type_reference(element) {
                TypeReferenceNode::Constrained { base_type, .. } => {
                    if let Some(first) = first_visited {
                        if first == element || visited.contains(&element) {
                            return false;
                        }
                        visited.push(element);
                    } else {
                        first_visited = Some(element);
                    }
                    element = *base_type;
                }
                TypeReferenceNode::FixedArray { .. } | TypeReferenceNode::Slice { .. } => {
                    return true;
                }
                TypeReferenceNode::Named { symbol, .. } => {
                    return matches!(
                        symbols.builtin_type_atom(*symbol),
                        Some(
                            symbols::BuiltinTypeAtom::Integer(_)
                                | symbols::BuiltinTypeAtom::Address
                                | symbols::BuiltinTypeAtom::F32
                                | symbols::BuiltinTypeAtom::F64
                        )
                    );
                }
                _ => return false,
            }
        }
        false
    }

    pub fn display_name(&self, handle: TypeReferenceHandle) -> String {
        self.type_reference(handle).display_name(self)
    }

    pub fn display_name_with_constraints(
        &self,
        handle: TypeReferenceHandle,
        expressions: &crate::source_state::expression::ExpressionTable,
    ) -> String {
        self.type_reference(handle)
            .display_name_with_constraints(self, expressions)
    }

    #[inline]
    pub fn primitive_type(
        &self,
        handle: TypeReferenceHandle,
        symbols: &crate::source_symbols::SymbolTable,
    ) -> Option<PrimitiveType> {
        self.type_reference(handle).primitive_type(self, symbols)
    }

    pub fn named_type(&self, mut handle: TypeReferenceHandle) -> Option<&Identifier> {
        while handle.is_valid() {
            match self.type_reference(handle) {
                TypeReferenceNode::Reference { referee, .. } => handle = *referee,
                TypeReferenceNode::Constrained { base_type, .. } => handle = *base_type,
                TypeReferenceNode::Named { name, .. } => return Some(name),
                _ => return None,
            }
        }
        None
    }

    pub fn is_borrowed_byte_slice(
        &self,
        handle: TypeReferenceHandle,
        symbols: &crate::source_symbols::SymbolTable,
    ) -> bool {
        let mut handle = handle;
        loop {
            if !handle.is_valid() {
                return false;
            }
            match self.type_reference(handle) {
                TypeReferenceNode::Reference { referee, .. } => handle = *referee,
                TypeReferenceNode::Constrained { base_type, .. } => handle = *base_type,
                TypeReferenceNode::Slice { element_type } => {
                    return self.primitive_type(*element_type, symbols) == Some(PrimitiveType::U8);
                }
                _ => return false,
            }
        }
    }

    pub fn arithmetic_domain(
        &self,
        handle: TypeReferenceHandle,
    ) -> numerics::arithmetic::ArithmeticDomain {
        self.type_reference(handle).arithmetic_domain(self)
    }

    pub fn type_symbol(&self, handle: TypeReferenceHandle) -> SymbolHandle {
        self.type_reference(handle).type_symbol(self)
    }
}

impl Default for TypeReferenceTable {
    fn default() -> Self {
        Self::new()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub enum TypeReferenceNode {
    Callable {
        contract: crate::source_state::callable_values::RuntimeCallableContractHandle,
    },
    Reference {
        referee: TypeReferenceHandle,
        access: language_core::ReferenceAccess,
        lifetime: Option<Identifier>,
    },
    Constrained {
        base_type: TypeReferenceHandle,
        constraints: HandleSpan<TypeConstraintNode>,
    },
    FixedArray {
        element_type: TypeReferenceHandle,
        length: FixedArrayLength,
    },
    Slice {
        element_type: TypeReferenceHandle,
    },
    Generic {
        base_symbol: SymbolHandle,
        base_name: Identifier,
        lifetime_arguments: Vec<Identifier>,
        arguments: HandleSpan<TypeReferenceHandle>,
    },
    ConstExpression(ExpressionHandle),
    Named {
        symbol: SymbolHandle,
        name: Identifier,
    },
    #[default]
    Unit,
}

#[macro_export]
macro_rules! constrained_type_reference_pair {
    ($actual:ident, $required:ident) => {
        (
            $crate::source_state::types::TypeReferenceNode::Constrained {
                base_type: $actual,
                ..
            },
            $crate::source_state::types::TypeReferenceNode::Constrained {
                base_type: $required,
                ..
            },
        )
    };
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum FixedArrayLength {
    Literal(usize),
    Expression(TypeReferenceHandle),
    ConstParameter {
        symbol: SymbolHandle,
        name: Identifier,
    },
    ConstCall {
        machine: SymbolHandle,
        name: Identifier,
        source_span: source_text::SourceSpan,
    },
}

impl Default for FixedArrayLength {
    fn default() -> Self {
        Self::Literal(0)
    }
}

impl From<usize> for FixedArrayLength {
    fn from(value: usize) -> Self {
        Self::Literal(value)
    }
}

impl fmt::Display for FixedArrayLength {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Literal(value) => write!(formatter, "{value}"),
            Self::Expression(_) => formatter.write_str("<constant expression>"),
            Self::ConstParameter { name, .. } => write!(formatter, "{name}"),
            Self::ConstCall { name, .. } => write!(formatter, "{name}()"),
        }
    }
}

impl TypeReferenceNode {
    fn lifetime_tags(&self) -> &[Identifier] {
        match self {
            Self::Reference { lifetime, .. } => lifetime.as_slice(),
            Self::Generic {
                lifetime_arguments, ..
            } => lifetime_arguments,
            _ => &[],
        }
    }

    pub(crate) fn integer_literal(
        &self,
        expressions: &crate::source_state::expression::ExpressionTable,
    ) -> Option<numeric_literals::IntegerLiteral> {
        use numeric_literals::{IntegerLiteral, IntegerRadix};
        match self {
            Self::ConstExpression(value) => {
                crate::source_state::const_integer::closed_literal(expressions, *value)
            }
            Self::Named { symbol, name } if !symbol.is_valid() => {
                let mut spelling = name.as_str();
                let negative = spelling.starts_with('-');
                if negative {
                    spelling = &spelling[1..];
                }
                let (radix, digits) = if let Some(digits) = spelling.strip_prefix("0b") {
                    (IntegerRadix::Binary, digits)
                } else if let Some(digits) = spelling.strip_prefix("0o") {
                    (IntegerRadix::Octal, digits)
                } else if let Some(digits) = spelling.strip_prefix("0x") {
                    (IntegerRadix::Hexadecimal, digits)
                } else {
                    (IntegerRadix::Decimal, spelling)
                };
                IntegerLiteral::from_parts(negative, radix, digits).ok()
            }
            _ => None,
        }
    }

    pub fn primitive_type(
        &self,
        table: &TypeReferenceTable,
        symbols: &crate::source_symbols::SymbolTable,
    ) -> Option<PrimitiveType> {
        match self {
            TypeReferenceNode::Reference { .. } => None,
            TypeReferenceNode::Constrained { base_type, .. } => {
                table.primitive_type(*base_type, symbols)
            }
            TypeReferenceNode::Named { symbol, .. } => symbols.primitive_type(*symbol),
            TypeReferenceNode::FixedArray { .. }
            | TypeReferenceNode::Slice { .. }
            | TypeReferenceNode::Generic { .. }
            | TypeReferenceNode::ConstExpression(_)
            | TypeReferenceNode::Callable { .. }
            | TypeReferenceNode::Unit => None,
        }
    }

    pub fn arithmetic_domain(
        &self,
        table: &TypeReferenceTable,
    ) -> numerics::arithmetic::ArithmeticDomain {
        match self {
            TypeReferenceNode::Reference { referee, .. } => table.arithmetic_domain(*referee),
            TypeReferenceNode::Constrained {
                base_type,
                constraints,
            } => table
                .constraints(*constraints)
                .iter()
                .find_map(|constraint| match constraint {
                    TypeConstraintNode::ArithmeticDomain(domain) => Some(*domain),
                    _ => None,
                })
                .unwrap_or_else(|| table.arithmetic_domain(*base_type)),
            _ => numerics::arithmetic::ArithmeticDomain::Exact,
        }
    }

    pub fn type_symbol(&self, table: &TypeReferenceTable) -> SymbolHandle {
        match self {
            TypeReferenceNode::Reference { referee, .. } => table.type_symbol(*referee),
            TypeReferenceNode::Constrained { base_type, .. } => table.type_symbol(*base_type),
            TypeReferenceNode::FixedArray { element_type, .. } => table.type_symbol(*element_type),
            TypeReferenceNode::Slice { element_type } => table.type_symbol(*element_type),
            TypeReferenceNode::Generic { base_symbol, .. } => *base_symbol,
            TypeReferenceNode::ConstExpression(_) | TypeReferenceNode::Callable { .. } => {
                SymbolHandle::invalid()
            }
            TypeReferenceNode::Named { symbol, .. } => *symbol,
            TypeReferenceNode::Unit => SymbolHandle::invalid(),
        }
    }

    pub fn as_named_symbol(&self) -> Option<SymbolHandle> {
        let TypeReferenceNode::Named { symbol, .. } = self else {
            return None;
        };
        Some(*symbol)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub enum TypeConstraintNode {
    Named(Identifier),

    ArithmeticDomain(numerics::arithmetic::ArithmeticDomain),
    Domain(DomainConstraint),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, record_storage::Record)]
pub enum ValueDomain {
    Finite,
}

impl ValueDomain {
    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "Finite" => Some(Self::Finite),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Self::Finite => "Finite",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default, record_storage::Record)]
pub enum DomainConstraintSubject {
    #[default]
    Declared,
    Value(ValueDomain),
    OmegaLayout {
        grammar: OmegaLayoutGrammar,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub enum OmegaLayoutGrammar {
    Derived,
}

impl OmegaLayoutGrammar {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Derived => "derived",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Default, record_storage::Record)]
pub struct DomainConstraint {
    pub name: Identifier,
    pub arguments: Vec<TypeReferenceHandle>,
    pub subject: DomainConstraintSubject,
    pub symbol: SymbolHandle,
    pub semantic_id: semantic_vocabulary::SemanticDomainId,
    pub classification: Option<language_core::DomainClassification>,
    pub predicate_presence: language_core::DomainPredicatePresence,
    pub semantic_roles: source_declarations::DomainSemanticRoles,
    pub establishment_routes: Vec<source_declarations::DomainEstablishmentRoute>,
    pub source_selection: Option<DomainConstraintSource>,
    /// The exact domain name and designated Product operand that formed this constraint.
    pub product_input: Option<std::sync::Arc<ProductTypeInput>>,
    /// Typing selected no domain for this written name, and no domain
    /// of that name is visible from its source under ordinary
    /// resolution, whatever the carrier: the type is malformed in every
    /// program (state_contracts.md: "an unknown machine name or
    /// malformed type is an error wherever it appears"). False on a
    /// selected domain and on a name some visible domain has (another
    /// carrier's, or two candidates), which stays a request.
    pub names_no_visible_domain: bool,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, record_storage::Record)]
pub struct DomainConstraintSource {
    pub source_span: source_text::SourceSpan,
    pub authored_exposure:
        Option<crate::declaration_selection::AuthoredDeclarationSelectionExposure>,
}

impl DomainConstraint {
    pub fn as_str(&self) -> &str {
        self.name.as_str()
    }
}

impl fmt::Display for DomainConstraint {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.name.fmt(formatter)
    }
}

impl Default for TypeConstraintNode {
    fn default() -> Self {
        Self::Named(Identifier::default())
    }
}

pub use symbols::PrimitiveType;

pub fn builtin_type_atom(kind: numeric_literals::LandedIntegerType) -> symbols::BuiltinTypeAtom {
    match kind {
        numeric_literals::LandedIntegerType::Fixed(carrier) => {
            symbols::BuiltinTypeAtom::Integer(carrier)
        }
        numeric_literals::LandedIntegerType::Addr => symbols::BuiltinTypeAtom::Address,
        numeric_literals::LandedIntegerType::Unbounded(sign) => {
            symbols::BuiltinTypeAtom::UnboundedInteger(sign)
        }
    }
}

impl record_storage::Record for NamedRowIndex {
    fn write(
        &self,
        _: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        Ok(())
    }
    fn read<Context>(
        _: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self::default())
    }
}

impl record_storage::Record for ArithmeticRowIndex {
    fn write(
        &self,
        _: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        Ok(())
    }
    fn read<Context>(
        _: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self::default())
    }
}

impl record_storage::Record for SliceViewIndex {
    fn write(
        &self,
        _: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        Ok(())
    }
    fn read<Context>(
        _: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self::default())
    }
}

impl record_storage::Record for AliasApplicationIndex {
    fn write(
        &self,
        _: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        Ok(())
    }
    fn read<Context>(
        _: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self::default())
    }
}

impl record_storage::Record for PolicyShellIndex {
    fn write(
        &self,
        _: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        Ok(())
    }
    fn read<Context>(
        _: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        Ok(Self::default())
    }
}

#[cfg(test)]
mod tests;
