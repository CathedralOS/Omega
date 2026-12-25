// Mutable interning tables for external bindings, semantic domains, and service
// reaches used during source settlement (never crossing into native compilation).

use semantic_vocabulary::ExternalBindingId;
use semantic_vocabulary::ExternalBindingIdentity;
use semantic_vocabulary::SemanticDomainId;
use semantic_vocabulary::ServiceReachId;
use semantic_vocabulary::ServiceReachRowId;
use std::borrow::Borrow;
use std::hash::{BuildHasher, Hash};
use std::sync::{Arc, OnceLock};

#[derive(Debug, Clone)]
struct FlatIndexMap<K, V> {
    slots: Vec<Option<(K, V)>>, // Power-of-two open-addressed table probed linearly.
    len: usize,                 // Occupied entries; grows once load exceeds 70%.
}

impl<K, V> Default for FlatIndexMap<K, V> {
    fn default() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }
}

impl<K, V> FlatIndexMap<K, V> {
    fn with_capacity(expected: usize) -> Self {
        if expected == 0 {
            return Self::default();
        }
        let capacity = (expected.saturating_mul(2)).next_power_of_two().max(4);
        let mut slots = Vec::with_capacity(capacity);
        slots.resize_with(capacity, || None);
        Self { slots, len: 0 }
    }

    fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        if self.slots.is_empty() {
            return None;
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, value)) if existing_key.borrow() == key => return Some(value),
                Some(_) => slot = (slot + 1) & mask,
                None => return None,
            }
        }
    }

    fn contains_key<Q>(&self, key: &Q) -> bool
    where
        K: Borrow<Q>,
        Q: Hash + Eq + ?Sized,
    {
        self.get(key).is_some()
    }

    fn insert(&mut self, key: K, value: V) -> Option<V>
    where
        K: Hash + Eq,
    {
        // Keep load <= 70% with integer cross-multiplication so we avoid division or floats.
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(&key) as usize) & mask;
        loop {
            match &mut self.slots[slot] {
                Some((existing_key, existing_value)) if *existing_key == key => {
                    return Some(std::mem::replace(existing_value, value));
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some((key, value));
                    self.len += 1;
                    return None;
                }
            }
        }
    }

    fn insert_if_absent(&mut self, key: K, value: V)
    where
        K: Hash + Eq,
    {
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(&key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, _)) if *existing_key == key => return,
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some((key, value));
                    self.len += 1;
                    return;
                }
            }
        }
    }

    fn get_or_default_mut(&mut self, key: K) -> &mut V
    where
        K: Hash + Eq,
        V: Default,
    {
        if (self.len + 1) * 10 > self.slots.len() * 7 {
            self.grow();
        }
        let mask = self.slots.len() - 1;
        let mut slot = (arena::BuildIndexHasher.hash_one(&key) as usize) & mask;
        loop {
            match &self.slots[slot] {
                Some((existing_key, _)) if *existing_key == key => {
                    return &mut self.slots[slot].as_mut().expect("occupied slot").1;
                }
                Some(_) => slot = (slot + 1) & mask,
                None => {
                    self.slots[slot] = Some((key, V::default()));
                    self.len += 1;
                    return &mut self.slots[slot].as_mut().expect("inserted slot").1;
                }
            }
        }
    }

    fn grow(&mut self)
    where
        K: Hash + Eq,
    {
        let new_capacity = (self.slots.len() * 2).max(4);
        let mut new_slots: Vec<Option<(K, V)>> = Vec::with_capacity(new_capacity);
        new_slots.resize_with(new_capacity, || None);
        let mask = new_capacity - 1;
        for entry in self.slots.drain(..).flatten() {
            let mut slot = (arena::BuildIndexHasher.hash_one(&entry.0) as usize) & mask;
            while new_slots[slot].is_some() {
                slot = (slot + 1) & mask;
            }
            new_slots[slot] = Some(entry);
        }
        self.slots = new_slots;
    }
}

#[derive(Debug, Clone)]
pub struct ExternalBindingTable {
    identities: arena::RetainedRows<ExternalBindingIdentity>, // 1-based rows; ExternalBindingId(0) is null.
    by_identity: Arc<FlatIndexMap<ExternalBindingIdentity, ExternalBindingId>>, // Shared across clones until mutated via Arc::make_mut.
}

impl Default for ExternalBindingTable {
    fn default() -> Self {
        static EMPTY: OnceLock<Arc<FlatIndexMap<ExternalBindingIdentity, ExternalBindingId>>> =
            OnceLock::new();
        Self {
            identities: arena::RetainedRows::default(),
            by_identity: Arc::clone(EMPTY.get_or_init(|| Arc::new(FlatIndexMap::default()))),
        }
    }
}

impl PartialEq for ExternalBindingTable {
    fn eq(&self, other: &Self) -> bool {
        self.identities.eq_shared(&other.identities)
    }
}

impl Eq for ExternalBindingTable {}

impl record_storage::Record for ExternalBindingTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| self.identities.write(output))
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let identities = arena::RetainedRows::<ExternalBindingIdentity>::read(input)?;
            let mut by_identity = FlatIndexMap::with_capacity(identities.len());
            for (index, identity) in identities.iter().enumerate() {
                by_identity.insert_if_absent(identity.clone(), ExternalBindingId(index as u32 + 1));
            }
            Ok(Self {
                identities,
                by_identity: Arc::new(by_identity),
            })
        })
    }
}

impl ExternalBindingTable {
    pub fn starts_with(&self, retained: &Self) -> bool {
        self.identities.starts_with_shared(&retained.identities)
    }

    pub fn intern(&mut self, identity: ExternalBindingIdentity) -> ExternalBindingId {
        if let Some(&existing) = self.by_identity.get(&identity) {
            return existing;
        }
        self.identities.push(identity.clone());
        let id = ExternalBindingId(self.identities.len() as u32);
        Arc::make_mut(&mut self.by_identity).insert(identity, id);
        id
    }

    pub fn identity(&self, binding: ExternalBindingId) -> Option<&ExternalBindingIdentity> {
        let index = usize::try_from(binding.0).ok()?.checked_sub(1)?;
        self.identities.get(index)
    }

    pub fn identities(
        &self,
    ) -> impl ExactSizeIterator<Item = (ExternalBindingId, &ExternalBindingIdentity)> {
        self.identities
            .iter()
            .enumerate()
            .map(|(index, identity)| (ExternalBindingId(index as u32 + 1), identity))
    }
}

#[derive(Debug, Clone)]
pub struct SemanticDomainTable {
    names: arena::RetainedRows<Box<str>>, // 1-based rows; IDs 1..=3 are pre-seeded (Wrapping, Saturating, Trapping).
    by_name: Arc<FlatIndexMap<Arc<str>, SemanticDomainId>>, // Copy-on-write reverse index shared with the OnceLock seed.
}

impl PartialEq for SemanticDomainTable {
    fn eq(&self, other: &Self) -> bool {
        self.names.eq_shared(&other.names)
    }
}

impl Eq for SemanticDomainTable {}

impl record_storage::Record for SemanticDomainTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| self.names.write(output))
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let names = arena::RetainedRows::<Box<str>>::read(input)?;
            let mut by_name = FlatIndexMap::with_capacity(names.len());
            for (position, name) in names.iter().enumerate() {
                let id =
                    SemanticDomainId(u32::try_from(position + 1).expect("domain table fits u32"));
                if !by_name.contains_key(name.as_ref()) {
                    by_name.insert(Arc::<str>::from(name.as_ref()), id);
                }
            }
            Ok(Self {
                names,
                by_name: Arc::new(by_name),
            })
        })
    }
}

impl Default for SemanticDomainTable {
    fn default() -> Self {
        static SEEDED: OnceLock<SemanticDomainTable> = OnceLock::new();
        SEEDED
            .get_or_init(|| {
                let mut by_name = FlatIndexMap::with_capacity(4);
                by_name.insert(Arc::<str>::from("Wrapping"), Self::WRAPPING);
                by_name.insert(Arc::<str>::from("Saturating"), Self::SATURATING);
                by_name.insert(Arc::<str>::from("Trapping"), Self::TRAPPING);
                Self {
                    names: vec![
                        Box::<str>::from("Wrapping"),
                        Box::<str>::from("Saturating"),
                        Box::<str>::from("Trapping"),
                    ]
                    .into(),
                    by_name: Arc::new(by_name),
                }
            })
            .clone()
    }
}

impl SemanticDomainTable {
    pub fn len(&self) -> usize {
        self.names.len()
    }

    pub fn is_empty(&self) -> bool {
        self.names.is_empty()
    }

    pub fn starts_with(&self, retained: &Self) -> bool {
        self.names.starts_with_shared(&retained.names)
    }

    pub const WRAPPING: SemanticDomainId = SemanticDomainId(1);
    pub const SATURATING: SemanticDomainId = SemanticDomainId(2);
    pub const TRAPPING: SemanticDomainId = SemanticDomainId(3);

    pub fn intern(&mut self, name: &str) -> SemanticDomainId {
        if let Some(&existing) = self.by_name.get(name) {
            return existing;
        }
        self.names.push(Box::from(name));
        let id = SemanticDomainId(u32::try_from(self.names.len()).expect("domain table fits u32"));
        Arc::make_mut(&mut self.by_name).insert(Arc::<str>::from(name), id);
        id
    }

    pub fn name(&self, id: SemanticDomainId) -> Option<&str> {
        id.0.checked_sub(1)
            .and_then(|index| self.names.get(index as usize))
            .map(Box::as_ref)
    }

    pub fn lookup(&self, name: &str) -> Option<SemanticDomainId> {
        self.by_name.get(name).copied()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub(crate) enum ServiceReachRow {
    Concrete(Vec<ServiceReachId>),
    AbstractBounded(ServiceReachRowId),
}

#[derive(Debug, Clone, Default)]
struct ServiceReachRowIndex {
    concrete: FlatIndexMap<Vec<ServiceReachId>, ServiceReachRowId>,
    abstract_bounded: FlatIndexMap<ServiceReachRowId, ServiceReachRowId>,
}

#[derive(Debug, Clone)]
pub struct ServiceReachRowTable {
    pub(crate) rows: arena::RetainedRows<ServiceReachRow>, // 1-based rows; row 1 (EMPTY_ROW) is inserted lazily on first intern.
    index: Arc<ServiceReachRowIndex>, // Copy-on-write dedup index shared across retained snapshots.
}

impl Default for ServiceReachRowTable {
    fn default() -> Self {
        static EMPTY: OnceLock<Arc<ServiceReachRowIndex>> = OnceLock::new();
        Self {
            rows: arena::RetainedRows::default(),
            index: Arc::clone(EMPTY.get_or_init(|| Arc::new(ServiceReachRowIndex::default()))),
        }
    }
}

impl PartialEq for ServiceReachRowTable {
    fn eq(&self, other: &Self) -> bool {
        self.rows.eq_shared(&other.rows)
    }
}

impl Eq for ServiceReachRowTable {}

impl record_storage::Record for ServiceReachRowTable {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| self.rows.write(output))
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let rows = arena::RetainedRows::<ServiceReachRow>::read(input)?;
            let mut index = ServiceReachRowIndex {
                concrete: FlatIndexMap::with_capacity(rows.len()),
                abstract_bounded: FlatIndexMap::default(),
            };
            for (position, row) in rows.iter().enumerate() {
                let id =
                    ServiceReachRowId(u32::try_from(position + 1).expect("row table fits u32"));
                match row {
                    ServiceReachRow::Concrete(services) => {
                        index.concrete.insert_if_absent(services.clone(), id);
                    }
                    ServiceReachRow::AbstractBounded(bound) => {
                        index.abstract_bounded.insert_if_absent(*bound, id);
                    }
                }
            }
            Ok(Self {
                rows,
                index: Arc::new(index),
            })
        })
    }
}

impl ServiceReachRowTable {
    pub const EMPTY_ROW: ServiceReachRowId = ServiceReachRowId(1);

    pub fn len(&self) -> usize {
        self.rows.len()
    }

    pub fn is_empty(&self) -> bool {
        self.rows.is_empty()
    }

    pub fn starts_with(&self, retained: &Self) -> bool {
        self.rows.starts_with_shared(&retained.rows)
    }

    fn ensure_empty_row(&mut self) {
        if self.rows.is_empty() {
            self.rows.push(ServiceReachRow::Concrete(Vec::new()));
            Arc::make_mut(&mut self.index)
                .concrete
                .insert(Vec::new(), Self::EMPTY_ROW);
        }
    }

    pub fn intern(&mut self, mut services: Vec<ServiceReachId>) -> ServiceReachRowId {
        self.ensure_empty_row();
        if services.is_empty() {
            return Self::EMPTY_ROW;
        }
        // Canonicalize to strictly ascending unique IDs only when the caller's slice is out of order or has duplicates.
        if services.len() > 1 && !services.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            services.sort_unstable_by_key(|service| service.0);
            services.dedup();
        }
        if let Some(&existing) = self.index.concrete.get(&services) {
            return existing;
        }
        self.rows.push(ServiceReachRow::Concrete(services.clone()));
        let id = ServiceReachRowId(u32::try_from(self.rows.len()).expect("row table fits u32"));
        Arc::make_mut(&mut self.index).concrete.insert(services, id);
        id
    }

    pub fn intern_abstract(&mut self, bound: ServiceReachRowId) -> ServiceReachRowId {
        self.ensure_empty_row();
        if let Some(&existing) = self.index.abstract_bounded.get(&bound) {
            return existing;
        }
        self.rows.push(ServiceReachRow::AbstractBounded(bound));
        let id = ServiceReachRowId(u32::try_from(self.rows.len()).expect("row table fits u32"));
        Arc::make_mut(&mut self.index)
            .abstract_bounded
            .insert(bound, id);
        id
    }

    pub fn services(&self, row: ServiceReachRowId) -> &[ServiceReachId] {
        match row
            .0
            .checked_sub(1)
            .and_then(|index| self.rows.get(index as usize))
        {
            Some(ServiceReachRow::Concrete(services)) => services.as_slice(),
            Some(ServiceReachRow::AbstractBounded(bound)) => self.services(*bound),
            None => &[],
        }
    }

    pub fn is_abstract(&self, row: ServiceReachRowId) -> bool {
        matches!(self.entry(row), Some(ServiceReachRow::AbstractBounded(_)))
    }

    pub fn abstract_bound(&self, row: ServiceReachRowId) -> Option<ServiceReachRowId> {
        match self.entry(row) {
            Some(ServiceReachRow::AbstractBounded(bound)) => Some(*bound),
            _ => None,
        }
    }

    fn entry(&self, row: ServiceReachRowId) -> Option<&ServiceReachRow> {
        row.0
            .checked_sub(1)
            .and_then(|index| self.rows.get(index as usize))
    }
}

/// An application carries its arguments in the owning IR. Its lexical owner
/// is the scope for symbolic type, value and lifetime binders.
#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ServiceReachApplication<A> {
    pub lexical_owner: symbols::SymbolHandle,
    pub arguments: A,
}

#[derive(Debug, Clone, PartialEq, Eq, record_storage::Record)]
pub struct ServiceReachDefinition<A> {
    pub symbol: symbols::SymbolHandle,
    pub name: Box<str>,
    pub application: Option<ServiceReachApplication<A>>,
    pub canonical: Option<ServiceReachId>,
    pub parents: Vec<ServiceReachId>,
}

#[derive(Debug, Clone, Default)]
struct ServiceReachIndex {
    unapplied_by_symbol: FlatIndexMap<symbols::SymbolHandle, ServiceReachId>,
    unapplied_by_name: FlatIndexMap<Arc<str>, ServiceReachId>,
    by_symbol: FlatIndexMap<symbols::SymbolHandle, Vec<ServiceReachId>>,
}

impl ServiceReachIndex {
    fn with_capacity(expected: usize) -> Self {
        Self {
            unapplied_by_symbol: FlatIndexMap::with_capacity(expected),
            unapplied_by_name: FlatIndexMap::with_capacity(expected),
            by_symbol: FlatIndexMap::with_capacity(expected),
        }
    }

    fn record(
        &mut self,
        id: ServiceReachId,
        symbol: symbols::SymbolHandle,
        name: &str,
        is_unapplied: bool,
    ) {
        self.by_symbol.get_or_default_mut(symbol).push(id);
        if is_unapplied {
            self.unapplied_by_symbol.insert_if_absent(symbol, id);
            if !self.unapplied_by_name.contains_key(name) {
                self.unapplied_by_name.insert(Arc::<str>::from(name), id);
            }
        }
    }
}

#[derive(Debug, Clone)]
pub struct ServiceReachTable<A = ()> {
    definitions: arena::RetainedRows<ServiceReachDefinition<A>>, // 1-based source-declared services; prefix-stable across cohorts.
    // Source IDs remain stable when a later cohort appends more declarations.
    // Applied copies created by substitution occupy a disjoint ID range tagged with `DERIVED`.
    derived: arena::RetainedRows<ServiceReachDefinition<A>>, // 0-based substitution-applied rows indexed with `DERIVED | i`.
    index: Arc<ServiceReachIndex>, // Lookup index over `definitions` only, shared copy-on-write.
}

impl<A: PartialEq> PartialEq for ServiceReachTable<A> {
    fn eq(&self, other: &Self) -> bool {
        self.definitions == other.definitions && self.derived == other.derived
    }
}

impl<A: Eq> Eq for ServiceReachTable<A> {}

impl<A: record_storage::Record> record_storage::Record for ServiceReachTable<A> {
    fn write(
        &self,
        output: &mut record_storage::RecordWriter,
    ) -> Result<(), record_storage::RecordError> {
        output.record(|output| {
            self.definitions.write(output)?;
            self.derived.write(output)
        })
    }

    fn read<Context>(
        input: &mut record_storage::RecordReader<'_, Context>,
    ) -> Result<Self, record_storage::RecordError> {
        input.record(|input| {
            let definitions = arena::RetainedRows::<ServiceReachDefinition<A>>::read(input)?;
            let derived = arena::RetainedRows::<ServiceReachDefinition<A>>::read(input)?;
            let mut index = ServiceReachIndex::with_capacity(definitions.len());
            for (position, definition) in definitions.iter().enumerate() {
                let id =
                    ServiceReachId(u32::try_from(position + 1).expect("service table fits u32"));
                index.record(
                    id,
                    definition.symbol,
                    &definition.name,
                    definition.application.is_none(),
                );
            }
            Ok(Self {
                definitions,
                derived,
                index: Arc::new(index),
            })
        })
    }
}

impl<A> Default for ServiceReachTable<A> {
    fn default() -> Self {
        static EMPTY: OnceLock<Arc<ServiceReachIndex>> = OnceLock::new();
        Self {
            definitions: Default::default(),
            derived: Default::default(),
            index: Arc::clone(EMPTY.get_or_init(|| Arc::new(ServiceReachIndex::default()))),
        }
    }
}

impl<A: Clone + PartialEq> ServiceReachTable<A> {
    pub fn intern(&mut self, symbol: symbols::SymbolHandle, name: &str) -> ServiceReachId {
        self.intern_application(symbol, name, None)
    }

    pub fn intern_application(
        &mut self,
        symbol: symbols::SymbolHandle,
        name: &str,
        application: Option<ServiceReachApplication<A>>,
    ) -> ServiceReachId {
        if application.is_none() {
            if let Some(&existing) = self.index.unapplied_by_symbol.get(&symbol) {
                return existing;
            }
        } else if let Some(candidates) = self.index.by_symbol.get(&symbol) {
            for &id in candidates {
                if self
                    .definition(id)
                    .is_some_and(|definition| definition.application == application)
                {
                    return id;
                }
            }
        }
        let is_unapplied = application.is_none();
        self.definitions.push(ServiceReachDefinition {
            symbol,
            name: Box::from(name),
            application,
            canonical: None,
            parents: Vec::new(),
        });
        let id =
            ServiceReachId(u32::try_from(self.definitions.len()).expect("service table fits u32"));
        Arc::make_mut(&mut self.index).record(id, symbol, name, is_unapplied);
        id
    }

    pub fn id_for_symbol(&self, symbol: symbols::SymbolHandle) -> Option<ServiceReachId> {
        self.index.unapplied_by_symbol.get(&symbol).copied()
    }

    pub fn id_for_name(&self, name: &str) -> Option<ServiceReachId> {
        self.index.unapplied_by_name.get(name).copied()
    }

    // High bit partitions 0-based `derived` IDs from 1-based `definitions` IDs
    // so appending later source cohorts never shifts derived handles.
    const DERIVED: u32 = 1 << 31;

    pub fn definition(&self, id: ServiceReachId) -> Option<&ServiceReachDefinition<A>> {
        if id.0 & Self::DERIVED != 0 {
            self.derived.get((id.0 ^ Self::DERIVED) as usize)
        } else {
            id.0.checked_sub(1)
                .and_then(|index| self.definitions.get(index as usize))
        }
    }

    fn definition_mut(&mut self, id: ServiceReachId) -> Option<&mut ServiceReachDefinition<A>> {
        if id.0 & Self::DERIVED != 0 {
            self.derived.get_mut((id.0 ^ Self::DERIVED) as usize)
        } else {
            id.0.checked_sub(1)
                .and_then(|index| self.definitions.get_mut(index as usize))
        }
    }

    pub fn canonical_id(&self, id: ServiceReachId) -> ServiceReachId {
        self.definition(id)
            .and_then(|row| row.canonical)
            .unwrap_or(id)
    }

    pub fn set_canonical_id(&mut self, id: ServiceReachId, canonical: ServiceReachId) {
        let next = (id != canonical).then_some(canonical);
        let current = self
            .definition(id)
            .expect("canonical identity belongs to a live service")
            .canonical;
        if current != next {
            self.definition_mut(id)
                .expect("canonical identity belongs to a live service")
                .canonical = next;
        }
    }

    pub fn all_definitions(
        &self,
    ) -> impl Iterator<Item = (ServiceReachId, &ServiceReachDefinition<A>)> {
        self.definitions
            .iter()
            .enumerate()
            .map(|(row_index, row)| (ServiceReachId(row_index as u32 + 1), row))
            .chain(
                self.derived.iter().enumerate().map(|(row_index, row)| {
                    (ServiceReachId(Self::DERIVED | row_index as u32), row)
                }),
            )
    }

    pub fn push_derived(&mut self, row: ServiceReachDefinition<A>) -> ServiceReachId {
        let index = u32::try_from(self.derived.len()).expect("derived service table fits u32");
        assert!(index < Self::DERIVED);
        self.derived.push(row);
        ServiceReachId(Self::DERIVED | index)
    }

    pub fn definitions(&self) -> &arena::RetainedRows<ServiceReachDefinition<A>> {
        &self.definitions
    }

    /// Append one cohort without copying or renumbering its previously
    /// typed prefix. Source admission has already rejoined that prefix.
    pub fn try_extend_arguments<B, E>(
        &self,
        target: &mut ServiceReachTable<B>,
        mut project: impl FnMut(&ServiceReachDefinition<A>, &ServiceReachApplication<A>) -> Result<B, E>,
    ) -> Result<(), E> {
        let start = target.definitions.len();
        if start >= self.definitions.len() {
            return Ok(());
        }
        let target_index = Arc::make_mut(&mut target.index);
        for declaration in self.definitions.iter().skip(start) {
            let application = declaration
                .application
                .as_ref()
                .map(|application| {
                    Ok(ServiceReachApplication {
                        lexical_owner: application.lexical_owner,
                        arguments: project(declaration, application)?,
                    })
                })
                .transpose()?;
            let is_unapplied = application.is_none();
            target.definitions.push(ServiceReachDefinition {
                symbol: declaration.symbol,
                name: declaration.name.clone(),
                application,
                canonical: None,
                parents: declaration.parents.clone(),
            });
            let id = ServiceReachId(
                u32::try_from(target.definitions.len()).expect("service table fits u32"),
            );
            target_index.record(id, declaration.symbol, &declaration.name, is_unapplied);
        }
        Ok(())
    }

    pub fn set_parents(&mut self, id: ServiceReachId, mut parents: Vec<ServiceReachId>) {
        if parents.len() > 1 && !parents.windows(2).all(|pair| pair[0].0 < pair[1].0) {
            parents.sort_unstable_by_key(|parent| parent.0);
            parents.dedup();
        }
        if self
            .definition(id)
            .is_some_and(|definition| definition.parents != parents)
            && let Some(definition) = self.definition_mut(id)
        {
            definition.parents = parents;
        }
    }

    pub fn extend_closure(&self, service: ServiceReachId, services: &mut Vec<ServiceReachId>) {
        let service = self.canonical_id(service);
        if services.contains(&service) {
            return;
        }
        services.push(service);
        if let Some(definition) = self.definition(service) {
            for parent in &definition.parents {
                self.extend_closure(*parent, services);
            }
        }
    }
}
#[cfg(test)]
#[path = "source_tables_tests.rs"]
mod tests;

#[cfg(test)]
mod retained_side_record_tests {
    use super::*;

    #[test]
    fn service_and_domain_successors_append_without_copying_retained_payloads() {
        let mut services = ServiceReachTable::<()>::default();
        let first = services.intern(symbols::SymbolHandle::from_parts(1, 7), "first");
        let mut rows = ServiceReachRowTable::default();
        let old_row = rows.intern(vec![first]);
        let mut domains = SemanticDomainTable::default();
        let old_domain = domains.intern("original");
        let (mut next_services, mut next_rows, mut next_domains) =
            (services.clone(), rows.clone(), domains.clone());
        let second = next_services.intern(symbols::SymbolHandle::from_parts(2, 11), "second");
        let next_row = next_rows.intern(vec![first, second]);
        next_domains.intern("new");
        assert!(std::ptr::eq(
            services.definition(first).unwrap(),
            next_services.definition(first).unwrap()
        ));
        assert!(std::ptr::eq(
            rows.services(old_row).as_ptr(),
            next_rows.services(old_row).as_ptr()
        ));
        assert!(std::ptr::eq(
            domains.name(old_domain).unwrap().as_ptr(),
            next_domains.name(old_domain).unwrap().as_ptr()
        ));
        assert!(services.definition(second).is_none());
        assert!(domains.lookup("new").is_none());
        assert_eq!(rows.services(old_row), &[first]);
        assert_eq!(next_rows.services(next_row), &[first, second]);
        next_services.set_parents(first, vec![second]);
        assert!(services.definition(first).unwrap().parents.is_empty());
        assert_eq!(
            next_services.definition(first).unwrap().parents,
            vec![second]
        );
        assert_eq!(services.definition(first).unwrap().symbol.generation(), 7);
    }
}
