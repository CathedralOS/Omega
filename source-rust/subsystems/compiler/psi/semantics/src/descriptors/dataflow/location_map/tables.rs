//! An entry inventory is immutable and may be cached by the module. Each
//! analysis extends it privately. Published snapshots can be read concurrently,
//! so appended rows have stable addresses and are initialized exactly once.
use super::*;
use std::sync::{
    Mutex, OnceLock,
    atomic::{AtomicU32, Ordering::Relaxed},
};

/// Geometric slabs keep references valid across appends without allocating or
/// reference-counting each row. The first four indexes use slab zero, the next
/// eight use slab one, and so on. Allocate the directory only on first use.
type Slab<Row> = OnceLock<Box<[OnceLock<Row>]>>;
struct AppendTable<Row> {
    slabs: OnceLock<Box<[Slab<Row>]>>,
    count: AtomicU32,
}

impl<Row> Default for AppendTable<Row> {
    fn default() -> Self {
        Self {
            slabs: OnceLock::new(),
            count: AtomicU32::new(0),
        }
    }
}

impl<Row> AppendTable<Row> {
    fn position(index: u32) -> (usize, usize) {
        let shifted = u64::from(index) + 4;
        let power = shifted.ilog2();
        ((power - 2) as usize, (shifted - (1 << power)) as usize)
    }

    fn push(&self, row: Row) -> u32 {
        let index = self
            .count
            .try_update(Relaxed, Relaxed, |count| count.checked_add(1))
            .expect("descriptor table exhausted u32 indexes");
        let (slab, offset) = Self::position(index);
        let slabs = self
            .slabs
            .get_or_init(|| std::iter::repeat_with(OnceLock::new).take(31).collect());
        let rows = slabs[slab].get_or_init(|| {
            std::iter::repeat_with(OnceLock::new)
                .take(4usize << slab)
                .collect()
        });
        assert!(
            rows[offset].set(row).is_ok(),
            "descriptor row initialized twice"
        );
        index
    }

    #[inline]
    fn get(&self, index: u32) -> &Row {
        let (slab, offset) = Self::position(index);
        self.slabs.get().expect("installed directory")[slab]
            .get()
            .expect("installed slab")[offset]
            .get()
            .expect("published descriptor row")
    }
}

pub(super) struct Inventory<Value> {
    pub(super) keys: Vec<DescriptorLocation>,
    // For a dense root domain, point directly at the first path for each root.
    offsets: Vec<u32>,
    values: Vec<Value>,
    unknown: Option<Value>,
}

impl<Value: PartialEq> Inventory<Value> {
    pub(super) fn build(
        entries: Vec<(DescriptorLocation, Value)>,
        unknown: Option<Value>,
    ) -> (Self, Vec<ValueId>) {
        let mut keys = Vec::with_capacity(entries.len());
        let mut values = Vec::new();
        let mut ids = Vec::with_capacity(entries.len());
        for (location, value) in entries {
            keys.push(location);
            ids.push(if unknown.as_ref() == Some(&value) {
                ValueId::UNKNOWN
            } else {
                ValueId::append(&mut values, value)
            });
        }
        (Self::new(keys, values, unknown), ids)
    }

    pub(super) fn new(
        keys: Vec<DescriptorLocation>,
        values: Vec<Value>,
        unknown: Option<Value>,
    ) -> Self {
        let mut offsets = Vec::new();
        if let Some(last) = keys.last()
            && last.root.get() <= 2 * keys.len() as u64
        {
            offsets.reserve_exact(last.root.get() as usize + 1);
            for (index, location) in keys.iter().enumerate() {
                offsets.resize(
                    location.root.get() as usize,
                    u32::try_from(index).expect("location index"),
                );
            }
            offsets.push(u32::try_from(keys.len()).expect("location count"));
        }
        Self {
            keys,
            offsets,
            values,
            unknown,
        }
    }
}

impl<Value> Inventory<Value> {
    #[inline]
    pub(super) fn range(&self, root: PlaceId) -> std::ops::Range<usize> {
        if !self.offsets.is_empty() {
            if root.get() >= self.offsets.len() as u64 {
                return self.keys.len()..self.keys.len();
            }
            let end = root.get() as usize;
            return self.offsets[end - 1] as usize..self.offsets[end] as usize;
        }
        let start = self.keys.partition_point(|key| key.root < root);
        let count = self.keys[start..].partition_point(|key| key.root == root);
        start..start + count
    }
}

struct Extension<Value> {
    keys: AppendTable<DescriptorLocation>,
    // Only first insertion of a path absent from a snapshot needs the lock.
    order: Mutex<Vec<LocationId>>,
    values: AppendTable<Value>,
}

pub(super) struct Tables<Value> {
    pub(super) inventory: Arc<Inventory<Value>>,
    extra: Extension<Value>,
}

impl<Value> Tables<Value> {
    pub(super) fn new(inventory: Arc<Inventory<Value>>) -> Self {
        Self {
            inventory,
            extra: Extension {
                keys: AppendTable::default(),
                order: Mutex::default(),
                values: AppendTable::default(),
            },
        }
    }

    #[inline]
    pub(super) fn key(&self, id: LocationId) -> &DescriptorLocation {
        let index = id.0 as usize;
        if let Some(key) = self.inventory.keys.get(index) {
            return key;
        }
        self.extra
            .keys
            .get((index - self.inventory.keys.len()) as u32)
    }

    pub(super) fn intern_extra(&self, location: DescriptorLocation) -> LocationId {
        let mut order = self
            .extra
            .order
            .lock()
            .expect("descriptor location interner poisoned");
        match order.binary_search_by(|&id| self.key(id).cmp(&location)) {
            Ok(index) => order[index],
            Err(index) => {
                let id = LocationId::at(
                    self.inventory.keys.len() + self.extra.keys.push(location) as usize,
                );
                order.insert(index, id);
                id
            }
        }
    }

    #[inline]
    pub(super) fn value(&self, id: ValueId) -> &Value {
        if id == ValueId::UNKNOWN {
            return self
                .inventory
                .unknown
                .as_ref()
                .expect("descriptor unknown value");
        }
        let index = (id.0 - 2) as usize;
        if let Some(value) = self.inventory.values.get(index) {
            return value;
        }
        self.extra
            .values
            .get((index - self.inventory.values.len()) as u32)
    }

    pub(super) fn store(&self, value: Value) -> ValueId
    where
        Value: PartialEq,
    {
        if self.inventory.unknown.as_ref() == Some(&value) {
            ValueId::UNKNOWN
        } else {
            ValueId::known(self.inventory.values.len() + self.extra.values.push(value) as usize)
        }
    }
}
